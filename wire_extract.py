"""Translate the engine's serde object schema to a checked Lean projection.

Only the reviewed subset is supported. Struct field types, names, defaults,
enum renames and tagged action payloads come from the source. The projection
of a validated two-player hand is specified in RustWire.template.
"""

import argparse
import json
from pathlib import Path
import re

from rust_extract import HERE, SOURCE

OUTPUT = HERE / "Truco/RustWire.lean"
STRUCTS = {
    "Turnup": "rank:Rank suit:Suit",
    "Card": "id:Arc<str> rank:Rank suit:Suit",
    "PlayedCard": "player:Player visibility:Visibility card:Card",
    "CompletedRound": "leader:Player winner:Option<Player> plays:SmallVec<[PlayedCard;2]>",
    "CurrentRound": "leader:Player plays:SmallVec<[PlayedCard;2]>",
    "Hands": "zero:SmallVec<[Card;3]> one:SmallVec<[Card;3]>",
    "Score": "zero:u8 one:u8",
    "PendingRaise": "raised_by:Player to:u8 previous_value:u8",
    "PendingDecision": "kind:PendingDecisionKind player:Player",
    "GameState": ("dealer:Player next_player:Option<Player> score:Score hand_value:u8 "
                  "turnup:Turnup hands:Hands completed_rounds:SmallVec<[CompletedRound;3]> "
                  "current_round:CurrentRound last_raised_by:Option<Player> "
                  "pending_raise:Option<PendingRaise> pending_decision:Option<PendingDecision>"),
    "EngineState": "state:GameState hand_winner:Option<Player> match_winner:Option<Player>",
    "MatchState": "next_dealer:Player score:Score winner:Option<Player> current_hand:Option<EngineState>",
}


def require(condition, context):
    if not condition:
        raise ValueError(f"unsupported serde declaration: {context}")


def declaration(source, kind, name, attribute=""):
    pattern = (r"#\[derive\([^)]*\bDeserialize\b[^)]*\)\]\s*" + re.escape(attribute) +
               rf"\s*pub {kind} {name} \{{\n(.*?)\n\}}")
    bodies = re.findall(pattern, source, re.S)
    require(len(bodies) == 1, name)
    return bodies[0]


def schema(directory):
    source = "\n".join((directory / f"{module}.rs").read_text()
                       for module in ("cards", "state", "match_types", "actions"))
    require("pub type Player = u8;" in source, "Player")
    tags = {}
    for name, expected in STRUCTS.items():
        body = re.sub(r"///.*", "", declaration(source, "struct", name))
        fields = []
        while body.strip():
            field = re.match(r'\s*(?:#\[serde\((.*?)\)\]\s*)?pub (\w+): ([^,]+),', body)
            require(field, body)
            attr, key, ty = field.groups()
            ty = ty.replace(" ", "")
            fields.append(f"{key}:{ty}")
            label = key
            if attr:
                rename = re.fullmatch(r'rename = "(\w+)"', attr)
                if rename:
                    label = rename[1]
                else:
                    require(re.fullmatch(r'default(?:, skip_serializing_if = "(?:Option|SmallVec)::is_(?:empty|none)")?', attr)
                            and (ty.startswith("Option<") or (name, key) == ("CompletedRound", "plays")), attr)
            if (name, key) in (("CompletedRound", "plays"), ("GameState", "pending_decision")):
                require(attr and attr.startswith("default"), f"missing default on {name}.{key}")
            tags[f"{name}.{key}"] = json.dumps(label)
            body = body[field.end():]
        require(fields == expected.split(), (name, fields))

    for name, members in [("Rank", "Four Five Six Seven Queen Jack King Ace Two Three"),
                          ("Suit", "Diamonds Spades Hearts Clubs"), ("PendingDecisionKind", "MaoDeOnze")]:
        body = declaration(source, "enum", name)
        pattern = r'#\[serde\(rename = "(\w+)"\)\]\s*(\w+),'
        pairs = re.findall(pattern, body)
        require(not re.sub(pattern, "", body).strip() and [k for _, k in pairs] == members.split(), name)
        values = [v for v, _ in pairs]
        tags[name] = json.dumps(values if len(values) > 1 else values[0], separators=(",", ":"))
    visibility = declaration(source, "enum", "Visibility", '#[serde(rename_all = "snake_case")]')
    require(visibility.split() == ["Up,", "Down,"], visibility)
    for key in visibility.replace(",", "").split():
        tags[key] = json.dumps(key.lower())
    action = declaration(source, "enum", "Action", '#[serde(tag = "type")]')
    pattern = r'#\[serde\(rename = "(\w+)"\)\]\s*(\w+)(?: \{ (\w+): (\S+) \})?,'
    arms = re.findall(pattern, action)
    require(not re.sub(pattern, "", action).strip(), action)
    require([k for _, k, _, _ in arms] ==
            "PlayFaceUp PlayFaceDown Raise AcceptRaise Fold AcceptEleven FoldEleven ConcedeHand".split(), action)
    for tag, key, field, ty in arms:
        require((field, ty) == (("card_id", "Arc<str>") if key.startswith("Play") else
                                ("to", "u8") if key == "Raise" else ("", "")), key)
        tags["Action." + key] = json.dumps(tag)
    return tags


def adapters(tags):
    # Structs also admit positional sequences via serde's visit_seq. Only
    # trailing fields with serde(default) may be absent from such a sequence.
    def adapter(ty):
        if ty.startswith("Option<"):
            return adapter(ty[7:-1])
        if ty.startswith("SmallVec<"):
            return "(arrayOf " + adapter(ty[10:].split(";")[0]) + ")"
        if ty in ("u8", "Player", "Arc<str>"):
            return "id"
        if ty in ("Rank", "Suit", "Visibility", "PendingDecisionKind"):
            return "unitVariant"
        return "as" + ty

    defs = []
    for name, fields in STRUCTS.items():
        pairs = []
        for pair in fields.split():
            key, ty = pair.split(":")
            pairs.append(f'({tags[name + "." + key]}, {adapter(ty)})')
        minimum = len(pairs) - int(name in ("CompletedRound", "GameState"))
        defs.append(f"def as{name} : Json → Json := record {minimum} ["
                    + ",\n    ".join(pairs) + "]")
    return "\n\n".join(defs)


def translate(directory):
    tags = schema(directory)
    template = (HERE / "RustWire.template").read_text().replace("%ADAPTERS%", adapters(tags))
    keys = re.findall(r"@(\w+(?:\.\w+)?)@", template)
    require(set(tags) == set(keys), set(tags).symmetric_difference(keys))
    return re.sub(r"@(\w+(?:\.\w+)?)@", lambda m: tags[m[1]], template)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = translate(args.source)
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise SystemExit("Rust wire projection changed")
