"""Compare clean pinned checkouts or an explicit pair of review commits."""

import argparse
import json
import random
import subprocess as sp
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from import_search import check_abbreviations, check_imports, check_raise_fixtures
import bidding_extract
import board_extract
import match_import_extract
import validate_extract
import wire_extract
from wire_checks import check_wire
from byte_checks import check_bytes, check_public_raiser
from rust_extract import check_candidate, translate_winner

HERE = Path(__file__).resolve().parent
# Historical regression corpus only.
BASELINE_ENGINE_REV = "894d8e24759b3a1d60c359e0ff3a32e00e296da4"
BASELINE_SPEC_REV = "5fed7139424d9832653bb6d143dbd63ca3a3fc2e"


_pin = json.loads((HERE / "engine.lock.json").read_text())
ENGINE_REV, SPEC_REV = _pin["engine"], _pin["spec"]


def check_translation_sensitivity(source):
    """Probe the restricted parsers separately from the whole-file hash gate."""
    rules = (source / "rules.rs").read_text()
    validation = (source / "validation.rs").read_text()
    inputs = {f.name: f.read_text() for f in source.glob("*.rs")}
    for translate, text, before, after in [
        (board_extract.translate, validation, "3usize", "4usize"),
        (lambda v: bidding_extract.translate({**inputs, "validation.rs": v}),
         validation, "0..MATCH_TARGET", "0..ELEVEN_AUTO_HAND_VALUE"),
        (translate_winner, rules, "wins_zero >= 2", "wins_zero >= 3"),
    ]:
        assert before in text
        if translate(text) == translate(text.replace(before, after)):
            raise AssertionError(f"ignored Rust change to {before}")
    # Bypass the independent source hashes to check the parsers themselves.
    with TemporaryDirectory(dir=HERE) as directory:
        folder = Path(directory)
        for name, value in inputs.items():
            (folder / name).write_text(value)
        for translate, name, old, new in [
            (wire_extract.translate, "cards.rs", 'rename = "4"', 'rename = "four"'),
            (match_import_extract.translate, "game_match.rs", "state.winner != winner", "state.winner == winner"),
        ]:
            before = translate(folder)
            (folder / name).write_text(inputs[name].replace(old, new))
            if before == translate(folder):
                raise AssertionError(f"ignored Rust change to {old}")
            (folder / name).write_text(inputs[name])
    try:
        validate_extract.generate(validate_extract.clean(validation.replace(
            "state.completed_rounds.len() > 3", "state.completed_rounds.len() > 4")))
    except ValueError:
        pass
    else:
        raise AssertionError("validator accepted an unsupported history bound")


def check_legacy(source):
    """Independent regression tests for generators superseded by Lean witnesses."""
    import normalize_extract
    import offer_extract
    import play_extract
    from dispatch_extract import translate as dispatch
    from menu_extract import translate as menu

    engine = (source / "engine.rs").read_text()
    validation = (source / "validation.rs").read_text()
    for module in ("dispatch", "menu", "play", "offer", "normalize"):
        sp.run([sys.executable, HERE / f"{module}_extract.py", "--source", source], check=True)
    for translate, text, before, after in [
        (offer_extract.translate, engine, "previous_value: escalates_from", "previous_value: to"),
        (play_extract.translate, engine, "&plays[0], &plays[1]", "&plays[1], &plays[0]"),
        (normalize_extract.translate, validation, "state.hand_value == 1 &&", "state.hand_value == 3 &&"),
        (dispatch, engine, "Action::Fold => self.apply_fold()", "Action::Fold => self.apply_accept_raise()"),
        (dispatch, engine, "card_id, Visibility::Up)", "card_id, Visibility::Down)"),
        (menu, engine, "Action::AcceptRaise, Action::Fold", "Action::Fold, Action::AcceptRaise"),
    ]:
        if before not in text or translate(text) == translate(text.replace(before, after)):
            raise AssertionError(f"ignored Rust change to {before}")
    for translate, before, after in [
        (dispatch, "expected == player", "expected != player"),
        (menu, "if self.hidden_play_allowed()", "if !self.hidden_play_allowed()"),
    ]:
        assert before in engine
        try:
            translate(engine.replace(before, after))
        except ValueError:
            continue
        raise AssertionError(f"accepted unsupported Rust condition {after}")


def check_revision(repo, revision):
    actual = sp.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual != revision or sp.check_output(["git", "status", "--porcelain"], cwd=repo):
        raise RuntimeError(f"expected a clean {repo} at {revision}, found {actual}")


def build_oracle(path, rust, spec, revisions):
    for repo, rev in zip((rust, spec), revisions, strict=True):
        check_revision(repo, rev)
    assert json.loads((rust / "spec.lock.json").read_text())["revision"] == revisions[1]
    build = sp.check_output(
        ["cargo", "build", "--offline", "--locked", "-p", "truco-engine",
         "--message-format=json-render-diagnostics"], cwd=rust, text=True
    )
    args = []
    for name in ("truco_engine", "serde_json"):
        lib, = [Path(f) for r in map(json.loads, build.splitlines())
                if r.get("target", {}).get("name") == name
                for f in r.get("filenames", []) if f.endswith(".rlib")]
        args.extend(["--extern", f"{name}={lib}", "-L", f"dependency={lib.parent}"])
    sp.run(["rustc", "--edition=2021", "-Dwarnings", HERE / "oracle.rs",
            *args, "-o", path], cwd=rust, check=True)


def compare(actual, expected, where="", subset=False):
    if type(actual) is not type(expected):
        raise AssertionError((where, actual, expected))
    if isinstance(actual, dict):
        if not subset and actual.keys() != expected.keys():
            raise AssertionError((where, actual.keys(), expected.keys()))
        for k, v in expected.items():
            if k not in actual:
                raise AssertionError(f"missing {where}.{k}")
            compare(actual[k], v, f"{where}.{k}", subset)
    elif isinstance(actual, list):
        assert len(actual) == len(expected), (where, actual, expected)
        for i, v in enumerate(expected):
            compare(actual[i], v, f"{where}[{i}]", subset)
    else:
        assert actual == expected, (where, actual, expected)


class Test:
    def __init__(self, *drivers, legacy_rust=None):
        self.legacy_rust = legacy_rust
        self.drivers = drivers
        self.count = 0
        self.state = None
        self.actions = Counter()

    def pinned_disagreement(self, data):
        # Exercise the original Rust scenario, including all its action assertions.
        # The new Lean importer must reject the initial state without mutation.
        lean, rust = self.drivers
        reference = Test(rust, legacy_rust=self.legacy_rust)
        reference.fixture(data)
        probe = Test(lean)
        probe.state = self.state
        probe.send("load", state=data["initial_state"], error="INVALID_INITIAL_STATE")
        self.send("init", dealer=0, score={"0": 0, "1": 0})

    def send(self, op, error=None, **args):
        return self.send_line(op, json.dumps(dict(op=op, **args)), error)

    def send_line(self, op, line, error=None):
        results = []
        for driver in self.drivers:
            print(line, file=driver.stdin, flush=True)
            reply = driver.stdout.readline()
            if not reply:
                raise RuntimeError((driver.args, line))
            results.append(json.loads(reply))
            check_public_raiser(results[-1], legacy_rust=driver is self.legacy_rust)
        reply = results[0]
        if len(results) == 2:
            compare(reply, results[1], f"{self.count} {line}")
        assert reply["error"] == error, (line, reply["error"], error)
        if error or op == "roundtrip":
            if self.state:
                compare(reply["result"]["view"], self.state["view"])
            if error:
                compare(reply["result"], self.state)
        elif op in ("act", "current"):
            self.actions[json.loads(line)["action"]["type"]] += 1
        self.count += 1
        self.state = reply["result"]
        return self.state

    def fixture(self, data):
        error = data.get("expect_initial_state_error")
        self.send("load", state=data["initial_state"], error=error)
        for step in data.get("steps", []):
            op = step["op"]
            if op == "assert_legal_actions":
                legal = self.state["legal"][step["player"]]
                assert isinstance(legal, list)
                for key, want in [("must_include", True), ("must_exclude", False)]:
                    for a in step.get(key, []):
                        assert (a in legal) == want, (a, legal, want)
            elif op in ("assert_state", "assert_export_round_trip"):
                if op == "assert_export_round_trip":
                    self.send("roundtrip")
                compare(self.state["view"]["hand"], step["expect"], subset=True)
            elif op in ("apply_action", "assert_rejected_action"):
                expected = step["error_code"] if op == "assert_rejected_action" else None
                self.send("act", player=step["player"], action=step["action"], error=expected)
            else:
                raise ValueError(op)

    def raise_ownership(self, spec):
        initial = json.loads((spec / "engine/fixtures/raises/opening-raise-accepted.json")
                             .read_text())["initial_state"]
        lead = {"type": "play_face_up", "card_id": "p0c0"}
        offer = {"type": "raise", "to": 3}
        accept = {"type": "accept_raise"}
        six = {"type": "raise", "to": 6}
        projections = []
        for bidder, actions in enumerate(((offer, accept, lead), (lead, offer, accept))):
            self.send("load", state=initial)
            for action in actions:
                self.send("current", action=action)
            before = self.state
            after = self.send("roundtrip")
            compare(after, before)
            for key in ("legal", "strategic"):
                assert (six in after[key][1]) == (bidder == 0)
            players = deepcopy(after["players"])
            for player in players:
                assert player["hand"]["public_state"].pop("last_raised_by") == bidder
            projections.append(players)
            self.send("current", action=six, error="RAISE_NOT_ALLOWED" if bidder else None)
        compare(*projections)

    def second_round(self):
        # Same legal private deal, either second lead, every possible hidden reply.
        # The responder holds a manilha and could beat either lead face up.
        def hand(ranks, suit):
            return [dict(id=suit + r, rank=r, suit=suit) for r in ranks]

        hands = {"0": hand("A67", "HEARTS"), "1": hand("Q53", "CLUBS")}
        for lead in ("play_face_up", "play_face_down"):
            views = []
            for reply in ("CLUBS5", "CLUBS3"):
                self.send("init", dealer=1, score={"0": 10, "1": 10})
                self.send("start", turnup={"rank": "4", "suit": "SPADES"}, hands=hands)
                for player, kind, card in [
                    (0, "play_face_up", "HEARTSA"), (1, "play_face_up", "CLUBSQ"),
                    (0, lead, "HEARTS6"), (1, "play_face_down", reply)
                ]:
                    if player == 1 and kind == "play_face_down" and reply == "CLUBS5":
                        before = self.state["saved"]
                        self.send("act", player=1, action={"type": "play_face_up", "card_id": reply})
                        compare(self.state["view"]["hand"], {
                            "hand_winner": None, "next_player": 1, "score": {"0": 10, "1": 10},
                            "current_round": {"leader": 1, "plays": []}
                        }, subset=True)
                        self.send("restore", game=before)
                    self.send("act", player=player, action={"type": kind, "card_id": card})
                self.send("roundtrip")
                compare(self.state["view"]["hand"], {
                    "hand_winner": 0, "next_player": None, "score": {"0": 11, "1": 10}
                }, subset=True)
                views.append(self.state["players"][0])
            compare(*views)

    def imports(self, spec):
        invalid = "INVALID_INITIAL_STATE"
        seed = spec / "engine/fixtures/hand-resolution/first-round-tie-second-round-win.json"
        fresh = json.loads(seed.read_text())["initial_state"]
        for score in ({"0": 13, "1": 0}, {"0": 12, "1": 12}, {"0": 0, "1": 13}):
            self.send("init", dealer=0, score=score, error=invalid)
            self.send("restore", game=dict(next_dealer=0, current_hand=None, score=score,
                                           winner=0 if score["0"] else 1), error=invalid)
        self.send("load", state=fresh)
        self.send("load", state=dict(fresh, last_raised_by=2), error=invalid)
        self.send("load", state=dict(fresh, last_raised_by=1))
        game = deepcopy(self.state["saved"])
        game["next_dealer"] = 1 - fresh["dealer"]
        hand = game["current_hand"]
        hand["hand_winner"] = 0
        state = hand["state"]
        state["next_player"] = None
        self.send("restore", game=game, error=invalid)
        state["score"] = game["score"] = {"0": 1, "1": 0}
        self.send("restore", game=game)  # Fold to an opening raise.
        state["score"]["1"] = 11
        self.send("restore", game=game)  # Pre-play fold at eleven.
        state["score"]["1"] = 0
        state["hand_value"] = 3
        self.send("restore", game=game, error=invalid)
        state["hand_value"] = 1
        state["completed_rounds"] = [{"leader": 0, "winner": 0}] * 2
        for cards in state["hands"].values():
            del cards[:2]
        self.send("restore", game=game)  # Abbreviated but decisive.
        # A stale live state can also have an independently impossible bid.
        self.send("load", state=dict(state, next_player=0), error="HAND_ALREADY_DECIDED")
        # Invalid outer scores must fail before inspecting the stale embedded hand.
        stale = dict(hand, hand_winner=None, state=dict(state, next_player=0))
        self.send("restore", game=dict(game, current_hand=stale, winner=0,
                                       score={"0": 12, "1": 12}), error=invalid)
        self.send("load", state=dict(state, next_player=0,
                  pending_raise=dict(raised_by=1, previous_value=1, to=3)), error=invalid)
        state["score"]["1"] = 11
        self.send("restore", game=game, error=invalid)
        state["score"]["1"] = 0
        state["current_round"]["plays"] = [
            dict(player=0, visibility="up", card=state["hands"]["0"].pop())]
        self.send("restore", game=game, error=invalid)
        state["current_round"]["plays"] = []
        state["hands"]["1"].clear()
        state["completed_rounds"].append({"leader": 0, "winner": 0})
        self.send("restore", game=game, error=invalid)
        self.send("load", state=dict(state, next_player=0), error=invalid)

    def matches(self):
        rng = random.Random(20261219)
        deck = [dict(rank=r, suit=s) for r in "4567QJKA23"
                for s in ("DIAMONDS", "SPADES", "HEARTS", "CLUBS")]
        hands = 0
        for i in range(2 * 12 * 12):
            self.send("init", dealer=i % 2, score={"0": i // 24, "1": (i // 2) % 12})
            self.send("act", player=0, action={"type": "fold"}, error="NO_ACTIVE_HAND")
            self.send("view", player=2, error="INVALID_PLAYER")
            self.send("current", action={"type": "fold"}, error="NO_ACTIVE_HAND")
            while self.state["view"]["winner"] is None:
                cards = rng.sample(deck, 7)
                deal = dict(turnup=cards.pop(), hands={
                    str(p): [dict(cards[k], id=f"c{k}") for k in range(3*p, 3*p+3)]
                    for p in range(2)})
                self.send("start", **deal)
                hands += 1
                self.send("start", **deal, error="HAND_STILL_IN_PROGRESS")
                self.send("act", player=2, action={"type": "fold"}, error="ACT_OUT_OF_TURN")
                if hands % 10 == 1:
                    for k, v in [("next_dealer", 1 - self.state["saved"]["next_dealer"]),
                                 ("winner", 0), ("score", {"0": 12, "1": 0})]:
                        self.send("restore", game=dict(self.state["saved"], **{k: v}),
                                  error="INVALID_INITIAL_STATE")
                    bad = deepcopy(self.state["saved"])
                    bad["current_hand"]["state"]["hands"]["0"][0]["id"] = "c1"
                    self.send("restore", game=bad, error="INVALID_INITIAL_STATE")
                while (p := self.state["view"]["current_player"]) is not None:
                    legal = self.state["legal"][p]
                    pick = rng.choices(legal, [0.06 if x["type"] == "concede_hand"
                                       else 1 for x in legal])[0]
                    if rng.random() < 0.15:
                        self.send("act", player=1-p, action=pick, error="ACT_OUT_OF_TURN")
                    if self.count % 2:
                        self.send("act", player=p, action=pick)
                    else:
                        self.send("current", action=pick)
                    if rng.random() < 0.25:
                        self.send("roundtrip")
                self.send("roundtrip")
                self.send("act", player=0, action={"type": "fold"}, error="HAND_ALREADY_DECIDED")
            self.send("start", **deal, error="MATCH_ALREADY_DECIDED")
        print(f"288 complete matches, {hands} hands, all starting scores and dealers")
        assert len(self.actions) == 8, self.actions


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--baseline", action="store_true",
                      help="run the original corpus and require its two historical disagreements")
    mode.add_argument("--candidate", nargs=2, metavar=("RUST_SHA", "SPEC_SHA"),
                        help="test clean review commits, including new import regressions")
    parser.add_argument("--check-legacy", action="store_true",
                        help="only check optional generators against the review tree")
    parser.add_argument("--checkouts", type=Path, default=HERE.parent,
                        help="directory containing clean truco-engine and truco-spec checkouts")
    parser.add_argument("--engine", type=Path, help="override the Rust checkout directory")
    args = parser.parse_args()
    candidate = None if args.baseline else (args.candidate or (ENGINE_REV, SPEC_REV))
    spec = args.checkouts.resolve() / "truco-spec"
    engine = args.engine.resolve() if args.engine else args.checkouts.resolve() / "truco-engine"
    if args.check_legacy:
        check_legacy(engine / "crates/truco-engine/src")
        return
    with TemporaryDirectory() as tmp:
        oracle = Path(tmp) / "oracle"
        build_oracle(oracle, engine, spec, candidate or (BASELINE_ENGINE_REV, BASELINE_SPEC_REV))
        source = engine / "crates/truco-engine/src"
        sp.run([sys.executable, HERE / "rust_extract.py", "--source", source], check=True)
        sp.run([sys.executable, HERE / "wire_extract.py", "--source", source], check=True)
        if candidate:
            check_candidate(source)
            check_translation_sensitivity(source)
            for module in ("validator", "validate", "board", "bidding", "match_import"):
                sp.run([sys.executable, HERE / f"{module}_extract.py", "--source", source], check=True)
        framed = check_bytes(oracle, spec, baseline=args.baseline)
        streams = dict(stdin=sp.PIPE, stdout=sp.PIPE, text=True)
        with sp.Popen(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                       "Driver.lean"], cwd=HERE, **streams) as lean, sp.Popen([oracle], **streams) as rust:
            test = Test(lean, rust, legacy_rust=rust if args.baseline else None)
            test.send("init", dealer=0, score={"0": 0, "1": 0})
            fixtures = sorted((spec / "engine/fixtures").rglob("*.json"))
            expected = 74 if candidate else 68
            differences = set() if candidate else {
                "errors-and-invalid-actions/re-raise-at-12-is-illegal",
                "raises/no-raise-after-12",
            }
            found = set()
            assert len(fixtures) == expected
            for file in fixtures:
                try:
                    data = json.loads(file.read_text())
                    if data["id"] in differences:
                        test.pinned_disagreement(data)
                        found.add(data["id"])
                    else:
                        test.fixture(data)
                except Exception as e:
                    e.add_note(str(file))
                    raise
            label = "baseline" if args.baseline else ("candidate" if args.candidate else "pinned")
            assert found == differences
            print(f"{len(fixtures) - len(found)} {label} fixtures agree", flush=True)
            if found:
                print("Baseline Rust accepts and Lean rejects:", *sorted(found), flush=True)
            if candidate:
                test.raise_ownership(spec)
                check_wire(test, spec)
                test.imports(spec)
                check_raise_fixtures(test, spec)
                check_imports(test, spec)
                check_abbreviations(test)
            test.second_round()
            test.matches()
            for proc in test.drivers:
                proc.stdin.close()
                assert proc.wait() == 0
            print(f"{test.count + framed} Rust/Lean comparisons passed ({test.count} line, {framed} framed)")


if __name__ == "__main__":
    main()
