"""Exercise the real serde decoder and the Lean driver, including failures."""

from copy import deepcopy
import json

INVALID = "INVALID_INITIAL_STATE"


def check_wire(test, spec):
    start = test.count
    fixture = spec / "engine/fixtures/hand-resolution/first-round-tie-second-round-win.json"
    fresh = json.loads(fixture.read_text())["initial_state"]
    game = test.send("load", state=fresh)["saved"]
    # Invalid exported winner seats take priority over a decided live board.
    path = spec / "engine/fixtures/invalid-states/hand-continues-after-two-round-win.json"
    decided = json.loads(path.read_text())["initial_state"]
    for winner in (None, 0, 1, 2, 255):
        bad = dict(next_dealer=1, score=decided["score"], winner=None,
                   current_hand=dict(state=decided, hand_winner=None, match_winner=winner))
        test.send("restore", game=bad,
                  error=INVALID if winner in (2, 255) else "HAND_ALREADY_DECIDED")
    # At each occupied field, a boolean is never a legal representation.
    # Walk actual exported shapes rather than assuming all optionals exist.
    def corrupt(x):
        if isinstance(x, (dict, list)):
            for k in (x if isinstance(x, dict) else range(len(x))):
                for replacement in corrupt(x[k]):
                    changed = x.copy()
                    changed[k] = replacement
                    yield changed
        yield False

    def exercise(snapshot):
        for bad in corrupt(snapshot):
            test.send("restore", game=bad, error=INVALID)

    exercise(game)
    for player in (0, 1):
        test.send("act", player=player, action=dict(type="play_face_up", card_id=f"p{player}c0"))
    exercise(test.send("act", player=0, action=dict(type="raise", to=3))["saved"])
    test.send("current", action=dict(type="fold"))
    exercise(test.state["saved"])
    test.send("init", dealer=0, score={"0": 11, "1": 7})
    exercise(test.send("start", hands=fresh["hands"], turnup=fresh["turnup"])["saved"])
    for value in (-1, 256, 65536, "1", True, None, 0.5, {}, []):
        test.send("act", player=value, action={"type": "fold_eleven"}, error=INVALID)
        test.send("current", action={"type": "raise", "to": value}, error=INVALID)
        test.send("restore", game=dict(game, next_dealer=value), error=INVALID)
        test.send("load", state=dict(fresh, hand_value=value), error=INVALID)
    for bad in (None, False, {}, {"type": "unknown"}, {"type": "raise"},
                {"type": "play_face_up"}, {"type": "play_face_down", "card_id": 7}):
        test.send("current", action=bad, error=INVALID)
    for key in ("hands", "dealer", "score", "turnup", "completed_rounds", "current_round", "hand_value"):
        bad = deepcopy(fresh)
        del bad[key]
        test.send("load", state=bad, error=INVALID)
    for i in (2, 255):
        test.send("load", state=dict(fresh, last_raised_by=i), error=INVALID)
    omitted = deepcopy(fresh)
    del omitted["pending_raise"]
    omitted["hands"]["0"][0]["id"] = "café 🂡"
    test.send("load", state=dict(omitted, unknown="ignored"))
    test.send("current", action=dict(type="play_face_up", card_id="café 🂡"))
    test.send("roundtrip")
    for raw in ("-0", "1e0", "0E+7", "1.2e1", "1.0", "-1", "256"):
        test.send_line("init", '{"op":"init","dealer":' + raw + ',"score":[0,0]}', INVALID)
    for bad in ('{', 'null', r'{"op":"current","action":{"type":"play_face_up","card_id":"\ud800"}}',
                r'{"op":"view","player":0,"unknown":"\udc00"}'):
        test.send_line("bad", bad, INVALID)
    test.send("init", dealer=0, score=[0, 1])
    test.send("init", dealer=0, score=[0], error=INVALID)
    test.send("init", dealer=0, score=[0, 1, 2], error=INVALID)
    test.send("restore", game=[0, [0, 1], None, None])
    test.send("restore", game=[0, [0, 1], None], error=INVALID)
    hand = deepcopy(fresh)
    hand["hands"]["0"][0] = [r"literal\ud800", "7", "DIAMONDS"]
    hand["turnup"] = [{"4": None}, "SPADES"]
    test.send("load", state=hand)
    test.send("current", action=dict(type="play_face_up", card_id=r"literal\ud800"))
    test.send("roundtrip")
    print(f"{test.count - start} wire comparisons", flush=True)
