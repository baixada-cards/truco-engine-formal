"""Independent forward search over bids and awards for fixed card prefixes.

The importer sees only an accepted stake, a last bidder, and possibly one
pending offer. Enumerate the missing decisions from a fresh deal instead
of deriving the bidder from ladder parity as the importers do.
"""

import json
from copy import deepcopy
from itertools import product

LADDER = (1, 3, 6, 9, 12)
SEATS = (0, 1)
LAST = (None, 0, 1)
INVALID = "INVALID_INITIAL_STATE"


def search(actors, result, scores):
    """actors includes the next card player unless the final card resolved the hand."""
    live, finished = set(), set()

    def stop(stake, last, winner, points):
        score = list(scores)
        score[winner] = min(12, score[winner] + points)
        finished.add((stake, last if stake > 1 else None, winner, *score))

    special = 11 in scores
    if special and scores.count(11) == 1 and len(actors) == 1:
        stop(1, None, 1 - scores.index(11), 1)
    todo = [(0, 3 if special else 1, None, None)]
    seen = set()
    while todo:
        node = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        turn, stake, last, pending = node
        if turn == len(actors):
            stop(stake, last, result, stake)
            continue
        current = result is None and turn == len(actors) - 1
        if current:
            live.add((stake, last, pending))
        if pending is None:
            actor = actors[turn]
            base = stake
            if current:
                stop(stake, last, 1 - actor, stake)
            else:
                todo.append((turn + 1, stake, last, None))
        else:
            previous, base = pending
            actor = 1 - last
            todo.append((turn, base, last, None))
            if current:
                stop(stake, last, last, previous)
        if not special and actor != last and base < 12:
            todo.append((turn, stake, actor, (base, LADDER[LADDER.index(base) + 1])))
    return live, finished


def check_prefix(test, state, actors, result):
    endings = set()
    for scores in product(range(12), repeat=2):
        live, done = search(actors, result, scores)
        endings.update(done)
        if result is not None or scores != (0, 0):
            continue
        for stake, last in product(LADDER, LAST):
            for pending in [None, *zip(LADDER, LADDER[1:])]:
                if pending and last is None:
                    continue
                offer = None if not pending else dict(raised_by=last, previous_value=pending[0],
                                                      to=pending[1])
                actor = actors[-1] if not pending else 1 - last
                candidate = dict(state, hand_value=stake, last_raised_by=last,
                                 next_player=actor, pending_raise=offer)
                normalized = None if stake == 1 and not pending else last
                valid = (stake, normalized, pending) in live
                test.send("load", state=candidate, error=None if valid else INVALID)

    # All score pairs, even when both seats claim the match target.
    for stake, last, winner, total, other in product(LADDER, LAST, SEATS, range(13), range(13)):
        score = {str(winner): total, str(1 - winner): other}
        champion = next((p for p in SEATS if score[str(p)] == 12), None)
        candidate = dict(state, hand_value=stake, last_raised_by=last, score=score, next_player=None)
        hand = dict(state=candidate, hand_winner=winner, match_winner=champion)
        game = dict(current_hand=hand, next_dealer=1 - state["dealer"], score=score, winner=champion)
        key = (stake, None if stake == 1 else last, winner, score["0"], score["1"])
        test.send("restore", game=game, error=None if key in endings else INVALID)


def check_imports(test, spec):
    seed = spec / "engine/fixtures/hand-resolution/first-round-tie-second-round-win.json"
    fresh = json.loads(seed.read_text())["initial_state"]
    start = test.count
    for leader in SEATS:
        state = deepcopy(fresh)
        state["dealer"] = 1 - leader
        state["current_round"]["leader"] = leader
        check_prefix(test, state, [leader], None)
        reply = 1 - leader
        lead = state["hands"][str(leader)].pop(0)
        state["current_round"]["plays"] = [dict(player=leader, visibility="up", card=lead)]
        check_prefix(test, state, [leader, reply], None)
        state["hands"][str(reply)].pop(0)
        state["completed_rounds"] = [dict(leader=leader, winner=reply)]
        state["current_round"] = dict(leader=reply, plays=[])
        check_prefix(test, state, [leader, reply, reply], None)
        for cards in state["hands"].values():
            cards.pop()
        state["completed_rounds"].append(dict(leader=reply, winner=None))
        check_prefix(test, state, [leader, reply, reply, leader], reply)
    print(f"{test.count - start} import checks against independent forward search", flush=True)


def outcome_paths():
    """The six two-trick endings and the nine ways to finish in three."""
    for first, second in product(LAST, repeat=2):
        wins = {first, second} - {None}
        if len(wins) == 1:
            yield (first, second), next(iter(wins))
        else:
            for third in LAST:
                yield (first, second, third), first if third is None else third


def check_abbreviations(test):
    """Play real deals, then independently erase each subset of completed pairs."""
    start = test.count
    for opener, (path, winner), scores in product(
        SEATS, outcome_paths(), [(0, 0), (11, 10), (10, 11), (11, 11)]
    ):
        hands = {"0": [], "1": []}
        # A four turns up. The three rank pairs are disjoint and avoid fives.
        for i, (low, high) in enumerate(("67", "QJ", "KA")):
            for seat, suit in enumerate(("CLUBS", "HEARTS")):
                rank = high if i < len(path) and path[i] == seat else low
                hands[str(seat)].append(dict(id=f"{seat}-{i}", rank=rank, suit=suit))
        test.send("init", dealer=1 - opener, score=dict(zip("01", scores)))
        test.send("start", hands=hands, turnup=dict(rank="4", suit="SPADES"))
        if scores.count(11) == 1:
            test.send("act", player=scores.index(11), action=dict(type="accept_eleven"))
        elif 11 not in scores:
            for i, target in enumerate(LADDER[1:]):
                test.send("act", player=opener ^ (i % 2), action=dict(type="raise", to=target))
            test.send("act", player=opener, action=dict(type="accept_raise"))
        leader = opener
        for i, result in enumerate(path):
            for actor in (leader, 1 - leader):
                test.send("act", player=actor, action=dict(type="play_face_up", card_id=f"{actor}-{i}"))
            full = test.state["saved"]
            hand = full["current_hand"]
            rounds = hand["state"]["completed_rounds"]
            assert tuple(r["winner"] for r in rounds) == path[:i + 1]
            expected = opener if winner is None else winner
            assert hand["hand_winner"] == (expected if i + 1 == len(path) else None)
            for mask in product((True, False), repeat=len(rounds)):
                game = deepcopy(full)
                for omit, entry in zip(mask, game["current_hand"]["state"]["completed_rounds"], strict=True):
                    if omit:
                        del entry["plays"]
                saved = test.send("restore", game=game)["saved"]
                assert saved == game, (game, saved)
            # The last mask restored all pairs. Reject a partial pair atomically.
            malformed = deepcopy(full)
            malformed["current_hand"]["state"]["completed_rounds"][-1]["plays"].pop()
            test.send("restore", game=malformed, error=INVALID)
            if result is not None:
                leader = result
    print(f"{test.count - start} comparisons across all trick outcomes and omission masks", flush=True)


def check_raise_fixtures(test, spec):
    """Compare the normalized fixtures with saves reached without importing."""
    for name in ("errors-and-invalid-actions/re-raise-at-12-is-illegal", "raises/no-raise-after-12"):
        state = json.loads((spec / "engine/fixtures" / f"{name}.json").read_text())["initial_state"]
        expected = test.send("load", state=state)["saved"]
        hands = deepcopy(state["hands"])
        if state["pending_raise"]:
            lead, = state["current_round"]["plays"]
            hands["0"].insert(0, lead["card"])
        test.send("init", dealer=1, score={"0": 0, "1": 0})
        test.send("start", hands=hands, turnup=state["turnup"])
        for player, target in ((0, 3), (1, 6), (0, 9)):
            test.send("act", player=player, action=dict(type="raise", to=target))
        if state["pending_raise"]:
            test.send("act", player=1, action=dict(type="accept_raise"))
            test.send("act", player=0, action=dict(type="play_face_up", card_id=lead["card"]["id"]))
        test.send("act", player=1, action=dict(type="raise", to=12))
        if not state["pending_raise"]:
            test.send("act", player=0, action=dict(type="accept_raise"))
        assert test.state["saved"] == expected, name
