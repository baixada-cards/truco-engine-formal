#!/usr/bin/env python3
"""Translate candidate validation.rs seat checks and retained-card normalization."""
from __future__ import annotations

import argparse
from pathlib import Path
import re

from menu_extract import tokens, token_text

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "truco-engine/crates/truco-engine/src"
OUTPUT = HERE / "Truco/RustNormalizeExtracted.lean"

PLAYER_CHECKS = {
    "!is_player(state.dealer)": "!isPlayer x.dealer",
    "!is_player(state.current_round.leader)": "!isPlayer x.leader",
    "state.next_player.is_some_and(|player| !is_player(player))": "x.next.any (!isPlayer ·)",
    "state.last_raised_by.is_some_and(|player| !is_player(player))": "x.last.any (!isPlayer ·)",
    "state.pending_raise.as_ref().is_some_and(|raise| !is_player(raise.raised_by))": "x.raise.any (!isPlayer ·)",
    "state.pending_decision.as_ref().is_some_and(|decision| !is_player(decision.player))": "x.decision.any (!isPlayer ·)",
    "state.current_round.plays.iter().any(|play| !is_player(play.player))": "x.plays.any (!isPlayer ·)",
    """state.completed_rounds.iter().any(|round| {
        !is_player(round.leader)
            || round.winner.is_some_and(|winner| !is_player(winner))
            || round.plays.iter().any(|play| !is_player(play.player))
    })""": "x.rounds.any badRound",
}

NORMALIZE = """
    validate_state_players(&state)?;
    if state.last_raised_by.is_none() {
        state.last_raised_by = state.pending_raise.as_ref().map(|pending_raise| pending_raise.raised_by);
    }
    if state.hand_value == START_VALUE && state.pending_raise.is_none() {
        state.last_raised_by = None;
    }
    let played_cards: Vec<(Player, Card)> = state.current_round.plays.iter()
        .map(|play| (play.player, play.card.clone())).collect();
    for (player, played_card) in played_cards {
        let hand = player_hand_mut(&mut state, player);
        if let Some(index) = hand.iter().position(|card| card.id == played_card.id) {
            if hand[index] != played_card {
                return Err(EngineError::CARD_ERROR);
            }
            hand.remove(index);
        }
    }
    Ok(state)
"""


def function_body(source: str, signature: str) -> str:
    stream = [t for t in tokens(source) if not t.startswith(("//", "/*"))]
    sig = tokens(signature + " {")
    starts = [i + len(sig) for i in range(len(stream) - len(sig) + 1)
              if stream[i : i + len(sig)] == sig]
    if len(starts) != 1:
        raise ValueError(f"expected one supported signature: {signature}")
    start = starts[0]
    depth = 1
    for i in range(start, len(stream)):
        depth += (stream[i] == "{") - (stream[i] == "}")
        if depth == 0:
            return " ".join(stream[start:i])
    raise ValueError(f"unclosed function: {signature}")


def match_body(source: str, signature: str, template: str, captures: dict[str, str]) -> dict[str, str]:
    pattern = re.escape(token_text(template))
    for name, grammar in captures.items():
        pattern = pattern.replace(re.escape(name), rf"(?P<{name}>{grammar})", 1)
    match = re.fullmatch(pattern, function_body(source, signature))
    if match is None:
        raise ValueError(f"unsupported Rust body: {signature}")
    return match.groupdict()


def split_clauses(value: str) -> list[str]:
    stream = value.split(" ")
    result: list[str] = []
    depth = start = i = 0
    while i < len(stream):
        token = stream[i]
        if depth == 0 and stream[i : i + 2] == ["|", "|"]:
            result.append(" ".join(stream[start:i]))
            start = i + 2
            i += 2
            continue
        depth += token in ("(", "[", "{")
        depth -= token in (")", "]", "}")
        i += 1
    result.append(" ".join(stream[start:]))
    return result


def parse(source: str) -> tuple[dict[str, str], list[str], str, str, str]:
    norm = match_body(source, "fn normalize_state(mut state: GameState) -> Result<GameState, EngineError>",
                      NORMALIZE, {"START_VALUE": r"[0-9]+", "CARD_ERROR": r"\w+"})
    players = match_body(source, "fn validate_state_players(state: &GameState) -> Result<(), EngineError>",
                         "if PLAYER_GUARD { return Err(EngineError::PLAYER_ERROR); } Ok(())",
                         {"PLAYER_GUARD": r".+", "PLAYER_ERROR": r"\w+"})
    player = match_body(source, "fn is_player(player: Player) -> bool",
                        "matches!(player, PLAYER_ZERO | PLAYER_ONE)",
                        {"PLAYER_ZERO": r"[0-9]+", "PLAYER_ONE": r"[0-9]+"})
    access = match_body(source,
                        "fn player_hand_mut(state: &mut GameState, player: Player,) -> &mut smallvec::SmallVec<[Card; 3]>",
                        '''match player {
                            0 => &mut state.hands.ZERO_HAND,
                            1 => &mut state.hands.ONE_HAND,
                            _ => unreachable!("player ids are validated to 0|1 before hand access"),
                        }''',
                        {"ZERO_HAND": r"(?:zero|one)", "ONE_HAND": r"(?:zero|one)"})
    clauses = split_clauses(players["PLAYER_GUARD"])
    known = {token_text(rust): lean for rust, lean in PLAYER_CHECKS.items()}
    if len(clauses) != len(known) or set(clauses) != known.keys():
        raise ValueError("incomplete or unsupported player validation guard")
    if norm["CARD_ERROR"] != "InvalidInitialState" or players["PLAYER_ERROR"] != "InvalidInitialState":
        raise ValueError("unsupported normalization error type")
    if int(norm["START_VALUE"]) > 255:
        raise ValueError("unsupported hand value")
    labels = {"zero": "true", "one": "false"}
    return (norm, [known[c] for c in clauses],
            f'{player["PLAYER_ZERO"]} || p == {player["PLAYER_ONE"]}',
            labels[access["ZERO_HAND"]], labels[access["ONE_HAND"]])


def translate(source: str) -> str:
    norm, clauses, valid_seats, zero_hand, one_hand = parse(source)
    guards = " ||\n    ".join(clauses)
    return f"""-- Generated by normalize_extract.py from candidate validation.rs.
-- The complete supported bodies of normalize_state, player_hand_mut,
-- validate_state_players and is_player are parsed and checked.
import Truco.RustNormalize

namespace Truco.RustNormalizeExtracted

open Engine

structure RoundPlayers where
  leader : Nat
  winner : Option Nat
  plays : List Nat

structure Players where
  dealer : Nat
  leader : Nat
  next : Option Nat
  last : Option Nat
  raise : Option Nat
  decision : Option Nat
  plays : List Nat
  rounds : List RoundPlayers

def isPlayer (p : Nat) : Bool := p == {valid_seats}

def badRound (r : RoundPlayers) : Bool :=
  !isPlayer r.leader || r.winner.any (!isPlayer ·) || r.plays.any (!isPlayer ·)

/-- Raw numeric seats are checked before any normalization clears metadata. -/
def validatePlayers (x : Players) : Except Error Unit :=
  if {guards}
  then .error .invalidState else .ok ()

def seatNumber (p : Seat) : Nat := if p then 0 else 1

def roundPlayers (r : Round) : RoundPlayers :=
  ⟨seatNumber r.leader,r.winner.map seatNumber,r.plays.map (seatNumber ∘ Play.player)⟩

def players (e : Export) : Players :=
  let h := e.hand
  let pending := match h.phase with | .pending o => some o.bySeat | _ => none
  let decision := match h.phase with | .decision p => some p | _ => none
  ⟨seatNumber h.dealer,seatNumber e.leader,e.nextPlayer.map seatNumber,h.last.map seatNumber,
   pending.map seatNumber,decision.map seatNumber,
   h.lead.toList.map (seatNumber ∘ Play.player),h.rounds.map roundPlayers⟩

private theorem valid_seat (p : Seat) : isPlayer (seatNumber p) = true := by
  cases p <;> decide

private theorem valid_option (p : Option Seat) : (p.map seatNumber).any (!isPlayer ·) = false := by
  cases p <;> simp [valid_seat]

private theorem valid_plays (ps : List Play) :
    (ps.map (seatNumber ∘ Play.player)).any (!isPlayer ·) = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [valid_seat,ih]

private theorem valid_round (r : Round) : badRound (roundPlayers r) = false := by
  simp [badRound,roundPlayers,valid_seat,valid_option,valid_plays]

private theorem valid_rounds (rs : List Round) : (rs.map roundPlayers).any badRound = false := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [valid_round,ih]

theorem typed_players (e : Export) : validatePlayers (players e) = .ok () := by
  simp [validatePlayers,players,valid_seat,valid_option,valid_plays,valid_rounds,valid_round]

/-- The typed member of Rust's numeric player_hand_mut match. -/
def handAt (h : Hand) (p : Nat) : Option (List Held) :=
  match p with
  | 0 => some (h.hands {zero_hand})
  | 1 => some (h.hands {one_hand})
  | _ => none

theorem handAt_typed (h : Hand) (p : Seat) :
    handAt h (seatNumber p) = some (h.hands p) := by cases p <;> rfl

def inferredLast (h : Hand) : Option Seat :=
  let pending := match h.phase with | .pending o => some o.bySeat | _ => none
  let last := if h.last.isNone then pending else h.last
  if h.stake.points == {norm['START_VALUE']} && pending.isNone then none else last

def removeRetained (played : Held) (cards : List Held) : Except Error (List Held) :=
  match cards.findIdx? (fun c => c.id == played.id) with
  | none => .ok cards
  | some index =>
    if cards[index]? ≠ some played then .error .invalidState
    else .ok (cards.eraseIdx index)

/-- After seat validation, the typed current round has zero or one play.
The Rust loop therefore executes at most once on this representation. -/
def normalize (e : Export) : Except Error Hand := do
  validatePlayers (players e)
  let h := e.hand
  let last := inferredLast h
  match h.lead with
  | none => return {{h with last}}
  | some a =>
    match handAt h (seatNumber a.player) with
    | none => throw .invalidState
    | some cards =>
      let remaining ← removeRetained a.card cards
      return {{h with last,hands := replace h.hands a.player remaining}}

private theorem last_eq (h : Hand) : inferredLast h = RustExtracted.normalizeLast h := by
  cases ph : h.phase <;> cases k : h.stake <;>
    simp [inferredLast,RustExtracted.normalizeLast,ph,k,Stake.points]

private theorem retained_eq (played : Held) (cards : List Held) :
    removeRetained played cards = RustExtracted.retainCheck played cards := by
  rw [RustEquivalence.retainCheck_position]
  unfold removeRetained RustExtracted.positionRemove
  cases cards.findIdx? (·.id == played.id) with
  | none => rfl
  | some index => by_cases eq : cards[index]? = some played <;> simp [eq]

/-- The generated normalizer has the same success/error result as the
reviewed typed model, with all raw seat checks performed before mutation. -/
theorem normalize_eq (e : Export) :
    normalize e = RustExtracted.normalizeTyped e.hand := by
  simp [normalize,typed_players,last_eq,RustExtracted.normalizeTyped,Bind.bind,Except.bind]
  cases e.hand.lead <;> simp [handAt_typed,retained_eq]

/-- Before any shape-checking continuation, the generated Rust normalizer
and Lean's all-retained-id guard have the same result. -/
theorem normalize_before_shape {{α : Type}} (e : Export) (validate : Hand → Except Error α)
    (invalid : ∀ z, z.shape ≠ true → validate z = .error .invalidState) :
    (normalize e).bind validate =
      if e.hand.leadConsistent then validate e.hand.normalize else .error .invalidState := by
  rw [normalize_eq]
  exact RustEquivalence.normalize_before_shape e.hand validate invalid

end Truco.RustNormalizeExtracted
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        output = translate((args.source / "validation.rs").read_text())
        if args.write:
            OUTPUT.write_text(output)
        elif not OUTPUT.is_file() or OUTPUT.read_text() != output:
            raise ValueError("generated normalization differs; inspect translation and regenerate")
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"{error}\n")
    print("Checked candidate normalization and generated Lean module")


if __name__ == "__main__":
    main()
