#!/usr/bin/env python3
"""Translate the complete supported Rust apply_raise body into Lean.

The parser checks control flow and mechanically reads error constructors,
escalation operands, and the PendingRaise/last-raiser/next-player assignments.
It emits a numeric mutation plan before decoding its stakes into the typed
Hand representation; the Lean kernel checks both the projected and cached
transition against the reviewed model.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re

from menu_extract import tokens, token_text

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "truco-engine/crates/truco-engine/src"
OUTPUT = HERE / "Truco/RustOfferCreation.lean"

SIGNATURE = "fn apply_raise(&mut self, player: Player, to: u8) -> Result<(), EngineError> {"
GRAMMAR = """
    if self.state.pending_decision.is_some() {
        return Err(EngineError::DECISION_ERROR);
    }
    if score_triggers_eleven_hand(&self.state.score) {
        return Err(EngineError::ELEVEN_ERROR);
    }
    let (available, escalates_from) = match &self.state.pending_raise {
        Some(pending_raise) => (self.PENDING_AVAILABLE(player), PENDING_BASE),
        None => (self.PLAY_AVAILABLE(player), PLAY_BASE),
    };
    if !available {
        return Err(EngineError::AVAILABLE_ERROR);
    }
    let Some(expected) = next_raise_after(escalates_from) else {
        return Err(EngineError::NEXT_ERROR);
    };
    if to != expected {
        return Err(EngineError::TARGET_ERROR);
    }
    self.state.pending_raise = Some(PendingRaise {
        MUTATION_FIELDS
    });
    self.state.last_raised_by = Some(LAST_ASSIGNMENT);
    self.state.next_player = Some(NEXT_ASSIGNMENT);
    Ok(())
"""
ERRORS = {
    "RaiseNotAllowed": ".cannotRaise",
    "InvalidRaiseTarget": ".wrongTarget",
    "ActOutOfTurn": ".outOfTurn",
    "InvalidInitialState": ".invalidState",
}
AVAILABILITY = {"re_raise_available": "reRaiseAvailable h p", "raise_available": "raiseAvailable h p"}
SEATS = {"player": "p", "other_player ( player )": "RustExtracted.otherPlayer p"}
AMOUNTS = {
    "to": "to",
    "expected": "expected",
    "escalates_from": "base",
    "self . state . hand_value": "h.stake.points",
}


def function_body(source: str) -> str:
    stream = [t for t in tokens(source) if not t.startswith(("//", "/*"))]
    signature = tokens(SIGNATURE)
    starts = [
        i + len(signature)
        for i in range(len(stream) - len(signature) + 1)
        if stream[i : i + len(signature)] == signature
    ]
    if len(starts) != 1:
        raise ValueError("expected one supported apply_raise signature")
    start = starts[0]
    depth = 1
    for i in range(start, len(stream)):
        depth += (stream[i] == "{") - (stream[i] == "}")
        if depth == 0:
            return " ".join(stream[start:i])
    raise ValueError("unclosed apply_raise body")


def parse(source: str) -> tuple[dict[str, str], dict[str, str]]:
    identifier = r"[A-Za-z_]\w*"
    seat = r"(?:player|other_player \( player \))"
    amount = r"(?:to|expected|escalates_from|self \. state \. hand_value)"
    field = rf"(?:raised_by : {seat}|to(?: : {amount})?|previous_value : {amount})"
    pattern = re.escape(token_text(GRAMMAR))
    terms = {
        "DECISION_ERROR": identifier,
        "ELEVEN_ERROR": identifier,
        "AVAILABLE_ERROR": identifier,
        "NEXT_ERROR": identifier,
        "TARGET_ERROR": identifier,
        "PENDING_AVAILABLE": identifier,
        "PLAY_AVAILABLE": identifier,
        "PENDING_BASE": r"(?:pending_raise \. to|self \. state \. hand_value)",
        "PLAY_BASE": r"self \. state \. hand_value",
        "MUTATION_FIELDS": rf"{field}(?: , {field})*(?: ,)?",
        "LAST_ASSIGNMENT": seat,
        "NEXT_ASSIGNMENT": seat,
    }
    # Explicit placeholders delimit every expression the grammar translates.
    for label, term in terms.items():
        pattern = pattern.replace(re.escape(label), rf"(?P<{label}>{term})", 1)
    match = re.fullmatch(pattern, function_body(source))
    if match is None:
        raise ValueError("unsupported apply_raise body; review the offer translation")

    parsed = match.groupdict()
    assignments: dict[str, str] = {}
    for assignment in parsed["MUTATION_FIELDS"].removesuffix(" ,").split(" , "):
        name, _, value = assignment.partition(" : ")
        if name in assignments:
            raise ValueError(f"duplicate PendingRaise field: {name}")
        assignments[name] = value or name
    if assignments.keys() != {"raised_by", "to", "previous_value"}:
        raise ValueError("incomplete PendingRaise assignment")
    return parsed, assignments


def translate(source: str) -> str:
    parsed, fields = parse(source)
    errors = {name: ERRORS[parsed[name]] for name in (
        "DECISION_ERROR", "ELEVEN_ERROR", "AVAILABLE_ERROR", "NEXT_ERROR", "TARGET_ERROR"
    )}
    pending_available = AVAILABILITY[parsed["PENDING_AVAILABLE"]]
    play_available = AVAILABILITY[parsed["PLAY_AVAILABLE"]]
    pending_base = {"pending_raise . to": "o.target.points", "self . state . hand_value": "h.stake.points"}[
        parsed["PENDING_BASE"]
    ]
    play_base = "h.stake.points"
    bidder = SEATS[fields["raised_by"]]
    previous = AMOUNTS[fields["previous_value"]]
    proposed = AMOUNTS[fields["to"]]
    last = SEATS[parsed["LAST_ASSIGNMENT"]]
    next_player = SEATS[parsed["NEXT_ASSIGNMENT"]]

    return f"""-- Generated by offer_extract.py from engine.rs::apply_raise.
-- The parser checks the full control flow and reads all mutation operands.
import Truco.RustTransitionEquivalence

namespace Truco.RustOfferCreation

open Engine RustTransitionModel

/-- Stored Rust field values before decoding the validated stake types. -/
structure Mutation where
  bidder : Seat
  previous : Nat
  proposed : Nat
  lastRaiser : Seat
  nextPlayer : Seat

/-- The parsed offer-creation body, when the active-turn guard has passed. -/
def plan (h : Hand) (p : Seat) (to : Nat) : Except Error Mutation :=
  match h.phase with
  | .decision _ => .error {errors['DECISION_ERROR']}
  | _ =>
    if RustExtracted.eleven h.score then .error {errors['ELEVEN_ERROR']} else
    let (available, base) := match h.phase with
      | .pending o => ({pending_available}, {pending_base})
      | _ => ({play_available}, {play_base})
    if !available then .error {errors['AVAILABLE_ERROR']} else
    match RustExtracted.nextRaise base with
    | none => .error {errors['NEXT_ERROR']}
    | some expected =>
      if to ≠ expected then .error {errors['TARGET_ERROR']} else
      .ok ⟨{bidder},{previous},{proposed},{last},{next_player}⟩

/-- Interpret the successful assignments in the typed engine and cache model. -/
def materialize (h : Hand) (c : Caches) (m : Mutation) : Except Error (Hand × Caches) :=
  match stakeOf m.previous, stakeOf m.proposed with
  | some prev, some target =>
    .ok ({{ h with phase := .pending ⟨m.bidder,prev,target⟩, last := some m.lastRaiser }},
         {{ c with next := some m.nextPlayer }})
  | _, _ => .error .invalidState

def applyBody (h : Hand) (c : Caches) (p : Seat) (to : Nat) : Except Error (Hand × Caches) :=
  (plan h p to).bind (materialize h c)

private theorem ladder_decoding (h : Hand) (c : Caches) (p : Seat) (to : Nat) (base : Stake) :
    ((match RustExtracted.nextRaise base.points with
      | none => Except.error Error.cannotRaise
      | some expected => if to ≠ expected then Except.error Error.wrongTarget else
          Except.ok (⟨p,base.points,to,p,RustExtracted.otherPlayer p⟩ : Mutation)).bind
        (materialize h c)) =
    ((match nextStake base with
      | none => Except.error Error.cannotRaise
      | some target => if to ≠ target.points then Except.error Error.wrongTarget else
          Except.ok {{ h with phase := .pending ⟨p,base,target⟩, last := some p }}).map
        (fun g => (g, {{ c with next := some (RustExtracted.otherPlayer p) }}))) := by
  have step (k : Stake) := (show RustExtracted.nextRaise k.points = (k.next.map Stake.points) from by cases k <;> decide)
  simp only [step,nextStake]
  cases base <;> simp [Stake.next,Stake.points,stakeOf,Except.bind,Except.map]
  case one => by_cases e : to = 3 <;> simp [e,materialize,stakeOf,Stake.points]
  case three => by_cases e : to = 6 <;> simp [e,materialize,stakeOf,Stake.points]
  case six => by_cases e : to = 9 <;> simp [e,materialize,stakeOf,Stake.points]
  case nine => by_cases e : to = 12 <;> simp [e,materialize,stakeOf,Stake.points]

/-- The generated body preserves each error and produces exactly the Rust
transition model's projected hand and updated next-player cache. -/
theorem apply_body_eq (h : Hand) (c : Caches) (p : Seat) (to : Nat) :
    applyBody h c p to = (RustTransitionModel.applyRaise h p to).map
      (fun g => (g,updateCaches h c p (.raiseTo to) g)) := by
  unfold applyBody plan RustTransitionModel.applyRaise
  cases ph : h.phase with
  | decision q => rfl
  | play | done =>
    by_cases special : RustExtracted.eleven h.score
    · simp [ph,special,Except.bind,Except.map]
    · by_cases available : raiseAvailable h p
      · simp [ph,special,available,Except.bind,Except.map,updateCaches]
        simpa [Except.bind,Except.map] using ladder_decoding h c p to h.stake
      · simp [ph,special,available,Except.bind,Except.map]
  | pending o =>
    by_cases special : RustExtracted.eleven h.score
    · simp [ph,special,Except.bind,Except.map]
    · by_cases available : reRaiseAvailable h p
      · simp [ph,special,available,Except.bind,Except.map,updateCaches]
        simpa [Except.bind,Except.map] using ladder_decoding h c p to o.target
      · simp [ph,special,available,Except.bind,Except.map]

def apply (h : Hand) (p : Seat) (to : Nat) : Except Error Hand :=
  match ensureActive h p with
  | .error e => .error e
  | .ok () => (applyBody h (cached h) p to).map Prod.fst

/-- Including the active-turn guard, offer creation agrees with Lean's
actual action transition on every valid hand, for every numeric target. -/
theorem apply_eq (h : Hand) (p : Seat) (to : Nat) (v : Valid h) :
    apply h p to = h.step p (.raiseTo to) := by
  rw [← RustTransitionEquivalence.apply_action h p (.raiseTo to) v]
  unfold apply RustTransitionModel.apply
  rw [apply_body_eq]
  cases ensureActive h p <;> simp [Except.map]
  cases RustTransitionModel.applyRaise h p to <;> rfl

end Truco.RustOfferCreation
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE, help="Rust crate source directory")
    parser.add_argument("--write", action="store_true", help="regenerate the Lean module")
    args = parser.parse_args()
    try:
        output = translate((args.source / "engine.rs").read_text())
        if args.write:
            OUTPUT.write_text(output)
        elif not OUTPUT.is_file() or OUTPUT.read_text() != output:
            raise ValueError("generated offer creation differs; inspect translation and regenerate")
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"{error}\n")
    print("Checked apply_raise offer assignments and generated Lean module")


if __name__ == "__main__":
    main()
