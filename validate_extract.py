#!/usr/bin/env python3
"""Restricted translation of the candidate Rust validator's check/control flow.

This parser reads the validator bodies, preserves ordered checks and nested
branches, and emits Lean check lists. Only the audited expressions below are
accepted. Iterator calls and the bounded bidding searches use separately
proved representations. A new Rust expression or control-flow form is an
error, rather than being silently ignored. This is not a full Rust frontend.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
from dataclasses import dataclass

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'truco-engine/crates/truco-engine/src'
OUT = HERE / 'Truco/RustValidationExtracted.lean'


def compact(text: str) -> str:
    return re.sub(r'\s+', '', text)


def clean(text: str) -> str:
    return re.sub(r'//[^\n]*', '', text)


def balanced_end(text: str, start: int, opening: str, closing: str) -> int:
    depth = 1
    i = start + 1
    while i < len(text) and depth:
        if text[i] == opening:
            depth += 1
        elif text[i] == closing:
            depth -= 1
        i += 1
    if depth:
        raise ValueError(f'unbalanced {opening} at {text[start:start+70]}')
    return i


def function_body(source: str, name: str) -> str:
    match = re.search(rf'\bfn {name}\s*\(', source)
    if not match:
        raise ValueError(f'missing Rust function {name}')
    start = source.index('{', match.end())
    return source[start+1:balanced_end(source, start, '{', '}')-1]


@dataclass
class Branch:
    condition: str
    yes: list[Node]
    no: list[Node]


Node = str | Branch


def delimiter(text: str, targets: str) -> int:
    """First listed delimiter outside parentheses, brackets or braces."""
    stack: list[str] = []
    pairs = {'(': ')', '[': ']', '{': '}'}
    for i, ch in enumerate(text):
        if not stack and ch in targets:
            return i
        if ch in pairs:
            stack.append(pairs[ch])
        elif stack and ch == stack[-1]:
            stack.pop()
    return len(text)


def parse_branch(text: str) -> tuple[Branch, str]:
    if not text.startswith('if '):
        raise ValueError('expected an if branch')
    opening = delimiter(text, '{')
    if opening == len(text):
        raise ValueError('missing branch body')
    end = balanced_end(text, opening, '{', '}')
    condition = compact(text[3:opening])
    yes = parse(text[opening+1:end-1])
    rest = text[end:].lstrip()
    no: list[Node] = []
    if rest.startswith('else '):
        rest = rest[5:].lstrip()
        if rest.startswith('if '):
            node, rest = parse_branch(rest)
            no = [node]
        elif rest.startswith('{'):
            end = balanced_end(rest, 0, '{', '}')
            no, rest = parse(rest[1:end-1]), rest[end:]
        else:
            raise ValueError(f'unsupported else: {rest[:70]}')
    return Branch(condition, yes, no), rest


def parse(text: str) -> list[Node]:
    result: list[Node] = []
    while (text := text.strip()):
        if text.startswith('if '):
            node, text = parse_branch(text)
            result.append(node)
        else:
            end = delimiter(text, ';')
            result.append(compact(text[:end]))
            text = text[end+1:]
    return result


# Explicit typed representation adapters for the Rust expressions. These cover
# only normalized Hand values, with invalid seat/stake/phase encodings excluded.
# The source is parsed structurally, and each expression must match a reviewed
# adapter exactly. Branch/statement order is taken from the Rust source.
PREDICATES = {
    'score_winner(&state.score).is_some()': 'scoreWinner h.score ≠ none',
    'both_players_on_eleven(&state.score)': 'bothEleven h.score = true',
    'state.hand_value!=starting_hand_value(&state.score)': 'h.stake.points ≠ startingValue h.score',
    'state.pending_decision.is_some()': 'decision h ≠ none',
    'score_triggers_eleven_hand(&state.score)&&(state.pending_raise.is_some()||state.last_raised_by.is_some())': 'RustExtracted.eleven h.score = true ∧ (pending h ≠ none ∨ h.last ≠ none)',
    'eleven_hand_decision_player(&state.score).is_some()': 'decisionPlayer h.score ≠ none',
    'state.hand_value!=expected_value': 'h.stake.points ≠ expected_value',
    'state.current_round.leader!=expected_leader': 'leader ≠ expected_leader',
    'play.player!=state.current_round.leader': 'play.player ≠ leader',
    '!raise_value_reachable_from(state.hand_value,pending_raise.previous_value)': '¬ (h.stake.points ≤ pending_raise.previous.points)',
    'state.last_raised_by!=Some(pending_raise.raised_by)': 'h.last ≠ some pending_raise.bySeat',
    'pending_raise.to!=expected_to': 'some pending_raise.target.points ≠ expected_to',
    'state.hand_value==1': 'h.stake = .one',
    'state.last_raised_by.is_some()': 'h.last ≠ none',
    'state.last_raised_by.is_none()&&!score_triggers_eleven_hand(&state.score)': 'h.last = none ∧ RustExtracted.eleven h.score = false',
    'decision.player!=expected_decision_player||!state.completed_rounds.is_empty()||!state.current_round.plays.is_empty()': 'some choice ≠ expected_decision_player ∨ h.rounds ≠ [] ∨ h.lead ≠ none',
    '!live_bidding_reachable(state)': '¬ bareLiveBidding h',
    'decide_hand_winner(&state.completed_rounds,first_round_leader(state.dealer,&state.completed_rounds),).is_some()': 'originalWinner h h.rounds ≠ none',
    'state.next_player!=expected_next_player': 'next ≠ expected_next_player',
    '!is_player(hand_winner)||state.next_player.is_some()': 'next ≠ none',
    'state.pending_decision.is_some()||state.pending_raise.is_some()': 'decision h ≠ none ∨ pending h ≠ none',
    'resolved_winner!=hand_winner||!state.current_round.plays.is_empty()': 'resolved_winner ≠ hand_winner ∨ h.lead ≠ none',
    '!finished_bidding_reachable(state,hand_winner)': '¬ finishedBidding h hand_winner',
    'match_winner!=score_winner(&state.score)': 'winner ≠ scoreWinner h.score',
    'score_winner(&state.score).is_some()||match_winner.is_some()': 'scoreWinner h.score ≠ none ∨ winner ≠ none',
    'score.zero>MATCH_TARGET||score.one>MATCH_TARGET||(score.zero==MATCH_TARGET&&score.one==MATCH_TARGET)': 'h.score true > 12 ∨ h.score false > 12 ∨ (h.score true = 12 ∧ h.score false = 12)',
    '!RAISE_LADDER.contains(&state.hand_value)': 'False',
    'state.completed_rounds.len()>3||state.current_round.plays.len()>1': 'h.rounds.length > 3',
    'state.pending_decision.is_some()&&state.pending_raise.is_some()': 'decision h ≠ none ∧ pending h ≠ none',
    'state.completed_rounds.iter().any(|round|!valid_completed_round_history(round,state))': '¬ (∀ r ∈ h.rounds, roundContent h.turnup.rank r)',
    'state.completed_rounds.len()==3&&decide_hand_winner(&state.completed_rounds[..2],state.completed_rounds[0].leader,).is_some()': '¬ prefixCheck h',
    'first_round_plays.iter().any(|play|matches!(play.visibility,Visibility::Down))': '¬ (∀ play ∈ first_round_plays, play.down = false)',
    'has_duplicate_physical_cards(state)||has_duplicate_card_ids(state)': '¬ (h.turnup :: (physicalCards h).map Held.face).Nodup ∨ ¬ ((physicalCards h).map Held.id).Nodup',
}

OPTIONS = {
    'letSome(play)=state.current_round.plays.first()': ('play', 'h.lead'),
    'letSome(pending_raise)=&state.pending_raise': ('pending_raise', 'pending h'),
    'letSome(decision)=&state.pending_decision': ('choice', 'decision h'),
    'letSome(resolved_winner)=decide_hand_winner(&state.completed_rounds,first_round_leader(state.dealer,&state.completed_rounds),)': ('resolved_winner', 'originalWinner h h.rounds'),
    'letSome(winner)=hand_winner': ('hand_winner', 'h.winner'),
}

# Let statements are emitted in their original scope. `ok_or` becomes an
# optional value followed by its own generated presence check.
BINDINGS = {
    'letexpected_value=ifstate.pending_decision.is_some(){INITIAL_HAND_VALUE}else{ELEVEN_AUTO_HAND_VALUE}': ('expected_value', 'if decision h ≠ none then 1 else 3', False),
    'letexpected_leader=expected_round_leader(state.dealer,&state.completed_rounds)': ('expected_leader', 'expectedLeader h.dealer h.rounds', False),
    'letexpected_to=next_raise_after(pending_raise.previous_value).ok_or(EngineError::InvalidInitialState)?': ('expected_to', 'nextRaise pending_raise.previous.points', True),
    'letexpected_decision_player=eleven_hand_decision_player(&state.score).ok_or(EngineError::InvalidInitialState)?': ('expected_decision_player', 'decisionPlayer h.score', True),
    'letexpected_next_player=ifletSome(decision)=&state.pending_decision{Some(decision.player)}elseifletSome(pending_raise)=&state.pending_raise{Some(other_player(pending_raise.raised_by))}elseifstate.current_round.plays.is_empty(){Some(state.current_round.leader)}else{Some(other_player(state.current_round.plays[0].player))}': ('expected_next_player', 'nextFromFields h leader', False),
    'letfirst_round_plays=state.completed_rounds.first().map_or(state.current_round.plays.as_slice(),|round|{round.plays.as_slice()})': ('first_round_plays', '(h.rounds.head?.map Round.plays).getD h.lead.toList', False),
}

CALLS = {
    'validate_score(&state.score)?': 'scoreChecks h',
    'validate_shared_normalized_state(state)?': 'sharedChecks h',
    'validate_round_leader_chain(state)?': '[(leaders (!h.dealer) h.rounds, .invalidState)]',
    'validate_card_counts(state)?': '[(∀ p, countCheck h p, .invalidState)]',
    'validate_normalized_state(state)?': 'liveChecks h leader next',
    'validate_finished_normalized_state(state,winner,match_winner)': 'finishedChecks h leader next winner hand_winner',
}

ERRORS = {'returnErr(EngineError::InvalidInitialState)': '.invalidState',
          'returnErr(EngineError::HandAlreadyDecided)': '.handOver'}


def emit(nodes: list[Node]) -> str:
    if not nodes:
        return '[]'
    node, tail = nodes[0], nodes[1:]
    rest = emit(tail)
    if isinstance(node, str):
        if node in BINDINGS:
            name, value, checked = BINDINGS[node]
            if checked:
                rest = f'([({name} ≠ none, .invalidState)] ++ ({rest}))'
            return f'(let {name} := {value}; {rest})'
        if node in CALLS:
            head = CALLS[node]
        elif node in ERRORS:
            head = f'[(False, {ERRORS[node]})]'
        elif node == 'Ok(())':
            head = '[]'
        else:
            raise ValueError(f'unsupported Rust statement: {node}')
    elif node.condition in OPTIONS:
        name, value = OPTIONS[node.condition]
        head = f'(match {value} with | some {name} => {emit(node.yes)} | none => {emit(node.no)})'
    elif node.condition in PREDICATES:
        cond = PREDICATES[node.condition]
        if len(node.yes) == 1 and isinstance(node.yes[0], str) and node.yes[0] in ERRORS and not node.no:
            head = f'[(¬ ({cond}), {ERRORS[node.yes[0]]})]'
        else:
            head = f'(if {cond} then {emit(node.yes)} else {emit(node.no)})'
    else:
        raise ValueError(f'unsupported Rust condition: {node.condition}')
    return f'{head} ++ {rest}' if rest != '[]' else head


HEADER = '''-- Generated by validate_extract.py. Do not edit.
import Truco.ValidatorEquivalence

namespace Truco.RustValidationExtracted
open Engine RustExtracted RustValidator

abbrev Check := Prop × Error

def pending (h : Hand) : Option Offer :=
  match h.phase with | .pending o => some o | _ => none

def decision (h : Hand) : Option Seat :=
  match h.phase with | .decision p => some p | _ => none

def leaders : Seat → List Round → Prop
  | _, [] => True
  | p, r :: rest => r.leader = p ∧ leaders (r.winner.getD r.leader) rest

def nextFromFields (h : Hand) (leader : Seat) : Option Seat :=
  match decision h with
  | some p => some p
  | none => match pending h with
    | some o => some (otherPlayer o.bySeat)
    | none => match h.lead with
      | none => some leader
      | some a => some (otherPlayer a.player)

/-- Direct model of the Rust live bidding iterator, before the outer checks. -/
def bareLiveBidding (h : Hand) : Prop :=
  match h.phase with
  | .decision _ => True
  | .pending o => RustExtracted.eleven h.score = false ∧
    ∃ last ∈ accepted h true, offer h last o.previous o.target o.bySeat
  | _ => h.last ∈ accepted h (!RustExtracted.eleven h.score)

'''


def definition(name: str, args: str, nodes: list[Node]) -> str:
    return f'noncomputable def {name} {args} : List Check := by\n  classical\n  exact {emit(nodes)}\n\n'


def generate(source: str) -> str:
    nodes = {name: parse(function_body(source, name)) for name in [
        'validate_score', 'validate_shared_normalized_state', 'validate_normalized_state',
        'validate_finished_normalized_state', 'validate_exported_normalized_state']}
    # Typed winner seats always pass this guard. ReviewAudit proves the specialization.
    guard = Branch('match_winner.is_some_and(|player|!is_player(player))',
                   ['returnErr(EngineError::InvalidInitialState)'], [])
    exported = nodes['validate_exported_normalized_state']
    if not exported or exported.pop(0) != guard:
        raise ValueError('expected raw winner seat check before board validation')
    live = nodes['validate_normalized_state']
    handover = [i for i, n in enumerate(live) if isinstance(n, Branch) and n.yes == ['returnErr(EngineError::HandAlreadyDecided)']]
    if len(handover) != 1:
        raise ValueError('expected exactly one hand-over check in the live validator')
    pos = handover[0]
    if live[0] != 'validate_shared_normalized_state(state)?':
        raise ValueError('expected shared validation first')
    text = HEADER
    text += definition('scoreChecks', '(h : Hand)', nodes['validate_score'])
    text += definition('sharedChecks', '(h : Hand)', nodes['validate_shared_normalized_state'])
    text += definition('livePrechecks', '(h : Hand) (leader : Seat)', live[1:pos])
    text += definition('liveVerdictChecks', '(h : Hand)', live[pos:pos+1])
    text += definition('liveNextChecks', '(h : Hand) (leader : Seat) (next : Option Seat)', live[pos+1:])
    text += 'noncomputable def liveChecks (h : Hand) (leader : Seat) (next : Option Seat) : List Check :=\n  sharedChecks h ++ livePrechecks h leader ++ liveVerdictChecks h ++ liveNextChecks h leader next\n\n'
    text += definition('finishedChecks', '(h : Hand) (leader : Seat) (next winner : Option Seat) (hand_winner : Seat)', nodes['validate_finished_normalized_state'])
    text += definition('exportedChecks', '(h : Hand) (leader : Seat) (next winner : Option Seat)', nodes['validate_exported_normalized_state'])
    return text + 'end Truco.RustValidationExtracted\n'


def link_helpers(model: str) -> str:
    """Instantiate ordered checks with the actual generated helper computations."""
    body = model[model.index("noncomputable def scoreChecks"):model.index("end Truco.RustValidationExtracted")]
    for abstract, concrete in (
        ("leaders (!h.dealer) h.rounds", "RustBoardExtracted.checkLeaders h = true"),
        ("∀ p, countCheck h p", "RustBoardExtracted.checkCounts h = true"),
        ("roundContent h.turnup.rank r", "RustBoardExtracted.roundValid h.turnup.rank r = true"),
        ("(h.turnup :: (physicalCards h).map Held.face).Nodup", "(RustBoardExtracted.duplicateFaces h = false)"),
        ("((physicalCards h).map Held.id).Nodup", "(RustBoardExtracted.duplicateIds h = false)"),
        ("bareLiveBidding h", "(RustBiddingExtracted.live h = true)"),
        ("finishedBidding h hand_winner", "(RustBiddingExtracted.finished h hand_winner = true)"),
        ("h.stake.points ≤ pending_raise.previous.points",
         "RustMatchImport.walk pending_raise.previous.points raiseLadder.length (some h.stake.points) = some true"),
    ):
        if abstract not in body:
            raise ValueError(f"missing validator helper {abstract}")
        body = body.replace(abstract, concrete)
    return """-- Generated by validate_extract.py with extracted helper implementations.
import Truco.RustValidationExtracted
import Truco.RustBoardExtracted
import Truco.RustBiddingEquivalence
import Truco.RustMatchImport

namespace Truco.RustLinkedChecks
open Engine RustExtracted RustValidator
open RustValidationExtracted (Check decision pending nextFromFields)

""" + body + "end Truco.RustLinkedChecks\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=SOURCE)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    generated = generate(clean((args.source / 'validation.rs').read_text()))
    helpers = OUT.with_name("RustLinkedChecks.lean")
    linked = link_helpers(generated)
    if args.write:
        helpers.write_text(linked)
        OUT.write_text(generated)
    elif helpers.read_text() != linked:
        raise SystemExit("linked validator checks differ")
    elif not OUT.exists() or OUT.read_text() != generated:
        raise SystemExit('validator extraction differs; review and use --write')
    print('Rust validator control-flow extraction checked.')


if __name__ == '__main__':
    main()
