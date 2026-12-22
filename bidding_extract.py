#!/usr/bin/env python3
"""Extract candidate-only historical bidding helpers into typed Lean.

The Rust Vec loops become list iteration. The pending ladder while-loop
uses the number of ladder edges as fuel; the Lean equivalence proves it
stabilizes on all typed stakes. The outer score loop uses the parsed range.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

from rust_extract import HERE, SOURCE, checked_source, expect_match, function_body, rust_constants, seat
from validator_extract import SOURCE_HASHES

OUTPUT = HERE / 'Truco/RustBiddingExtracted.lean'


def translate(source: dict[str, str]) -> str:
    rust = re.sub(r'//[^\n]*', '', source['validation.rs'])
    constants = rust_constants(source)
    def body(name: str, signature: str) -> str:
        text = function_body(rust,name,signature)
        return re.sub(r'\s*\.\s*', '.', text)
    def number(name: str) -> str:
        return constants[name]

    accepted = body('accepted_raisers',r'state: &GameState, raises_allowed: bool\) -> Vec<Option<Player>>')
    special, initial, a,b, modulus,remainder = expect_match(
        r'if !raises_allowed \{ return if state.hand_value == (\w+) \{ vec!\[None\] \} else \{ vec!\[\] \}; \} '
        r'if state.hand_value == (\w+) \{ return vec!\[None\]; \} '
        r'if !state.completed_rounds.is_empty\(\) \|\| !state.current_round.plays.is_empty\(\) \{ return vec!\[Some\(([01])\), Some\(([01])\)\]; \} '
        r'let steps = RAISE_LADDER.iter\(\).position\(\|&value\| value == state.hand_value\).expect\("stake was validated before bidding reachability"\); '
        r'let opener = state.current_round.leader; vec!\[Some\(if steps % ([0-9]+) == ([0-9]+) \{ opener \} else \{ other_player\(opener\) \}\)\]',accepted).groups()

    pending = body('pending_offers',r'value: u8, last_raiser: Option<Player>, actor: Player\) -> Vec<\(u8, u8, Player\)>')
    x,y,z,increment = expect_match(
        r'let mut offers = Vec::new\(\); if last_raiser == Some\(actor\) \{ return offers; \} '
        r'let mut previous = value; let mut bidder = actor; '
        r'while let Some\(next\) = next_raise_after\(previous\) \{ '
        r'offers.push\(\((previous|next), (previous|next), (bidder)\)\); previous = next; '
        r'bidder = (other_player\(bidder\)|bidder); \} offers',pending).groups()
    if x == y:
        raise ValueError('unsupported duplicate offer fields')
    stepper = 'otherPlayer bidder' if increment == 'other_player(bidder)' else 'bidder'
    ladder = re.search(r'const RAISE_LADDER: \[u8; ([0-9]+)\]',source['lib.rs'])
    if ladder is None or int(ladder[1]) < 1:
        raise ValueError('unsupported ladder length')
    fuel = int(ladder[1]) - 1

    ordinary = body('ordinary_turn',r'state: &GameState\) -> Player')
    move = expect_match(r'state.current_round.plays.first\(\).map_or\(state.current_round.leader, \|play\| (other_player\(play.player\)|play.player)\)',ordinary)[1]
    actor = 'otherPlayer play.player' if move.startswith('other_player') else 'play.player'

    live = body('live_bidding_reachable',r'state: &GameState\) -> bool')
    return_decision, live_neg, live_fields = expect_match(
        r'if state.pending_decision.is_some\(\) \{ return (true|false); \} '
        r'let raises_allowed = (!?)score_triggers_eleven_hand\(&state.score\); let actor = ordinary_turn\(state\); '
        r'accepted_raisers\(state, raises_allowed\).into_iter\(\).any\(\|last_raiser\| match &state.pending_raise \{ '
        r'Some\(pending\) => \{ raises_allowed && pending_offers\(state.hand_value, last_raiser, actor\).contains\(&\( (pending.\w+, pending.\w+, pending.\w+), \)\) \} '
        r'None => last_raiser == state.last_raised_by, \}\)', live).groups()
    fields = {'pending.previous_value':'o.previous.points','pending.to':'o.target.points','pending.raised_by':'o.bySeat'}
    live_tuple = ', '.join(fields[f] for f in live_fields.split(', '))

    finished = body('finished_bidding_reachable',r'state: &GameState, winner: Player\) -> bool')
    code = expect_match(
        r'let \(winner_score, loser_score\) = if winner == ([01]) \{ \(state.score.(zero|one), state.score.(zero|one)\) \} else \{ \(state.score.(zero|one), state.score.(zero|one)\) \}; '
        r'if loser_score >= (\w+) \{ return false; \} '
        r'let resolved = decide_hand_winner\(\s*&state.completed_rounds,\s*first_round_leader\(state.dealer, &state.completed_rounds\),\s*\).is_some\(\); '
        r'let actor = ordinary_turn\(state\); for prior_winner_score in ([0-9]+)\.\.(\w+) \{ '
        r'let prior_score = if winner == ([01]) \{ Score \{ zero: (\w+), one: (\w+), \} \} else \{ Score \{ zero: (\w+), one: (\w+), \} \}; '
        r'let award_matches = \|award: u8\| \(prior_winner_score \+ award\).min\((\w+)\) == winner_score; '
        r'if !resolved && state.completed_rounds.is_empty\(\) && state.current_round.plays.is_empty\(\) && '
        r'eleven_hand_decision_player\(&prior_score\) == Some\(other_player\(winner\)\) && state.hand_value == (\w+) && award_matches\((\w+)\) \{ return true; \} '
        r'let raises_allowed = (!?)score_triggers_eleven_hand\(&prior_score\); '
        r'for last_raiser in accepted_raisers\(state, raises_allowed\) \{ '
        r'if \(resolved \|\| actor != winner\) && last_raiser == state.last_raised_by && award_matches\(state.hand_value\) \{ return true; \} '
        r'if !resolved && raises_allowed \{ for \(previous_value, _, bidder\) in pending_offers\(state.hand_value, last_raiser, actor\) \{ '
        r'let terminal_raiser = \(state.hand_value != (\w+)\).then_some\(bidder\); '
        r'if bidder == winner && terminal_raiser == state.last_raised_by && award_matches\(previous_value\) \{ return true; \} \} \} \} \} false',finished)
    (w_tag,w0,l0,w1,l1,limit,start,end,p_tag,p00,p01,p10,p11,cap,decision_stake,decision_award,neg,terminal_stake)=code.groups()
    if start != '0':
        raise ValueError('nonzero range not supported')
    # The field selector and prior-score assignments are checked exactly, then
    # lowered to the typed score function at the selected winning seat.
    if (w_tag,w0,l0,w1,l1,p_tag,p00,p01,p10,p11) != ('0','zero','one','one','zero','0','prior_winner_score','loser_score','loser_score','prior_winner_score'):
        raise ValueError('unsupported score field selector')

    return f'''-- Generated by bidding_extract.py from candidate validation.rs.
import Truco.RustTransitionModel

namespace Truco.RustBiddingExtracted
open Engine RustExtracted

def accepted (h : Hand) (allowed : Bool) : List (Option Seat) :=
  if !allowed then if h.stake.points = {number(special)} then [none] else []
  else if h.stake.points = {number(initial)} then [none]
  else if !h.rounds.isEmpty || h.lead.isSome then [some {seat(a)},some {seat(b)}]
  else
    let steps := (raiseLadder.idxOf? h.stake.points).getD 0
    let opener := RustTransitionModel.ordinaryLeader h
    [some (if steps % {modulus} = {remainder} then opener else otherPlayer opener)]

def offerLoop (previous : Nat) (bidder : Seat) : Nat → List (Nat × Nat × Seat)
  | 0 => []
  | fuel + 1 => match nextRaise previous with
    | none => []
    | some next => ({x},{y},{z}) :: offerLoop next ({stepper}) fuel

def pendingOffers (value : Nat) (last : Option Seat) (actor : Seat) : List (Nat × Nat × Seat) :=
  if last = some actor then [] else offerLoop value actor {fuel}

def ordinaryTurn (h : Hand) : Seat :=
  (h.lead.map (fun play => {actor})).getD (RustTransitionModel.ordinaryLeader h)

def live (h : Hand) : Bool :=
  match h.phase with
  | .decision _ => {return_decision}
  | _ =>
    let allowed := {live_neg}RustExtracted.eleven h.score
    let actor := ordinaryTurn h
    (accepted h allowed).any fun last =>
      match h.phase with
      | .pending o => allowed && (pendingOffers h.stake.points last actor).contains ({live_tuple})
      | _ => last == h.last

def finished (h : Hand) (w : Seat) : Bool :=
  if h.score (!w) ≥ {number(limit)} then false else
  let resolved := (RustExtracted.winner (RustExtracted.firstLeader h.dealer h.rounds) (h.rounds.map Round.winner)).isSome
  let actor := ordinaryTurn h
  (List.range {number(end)}).any fun prior =>
    let priorScore := replace h.score w prior
    let awardMatches := fun award : Nat => min {number(cap)} (prior + award) == h.score w
    (!resolved && h.rounds.isEmpty && h.lead.isNone &&
      decisionPlayer priorScore == some (otherPlayer w) && h.stake.points == {number(decision_stake)} && awardMatches {number(decision_award)}) ||
    let allowed := {neg}RustExtracted.eleven priorScore
    (accepted h allowed).any fun last =>
      ((resolved || actor != w) && last == h.last && awardMatches h.stake.points) ||
      (!resolved && allowed && (pendingOffers h.stake.points last actor).any fun (previous,_,bidder) =>
        let terminal := if h.stake.points != {number(terminal_stake)} then some bidder else none
        bidder == w && terminal == h.last && awardMatches previous)

end Truco.RustBiddingExtracted
'''


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,default=SOURCE)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    try:
        if sha256((args.source/'validation.rs').read_bytes()).hexdigest() != SOURCE_HASHES['validation.rs']:
            raise ValueError('candidate validation.rs fingerprint changed')
        output=translate(checked_source(args.source))
        if args.write:
            OUTPUT.write_text(output)
        elif OUTPUT.read_text() != output:
            raise ValueError('generated RustBiddingExtracted.lean is stale')
    except (OSError,ValueError,KeyError) as error:
        parser.exit(1,f'bidding extraction failed: {error}\n')
    print('Checked candidate historical bidding extraction')

if __name__ == '__main__':
    main()
