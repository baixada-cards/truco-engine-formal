#!/usr/bin/env python3
"""Restricted, source-linked translation for the pure Rust rules fragment.

This is deliberately not a general Rust frontend. A byte-for-byte allowlist
covers the modules defining the fragment's functions, types, and imports.
Their match tables and score, raise, leader and award helper bodies are
parsed mechanically. The round-counting outcome is lowered from its let/if/return syntax.
Card comparison uses reviewed translations in the template below. The engine, action
and error fingerprints also guard the reviewed transition model in
Truco/RustTransitionModel.lean. Changing *any* of the
allowlisted files requires reviewing the source and translation together.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'truco-engine/crates/truco-engine/src'
OUTPUT = HERE / 'Truco/RustExtracted.lean'

# Source fingerprints at 894d8e24759b3a1d60c359e0ff3a32e00e296da4.
SOURCE_HASHES = {
    'cards.rs': 'aa2316e7acf181d77fc1f0b8e7c27d87f9cfa336cbe07de20040374bebcbce25',
    'rules.rs': '91b9a5e3ee170f44f80c690ab8864e6ad61f46bc4e03e868ed3513cf14a95032',
    'state.rs': 'fb094402d7c8783eb8ec9b64efb1409e3d664709befb33963bac0f1cf5900eea',
    'lib.rs': '443d76d7cac5fdf90089a9bf4fc92ef870e0bc9bf2c48947806be6daa4932971',
    'engine.rs': 'fed531b765d19baad29dbc5ce81f98c96e211386eca682e0522653200677e92d',
    'actions.rs': '59a751a4028a3c39a54f64a094ee88c177cc958c7c7b2f12d96ac7febb5ac6ba',
    'error.rs': '31dfdad755d3c2659ac460acb8cdf0f3b9053342a27c85f35936bb2cf1532f6b',
}

# The dedicated review branch changes engine views and import/validation entry
# points; all covered action, query and cache mutation bodies are identical.
ADDITIONAL_SOURCE_HASHES = {
    'engine.rs': {'43eea0d24ddc4af80e310250d52bd5af2cd82a8acd738e4f84529c60e8049630'},
}

# Exact reviewed source functions for Truco/RustTransitionModel.lean.
TRANSITION_FUNCTION_HASHES = {
    'new_hand': '4276b8cfbde5035187a8bf6e84070227b2dd9dc6c9592976d7be46858364deda',
    'legal_actions': '3214314f153b95987331bd2542ee3ca891644049e01e13394a5c7eb375935548',
    'strategic_legal_actions': 'cd9afa726ef20048678e6cefc90833b5c07dc615a5f6e472bcb3362fa2fb8f7a',
    'apply_action': '9cc137415fa128c27ab123ec1a976c7ec37b951042fc4a17848800221ec64471',
    'ensure_active_turn': '17f475a55d1fb3f5ddd57726f8fe9642ab1d26cafeb4ef1bfe490f9642d5e401',
    'hidden_play_allowed': '18dd46883ae7a36aebe9a04f3f48649fe7a0061c809b3997730d8ba6f9e71ac8',
    'raise_available': 'ff2e4684926f11ba03de91f9f9b5f384b00f2c7df959ef6c91d80956aa38cfa2',
    're_raise_available': 'bfcad53748648d4818cfe969c63163aa4d122bd9ed94b1d26b7f457ca378c096',
    'apply_play': 'f680d9333b1ec9832311af37fd6f537fac2fede310b4c238ebf020e8b7361e39',
    'apply_raise': '37e60a8bd8aa0f7675e01d36bf52bf4fd655fe1e1d375364a61ed50ea65011b3',
    'apply_accept_raise': '6c5440d3f057e37a903467ae4a97716d4bba16bea1c55228ea5796b717538be3',
    'apply_fold': '58d118544f05a93aa5b2532f8df9b2b4baddaaa5ecc41e5ea55033b956f3c625',
    'apply_accept_eleven': '87f6b0df8e21f0f9466d5e94f1b8908ae2b69981cb8e2efdca916fca2733b660',
    'apply_fold_eleven': '3e6861bc093506ac07bf2809c99b51ea975ba0e4482e6cd8cbfcbf451ecd1147',
    'apply_concede_hand': '836a23736b4aa29822dc9522df352f7dd2a9c3bf063842fd07526228df40f790',
    'resolve_round': 'e341c2b088572cbae67034cc913b32a420e58abaa7d4f2b57eb75e094666e8b2',
    'end_hand': '521f9e5251f305e6c7820bfa0970a1f0acd48d4500d64fe583e6b8ebee765ecd',
    'filter_strategic_actions': 'bc4cd1c699a0ebbf7febe03659f6f8f30780fe868b072af8c92e4d3e521d8ef7',
}


def checked_source(path: Path) -> dict[str, str]:
    result = {}
    for name, expected in SOURCE_HASHES.items():
        data = (path / name).read_bytes()
        accepted = {expected} | ADDITIONAL_SOURCE_HASHES.get(name, set())
        if hashlib.sha256(data).hexdigest() not in accepted:
            raise ValueError(f'{name} has changed; review the translation before updating its fingerprint')
        result[name] = data.decode('utf-8')
    result['validation.rs'] = (path / 'validation.rs').read_text()
    check_transition_sources(result)
    return result


def variants(source: str, ty: str) -> list[str]:
    match = re.search(rf'pub enum {ty} \{{([^}}]*)\}}', source)
    if match is None:
        raise ValueError(f'unsupported enum {ty}')
    body = re.sub(r'#\[[^\]]*\]', '', match[1])
    if not re.fullmatch(r'\s*(?:[A-Z][A-Za-z]*,\s*)+', body):
        raise ValueError(f'unsupported variants of {ty}')
    return re.findall(r'[A-Z][A-Za-z]*', body)


def match_table(source: str, method: str, ty: str, return_enum: bool) -> list[int]:
    domain = variants(source, ty)
    output_pattern = r'Self::([A-Z][A-Za-z]*)' if return_enum else r'([0-9]+)'
    return_type = 'Self' if return_enum else 'usize'
    pattern = rf'pub fn {method}\(self\) -> {return_type} \{{\s*match self \{{([^}}]*)\}}\s*\}}'
    match = re.search(pattern, source)
    if match is None:
        raise ValueError(f'unsupported function {method}')
    arm = rf'Self::([A-Z][A-Za-z]*)\s*=>\s*{output_pattern}\s*,'
    if not re.fullmatch(rf'\s*(?:{arm}\s*)+', match[1]):
        raise ValueError(f'unsupported match in {method}')
    arms = re.findall(arm, match[1])
    table = dict(arms)
    if len(arms) != len(domain) or set(table) != set(domain):
        raise ValueError(f'nonexhaustive or repeated match arm in {method}')
    return [domain.index(table[name]) if return_enum else int(table[name]) for name in domain]


def require_function(source: str, expected: str) -> None:
    """Check the exact signature and body of a manually translated function.

    Fingerprints additionally guard the surrounding context, so this is an
    extra guard when reviewing a fingerprint change for an unrelated function.
    Whitespace is irrelevant in the accepted functions (none contains strings).
    """
    def compact(text: str) -> str:
        return re.sub(r'\s+', '', text)

    if compact(source).count(compact(expected)) != 1:
        signature = expected.split('{', 1)[0].strip()
        raise ValueError(f'unsupported translation of {signature}')


def check_transition_sources(source: dict[str, str]) -> None:
    """Guard both the full source context and each translated function body.

    The enclosing module fingerprints are checked first and ensure this simple
    balanced-brace extractor only receives the reviewed Rust syntax.
    """
    engine = source['engine.rs']
    for name, expected in TRANSITION_FUNCTION_HASHES.items():
        starts = list(re.finditer(rf'\bfn {name}\(', engine))
        if len(starts) != 1:
            raise ValueError(f'missing or repeated transition function {name}')
        start = starts[0].start()
        pos = engine.index('{', starts[0].end()) + 1
        depth = 1
        while depth and pos < len(engine):
            depth += (engine[pos] == '{') - (engine[pos] == '}')
            pos += 1
        if depth or hashlib.sha256(engine[start:pos].encode()).hexdigest() != expected:
            raise ValueError(f'covered transition function {name} changed')
    require_function(source['validation.rs'], """
        pub(crate) fn player_hand_mut(
            state: &mut GameState,
            player: Player,
        ) -> &mut smallvec::SmallVec<[Card; 3]> {
            match player {
                0 => &mut state.hands.zero,
                1 => &mut state.hands.one,
                _ => unreachable!("player ids are validated to 0|1 before hand access"),
            }
        }
    """)


def check_translated_functions(source: dict[str, str]) -> None:
    require_function(source['cards.rs'], """
        pub fn is_manilha(&self, turnup: &Turnup) -> bool {
            self.rank == turnup.rank.next_for_manilha()
        }
    """)
    require_function(source['rules.rs'], """
        fn compare_face_up_cards(turnup: &Turnup, first: &Card, second: &Card) -> Ordering {
            let first_is_manilha = first.is_manilha(turnup);
            let second_is_manilha = second.is_manilha(turnup);
            match (first_is_manilha, second_is_manilha) {
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
                (true, true) => first.suit.manilha_strength().cmp(&second.suit.manilha_strength()),
                (false, false) => first.rank.index().cmp(&second.rank.index()),
            }
        }
    """)
    require_function(source['rules.rs'], """
        pub(crate) fn compare_plays(
            turnup: &Turnup,
            first: &PlayedCard,
            second: &PlayedCard,
        ) -> Option<Player> {
            match (first.visibility, second.visibility) {
                (Visibility::Down, Visibility::Down) => None,
                (Visibility::Down, Visibility::Up) => Some(second.player),
                (Visibility::Up, Visibility::Down) => Some(first.player),
                (Visibility::Up, Visibility::Up) => {
                    match compare_face_up_cards(turnup, &first.card, &second.card) {
                        Ordering::Greater => Some(first.player),
                        Ordering::Less => Some(second.player),
                        Ordering::Equal => None,
                    }
                }
            }
        }
    """)



def lean_list(values: list[int]) -> str:
    return '[' + ', '.join(map(str, values)) + ']'




def function_body(source: str, name: str, signature: str) -> str:
    """Extract a checked signature and balanced body in the accepted subset."""
    start = re.search(rf'\bfn {name}\({signature}\s*\{{', source)
    if start is None:
        raise ValueError(f'unsupported signature for {name}')
    depth = 1
    pos = start.end()
    while depth and pos < len(source):
        depth += (source[pos] == '{') - (source[pos] == '}')
        pos += 1
    if depth:
        raise ValueError(f'unclosed body of {name}')
    return ' '.join(source[start.end():pos - 1].split())


def expect_match(pattern: str, value: str) -> re.Match[str]:
    match = re.fullmatch(pattern, value)
    if match is None:
        raise ValueError(f'unsupported Rust expression: {value}')
    return match


def rust_constants(source: dict[str, str]) -> dict[str, str]:
    result = {}
    for name, module in [('MATCH_TARGET', 'lib.rs'), ('INITIAL_HAND_VALUE', 'lib.rs'),
                         ('ELEVEN_AUTO_HAND_VALUE', 'rules.rs')]:
        match = re.search(rf'const {name}: u8 = ([0-9]+);', source[module])
        if match is None or int(match[1]) > 255:
            raise ValueError(f'unsupported u8 constant {name}')
        result[name] = match[1]
    alias = re.search(r'const ELEVEN_FOLD_AWARD: u8 = (\w+);', source['rules.rs'])
    if alias is None or alias[1] not in result:
        raise ValueError('unsupported eleven fold award')
    result['ELEVEN_FOLD_AWARD'] = result[alias[1]]
    return result


def seat(n: str) -> str:
    if n not in ('0', '1'):
        raise ValueError(f'invalid seat literal {n}')
    return 'true' if n == '0' else 'false'


def score_test(expr: str, constants: dict[str, str]) -> str:
    # Rust's || has lower precedence than &&. These are pure Boolean expressions.
    for operator in ('||', '&&'):
        if f' {operator} ' in expr:
            return '(' + f' {operator} '.join(score_test(part, constants)
                                               for part in expr.split(f' {operator} ')) + ')'
    field, operator, value = expect_match(r'score\.(zero|one) (==|>=) (\w+)', expr).groups()
    number = constants.get(value, value)
    if not number.isdecimal():
        raise ValueError(f'unknown score operand {value}')
    return f'decide (s {seat("0" if field == "zero" else "1")} {"=" if operator == "==" else "≥"} {number})'


def option_seat(expr: str) -> str:
    if expr == 'None':
        return 'none'
    return f'some {seat(expect_match(r"Some\(([01])\)", expr)[1])}'


def score_branches(body: str, constants: dict[str, str]) -> str:
    if not body.startswith('if '):
        return option_seat(body)
    condition, yes, no = expect_match(r'if (.*?) \{ ([^{}]+) \} else (.*)', body).groups()
    alternative = no[2:-2] if no.startswith('{ ') and no.endswith(' }') else no
    return f'if {score_test(condition, constants)} then {option_seat(yes)} else {score_branches(alternative, constants)}'


def translate_helpers(source: dict[str, str]) -> str:
    rules = source['rules.rs']
    constants = rust_constants(source)
    scalar = r'score: &Score\) -> bool'
    predicates = []
    for rust, lean in [('score_triggers_eleven_hand', 'eleven'),
                       ('both_players_on_eleven', 'bothEleven')]:
        body = function_body(rules, rust, scalar)
        predicates.append(f'def {lean} (s : Scores) : Bool :=\n  {score_test(body, constants)}')

    start = function_body(rules, 'starting_hand_value', r'score: &Score\) -> u8')
    a, b = expect_match(r'if both_players_on_eleven\(score\) \{ (\w+) \} else \{ (\w+) \}', start).groups()
    if not {a, b} <= constants.keys():
        raise ValueError('unknown starting value')
    start_lean = f'def startingValue (s : Scores) : Nat := if bothEleven s then {constants[a]} else {constants[b]}'

    choice = function_body(rules, 'eleven_hand_decision_player', r'score: &Score\) -> Option<Player>')
    condition_a, condition_b, arm_source = expect_match(r'match \((.*?), (.*?)\) \{ (.*) \}', choice).groups()
    arms = []
    # Commas occur inside tuple patterns, so parse each arm independently.
    arm_pattern = r'(\((true|false), (true|false)\)|_) => (Some\([01]\)|None),'
    position = 0
    for match in re.finditer(arm_pattern, arm_source):
        if arm_source[position:match.start()].strip():
            raise ValueError('unsupported choice arm')
        pattern = '_, _' if match[1] == '_' else f'{match[2]}, {match[3]}'
        arms.append(f'  | {pattern} => {option_seat(match[4])}')
        position = match.end()
    if arm_source[position:].strip() or not arms or not arms[-1].startswith('  | _, _ '):
        raise ValueError('incomplete choice match')
    choice_lean = (f'def decisionPlayer (s : Scores) : Option Seat :=\n'
                   f'  match {score_test(condition_a, constants)}, {score_test(condition_b, constants)} with\n'
                   + '\n'.join(arms))

    victory = function_body(rules, 'score_winner', r'score: &Score\) -> Option<Player>')
    victory_lean = f'def scoreWinner (s : Scores) : Option Seat :=\n  {score_branches(victory, constants)}'

    other = function_body(rules, 'other_player', r'player: Player\) -> Player')
    a, b, c = expect_match(r'match player \{ ([01]) => ([01]), _ => ([01]), \}', other).groups()
    other_lean = f'def otherPlayer (p : Seat) : Seat := match p with\n  | {seat(a)} => {seat(b)}\n  | _ => {seat(c)}'

    ladder_match = re.search(r'const RAISE_LADDER: \[u8; ([0-9]+)\] = \[([0-9, ]+)\];', source['lib.rs'])
    if ladder_match is None:
        raise ValueError('unsupported raise ladder declaration')
    ladder = [int(x) for x in ladder_match[2].split(',')]
    if int(ladder_match[1]) != len(ladder) or any(x > 255 for x in ladder):
        raise ValueError('invalid raise ladder')
    raise_body = function_body(rules, 'next_raise_after', r'value: u8\) -> Option<u8>')
    # Parse the supported Rust iterator chain, retaining actual index increment.
    increment = expect_match(r'RAISE_LADDER\s*\.iter\(\)\s*\.position\(\|step\| \*step == value\)\s*\.and_then\(\|index\| RAISE_LADDER.get\(index \+ ([0-9]+)\).copied\(\)\)', raise_body)[1]
    raise_lean = f'def raiseLadder : List Nat := {lean_list(ladder)}\n\ndef nextRaise (value : Nat) : Option Nat :=\n  (raiseLadder.idxOf? value).bind (fun index => raiseLadder[index + {increment}]?)'

    leader_signature = r'dealer: Player, completed_rounds: &\[CompletedRound\]\) -> Player'
    expected = function_body(rules, 'expected_round_leader', leader_signature)
    bind_name, list_method, fallback_field = expect_match(r'if let Some\((\w+)\) = completed_rounds\.(last|first)\(\) \{ \1.winner.unwrap_or\(\1\.(leader)\) \} else \{ other_player\(dealer\) \}', expected).groups()
    list_method = 'getLast?' if list_method == 'last' else 'head?'
    expected_lean = (f'def expectedLeader (dealer : Seat) (rounds : List Round) : Seat :=\n'
                     f'  match rounds.{list_method} with\n  | some {bind_name} => {bind_name}.winner.getD {bind_name}.{fallback_field}\n'
                     '  | none => otherPlayer dealer')
    first = function_body(rules, 'first_round_leader', leader_signature)
    first_method, bound_name, first_field = expect_match(r'completed_rounds\s*\.(first|last)\(\)\s*\.map\(\|(\w+)\| \2\.(leader)\)\s*\.unwrap_or_else\(\|\| other_player\(dealer\)\)', first).groups()
    first_method = 'head?' if first_method == 'first' else 'getLast?'
    first_lean = (f'def firstLeader (dealer : Seat) (rounds : List Round) : Seat :=\n'
                  f'  (rounds.{first_method}.map (fun {bound_name} => {bound_name}.{first_field})).getD (otherPlayer dealer)')

    award = function_body(source['state.rs'], 'award', r'&mut self, player: Player, points: u8\)')
    # Model the selected mutable field and u8 saturation, including the cap.
    index_a, field_a, index_b, field_b, cap = expect_match(r'let entry = match player \{ ([01]) => &mut self\.(zero|one), ([01]) => &mut self\.(zero|one), _ => unreachable!\("player ids are validated to 0\|1 before scoring"\), \}; \*entry = entry.saturating_add\(points\).min\(crate::(\w+)\);', award).groups()
    if index_a == index_b or {field_a, field_b} != {'zero', 'one'} or cap not in constants:
        raise ValueError('unsupported mutable score selection')
    a, b = seat(index_a), seat(index_b)
    x = seat('0' if field_a == 'zero' else '1')
    y = seat('0' if field_b == 'zero' else '1')
    award_lean = (f'def awardScore (s : Scores) (p : Seat) (points : Nat) : Scores :=\n'
                  f'  let q := match p with\n    | {a} => {x}\n    | {b} => {y}\n'
                  f'  fun r => if r = q then min (min 255 (s q + points)) {constants[cap]} else s r')
    return '\n\n'.join([other_lean, *predicates, start_lean, choice_lean, victory_lean,
                         raise_lean, expected_lean, first_lean, award_lean])



def translate_winner(rules: str) -> str:
    """Lower the scorecard's restricted let/if/return Rust syntax.

    The branch continuations are emitted structurally. No winner test or
    returned seat is supplied by the translator; they come from the source.
    """
    signature = r'\s*rounds: &\[CompletedRound\],\s*first_round_leader: Player,\s*\) -> Option<Player>'
    body = function_body(rules, 'decide_hand_winner', signature)
    variables = {'rounds.len()': 'rounds.length'}
    declarations = []
    while body.startswith('let '):
        definition = re.match(r'let (\w+) = rounds\s*\.iter\(\)\s*\.filter\(\|(\w+)\| \2.winner == Some\(([01])\)\)\s*\.count\(\);\s*', body)
        if definition is None:
            raise ValueError('unsupported winner-count declaration')
        name, _, player = definition.groups()
        if name in variables:
            raise ValueError(f'repeated count declaration {name}')
        variables[name] = name
        declarations.append(f'  let {name} := (rounds.filter (· == some {seat(player)})).length')
        body = body[definition.end():]

    def condition(value: str) -> str:
        if ' && ' in value:
            return '(' + ' && '.join(condition(x) for x in value.split(' && ')) + ')'
        if value == 'rounds.iter().any(|round| round.winner.is_none())':
            return 'rounds.any Option.isNone'
        left, operator, number = expect_match(r'(\w+|rounds\.len\(\)) (==|>=) ([0-9]+)', value).groups()
        if left not in variables:
            raise ValueError(f'unknown scorecard term {left}')
        return f'decide ({variables[left]} {"=" if operator == "==" else "≥"} {number})'

    def result(value: str) -> str:
        if value == 'Some(first_round_leader)':
            return 'some first'
        if value == 'rounds.iter().find_map(|round| round.winner)':
            return 'rounds.findSome? id'
        return option_seat(value)

    # An expression is a returned value or a conditional (test, yes, no).
    type_expr = str | tuple
    def statements(value: str, continuation: type_expr | None = None) -> type_expr:
        value = value.strip()
        if not value:
            if continuation is None:
                raise ValueError('missing scorecard result')
            return continuation
        if value.startswith('if '):
            opening = value.index('{')
            test = condition(value[3:opening].strip())
            pos = opening + 1
            depth = 1
            while depth and pos < len(value):
                depth += (value[pos] == '{') - (value[pos] == '}')
                pos += 1
            if depth:
                raise ValueError('unclosed scorecard conditional')
            fallback = statements(value[pos:], continuation)
            yes = statements(value[opening + 1:pos - 1], fallback)
            return (test, yes, fallback)
        if value.startswith('return '):
            # Every return in the subset terminates its branch.
            return result(expect_match(r'return (.*);', value)[1])
        if continuation is not None:
            raise ValueError('non-return expression inside scorecard branch')
        return result(value)

    def render(expr: type_expr, indent: str = '  ') -> str:
        if isinstance(expr, str):
            return indent + expr
        test, yes, no = expr
        return '\n'.join([indent + f'if {test} then', render(yes, indent + '  '),
                          indent + 'else', render(no, indent + '  ')])

    return '\n'.join(['def winner (first : Seat) (rounds : List (Option Seat)) : Option Seat :=',
                      *declarations, render(statements(body))])



def translate_response_helpers(source: dict[str, str]) -> str:
    # Project validated Rust response field writes to stake/next-player and
    # winner/award pairs; all assigned operands are recovered from the source.
    engine = re.sub(r'//[^\n]*', '', source['engine.rs'])
    constants = rust_constants(source)
    def body(name: str, signature: str) -> str:
        return re.sub(r'\s*\.\s*', '.', function_body(engine, name, signature))

    def guard(expr: str, offer: str | None = None) -> str:
        if ' && ' in expr:
            return ' && '.join(guard(x, offer) for x in expr.split(' && '))
        exact = {
            'self.state.pending_raise.is_none()': 'pending.isNone',
            'self.state.pending_decision.is_none()': 'decision.isNone',
            '!score_triggers_eleven_hand(&self.state.score)': '!eleven s',
            'self.state.last_raised_by != Some(player)': 'last != some p',
        }
        if offer is not None:
            exact[f'next_raise_after({offer}.to).is_some()'] = f'(nextRaise {offer}.target.points).isSome'
            exact[f'{offer}.raised_by != player'] = f'{offer}.bySeat != p'
        if expr in exact:
            return exact[expr]
        match = expect_match(r'self.state.hand_value < (\w+)', expr)
        if match[1] not in constants:
            raise ValueError(f'unknown raise limit {match[1]}')
        return f'decide (value < {constants[match[1]]})'

    available = guard(body('raise_available',r'&self, player: Player\) -> bool'))
    rer = body('re_raise_available',r'&self, player: Player\) -> bool')
    binder, tests = expect_match(r'self.state.pending_raise.as_ref\(\).is_some_and\(\|(\w+)\| \{ (.*) \}\)', rer).groups()
    generated = [
        'def raiseAvailableRaw (pending : Option Offer) (decision : Option Seat) (value : Nat)\n'
        '    (s : Scores) (last : Option Seat) (p : Seat) : Bool :=\n  ' + available,
        f'def reRaiseAvailableRaw (pending : Option Offer) (last : Option Seat) (p : Seat) : Bool :=\n'
        f'  pending.any (fun {binder} => {guard(tests,binder)})',
    ]

    signature = r'&mut self\) -> Result<\(\), EngineError>'
    def take_error(code: str) -> str:
        errors = {'NoPendingRaise': 'noRaise', 'NoPendingElevenDecision': 'noDecision'}
        if code not in errors:
            raise ValueError(f'unsupported response error {code}')
        return errors[code]

    def offer_value(field: str) -> str:
        fields = {'to':'target.points','previous_value':'previous.points'}
        if field not in fields:
            raise ValueError(f'unsupported offer value {field}')
        return fields[field]

    def constant(name: str) -> str:
        if name not in constants:
            raise ValueError(f'unknown response constant {name}')
        return constants[name]

    accept = body('apply_accept_raise',signature)
    binding, error, field = expect_match(
        r'let (\w+) = self.state.pending_raise.take\(\).ok_or\(EngineError::(\w+)\)\?; '
        r'self.state.hand_value = \1\.(\w+); self.state.next_player = if self.state.current_round.plays.is_empty\(\) '
        r'\{ Some\(self.state.current_round.leader\) \} else '
        r'\{ Some\(other_player\(self.state.current_round.plays\[0\].player\)\) \}; Ok\(\(\)\)',accept).groups()
    generated.append(f"""def acceptRaisePlan (pending : Option Offer) (leader : Seat) (lead : Option Play) : Except Error (Nat × Seat) :=
  match pending with
  | none => .error .{take_error(error)}
  | some {binding} => .ok ({binding}.{offer_value(field)}, (lead.map (fun play => otherPlayer play.player)).getD leader)""")
    accept = body('apply_accept_eleven',signature)
    error, value = expect_match(
        r'self.state.pending_decision.take\(\).ok_or\(EngineError::(\w+)\)\?; '
        r'self.state.hand_value = (\w+); self.state.next_player = Some\(self.state.current_round.leader\); Ok\(\(\)\)',accept).groups()
    generated.append(f"""def acceptElevenPlan (decision : Option Seat) (leader : Seat) : Except Error (Nat × Seat) :=
  match decision with
  | none => .error .{take_error(error)}
  | some _ => .ok ({constant(value)}, leader)""")
    fold = body('apply_fold',signature)
    binding, error, value = expect_match(
        r'let (\w+) = self.state.pending_raise.take\(\).ok_or\(EngineError::(\w+)\)\?; '
        r'self.end_hand\(\1.raised_by, \1\.(\w+)\); Ok\(\(\)\)',fold).groups()
    generated.append(f"""def foldRaisePlan (pending : Option Offer) : Except Error (Seat × Nat) :=
  match pending with
  | none => .error .{take_error(error)}
  | some {binding} => .ok ({binding}.bySeat, {binding}.{offer_value(value)})""")
    fold = body('apply_fold_eleven',signature)
    binding, error, value = expect_match(
        r'let (\w+) = self.state.pending_decision.take\(\).ok_or\(EngineError::(\w+)\)\?; '
        r'self.end_hand\(other_player\(\1.player\), (\w+)\); Ok\(\(\)\)',fold).groups()
    generated.append(f"""def foldElevenPlan (decision : Option Seat) : Except Error (Seat × Nat) :=
  match decision with
  | none => .error .{take_error(error)}
  | some {binding} => .ok (otherPlayer {binding}, {constant(value)})""")
    concede = body('apply_concede_hand',r'&mut self, player: Player\) -> Result<\(\), EngineError>')
    variable, binder, value = expect_match(
        r'let (\w+) = self.state.pending_raise.as_ref\(\).map\(\|(\w+)\| \2\.(\w+)\)'
        r'.unwrap_or\(self.state.hand_value\); self.end_hand\(other_player\(player\), \1\); Ok\(\(\)\)',concede).groups()
    generated.append(f"""def concedePlan (pending : Option Offer) (value : Nat) (player : Seat) : Seat × Nat :=
  let {variable} := (pending.map (fun {binder} => {binder}.{offer_value(value)})).getD value
  (otherPlayer player, {variable})""")
    return '\n\n'.join(generated)

def translate(source: dict[str, str]) -> str:
    check_translated_functions(source)
    helpers = translate_helpers(source)
    winner = translate_winner(source['rules.rs'])
    responses = translate_response_helpers(source)
    cards = source['cards.rs']
    if variants(cards, 'Rank') != ['Four', 'Five', 'Six', 'Seven', 'Queen', 'Jack', 'King', 'Ace', 'Two', 'Three']:
        raise ValueError('rank representation changed')
    if variants(cards, 'Suit') != ['Diamonds', 'Spades', 'Hearts', 'Clubs']:
        raise ValueError('suit representation changed')
    rank_index = lean_list(match_table(cards, 'index', 'Rank', False))
    next_rank = lean_list(match_table(cards, 'next_for_manilha', 'Rank', True))
    suit_strength = lean_list(match_table(cards, 'manilha_strength', 'Suit', False))
    return f'''/- Generated by rust_extract.py. Do not edit by hand.
   Accepted Rust source SHA-256 fingerprints:
{chr(10).join('   ' + name + ' ' + value for name, value in SOURCE_HASHES.items())}
   Additional accepted source context, unchanged covered functions:
{chr(10).join('   ' + name + ' ' + value for name, values in ADDITIONAL_SOURCE_HASHES.items() for value in sorted(values))}
-/
import Truco.Engine

namespace Truco.RustExtracted

open Engine

-- Rank::index, Rank::next_for_manilha, Suit::manilha_strength
-- Indexed by Rust variant declaration order, represented here as finite types.
def rankIndex (r : Rank) : Nat := ({rank_index} : List Nat)[r.val]!
def nextRank (r : Rank) : Rank := ({next_rank} : List Rank)[r.val]!
def suitStrength (s : Suit) : Nat := ({suit_strength} : List Nat)[s.val]!

-- Card::is_manilha, followed by rules::compare_face_up_cards.
-- Rust Ordering is represented as Result; usize comparison is Nat comparison.
def isManilha (t : Rank) (c : Card) : Bool := decide (c.rank = nextRank t)

def compareFaceUp (t : Rank) (a b : Card) : Result :=
  match isManilha t a, isManilha t b with
  | true, false => .win
  | false, true => .lose
  | true, true => trick (suitStrength a.suit) (suitStrength b.suit)
  | false, false => trick (rankIndex a.rank) (rankIndex b.rank)

-- rules::compare_plays; Down is true, and legal player 0 is true.
def compare (t : Rank) (a b : Play) : Option Seat :=
  match a.down, b.down with
  | true, true => none
  | true, false => some b.player
  | false, true => some a.player
  | false, false => match compareFaceUp t a.card.face b.card.face with
    | .win => some a.player
    | .lose => some b.player
    | .tie => none

-- rules::decide_hand_winner; projection from CompletedRound to winner.
-- Rust filter/count, any, and find_map become List.filter/length, any,
-- and findSome?. The returns become successive conditionals.
{winner}

-- Mechanically parsed score, raise, and round leader helpers.
{helpers}

-- Mechanically extracted engine raise guards and response mutation plans.
{responses}

end Truco.RustExtracted
'''


def check_candidate(path: Path) -> None:
    """Only the review engine has the historical offer validator."""
    data = (path / 'validation.rs').read_bytes()
    expected = '4e31f4c925bf84a7af5480d8f78519494ac17c00b09d98b34fd296c71770e519'
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('review validation.rs and Truco/RustOffers.lean together')
    require_function(data.decode('utf-8'), """
fn pending_offers(value: u8, last_raiser: Option<Player>, actor: Player) -> Vec<(u8, u8, Player)> {
    let mut offers = Vec::new();
    if last_raiser == Some(actor) {
        return offers;
    }
    let mut previous = value;
    let mut bidder = actor;
    while let Some(next) = next_raise_after(previous) {
        offers.push((previous, next, bidder));
        previous = next;
        bidder = other_player(bidder);
    }
    offers
}
""")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=SOURCE)
    parser.add_argument('--write', action='store_true', help='write the checked generated Lean file')
    args = parser.parse_args()
    try:
        output = translate(checked_source(args.source))
        if args.write:
            OUTPUT.write_text(output)
        elif OUTPUT.read_text() != output:
            raise ValueError(f'{OUTPUT.name} is stale; regenerate with --write')
    except (OSError, ValueError) as error:
        parser.exit(1, f'Rust extraction failed: {error}\n')
    print('Checked Rust source and generated Lean translation')


if __name__ == '__main__':
    main()
