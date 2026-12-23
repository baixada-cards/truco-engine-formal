# Truco engine verification in Lean

[Truco.Engine](Truco/Engine.lean) is an executable specification of [truco-2p-v1](https://github.com/baixada-cards/truco-spec/blob/7677beef2798298b9b9e96278c4afe9decac687b/rulesets/truco-2p-v1.md). The caller supplies a deal. Lean determines the initial phase, all legal actions, the result of each action, the public and private views, and the match result. No random source, evaluation function, or policy is needed.

## Typed game logic and trust boundary

The main theorems for the **pinned engine** are [AuditContract.fresh and AuditContract.restored](Truco/AuditContract.lean). For every accepted typed match save, Lean proves that a legal sequence of commands reproduces the position in both models, up to normalization and omitted completed card pairs. This starts at a valid score. It does not reconstruct earlier hands from a 0–0 match.

The `Audited` property covers every finite sequence of typed requests. Both sides agree on every reply and cached state, including errors followed by retries. The initial state and every prefix satisfy `Ready`. From each of these positions the proof covers further requests, arbitrary typed API calls, observation histories and the relation between successful moves and the rules.

| Audit question | Checked result |
|---|---|
| Does the direct hand validator run the same checks as the exported hand loader? | [ImportAudit](Truco/ImportAudit.lean) proves the extra winner guard is redundant for direct live inputs. It compares errors, keeps all five cached fields in the standalone hand constructor, and follows that returned hand through match import. `from_match_spec` includes rejected saves. |
| Could a comparison discard an incorrect field? | [MoveAudit](Truco/MoveAudit.lean) checks comparison, tie resolution, leaders and the mutations of all eight action handlers, including their stored next player. `AuditContract.lossless` reconstructs the entire typed hand from the compared fields. `literal_move` links this dispatcher to the relational rules. [RustAtomic](Truco/RustAtomic.lean) checks rejected actions leave their original fields intact. |
| What about calls between moves? | [InterfaceAudit](Truco/InterfaceAudit.lean) covers borrowed state, returned hands, ordered menus, mixed API traces and the players’ observations from executed commands. `History.hidden_move` compares what the opponent observes after two legal hidden plays. Rust snapshots omit the turnup and completed card faces. The theorem compares the projection onto the fields the interface exposes. |
| Are helper assumptions justified? | [HelperAudit](Truco/HelperAudit.lean) connects seat numbers to the wire and MIR representations, checks hand selection and score saturation, bounds the validator’s byte additions, and proves the stake lookup succeeds. A previous range check allowed either seat permutation. `seat_encoding` now fixes true to seat 0 and false to seat 1. |
| Can a failed call change state? | [ValueAudit](Truco/ValueAudit.lean) uses an arbitrary serializer. A rejected game action preserves state. If an action succeeds and serialization then fails, the state already contains the move. |

### Function-by-function review

Three independent reviewers compared the bodies of all 107 ordinary functions in the 12 deterministic modules at Rust revision `39f8697` with their Lean statements, definitions, hypotheses and call sites. The following records describe what each theorem compares, which additional proofs it uses and where a representation assumption applies.

| Review | Functions | Examples of what changed |
|---|---:|---|
| [Cards, rules and validation](audit-inputs.md) | 38 | Exact raw seat checks, ladder fallback, leader selection on inconsistent histories and the evaluated result of shared and finished validation |
| [Hand engine](audit-engine.md) | 33 | Numeric actor guards, menu order, mutation fields, both stored winners in exports and filtering arbitrary action lists |
| [State, actions, errors, Match and ApiMatch](audit-api.md) | 36 | The optional actor getter, synchronization from a changed hand, unsupported players and all 16 error codes |

[ReviewedSession](Truco/ReviewedSession.lean) composes the direct live constructor, cached import, checked menus and action handlers with the match interface. The proof reconstructs the next hand from the literal handler output and carries its five stored fields into the next request. `fresh` and `restored` cover arbitrary finite request lists, including failed imports, errors followed by retries and save/restore in the middle of play. A failed source check is a separate outer `none`, which the proofs rule out for valid sessions.

During `make review`, [Coverage.lean](Coverage.lean) compares Rust function order, the reviewed mapping in each table, [the displayed Lean statements](audit-statements.md), and allowed axioms. A changed statement produces `.lake/current-statements.md` for inspection. Before updating the record, review the Rust body, theorem, referenced definitions and callers. The statement comparison can detect a changed hypothesis or result. It cannot detect every change inside a referenced definition or determine the semantic relevance of a proof. That judgment comes from the body review and the source-linked proofs.

**What is trusted.** The theorem begins with a typed representation of the reviewed Rust code. It assumes faithful extraction of Rust control flow, values, mutation, borrows and library operations, including the manual translations and remaining Python generators. Source witnesses and hashes detect drift. They do not prove that the interpretation captures every behavior of Rust. The Lean kernel checks the game logic under this interpretation. This also assumes normal execution with successful allocation and a correct compiler and runtime.

Serialization in both directions, including serde_json, and conversion to the typed domain remain trusted. Seats and stakes in typed saves are represented by their legal encodings. Phases are mutually exclusive and the current trick has at most one play. Scores, inventories, leaders, histories and consistency of the typed fields still require validation. Some raw-input checks have separate proofs and differential tests. There is no universal equivalence claim for arbitrary Rust structs outside the representation or arbitrary bytes. Deals are inputs. Random sampling, bot decisions, solver behavior and service integration are outside this result.

## Reproduce the checks

Use Lean 4.19.0 with Lake, Python 3.11 or newer, Rust 1.94.0, Git and Socket Firewall.
Start in this repository with space for two sibling checkouts. [The lock](engine.lock.json)
identifies the exact public engine and rules revisions. If the siblings already exist
at those clean revisions, skip the first command.

```sh
python3 prepare.py
export RUSTUP_TOOLCHAIN=1.94.0
(cd ../truco-engine && sfw cargo fetch --locked && python3 scripts/sync_spec.py --source ../truco-spec)
make check
```

To use a Rust checkout elsewhere, run `make check ENGINE_DIR="/absolute/path/to/engine"`.
The spec stays at `../truco-spec`. The harness checks the selected checkout against
the pinned revision. Run `make proofs` with the same option after moving the checkout
or changing compiler inputs. It refreshes the generated witnesses and records the
absolute path in the ignored `.lake/engine-path` file. No source links are needed.

Lake tracks the paths and bytes of Rust sources under `crates/truco-engine/src`,
the Cargo lock, oracle, MIR and selected serde sources through `TrucoRust`.
Any module reading these files must import `TrucoRust`. A plain `lake build`
checks these dependencies but does not regenerate compiler output. The cache
regression test changes bytes without changing timestamps and checks that Lean
rejects the changed witnesses.

The build prepares source and compiler inputs before running Lake. The audit
checks the imported declarations against the standard Lean axioms of propositional
extensionality, choice and quotient soundness. Coverage checks the 107 reviewed
functions. The conformance harness compares a separately compiled Rust oracle
with Lean, including invalid inputs, imports, histories and public views.

## License

[Apache License 2.0](LICENSE) applies to the original verification work.
See [NOTICE](NOTICE) for third-party terms.

## Engine pull requests

The [engine repository](https://github.com/baixada-cards/truco-engine)
runs this verifier against changed proof inputs in a read-only job. Its
verification revision is pinned in the engine tree. The self-test here
uses the last verified engine and spec in `engine.lock.json`.
Twice daily, or on manual dispatch, the pin updater checks each merged PR,
its Git tree and the successful Engine proof job before recording the new
revisions. To test the updater locally, run `python3 -m unittest test_advance`.
