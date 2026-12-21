# Specification index

There are **87 specifications with matching proofs**. The 0.7.1 port of PR #9 adds
contracts for caret formatting, rich replacement, ordinary JSON replacement,
annotation survival, formatting, commit history and input validation. The existing
0.7.1 save-state and native-file theorems already cover those parts of the review.

Before the port there were 74 specifications. On 16 December 2026 the five engine-isolation primaries that restated one equation were withdrawn; that equation, `engine_only_reads_requests_and_writes_replies`, is now the one primary about the engine's contact with the outside world (it was secondary while the five used it). Before that there were 79. Nine were added on 12 December 2026 after the user approved starting the Section 9 list: the document invariants (1 primary, 3 secondary) and 5 primaries about what saved files, exports, opening and queries depend on. Of the original 71, 70 are preserved; `main_uses_dispatch` was replaced on 12 December 2026 by the stronger `engine_only_reads_requests_and_writes_replies`, and the two other CommandHandling statements were restated about the real engine step instead of a model. 4 about Private mode and preferences and 6 about engine isolation were added the same day. The proof dependency
graph classifies **72 PRIMARY roots** and **15 SECONDARY dependencies**.

[Open the graph](dependencies.svg) · [Graph explanation and full inventory](DEPENDENCIES.md) · [JSON with witness paths](dependencies.json)

- [SPECS_FOR_HUMAN](LeanWriteSpec/SPECS_FOR_HUMAN/README.md): zero incoming
  dependency arrows; includes isolated specs. Descriptions start with `/--PRIMARY SPEC`.
- [SECONDARY_SPECS](LeanWriteSpec/SECONDARY_SPECS/README.md): used by another
  specification's proof and reachable from a primary. Descriptions start with
  `/--SECONDARY SPEC`.

An arrow `A -> B` means A's elaborated proof refers to B's public proof, directly
or through private/generated proof helpers. Traversal stops at the next public
proof so intermediate specification nodes remain visible. Standard library lemmas
and uncatalogued private helpers do not become spec nodes. This is the actual
current proof graph, not the module-import graph, textual tactic references,
mathematical necessity, or a judgment of human relevance. Twenty previously
secondary specs are promoted because no other spec proof uses them.

The three primary categories are Privacy & Security (16), Stability (13) and
Correctness (43). Their indexes preserve requested policies and open obligations.
All 87 statements are grouped by file. Primary files were renamed on
12 December 2026 to match `specs.csv`; secondary files keep their names.

| Primary file | Primary | Secondary file | Secondary |
| --- | ---: | --- | ---: |
| Editing | 10 | Editing | 3 |
| UndoAndRedo | 3 | History | 1 |
| Formatting | 10 | Formatting | 4 |
| TextAttachmentPositions | 3 | Anchors | 0 |
| InputChecks | 6 | (none) | 0 |
| FileContents | 12 | Serialization | 0 |
| (none) | 0 | FileContents | 1 |
| Spelling | 1 | (none) | 0 |
| FindAndReplace | 4 | (none) | 0 |
| CommandHandling | 5 | (none) | 0 |
| EngineIsolation | 1 | (none) | 0 |
| Invariants | 4 | Invariants | 5 |
| Queries | 3 | (none) | 0 |
| DocumentOnly | 7 | (none) | 0 |
| PrivateMode | 3 | PrivateMode | 1 |

All proposition names remain in `LeanWrite.Spec`; proof names remain in
`LeanWrite.Proofs`. `import LeanWriteSpec` still imports the entire library.
Primary module paths use `LeanWriteSpec.SPECS_FOR_HUMAN.<Category>.<Group>`.
The statement that `main` is the request-and-reply loop is `engine_only_reads_requests_and_writes_replies` in primary EngineIsolation.
Implementation code imports no specifications or proofs; specification statements
import no proofs. Private proof machinery remains in PROOFS.

## Reproduction and validation

```sh
make spec-graph
make test-proofs
bash SRC/TOOLS/lake.sh build LeanWriteSpec LeanWriteProof
make app
```

`make spec-graph` builds the proofs, extracts dependencies from their elaborated
values and types, and regenerates JSON, SVG, DOT and Markdown. It refuses
classification drift; if proof dependencies change, update folder placement
and markers together before regenerating. The inventory is read from the Lean
files; there is no separate catalogue file.
`make test-proofs` runs graph regression tests, freshly kernel-checks all 87
proofs, audits axioms and layers, independently re-extracts dependencies, and
rejects stale classifications or graph artifacts. `verification.json` records
source hashes and results; `tmp/proofs/audit.log` contains the transcript.

## Proof boundary

No current theorem establishes whole-app crash freedom, available-memory allocation
bounds, or network/file privacy. For native files, the Lean JSON encoder and
decoder preserve the complete stored snapshot under the stated checks. The
bytes-on-disk round trip is tested separately.
Native code, C/runtime behavior, AppKit, OS services and filesystems remain outside
the Lean source-semantics proof boundary. Tests are distinct from universal proofs.
