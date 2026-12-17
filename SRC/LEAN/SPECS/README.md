# Specification index

There are **74 specifications with matching proofs**. On 16 December 2026 the five engine-isolation primaries that restated one equation were withdrawn; that equation, `engine_only_reads_requests_and_writes_replies`, is now the one primary about the engine's contact with the outside world (it was secondary while the five used it). Before that there were 79. Nine were added on 12 December 2026 after the user approved starting the Section 9 list: the document invariants (1 primary, 3 secondary) and 5 primaries about what saved files, exports, opening and queries depend on. Of the original 71, 70 are preserved; `main_uses_dispatch` was replaced on 12 December 2026 by the stronger `engine_only_reads_requests_and_writes_replies`, and the two other CommandHandling statements were restated about the real engine step instead of a model. 4 about Private mode and preferences and 6 about engine isolation were added the same day. The proof dependency
graph classifies **61 PRIMARY roots** and **13 SECONDARY dependencies**.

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

The three primary categories are Privacy & Security (16), Stability (11) and
Correctness (34). Their indexes preserve requested policies and open obligations.
All 74 statements are grouped by file. Primary files were renamed on
12 December 2026 to match `specs.csv`; secondary files keep their names.

| Primary file | Primary | Secondary file | Secondary |
| --- | ---: | --- | ---: |
| Editing | 8 | Editing | 1 |
| UndoAndRedo | 2 | History | 1 |
| Formatting | 7 | Formatting | 4 |
| TextAttachmentPositions | 1 | Anchors | 0 |
| InputChecks | 4 | (none) | 0 |
| FileContents | 12 | Serialization | 0 |
| (none) | 0 | FileContents | 1 |
| Spelling | 1 | (none) | 0 |
| FindAndReplace | 4 | (none) | 0 |
| CommandHandling | 4 | (none) | 0 |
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
`make test-proofs` runs graph regression tests, freshly kernel-checks all 74
proofs, audits axioms and layers, independently re-extracts dependencies, and
rejects stale classifications or graph artifacts. `verification.json` records
source hashes and results; `tmp/proofs/audit.log` contains the transcript.

## Proof boundary

No current theorem establishes whole-app crash freedom, available-memory allocation
bounds, network/file privacy, or complete-file persistent-content round trips.
Logical bounds and narrower serialization results keep their original scope.
Native code, C/runtime behavior, AppKit, OS services and filesystems remain outside
the Lean source-semantics proof boundary. Tests are distinct from universal proofs.
