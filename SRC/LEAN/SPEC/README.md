# Specification index

All **71 specifications and matching proofs** are preserved. The proof dependency
graph classifies **58 PRIMARY roots** and **13 SECONDARY dependencies**.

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

The four primary categories remain Security (0), Privacy (2), Stability (15) and
Correctness (41). Their indexes preserve requested policies and open obligations.
The original subject groups below retain all 71 statements:

| Group | Primary | Secondary |
| --- | ---: | ---: |
| Editing | 10 | 2 |
| History | 17 | 1 |
| Formatting | 10 | 6 |
| Anchors | 8 | 1 |
| Validation | 5 | 0 |
| Serialization | 5 | 3 |
| Protocol | 3 | 0 |

All proposition names remain in `LeanWrite.Spec`; proof names remain in
`LeanWrite.Proofs`. `import LeanWriteSpec` still imports the entire library.
Primary module paths use `LeanWriteSpec.SPECS_FOR_HUMAN.<Category>.<Group>`.
The dispatch vocabulary and `main_uses_dispatch` are in primary Correctness/Protocol.
Implementation code imports no specifications or proofs; specification statements
import no proofs. Private proof machinery remains in PROOF.

## Reproduction and validation

```sh
make spec-graph
make test-proofs
bash SRC/TOOLS/lake.sh build LeanWriteSpec LeanWriteProof
make app
```

`make spec-graph` builds the proofs, extracts dependencies from their elaborated
values and types, and regenerates JSON, SVG, DOT and Markdown. It refuses catalog
classification drift; if proof dependencies change, update classification,
placement, markers and catalog dependencies together before regenerating.
`make test-proofs` runs graph regression tests, freshly kernel-checks all 71
proofs, audits axioms and layers, independently re-extracts dependencies, and
rejects stale classifications or graph artifacts. `verification.json` records
source hashes and results; `tmp/proofs/audit.log` contains the transcript.

## Proof boundary

No current theorem establishes whole-app crash freedom, available-memory allocation
bounds, network/file privacy, or complete-file persistent-content round trips.
Logical bounds and narrower serialization results keep their original scope.
Native code, C/runtime behavior, AppKit, OS services and filesystems remain outside
the Lean source-semantics proof boundary. Tests are distinct from universal proofs.
