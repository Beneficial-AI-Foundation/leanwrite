# Stability

Requested policy (not yet proved): no out-of-document memory writes or other
crashes, with explicit justified hypotheses, and no attempt to allocate more
memory than is available.

The checked propositions below establish logical range validation, annotation
bounds, document/record limits and history-entry bounds. They do not establish
byte-level memory safety, bound peak memory in bytes, or prove crash freedom.
Their existing hypotheses remain verbatim in the Lean declarations.

The requested `malloc` guarantee cannot currently be proved for this app.
There is no modeled available-memory budget or verified allocation gate covering
Lean runtime, Objective-C, AppKit and parser allocations. For example,
`SRC/LEAN/CODE/LeanWrite/Main.lean` reads a whole input line before checking its
byte limit, and a replacement document is constructed before its final size
check. A character count or history-entry bound is not a byte-allocation bound.

A meaningful future theorem would need a defined budget of reserved memory,
accounting for live objects, temporary buffers, allocator overhead and concurrent
work; every allocation must be checked against the remaining reservation and
failure handled. Any runtime/OS reservation assumptions must be stated and
justified separately. Merely assuming all allocations fit would assume the very
claim being requested. A point-in-time free-memory observation alone does not
reserve memory for a later allocation. No such theorem is added in this move.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (15)

### Editing

Source: [Editing.lean](Editing.lean).

- `select_indices_safe`: An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case.
- `select_succeeds_iff`: Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure.
- `replaceRich_rejects_range`: Replacing an invalid selection is rejected before a replacement can succeed.
- `replaceRich_rejects_size`: With a valid selection, replacement that would exceed the character limit is rejected.

### History

Source: [History.lean](History.lean).

- `changed_commit_history`: A content-changing commit clears redo, remembers the preceding snapshot, and retains at most 100 undo snapshots.
- `commit_history_bound`: If undo history is already within 100 entries, any commit preserves that bound.
- `undo_history_total`: Undo moves a snapshot between the two history stacks without changing their combined count.
- `redo_history_total`: Redo moves a snapshot between the history stacks without changing their combined count.
- `commit_total_history_bound`: If combined undo/redo history starts within 100 entries, committing keeps it within 100.

### Anchors

Source: [Anchors.lean](Anchors.lean).

- `moveBoundary_monotone`: Moving two boundaries never reverses their order.
- `moveAnnotations_count`: Moving annotations cannot create additional annotations; it may remove ones covered by deletion.
- `moveAnnotations_bounds`: Given valid original annotations and a valid edit range, every surviving annotation has ordered endpoints within the new document.

### Validation

Source: [Validation.lean](Validation.lean).

- `validatePage_dimensions`: Accepted page settings satisfy the supported size limits and leave at least a 72-point body in both directions.
- `validateAnnotation_range`: An accepted annotation has ordered endpoints inside the document.
- `mergeFiles_record_limit`: Successful batch mail merge has between 1 and 1000 input records.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
