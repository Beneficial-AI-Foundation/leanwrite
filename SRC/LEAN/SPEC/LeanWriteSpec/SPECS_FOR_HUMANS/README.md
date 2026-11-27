# User-facing specifications

These 38 specifications state the promises users should read, including explicit
limitations of the current format. Each adjacent Lean description begins with
`/--PRIMARY SPEC`. The hypotheses are part of the promise: these are properties
of the Lean implementation, not a guarantee about every native or OS operation.
`no_full_snapshot_decoder` is a proved limitation, not a promise of lossless saving.

Start with editing and undo, then formatting and annotation integrity, validation,
file representation, and command handling. Users do not need the helper index.
The array identities, position arithmetic and surrogate calculations supporting
these results live separately in `SECONDARY_SPECS`.

## Editing correctness (6)

Source: [Editing.lean](Editing.lean).

- `select_spec`: Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue.
- `select_succeeds_iff`: Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure.
- `replaceRich_rejects_range`: Replacing an invalid selection is rejected before a replacement can succeed.
- `replaceRich_rejects_size`: With a valid selection, replacement that would exceed the character limit is rejected.
- `replaceRich_size_and_caret`: A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text.
- `replaceRich_characters`: A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order.

## Undo and saved-state integrity (14)

Source: [History.lean](History.lean).

- `undo_redo`: When an undo step exists, undo followed by redo restores the entire editor, not just visible text.
- `redo_undo`: When a redo step exists, redo followed by undo restores the entire editor.
- `undo_empty`: Undo with no earlier snapshot leaves the editor unchanged.
- `redo_empty`: Redo with no later snapshot leaves the editor unchanged.
- `commit_preserves_saved`: Committing an edit preserves the last-saved baseline and the configured font catalogue.
- `changed_commit_history`: A content-changing commit clears redo, remembers the preceding snapshot, and retains at most 100 undo snapshots.
- `unchanged_commit_history`: A commit that does not change persistent content leaves both history stacks unchanged.
- `changed_commit_undo`: Undoing a content-changing commit restores the previous current snapshot.
- `undo_preserves_saved`: Undo does not change the saved baseline or the font catalogue.
- `redo_preserves_saved`: Redo does not change the saved baseline or the font catalogue.
- `commit_total_history_bound`: If combined undo/redo history starts within 100 entries, committing keeps it within 100.
- `markSaved_preserves_state`: Marking content as saved preserves the current snapshot, both history stacks and the font catalogue.
- `markSaved_idempotent`: Marking an editor saved twice has exactly the same effect as doing it once.
- `markSaved_clean`: If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque.

## Formatting integrity (4)

Source: [Formatting.lean](Formatting.lean).

- `format_plainText_and_size`: A successful formatting action preserves both the plain text and its character count.
- `setInline_plainText_and_size`: A successful inline-style patch preserves plain text and document length.
- `setParagraph_plainText_and_size`: A successful paragraph-style patch preserves plain text and character count.
- `applyNamedStyle_plainText_and_size`: Successfully applying a named style preserves plain text and length.

## Annotation anchoring (3)

Source: [Anchors.lean](Anchors.lean).

- `moveAnnotations_count`: Moving annotations cannot create additional annotations; it may remove ones covered by deletion.
- `moveAnnotations_preserves_identity`: Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
- `moveAnnotations_bounds`: Given valid original annotations and a valid edit range, every surviving annotation has ordered endpoints within the new document.

## Input validation (5)

Source: [Validation.lean](Validation.lean).

- `checkText_iff`: Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
- `validatePage_dimensions`: Accepted page settings satisfy the supported size limits and leave at least a 72-point body in both directions.
- `validateAnnotation_range`: An accepted annotation has ordered endpoints inside the document.
- `mergeFiles_record_limit`: Successful batch mail merge has between 1 and 1000 input records.
- `mergeRecord_requires_resolved_tracking`: Successful record merging requires no pending revisions and tracking to be disabled.

## File representation and Unicode (4)

Source: [Serialization.lean](Serialization.lean).

- `supplementary_unicode_roundtrip`: Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem.
- `nativeFile_omits_selection`: Changing selection endpoints does not change the saved native representation: the format intentionally omits selection.
- `nativeFile_omits_typing`: Changing the style for future typing does not change the native file: this transient state is not serialized.
- `no_full_snapshot_decoder`: No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.

## Command dispatch (2)

Source: [Protocol.lean](Protocol.lean).

- `rejected_command_preserves_state`: In the dispatch model, a rejected command sends an error reply and passes the original editor unchanged to the continuation.
- `accepted_command_uses_next`: In the dispatch model, an accepted command passes its returned editor and reply to the continuation.

