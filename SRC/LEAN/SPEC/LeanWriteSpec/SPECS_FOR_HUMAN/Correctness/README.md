# Correctness

Requested policy (not yet proved for complete files): saving and reopening an
unchanged file recovers the original intended persistent content. A precise
statement must specify the file format, supported content and the projection
being preserved, with successful I/O and unchanged file bytes as hypotheses.

The checked propositions below cover editing, undo/redo, formatting, surviving
annotation identity and survival, validation, Unicode-unit round trips and
command results. The supplementary-character round trip is not a whole-file
save/reload theorem. `no_full_snapshot_decoder` proves that complete transient
editor state cannot always be recovered from the native format; it does not
refute a properly scoped persistent-content round trip. The omission properties
are indexed under [Privacy](../Privacy/README.md).

Existing automated file round-trip tests are evidence for their test cases,
not universal proofs. Native filesystem effects remain outside the proof model.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (50)

### Editing

Source: [Editing.lean](Editing.lean).

- `select_spec`: Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue.
- `select_caret_typing`: A successful collapsed selection inherits the preceding glyph's style, uses the first glyph at the start, and retains the typing style in an empty document.
- `textDocument_size`: Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
- `textDocument_plainText`: Converting text to styled glyphs and extracting the characters recovers the original string.
- `plainText_length`: The plain text and its glyph array always have the same Unicode-scalar count.
- `replaceRich_size_and_caret`: A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text.
- `replaceRich_succeeds`: Rich replacement succeeds for ordered in-bounds endpoints within the character limit, away from conflicting annotations and revisions.

### History

Source: [History.lean](History.lean).

- `undo_redo`: When an undo step exists, undo followed by redo restores the entire editor, not just visible text.
- `redo_undo`: When a redo step exists, redo followed by undo restores the entire editor.
- `undo_empty`: Undo with no earlier snapshot leaves the editor unchanged.
- `redo_empty`: Redo with no later snapshot leaves the editor unchanged.
- `commit_preserves_saved`: Committing an edit preserves the last-saved baseline and the configured font catalogue.
- `unchanged_commit_history`: When both the document and its snapshotExtras value are unchanged, committing preserves undo and redo history.
- `changed_commit_undo`: Undoing a content-changing commit restores the previous current snapshot.
- `undo_preserves_saved`: Undo does not change the saved baseline or the font catalogue.
- `redo_preserves_saved`: Redo does not change the saved baseline or the font catalogue.
- `markSaved_preserves_state`: Marking content as saved preserves the current snapshot, both history stacks and the font catalogue.
- `markSaved_idempotent`: Marking an editor saved twice has exactly the same effect as doing it once.
- `markSaved_clean`: If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque.
- `markSaved_clears_dirty`: Marking an editor saved records its current content and clears the unsaved-changes flag.

### Formatting

Source: [Formatting.lean](Formatting.lean).

- `format_plainText_and_size`: A successful formatting action preserves both the plain text and its character count.
- `setInline_plainText_and_size`: A successful inline-style patch preserves plain text and document length.
- `setParagraph_plainText_and_size`: A successful paragraph-style patch preserves plain text and character count.
- `applyNamedStyle_plainText_and_size`: Successfully applying a named style preserves plain text and length.
- `normalizeParagraphs_plainText`: Paragraph normalization preserves the string visible as plain text.
- `restyle_characters`: Changing only the style field of each glyph preserves its text and the document length.
- `copyParagraph_preserves_inline`: Copying paragraph settings leaves the target font, emphasis, size and color unchanged.
- `copyParagraph_idempotent`: Copying the same paragraph settings twice is equivalent to copying them once.
- `setStyle_value`: Setting an emphasis flag makes its corresponding getter return the requested Boolean value.
- `setStyle_idempotent`: Setting the same emphasis flag to the same value twice has the same result as once.
- `setStyle_updates_only_flag`: Setting bold, italic or underline changes only the requested flag.
- `copyParagraph_copies_settings`: The target receives all eight paragraph settings from the source style.
- `format_updates_selected_styles`: Successful emphasis toggles the typing style and the selected glyphs, preserving all glyphs outside the selection.

### Anchors

Source: [Anchors.lean](Anchors.lean).

- `moveBoundary_before`: A boundary strictly before the edited range does not move.
- `moveBoundary_after`: A boundary at or after a valid edited range shifts by the replacement length difference.
- `moveBoundary_inside`: A boundary inside replaced text moves to the start of that replacement.
- `moveAnnotations_preserves_identity`: Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
- `moveAnnotations_empty_edit`: An empty edit leaves the entire annotation array unchanged when all its ranges are ordered.
- `moveAnnotations_survivors`: An annotation survives exactly when it is outside the deletion rule, with its original fields and the specified shifted endpoints. Insertion at a table start preserves its start, and insertion at a nonempty annotation end preserves its end.

### Validation

Source: [Validation.lean](Validation.lean).

- `mergeRecord_requires_resolved_tracking`: Successful record merging requires no pending revisions and tracking to be disabled.
- `validatePage_iff`: Page settings pass validation exactly when dimensions, margins, headers, footers, page numbers and running text meet their limits.
- `validateAnnotation_iff`: An annotation passes validation exactly when its range, kind, fields, text and kind-specific requirements are valid. Document-wide count, identifier uniqueness and bookmark uniqueness are enforced at their respective entry points.

### Serialization

Source: [Serialization.lean](Serialization.lean).

- `supplementary_unicode_roundtrip`: Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem.
- `escape_supplementary`: The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
- `no_full_snapshot_decoder`: No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.
- `nativeFile_roundtrip_unstructured`: A document with default metadata reopens unchanged in the native format if its RTF round trip succeeds and the native size is within 10 MB.

### Protocol

Source: [Protocol.lean](Protocol.lean).

- `main_uses_dispatch`: The real executable entry point is definitionally the modeled command loop, so the dispatch results describe production control flow.
- `rejected_command_preserves_state`: In the dispatch model, a rejected command sends an error reply and passes the original editor unchanged to the continuation.
- `accepted_command_uses_next`: In the dispatch model, an accepted command passes its returned editor and reply to the continuation.
- `handle_replace_result`: An ordinary JSON replacement returns the expected characters and cursor when the edit and the resulting document pass their respective checks. The single-newline insertion case can continue or end a list and has separate behavior.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
