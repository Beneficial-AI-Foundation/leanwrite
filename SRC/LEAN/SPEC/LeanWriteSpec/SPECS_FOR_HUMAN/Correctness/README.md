# Correctness

Requested policy (not yet proved for complete files): saving and reopening an
unchanged file recovers the original intended persistent content. A precise
statement must specify the file format, supported content and the projection
being preserved, with successful I/O and unchanged file bytes as hypotheses.

The checked propositions below cover editing, undo/redo, formatting, surviving
annotation identity, text/tracking validation, Unicode-unit round trips and
command dispatch. The supplementary-character round trip is not a whole-file
save/reload theorem. `no_full_snapshot_decoder` proves that complete transient
editor state cannot always be recovered from the native format; it does not
refute a properly scoped persistent-content round trip. The omission properties
are indexed under [Privacy](../Privacy/README.md).

Existing automated file round-trip tests are evidence for their test cases,
not universal proofs. Native filesystem effects remain outside the proof model.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (41)

### Editing

Source: [Editing.lean](Editing.lean).

- `select_spec`: Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue.
- `textDocument_size`: Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
- `textDocument_plainText`: Converting text to styled glyphs and extracting the characters recovers the original string.
- `plainText_length`: The plain text and its glyph array always have the same Unicode-scalar count.
- `replaceRich_size_and_caret`: A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text.
- `replaceRich_characters`: A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order.

### History

Source: [History.lean](History.lean).

- `undo_redo`: When an undo step exists, undo followed by redo restores the entire editor, not just visible text.
- `redo_undo`: When a redo step exists, redo followed by undo restores the entire editor.
- `undo_empty`: Undo with no earlier snapshot leaves the editor unchanged.
- `redo_empty`: Redo with no later snapshot leaves the editor unchanged.
- `commit_preserves_saved`: Committing an edit preserves the last-saved baseline and the configured font catalogue.
- `unchanged_commit_history`: A commit that does not change persistent content leaves both history stacks unchanged.
- `changed_commit_undo`: Undoing a content-changing commit restores the previous current snapshot.
- `undo_preserves_saved`: Undo does not change the saved baseline or the font catalogue.
- `redo_preserves_saved`: Redo does not change the saved baseline or the font catalogue.
- `markSaved_preserves_state`: Marking content as saved preserves the current snapshot, both history stacks and the font catalogue.
- `markSaved_idempotent`: Marking an editor saved twice has exactly the same effect as doing it once.
- `markSaved_clean`: If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque.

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

### Anchors

Source: [Anchors.lean](Anchors.lean).

- `moveBoundary_before`: A boundary strictly before the edited range does not move.
- `moveBoundary_after`: A boundary at or after a valid edited range shifts by the replacement length difference.
- `moveBoundary_inside`: A boundary inside replaced text moves to the start of that replacement.
- `moveBoundary_empty_edit`: An empty edit at a position leaves every boundary unchanged.
- `moveAnnotations_preserves_identity`: Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.

### Validation

Source: [Validation.lean](Validation.lean).

- `checkText_iff`: Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
- `mergeRecord_requires_resolved_tracking`: Successful record merging requires no pending revisions and tracking to be disabled.

### Serialization

Source: [Serialization.lean](Serialization.lean).

- `supplementary_unicode_roundtrip`: Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem.
- `escape_supplementary`: The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
- `no_full_snapshot_decoder`: No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.

### Protocol

Source: [Protocol.lean](Protocol.lean).

- `main_uses_dispatch`: The real executable entry point is definitionally the modeled command loop, so the dispatch results describe production control flow.
- `rejected_command_preserves_state`: In the dispatch model, a rejected command sends an error reply and passes the original editor unchanged to the continuation.
- `accepted_command_uses_next`: In the dispatch model, an accepted command passes its returned editor and reply to the continuation.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
