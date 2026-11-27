# Secondary helper specifications

These 33 internal laws support reasoning about the user-facing specifications.
Each adjacent Lean description begins with `/--SECONDARY SPEC`. They expose
representation details, local algebraic facts or the connection between a model
and the executable. Some are reusable supporting laws rather than dependencies
of the current proof scripts. They are not additional user promises.

A user-facing result remains PRIMARY even if another proof reuses it. This split
is about audience and meaning, not whether a theorem happens to be used as a lemma.
The proof implementations and private helper lemmas remain in PROOF.

## Editing correctness (6)

Source: [Editing.lean](Editing.lean).

- `checkRange_iff`: The range checker succeeds exactly for ordered selection endpoints inside the document.
- `checkRange_rejects`: An unordered or out-of-document selection is rejected with the stated error.
- `select_indices_safe`: An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case.
- `textDocument_size`: Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
- `textDocument_plainText`: Converting text to styled glyphs and extracting the characters recovers the original string.
- `plainText_length`: The plain text and its glyph array always have the same Unicode-scalar count.

## Undo and saved-state integrity (4)

Source: [History.lean](History.lean).

- `commit_snapshot`: Committing a snapshot makes precisely that snapshot the current document state.
- `commit_history_bound`: If undo history is already within 100 entries, any commit preserves that bound.
- `undo_history_total`: Undo moves a snapshot between the two history stacks without changing their combined count.
- `redo_history_total`: Redo moves a snapshot between the history stacks without changing their combined count.

## Formatting integrity (12)

Source: [Formatting.lean](Formatting.lean).

- `format_characters`: A successful built-in formatting action preserves the exact ordered character sequence.
- `setInline_characters`: A successful inline-style patch changes no characters.
- `setParagraph_characters`: A successful paragraph-style patch, including its normalization step, changes no characters.
- `applyNamedStyle_characters`: Successfully applying a named style preserves the exact characters, including paragraph-style applications.
- `normalizeParagraphs_characters`: Normalizing paragraph formatting preserves every character in its original order.
- `normalizeParagraphs_plainText`: Paragraph normalization preserves the string visible as plain text.
- `normalizeParagraphs_size`: Paragraph normalization preserves the number of glyphs.
- `restyle_characters`: Changing only the style field of each glyph preserves its text and the document length.
- `copyParagraph_preserves_inline`: Copying paragraph settings leaves the target font, emphasis, size and color unchanged.
- `copyParagraph_idempotent`: Copying the same paragraph settings twice is equivalent to copying them once.
- `setStyle_value`: Setting an emphasis flag makes its corresponding getter return the requested Boolean value.
- `setStyle_idempotent`: Setting the same emphasis flag to the same value twice has the same result as once.

## Annotation anchoring (6)

Source: [Anchors.lean](Anchors.lean).

- `moveBoundary_before`: A boundary strictly before the edited range does not move.
- `moveBoundary_after`: A boundary at or after a valid edited range shifts by the replacement length difference.
- `moveBoundary_inside`: A boundary inside replaced text moves to the start of that replacement.
- `moveBoundary_bounded`: A valid old boundary remains inside the new document after replacing a valid range.
- `moveBoundary_monotone`: Moving two boundaries never reverses their order.
- `moveBoundary_empty_edit`: An empty edit at a position leaves every boundary unchanged.

## File representation and Unicode (4)

Source: [Serialization.lean](Serialization.lean).

- `escape_supplementary`: The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
- `utf16_high_unit`: A valid high surrogate is stored as pending state with one fallback character in the default Unicode-unit decoder.
- `utf16_signed_unit`: For a 16-bit unit in the upper half, its signed RTF representation decodes exactly like the unsigned value.
- `utf16_pair_decodes`: A valid surrogate pair denoting a supplementary character decodes to exactly that character with default style.

## Command dispatch (1)

Source: [Protocol.lean](Protocol.lean).

- `main_uses_dispatch`: The real executable entry point is definitionally the modeled command loop, so the dispatch results describe production control flow.

