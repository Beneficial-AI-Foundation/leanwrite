# Specification index

Read CODE for implementation, SPEC for promises and their hypotheses, and PROOF
for the mathematical arguments. A specification is a named `Prop` in
`LeanWrite.Spec`; a theorem of that exact type lives in `LeanWrite.Proofs`.
These specifications describe the real production functions, not replacements.

The order prioritizes text integrity and recoverable editing, then supporting
invariants, interchange details and the connection to the executable command
loop. Group introductions and each individual specification have brief English
comments in their Lean source. Some are supporting laws or proved limitations,
not positive user-facing guarantees. Explicit preconditions always apply.

## 1. Editing correctness (12 specifications)

Accepted edits preserve surrounding text and leave a valid selection.

Source: [Editing.lean](LeanWriteSpec/Editing.lean).

- `checkRange_iff`: The range checker succeeds exactly for ordered selection endpoints inside the document.
- `checkRange_rejects`: An unordered or out-of-document selection is rejected with the stated error.
- `select_spec`: Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue.
- `select_indices_safe`: An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case.
- `select_succeeds_iff`: Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure.
- `textDocument_size`: Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
- `textDocument_plainText`: Converting text to styled glyphs and extracting the characters recovers the original string.
- `plainText_length`: The plain text and its glyph array always have the same Unicode-scalar count.
- `replaceRich_rejects_range`: Replacing an invalid selection is rejected before a replacement can succeed.
- `replaceRich_rejects_size`: With a valid selection, replacement that would exceed the character limit is rejected.
- `replaceRich_size_and_caret`: A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text.
- `replaceRich_characters`: A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order.

## 2. Undo and saved-state integrity (18 specifications)

History operations restore state and respect snapshot-count limits.

Source: [History.lean](LeanWriteSpec/History.lean).

- `undo_redo`: When an undo step exists, undo followed by redo restores the entire editor, not just visible text.
- `redo_undo`: When a redo step exists, redo followed by undo restores the entire editor.
- `undo_empty`: Undo with no earlier snapshot leaves the editor unchanged.
- `redo_empty`: Redo with no later snapshot leaves the editor unchanged.
- `commit_snapshot`: Committing a snapshot makes precisely that snapshot the current document state.
- `commit_preserves_saved`: Committing an edit preserves the last-saved baseline and the configured font catalogue.
- `changed_commit_history`: A content-changing commit clears redo, remembers the preceding snapshot, and retains at most 100 undo snapshots.
- `unchanged_commit_history`: A commit that does not change persistent content leaves both history stacks unchanged.
- `commit_history_bound`: If undo history is already within 100 entries, any commit preserves that bound.
- `changed_commit_undo`: Undoing a content-changing commit restores the previous current snapshot.
- `undo_preserves_saved`: Undo does not change the saved baseline or the font catalogue.
- `redo_preserves_saved`: Redo does not change the saved baseline or the font catalogue.
- `undo_history_total`: Undo moves a snapshot between the two history stacks without changing their combined count.
- `redo_history_total`: Redo moves a snapshot between the history stacks without changing their combined count.
- `commit_total_history_bound`: If combined undo/redo history starts within 100 entries, committing keeps it within 100.
- `markSaved_preserves_state`: Marking content as saved preserves the current snapshot, both history stacks and the font catalogue.
- `markSaved_idempotent`: Marking an editor saved twice has exactly the same effect as doing it once.
- `markSaved_clean`: If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque.

## 3. Formatting integrity (16 specifications)

Changing appearance preserves characters and their order.

Source: [Formatting.lean](LeanWriteSpec/Formatting.lean).

- `format_characters`: A successful built-in formatting action preserves the exact ordered character sequence.
- `format_plainText_and_size`: A successful formatting action preserves both the plain text and its character count.
- `setInline_characters`: A successful inline-style patch changes no characters.
- `setInline_plainText_and_size`: A successful inline-style patch preserves plain text and document length.
- `setParagraph_characters`: A successful paragraph-style patch, including its normalization step, changes no characters.
- `setParagraph_plainText_and_size`: A successful paragraph-style patch preserves plain text and character count.
- `applyNamedStyle_characters`: Successfully applying a named style preserves the exact characters, including paragraph-style applications.
- `applyNamedStyle_plainText_and_size`: Successfully applying a named style preserves plain text and length.
- `normalizeParagraphs_characters`: Normalizing paragraph formatting preserves every character in its original order.
- `normalizeParagraphs_plainText`: Paragraph normalization preserves the string visible as plain text.
- `normalizeParagraphs_size`: Paragraph normalization preserves the number of glyphs.
- `restyle_characters`: Changing only the style field of each glyph preserves its text and the document length.
- `copyParagraph_preserves_inline`: Copying paragraph settings leaves the target font, emphasis, size and color unchanged.
- `copyParagraph_idempotent`: Copying the same paragraph settings twice is equivalent to copying them once.
- `setStyle_value`: Setting an emphasis flag makes its corresponding getter return the requested Boolean value.
- `setStyle_idempotent`: Setting the same emphasis flag to the same value twice has the same result as once.

## 4. Annotation anchoring (9 specifications)

Moving notes preserves valid positions and surviving identities.

Source: [Anchors.lean](LeanWriteSpec/Anchors.lean).

- `moveBoundary_before`: A boundary strictly before the edited range does not move.
- `moveBoundary_after`: A boundary at or after a valid edited range shifts by the replacement length difference.
- `moveBoundary_inside`: A boundary inside replaced text moves to the start of that replacement.
- `moveBoundary_bounded`: A valid old boundary remains inside the new document after replacing a valid range.
- `moveBoundary_monotone`: Moving two boundaries never reverses their order.
- `moveBoundary_empty_edit`: An empty edit at a position leaves every boundary unchanged.
- `moveAnnotations_count`: Moving annotations cannot create additional annotations; it may remove ones covered by deletion.
- `moveAnnotations_preserves_identity`: Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
- `moveAnnotations_bounds`: Given valid original annotations and a valid edit range, every surviving annotation has ordered endpoints within the new document.

## 5. Input validation (5 specifications)

Selected acceptance/rejection rules enforce their precise stated constraints.

Source: [Validation.lean](LeanWriteSpec/Validation.lean).

- `checkText_iff`: Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
- `validatePage_dimensions`: Accepted page settings satisfy the supported size limits and leave at least a 72-point body in both directions.
- `validateAnnotation_range`: An accepted annotation has ordered endpoints inside the document.
- `mergeFiles_record_limit`: Successful batch mail merge has between 1 and 1000 input records.
- `mergeRecord_requires_resolved_tracking`: Successful record merging requires no pending revisions and tracking to be disabled.

## 6. File representation and Unicode (8 specifications)

Unicode-unit conversion is correct; native serialization intentionally omits some editor state.

Source: [Serialization.lean](LeanWriteSpec/Serialization.lean).

- `supplementary_unicode_roundtrip`: Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem.
- `escape_supplementary`: The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
- `utf16_high_unit`: A valid high surrogate is stored as pending state with one fallback character in the default Unicode-unit decoder.
- `utf16_signed_unit`: For a 16-bit unit in the upper half, its signed RTF representation decodes exactly like the unsigned value.
- `utf16_pair_decodes`: A valid surrogate pair denoting a supplementary character decodes to exactly that character with default style.
- `nativeFile_omits_selection`: Changing selection endpoints does not change the saved native representation: the format intentionally omits selection.
- `nativeFile_omits_typing`: Changing the style for future typing does not change the native file: this transient state is not serialized.
- `no_full_snapshot_decoder`: No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.

## 7. Command dispatch (3 specifications)

The Lean command loop retains the previous editor when a command is rejected.

Source: [Protocol.lean](LeanWriteSpec/Protocol.lean).

- `main_uses_dispatch`: The real executable entry point is definitionally the modeled command loop, so the dispatch results describe production control flow.
- `rejected_command_preserves_state`: In the dispatch model, a rejected command sends an error reply and passes the original editor unchanged to the continuation.
- `accepted_command_uses_next`: In the dispatch model, an accepted command passes its returned editor and reply to the continuation.

## Scope and reproduction

No specification here claims complete-file lossless round trips, whole-app crash
freedom, network privacy or file privacy. Native code, C/runtime behavior,
AppKit, OS services and filesystems are outside this source-level proof boundary.
Automatic recovery already writes local files without an explicit Save command;
clipboard, printing and the Pages bridge require an explicit effects model before
any broad privacy guarantee could be justified.

From the repository root:

```sh
bash SRC/TOOLS/lake.sh build LeanWriteSpec   # statements, with CODE dependencies
bash SRC/TOOLS/lake.sh build LeanWriteProof # proofs, with SPEC and CODE dependencies
make test-proofs                          # fresh build, coverage/layer/axiom audit
make test                                 # proof audit and application checks
```

CODE imports no SPEC/PROOF modules. SPEC imports no PROOF modules. PROOF owns
supporting lemmas, private proof functions and proof-only equality instances.
The dispatch model is in SPEC because its definition is needed to understand
three statements. The app target imports only implementation modules.

`catalog.json` is the machine-readable index. `verification.json` at the root
records the checked statements and proofs, their source hashes, the import graph
and allowed standard axioms. The audit fails for an unproved specification,
an additional nonstandard axiom, a reversed layer import, or a source change
during verification. The detailed transcript is `tmp/proofs/audit.log`.
