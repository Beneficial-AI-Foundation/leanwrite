# Secondary specifications: proof dependencies

These **13 SECONDARY specifications** are used by another specification's proof.
All are reachable from at least one PRIMARY root in the
[dependency graph](../../DEPENDENCIES.md). Arrows go from a spec to a spec used
in its proof, with private/generated helpers expanded. Adjacent descriptions
begin with `/--SECONDARY SPEC`. Statements and hypotheses are unchanged.

This is the structural definition requested by the user. An unused helper-looking
statement is PRIMARY, not SECONDARY. Dependency means use in the current proof;
it does not assert that every possible proof must use this lemma.

## Editing

Source: [Editing.lean](Editing.lean).

- `checkRange_iff`: The range checker succeeds exactly for ordered selection endpoints inside the document. Used by: `format_characters`, `replaceRich_characters`, `replaceRich_rejects_size`, `replaceRich_size_and_caret`, `select_indices_safe`.
- `checkRange_rejects`: An unordered or out-of-document selection is rejected with the stated error. Used by: `replaceRich_rejects_range`, `validateAnnotation_range`.

## History

Source: [History.lean](History.lean).

- `commit_snapshot`: Committing a snapshot makes precisely that snapshot the current document state. Used by: `applyNamedStyle_characters`, `format_characters`, `replaceRich_characters`, `replaceRich_size_and_caret`, `setInline_characters`, `setParagraph_characters`.

## Formatting

Source: [Formatting.lean](Formatting.lean).

- `format_characters`: A successful built-in formatting action preserves the exact ordered character sequence. Used by: `format_plainText_and_size`.
- `setInline_characters`: A successful inline-style patch changes no characters. Used by: `applyNamedStyle_characters`, `setInline_plainText_and_size`.
- `setParagraph_characters`: A successful paragraph-style patch, including its normalization step, changes no characters. Used by: `applyNamedStyle_characters`, `setParagraph_plainText_and_size`.
- `applyNamedStyle_characters`: Successfully applying a named style preserves the exact characters, including paragraph-style applications. Used by: `applyNamedStyle_plainText_and_size`.
- `normalizeParagraphs_characters`: Normalizing paragraph formatting preserves every character in its original order. Used by: `normalizeParagraphs_plainText`, `normalizeParagraphs_size`, `replaceRich_characters`, `setParagraph_characters`.
- `normalizeParagraphs_size`: Paragraph normalization preserves the number of glyphs. Used by: `replaceRich_size_and_caret`.

## Anchors

Source: [Anchors.lean](Anchors.lean).

- `moveBoundary_bounded`: A valid old boundary remains inside the new document after replacing a valid range. Used by: `moveAnnotations_bounds`.

## Serialization

Source: [Serialization.lean](Serialization.lean).

- `utf16_high_unit`: A valid high surrogate is stored as pending state with one fallback character in the default Unicode-unit decoder. Used by: `utf16_pair_decodes`.
- `utf16_signed_unit`: For a 16-bit unit in the upper half, its signed RTF representation decodes exactly like the unsigned value. Used by: `supplementary_unicode_roundtrip`.
- `utf16_pair_decodes`: A valid surrogate pair denoting a supplementary character decodes to exactly that character with default style. Used by: `supplementary_unicode_roundtrip`.

[Primary roots](../SPECS_FOR_HUMAN/README.md).
