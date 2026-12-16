import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Formatting

namespace LeanWrite.Proofs

/-- Successfully changing bold, italic or underline leaves the text and its character count unchanged. -/
theorem format_plainText_and_size : Spec.format_plainText_and_size := sorry

/-- Successfully changing character formatting, such as font or color, leaves the text and its character count unchanged. -/
theorem setInline_plainText_and_size : Spec.setInline_plainText_and_size := sorry

/-- Successfully changing paragraph formatting, such as alignment or spacing, leaves the text and its character count unchanged. -/
theorem setParagraph_plainText_and_size : Spec.setParagraph_plainText_and_size := sorry

/-- Successfully applying a saved set of formatting choices by name leaves the text and its character count unchanged. -/
theorem applyNamedStyle_plainText_and_size : Spec.applyNamedStyle_plainText_and_size := sorry

/-- Making paragraph settings consistent within each paragraph leaves the text unchanged. -/
theorem normalizeParagraphs_plainText : Spec.normalizeParagraphs_plainText := sorry

/-- Changing only the formatting stored with each character leaves the text and its character count unchanged. -/
theorem restyle_characters : Spec.restyle_characters := sorry

/-- Copying paragraph settings leaves the receiving text's font, size, color, bold, italic and underline settings unchanged. -/
theorem copyParagraph_preserves_inline : Spec.copyParagraph_preserves_inline := sorry

/-- Copying the same paragraph settings twice has the same effect as copying them once. -/
theorem copyParagraph_idempotent : Spec.copyParagraph_idempotent := sorry

/-- After setting bold, italic or underline on or off, reading that setting returns the chosen value. -/
theorem setStyle_value : Spec.setStyle_value := sorry

/-- Setting bold, italic or underline to the same on or off value twice has the same effect as doing it once. -/
theorem setStyle_idempotent : Spec.setStyle_idempotent := sorry

end LeanWrite.Proofs
