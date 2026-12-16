import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Serialization

namespace LeanWrite.Proofs

/-- For characters numbered 65,536 or higher in the international character list, including many emoji, reading their two Rich Text Format (RTF) codes on their own with default settings restores the character. This proves recovery of individual characters, not whole files. -/
theorem supplementary_unicode_roundtrip : Spec.supplementary_unicode_roundtrip := sorry

/-- Characters numbered 65,536 or higher in the international character list, including many emoji, are written to Rich Text Format (RTF) using the prescribed pair of number codes that represent the character. -/
theorem escape_supplementary : Spec.escape_supplementary := sorry

/-- A LeanWrite file cannot always restore the complete editing state because it does not record which text was selected. This proves a limitation, not that all document content survives saving and reopening. -/
theorem no_full_snapshot_decoder : Spec.no_full_snapshot_decoder := sorry

end LeanWrite.Proofs
