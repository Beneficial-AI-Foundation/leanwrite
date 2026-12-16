import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Validation

namespace LeanWrite.Proofs

/-- The text check rejects the 32 basic control characters (invisible instructions such as a beep), except line breaks, tabs and page breaks. It accepts all other characters. -/
theorem checkText_iff : Spec.checkText_iff := sorry

/-- Successfully creating a personalized document from one mail-merge entry requires all tracked changes to be accepted or rejected and Track Changes to be off. -/
theorem mergeRecord_requires_resolved_tracking : Spec.mergeRecord_requires_resolved_tracking := sorry

end LeanWrite.Proofs
