import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Stability.Editing

namespace LeanWrite.Proofs

/-- For an accepted selection, the starting position points to an existing character, follows an existing character, or is at the start of the document. -/
theorem select_indices_safe : Spec.select_indices_safe := sorry

/-- The editing logic accepts a selection exactly when its start is no later than its end and both are within the document. This does not rule out crashes or running out of memory. -/
theorem select_succeeds_iff : Spec.select_succeeds_iff := sorry

/-- Replacing text is rejected if the selection starts after it ends or extends beyond the document. -/
theorem replaceRich_rejects_range : Spec.replaceRich_rejects_range := sorry

/-- For a selection within the document with its start no later than its end, replacement is rejected if it would exceed 100,000 character components. A visible symbol can contain several components, such as a letter and a separate accent. -/
theorem replaceRich_rejects_size : Spec.replaceRich_rejects_size := sorry

end LeanWrite.Proofs
