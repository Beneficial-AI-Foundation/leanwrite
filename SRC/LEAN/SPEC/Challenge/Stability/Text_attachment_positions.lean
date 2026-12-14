import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Stability.Anchors

namespace LeanWrite.Proofs

/-- When an edit shifts text attachment positions, such as the ends of a bookmark, their order is preserved. Positions may become equal. -/
theorem moveBoundary_monotone : Spec.moveBoundary_monotone := sorry

/-- Updating attached items, such as comments and bookmarks, after an edit never increases their number. Items covered by a deletion may be removed. -/
theorem moveAnnotations_count : Spec.moveAnnotations_count := sorry

/-- If attached items and the edited range start and end in order within the document, every remaining item does so after the edit. -/
theorem moveAnnotations_bounds : Spec.moveAnnotations_bounds := sorry

end LeanWrite.Proofs
