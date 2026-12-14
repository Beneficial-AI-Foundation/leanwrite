import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Anchors

namespace LeanWrite.Proofs

/-- A text attachment position, such as the end of a bookmark, stays put if it is before the edited text. -/
theorem moveBoundary_before : Spec.moveBoundary_before := sorry

/-- A text attachment position at or after the end of a replacement shifts by the number of characters added minus the number removed, provided the replacement starts no later than it ends. -/
theorem moveBoundary_after : Spec.moveBoundary_after := sorry

/-- A text attachment position inside replaced text moves to the start of the replacement. -/
theorem moveBoundary_inside : Spec.moveBoundary_inside := sorry

/-- An edit that adds and removes no text leaves all text attachment positions unchanged. -/
theorem moveBoundary_empty_edit : Spec.moveBoundary_empty_edit := sorry

/-- Every attached item that remains after an edit retains its original identity, type, text, stored information and level, such as a heading level. -/
theorem moveAnnotations_preserves_identity : Spec.moveAnnotations_preserves_identity := sorry

end LeanWrite.Proofs
