import Challenge.Definitions.Correctness.TextAttachmentPositions

namespace LeanWrite.Proofs

/-- Comments and bookmarks stay attached. After a successful replace operation (the one behind typing, deleting and pasting), every comment, bookmark, link or other attached item in the result is one of the items that was there before, with the same identifier, kind, text, data and level; an edit never invents an item or alters one's content. And every item that was there before is still present unless the edit deleted its text: an item covering a stretch of text is removed only when the deleted range is not empty and contains the whole stretch; an item at a single position, such as an image, is removed only when that position lies inside the deleted range. `moveAnnotations_survivors` specifies the positions computed for surviving items. The engine’s range guarantee is part of `invariants_always_hold`. -/
theorem attached_items_stay_attached : Spec.attached_items_stay_attached := sorry

/-- An empty edit leaves the entire annotation array unchanged when all its ranges are ordered. -/
theorem moveAnnotations_empty_edit : Spec.moveAnnotations_empty_edit := sorry

/-- An annotation survives exactly when it is outside the deletion rule, with its original fields and the specified shifted endpoints. Insertion at a table start preserves its start, and insertion at a nonempty annotation end preserves its end. -/
theorem moveAnnotations_survivors : Spec.moveAnnotations_survivors := sorry

end LeanWrite.Proofs
