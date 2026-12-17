import LeanWrite

/-!
Primary root specifications: TextAttachmentPositions.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Comments and bookmarks stay attached. After a successful replace operation (the one behind typing, deleting and pasting), every comment, bookmark, link or other attached item in the result is one of the items that was there before, with the same identifier, kind, text, data and level; an edit never invents an item or alters one's content. And every item that was there before is still present unless the edit deleted its text: an item covering a stretch of text is removed only when the deleted range is not empty and contains the whole stretch; an item at a single position, such as an image, is removed only when that position lies inside the deleted range. Where surviving items end up is not stated by any specification; that they stay inside the document is part of `invariants_always_hold`.
-/
def attached_items_stay_attached : Prop :=
  ∀ (e next : State) (a b : Nat) (added : Document),
    e.replaceRich a b added = .ok next →
    (∀ m' ∈ next.now.annotations, ∃ m ∈ e.now.annotations,
      m'.id = m.id ∧ m'.kind = m.kind ∧ m'.text = m.text ∧ m'.data = m.data ∧ m'.level = m.level) ∧
    (∀ m ∈ e.now.annotations,
      (a < b ∧ a ≤ m.first ∧ (if m.first = m.last then m.first < b else m.last ≤ b)) ∨
      ∃ m' ∈ next.now.annotations,
        m'.id = m.id ∧ m'.kind = m.kind ∧ m'.text = m.text ∧ m'.data = m.data ∧ m'.level = m.level)

end LeanWrite.Spec
