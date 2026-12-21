import LeanWrite

/-!
Primary root specifications: TextAttachmentPositions.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Comments and bookmarks stay attached. After a successful replace operation (the one behind typing, deleting and pasting), every comment, bookmark, link or other attached item in the result is one of the items that was there before, with the same identifier, kind, text, data and level; an edit never invents an item or alters one's content. And every item that was there before is still present unless the edit deleted its text: an item covering a stretch of text is removed only when the deleted range is not empty and contains the whole stretch; an item at a single position, such as an image, is removed only when that position lies inside the deleted range. `moveAnnotations_survivors` specifies the positions computed for surviving items. The engine’s range guarantee is part of `invariants_always_hold`.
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

/--PRIMARY SPEC
An empty edit leaves the entire annotation array unchanged when all its ranges are ordered.
-/
def moveAnnotations_empty_edit : Prop :=
  ∀ (marks : Array Annotation) (a : Nat),
    (∀ m ∈ marks, m.first ≤ m.last) → moveAnnotations marks a a 0 = marks

/--PRIMARY SPEC
An annotation survives exactly when it is outside the deletion rule, with its original fields and the specified shifted endpoints. Insertion at a table start preserves its start, and insertion at a nonempty annotation end preserves its end.
-/
def moveAnnotations_survivors : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat) (out : Annotation),
    out ∈ moveAnnotations marks a b n ↔
      ∃ m ∈ marks,
        ¬ (a < b ∧ a ≤ m.first ∧
          ((m.first = m.last ∧ m.first < b) ∨ (m.first ≠ m.last ∧ m.last ≤ b))) ∧
        out = { m with
          first := if m.kind = "table" ∧ a = b ∧ m.first = a then m.first
            else moveBoundary m.first a b n
          last := max (moveBoundary m.first a b n)
            (if a = b ∧ m.first < m.last ∧ m.last = a then m.last
              else moveBoundary m.last a b n) }

end LeanWrite.Spec
