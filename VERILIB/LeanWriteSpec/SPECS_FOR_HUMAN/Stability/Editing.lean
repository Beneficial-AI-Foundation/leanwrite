import LeanWrite

/-!
Primary root specifications: Editing.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case.
-/
def select_indices_safe : Prop :=
  ∀ (e : Editor) (a b : Nat)
    (_h : checkRange e.now.doc a b = .ok ()),
    (a < e.now.doc.size ∨ (a > 0 ∧ a - 1 < e.now.doc.size) ∨ a = 0)

/--PRIMARY SPEC
Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure.
-/
def select_succeeds_iff : Prop :=
  ∀ (e : Editor) (a b : Nat),
    (∃ next, e.select a b = .ok next) ↔ a ≤ b ∧ b ≤ e.now.doc.size

/--PRIMARY SPEC
Replacing an invalid selection is rejected before a replacement can succeed.
-/
def replaceRich_rejects_range : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_h : ¬ (a ≤ b ∧ b ≤ e.now.doc.size)),
    e.replaceRich a b added = .error "Selection is outside the document."

/--PRIMARY SPEC
With a valid selection, replacement that would exceed the character limit is rejected.
-/
def replaceRich_rejects_size : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_hr : a ≤ b ∧ b ≤ e.now.doc.size)
    (_hs : maxCharacters < e.now.doc.size - (b - a) + added.size),
    e.replaceRich a b added = .error "Documents are limited to 100,000 Unicode characters."

end LeanWrite.Spec
