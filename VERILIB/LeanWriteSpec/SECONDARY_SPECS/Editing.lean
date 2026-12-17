import LeanWrite

/-!
Secondary dependency specifications: Editing.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
The range checker succeeds exactly for ordered selection endpoints inside the document.
-/
def checkRange_iff : Prop :=
  ∀ (d : Document) (a b : Nat),
    checkRange d a b = .ok () ↔ a ≤ b ∧ b ≤ d.size

/--SECONDARY SPEC
An unordered or out-of-document selection is rejected with the stated error.
-/
def checkRange_rejects : Prop :=
  ∀ (d : Document) (a b : Nat)
    (_h : ¬ (a ≤ b ∧ b ≤ d.size)),
    checkRange d a b = .error "Selection is outside the document."

/--SECONDARY SPEC
A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order.
-/
def replaceRich_characters : Prop :=
  ∀ (e next : Editor) (a b : Nat) (added : Document)
    (_h : e.replaceRich a b added = .ok next),
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
      (e.now.doc.toList.drop b).map (·.char)

end LeanWrite.Spec
