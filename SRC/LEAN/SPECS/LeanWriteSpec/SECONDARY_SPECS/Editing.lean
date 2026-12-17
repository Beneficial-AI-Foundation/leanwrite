import LeanWrite

/-!
Secondary dependency specifications: Editing.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
An unordered or out-of-document selection is rejected with the stated error.
-/
def checkRange_rejects : Prop :=
  ∀ (d : Document) (a b : Nat)
    (_h : ¬ (a ≤ b ∧ b ≤ d.size)),
    checkRange d a b = .error "Selection is outside the document."

end LeanWrite.Spec
