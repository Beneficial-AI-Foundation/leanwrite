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

/--SECONDARY SPEC
An empty edit leaves each text boundary at its original position.
-/
def moveBoundary_empty_edit : Prop :=
  ∀ (p a : Nat), moveBoundary p a a 0 = p

/--SECONDARY SPEC
Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
-/
def checkText_iff : Prop :=
  ∀ (s : String),
    checkText s = .ok () ↔
    ∀ c ∈ s.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)

end LeanWrite.Spec
