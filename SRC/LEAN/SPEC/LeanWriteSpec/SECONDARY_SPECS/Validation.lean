import LeanWrite

namespace LeanWrite.Spec

/--SECONDARY SPEC
Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
-/
def checkText_iff : Prop :=
  ∀ (s : String),
    checkText s = .ok () ↔
    ∀ c ∈ s.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)

end LeanWrite.Spec
