import LeanWrite

/-!
Primary root specifications: Validation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
-/
def checkText_iff : Prop :=
  ∀ (s : String),
    checkText s = .ok () ↔
    ∀ c ∈ s.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)

/--PRIMARY SPEC
Successful record merging requires no pending revisions and tracking to be disabled.
-/
def mergeRecord_requires_resolved_tracking : Prop :=
  ∀ (s out : Snapshot) (record : Lean.Json)
    (_h : mergeRecord s record = .ok out),
    s.revisions.isEmpty = true ∧ s.tracking = false

end LeanWrite.Spec
