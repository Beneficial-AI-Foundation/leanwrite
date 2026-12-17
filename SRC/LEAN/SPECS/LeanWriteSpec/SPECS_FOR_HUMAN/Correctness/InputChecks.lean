import LeanWrite

/-!
Primary root specifications: InputChecks.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Successfully creating a personalized document from one mail-merge entry requires all tracked changes to be accepted or rejected and Track Changes to be off.
-/
def mergeRecord_requires_resolved_tracking : Prop :=
  ∀ (s out : Snapshot) (record : Lean.Json)
    (_h : mergeRecord s record = .ok out),
    s.revisions.isEmpty = true ∧ s.tracking = false

end LeanWrite.Spec
