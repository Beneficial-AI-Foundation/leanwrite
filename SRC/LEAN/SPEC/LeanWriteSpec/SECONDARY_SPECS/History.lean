import LeanWrite

/-!
Secondary dependency specifications: History.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
Committing a snapshot makes precisely that snapshot the current document state.
-/
def commit_snapshot : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (e.commit s).now = s

end LeanWrite.Spec
