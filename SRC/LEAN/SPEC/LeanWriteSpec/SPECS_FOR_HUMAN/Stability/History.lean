import LeanWrite

/-!
Primary root specifications: History.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
A content-changing commit clears redo, remembers the preceding snapshot, and retains at most 100 undo snapshots.
-/
def changed_commit_history : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false),
    (e.commit s).future = [] ∧ (e.commit s).past = (e.now :: e.past).take 100 ∧
    (e.commit s).past.length ≤ 100

/--PRIMARY SPEC
If undo history is already within 100 entries, any commit preserves that bound.
-/
def commit_history_bound : Prop :=
  ∀ (e : Editor) (s : Snapshot) (_h : e.past.length ≤ 100),
    (e.commit s).past.length ≤ 100

/--PRIMARY SPEC
Undo moves a snapshot between the two history stacks without changing their combined count.
-/
def undo_history_total : Prop :=
  ∀ (e : Editor),
    e.undo.past.length + e.undo.future.length = e.past.length + e.future.length

/--PRIMARY SPEC
Redo moves a snapshot between the history stacks without changing their combined count.
-/
def redo_history_total : Prop :=
  ∀ (e : Editor),
    e.redo.past.length + e.redo.future.length = e.past.length + e.future.length

/--PRIMARY SPEC
If combined undo/redo history starts within 100 entries, committing keeps it within 100.
-/
def commit_total_history_bound : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : e.past.length + e.future.length ≤ 100),
    (e.commit s).past.length + (e.commit s).future.length ≤ 100

end LeanWrite.Spec
