import LeanWrite

/-!
# 2. Undo and saved-state integrity — make edits recoverable

High priority: undo/redo must restore complete editor states, and history management must not corrupt the saved baseline. Bounds concern snapshot counts, not total memory.


SECONDARY specifications: Internal supporting laws for reasoning about the user-facing contracts. Users need not read these helper statements.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
Committing a snapshot makes precisely that snapshot the current document state.
-/
def commit_snapshot : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (e.commit s).now = s

/--SECONDARY SPEC
If undo history is already within 100 entries, any commit preserves that bound.
-/
def commit_history_bound : Prop :=
  ∀ (e : Editor) (s : Snapshot) (_h : e.past.length ≤ 100),
    (e.commit s).past.length ≤ 100

/--SECONDARY SPEC
Undo moves a snapshot between the two history stacks without changing their combined count.
-/
def undo_history_total : Prop :=
  ∀ (e : Editor),
    e.undo.past.length + e.undo.future.length = e.past.length + e.future.length

/--SECONDARY SPEC
Redo moves a snapshot between the history stacks without changing their combined count.
-/
def redo_history_total : Prop :=
  ∀ (e : Editor),
    e.redo.past.length + e.redo.future.length = e.past.length + e.future.length

end LeanWrite.Spec
