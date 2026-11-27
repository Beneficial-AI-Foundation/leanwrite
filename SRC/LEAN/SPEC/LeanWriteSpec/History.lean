import LeanWrite

/-!
# 2. Undo and saved-state integrity — make edits recoverable

High priority: undo/redo must restore complete editor states, and history management must not corrupt the saved baseline. Bounds concern snapshot counts, not total memory.
-/
namespace LeanWrite.Spec

/-- When an undo step exists, undo followed by redo restores the entire editor, not just visible text. -/
def undo_redo : Prop :=
  ∀ (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (_h : e.past = s :: rest),
    e.undo.redo = e

/-- When a redo step exists, redo followed by undo restores the entire editor. -/
def redo_undo : Prop :=
  ∀ (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (_h : e.future = s :: rest),
    e.redo.undo = e

/-- Undo with no earlier snapshot leaves the editor unchanged. -/
def undo_empty : Prop :=
  ∀ (e : Editor) (_h : e.past = []),
    e.undo = e

/-- Redo with no later snapshot leaves the editor unchanged. -/
def redo_empty : Prop :=
  ∀ (e : Editor) (_h : e.future = []),
    e.redo = e

/-- Committing a snapshot makes precisely that snapshot the current document state. -/
def commit_snapshot : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (e.commit s).now = s

/-- Committing an edit preserves the last-saved baseline and the configured font catalogue. -/
def commit_preserves_saved : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (e.commit s).saved = e.saved ∧ (e.commit s).savedExtras = e.savedExtras ∧
    (e.commit s).fontCatalog = e.fontCatalog

/-- A content-changing commit clears redo, remembers the preceding snapshot, and retains at most 100 undo snapshots. -/
def changed_commit_history : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false),
    (e.commit s).future = [] ∧ (e.commit s).past = (e.now :: e.past).take 100 ∧
    (e.commit s).past.length ≤ 100

/-- A commit that does not change persistent content leaves both history stacks unchanged. -/
def unchanged_commit_history : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = true),
    (e.commit s).past = e.past ∧ (e.commit s).future = e.future

/-- If undo history is already within 100 entries, any commit preserves that bound. -/
def commit_history_bound : Prop :=
  ∀ (e : Editor) (s : Snapshot) (_h : e.past.length ≤ 100),
    (e.commit s).past.length ≤ 100

/-- Undoing a content-changing commit restores the previous current snapshot. -/
def changed_commit_undo : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false),
    (e.commit s).undo.now = e.now

/-- Undo does not change the saved baseline or the font catalogue. -/
def undo_preserves_saved : Prop :=
  ∀ (e : Editor),
    e.undo.saved = e.saved ∧ e.undo.savedExtras = e.savedExtras ∧
    e.undo.fontCatalog = e.fontCatalog

/-- Redo does not change the saved baseline or the font catalogue. -/
def redo_preserves_saved : Prop :=
  ∀ (e : Editor),
    e.redo.saved = e.saved ∧ e.redo.savedExtras = e.savedExtras ∧
    e.redo.fontCatalog = e.fontCatalog

/-- Undo moves a snapshot between the two history stacks without changing their combined count. -/
def undo_history_total : Prop :=
  ∀ (e : Editor),
    e.undo.past.length + e.undo.future.length = e.past.length + e.future.length

/-- Redo moves a snapshot between the history stacks without changing their combined count. -/
def redo_history_total : Prop :=
  ∀ (e : Editor),
    e.redo.past.length + e.redo.future.length = e.past.length + e.future.length

/-- If combined undo/redo history starts within 100 entries, committing keeps it within 100. -/
def commit_total_history_bound : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : e.past.length + e.future.length ≤ 100),
    (e.commit s).past.length + (e.commit s).future.length ≤ 100

/-- Marking content as saved preserves the current snapshot, both history stacks and the font catalogue. -/
def markSaved_preserves_state : Prop :=
  ∀ (e : Editor),
    e.markSaved.now = e.now ∧ e.markSaved.past = e.past ∧
    e.markSaved.future = e.future ∧ e.markSaved.fontCatalog = e.fontCatalog

/-- Marking an editor saved twice has exactly the same effect as doing it once. -/
def markSaved_idempotent : Prop :=
  ∀ (e : Editor),
    e.markSaved.markSaved = e.markSaved

/-- If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque. -/
def markSaved_clean : Prop :=
  ∀ (e : Editor) (_h : (snapshotExtras e.now).isEmpty = false),
    e.markSaved.dirty = false

end LeanWrite.Spec
