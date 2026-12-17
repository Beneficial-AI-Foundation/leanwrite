import LeanWrite

/-!
Primary root specifications: History.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
When an undo step exists, undo followed by redo restores the entire editor, not just visible text.
-/
def undo_redo : Prop :=
  ∀ (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (_h : e.past = s :: rest),
    e.undo.redo = e

/--PRIMARY SPEC
When a redo step exists, redo followed by undo restores the entire editor.
-/
def redo_undo : Prop :=
  ∀ (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (_h : e.future = s :: rest),
    e.redo.undo = e

/--PRIMARY SPEC
Undo with no earlier snapshot leaves the editor unchanged.
-/
def undo_empty : Prop :=
  ∀ (e : Editor) (_h : e.past = []),
    e.undo = e

/--PRIMARY SPEC
Redo with no later snapshot leaves the editor unchanged.
-/
def redo_empty : Prop :=
  ∀ (e : Editor) (_h : e.future = []),
    e.redo = e

/--PRIMARY SPEC
Committing an edit preserves the last-saved baseline and the configured font catalogue.
-/
def commit_preserves_saved : Prop :=
  ∀ (e : Editor) (s : Snapshot),
    (e.commit s).saved = e.saved ∧ (e.commit s).savedExtras = e.savedExtras ∧
    (e.commit s).fontCatalog = e.fontCatalog

/--PRIMARY SPEC
When both the document and its snapshotExtras value are unchanged, committing preserves undo and redo history.
-/
def unchanged_commit_history : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = true),
    (e.commit s).past = e.past ∧ (e.commit s).future = e.future

/--PRIMARY SPEC
Undoing a content-changing commit restores the previous current snapshot.
-/
def changed_commit_undo : Prop :=
  ∀ (e : Editor) (s : Snapshot)
    (_h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false),
    (e.commit s).undo.now = e.now

/--PRIMARY SPEC
Undo does not change the saved baseline or the font catalogue.
-/
def undo_preserves_saved : Prop :=
  ∀ (e : Editor),
    e.undo.saved = e.saved ∧ e.undo.savedExtras = e.savedExtras ∧
    e.undo.fontCatalog = e.fontCatalog

/--PRIMARY SPEC
Redo does not change the saved baseline or the font catalogue.
-/
def redo_preserves_saved : Prop :=
  ∀ (e : Editor),
    e.redo.saved = e.saved ∧ e.redo.savedExtras = e.savedExtras ∧
    e.redo.fontCatalog = e.fontCatalog

/--PRIMARY SPEC
Marking content as saved preserves the current snapshot, both history stacks and the font catalogue.
-/
def markSaved_preserves_state : Prop :=
  ∀ (e : Editor),
    e.markSaved.now = e.now ∧ e.markSaved.past = e.past ∧
    e.markSaved.future = e.future ∧ e.markSaved.fontCatalog = e.fontCatalog

/--PRIMARY SPEC
Marking an editor saved twice has exactly the same effect as doing it once.
-/
def markSaved_idempotent : Prop :=
  ∀ (e : Editor),
    e.markSaved.markSaved = e.markSaved

/--PRIMARY SPEC
If the metadata serialization is nonempty, marking saved clears the dirty flag. Nonemptiness is an explicit hypothesis because the library serializer is opaque.
-/
def markSaved_clean : Prop :=
  ∀ (e : Editor) (_h : (snapshotExtras e.now).isEmpty = false),
    e.markSaved.dirty = false

/--PRIMARY SPEC
Marking an editor saved records its current content and clears the unsaved-changes flag.
-/
def markSaved_clears_dirty : Prop :=
  ∀ (e : Editor), e.markSaved.saved = e.now.doc ∧
    e.markSaved.savedExtras = snapshotExtras e.now ∧ e.markSaved.dirty = false

end LeanWrite.Spec
