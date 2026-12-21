import LeanWrite

/-!
Primary root specifications: UndoAndRedo.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
The unsaved-changes indicator is exact. A LeanWrite file is computed from seven things: the text with its formatting, the page settings, the attached items (comments, bookmarks, links and the like), the named styles, the tracked changes, the Track Changes switch, and the next identifier. The engine keeps a record of these seven as they were when the file was last saved or opened. The indicator is off exactly when all seven are the same now as in that record. Marking the document as saved copies the current seven into the record, and so turns the indicator off. Two details. Named styles are compared by name, kind and the text of their definition as written to a file. The selection and the formatting for the next typed character are not stored in a file and do not affect the indicator.
-/
def unsaved_changes_indicator_is_exact : Prop :=
  (∀ e : State, e.dirty = false ↔
    (e.now.doc = e.saved.doc ∧ e.now.page = e.saved.page ∧ e.now.annotations = e.saved.annotations ∧
     e.now.styles.map styleKey = e.saved.styles.map styleKey ∧ e.now.tracking = e.saved.tracking ∧
     e.now.nextId = e.saved.nextId ∧ e.now.revisions = e.saved.revisions)) ∧
  (∀ e : State, e.markSaved.dirty = false ∧
    e.markSaved.saved.doc = e.now.doc ∧ e.markSaved.saved.page = e.now.page ∧
    e.markSaved.saved.annotations = e.now.annotations ∧ e.markSaved.saved.styles = e.now.styles ∧
    e.markSaved.saved.tracking = e.now.tracking ∧ e.markSaved.saved.nextId = e.now.nextId ∧
    e.markSaved.saved.revisions = e.now.revisions)

/--PRIMARY SPEC
Undo is a true inverse. Take any successful command other than Undo, Redo, New, and the five commands that open a file. Then one of two things is true. Either the command recorded no Undo step, and the Undo history is exactly as it was. Or it recorded exactly one step: Undo then brings back the complete earlier document, with its text, formatting, attached items, page settings, tracked changes and selection, and Redo after that brings back the complete state the command produced. This holds for every such command, including Replace All and the insert commands, which make several internal edits but count as one step. Limits: only the most recent 100 steps are kept; New and the open commands empty the history; preferences are not part of a step. Not proved here: that a command which records no step changed nothing that would be saved.
-/
def undo_is_a_true_inverse : Prop :=
  ∀ (e next : State) (c : Command) (extra : Extras),
    c.opensFile = false → c ≠ .newDocument → c ≠ .undo → c ≠ .redo →
    e.apply c = .ok (next, extra) →
    next.history = e.history ∨ (next.undo.now = e.now ∧ next.undo.redo = next)

/--PRIMARY SPEC
A commit preserves Undo and Redo history when both the document and the snapshot comparison key are unchanged.
-/
def unchanged_commit_history : Prop :=
  ∀ (e : State) (s : Snapshot),
    (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = true →
    (e.commit s).history = e.history

end LeanWrite.Spec
