import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.History

namespace LeanWrite.Proofs

/-- When Undo is available, Undo followed by Redo restores the entire stored editing state, including the text, settings and history. -/
theorem undo_redo : Spec.undo_redo := sorry

/-- When Redo is available, Redo followed by Undo restores the entire stored editing state, including the text, settings and history. -/
theorem redo_undo : Spec.redo_undo := sorry

/-- When there is nothing to undo, Undo leaves the stored editing state unchanged. -/
theorem undo_empty : Spec.undo_empty := sorry

/-- When there is nothing to redo, Redo leaves the stored editing state unchanged. -/
theorem redo_empty : Spec.redo_empty := sorry

/-- Recording an edit leaves the remembered last-saved content and the available font list unchanged. -/
theorem commit_preserves_saved : Spec.commit_preserves_saved := sorry

/-- Recording an edit that changes no content that can be saved leaves the undo and redo histories unchanged. -/
theorem unchanged_commit_history : Spec.unchanged_commit_history := sorry

/-- Undoing a newly recorded change to content that can be saved restores the previous document, settings and selection. -/
theorem changed_commit_undo : Spec.changed_commit_undo := sorry

/-- Undo leaves the remembered last-saved content and the available font list unchanged. -/
theorem undo_preserves_saved : Spec.undo_preserves_saved := sorry

/-- Redo leaves the remembered last-saved content and the available font list unchanged. -/
theorem redo_preserves_saved : Spec.redo_preserves_saved := sorry

/-- Marking the document as saved leaves its current content, settings, selection, undo and redo histories, and available font list unchanged. -/
theorem markSaved_preserves_state : Spec.markSaved_preserves_state := sorry

/-- Marking the document as saved twice has the same effect as doing it once. -/
theorem markSaved_idempotent : Spec.markSaved_idempotent := sorry

/-- Marking the document as saved clears its unsaved-changes indicator, provided the text used to store its extra information, such as page settings and comments, is not empty. -/
theorem markSaved_clean : Spec.markSaved_clean := sorry

end LeanWrite.Proofs
