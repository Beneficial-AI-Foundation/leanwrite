import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Editing

namespace LeanWrite.Proofs

/-- Selecting text successfully updates the selection and may change formatting for future typing. It preserves the document and its settings, undo and redo history, saved-state records and font list. -/
theorem select_spec : Spec.select_spec := sorry

/-- Preparing text for formatting creates one stored entry per character component, such as a letter or a separate accent. A single visible symbol can contain several components. -/
theorem textDocument_size : Spec.textDocument_size := sorry

/-- Preparing text for formatting and then reading back just its characters returns exactly the original text. -/
theorem textDocument_plainText : Spec.textDocument_plainText := sorry

/-- The text has exactly one character component per stored text entry. A visible symbol may use several components, such as a letter and a separate accent. -/
theorem plainText_length : Spec.plainText_length := sorry

/-- After a successful replacement, the new character count equals the old count minus what was removed plus what was inserted, and stays within the limit. The cursor sits just after the inserted text, with nothing selected. -/
theorem replaceRich_size_and_caret : Spec.replaceRich_size_and_caret := sorry

/-- A successful replacement leaves exactly the original text before the selection, then the inserted text, then the original text after the selection. -/
theorem replaceRich_characters : Spec.replaceRich_characters := sorry

end LeanWrite.Proofs
