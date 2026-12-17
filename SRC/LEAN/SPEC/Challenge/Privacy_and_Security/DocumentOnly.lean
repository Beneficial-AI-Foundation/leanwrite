import Challenge.Definitions.Privacy_and_Security.DocumentOnly

namespace LeanWrite.Proofs

/-- A file saved by the Lean engine in LeanWrite's own format is computed from seven things and nothing else: the text with its formatting, the page settings, the comments, bookmarks and other attached items, the named styles, the tracked changes, whether Track Changes is on, and the counter used to number attached items. Two states that agree on those seven produce exactly the same file, so nothing from the Undo history, the selection, the formatting chosen for the next typed text, the preferences, the font list or the spelling word list can be in it. -/
theorem saved_file_depends_only_on_document : Spec.saved_file_depends_only_on_document := sorry

/-- What the Lean engine produces for RTF or ODT export depends only on the current document and selection. Two states holding the same document produce exactly the same output, or the same refusal, whatever their Undo history, preferences, record of the last save, font list or spelling word list. The engine's output therefore cannot contain a user name, machine name, file path or time, because the engine is given none of these. This covers what the Lean engine produces. It does not cover what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) then does with it, nor what Apple's software adds when the macOS app writes Word, HTML or Pages files. -/
theorem export_depends_only_on_document : Spec.export_depends_only_on_document := sorry

/-- After New, Open or recovery, the Lean engine's state is computed only from the file being opened, the preferences, the font list and the spelling word list. Two engines with the same preferences, fonts and word list end in exactly the same state, or the same refusal, whatever documents and Undo histories they held before. So nothing of the previous document remains, and Undo cannot bring it back. -/
theorem opening_leaves_nothing_of_previous_document : Spec.opening_leaves_nothing_of_previous_document := sorry

/-- What the Lean engine hands over for Copy or Cut is exactly the selected text: its formatted form is the RTF of the selected characters and nothing else, and its plain form is their text. Nothing from before or after the selection is included. If the selection overlaps a comment, bookmark or other attached item, the engine refuses instead. -/
theorem copy_takes_exactly_the_selection : Spec.copy_takes_exactly_the_selection := sorry

/-- Copy with structure hands over exactly the selection and what is attached inside it. Its formatted form is the RTF of the selected characters, its plain form is their text, and its list of attached items holds exactly the items (tables, notes, comments, images, headings, links and so on) that lie wholly inside the selection, each with its position counted from the start of the selection. Nothing from before or after the selection is included, and no item that reaches outside it. This describes what the Lean engine hands over. It does not describe what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) or the operating system then does with it. -/
theorem structured_copy_takes_exactly_the_selection : Spec.structured_copy_takes_exactly_the_selection := sorry

/-- Deleted text is really gone. With Track Changes off, a successful replace operation (the one behind typing, deleting and pasting) keeps no copy of the text it removes. The resulting document consists of the characters before the range, the new characters and the characters after the range, and nothing else is added anywhere: the tracked changes are the same ones as before, each holding the same earlier text, and no new one is recorded. Since a saved file depends only on the document (`saved_file_depends_only_on_document`), the removed text is in no file saved afterwards unless the same text also occurs elsewhere in the document. With Track Changes on, the removed text is deliberately kept as a tracked change. Removed text also stays reachable by Undo until the window is closed or another document is opened; the Undo history is never saved. -/
theorem deleted_text_is_gone : Spec.deleted_text_is_gone := sorry

/-- Mail merge does not leak between records. A successful mail merge produces exactly one file per record, in the same order. Each file is the LeanWrite file of the document obtained by merging the template with that one record. It is computed from the template and its own record only, so nothing from any other record can appear in it. -/
theorem mail_merge_does_not_leak : Spec.mail_merge_does_not_leak := sorry

end LeanWrite.Proofs
