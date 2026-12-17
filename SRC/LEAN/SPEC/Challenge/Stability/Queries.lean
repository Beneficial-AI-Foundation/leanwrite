import Challenge.Definitions.Stability.Queries

namespace LeanWrite.Proofs

/-- No request that only asks for something (the current state, a file to save, the selection to copy, a recovery copy, the settings file, spelling suggestions, a mail merge) changes the Lean engine's state in any way: when such a request is accepted, the state afterwards is exactly the state before. -/
theorem queries_never_change_state : Spec.queries_never_change_state := sorry

/-- Whenever the Lean engine produces a recovery copy, its content is identical to the content the engine would produce for Save at that moment. In Private mode the engine produces no recovery copy. -/
theorem recovery_copy_is_what_save_writes : Spec.recovery_copy_is_what_save_writes := sorry

/-- The window shows the state and nothing else. The description from which the window is drawn is exactly the following 18 entries, each computed from the engine's state as listed, followed by whatever the request itself returned (a file to save, search results and so on): the text runs, the selection, the formatting for the next typed character, the unsaved-changes indicator, whether Undo and Redo are available, the page settings, the attached items, the named styles, the Track Changes switch, the tracked changes (with the plain text each replaced, and for a deletion that a later change deleted across, the number of that change and where in its text the deletion stood), the outline, the character count, the preferences, and the words to underline as misspelled, which are computed only when spelling checks are on. The font list and the spelling word list are not in it. Not covered: how the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) draws the description. -/
theorem window_description_is_exactly_the_listed_entries : Spec.window_description_is_exactly_the_listed_entries := sorry

end LeanWrite.Proofs
