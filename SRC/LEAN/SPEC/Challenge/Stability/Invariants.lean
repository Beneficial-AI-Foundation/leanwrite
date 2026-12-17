import Challenge.Definitions.Stability.Invariants

namespace LeanWrite.Proofs

/-- After any sequence of requests, starting from a new empty document, the state the Lean engine holds is well formed: the selection lies inside the document; every comment, bookmark and other attached item, and every tracked change, starts and ends inside the document, with its start not after its end; the document has at most 10 million characters; Undo and Redo together hold at most 100 steps; the text contains no control characters other than newline, tab and page break; and alignment, indents and spacing are the same throughout each paragraph. The engine enforces this itself: it checks every new state and refuses any request whose result would break one of these rules, leaving the state as it was. -/
theorem invariants_always_hold : Spec.invariants_always_hold := sorry

/-- The engine's consistency check never refuses an editing command. Start from a new empty document and send any sequence of requests. In the state reached, take any command other than the five that open a file. If the command itself succeeds, the state it produces is well formed, so the consistency check that follows has nothing to object to. This holds for all 30 such commands: typing, deleting and pasting, formatting, lists, styles, Find and Replace, attached items, inserted objects, fields, page settings, Track Changes, Undo and Redo, and the rest. For the five commands that open a file, the check is the validation of the file: a file is accepted only if the document read from it is well formed. Other limits, such as the maximum file size, can still refuse a command. -/
theorem consistency_check_never_refuses_an_edit : Spec.consistency_check_never_refuses_an_edit := sorry

/-- No path bypasses the checks on text. After any sequence of requests, whether the text arrived by typing, pasting, opening a file, importing, mail merge fields, Replace All or any other command, the document's whole text would be accepted by the same check that typing applies, and the document has at most 10 million characters. -/
theorem no_path_bypasses_text_checks : Spec.no_path_bypasses_text_checks := sorry

/-- An opened file always passes the consistency check. Whenever one of the five file-opening commands succeeds (open RTF, open a LeanWrite file, restore a recovery copy, open ODT, open a converted document), the new state passes the same consistency check that is applied after every request: the selection, the attached items and the tracked changes lie inside the document, the document has at most 10 million characters and no forbidden control character, each paragraph has one set of paragraph settings, and the Undo history is within its limit. This holds because each opening command checks what was read from the file and refuses it otherwise; it does not say that the file readers never produce such content. Not covered: the two further checks made after every request (the RTF size limit and that the document can be saved and reopened), which can still refuse an opened file. -/
theorem opened_files_pass_the_consistency_check : Spec.opened_files_pass_the_consistency_check := sorry

end LeanWrite.Proofs
