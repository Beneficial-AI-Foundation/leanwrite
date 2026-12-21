# Stability

Requested policy (not yet proved): no out-of-document memory writes or other
crashes, with explicit justified hypotheses, and no attempt to allocate more
memory than is available.

The checked propositions below establish logical range validation, annotation
bounds, document/record limits and history-entry bounds. They do not establish
byte-level memory safety, bound peak memory in bytes, or prove crash freedom.
Their existing hypotheses remain verbatim in the Lean declarations.

The requested `malloc` guarantee cannot currently be proved for this app.
There is no modeled available-memory budget or verified allocation gate covering
Lean runtime, Objective-C, AppKit and parser allocations. For example,
`SRC/LEAN/CODE/LeanWrite/Main.lean` reads a whole input line before checking its
byte limit, and a replacement document is constructed before its final size
check. A character count or history-entry bound is not a byte-allocation bound.

A meaningful future theorem would need a defined budget of reserved memory,
accounting for live objects, temporary buffers, allocator overhead and concurrent
work; every allocation must be checked against the remaining reservation and
failure handled. Any runtime/OS reservation assumptions must be stated and
justified separately. Merely assuming all allocations fit would assume the very
claim being requested. A point-in-time free-memory observation alone does not
reserve memory for a later allocation. No such theorem is added in this move.

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (13)

### Invariants

Source: [Invariants.lean](Invariants.lean).

- `invariants_always_hold`: After any sequence of requests, starting from a new empty document, the state the Lean engine holds is well formed: the selection lies inside the document; every comment, bookmark and other attached item, and every tracked change, starts and ends inside the document, with its start not after its end; the document has at most 10 million characters; Undo and Redo together hold at most 100 steps; the text contains no control characters other than newline, tab and page break; and alignment, indents and spacing are the same throughout each paragraph. The engine enforces this itself: it checks every new state and refuses any request whose result would break one of these rules, leaving the state as it was.
- `consistency_check_never_refuses_an_edit`: The engine's consistency check never refuses an editing command. Start from a new empty document and send any sequence of requests. In the state reached, take any command other than the five that open a file. If the command itself succeeds, the state it produces is well formed, so the consistency check that follows has nothing to object to. This holds for all 30 such commands: typing, deleting and pasting, formatting, lists, styles, Find and Replace, attached items, inserted objects, fields, page settings, Track Changes, Undo and Redo, and the rest. For the five commands that open a file, the check is the validation of the file: a file is accepted only if the document read from it is well formed. Other limits, such as the maximum file size, can still refuse a command.
- `no_path_bypasses_text_checks`: No path bypasses the checks on text. After any sequence of requests, whether the text arrived by typing, pasting, opening a file, importing, mail merge fields, Replace All or any other command, the document's whole text would be accepted by the same check that typing applies, and the document has at most 10 million characters.
- `opened_files_pass_the_consistency_check`: An opened file always passes the consistency check. Whenever one of the five file-opening commands succeeds (open RTF, open a LeanWrite file, restore a recovery copy, open ODT, open a converted document), the new state passes the same consistency check that is applied after every request: the selection, the attached items and the tracked changes lie inside the document, the document has at most 10 million characters and no forbidden control character, each paragraph has one set of paragraph settings, and the Undo history is within its limit. This holds because each opening command checks what was read from the file and refuses it otherwise; it does not say that the file readers never produce such content. Not covered: the two further checks made after every request (the RTF size limit and that the document can be saved and reopened), which can still refuse an opened file.

### Queries

Source: [Queries.lean](Queries.lean).

- `queries_never_change_state`: No request that only asks for something (the current state, a file to save, the selection to copy, a recovery copy, the settings file, spelling suggestions, a mail merge) changes the Lean engine's state in any way: when such a request is accepted, the state afterwards is exactly the state before.
- `recovery_copy_is_what_save_writes`: Whenever the Lean engine produces a recovery copy, its content is identical to the content the engine would produce for Save at that moment. In Private mode the engine produces no recovery copy.
- `window_description_is_exactly_the_listed_entries`: The window shows the state and nothing else. The description from which the window is drawn is exactly the following 18 entries, each computed from the engine's state as listed, followed by whatever the request itself returned (a file to save, search results and so on): the text runs, the selection, the formatting for the next typed character, the unsaved-changes indicator, whether Undo and Redo are available, the page settings, the attached items, the named styles, the Track Changes switch, the tracked changes (with the plain text each replaced, and for a deletion that a later change deleted across, the number of that change and where in its text the deletion stood), the outline, the character count, the preferences, and the words to underline as misspelled, which are computed only when spelling checks are on. The font list and the spelling word list are not in it. Not covered: how the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) draws the description.

### InputChecks

Source: [InputChecks.lean](InputChecks.lean).

- `validatePage_dimensions`: Accepted page settings have a width and height of 2 to 40 inches and leave a text area at least 1 inch wide and 1 inch high inside the margins.
- `mergeFiles_record_limit`: A successful mail merge, which creates personalized documents from a list of entries, uses between 1 and 1,000 entries.
- `oversized_files_are_refused`: Oversized files are refused. RTF text larger than 200 MB is always refused by the RTF reader, whatever it contains. A LeanWrite file is accepted only if it is at most 1 GB and the document in it has at most 10 million characters. Other limits are separate statements: at most 1,000 mail-merge records (`mergeFiles_record_limit`) and at most 10 million characters after any edit (`invariants_always_hold`). Not proved here: the limit of 128 nested groups in RTF and 64 levels in ODT, which are tested only; and how long a file takes to process.
- `validatePage_iff`: Page settings pass validation exactly when dimensions, margins, headers, footers, page numbers, running text and tab stops meet their limits.
- `validateAnnotation_iff`: An annotation passes validation exactly when its range, kind, fields, text and kind-specific requirements are valid. Document-wide count, identifier uniqueness and bookmark uniqueness are enforced at their respective entry points.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).

### Spelling

Source: [Spelling.lean](Spelling.lean).

- `spelling_never_changes_the_document`: Spelling checks never change the document. Changing a preference, which includes turning spelling checks on or off, and supplying the spelling word list both leave the document, the selection, the Undo history and the record of the last saved file exactly as they were. Every spelling mark lies inside the document and covers at least one character. A word is marked only if the checker does not accept it, and a word that is in the word list exactly as written is always accepted, so it is never marked. Not covered: whether the word list itself is correct, and how the marks are drawn.
