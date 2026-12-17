# Privacy & Security

The former Privacy and Security folders were merged on 12 December 2026.

## Privacy

Requested policy: no information is saved online or to any file except the
intended content of a user-requested save, or preferences explicitly updated
by the user. In **Private mode** (LeanWrite → Preferences), no state data
leaves the app except when the user requests save, print, screenshot or screen
share.

What is proved, for the Lean engine only (file `PrivateMode.lean`):

- In Private mode the engine answers requests only to draw the window, for a
  requested save, for the internal clipboard, or for the settings file; it
  refuses system-clipboard and recovery-copy requests.
- Only the Preferences command changes a preference.
- The running engine is exactly a loop that reads request lines and writes
  reply lines (file `EngineIsolation.lean`), so the engine itself has no means
  of using the camera, microphone, network or files.
- The settings file is computed from the preferences alone.

What is not proved: everything the app's window code does (AppKit on macOS,
Tcl/Tk on Windows and Linux). It is tested,
and it is trusted to state each request's purpose honestly. `SRC/NATIVE/Layout.m`
still writes `.bak` files during a save, and `SRC/NATIVE/Office.m` uses
temporary files during Pages conversion. With Private mode off, recovery
copies are still written. OS-managed caches, swap and platform services are
outside the Lean proof boundary.

## Security

Requested policy (not yet proved): nobody outside the local computer can connect
to the app, and the app sends or receives no information outside that computer,
except when the user explicitly opens or saves a file on a remote volume.
The final example, “the app won't read”, is incomplete; its object is awaiting
clarification and has not been guessed.

There are currently **no checked Security propositions**. The existing dispatch
proofs concern editor state, not transport isolation. Establishing these policies
requires a model and implementation audit of native I/O, subprocesses, platform
services and file access, with the remote-volume exception tied to user intent.
No network isolation guarantee follows from this reorganization.

## Classification

PRIMARY now means a root of the proof dependency graph, including unused
helper-looking statements. This is a structural classification, not a claim
that every root is a user-facing promise.

## Checked primary specifications (16)

### EngineIsolation

Source: [EngineIsolation.lean](EngineIsolation.lean). One statement: the running
engine is the request-and-reply loop, written against an interface with two
operations (read a line, write a line). It holds by definition. Until
16 December 2026 five more primaries (camera, microphone, network and files,
running things on opening, other files) restated this same equation; they were
withdrawn and are now named as consequences in its description, which says that
they are true by construction through Lean's types and are not theorems.

- `engine_only_reads_requests_and_writes_replies`: The Lean engine's only contact with the outside world is reading requests from the app and writing replies to it. What Lean checks is one equation, which holds by definition: the running engine is exactly the request-and-reply loop, connected to the one channel the app provides. That loop is written against an interface with two operations only, read a line and write a line. The following are consequences. They are true by construction, through Lean's types, and are not themselves theorems: a function that is handed only those two operations has no other way to act. The engine has no way to use the camera or the microphone. It cannot open a network connection, and it cannot read or write a file itself, so a document can leave the engine only inside a reply to the app. Opening a document cannot make the engine start a program, run a script or fetch anything. A document cannot make the engine read or write any other file: links and images are stored as data and are never followed. All of this is about the Lean engine. It is not about the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux), which does use files and the screen, nor about the software that reads Word, HTML and Pages files before the engine sees them.

### DocumentOnly

Source: [DocumentOnly.lean](DocumentOnly.lean).

- `saved_file_depends_only_on_document`: A file saved by the Lean engine in LeanWrite's own format is computed from seven things and nothing else: the text with its formatting, the page settings, the comments, bookmarks and other attached items, the named styles, the tracked changes, whether Track Changes is on, and the counter used to number attached items. Two states that agree on those seven produce exactly the same file, so nothing from the Undo history, the selection, the formatting chosen for the next typed text, the preferences, the font list or the spelling word list can be in it.
- `export_depends_only_on_document`: What the Lean engine produces for RTF or ODT export depends only on the current document and selection. Two states holding the same document produce exactly the same output, or the same refusal, whatever their Undo history, preferences, record of the last save, font list or spelling word list. The engine's output therefore cannot contain a user name, machine name, file path or time, because the engine is given none of these. This covers what the Lean engine produces. It does not cover what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) then does with it, nor what Apple's software adds when the macOS app writes Word, HTML or Pages files.
- `opening_leaves_nothing_of_previous_document`: After New, Open or recovery, the Lean engine's state is computed only from the file being opened, the preferences, the font list and the spelling word list. Two engines with the same preferences, fonts and word list end in exactly the same state, or the same refusal, whatever documents and Undo histories they held before. So nothing of the previous document remains, and Undo cannot bring it back.
- `copy_takes_exactly_the_selection`: What the Lean engine hands over for Copy or Cut is exactly the selected text: its formatted form is the RTF of the selected characters and nothing else, and its plain form is their text. Nothing from before or after the selection is included. If the selection overlaps a comment, bookmark or other attached item, the engine refuses instead.
- `deleted_text_is_gone`: Deleted text is really gone. With Track Changes off, a successful replace operation (the one behind typing, deleting and pasting) keeps no copy of the text it removes. The resulting document consists of the characters before the range, the new characters and the characters after the range, and nothing else is added anywhere: the tracked changes are the same ones as before, each holding the same earlier text, and no new one is recorded. Since a saved file depends only on the document (`saved_file_depends_only_on_document`), the removed text is in no file saved afterwards unless the same text also occurs elsewhere in the document. With Track Changes on, the removed text is deliberately kept as a tracked change. Removed text also stays reachable by Undo until the window is closed or another document is opened; the Undo history is never saved.
- `mail_merge_does_not_leak`: Mail merge does not leak between records. A successful mail merge produces exactly one file per record, in the same order. Each file is the LeanWrite file of the document obtained by merging the template with that one record. It is computed from the template and its own record only, so nothing from any other record can appear in it.
- `structured_copy_takes_exactly_the_selection`: Copy with structure hands over exactly the selection and what is attached inside it. Its formatted form is the RTF of the selected characters, its plain form is their text, and its list of attached items holds exactly the items (tables, notes, comments, images, headings, links and so on) that lie wholly inside the selection, each with its position counted from the start of the selection. Nothing from before or after the selection is included, and no item that reaches outside it. This describes what the Lean engine hands over. It does not describe what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) or the operating system then does with it.

### FileContents

Source: [FileContents.lean](FileContents.lean).

- `file_holds_only_the_listed_content`: A saved LeanWrite file holds only the listed content. The file is computed from seven things and nothing else: the text with its formatting, the page settings, the attached items (comments, bookmarks and the like), the named styles, whether Track Changes is on, the tracked changes not yet accepted or rejected, and the counter used to number attached items. Two documents that agree on these seven give the same file. So the cursor position, the formatting chosen for the next typed text, the Undo history, the clipboard and the preferences cannot be in it. That the file gives each of the seven back when opened is the specification `save_and_reopen_loses_nothing`.
- `nesting_limits_are_enforced`: Nesting limits are enforced. The RTF reader refuses to open a group when 128 groups are already open. The ODT reader allows a fixed number of nesting levels for the text of a paragraph, and refuses the text whenever it contains spans nested that many deep; the engine reads every paragraph with 64 levels, so a paragraph holding 64 spans one inside another is always refused. Not proved here: how long reading takes.
- `odt_text_is_escaped`: Text cannot add structure to an ODT file. The ODT writer passes every font name and alignment name through one escaping function, and its output never contains a less-than sign, a greater-than sign or a double quote, whatever the text. Each character of document text is written as the element for a space, the element for a tab, or that same escaped form of the character. So text cannot open or close an XML element or end an attribute. That the writer uses these two functions at every place where text enters the file is `odt_file_is_built_from_escaped_text`.
- `rtf_text_is_escaped`: Text cannot add structure to an RTF file. This holds for every document, with no conditions. The RTF writer writes each character of text in one of six ways: a newline as the paragraph command; a tab as the tab command; a backslash or a brace with a backslash put in front of it; any other printable ASCII character as itself; and every other character as one or two Unicode escapes, each of which is a backslash, the letter u, a whole number and a question mark. So a brace or backslash in the text never reaches the file without a backslash in front of it. What is written for a character is its paragraph commands if it starts a paragraph, its character commands if its formatting changed, and then that escaped form (or the page-break command). A font name is written the same way, character by character, with a semicolon written as a Unicode escape. Not proved here: a statement about the whole file, such as that its braces balance; for documents that meet the conditions of `rtf_export_reads_back` that follows from reading the file back.
- `odt_file_is_built_from_escaped_text`: Every piece of an ODT file is fixed text, a number, or escaped text. Whenever the ODT writer produces a file, the file is exactly: a fixed header; two style definitions for each formatting the document uses; a fixed line; what each character of the document adds, in order; and a fixed ending. A style definition consists of fixed text, whole numbers, and the font name, the alignment name and the colour, each passed through the escaping function `Odt.xml`. What a character adds is some of four tags (open paragraph, open run, close run, close paragraph), which contain only fixed text and a whole number, followed for every character except a paragraph end by the character itself in the escaped form `Odt.textXml`. Together with `odt_text_is_escaped` this says no text from the document reaches the file unescaped. Not proved: that the result is a valid ODT file.

### PrivateMode

Source: [PrivateMode.lean](PrivateMode.lean).

- `private_mode_confines_content`: While Private mode is on, the Lean engine answers a request only for one of four purposes: to draw the window (which is all that printing, a screenshot or screen sharing can show), for a save the user asked for, for Copy or Cut into LeanWrite's own internal buffer, or to write the settings file. Every request to put content on the system clipboard or into an automatic recovery copy fails. This covers the Lean engine only: the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) is tested, not proved, and is trusted to state each request's purpose honestly.
- `only_preferences_command_changes_preferences`: Only the Preferences command can change a preference. After any other command succeeds, every preference, including Private mode, is exactly what it was before. So nothing but the user's own setting can turn Private mode off.
- `settings_file_holds_only_preferences`: The contents the engine produces for the settings file depend on the preferences and on nothing else. Two states with the same preferences produce exactly the same settings file, whatever their documents, selections, histories or fonts. So the settings file cannot contain any document content.

[All primary roots](../README.md) · [Secondary dependencies](../../SECONDARY_SPECS/README.md) · [Complete graph](../../../DEPENDENCIES.md).
