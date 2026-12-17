import LeanWrite

/-!
Primary root specifications: DocumentOnly.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
A file saved by the Lean engine in LeanWrite's own format is computed from seven things and nothing else: the text with its formatting, the page settings, the comments, bookmarks and other attached items, the named styles, the tracked changes, whether Track Changes is on, and the counter used to number attached items. Two states that agree on those seven produce exactly the same file, so nothing from the Undo history, the selection, the formatting chosen for the next typed text, the preferences, the font list or the spelling word list can be in it.
-/
def saved_file_depends_only_on_document : Prop :=
  ∀ (s t : State),
    s.now.doc = t.now.doc → s.now.page = t.now.page →
    s.now.annotations = t.now.annotations → s.now.styles = t.now.styles →
    s.now.revisions = t.now.revisions → s.now.tracking = t.now.tracking →
    s.now.nextId = t.now.nextId →
    s.answer .exportNative = t.answer .exportNative

/--PRIMARY SPEC
What the Lean engine produces for RTF or ODT export depends only on the current document and selection. Two states holding the same document produce exactly the same output, or the same refusal, whatever their Undo history, preferences, record of the last save, font list or spelling word list. The engine's output therefore cannot contain a user name, machine name, file path or time, because the engine is given none of these. This covers what the Lean engine produces. It does not cover what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) then does with it, nor what Apple's software adds when the macOS app writes Word, HTML or Pages files.
-/
def export_depends_only_on_document : Prop :=
  ∀ (s t : State), s.now = t.now →
    s.answer .exportRtf = t.answer .exportRtf ∧ s.answer .exportOdt = t.answer .exportOdt

/--PRIMARY SPEC
After New, Open or recovery, the Lean engine's state is computed only from the file being opened, the preferences, the font list and the spelling word list. Two engines with the same preferences, fonts and word list end in exactly the same state, or the same refusal, whatever documents and Undo histories they held before. So nothing of the previous document remains, and Undo cannot bring it back.
-/
def opening_leaves_nothing_of_previous_document : Prop :=
  ∀ (s t : State), s.preferences = t.preferences → s.system = t.system →
    s.apply .newDocument = t.apply .newDocument ∧
    (∀ d, s.apply (.openRtf d) = t.apply (.openRtf d)) ∧
    (∀ d, s.apply (.openNative d) = t.apply (.openNative d)) ∧
    (∀ d, s.apply (.recoverNative d) = t.apply (.recoverNative d)) ∧
    (∀ d, s.apply (.openOdt d) = t.apply (.openOdt d)) ∧
    (∀ d, s.apply (.openInterchange d) = t.apply (.openInterchange d))

/--PRIMARY SPEC
What the Lean engine hands over for Copy or Cut is exactly the selected text: its formatted form is the RTF of the selected characters and nothing else, and its plain form is their text. Nothing from before or after the selection is included. If the selection overlaps a comment, bookmark or other attached item, the engine refuses instead.
-/
def copy_takes_exactly_the_selection : Prop :=
  ∀ (s : State) (toSystemClipboard : Bool) (x : Extras),
    s.answerUnchecked (.exportSelection toSystemClipboard) = .ok x →
      x = [("rtf", Lean.toJson (Rtf.write (s.now.doc.extract s.now.first s.now.last))),
           ("text", Lean.toJson (plainText (s.now.doc.extract s.now.first s.now.last)))]

/--PRIMARY SPEC
Copy with structure hands over exactly the selection and what is attached inside it. Its formatted form is the RTF of the selected characters, its plain form is their text, and its list of attached items holds exactly the items (tables, notes, comments, images, headings, links and so on) that lie wholly inside the selection, each with its position counted from the start of the selection. Nothing from before or after the selection is included, and no item that reaches outside it. This describes what the Lean engine hands over. It does not describe what the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) or the operating system then does with it.
-/
def structured_copy_takes_exactly_the_selection : Prop :=
  ∀ (s : State) (toSystemClipboard : Bool) (x : Extras),
    s.answerUnchecked (.exportStructured toSystemClipboard) = .ok x →
      x = [("rtf", Lean.toJson (Rtf.write (s.now.doc.extract s.now.first s.now.last))),
           ("text", Lean.toJson (plainText (s.now.doc.extract s.now.first s.now.last))),
           ("marks", Lean.toJson (((s.now.annotations.filter
              (fun m => s.now.first ≤ m.first && m.last ≤ s.now.last)).map
              (fun m => { m with first := m.first - s.now.first, last := m.last - s.now.first }))))]

/--PRIMARY SPEC
Deleted text is really gone. With Track Changes off, a successful replace operation (the one behind typing, deleting and pasting) keeps no copy of the text it removes. The resulting document consists of the characters before the range, the new characters and the characters after the range, and nothing else is added anywhere: the tracked changes are the same ones as before, each holding the same earlier text, and no new one is recorded. Since a saved file depends only on the document (`saved_file_depends_only_on_document`), the removed text is in no file saved afterwards unless the same text also occurs elsewhere in the document. With Track Changes on, the removed text is deliberately kept as a tracked change. Removed text also stays reachable by Undo until the window is closed or another document is opened; the Undo history is never saved.
-/
def deleted_text_is_gone : Prop :=
  ∀ (e next : State) (a b : Nat) (added : Document),
    e.now.tracking = false →
    e.replaceRich a b added = .ok next →
    next.now.doc = normalizeParagraphs
      (e.now.doc.extract 0 a ++ added ++ e.now.doc.extract b e.now.doc.size) ∧
    next.now.revisions.map (fun r => (r.id, r.before)) =
      e.now.revisions.map (fun r => (r.id, r.before)) ∧
    next.now.styles = e.now.styles ∧ next.now.page = e.now.page

/--PRIMARY SPEC
Mail merge does not leak between records. A successful mail merge produces exactly one file per record, in the same order. Each file is the LeanWrite file of the document obtained by merging the template with that one record. It is computed from the template and its own record only, so nothing from any other record can appear in it.
-/
def mail_merge_does_not_leak : Prop :=
  ∀ (template : Snapshot) (records files : Array Lean.Json),
    mergeFiles template records = .ok (.arr files) →
    files.size = records.size ∧
    ∀ i, i < records.size → ∃ doc, mergeRecord template records[i]! = .ok doc ∧ files[i]! = nativeFile doc

end LeanWrite.Spec
