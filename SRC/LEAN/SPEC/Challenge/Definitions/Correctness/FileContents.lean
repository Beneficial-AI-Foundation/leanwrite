import LeanWrite

/-!
Primary root specifications: FileContents.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary: what a LeanWrite file keeps of the editing
-- state. Everything except the selection and the formatting for the next
-- typed character.
abbrev storedPart (s : Snapshot) : Snapshot :=
  { doc := s.doc, page := s.page, annotations := s.annotations, styles := s.styles,
    tracking := s.tracking, revisions := s.revisions, nextId := s.nextId }

/--PRIMARY SPEC
Save and reopen loses nothing. Take any document and the LeanWrite file the engine writes for it. If the engine accepts that file when it is opened, the document it reads is identical to the one saved: every character and its formatting, page settings, comments, bookmarks and other attached items, named styles, tracked changes and the Track Changes switch. Only the selection and the formatting for the next typed character are not stored; after opening, the caret is at the start. This is about the file's content as the engine produces and reads it. Writing that content to disk and reading it back is done by the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) and the operating system, and is trusted, not proved. Whether the file is accepted is the subject of `saved_file_reopens`.
-/
def save_and_reopen_loses_nothing : Prop :=
  ∀ (s t : Snapshot), readNative (nativeFile s) = .ok t → t = storedPart s

/--PRIMARY SPEC
A saved LeanWrite file reopens. Take any document that passes the checks applied to opened files (size limits, valid page settings, attached items in range with distinct identifiers, and so on) and whose file is at most 1 GB. Then the engine accepts the file it writes for that document, and reads back exactly the stored document. Not proved here: that every document the editor can reach passes those checks.
-/
def saved_file_reopens : Prop :=
  ∀ (s : Snapshot), validateNative (storedPart s) = .ok () →
    (nativeFile s).compress.utf8ByteSize ≤ 1000000000 →
    readNative (nativeFile s) = .ok (storedPart s)

/--PRIMARY SPEC
Every document the engine keeps can be saved and reopened. Whenever the engine accepts a request, the document it then holds has this property: the LeanWrite file the engine writes for it is accepted when opened, and reading it gives back exactly the stored document. Save is itself a request, so this covers every file Save writes. It holds because the engine refuses any request whose result would fail the checks applied to opened files or would not fit in 1 GB; such a request leaves the document unchanged. As before, writing the content to disk and reading it back is done by the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) and the operating system, and is trusted, not proved.
-/
def every_kept_document_reopens : Prop :=
  ∀ (e next : State) (request reply : Lean.Json),
    handle e request = .ok (next, reply) →
    readNative (nativeFile next.now) = .ok (storedPart next.now)

/-- The RTF reader is in the middle of ordinary document text: the outer group is open, and it is not inside a font table, colour table or skipped group, not waiting for the second half of a character, and not skipping a placeholder. -/
abbrev readingText (p : Rtf.Parser) : Prop :=
  p.closed = false ∧ p.fallback = 0 ∧ p.highSurrogate = none ∧ p.scope.skip = false ∧
  p.scope.starred = false ∧ p.scope.start = false ∧ p.scope.fontTable = false ∧
  p.scope.colorTable = false ∧ p.scope.expandedColorTable = false ∧ p.scope.uc = 1

/--PRIMARY SPEC
Every character LeanWrite writes into a Rich Text Format (RTF) file is read back as that same character. Take any character at all: a letter, a newline, a tab, a brace, a backslash, an accented letter, an emoji. Write it the way the RTF writer does, follow it with any further text, and give that to the RTF reader while it is reading ordinary document text. The reader then continues exactly as if that one character had been added to the document: same character, same formatting, nothing extra, nothing lost, and the text that follows is untouched. If the character is one the reader would refuse (for example because the document is already at 10 million characters), the statement says nothing. Not proved here: that a whole RTF file reads back as the whole document, which also needs the file header, fonts, colours and paragraph formatting.
-/
def rtf_character_reads_back : Prop :=
  ∀ (p q : Rtf.Parser) (c : Char) (rest : List Char),
    readingText p → Rtf.emit p c = .ok q →
    Rtf.run (((Rtf.escape c).toList ++ rest).length + 1) ((Rtf.escape c).toList ++ rest) p =
      Rtf.run (rest.length + 1) rest q

/-- A font name RTF can carry: not empty, at most 128 characters, no control characters, and no space, tab or line break at either end. -/
abbrev rtfFontName (name : String) : Prop :=
  name.isEmpty = false ∧ name.length ≤ 128 ∧
  name.toList.any (fun c => decide (c.toNat < 32)) = false ∧ Rtf.trim name = name

/-- A colour RTF can carry: the automatic colour, or a colour written `#rrggbb` with lower-case hexadecimal digits, in the sRGB or the generic RGB colour space. -/
abbrev rtfColor (c : String × String) : Prop :=
  c = ("auto", "srgb") ∨ ∃ r g b : Nat, r ≤ 255 ∧ g ≤ 255 ∧ b ≤ 255 ∧
    c.1 = "#" ++ Rtf.hexByte r ++ Rtf.hexByte g ++ Rtf.hexByte b ∧ (c.2 = "srgb" ∨ c.2 = "generic")

/-- Formatting RTF can carry. Lengths are in twentieths of a point (1,440 to the inch); `size` is in half points; `position` is 0 (on the line), 1 (superscript) or 2 (subscript); `highlight` is 0 (none) or one of the seven highlight colours. -/
abbrev rtfStyle (s : Style) : Prop :=
  (s.alignment = "left" ∨ s.alignment = "center" ∨ s.alignment = "right" ∨ s.alignment = "justify") ∧
  0 ≤ s.indent ∧ s.indent ≤ 14400 ∧ 0 ≤ s.indent + s.firstIndent ∧ s.firstIndent ≤ 14400 ∧
  s.rightIndent ≤ 14400 ∧ s.spaceBefore ≤ 14400 ∧ s.spaceAfter ≤ 14400 ∧
  1 ≤ s.lineSpacing ∧ s.lineSpacing ≤ 28800 ∧ 2 ≤ s.size ∧ s.size ≤ 400 ∧
  rtfFontName s.font ∧ rtfColor (s.color, s.colorSpace) ∧ s.position ≤ 2 ∧ s.highlight ≤ 7 ∧ s.list ≤ 18

/-- A character RTF can carry: anything except control characters, of which only newline, tab and page break are allowed. -/
abbrev rtfChar (c : Char) : Prop := 32 ≤ c.toNat ∨ c = '\n' ∨ c = '\t' ∨ c.toNat = 12

/-- A document RTF can carry without loss: at most 10 million characters; every character and its formatting can be carried; all characters of one paragraph have the same paragraph formatting; and at most 256 fonts and 256 colours are used, counting the default font and the automatic colour. -/
abbrev fitsRtf (doc : Document) : Prop :=
  doc.size ≤ 10000000 ∧
  (∀ g ∈ doc.toList, rtfStyle g.style ∧ rtfChar g.char) ∧
  (∀ i (h : i + 1 < doc.size), doc[i].char ≠ '\n' →
    Rtf.paragraphFrom doc[i + 1].style doc[i].style = doc[i + 1].style) ∧
  (Rtf.tables doc).1.size ≤ 256 ∧ (Rtf.tables doc).2.size ≤ 256

/--PRIMARY SPEC
Saving as Rich Text Format (RTF) and opening the result gives back exactly the same document: every character and all of its formatting (font, size, colour, bold, italic, underline, alignment, indents, spacing). This holds for every document that RTF can carry (`fitsRtf`): at most 10 million characters; no control characters other than newline, tab and page break; font sizes from 1 to 200 points; indents and spacing up to 10 inches, with a non-negative left indent; line spacing from 1 to 28,800; alignment left, centre, right or justified; font names that are not empty, have at most 128 characters and no space at either end; colours that are automatic or `#rrggbb`; the same paragraph formatting throughout each paragraph; at most 256 fonts and 256 colours; and an RTF text of at most 200 MB. It follows that text can never be mistaken for RTF commands: whatever the characters are, they come back as the same characters. Not proved here: that every document the editor can hold meets these conditions; and anything about page settings, comments, styles or tracked changes, which RTF export refuses to write.
-/
def rtf_export_reads_back : Prop :=
  ∀ (doc : Document), fitsRtf doc → (Rtf.write doc).utf8ByteSize ≤ Rtf.maxBytes →
    Rtf.read (Rtf.write doc) = .ok doc

/--PRIMARY SPEC
RTF and ODT export refuse what they cannot hold. The engine's RTF and ODT files hold the text and its formatting only. If the engine produces an RTF file, or an ODT file, then the document has none of the things those files leave out: the page settings are the standard ones, and there are no attached items (comments, bookmarks, links and the like), no named styles, no tracked changes, and Track Changes is off. Otherwise the export is refused with a message. For RTF the reply is then exactly the RTF text of the document. Not covered: formatting the ODT writer itself does not carry, and export to Word, HTML and Pages, which only the macOS app offers and which Apple's software writes.
-/
def export_refuses_what_it_cannot_hold : Prop :=
  (∀ (s : State) (x : Extras), s.answerUnchecked .exportRtf = .ok x →
    s.now.page = {} ∧ s.now.annotations = #[] ∧ s.now.styles = #[] ∧ s.now.revisions = #[] ∧
    s.now.tracking = false ∧ x = [("rtf", Lean.toJson (Rtf.write s.now.doc))]) ∧
  (∀ (s : Snapshot) (text : String), Odt.write s = .ok text →
    s.page = {} ∧ s.annotations = #[] ∧ s.styles = #[] ∧ s.revisions = #[] ∧ s.tracking = false)

/--PRIMARY SPEC
Every document the engine keeps can be saved as RTF without loss. Start from a document RTF can carry (`fitsRtf`) whose RTF file is at most 200 MB; the empty document the app starts with is one. Then after any request the engine accepts, whatever it is, the document it now holds is again one RTF can carry, with a file of at most 200 MB. So by `rtf_export_reads_back`, saving that document as RTF and opening the result gives back exactly the same document. The engine ensures this by testing every changed document and refusing the request if the test fails. Not covered: page settings, comments, tracked changes and other items, which RTF does not hold and which RTF export refuses.
-/
def kept_documents_fit_rtf : Prop :=
  (fitsRtf ({} : State).now.doc ∧ (Rtf.write ({} : State).now.doc).utf8ByteSize ≤ Rtf.maxBytes) ∧
  ∀ (e next : State) (request reply : Lean.Json), handle e request = .ok (next, reply) →
    fitsRtf e.now.doc → (Rtf.write e.now.doc).utf8ByteSize ≤ Rtf.maxBytes →
    fitsRtf next.now.doc ∧ (Rtf.write next.now.doc).utf8ByteSize ≤ Rtf.maxBytes

end LeanWrite.Spec
