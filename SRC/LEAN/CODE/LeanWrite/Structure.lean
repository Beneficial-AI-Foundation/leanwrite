import LeanWrite.Rtf

/-!
# Page settings, attached items, named styles, review, and the native file

State-altering functions: `State.setPage`, `State.annotate`,
`State.removeAnnotation`, `State.review`, `State.defineStyle`,
`State.applyNamedStyle`, `State.insertField`, `State.updateFields`.

Validators: `validatePage`, `validateAnnotation`.
Observers: `nativeFile` (the contents of a saved LeanWrite file), `fieldText`,
`outline`. Decoder: `readNative` (a LeanWrite file back to a snapshot).
-/

open Lean
namespace LeanWrite

/-- The document's tab stops as numbers, or none if they are not written as
at most 32 whole numbers from 1 to 2880 separated by commas. -/
def tabStops (p : PageSettings) : Option (List Nat) :=
  let text := p.tabs.getD ""
  if text.isEmpty then some [] else
    let stops := (text.splitOn ",").map (·.toNat?)
    if stops.length ≤ 32 && stops.all (fun t => match t with | some n => 1 ≤ n && n ≤ 2880 | none => false)
    then some (stops.filterMap id) else none

def validatePage (p : PageSettings) : Except String Unit := do
  unless 144 ≤ p.width && p.width ≤ 2880 && 144 ≤ p.height && p.height ≤ 2880 do
    throw "Page dimensions must be 144 to 2880 points."
  unless p.left + p.right + 72 ≤ p.width && p.top + p.bottom + 72 ≤ p.height do
    throw "Margins must leave at least 72 points of content in each dimension."
  if (!p.header.isEmpty && p.top < 36) || (!p.footer.isEmpty && p.bottom < 36) || (p.numbers && p.bottom < 24) then
    throw "Running headers/footers need 36-point margins; page numbers need 24 points below the body."
  unless p.header.length ≤ 256 && p.footer.length ≤ 256 do throw "Headers and footers are limited to 256 characters."
  checkText p.header
  checkText p.footer
  unless (tabStops p).isSome do
    throw "At most 32 tab stops, each a whole number of points from 1 to 2880."

def State.setPage (e : State) (j : Json) : Except String State := do
  let p := e.now.page
  let p : PageSettings := {
    width := ← fieldOr j "width" p.width, height := ← fieldOr j "height" p.height
    left := ← fieldOr j "left" p.left, right := ← fieldOr j "right" p.right
    top := ← fieldOr j "top" p.top, bottom := ← fieldOr j "bottom" p.bottom
    header := ← fieldOr j "header" p.header, footer := ← fieldOr j "footer" p.footer
    numbers := ← fieldOr j "numbers" p.numbers
    tabs := ← fieldOr j "tabs" p.tabs }
  validatePage p
  return e.commit { e.now with page := p }

/-- Whether an image's rotation, crop and wrap settings are well formed:
absent, or six numbers with rotation 0, 90, 180 or 270, crops that leave at
least a tenth of the picture in each direction, and wrap 0, 1 or 2. -/
def imageOptionsOk (m : Annotation) : Bool :=
  match m.options with
  | none => true
  | some text =>
    match (text.splitOn ",").map (·.toNat?) with
    | [some rotation, some left, some top, some right, some bottom, some wrap] =>
      [0, 90, 180, 270].contains rotation && left + right ≤ 90 && top + bottom ≤ 90 && wrap ≤ 2
    | _ => false

/-- A table's settings: how many rows at the top are header rows, the border
width in points, a relative width for each column (empty: all equal), and one
number for each cell (empty: all plain). A cell's number is its background
colour (0 to 7, as for highlighting) plus 10 if the cell is joined to the cell
on its left. -/
structure TableOptions where
  header : Nat := 0
  border : Nat := 1
  widths : List Nat := []
  cells : List Nat := []
  deriving BEq, Repr, Inhabited

/-- Numbers separated by commas; the empty text is the empty list. -/
def numberList (text : String) : Option (List Nat) :=
  if text.isEmpty then some [] else (text.splitOn ",").mapM (·.toNat?)

/-- A table's settings read from its `options` text, "header;border;widths;
cells", or none if that text is not well formed. A table without the text
has the default settings. -/
def tableOptions (m : Annotation) : Option TableOptions :=
  match m.options with
  | none => some {}
  | some text =>
    match text.splitOn ";" with
    | [h, b, w, c] => do
      let header ← h.toNat?
      let border ← b.toNat?
      let widths ← numberList w
      let cells ← numberList c
      if header ≤ 100 && border ≤ 8 && widths.length ≤ 20 && widths.all (fun x => 1 ≤ x && x ≤ 1000) &&
          cells.length ≤ 2000 && cells.all (fun x => x % 10 ≤ 7 && x / 10 ≤ 1)
      then some { header, border, widths, cells } else none
    | _ => none

def TableOptions.text (o : TableOptions) : String :=
  toString o.header ++ ";" ++ toString o.border ++ ";" ++ ",".intercalate (o.widths.map toString) ++ ";" ++
    ",".intercalate (o.cells.map toString)

def validateAnnotation (doc : Document) (m : Annotation) : Except String Unit := do
  checkRange doc m.first m.last
  unless ["heading", "bookmark", "link", "comment", "endnote", "section", "image", "table", "style", "toc", "reference", "footnote", "pagenumber", "pagecount"].contains m.kind do
    throw "Unknown document annotation kind."
  unless m.id > 0 && m.text.length ≤ 10000 && m.data.utf8ByteSize ≤ 4000000 && m.level > 0 && m.level ≤ 1000 do
    throw "Annotation exceeds its limits."
  checkText m.text
  if m.kind == "heading" && m.level > 6 then throw "Heading levels are 1 to 6."
  if m.kind == "link" && !(m.text.startsWith "https://" || m.text.startsWith "http://" || m.text.startsWith "mailto:" || m.text.startsWith "#") then
    throw "Links must use http, https, mailto, or an internal #bookmark name."
  if m.kind == "image" then
    if m.level > 480 then throw "Image width is limited to 480 points."
    unless m.last == m.first + 1 && (doc.getD (m.first) default).char.toNat == 65532 do throw "Image must anchor one object replacement character."
    unless m.data.length > 0 && m.data.toList.all (fun c => c.isAlphanum || "+/=".contains c) do throw "Invalid image encoding."
    unless imageOptionsOk m do throw "Image rotation must be 0, 90, 180 or 270; crops must leave a tenth of the picture; wrap is none, left or right."
  if m.kind == "table" then
    if m.level > 20 then throw "Tables support up to 20 columns."
    let cells := doc.extract m.first m.last
    let count := cells.foldl (fun n g => n + (if g.char == '\n' then 1 else 0)) 0
    unless count > 0 && count % m.level == 0 && (cells.getD (cells.size - 1) default).char == '\n' do
      throw "A table cell holds one line of text. Press Tab to go to the next cell, or put the text after the table."
    if m.first > 0 && (doc.getD (m.first - 1) default).char != '\n' then throw "A table must start at a paragraph boundary."
    unless (tableOptions m).isSome do
      throw "Table settings: at most 100 header rows, border 0 to 8 points, column widths 1 to 1000, backgrounds 0 to 7."

def State.annotate (e : State) (j : Json) : Except String State := do
  if e.now.annotations.size ≥ 1000 then throw "At most 1000 document annotations are supported."
  let m : Annotation := { id := e.now.nextId, kind := ← j.getObjValAs? String "kind", first := e.now.first, last := e.now.last, text := ← fieldOr j "text" "", data := ← fieldOr j "data" "", level := ← fieldOr j "level" 1 }
  validateAnnotation e.now.doc m
  if m.kind == "bookmark" && (m.text.isEmpty || e.now.annotations.any (fun a => a.kind == "bookmark" && a.text == m.text)) then
    throw "Bookmark names must be nonempty and unique."
  return e.commit { e.now with annotations := e.now.annotations.push m, nextId := e.now.nextId + 1 }

def State.removeAnnotation (e : State) (id : Nat) : Except String State := do
  let some m := e.now.annotations.find? (·.id == id) | throw "Annotation not found."
  if m.kind == "image" || m.kind == "footnote" then
    let next ← e.replaceRich m.first m.last #[]
    return e.commit next.now
  return e.commit { e.now with annotations := e.now.annotations.filter (·.id != id) }

/-- Change a placed image: its width, caption, and its rotation, crop and
wrap settings. The picture data and the text are untouched. -/
def State.setImage (e : State) (id : Nat) (j : Json) : Except String State := do
  let some m := e.now.annotations.find? (fun a => a.id == id && a.kind == "image") | throw "Image not found."
  let width ← fieldOr j "width" m.level
  let caption ← fieldOr j "caption" m.text
  let options ← fieldOr j "options" (m.options.getD "0,0,0,0,0,0")
  let changed : Annotation := { m with level := width, text := caption, options := some options }
  validateAnnotation e.now.doc changed
  let swap (a : Annotation) : Annotation := if a.id == id && a.kind == "image" then changed else a
  return e.commit { e.now with annotations := e.now.annotations.map swap }

/-! ### Comment threads

A reply is itself a comment, on the same text, whose `data` names the comment
it answers. A resolved comment has `data` "resolved". Everything is stored in
the document; there are no accounts, mentions or notifications. -/

def replyTag (id : Nat) : String := s!"reply:{id}"

/-- Is `a` the comment numbered `id` that starts a thread (not a reply)? -/
def Annotation.startsThread (a : Annotation) (id : Nat) : Bool :=
  a.id == id && a.kind == "comment" && !a.data.startsWith "reply:"

/-- Add a reply to a comment. The selection is kept; one Undo step. -/
def State.replyToComment (e : State) (id : Nat) (text : String) : Except String State := do
  let some m := e.now.annotations.find? (·.startsThread id) | throw "Comment not found."
  let onComment ← e.select m.first m.last
  let added ← onComment.annotate (Json.mkObj [("kind", toJson "comment"), ("text", toJson text), ("data", toJson (replyTag id))])
  let back ← added.select e.now.first e.now.last
  return e.commit back.now

/-- Mark a comment resolved, or open again. Its text and replies are kept. -/
def State.resolveComment (e : State) (id : Nat) (resolved : Bool) : Except String State := do
  unless e.now.annotations.any (·.startsThread id) do throw "Comment not found."
  let mark (a : Annotation) : Annotation :=
    if a.startsThread id then { a with data := (if resolved then "resolved" else "") } else a
  return e.commit { e.now with annotations := e.now.annotations.map mark }

/-- Delete a comment together with its replies. The text is untouched. -/
def State.removeComment (e : State) (id : Nat) : Except String State := do
  unless e.now.annotations.any (·.startsThread id) do throw "Comment not found."
  let keep (a : Annotation) : Bool := !(a.startsThread id || (a.kind == "comment" && a.data == replyTag id))
  return e.commit { e.now with annotations := e.now.annotations.filter keep }

def State.review (e : State) (id : Nat) (accept : Bool) : Except String State := do
  let some r := e.now.revisions.find? (·.id == id) | throw "Tracked change not found."
  let removed := { e with now := { e.now with revisions := e.now.revisions.filter (·.id != id), tracking := false } }
  if accept then return e.commit { removed.now with tracking := e.now.tracking }
  -- A deletion that a later tracked edit deleted across stands inside the
  -- text that edit removed. Its own text cannot go back until that text has.
  if r.parked.any (fun p => e.now.revisions.any (·.id == p.1)) then
    throw "A later tracked change deleted the text around this one. Reject or accept that later change first."
  let restored ← removed.replaceRich r.first r.last r.before
  return e.commit { restored.now with
    tracking := e.now.tracking
    revisions := restored.now.revisions.map fun x => x.unpark id r.first r.before.size }

/-! ### Tracked formatting changes

With Track Changes on, a formatting change to selected text is recorded like
a text change: the text is replaced by the same characters with the new
formatting, and the revision keeps the old formatting. Accept keeps the new
formatting; Reject puts the old one back. The app sends these commands in
place of the plain formatting commands while tracking is on. -/

def State.restyleTracked (e : State) (change : Style → Except String Style) : Except String State := do
  checkRange e.now.doc e.now.first e.now.last
  if e.now.first == e.now.last then throw "Select the text to format."
  let middle ← (e.now.doc.extract e.now.first e.now.last).mapM fun g => do
    return { g with style := copyParagraph (← change g.style) g.style }
  let replaced ← e.replaceRich e.now.first e.now.last middle
  let back ← replaced.select e.now.first e.now.last
  return e.commit back.now

/-- Bold, Italic, Underline or Strikethrough, tracked. -/
def State.formatTracked (e : State) (kind : String) : Except String State := do
  unless ["bold", "italic", "underline", "strike"].contains kind do throw "Unknown formatting command."
  let value := !(e.now.doc.extract e.now.first e.now.last).all (fun g => styleValue g.style kind)
  e.restyleTracked fun s => pure (setStyle s kind value)

/-- A change of font, size, colour, position or highlight, tracked. -/
def State.setInlineTracked (e : State) (patch : Json) : Except String State :=
  e.restyleTracked fun s => inlinePatch s patch

/-- Bigger or Smaller, tracked. -/
def State.resizeTracked (e : State) (bigger : Bool) : Except String State :=
  e.restyleTracked fun s => pure (stepSize s bigger)

/-- Typing with Track Changes on records one insertion for each character.
When the newest tracked change is such an insertion, not yet stamped, and it
begins exactly where the insertion recorded just before it ends, and that one
was made by the same `author`, the two are one run of typing: they become a
single tracked insertion covering both, which keeps the earlier one's date.
Deletions and formatting changes (which remember replaced text) are never
joined, nor are insertions by different authors. -/
def joinTyping (revisions : Array Revision) (author : String) : Array Revision :=
  match revisions[revisions.size - 2]?, revisions[revisions.size - 1]? with
  | some earlier, some newest =>
    if revisions.size ≥ 2 && newest.date.isEmpty && newest.before.isEmpty && earlier.before.isEmpty &&
        !earlier.date.isEmpty && earlier.author == author &&
        earlier.first < earlier.last && earlier.last == newest.first && newest.first < newest.last then
      (revisions.toList.take (revisions.size - 2)).toArray.push { earlier with last := newest.last }
    else revisions
  | _, _ => revisions

/-- Record who made the tracked changes that have no author and date yet, and
when. The engine has no clock and does not know the user's name; the app
supplies both after an edit that added a tracked change. Changes already
stamped are left alone, except that a newly typed character is first joined
to the insertion it continues (`joinTyping`), so that a run of typing is one
tracked change. This is bookkeeping, not an edit: no Undo step. -/
def State.stampRevisions (e : State) (author date : String) : Except String State := do
  if author.length > 200 || date.length > 40 then throw "The author name or date is too long."
  checkText author
  checkText date
  let stamp (r : Revision) : Revision := if r.date.isEmpty then { r with author := author, date := date } else r
  return { e with now := { e.now with revisions := (joinTyping e.now.revisions author).map stamp } }

/-! ## The LeanWrite file format

Version 2 stores the text as a list of runs: a piece of text and the
formatting all of its characters share. Version 1, still readable, stored it
as RTF. Everything else is stored the same way in both. -/

/-- Add one glyph at the front of a list of runs, joining it to the first run
when the formatting is the same. -/
def runStep (g : Glyph) (acc : List (List Char × Style)) : List (List Char × Style) :=
  match acc with
  | (cs, st) :: rest => if g.style = st then (g.char :: cs, st) :: rest else ([g.char], g.style) :: acc
  | [] => [([g.char], g.style)]

/-- The document as runs of equally formatted characters. -/
def docRuns (doc : Document) : List (List Char × Style) := doc.foldr runStep []

/-- A character's formatting as a list of 19 values, in this fixed order:
bold, italic, underline, font, size, color, colorSpace, alignment, indent,
firstIndent, rightIndent, lineSpacing, lineMultiple, spaceBefore, spaceAfter,
strike, position, highlight, list. Files written before the last one existed
have 18 values, and files written before the last four existed have 15; they
are read with the missing ones at their defaults. -/
def styleJson (st : Style) : Json := .arr #[
  toJson st.bold, toJson st.italic, toJson st.underline, toJson st.font,
  toJson st.size, toJson st.color, toJson st.colorSpace, toJson st.alignment,
  toJson st.indent, toJson st.firstIndent, toJson st.rightIndent, toJson st.lineSpacing,
  toJson st.lineMultiple, toJson st.spaceBefore, toJson st.spaceAfter,
  toJson st.strike, toJson st.position, toJson st.highlight, toJson st.list]

def readStyle : Json → Except String Style
  | .arr #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] => do
    let bold ← (fromJson? v0 : Except String Bool)
    let italic ← (fromJson? v1 : Except String Bool)
    let underline ← (fromJson? v2 : Except String Bool)
    let font ← (fromJson? v3 : Except String String)
    let size ← (fromJson? v4 : Except String Nat)
    let color ← (fromJson? v5 : Except String String)
    let colorSpace ← (fromJson? v6 : Except String String)
    let alignment ← (fromJson? v7 : Except String String)
    let indent ← (fromJson? v8 : Except String Int)
    let firstIndent ← (fromJson? v9 : Except String Int)
    let rightIndent ← (fromJson? v10 : Except String Nat)
    let lineSpacing ← (fromJson? v11 : Except String Nat)
    let lineMultiple ← (fromJson? v12 : Except String Bool)
    let spaceBefore ← (fromJson? v13 : Except String Nat)
    let spaceAfter ← (fromJson? v14 : Except String Nat)
    let strike ← (fromJson? v15 : Except String Bool)
    let position ← (fromJson? v16 : Except String Nat)
    let highlight ← (fromJson? v17 : Except String Nat)
    let list ← (fromJson? v18 : Except String Nat)
    return { bold, italic, underline, font, size, color, colorSpace, alignment, indent, firstIndent, rightIndent, lineSpacing, lineMultiple, spaceBefore, spaceAfter, strike, position, highlight, list }
  | .arr #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] => do
    let bold ← (fromJson? v0 : Except String Bool)
    let italic ← (fromJson? v1 : Except String Bool)
    let underline ← (fromJson? v2 : Except String Bool)
    let font ← (fromJson? v3 : Except String String)
    let size ← (fromJson? v4 : Except String Nat)
    let color ← (fromJson? v5 : Except String String)
    let colorSpace ← (fromJson? v6 : Except String String)
    let alignment ← (fromJson? v7 : Except String String)
    let indent ← (fromJson? v8 : Except String Int)
    let firstIndent ← (fromJson? v9 : Except String Int)
    let rightIndent ← (fromJson? v10 : Except String Nat)
    let lineSpacing ← (fromJson? v11 : Except String Nat)
    let lineMultiple ← (fromJson? v12 : Except String Bool)
    let spaceBefore ← (fromJson? v13 : Except String Nat)
    let spaceAfter ← (fromJson? v14 : Except String Nat)
    let strike ← (fromJson? v15 : Except String Bool)
    let position ← (fromJson? v16 : Except String Nat)
    let highlight ← (fromJson? v17 : Except String Nat)
    return { bold, italic, underline, font, size, color, colorSpace, alignment, indent, firstIndent, rightIndent, lineSpacing, lineMultiple, spaceBefore, spaceAfter, strike, position, highlight }
  | .arr #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] => do
    let bold ← (fromJson? v0 : Except String Bool)
    let italic ← (fromJson? v1 : Except String Bool)
    let underline ← (fromJson? v2 : Except String Bool)
    let font ← (fromJson? v3 : Except String String)
    let size ← (fromJson? v4 : Except String Nat)
    let color ← (fromJson? v5 : Except String String)
    let colorSpace ← (fromJson? v6 : Except String String)
    let alignment ← (fromJson? v7 : Except String String)
    let indent ← (fromJson? v8 : Except String Int)
    let firstIndent ← (fromJson? v9 : Except String Int)
    let rightIndent ← (fromJson? v10 : Except String Nat)
    let lineSpacing ← (fromJson? v11 : Except String Nat)
    let lineMultiple ← (fromJson? v12 : Except String Bool)
    let spaceBefore ← (fromJson? v13 : Except String Nat)
    let spaceAfter ← (fromJson? v14 : Except String Nat)
    return { bold, italic, underline, font, size, color, colorSpace, alignment, indent, firstIndent, rightIndent, lineSpacing, lineMultiple, spaceBefore, spaceAfter }
  | _ => throw "Invalid formatting."

def runJson (r : List Char × Style) : Json :=
  Json.mkObj [("text", toJson (String.ofList r.1)), ("style", styleJson r.2)]

def runsJson (doc : Document) : Json := .arr ((docRuns doc).toArray.map runJson)

def readRun (j : Json) : Except String (String × Style) := do
  return (← j.getObjValAs? String "text", ← readStyle (← j.getObjVal? "style"))

/-- The glyphs of a list of runs, in order. -/
def runsDocument (runs : Array (String × Style)) : Document :=
  runs.foldl (fun acc r => acc ++ r.1.toList.toArray.map (fun c => ⟨c, r.2⟩)) #[]

def readRuns : Json → Except String Document
  | .arr items => do return runsDocument (← items.mapM readRun)
  | _ => throw "Invalid text runs."

def revisionJson (r : Revision) : Json := Json.mkObj [("id", toJson r.id),
  ("first", toJson r.first), ("last", toJson r.last), ("before", runsJson r.before),
  ("author", toJson r.author), ("date", toJson r.date), ("parked", toJson r.parked)]

def readRevision (j : Json) : Except String Revision := do
  return { id := ← j.getObjValAs? Nat "id", first := ← j.getObjValAs? Nat "first",
           last := ← j.getObjValAs? Nat "last", before := ← readRuns (← j.getObjVal? "before"),
           author := ← fieldOr j "author" "", date := ← fieldOr j "date" "",
           parked := ← fieldOr j "parked" #[] }

/-- The contents of a LeanWrite file (version 2). -/
def nativeFile (s : Snapshot) : Json := Json.mkObj [
  ("format", toJson "LeanWrite"), ("version", toJson (2 : Nat)), ("runs", runsJson s.doc),
  ("page", toJson s.page), ("annotations", toJson s.annotations), ("styles", toJson s.styles),
  ("tracking", toJson s.tracking), ("nextId", toJson s.nextId),
  ("revisions", .arr (s.revisions.map revisionJson))]

/-- Decode a version 2 file. No checks: those are in `validateNative`. -/
def parseNative (j : Json) : Except String Snapshot := do
  let doc ← readRuns (← j.getObjVal? "runs")
  let page ← j.getObjValAs? PageSettings "page"
  let annotations ← j.getObjValAs? (Array Annotation) "annotations"
  let styles ← j.getObjValAs? (Array NamedStyle) "styles"
  let tracking ← j.getObjValAs? Bool "tracking"
  let nextId ← j.getObjValAs? Nat "nextId"
  let revisions ← (← (← j.getObjVal? "revisions").getArr?).mapM readRevision
  return { doc, page, annotations, styles, tracking, revisions, nextId }

/-- Decode a version 1 file, whose text is RTF. No checks. -/
def parseNativeLegacy (j : Json) : Except String Snapshot := do
  let doc ← Rtf.read (← j.getObjValAs? String "rtf")
  let page ← j.getObjValAs? PageSettings "page"
  let annotations ← j.getObjValAs? (Array Annotation) "annotations"
  let styles ← j.getObjValAs? (Array NamedStyle) "styles"
  let tracking ← j.getObjValAs? Bool "tracking"
  let nextId ← j.getObjValAs? Nat "nextId"
  let mut revisions := #[]
  for r in (← (← j.getObjVal? "revisions").getArr?) do
    let id ← r.getObjValAs? Nat "id"
    let first ← r.getObjValAs? Nat "first"
    let last ← r.getObjValAs? Nat "last"
    revisions := revisions.push { id, first, last, before := ← Rtf.read (← r.getObjValAs? String "before") : Revision }
  return { doc, page, annotations, styles, tracking, revisions, nextId }

/-- The checks on everything in a document read from a file except its length. -/
def validateContents (s : Snapshot) : Except String Unit := do
  validatePage s.page
  if s.annotations.size > 1000 then throw "Too many annotations."
  let mut ids : Array Nat := #[]
  let mut bookmarks : Array String := #[]
  for m in s.annotations do
    validateAnnotation s.doc m
    if ids.contains m.id then throw "Duplicate annotation ID."
    ids := ids.push m.id
    if m.kind == "bookmark" then
      if m.text.isEmpty || bookmarks.contains m.text then throw "Bookmark names must be nonempty and unique."
      bookmarks := bookmarks.push m.text
  if s.styles.size > 100 then throw "Too many named styles."
  let mut names : Array String := #[]
  for st in s.styles do
    if names.contains st.name then throw "Duplicate named style."
    names := names.push st.name
    if st.name.isEmpty || st.name.length > 100 then throw "Invalid style name."
    let _ ← inlinePatch {} st.patch
    let _ ← paragraphPatch {} st.patch
  let mut seen : Array Revision := #[]
  for r in s.revisions do
    checkRange s.doc r.first r.last
    if r.id == 0 || ids.contains r.id then throw "Duplicate revision ID."
    ids := ids.push r.id
    if seen.any (fun x => (r.first < x.last && r.last > x.first) || (r.first == r.last && x.first < r.first && r.first < x.last)) then
      throw "Overlapping stored revisions are unsupported."
    seen := seen.push r
  if s.revisions.size > 1000 || ids.any (· ≥ s.nextId) then throw "Invalid revision count or next ID."
  -- A note of a later change that deleted across a deletion names a change number already given out.
  if s.revisions.any (fun r => r.parked.any (·.1 ≥ s.nextId)) then throw "Invalid tracked change."

/-- The checks a document read from a file must pass before it is opened. -/
def validateNative (s : Snapshot) : Except String Unit := do
  if s.doc.size > maxCharacters then throw "Document exceeds 10 million characters."
  validateContents s

def readNative (j : Json) : Except String Snapshot := do
  -- Accept the old persisted marker so existing user documents remain readable.
  let format ← j.getObjValAs? String "format"
  let version ← j.getObjValAs? Nat "version"
  unless ["LeanWrite", "LeanWord"].contains format && (version == 1 || version == 2) do
    throw "Unsupported LeanWrite file format or version."
  if j.compress.utf8ByteSize > 1000000000 then throw "LeanWrite files are limited to 1 GB."
  let s ← if version == 2 then parseNative j else parseNativeLegacy j
  validateNative s
  return s

/-- Apply a changed style definition to every place the style was applied. -/
def restyleMarked (name : String) (patch : Json) : List Annotation → State → Except String State
  | [], s => pure s
  | m :: rest, s =>
    if m.kind == "style" && m.text == name then do
      let s ← s.select m.first m.last
      let s ← s.setInline patch
      let s ← if m.level == 1 then s.setParagraph patch else pure s
      restyleMarked name patch rest s
    else restyleMarked name patch rest s

def State.defineStyle (e : State) (j : Json) : Except String State := do
  let name ← j.getObjValAs? String "name"
  unless !name.isEmpty && name.length ≤ 100 do throw "Style names must be 1 to 100 characters."
  let patch ← j.getObjVal? "patch"
  let _ ← inlinePatch {} patch
  let _ ← paragraphPatch {} patch
  let styles := (e.now.styles.filter (·.name != name)).push { name, patch, paragraph := ← fieldOr j "paragraph" true }
  if styles.size > 100 then throw "At most 100 named styles."
  let next ← restyleMarked name patch e.now.annotations.toList { e with now := { e.now with styles } }
  let selected ← next.select e.now.first e.now.last
  return e.commit selected.now

def State.applyNamedStyle (e : State) (name : String) : Except String State := do
  let some style := e.now.styles.find? (·.name == name) | throw "Named style not found."
  let next ← e.setInline style.patch
  let next ← if style.paragraph then next.setParagraph style.patch else pure next
  if e.now.first == e.now.last then return e.commit next.now
  let (a,b) := if style.paragraph then paragraphRange e.now.doc e.now.first e.now.last else (e.now.first,e.now.last)
  let marks := next.now.annotations.filter (fun m => !(m.kind == "style" && m.first < b && m.last > a))
  let m : Annotation := { id := e.now.nextId, kind := "style", first := a, last := b, text := name, level := if style.paragraph then 1 else 2 }
  return e.commit { next.now with annotations := marks.push m, nextId := e.now.nextId + 1 }

/-- Paste Style: give the selection the character formatting named in
`patch`, and every paragraph it touches the paragraph formatting named there.
The characters are untouched, and the whole change is one Undo step. -/
def State.pasteStyle (e : State) (patch : Json) : Except String State := do
  let a ← e.setInline patch
  let b ← a.setParagraph patch
  return e.commit b.now

/-- The built-in paragraph styles: the formatting each one applies, and the
heading level it marks (0 for Title and Body, which are not headings). A
style names no font, so the paragraph keeps its own. Sizes are in half
points, spacing in twentieths of a point. -/
def builtInStyle (name : String) : Option (Json × Nat) :=
  let style (size : Nat) (bold italic : Bool) (alignment : String) (before after : Nat) : Json :=
    Json.mkObj [("size", toJson size), ("bold", toJson bold), ("italic", toJson italic),
      ("alignment", toJson alignment), ("spaceBefore", toJson before), ("spaceAfter", toJson after)]
  match name with
  | "Body" => some (style 24 false false "left" 0 0, 0)
  | "Title" => some (style 56 true false "center" 0 240, 0)
  | "Heading 1" => some (style 40 true false "left" 360 120, 1)
  | "Heading 2" => some (style 32 true false "left" 300 100, 2)
  | "Heading 3" => some (style 28 true false "left" 240 80, 3)
  | "Heading 4" => some (style 24 true false "left" 200 60, 4)
  | "Heading 5" => some (style 24 true true "left" 200 60, 5)
  | "Heading 6" => some (style 22 false true "left" 200 60, 6)
  | _ => none

/-- The part of the paragraph `p`..`q` a heading mark covers: all of it except
the line break that ends it. -/
def headingRange (doc : Document) (p q : Nat) : Nat × Nat :=
  (p, if q > p && (doc.getD (q - 1) default).char == '\n' then q - 1 else q)

/-- Apply a built-in paragraph style to every paragraph the selection touches:
set its formatting, drop any heading marks on those paragraphs, and for
Heading 1 to 6 mark the text as a heading of that level, so that it appears in
the outline and the table of contents. The selection is kept, the characters
are untouched, and the whole change is one Undo step. -/
def State.applyBuiltInStyle (e : State) (name : String) : Except String State := do
  let some found := builtInStyle name | throw "Unknown paragraph style."
  let r := paragraphRange e.now.doc e.now.first e.now.last
  let whole ← e.select r.1 r.2
  let a ← whole.setInline found.1
  let b ← a.setParagraph found.1
  let c ← b.select e.now.first e.now.last
  let h := headingRange e.now.doc r.1 r.2
  let kept := c.now.annotations.filter (fun m => !(m.kind == "heading" && m.first < r.2 && m.last > r.1))
  let marks := if found.2 == 0 || h.1 == h.2 then kept
    else kept.push { id := e.now.nextId, kind := "heading", first := h.1, last := h.2, level := found.2 }
  -- In an empty paragraph there is no text to carry the style: keep it for typing.
  let typing := if r.1 == r.2 then b.now.typing else c.now.typing
  return e.commit { c.now with annotations := marks, typing, nextId := e.now.nextId + 1 }

/-- The page a position is on. `starts` lists, for each page of the laid-out
document, the position of its first character; the layout is done by the
Mac part of the app, which is the only part that knows where lines break.
With no layout the answer is page 1. -/
def pageOf (starts : Array Nat) (position : Nat) : Nat :=
  max 1 (starts.filter (· ≤ position)).size

/-- The text of a generated field. `position` is where the field is. -/
def fieldText (s : Snapshot) (kind target : String) (starts : Array Nat := #[]) (position : Nat := 0) :
    Except String String := do
  if kind == "pagenumber" then return toString (pageOf starts position)
  if kind == "pagecount" then return toString (max 1 starts.size)
  if kind == "toc" then
    let headings := (s.annotations.filter (·.kind == "heading")).qsort (fun a b => a.first < b.first)
    if headings.isEmpty then throw "Mark headings before generating a contents list."
    let mut text := "Contents\n"
    for m in headings do
      if s.annotations.any (fun f => (f.kind == "reference" || f.kind == "toc") && f.first < m.last && f.last > m.first) then
        throw "A heading cannot contain generated fields."
      -- With a layout, each line ends with a tab and the heading's page number.
      let page := if starts.isEmpty then "" else "\t" ++ toString (pageOf starts m.first)
      text := text ++ String.ofList (List.replicate ((m.level - 1) * 2) ' ') ++ plainText (s.doc.extract m.first m.last) ++ page ++ "\n"
    return text
  let some m := s.annotations.find? (fun m => m.kind == "bookmark" && m.text == target) |
    return "[missing bookmark: " ++ target ++ "]"
  if s.annotations.any (fun f => (f.kind == "reference" || f.kind == "toc") && f.first < m.last && f.last > m.first) then
    throw "A cross-reference target cannot contain generated fields."
  return plainText (s.doc.extract m.first m.last)

def State.insertField (e : State) (kind target : String) (starts : Array Nat) : Except String State := do
  unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve changes and disable tracking before changing generated fields."
  let text ← fieldText e.now kind target starts e.now.first
  let a := e.now.first
  let inserted ← e.replace a e.now.last text
  let selected ← inserted.select a (a + text.length)
  let marked ← selected.annotate (Json.mkObj [("kind", toJson kind), ("text", toJson target)])
  return e.commit marked.now

/-- Bring one generated field up to date, if its text has changed. -/
def State.updateField (next : State) (id : Nat) (starts : Array Nat) : Except String State := do
  let some m := next.now.annotations.find? (·.id == id) | throw "Generated fields must not overlap."
  let replacement ← fieldText next.now m.kind m.text starts m.first
  if plainText (next.now.doc.extract m.first m.last) != replacement then
    let updated ← next.replaceRich m.first m.last (textDocument replacement (if m.first < next.now.doc.size then (next.now.doc.getD (m.first) default).style else {}))
    return { updated with now := { updated.now with annotations := (updated.now.annotations.filter (·.id != id)).push { m with last := m.first + replacement.length } } }
  return next

def updateEach (starts : Array Nat) : List Nat → State → Except String State
  | [], s => pure s
  | id :: rest, s => do updateEach starts rest (← s.updateField id starts)

def isGeneratedField (kind : String) : Bool :=
  kind == "toc" || kind == "reference" || kind == "pagenumber" || kind == "pagecount"

/-- Bring every generated field up to date: contents lists, cross-references,
page numbers and page counts. `starts` is the page layout (see `pageOf`).
One Undo step. -/
def State.updateFields (e : State) (starts : Array Nat) : Except String State := do
  unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve changes and disable tracking before updating fields."
  let ids := (e.now.annotations.filter (fun m => isGeneratedField m.kind)).map (·.id)
  let next ← updateEach starts ids.toList e
  return e.commit next.now

def outline (s : Snapshot) : Json := .arr (s.annotations.filterMap fun m =>
  if m.kind == "heading" || m.kind == "bookmark" || m.kind == "section" then
    some (Json.mkObj [("id", toJson m.id), ("kind", toJson m.kind), ("level", toJson m.level),
      ("first", toJson m.first), ("last", toJson m.last),
      ("text", toJson (if m.kind == "heading" then plainText (s.doc.extract m.first m.last) else m.text))])
  else none)

end LeanWrite
