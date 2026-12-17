import LeanWrite.Odt
import LeanWrite.Merge
import LeanWrite.Spelling

/-!
# The functions that alter the state

Every way the application can change a `State` is one constructor of the type
`Command` below, and `State.apply` is the single function that carries a
command out. Every way the application can read information out of a `State`
without changing it is one constructor of `Query`, carried out by
`State.answer`, whose type has no new `State` in its result and so cannot
alter anything.

The file has five parts:

1. small helpers for preferences and imported text;
2. state-altering functions that are not already defined in `Document.lean`
   or `Structure.lean`;
3. the types `Command`, `Query` and `Request`;
4. `parseRequest`, which decodes one line of JSON from the native adapter;
5. `State.apply` and `State.answer`.
-/

open Lean
namespace LeanWrite

def obj := Json.mkObj

/-! ## 1. Helpers: preferences and imported text (no state involved) -/

def validFontCatalogName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 128 && !(s.toList.any (fun c => c.toNat < 32))

-- Configuration belongs to the editor process, not to undoable document state.
def validateFontCatalog (catalog : Json) : Except String Json := do
  let entries ← catalog.getObj?
  let entries := entries.toList
  if entries.length > 16384 then throw "Font catalogue exceeds 16,384 entries."
  let mut normalized := []
  for (alias, value) in entries do
    let family := (← value.getObjValAs? String "font").trimAscii.toString
    let bold ← value.getObjValAs? Bool "bold"
    let italic ← value.getObjValAs? Bool "italic"
    unless validFontCatalogName alias && validFontCatalogName family do
      throw "Font catalogue names must have 1 to 128 characters and no control characters."
    normalized := (alias, obj [("font", toJson family), ("bold", toJson bold), ("italic", toJson italic)]) :: normalized
  return obj normalized

def normalizeFontStyle (catalog : Json) (style : Style) : Style :=
  match (do
    let alias ← catalog.getObjVal? style.font
    let font ← alias.getObjValAs? String "font"
    let bold ← alias.getObjValAs? Bool "bold"
    let italic ← alias.getObjValAs? Bool "italic"
    return { style with font, bold := style.bold || bold, italic := style.italic || italic }
    : Except String Style) with
  | .ok result => result
  | .error _ => style

def normalizeFontAliases (catalog : Json) (doc : Document) : Document :=
  doc.map fun g => { g with style := normalizeFontStyle catalog g.style }

-- Native format adapters provide data only; Lean validates and owns the snapshot.
def readInterchange (j : Json) : Except String Snapshot := do
  let entries ← j.getObjValAs? (Array Json) "runs"
  if entries.size > maxCharacters then throw "Too many imported text runs."
  let mut doc : Document := #[]
  for entry in entries do
    let text := normalizeNewlines (← entry.getObjValAs? String "text")
    checkText text
    if doc.size + text.length > maxCharacters then throw "Imported document exceeds 10 million characters."
    let patch ← entry.getObjVal? "style"
    let style ← inlinePatch {} patch
    let style ← paragraphPatch style patch
    -- An imported paragraph may be a list item. A converter says "bullet" or
    -- "number"; a document handed back by a shell carries the engine's own
    -- list number (0 for none), which is kept when it is a level that exists.
    let style := match patch.getObjVal? "list" with
      | .ok (.str kind) => if kind == "bullet" || kind == "number" then listStyle style kind else style
      | .ok value => match (fromJson? value : Except String Nat) with
        | .ok list => if list ≤ 18 then { style with list := list } else style
        | .error _ => style
      | .error _ => style
    doc := doc ++ textDocument text style
  return { doc := normalizeParagraphs doc }

/-! ## What a document must satisfy to be kept

`Snapshot.wellFormed` is the consistency check. `handle` (in `Protocol.lean`)
applies it to the result of every request. The file-opening commands also
apply it to what was read, so a file that fails it is refused by the opening
command itself. -/

/-- Do two styles have the same alignment, indents and spacing? -/
def sameParagraphSettings (a b : Style) : Bool :=
  a.alignment == b.alignment && a.indent == b.indent && a.firstIndent == b.firstIndent &&
  a.rightIndent == b.rightIndent && a.lineSpacing == b.lineSpacing &&
  a.lineMultiple == b.lineMultiple && a.spaceBefore == b.spaceBefore && a.spaceAfter == b.spaceAfter &&
  a.list == b.list

/-- Within each paragraph, every character has the same paragraph settings:
a character and the next one agree unless the first is a newline. -/
def paragraphsUniform (doc : Document) : Bool :=
  (List.range (doc.size - 1)).all fun i =>
    (doc.getD (i) default).char == '\n' || sameParagraphSettings (doc.getD (i) default).style (doc.getD (i + 1) default).style

def Snapshot.wellFormed (s : Snapshot) : Bool :=
  -- the selection lies inside the document
  s.first ≤ s.last && s.last ≤ s.doc.size &&
  -- the document is within the size limit
  s.doc.size ≤ maxCharacters &&
  -- every attached item and every tracked change lies inside the document
  s.annotations.all (fun m => m.first ≤ m.last && m.last ≤ s.doc.size) &&
  s.revisions.all (fun r => r.first ≤ r.last && r.last ≤ s.doc.size) &&
  -- no forbidden control characters
  s.doc.all (fun g => allowedChar g.char) &&
  paragraphsUniform s.doc

/-- Admit a document read from a file: refuse it if it is too long or holds a
forbidden control character, and give every paragraph one set of paragraph
settings. -/
def admitDocument (doc : Document) : Except String Document :=
  if doc.size > maxCharacters then throw "Document exceeds 10 million characters."
  else if !doc.all (fun g => allowedChar g.char) then throw "Unsupported text control character."
  else pure (normalizeParagraphs doc)

/-- Admit a document with its selection, attached items and tracked changes,
read from a file: refuse it unless it passes the consistency check. -/
def admitSnapshot (s : Snapshot) : Except String Snapshot :=
  if s.wellFormed then pure s else throw "The file's content is inconsistent. It was not opened."

/-! ## 2. State-altering functions defined here

The editing functions (`State.select`, `State.replace`, `State.format`, ...)
are in `Document.lean`; the structural ones (`State.annotate`, `State.setPage`,
`State.review`, ...) are in `Structure.lean`. The remaining ones follow. Each
takes the current state and returns the next one. Opening a document keeps the
user preferences and the font list, and discards everything else.
-/

/-- Start an empty document, with the font, size and page layout the user
chose for new documents. It counts as saved: nothing in it is unsaved work. -/
def State.newDocument (s : State) : State :=
  ({ now := { typing := { font := s.preferences.defaultFont, size := s.preferences.defaultSize },
              page := s.preferences.defaultPage },
     preferences := s.preferences, system := s.system } : State).markSaved

/-- Replace the document by one read from an RTF file. -/
def State.openRtf (s : State) (doc : Document) : State :=
  let doc := normalizeFontAliases s.system.fontCatalog doc
  { now := { doc, typing := if doc.isEmpty then {} else (doc.getD (0) default).style }, saved := { doc },
    preferences := s.preferences, system := s.system }

/-- Replace the document by one read from a LeanWrite file. -/
def State.openNative (s : State) (snapshot : Snapshot) : State :=
  ({ now := snapshot, preferences := s.preferences, system := s.system } : State).markSaved

/-- Restore a recovery copy. Unlike `openNative`, the result counts as unsaved. -/
def State.recoverNative (s : State) (snapshot : Snapshot) : State :=
  { now := snapshot, preferences := s.preferences, system := s.system }

/-- Replace the document by one read from an OpenDocument file. -/
def State.openOdt (s : State) (doc : Document) : State :=
  ({ now := { doc }, preferences := s.preferences, system := s.system } : State).markSaved

/-- Replace the document by one converted by the native adapter (DOCX, TXT, HTML, Pages). -/
def State.openInterchange (s : State) (snapshot : Snapshot) : State :=
  let snapshot := { snapshot with doc := normalizeFontAliases s.system.fontCatalog snapshot.doc }
  ({ now := snapshot, preferences := s.preferences, system := s.system } : State).markSaved

/-- Record which fonts this computer offers. The document and history are untouched. -/
def State.configureFonts (s : State) (catalog : Json) : State := { s with system.fontCatalog := catalog }

/-- Change user preferences. `patch` names only the settings to change. The
document, cursor, history and saved-file record are untouched, so this is
neither an unsaved change nor an Undo step. -/
def State.setPreferences (s : State) (patch : Json) : Except String State := do
  let privateMode ← fieldOr patch "privateMode" s.preferences.privateMode
  let checkSpelling ← fieldOr patch "checkSpelling" s.preferences.checkSpelling
  let recent : List String ← fieldOr patch "recentFiles" s.preferences.recentFiles
  let smartQuotes ← fieldOr patch "smartQuotes" s.preferences.smartQuotes
  let smartDashes ← fieldOr patch "smartDashes" s.preferences.smartDashes
  let font : String ← fieldOr patch "defaultFont" s.preferences.defaultFont
  let size : Nat ← fieldOr patch "defaultSize" s.preferences.defaultSize
  let defaultPage ← fieldOr patch "defaultPage" s.preferences.defaultPage
  let author : String ← fieldOr patch "author" s.preferences.author
  if author.length > 200 || author.toList.any (fun c => c.toNat < 32) then
    throw "The name for tracked changes must be at most 200 characters on one line."
  -- The defaults for new documents must be ones a document may use.
  let checked ← inlinePatch {} (obj [("font", toJson font), ("size", toJson size)])
  validatePage defaultPage
  -- Private mode keeps no list of recent files; otherwise at most ten paths.
  let recentFiles := if privateMode then [] else (recent.filter (fun f => f.length ≤ 2048)).take 10
  return { s with preferences := { privateMode, checkSpelling, recentFiles, smartQuotes, smartDashes,
                                   defaultFont := checked.font, defaultSize := checked.size, defaultPage, author } }

/-- What typing `text` over the range `a`..`b` becomes when smart quotes or
smart dashes are on: a straight quote becomes an opening or closing curly
quote, by the character before it; a hyphen typed straight after a hyphen
replaces both by an em dash. Otherwise the typing is unchanged. -/
def smartTyping (p : Preferences) (doc : Document) (a b : Nat) (text : String) : Nat × Nat × String :=
  let opening := a == 0 || (let c := (doc.getD (a - 1) default).char
    c.isWhitespace || c == '(' || c == '[' || c == '{' || c == '“' || c == '‘' || c == '—' || c == '–')
  if p.smartQuotes && text == "\"" then (a, b, if opening then "“" else "”")
  else if p.smartQuotes && text == "'" then (a, b, if opening then "‘" else "’")
  else if p.smartDashes && text == "-" && a == b && a > 0 && (doc.getD (a - 1) default).char == '-' then (a - 1, b, "—")
  else (a, b, text)

/-- Whether a typed run has the shape of one word: any white space first,
then no white space. -/
def wordShaped (run : Document) : Bool :=
  (run.toList.dropWhile (·.char.isWhitespace)).all (fun g => !g.char.isWhitespace)

/-- Whether typing `text` at the caret `a` continues the word being typed, so
that it belongs to the Undo step already recorded for that word. This holds
when one character that is not white space is typed with nothing selected,
there is nothing to redo, and the document differs from the one the last
Undo step would bring back only by a word-shaped run of text that ends at
the caret. Nothing is remembered between requests: the answer is worked out
from the document and the last Undo step alone. -/
def continuesTypingRun (s : State) (a b : Nat) (text : String) : Bool :=
  a == b && text.length == 1 && !text.any Char.isWhitespace && s.history.future.isEmpty &&
  match s.history.past with
  | [] => false
  | p :: _ =>
    let old := p.doc
    let now := s.now.doc
    old.size < now.size &&
      (let k := now.size - old.size
       k ≤ a && a ≤ now.size && wordShaped (now.extract (a - k) a) &&
       old.extract 0 (a - k) == now.extract 0 (a - k) &&
       old.extract (a - k) old.size == now.extract a now.size)

/-- Typing at the keyboard: an ordinary replacement of what `smartTyping`
gives. A character that continues the word being typed (`continuesTypingRun`)
records no Undo step of its own, so one Undo takes back the whole word. -/
def State.typeText (s : State) (a b : Nat) (text : String) : Except String State := do
  let t := smartTyping s.preferences s.now.doc a b text
  let next ← s.replace t.1 t.2.1 t.2.2
  return if continuesTypingRun s t.1 t.2.1 t.2.2 then { next with history := s.history } else next

/-- Supply the spelling word list: one word per line. -/
def State.configureDictionary (s : State) (words : String) : State :=
  { s with system.dictionary := (words.splitOn "\n").foldl (fun d w => if w.isEmpty then d else d.insert w) {} }

/-- The exact contents of the settings file. It is computed from the
preferences alone, so it cannot contain anything from a document. -/
def settingsFile (p : Preferences) : String := (toJson p).compress

/-- Replace a range by formatted text from the clipboard. -/
def State.pasteRich (s : State) (first last : Nat) (doc : Document) : Except String State :=
  s.replaceRich first last (normalizeFontAliases s.system.fontCatalog doc)

/-- Give the copied items new numbers and move them to where the text was
pasted. `start` is where the pasted text starts and `base` the first free
number; the `k`-th item gets number `base + k`. A reply is pointed at the new
number of the comment it answers. Each item must fit the pasted text and
pass the same checks as an item made by hand. A bookmark whose name is
already taken is left out, so that names stay unique. -/
def placeMarks (doc : Document) (start base : Nat) (all : Array Annotation) :
    List Annotation → Nat → Array Annotation → Except String (Array Annotation)
  | [], _, placed => pure placed
  | m :: rest, k, placed => do
    let parent := all.findIdx? (fun p => m.kind == "comment" && m.data == replyTag p.id)
    let data := match parent with
      | some i => replyTag (base + i)
      | none => if m.kind == "comment" && m.data.startsWith "reply:" then "" else m.data
    let moved : Annotation := { m with id := base + k, first := start + m.first, last := start + m.last, data := data }
    unless moved.first ≤ moved.last && moved.last ≤ doc.size do
      throw "The copied structure does not fit the pasted text."
    validateAnnotation doc moved
    if moved.kind == "bookmark" && placed.any (fun a => a.kind == "bookmark" && a.text == moved.text) then
      placeMarks doc start base all rest (k + 1) placed
    else
      placeMarks doc start base all rest (k + 1) (placed.push moved)

/-- Paste text copied from a LeanWrite window together with the items attached
to it: tables, notes, comments, images, headings, links. `marks` holds those
items with positions counted from the start of the copied text. The text
goes in exactly as an ordinary paste does; then each item is attached to its
place in the pasted text. One Undo step. -/
def State.pasteStructured (s : State) (first last : Nat) (doc : Document) (marks : Array Annotation) :
    Except String State := do
  let pasted ← s.pasteRich first last doc
  if pasted.now.annotations.size + marks.size > 1000 then throw "At most 1000 document annotations are supported."
  let placed ← placeMarks pasted.now.doc first pasted.now.nextId marks marks.toList 0 pasted.now.annotations
  let typing := pasted.now.typing
  let nextId := pasted.now.nextId + marks.size
  return s.commit { pasted.now with annotations := placed, typing := typing, nextId := nextId }

/-- Turn Track Changes on or off. -/
def State.setTracking (s : State) (enabled : Bool) : State :=
  s.commit { s.now with tracking := enabled }

def State.insertImage (s : State) (caption : String) (data : Json) (width : Nat) : Except String State := do
  unless s.now.revisions.isEmpty && !s.now.tracking do throw "Accept or reject all tracked changes and turn off tracking before inserting an image."
  let a := s.now.first
  let inserted ← s.replace a s.now.last (String.singleton (Char.ofNat 65532))
  let selected ← inserted.select a (a + 1)
  let marked ← selected.annotate (obj [("kind", toJson "image"),
    ("text", toJson caption), ("data", data), ("level", toJson width)])
  return s.commit marked.now

def State.insertTable (s : State) (rows columns : Nat) : Except String State := do
  unless s.now.revisions.isEmpty && !s.now.tracking do throw "Accept or reject all tracked changes and turn off tracking before inserting a table."
  unless rows > 0 && rows ≤ 100 && columns > 0 && columns ≤ 20 do throw "Tables support 1 to 100 rows and 1 to 20 columns."
  let mut text := ""
  for r in [:rows] do
    for c in [:columns] do
      text := text ++ s!"Cell {r+1},{c+1}" ++ "\n"
  -- A table starts its own paragraph: in the middle or at the end of a line,
  -- the paragraph break is inserted with it.
  let lead := if s.now.first > 0 && (s.now.doc.getD (s.now.first - 1) default).char != '\n' then "\n" else ""
  let a := s.now.first + lead.length
  let inserted ← s.replace s.now.first s.now.last (lead ++ text)
  let selected ← inserted.select a (a + text.length)
  let marked ← selected.annotate (obj [("kind", toJson "table"), ("level", toJson columns)])
  return s.commit marked.now

/-! ### Changing a table

A table is a run of cells, each one paragraph, with a fixed number of columns.
Rows and columns are added and removed by inserting and deleting paragraph
ends inside the table, one place at a time, so that comments, links and other
items in the remaining cells keep their places. -/

/-- Where each cell of the table from `first` to `last` begins. -/
def cellStarts (doc : Document) (first last : Nat) : Array Nat :=
  (List.range (last - first)).foldl
    (fun found i => if i == 0 || (doc.getD (first + i - 1) default).char == '\n' then found.push (first + i) else found) #[]

/-- What a table command will do: the places to change, last place first
(each is: from, to, and how many paragraph ends to put there instead), the
table item afterwards (none if the table is deleted), and where the cursor goes. -/
structure TablePlan where
  edits : List (Nat × Nat × Nat)
  table : Option Annotation
  cursor : Nat

def padTo (xs : List Nat) (n : Nat) : List Nat := (xs ++ List.replicate n 0).take n

/-- Work out a table command for the table the cursor is in. Nothing is
changed here. -/
def tablePlan (s : Snapshot) (action : String) (j : Json) : Except String TablePlan := do
  let header : Nat ← fieldOr j "header" 1000
  let border : Nat ← fieldOr j "border" 1000
  let widthsText : String ← fieldOr j "widths" ""
  let background : Nat ← fieldOr j "background" 1000
  unless s.revisions.isEmpty && !s.tracking do
    throw "Accept or reject the tracked changes and turn off Track Changes before changing a table."
  let cursor := s.first
  let some m := s.annotations.find? (fun a => a.kind == "table" && a.first ≤ cursor && cursor < a.last)
    | throw "Put the cursor in a table first."
  let some o := tableOptions m | throw "This table's settings cannot be read."
  let columns := m.level
  let starts := cellStarts s.doc m.first m.last
  let count := starts.size
  unless columns > 0 && count > 0 && count % columns == 0 do
    throw "This table's cells are out of step with its columns. Undo the last change to it."
  let rows := count / columns
  let cell := (starts.filter (· ≤ cursor)).size - 1
  let row := cell / columns
  let column := cell % columns
  let startOf (k : Nat) : Nat := starts.getD k m.last
  let cells := padTo o.cells count
  let widths := if o.widths.length == columns then o.widths else List.replicate columns 100
  let rowsOf (xs : List Nat) : List (List Nat) := (List.range rows).map fun r => (xs.drop (r * columns)).take columns
  let joined (k : Nat) : Bool := cells.getD k 0 / 10 == 1
  let rowEnd := (row + 1) * columns
  let plan (edits : List (Nat × Nat × Nat)) (last level : Nat) (o : TableOptions) (cursor : Nat) : TablePlan :=
    { edits := edits, table := some { m with last := last, level := level, options := some o.text }, cursor := min cursor (last - 1) }
  if action == "rowAbove" || action == "rowBelow" then
    unless count + columns ≤ 2000 do throw "Tables are limited to 2000 cells."
    let above := action == "rowAbove"
    let r := if above then row else row + 1
    -- Above: before the row's first cell. Below: just before the paragraph
    -- end that closes the row's last cell, so the new cells stay inside.
    let p := if above then startOf (r * columns) else startOf (r * columns) - 1
    let o := { o with header := (if r < o.header then o.header + 1 else o.header),
                      cells := cells.take (r * columns) ++ List.replicate columns 0 ++ cells.drop (r * columns) }
    return plan [(p, p, columns)] (m.last + columns) columns o (if above then p else p + 1)
  else if action == "deleteRow" then
    unless rows > 1 do throw "This is the table's only row. Use Delete Table instead."
    let a := startOf (row * columns)
    let b := startOf (rowEnd)
    let o := { o with header := (if row < o.header then o.header - 1 else o.header),
                      cells := cells.take (row * columns) ++ cells.drop rowEnd }
    return plan [(a, b, 0)] (m.last - (b - a)) columns o a
  else if action == "columnLeft" || action == "columnRight" then
    unless columns < 20 && count + rows ≤ 2000 do throw "Tables support up to 20 columns and 2000 cells."
    let c := if action == "columnLeft" then column else column + 1
    let edits := (List.range rows).reverse.map fun r =>
      let p := if c < columns then startOf (r * columns + c) else startOf ((r + 1) * columns) - 1
      (p, p, 1)
    let o := { o with widths := widths.take c ++ [widths.getD (min c (columns - 1)) 100] ++ widths.drop c,
                      cells := ((rowsOf cells).map fun xs => xs.take c ++ [0] ++ xs.drop c).flatten }
    -- The cursor goes to the new cell in the row it was in. Each row above
    -- has gained one cell, which moves this row's cells along by one each.
    let newCell := (if c < columns then startOf (row * columns + c) else startOf ((row + 1) * columns)) + row
    return plan edits (m.last + rows) (columns + 1) o newCell
  else if action == "deleteColumn" then
    unless columns > 1 do throw "This is the table's only column. Use Delete Table instead."
    let edits := (List.range rows).reverse.map fun r => (startOf (r * columns + column), startOf (r * columns + column + 1), 0)
    let removed := edits.foldl (fun n x => n + (x.2.1 - x.1)) 0
    -- If the cell that goes headed a joined group, the next cell heads it now.
    let without (xs : List Nat) : List Nat :=
      xs.take column ++ (match xs.drop column with
        | gone :: next :: rest => (if gone / 10 == 0 then next % 10 else next) :: rest
        | _ => [])
    let o := { o with widths := widths.take column ++ widths.drop (column + 1), cells := ((rowsOf cells).map without).flatten }
    return plan edits (m.last - removed) (columns - 1) o (startOf (row * columns))
  else if action == "deleteTable" then
    return { edits := [(m.first, m.last, 0)], table := none, cursor := m.first }
  else if action == "merge" then
    let some k := (List.range count).find? (fun k => k > cell && k < rowEnd && !joined k)
      | throw "There is no cell to the right to merge with."
    return plan [] m.last columns { o with cells := cells.set k (cells.getD k 0 % 10 + 10) } cursor
  else if action == "split" then
    let head := ((List.range (cell + 1)).reverse.find? (fun k => k ≥ row * columns && !joined k)).getD (row * columns)
    let inGroup (k : Nat) : Bool := k > head && k < rowEnd && (List.range (k - head)).all (fun d => joined (head + 1 + d))
    unless (List.range count).any inGroup do throw "This cell is not merged."
    return plan [] m.last columns { o with cells := cells.mapIdx (fun k v => if inGroup k then v % 10 else v) } cursor
  else if action == "set" then
    let header := if header == 1000 then o.header else header
    unless header ≤ rows do throw "There cannot be more header rows than rows."
    let border := if border == 1000 then o.border else border
    let some newWidths := numberList widthsText | throw "Column widths are whole numbers separated by commas."
    unless newWidths.isEmpty || newWidths.length == columns do throw "Give one width for each column."
    let widths := if newWidths.isEmpty then o.widths else newWidths
    let through := s.last - 1
    let lastCell := if s.last > cursor then (starts.filter (· ≤ through)).size - 1 else cell
    let cells := if background == 1000 then cells
      else cells.mapIdx (fun k v => if cell ≤ k && k ≤ lastCell then v / 10 * 10 + background else v)
    return { edits := [], table := some { m with options := some ({ header, border, widths, cells } : TableOptions).text }, cursor := cursor }
  else throw "Unknown table command."

/-- Change the document at several places, in the order given. -/
def State.editAll (e : State) : List (Nat × Nat × Nat) → Except String State
  | [] => pure e
  | (a, b, n) :: rest => do
    let next ← e.replaceRich a b (Array.replicate n { char := '\n', style := e.now.typing })
    next.editAll rest

/-- Carry out a table command for the table the cursor is in: add or delete a
row or column, delete the table, join or split cells, or change header rows,
border, column widths and cell backgrounds. The result is checked to be a
proper table before it is kept, and it is one Undo step. -/
def State.tableEdit (e : State) (action : String) (j : Json) : Except String State := do
  let plan ← tablePlan e.now action j
  let next ← e.editAll plan.edits
  let moved ← next.select plan.cursor plan.cursor
  match plan.table with
  | none => return e.commit moved.now
  | some table =>
    validateAnnotation moved.now.doc table
    let swap (a : Annotation) : Annotation := if a.id == table.id && a.kind == "table" then table else a
    return e.commit { moved.now with annotations := moved.now.annotations.map swap }

/-- The footnote that comes `k`-th in the text, counting from 0. -/
def footnoteAt (s : Snapshot) (k : Nat) : Option Annotation :=
  ((s.annotations.filter (·.kind == "footnote")).qsort (fun x y => x.first < y.first))[k]?

/-- Give the `k`-th footnote marker (counting from 0) the number of its place
in the text, `k + 1`, if it still has the form of a number in square
brackets and does not read so already. -/
def State.renumberStep (s : State) (m : Annotation) (k : Nat) : State :=
  if m.last < m.first + 3 || (s.now.doc.getD m.first default).char != '['
      || (s.now.doc.getD (m.last - 1) default).char != ']'
      || !(s.now.doc.extract (m.first + 1) (m.last - 1)).all (·.char.isDigit)
      || String.ofList ((s.now.doc.extract (m.first + 1) (m.last - 1)).toList.map (·.char)) == toString (k + 1) then s
  else
    match s.replace (m.first + 1) (m.last - 1) (toString (k + 1)) with
    | .ok t => t
    | .error _ => s

/-- Give the footnote markers from the `k`-th on the numbers of their places
in the text: the first marker reads [1], the second [2], and so on. `fuel`
bounds the number of markers looked at. -/
def State.renumberFootnotes : Nat → Nat → State → State
  | 0, _, s => s
  | fuel + 1, k, s =>
    match footnoteAt s.now k with
    | none => s
    | some m => State.renumberFootnotes fuel (k + 1) (s.renumberStep m k)

/-- Put a footnote marker at the cursor, in place of the selection, and
attach the note to it. The marker shows the note's place among the
footnotes, in the order of the text. The result is not yet an Undo step. -/
def State.placeFootnote (s : State) (text : Json) : Except String State := do
  unless s.now.revisions.isEmpty && !s.now.tracking do throw "Accept or reject all tracked changes and turn off tracking before inserting a footnote."
  let a := s.now.first
  let earlier := (s.now.annotations.filter (fun m => m.kind == "footnote" && m.first < a)).size
  let marker := s!"[{earlier + 1}]"
  let inserted ← s.replace a s.now.last marker
  let selected ← inserted.select a (a + marker.length)
  selected.annotate (obj [("kind", toJson "footnote"), ("text", text)])

/-- Insert a footnote at the cursor. The markers after it are renumbered, so
that the markers always read [1], [2], … in the order of the text. The new
marker is left selected. All of it is one Undo step. -/
def State.insertFootnote (s : State) (text : Json) : Except String State := do
  let marked ← s.placeFootnote text
  let numbered := State.renumberFootnotes marked.now.annotations.size 0 marked
  let final ← numbered.select marked.now.first marked.now.last
  return s.commit final.now

/-! ## 3. The complete lists of commands and queries -/

/-- Every operation that can alter the state. There are no others: the
application changes a `State` only through `State.apply`. Arguments written
`patch` or `fields` are JSON objects whose members are all optional. -/
inductive Command where
  -- whole-document commands
  | newDocument
  | openRtf (doc : Document)
  | openNative (snapshot : Snapshot)
  | recoverNative (snapshot : Snapshot)
  | openOdt (doc : Document)
  | openInterchange (snapshot : Snapshot)
  | markSaved
  -- preferences and system configuration
  | setPreferences (patch : Json)
  | configureFonts (catalog : Json)
  | configureDictionary (words : String)
  -- cursor
  | select (first last : Nat)
  | find (query : String) (caseSensitive backwards : Bool)
  -- text
  | replace (first last : Nat) (text : String)
  | typeText (first last : Nat) (text : String)
  | pasteRich (first last : Nat) (doc : Document)
  | pasteStructured (first last : Nat) (doc : Document) (marks : Array Annotation)
  | replaceMatch (query replacement : String) (caseSensitive : Bool)
  | replaceAll (query replacement : String) (caseSensitive : Bool)
  -- the same three with Whole Words or wildcards switched on
  | findPattern (query : String) (caseSensitive wholeWords wildcards backwards : Bool)
  | replacePattern (query replacement : String) (caseSensitive wholeWords wildcards : Bool)
  | replaceAllPattern (query replacement : String) (caseSensitive wholeWords wildcards : Bool)
  -- formatting
  | format (kind : String)
  | resize (bigger : Bool)
  | setInline (patch : Json)
  | setParagraph (patch : Json)
  | makeList (kind : String)
  | setList (kind : String)
  | defineStyle (fields : Json)
  | applyNamedStyle (name : String)
  | pasteStyle (patch : Json)
  | applyBuiltInStyle (name : String)
  -- page and structure
  | setPage (patch : Json)
  | annotate (fields : Json)
  | removeAnnotation (id : Nat)
  | replyToComment (id : Nat) (text : String)
  | resolveComment (id : Nat) (resolved : Bool)
  | setImage (id : Nat) (settings : Json)
  | table (action : String) (settings : Json)
  | removeComment (id : Nat)
  | insertImage (caption : String) (data : Json) (width : Nat)
  | insertTable (rows columns : Nat)
  | insertFootnote (text : Json)
  | insertContents
  | insertReference (target : String)
  | updateFields (pageStarts : Array Nat)
  | insertPageField (count : Bool) (pageStarts : Array Nat)
  -- review
  | setTracking (enabled : Bool)
  | review (id : Nat) (accept : Bool)
  | formatTracked (kind : String)
  | setInlineTracked (patch : Json)
  | resizeTracked (bigger : Bool)
  | stampRevisions (author date : String)
  -- history
  | undo
  | redo

/-- Every operation that reads from the state without altering it.
`exportSelection` says where the copied text is going: the system clipboard,
shared with other applications, or LeanWrite's own internal buffer. -/
inductive Query where
  | state
  | exportRtf
  | exportNative
  | exportOdt
  | exportSelection (toSystemClipboard : Bool)
  | exportStructured (toSystemClipboard : Bool)
  | recoveryCopy
  | exportSettings
  | suggest (word : String)
  | mailMerge (records : Array Json)

/-- What the answer to a query is for. Private mode is defined in these terms. -/
inductive Purpose where
  | display            -- drawing the window, and printing when the user asks
  | save               -- a file the user explicitly asked to save
  | internalClipboard  -- Copy or Cut into LeanWrite's own buffer
  | systemClipboard    -- Copy or Cut shared with other applications
  | recovery           -- an automatic recovery copy on disk
  | settings           -- the settings file: preferences only, no document content
  deriving BEq, Repr

def Query.purpose : Query → Purpose
  | .state | .suggest _ => .display
  | .exportSettings => .settings
  | .exportRtf | .exportNative | .exportOdt | .mailMerge _ => .save
  | .exportSelection true | .exportStructured true => .systemClipboard
  | .exportSelection false | .exportStructured false => .internalClipboard
  | .recoveryCopy => .recovery

/-- The Private mode rule: document content leaves the application only for
display, for printing, or for a save the user asked for. Copy and Cut stay in
the internal buffer. -/
def Purpose.allowedInPrivateMode : Purpose → Bool
  | .display | .save | .internalClipboard | .settings => true
  | .systemClipboard | .recovery => false

/-- One request from the native adapter. -/
inductive Request where
  | command (c : Command)
  | query (q : Query)

/-! ## 4. Decoding a request

`parseRequest` does not see the state. It turns the JSON text of a request
into a `Request`, decoding any file contents it carries on the way.
-/

def parseRequest (j : Json) : Except String Request := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "state" => return .query .state
  | "export" => return .query .exportRtf
  | "exportNative" => return .query .exportNative
  | "exportODT" => return .query .exportOdt
  | "exportSelection" => return .query (.exportSelection (← fieldOr j "system" true))
  | "exportStructured" => return .query (.exportStructured (← fieldOr j "system" true))
  | "exportRecovery" => return .query .recoveryCopy
  | "exportSettings" => return .query .exportSettings
  | "suggest" => return .query (.suggest (← j.getObjValAs? String "word"))
  | "mailMerge" => return .query (.mailMerge (← j.getObjValAs? (Array Json) "records"))
  | "new" => return .command .newDocument
  | "open" => return .command (.openRtf (← Rtf.read (← j.getObjValAs? String "rtf")))
  | "openNative" => return .command (.openNative (← readNative (← j.getObjVal? "file")))
  | "recoverNative" => return .command (.recoverNative (← readNative (← j.getObjVal? "file")))
  | "openODT" => return .command (.openOdt (← Odt.read (← j.getObjVal? "xml")))
  | "openInterchange" => return .command (.openInterchange (← readInterchange j))
  | "saved" => return .command .markSaved
  | "preferences" => return .command (.setPreferences j)
  | "configureDictionary" => return .command (.configureDictionary (← j.getObjValAs? String "words"))
  | "configureFonts" => return .command (.configureFonts (← validateFontCatalog (← j.getObjVal? "fonts")))
  | "select" => return .command (.select (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last"))
  | "find" =>
    return .command (.find (← j.getObjValAs? String "query")
      (← fieldOr j "caseSensitive" true) (← fieldOr j "backwards" false))
  | "replace" =>
    return .command (.replace (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last")
      (← j.getObjValAs? String "text"))
  | "type" =>
    return .command (.typeText (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last")
      (← j.getObjValAs? String "text"))
  | "pasteRtf" =>
    let doc ← Rtf.read (← j.getObjValAs? String "rtf")
    return .command (.pasteRich (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") doc)
  | "pasteStructured" =>
    let doc ← Rtf.read (← j.getObjValAs? String "rtf")
    return .command (.pasteStructured (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") doc
      (← fieldOr j "marks" #[]))
  | "findWith" =>
    return .command (.findPattern (← j.getObjValAs? String "query") (← fieldOr j "caseSensitive" true)
      (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false) (← fieldOr j "backwards" false))
  | "replaceMatchWith" =>
    return .command (.replacePattern (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement")
      (← fieldOr j "caseSensitive" true) (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false))
  | "replaceAllWith" =>
    return .command (.replaceAllPattern (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement")
      (← fieldOr j "caseSensitive" true) (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false))
  | "replaceMatch" =>
    return .command (.replaceMatch (← j.getObjValAs? String "query")
      (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true))
  | "replaceAll" =>
    return .command (.replaceAll (← j.getObjValAs? String "query")
      (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true))
  | "format" => return .command (.format (← j.getObjValAs? String "kind"))
  | "resize" => return .command (.resize (← j.getObjValAs? Bool "bigger"))
  | "setStyle" => return .command (.setInline j)
  | "paragraph" => return .command (.setParagraph j)
  | "list" => return .command (.makeList (← j.getObjValAs? String "kind"))
  | "setList" => return .command (.setList (← j.getObjValAs? String "kind"))
  | "defineStyle" => return .command (.defineStyle j)
  | "applyNamedStyle" => return .command (.applyNamedStyle (← j.getObjValAs? String "name"))
  | "pasteStyle" => return .command (.pasteStyle j)
  | "paragraphStyle" => return .command (.applyBuiltInStyle (← j.getObjValAs? String "name"))
  | "page" => return .command (.setPage j)
  | "annotate" => return .command (.annotate j)
  | "removeAnnotation" => return .command (.removeAnnotation (← j.getObjValAs? Nat "id"))
  | "replyComment" => return .command (.replyToComment (← j.getObjValAs? Nat "id") (← j.getObjValAs? String "text"))
  | "table" => return .command (.table (← j.getObjValAs? String "action") j)
  | "setImage" => return .command (.setImage (← j.getObjValAs? Nat "id") j)
  | "resolveComment" => return .command (.resolveComment (← j.getObjValAs? Nat "id") (← fieldOr j "resolved" true))
  | "removeComment" => return .command (.removeComment (← j.getObjValAs? Nat "id"))
  | "insertImage" =>
    return .command (.insertImage (← fieldOr j "caption" "") (← j.getObjVal? "data") (← fieldOr j "width" 240))
  | "insertTable" => return .command (.insertTable (← j.getObjValAs? Nat "rows") (← j.getObjValAs? Nat "columns"))
  | "insertFootnote" => return .command (.insertFootnote (← j.getObjVal? "text"))
  | "insertTOC" => return .command .insertContents
  | "insertReference" => return .command (.insertReference (← j.getObjValAs? String "target"))
  | "updateFields" => return .command (.updateFields (← fieldOr j "pageStarts" #[]))
  | "insertPageField" => return .command (.insertPageField (← fieldOr j "count" false) (← fieldOr j "pageStarts" #[]))
  | "tracking" => return .command (.setTracking (← j.getObjValAs? Bool "enabled"))
  | "review" => return .command (.review (← j.getObjValAs? Nat "id") (← j.getObjValAs? Bool "accept"))
  | "formatTracked" => return .command (.formatTracked (← j.getObjValAs? String "kind"))
  | "setStyleTracked" => return .command (.setInlineTracked j)
  | "resizeTracked" => return .command (.resizeTracked (← j.getObjValAs? Bool "bigger"))
  | "stampRevisions" => return .command (.stampRevisions (← j.getObjValAs? String "author") (← j.getObjValAs? String "date"))
  | "undo" => return .command .undo
  | "redo" => return .command .redo
  | _ => throw s!"Unknown operation: {op}."

/-! ## 5. Carrying out a request -/

/-- Extra members a command or query adds to the reply, such as a match count
or exported file contents. -/
abbrev Extras := List (String × Json)

/-- Carry out one command, before the preferences guard in `State.apply`. -/
def State.applyCommand (s : State) : Command → Except String (State × Extras)
  | .newDocument => return (s.newDocument, [])
  | .openRtf doc => return (s.openRtf (← admitDocument doc), [])
  | .openNative snapshot => return (s.openNative (← admitSnapshot snapshot), [])
  | .recoverNative snapshot => return (s.recoverNative (← admitSnapshot snapshot), [])
  | .openOdt doc => return (s.openOdt (← admitDocument doc), [])
  | .openInterchange snapshot => return (s.openInterchange (← admitSnapshot snapshot), [])
  | .markSaved => return (s.markSaved, [])
  | .setPreferences patch => return (← s.setPreferences patch, [])
  | .configureDictionary words => return (s.configureDictionary words, [])
  | .configureFonts catalog => return (s.configureFonts catalog, [])
  | .select first last => return (← s.select first last, [])
  | .find query caseSensitive backwards => do
    let (selected, found, count) ← s.findText query caseSensitive backwards
    return (selected, [("found", toJson found), ("matchCount", toJson count)])
  | .replace first last text => return (← s.replace first last text, [])
  | .typeText first last text => return (← s.typeText first last text, [])
  | .pasteRich first last doc => return (← s.pasteRich first last doc, [])
  | .pasteStructured first last doc marks => return (← s.pasteStructured first last doc marks, [])
  | .findPattern query caseSensitive wholeWords wildcards backwards => do
    let (selected, found, count) ← s.findPattern query caseSensitive wholeWords wildcards backwards
    return (selected, [("found", toJson found), ("matchCount", toJson count)])
  | .replacePattern query replacement caseSensitive wholeWords wildcards => do
    let (edited, count) ← s.replacePattern query replacement caseSensitive wholeWords wildcards
    return (edited, [("replaced", toJson count), ("replacedCount", toJson count)])
  | .replaceAllPattern query replacement caseSensitive wholeWords wildcards => do
    let (edited, count) ← s.replaceAllPattern query replacement caseSensitive wholeWords wildcards
    return (edited, [("replaced", toJson count), ("replacedCount", toJson count)])
  | .replaceMatch query replacement caseSensitive => do
    let (edited, count) ← s.replaceMatch query replacement caseSensitive
    return (edited, [("replaced", toJson count), ("replacedCount", toJson count)])
  | .replaceAll query replacement caseSensitive => do
    let (edited, count) ← s.replaceAll query replacement caseSensitive
    return (edited, [("replaced", toJson count), ("replacedCount", toJson count)])
  | .format kind => return (← s.format kind, [])
  | .resize bigger => return (← s.resize bigger, [])
  | .setInline patch => return (← s.setInline patch, [])
  | .setParagraph patch => return (← s.setParagraph patch, [])
  | .makeList kind => return (← s.makeList kind, [])
  | .setList kind => return (← s.setList kind, [])
  | .defineStyle fields => return (← s.defineStyle fields, [])
  | .applyNamedStyle name => return (← s.applyNamedStyle name, [])
  | .pasteStyle patch => return (← s.pasteStyle patch, [])
  | .applyBuiltInStyle name => return (← s.applyBuiltInStyle name, [])
  | .setPage patch => return (← s.setPage patch, [])
  | .annotate fields => return (← s.annotate fields, [])
  | .removeAnnotation id => return (← s.removeAnnotation id, [])
  | .replyToComment id text => return (← s.replyToComment id text, [])
  | .resolveComment id resolved => return (← s.resolveComment id resolved, [])
  | .setImage id settings => return (← s.setImage id settings, [])
  | .table action settings => return (← s.tableEdit action settings, [])
  | .removeComment id => return (← s.removeComment id, [])
  | .insertImage caption data width => return (← s.insertImage caption data width, [])
  | .insertTable rows columns => return (← s.insertTable rows columns, [])
  | .insertFootnote text => return (← s.insertFootnote text, [])
  | .insertContents => return (← s.insertField "toc" "" #[], [])
  | .insertReference target => return (← s.insertField "reference" target #[], [])
  | .updateFields starts => return (← s.updateFields starts, [])
  | .insertPageField count starts => return (← s.insertField (if count then "pagecount" else "pagenumber") "" starts, [])
  | .setTracking enabled => return (s.setTracking enabled, [])
  | .review id accept => return (← s.review id accept, [])
  | .formatTracked kind => return (← s.formatTracked kind, [])
  | .setInlineTracked patch => return (← s.setInlineTracked patch, [])
  | .resizeTracked bigger => return (← s.resizeTracked bigger, [])
  | .stampRevisions author date => return (← s.stampRevisions author date, [])
  | .undo => return (s.undo, [])
  | .redo => return (s.redo, [])

/-- The five commands that replace the document by one read from a file. -/
def Command.opensFile : Command → Bool
  | .openRtf _ | .openNative _ | .recoverNative _ | .openOdt _ | .openInterchange _ => true
  | _ => false

def Command.isSetPreferences : Command → Bool
  | .setPreferences _ => true
  | _ => false

/-- The transition function: carry out one command. The result is the next
state, or an error message, in which case the state does not change. Three
search commands also report what they found.

The preferences guard: whatever a command does, the preferences of the next
state are those of the current one, unless the command is `setPreferences`.
So only the Preferences command can turn Private mode on or off. -/
def State.apply (s : State) (c : Command) : Except String (State × Extras) := do
  let (next, extra) ← s.applyCommand c
  return (if c.isSetPreferences then next else { next with preferences := s.preferences }, extra)

/-- The answers themselves, before the Private mode rule is applied. -/
def State.answerUnchecked (s : State) : Query → Except String Extras
  | .state => return []
  | .exportRtf => do
    unless s.now.page == ({} : PageSettings) && s.now.annotations.isEmpty && s.now.styles.isEmpty && s.now.revisions.isEmpty && !s.now.tracking do
      throw "Use Save As with .leanwrite to preserve page settings, structure, styles, and review data. RTF cannot retain these features."
    return [("rtf", toJson (Rtf.write s.now.doc))]
  | .exportNative => return [("file", nativeFile s.now)]
  | .exportOdt => return [("content", toJson (← Odt.write s.now))]
  | .recoveryCopy => return [("file", nativeFile s.now)]
  | .exportSettings => return [("settings", toJson (settingsFile s.preferences))]
  | .suggest word => return [("suggestions", toJson (suggestions s.system.dictionary word))]
  | .exportSelection _ => do
    if s.now.annotations.any (fun m => m.first < s.now.last && m.last > s.now.first) then
      throw "This selection contains structure. Copy plain text explicitly or save the LeanWrite document."
    let doc := s.now.doc.extract s.now.first s.now.last
    return [("rtf", toJson (Rtf.write doc)), ("text", toJson (plainText doc))]
  | .exportStructured _ =>
    -- Copy with structure: the selected text, and the items attached wholly
    -- inside it, their positions counted from the start of the selection.
    let doc := s.now.doc.extract s.now.first s.now.last
    let inside := s.now.annotations.filter (fun m => s.now.first ≤ m.first && m.last ≤ s.now.last)
    let marks := inside.map (fun m => { m with first := m.first - s.now.first, last := m.last - s.now.first })
    return [("rtf", toJson (Rtf.write doc)), ("text", toJson (plainText doc)), ("marks", toJson marks)]
  | .mailMerge records => return [("files", ← mergeFiles s.now records)]

/-- Answer one query. The result contains no `State`, so a query cannot alter
the state. In Private mode, a query whose purpose is not allowed is refused
before any document content is produced. -/
def State.answer (s : State) (q : Query) : Except String Extras := do
  if s.preferences.privateMode && !q.purpose.allowedInPrivateMode then
    throw (match q.purpose with
      | .recovery => "Private mode is on: recovery copies are not written."
      | _ => "Private mode is on: copied text stays inside LeanWrite.")
  s.answerUnchecked q

/-- What a request's reply is for. A command's reply is the view of the new
state, used to draw the window. -/
def Request.purpose : Request → Purpose
  | .command _ => .display
  | .query q => q.purpose

end LeanWrite
