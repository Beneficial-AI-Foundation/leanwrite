import LeanWrite.State

/-!
# Editing the text

State-altering functions for the text, cursor, formatting and history. Each
is named `State.something`, takes the current state, and returns the next one
(or an error, leaving the state as it was):

`State.select`, `State.replaceRich`, `State.replace`, `State.format`,
`State.setInline`, `State.setParagraph`, `State.makeList`, `State.findText`,
`State.replaceMatch`, `State.replaceAll`, `State.undo`, `State.redo`,
`State.markSaved`, and `State.commit`, the one place where history is recorded.

Everything else in the file is a helper with no state of its own: observers
(`plainText`, `snapshotExtras`, `State.dirty`), validators (`checkRange`,
`checkText`), and pure calculations on text, styles and positions.
-/

namespace LeanWrite

def plainText (doc : Document) : String := String.ofList (doc.toList.map (·.char))

def textDocument (s : String) (style : Style := {}) : Document :=
  s.toList.toArray.map fun c => ⟨c, style⟩

def snapshotExtras (s : Snapshot) : String :=
  (Lean.Json.mkObj [("page", Lean.toJson s.page), ("annotations", Lean.toJson s.annotations),
    ("styles", Lean.toJson s.styles), ("tracking", Lean.toJson s.tracking),
    ("revisions", Lean.toJson (s.revisions.map fun r => (r.id, r.first, r.last, plainText r.before))) ]).compress

/-- What identifies a named style when two lists of styles are compared: its
name, whether it is a paragraph style, and its definition as the text that is
written to a file. -/
def styleKey (st : NamedStyle) : String × Bool × String := (st.name, st.paragraph, st.patch.compress)

/-- The unsaved-changes indicator: on unless each of the seven things a
LeanWrite file is computed from is the same now as in the record of the file
on disk. -/
def State.dirty (e : State) : Bool :=
  !(decide (e.now.doc = e.saved.doc) && decide (e.now.page = e.saved.page) &&
    decide (e.now.annotations = e.saved.annotations) &&
    decide (e.now.styles.map styleKey = e.saved.styles.map styleKey) &&
    decide (e.now.tracking = e.saved.tracking) && decide (e.now.nextId = e.saved.nextId) &&
    decide (e.now.revisions = e.saved.revisions))

-- A boundary inside replaced text follows the replacement. Markers fully
-- deleted by an edit are removed; insertion at a bookmark shifts it right.
def moveBoundary (p a b n : Nat) : Nat :=
  if p < a then p else if p ≥ b then a + n + (p - b) else a

def moveAnnotations (marks : Array Annotation) (a b n : Nat) : Array Annotation :=
  marks.filterMap fun m =>
    if a < b && a ≤ m.first && (if m.first == m.last then m.first < b else m.last ≤ b) then none
    else some { m with first := (if m.kind == "table" && a == b && m.first == a then m.first else moveBoundary m.first a b n), last := max (moveBoundary m.first a b n) (if a == b && m.first < m.last && m.last == a then m.last else moveBoundary m.last a b n) }


def checkRange (doc : Document) (a b : Nat) : Except String Unit := do
  unless a ≤ b && b ≤ doc.size do throw "Selection is outside the document."

def State.select (e : State) (a b : Nat) : Except String State := do
  checkRange e.now.doc a b
  -- A cursor inside a line continues the formatting of the character before it, as other
  -- word processors do; at the start of a line, and for a selection, the first character counts.
  let style := if a == b && 0 < a && a ≤ e.now.doc.size && (e.now.doc.getD (a - 1) default).char != '\n'
    then (e.now.doc.getD (a - 1) default).style
    else if a < e.now.doc.size then (e.now.doc.getD (a) default).style
    else if a > 0 then (e.now.doc.getD (a - 1) default).style else e.now.typing
  return { e with now := { e.now with first := a, last := b, typing := style } }

def State.commit (e : State) (s : Snapshot) : State :=
  if s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now then { e with now := s }
  else { e with now := s, history := { past := (e.now :: e.history.past).take 100, future := [] } }

def normalizeNewlines (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"

-- Paragraph properties are carried on glyphs but are uniform within each paragraph.
def copyParagraph (target source : Style) : Style :=
  { target with
    alignment := source.alignment, indent := source.indent
    firstIndent := source.firstIndent, rightIndent := source.rightIndent
    lineSpacing := source.lineSpacing, lineMultiple := source.lineMultiple
    spaceBefore := source.spaceBefore, spaceAfter := source.spaceAfter, list := source.list }

/-- A glyph given the paragraph settings of `paragraph`. The result is always
`{ g with style := copyParagraph g.style paragraph }`; when the glyph already
has those settings it is returned as it is, so that nothing new is built.
This matters for speed: it runs for every character on every edit. -/
def paragraphGlyph (g : Glyph) (paragraph : Style) : Glyph :=
  if g.style.alignment == paragraph.alignment && g.style.indent == paragraph.indent &&
      g.style.firstIndent == paragraph.firstIndent && g.style.rightIndent == paragraph.rightIndent &&
      g.style.lineSpacing == paragraph.lineSpacing && g.style.lineMultiple == paragraph.lineMultiple &&
      g.style.spaceBefore == paragraph.spaceBefore && g.style.spaceAfter == paragraph.spaceAfter &&
      g.style.list == paragraph.list then g
  else { g with style := copyParagraph g.style paragraph }

/-- One step of `normalizeParagraphs`: the result so far, whether the next
glyph begins a paragraph, and the current paragraph's settings. -/
def normalizeStep (acc : Document × Bool × Style) (g : Glyph) : Document × Bool × Style :=
  let paragraph := if acc.2.1 then g.style else acc.2.2
  (acc.1.push (paragraphGlyph g paragraph), g.char == '\n', paragraph)

/-- Give every glyph the paragraph settings of the first glyph of its paragraph. -/
def normalizeParagraphs (doc : Document) : Document :=
  (doc.foldl normalizeStep (#[], true, {})).1

/-- A character the document may contain: anything except the control
characters below 32, other than newline, tab and page break. -/
def allowedChar (c : Char) : Bool := !(c.toNat < 32 && c != '\n' && c != '\t' && c.toNat != 12)

def checkText (s : String) : Except String Unit := do
  if s.toList.any (fun c => c.toNat < 32 && c != '\n' && c != '\t' && c.toNat != 12) then
    throw "Control characters other than tabs, newlines and page breaks are not supported."

/-- Undo the note that `Snapshot.splice` makes on a tracked deletion when the
tracked change numbered `id` deletes across it: put the point back `offset`
characters after `a`, the place where the removed text (of length `n`) has
just been restored, and drop the note. -/
def Revision.unpark (r : Revision) (id a n : Nat) : Revision :=
  match r.parked.find? (·.1 == id) with
  | some p => { r with first := a + min p.2 n, last := a + min p.2 n, parked := r.parked.filter (·.1 != id) }
  | none => r

/-- Replace the range `a`..`b` of a snapshot by `added`: the new text, the
cursor after it, attached items and tracked changes moved to follow their
text, and, when Track Changes is on, a record of what was replaced. The
checks are in `State.replaceRich`. -/
def Snapshot.splice (s : Snapshot) (a b : Nat) (added : Document) : Snapshot :=
  let doc := normalizeParagraphs (s.doc.extract 0 a ++ added ++ s.doc.extract b s.doc.size)
  let caret := a + added.size
  let record := s.tracking && (a != b || !added.isEmpty)
  -- A tracked deletion already in the removed range is a point. It moves to
  -- the start of the edit like any other position; when the edit is itself
  -- tracked, the point also notes where it stood, so that rejecting the edit
  -- can put it back.
  let moved := s.revisions.map fun r => { r with
    first := moveBoundary r.first a b added.size, last := if a == b && r.first < r.last && r.last == a then r.last else moveBoundary r.last a b added.size
    parked := if record && r.first == r.last && a ≤ r.first && r.first < b then r.parked.push (s.nextId, r.first - a) else r.parked }
  { s with
    doc, first := caret, last := caret
    typing := if added.isEmpty then s.typing else (doc.getD (caret - 1) default).style
    annotations := moveAnnotations s.annotations a b added.size
    revisions := if record then moved.push { id := s.nextId, first := a, last := a + added.size, before := s.doc.extract a b } else moved
    nextId := s.nextId + (if record then 1 else 0) }

def State.replaceRich (e : State) (a b : Nat) (added : Document) : Except String State := do
  checkRange e.now.doc a b
  if e.now.doc.size - (b - a) + added.size > maxCharacters then
    throw "Documents are limited to 10 million Unicode characters."
  if e.now.tracking && e.now.annotations.any (fun m => a < m.last && b > m.first) then
    throw "Tracked edits cannot overlap document annotations. Disable tracking for this structural edit."
  -- An edit may not overlap text that a tracked change inserted or
  -- reformatted. A tracked deletion is a point in the text and is never in
  -- the way: an edit may start at it, end at it or run across it.
  if e.now.revisions.any (fun r => (r.first < r.last && a < r.last && b > r.first) || (a == b && r.first < a && a < r.last)) then
    throw "Accept or reject the overlapping tracked change before editing here."
  unless added.all (fun g => allowedChar g.char) do
    throw "Control characters other than tabs, newlines and page breaks are not supported."
  return e.commit (e.now.splice a b added)

/-- The position where the line containing position `i` starts. -/
def lineStart (doc : Document) : Nat → Nat
  | 0 => 0
  | i + 1 => if (doc.getD (i) default).char != '\n' then lineStart doc i else i + 1

/-- Scan forward from `i`, at most `fuel` steps, to the next newline or the end. -/
def lineEndFrom (doc : Document) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if i < doc.size && (doc.getD (i) default).char != '\n' then lineEndFrom doc fuel (i + 1) else i

/-- The position of the newline that ends the line containing `i`, or the end of the document. -/
def lineEnd (doc : Document) (i : Nat) : Nat := lineEndFrom doc (doc.size - i) i

/-- The end of the run of digits starting at `i`, reading at most `fuel` of
them and never past position 9. -/
def digitRun (line : Document) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if i < line.size && (line.getD (i) default).char.isDigit && i < 9 then digitRun line fuel (i + 1) else i

def listPrefixLength (line : Document) : Nat := Id.run do
  if line.size ≥ 2 && (line.getD (0) default).char == '•' && ((line.getD (1) default).char == '\t' || (line.getD (1) default).char == ' ') then return 2
  let i := digitRun line 9 0
  if i > 0 && i + 1 < line.size && (line.getD (i) default).char == '.' && ((line.getD (i + 1) default).char == '\t' || (line.getD (i + 1) default).char == ' ') then
    return i + 2
  return 0


def State.replace (e : State) (a b : Nat) (input : String) : Except String State := do
  checkRange e.now.doc a b
  let s := normalizeNewlines input
  checkText s
  -- Return at the end of an explicitly formatted basic list continues its marker.
  if s == "\n" && a == b && (a == e.now.doc.size || (e.now.doc.getD (a) default).char == '\n') then
    let start := lineStart e.now.doc a
    let line := e.now.doc.extract start a
    let markerSize := listPrefixLength line
    if markerSize > 0 && (line.getD (0) default).style.indent == 720 && (line.getD (0) default).style.firstIndent == -360 then
      if line.size == markerSize then
        unless e.now.annotations.isEmpty && e.now.revisions.isEmpty && !e.now.tracking do
          throw "Remove annotations or resolve tracking before ending this list."
        let typing := { e.now.typing with indent := 0, firstIndent := 0 }
        let mut doc := e.now.doc.extract 0 start ++ e.now.doc.extract a e.now.doc.size
        if start < doc.size then
          let g := (doc.getD (start) default)
          doc := doc.set! start { g with style := copyParagraph g.style typing }
        return e.commit { e.now with doc := normalizeParagraphs doc, first := start, last := start, typing }
      let marker := if (line.getD (0) default).char == '•' then "•\t" else
        let digits := plainText (line.extract 0 (markerSize - 2))
        toString (digits.toNat?.getD 0 + 1) ++ ".\t"
      return ← e.replaceRich a b (textDocument ("\n" ++ marker) e.now.typing)
  e.replaceRich a b (textDocument s e.now.typing)

def styleValue (s : Style) (kind : String) : Bool :=
  if kind == "bold" then s.bold else if kind == "italic" then s.italic
  else if kind == "strike" then s.strike else s.underline

def setStyle (s : Style) (kind : String) (value : Bool) : Style :=
  if kind == "bold" then { s with bold := value }
  else if kind == "italic" then { s with italic := value }
  else if kind == "strike" then { s with strike := value }
  else { s with underline := value }

def State.format (e : State) (kind : String) : Except String State := do
  unless ["bold", "italic", "underline", "strike"].contains kind do throw "Unknown formatting command."
  let s := e.now
  checkRange s.doc s.first s.last
  if s.first == s.last then
    return { e with now := { s with typing := setStyle s.typing kind (!styleValue s.typing kind) } }
  let range := s.doc.extract s.first s.last
  let value := !range.all (fun g => styleValue g.style kind)
  let middle := range.map fun g => { g with style := setStyle g.style kind value }
  return e.commit { s with
    doc := s.doc.extract 0 s.first ++ middle ++ s.doc.extract s.last s.doc.size
    typing := setStyle s.typing kind value }

/-- One point bigger or smaller, kept between 1 and 200 points. Sizes are in
half points. -/
def stepSize (s : Style) (bigger : Bool) : Style :=
  { s with size := if bigger then min 400 (s.size + 2) else max 2 (s.size - 2) }

/-- Bigger or Smaller: every selected character grows or shrinks by one
point, so text of mixed sizes keeps its proportions. With no selection, the
size for the next typed text changes. -/
def State.resize (e : State) (bigger : Bool) : Except String State := do
  let s := e.now
  checkRange s.doc s.first s.last
  if s.first == s.last then
    return { e with now := { s with typing := stepSize s.typing bigger } }
  let middle := (s.doc.extract s.first s.last).map fun g => { g with style := stepSize g.style bigger }
  return e.commit { s with
    doc := s.doc.extract 0 s.first ++ middle ++ s.doc.extract s.last s.doc.size
    typing := stepSize s.typing bigger }

-- Optional fields in a JSON patch must have the declared type, if present.
def fieldOr [Lean.FromJson α] (j : Lean.Json) (key : String) (fallback : α) : Except String α := do
  match j.getObjVal? key with
  | .error _ => return fallback
  | .ok value => Lean.fromJson? value

def validColor (s : String) : Bool :=
  s == "auto" || (s.length == 7 && s.startsWith "#" &&
    (s.toList.drop 1).all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')))

def inlinePatch (style : Style) (patch : Lean.Json) : Except String Style := do
  let font := (← fieldOr patch "font" style.font).trimAscii.toString
  let size ← fieldOr patch "size" style.size
  let color := (← fieldOr patch "color" style.color).toLower
  let hasColor := match patch.getObjVal? "color" with | .ok _ => true | .error _ => false
  let colorSpace ← fieldOr patch "colorSpace" (if hasColor then "srgb" else style.colorSpace)
  let bold ← fieldOr patch "bold" style.bold
  let italic ← fieldOr patch "italic" style.italic
  let underline ← fieldOr patch "underline" style.underline
  let strike ← fieldOr patch "strike" style.strike
  let position ← fieldOr patch "position" style.position
  let highlight ← fieldOr patch "highlight" style.highlight
  unless ["srgb", "generic"].contains colorSpace do throw "Color space must be srgb or generic."
  if font.isEmpty || font.length > 128 || font.toList.any (fun c => c.toNat < 32) then
    throw "Font family must contain 1 to 128 characters and no control characters."
  unless size ≥ 2 && size ≤ 400 do throw "Font size must be between 1 and 200 points."
  unless validColor color do throw "Text color must be auto or an RGB value such as #336699."
  unless position ≤ 2 && highlight ≤ 7 do
    throw "Position must be 0, 1 (superscript) or 2 (subscript); highlight a number from 0 (none) to 7."
  return { style with font := font, size := size, color := color,
                      colorSpace := (if color == "auto" then "srgb" else colorSpace),
                      bold := bold, italic := italic, underline := underline,
                      strike := strike, position := position, highlight := highlight }

def State.setInline (e : State) (patch : Lean.Json) : Except String State := do
  checkRange e.now.doc e.now.first e.now.last
  let typing ← inlinePatch e.now.typing patch
  let middle ← (e.now.doc.extract e.now.first e.now.last).mapM fun g => do
    return { g with style := ← inlinePatch g.style patch }
  return e.commit { e.now with
    doc := e.now.doc.extract 0 e.now.first ++ middle ++ e.now.doc.extract e.now.last e.now.doc.size, typing }

def paragraphPatch (style : Style) (patch : Lean.Json) : Except String Style := do
  let alignment ← fieldOr patch "alignment" style.alignment
  let indent ← fieldOr patch "indent" style.indent
  let firstIndent ← fieldOr patch "firstIndent" style.firstIndent
  let rightIndent ← fieldOr patch "rightIndent" style.rightIndent
  let lineSpacing ← fieldOr patch "lineSpacing" style.lineSpacing
  let lineMultiple ← fieldOr patch "lineMultiple" style.lineMultiple
  let lineMultiple := if lineSpacing == 0 then true else lineMultiple
  let lineSpacing := if lineSpacing == 0 then 240 else lineSpacing
  let spaceBefore ← fieldOr patch "spaceBefore" style.spaceBefore
  let spaceAfter ← fieldOr patch "spaceAfter" style.spaceAfter
  unless ["left", "center", "right", "justify"].contains alignment do throw "Unknown paragraph alignment."
  unless indent ≥ 0 && indent ≤ 14400 && firstIndent ≥ -14400 && firstIndent ≤ 14400 &&
      indent + firstIndent ≥ 0 && rightIndent ≤ 14400 do
    throw "Paragraph indentation must fit between 0 and 720 points."
  unless lineSpacing ≤ 28800 && spaceBefore ≤ 14400 && spaceAfter ≤ 14400 do
    throw "Paragraph spacing is outside the supported range."
  return { style with alignment, indent, firstIndent, rightIndent, lineSpacing, lineMultiple, spaceBefore, spaceAfter }

def paragraphRange (doc : Document) (a b : Nat) : Nat × Nat :=
  (lineStart doc a, min (lineEnd doc (if b > a then b - 1 else b) + 1) doc.size)

def State.setParagraph (e : State) (patch : Lean.Json) : Except String State := do
  checkRange e.now.doc e.now.first e.now.last
  let (a,b) := paragraphRange e.now.doc e.now.first e.now.last
  let typing ← paragraphPatch e.now.typing patch
  let middle ← (e.now.doc.extract a b).mapM fun g => do
    return { g with style := ← paragraphPatch g.style patch }
  return e.commit { e.now with
    doc := normalizeParagraphs (e.now.doc.extract 0 a ++ middle ++ e.now.doc.extract b e.now.doc.size), typing }


/-- One line of a list: its marker, its text without any old marker, and its
line break if it has one. `start`..`stop` is the line within `slice`. -/
def listLine (slice : Document) (kind : String) (typing : Style) (start stop number : Nat) : Document :=
  let line := slice.extract start stop
  let body := line.extract (listPrefixLength line) line.size
  let original := if line.isEmpty then typing else (line.getD (0) default).style
  let style := { original with
    indent := if kind == "none" then 0 else 720
    firstIndent := if kind == "none" then 0 else -360 }
  let prefixText := if kind == "bullet" then "•\t" else if kind == "number" then toString number ++ ".\t" else ""
  let text := textDocument prefixText style ++ body.map (fun g => { g with style := copyParagraph g.style style })
  if stop < slice.size then text.push ⟨'\n', style⟩ else text

/-- Rebuild the lines of `slice` from position `i` on, numbering from `number`. -/
def listLines (slice : Document) (kind : String) (typing : Style) : Nat → Nat → Nat → Document → Document
  | 0, _, _, changed => changed
  | fuel + 1, i, number, changed =>
    let stop := lineEnd slice i
    let changed := changed ++ listLine slice kind typing i stop number
    if stop + 1 ≥ slice.size then changed else listLines slice kind typing fuel (stop + 1) (number + 1) changed

def State.makeList (e : State) (kind : String) : Except String State := do
  unless e.now.annotations.isEmpty && e.now.revisions.isEmpty && !e.now.tracking do
    throw "List conversion requires no annotations or tracked changes. Use ordinary paragraph formatting here."
  unless ["bullet", "number", "none"].contains kind do throw "Unknown list type."
  let (a,b) := paragraphRange e.now.doc e.now.first e.now.last
  let slice := e.now.doc.extract a b
  let changed := listLines slice kind e.now.typing (slice.size + 1) 0 1 #[]
  if e.now.doc.size - (b-a) + changed.size > maxCharacters then throw "List exceeds the document size limit."
  let doc := normalizeParagraphs (e.now.doc.extract 0 a ++ changed ++ e.now.doc.extract b e.now.doc.size)
  let typing := if changed.isEmpty then { e.now.typing with indent := 0, firstIndent := 0 } else (changed.getD (0) default).style
  if e.now.first == e.now.last then
    let oldPrefix := listPrefixLength slice
    let newPrefix := if kind == "bullet" then 2 else if kind == "number" then 3 else 0
    let caret := a + min changed.size (newPrefix + (e.now.first - a - oldPrefix))
    return e.commit { e.now with doc, first := caret, last := caret, typing := copyParagraph e.now.typing typing }
  return e.commit { e.now with doc, first := a, last := a + changed.size, typing }

/-! ### Automatic lists

A paragraph's `list` setting says whether it is a list item, of which kind and
at which level. The bullet or number in front of it is not stored anywhere:
`listMarkers` works it out from the settings whenever the document is shown.
So adding, removing or moving items renumbers the list without touching the
text. -/

/-- The level of a list setting: 1 to 9, or 0 for a paragraph that is no list item. -/
def listLevel (list : Nat) : Nat := (list + 1) / 2

/-- Whether a list setting is a numbered item (otherwise a bullet, or no list). -/
def listNumbered (list : Nat) : Bool := list != 0 && list % 2 == 0

/-- A paragraph's list setting after a list command. "bullet" and "number"
make it that kind of item at its present level (level 1 if it was no item);
"deeper" and "shallower" move an item one level and leave other paragraphs
alone; anything else ("none") makes it an ordinary paragraph. -/
def listValue (old : Nat) (kind : String) : Nat :=
  let level := max 1 (listLevel old)
  if kind == "bullet" then 2 * level - 1
  else if kind == "number" then 2 * level
  else if kind == "deeper" then (if old == 0 || old + 2 > 18 then old else old + 2)
  else if kind == "shallower" then (if old > 2 then old - 2 else old)
  else 0

/-- A paragraph's formatting after a list command: the new list setting, and
the indent that goes with its level (18 points for each level, plus 18 for
the bullet or number). A paragraph that is not and does not become a list
item is unchanged. -/
def listStyle (st : Style) (kind : String) : Style :=
  let list := listValue st.list kind
  if list == 0 && st.list == 0 then st
  else { st with list := list, indent := (if list == 0 then 0 else ((360 * (listLevel list + 1) : Nat) : Int)), firstIndent := 0 }

/-- Make the paragraphs of the selection bulleted or numbered items, move
them a level deeper or shallower, or make them ordinary paragraphs again.
Only paragraph settings change; the text does not. -/
def State.setList (e : State) (kind : String) : Except String State := do
  unless ["bullet", "number", "none", "deeper", "shallower"].contains kind do throw "Unknown list command."
  checkRange e.now.doc e.now.first e.now.last
  let (a, b) := paragraphRange e.now.doc e.now.first e.now.last
  let middle ← (e.now.doc.extract a b).mapM fun g =>
    (pure { g with style := listStyle g.style kind } : Except String Glyph)
  return e.commit { e.now with
    doc := normalizeParagraphs (e.now.doc.extract 0 a ++ middle ++ e.now.doc.extract b e.now.doc.size),
    typing := listStyle e.now.typing kind }

/-- The bullet for a level: three shapes in turn. -/
def bulletFor (level : Nat) : String :=
  if level % 3 == 1 then "•" else if level % 3 == 2 then "◦" else "▪"

/-- `n` written with letters: a, b, …, z, aa, ab, … -/
def lettersFor : Nat → Nat → String
  | 0, _ => ""
  | fuel + 1, n =>
    if n == 0 then "" else lettersFor fuel ((n - 1) / 26) ++ String.singleton (Char.ofNat (97 + (n - 1) % 26))

/-- `n` in small Roman numerals. -/
def romanFor (n : Nat) : String :=
  let table : List (Nat × String) := [(1000, "m"), (900, "cm"), (500, "d"), (400, "cd"), (100, "c"), (90, "xc"),
    (50, "l"), (40, "xl"), (10, "x"), (9, "ix"), (5, "v"), (4, "iv"), (1, "i")]
  (table.foldl (fun (acc : String × Nat) (entry : Nat × String) =>
    (acc.1 ++ String.join (List.replicate (acc.2 / entry.1) entry.2), acc.2 % entry.1)) ("", n)).1

/-- The number for item `n` at a level: 1. 2. 3. at level 1, a. b. c. at
level 2, i. ii. iii. at level 3, and so on in turn. -/
def numberFor (level n : Nat) : String :=
  (if level % 3 == 1 then toString n else if level % 3 == 2 then lettersFor 8 n else romanFor n) ++ "."

/-- One paragraph of the marker count. `scan` holds how many numbered items
each level has had so far, and the markers found. An ordinary paragraph ends
every list; an item starts the deeper levels afresh. -/
def markerStep (scan : Array Nat × Array (Nat × String)) (position list : Nat) : Array Nat × Array (Nat × String) :=
  let level := listLevel list
  if list == 0 then (Array.replicate 10 0, scan.2)
  else
    let counts := scan.1.mapIdx fun k c => if k > level then 0 else c
    if listNumbered list then
      let n := counts.getD level 0 + 1
      (counts.set! level n, scan.2.push (position, numberFor level n))
    else (counts.set! level 0, scan.2.push (position, bulletFor level))

/-- The bullet or number of every list item: where its paragraph starts, and
the text to show in front of it. A last, still empty paragraph holds no
character to carry a setting: it has a marker only while the cursor is in
it, taken from the formatting that typing would use there.

A numbered list goes on counting across one ordinary paragraph that has
text in it: making the middle item of a list an ordinary paragraph leaves
the items after it numbered as before. Two ordinary paragraphs in a row, or
an empty one, end the list, and the next numbered item starts at 1.

The scan carries the counts as `markerStep` keeps them, the counts set aside
at an ordinary paragraph (`kept`), and how many ordinary paragraphs have
come since the last item (`gap`; 2 also stands for "more, or an empty one"). -/
def listMarkers (s : Snapshot) : Array (Nat × String) :=
  let step (state : (Array Nat × Array (Nat × String)) × Array Nat × Nat) (position list : Nat) (empty : Bool) :
      (Array Nat × Array (Nat × String)) × Array Nat × Nat :=
    let (scan, kept, gap) := state
    if list == 0 then
      if gap == 0 && !empty then (markerStep scan position 0, scan.1, 1)
      else (markerStep scan position 0, Array.replicate 10 0, 2)
    else
      let resumed := if gap == 1 && listNumbered list then (kept, scan.2) else scan
      (markerStep resumed position list, Array.replicate 10 0, 0)
  let start : (Array Nat × Array (Nat × String)) × Array Nat × Nat :=
    ((Array.replicate 10 0, #[]), Array.replicate 10 0, 2)
  let state := (List.range s.doc.size).foldl (fun state i =>
    if i == 0 || (s.doc.getD (i - 1) default).char == '\n' then
      step state i (s.doc.getD i default).style.list ((s.doc.getD i default).char == '\n')
    else state) start
  let last := s.doc.getD (s.doc.size - 1) default
  let state := if s.doc.size == 0 then step state 0 s.typing.list true
    else if last.char == '\n' && s.first == s.doc.size then step state s.doc.size s.typing.list true
    else state
  state.1.2

-- One-to-one Unicode lowercase mappings from Unicode 13.0.0.
-- Multi-character case folds and locale-dependent casing are intentionally excluded.
private def lowercaseRanges : Array (Nat × Nat × Nat × Int) := #[
  (65, 90, 1, 32),
  (192, 214, 1, 32),
  (216, 222, 1, 32),
  (256, 302, 2, 1),
  (306, 310, 2, 1),
  (313, 327, 2, 1),
  (330, 374, 2, 1),
  (376, 376, 1, -121),
  (377, 381, 2, 1),
  (385, 385, 1, 210),
  (386, 388, 2, 1),
  (390, 390, 1, 206),
  (391, 391, 1, 1),
  (393, 394, 1, 205),
  (395, 395, 1, 1),
  (398, 398, 1, 79),
  (399, 399, 1, 202),
  (400, 400, 1, 203),
  (401, 401, 1, 1),
  (403, 403, 1, 205),
  (404, 404, 1, 207),
  (406, 406, 1, 211),
  (407, 407, 1, 209),
  (408, 408, 1, 1),
  (412, 412, 1, 211),
  (413, 413, 1, 213),
  (415, 415, 1, 214),
  (416, 420, 2, 1),
  (422, 422, 1, 218),
  (423, 423, 1, 1),
  (425, 425, 1, 218),
  (428, 428, 1, 1),
  (430, 430, 1, 218),
  (431, 431, 1, 1),
  (433, 434, 1, 217),
  (435, 437, 2, 1),
  (439, 439, 1, 219),
  (440, 440, 1, 1),
  (444, 444, 1, 1),
  (452, 452, 1, 2),
  (453, 453, 1, 1),
  (455, 455, 1, 2),
  (456, 456, 1, 1),
  (458, 458, 1, 2),
  (459, 475, 2, 1),
  (478, 494, 2, 1),
  (497, 497, 1, 2),
  (498, 500, 2, 1),
  (502, 502, 1, -97),
  (503, 503, 1, -56),
  (504, 542, 2, 1),
  (544, 544, 1, -130),
  (546, 562, 2, 1),
  (570, 570, 1, 10795),
  (571, 571, 1, 1),
  (573, 573, 1, -163),
  (574, 574, 1, 10792),
  (577, 577, 1, 1),
  (579, 579, 1, -195),
  (580, 580, 1, 69),
  (581, 581, 1, 71),
  (582, 590, 2, 1),
  (880, 882, 2, 1),
  (886, 886, 1, 1),
  (895, 895, 1, 116),
  (902, 902, 1, 38),
  (904, 906, 1, 37),
  (908, 908, 1, 64),
  (910, 911, 1, 63),
  (913, 929, 1, 32),
  (931, 939, 1, 32),
  (975, 975, 1, 8),
  (984, 1006, 2, 1),
  (1012, 1012, 1, -60),
  (1015, 1015, 1, 1),
  (1017, 1017, 1, -7),
  (1018, 1018, 1, 1),
  (1021, 1023, 1, -130),
  (1024, 1039, 1, 80),
  (1040, 1071, 1, 32),
  (1120, 1152, 2, 1),
  (1162, 1214, 2, 1),
  (1216, 1216, 1, 15),
  (1217, 1229, 2, 1),
  (1232, 1326, 2, 1),
  (1329, 1366, 1, 48),
  (4256, 4293, 1, 7264),
  (4295, 4295, 1, 7264),
  (4301, 4301, 1, 7264),
  (5024, 5103, 1, 38864),
  (5104, 5109, 1, 8),
  (7312, 7354, 1, -3008),
  (7357, 7359, 1, -3008),
  (7680, 7828, 2, 1),
  (7838, 7838, 1, -7615),
  (7840, 7934, 2, 1),
  (7944, 7951, 1, -8),
  (7960, 7965, 1, -8),
  (7976, 7983, 1, -8),
  (7992, 7999, 1, -8),
  (8008, 8013, 1, -8),
  (8025, 8031, 2, -8),
  (8040, 8047, 1, -8),
  (8072, 8079, 1, -8),
  (8088, 8095, 1, -8),
  (8104, 8111, 1, -8),
  (8120, 8121, 1, -8),
  (8122, 8123, 1, -74),
  (8124, 8124, 1, -9),
  (8136, 8139, 1, -86),
  (8140, 8140, 1, -9),
  (8152, 8153, 1, -8),
  (8154, 8155, 1, -100),
  (8168, 8169, 1, -8),
  (8170, 8171, 1, -112),
  (8172, 8172, 1, -7),
  (8184, 8185, 1, -128),
  (8186, 8187, 1, -126),
  (8188, 8188, 1, -9),
  (8486, 8486, 1, -7517),
  (8490, 8490, 1, -8383),
  (8491, 8491, 1, -8262),
  (8498, 8498, 1, 28),
  (8544, 8559, 1, 16),
  (8579, 8579, 1, 1),
  (9398, 9423, 1, 26),
  (11264, 11310, 1, 48),
  (11360, 11360, 1, 1),
  (11362, 11362, 1, -10743),
  (11363, 11363, 1, -3814),
  (11364, 11364, 1, -10727),
  (11367, 11371, 2, 1),
  (11373, 11373, 1, -10780),
  (11374, 11374, 1, -10749),
  (11375, 11375, 1, -10783),
  (11376, 11376, 1, -10782),
  (11378, 11378, 1, 1),
  (11381, 11381, 1, 1),
  (11390, 11391, 1, -10815),
  (11392, 11490, 2, 1),
  (11499, 11501, 2, 1),
  (11506, 11506, 1, 1),
  (42560, 42604, 2, 1),
  (42624, 42650, 2, 1),
  (42786, 42798, 2, 1),
  (42802, 42862, 2, 1),
  (42873, 42875, 2, 1),
  (42877, 42877, 1, -35332),
  (42878, 42886, 2, 1),
  (42891, 42891, 1, 1),
  (42893, 42893, 1, -42280),
  (42896, 42898, 2, 1),
  (42902, 42920, 2, 1),
  (42922, 42922, 1, -42308),
  (42923, 42923, 1, -42319),
  (42924, 42924, 1, -42315),
  (42925, 42925, 1, -42305),
  (42926, 42926, 1, -42308),
  (42928, 42928, 1, -42258),
  (42929, 42929, 1, -42282),
  (42930, 42930, 1, -42261),
  (42931, 42931, 1, 928),
  (42932, 42942, 2, 1),
  (42946, 42946, 1, 1),
  (42948, 42948, 1, -48),
  (42949, 42949, 1, -42307),
  (42950, 42950, 1, -35384),
  (42951, 42953, 2, 1),
  (42997, 42997, 1, 1),
  (65313, 65338, 1, 32),
  (66560, 66599, 1, 40),
  (66736, 66771, 1, 40),
  (68736, 68786, 1, 64),
  (71840, 71871, 1, 32),
  (93760, 93791, 1, 32),
  (125184, 125217, 1, 34)]

/-- Binary search of `lowercaseRanges` between `lo` and `hi`. Each step
halves the interval, so `fuel` steps are enough when `fuel` exceeds its length. -/
def lowerSearch (c : Char) : Nat → Nat → Nat → Char
  | 0, _, _ => c
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let (first, last, step, delta) := (lowercaseRanges.getD (mid) default)
      if c.toNat < first then lowerSearch c fuel lo mid
      else if c.toNat > last then lowerSearch c fuel (mid + 1) hi
      else if (c.toNat - first) % step == 0 then Char.ofNat (Int.ofNat c.toNat + delta).toNat
      else c
    else c

def unicodeLower (c : Char) : Char := lowerSearch c (lowercaseRanges.size + 1) 0 lowercaseRanges.size

/-- Do two characters count as the same in a search? -/
def sameChar (caseSensitive : Bool) (a b : Char) : Bool :=
  if caseSensitive then a == b else unicodeLower a == unicodeLower b

/-- Does `needle` occur in the document starting at position `i`? -/
def matchAt (doc : Document) (needle : Array Char) (i : Nat) (caseSensitive : Bool) : Bool :=
  !needle.isEmpty && i + needle.size ≤ doc.size &&
    (List.range needle.size).all fun k => sameChar caseSensitive (doc.getD (i + k) default).char (needle.getD (k) default)

/-- The fallback step of the search: shorten the partial match until its next
character is `c` or nothing is left. Each step shortens it, so `fuel` steps
are enough when `fuel` exceeds the length of the partial match. -/
def searchFallback (table : Array Nat) (needle : Array Char) (c : Char) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, matched =>
    if matched > 0 && c != (needle.getD (matched) default) then searchFallback table needle c fuel (table.getD (matched - 1) default) else matched

/-- One step of the search: having matched `matched` characters of `needle`,
read `c` and give the number matched now. -/
def searchAdvance (table : Array Nat) (needle : Array Char) (c : Char) (matched : Nat) : Nat :=
  let m := searchFallback table needle c (matched + 1) matched
  if c == (needle.getD (m) default) then m + 1 else m

/-- Fill in the fallback table from position `i` on. `fuel` counts the positions left. -/
def searchTable (needle : Array Char) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, table => table
  | fuel + 1, i, matched, table =>
    let m := searchAdvance table needle (needle.getD (i) default) matched
    searchTable needle fuel (i + 1) m (table.set! i m)

/-- Scan the document from position `i` on. `fuel` counts the characters left. -/
def searchScan (doc : Document) (needle : Array Char) (caseSensitive : Bool) (table : Array Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, found => found
  | fuel + 1, i, matched, found =>
    let c := if caseSensitive then (doc.getD (i) default).char else unicodeLower (doc.getD (i) default).char
    let m := searchAdvance table needle c matched
    if m == needle.size then searchScan doc needle caseSensitive table fuel (i + 1) 0 (found.push (i + 1 - needle.size))
    else searchScan doc needle caseSensitive table fuel (i + 1) m found

-- KMP search keeps long repeated-prefix queries linear in document plus query size.
-- `needle` has already been lower-cased when the search ignores case.
def searchPositions (doc : Document) (needle : Array Char) (caseSensitive : Bool) : Array Nat :=
  let table := searchTable needle (needle.size - 1) 1 0 (Array.replicate needle.size 0)
  searchScan doc needle caseSensitive table doc.size 0 0 #[]

/-- Keep a reported position only if the text really occurs there and it
does not overlap the previous one kept. `acc.2` is where that one ended. -/
def keepReal (doc : Document) (needle : Array Char) (caseSensitive : Bool)
    (acc : Array Nat × Nat) (p : Nat) : Array Nat × Nat :=
  if p ≥ acc.2 && matchAt doc needle p caseSensitive then (acc.1.push p, p + needle.size) else acc

/-- Where the search text occurs, scanning from the start and skipping
occurrences that overlap one already reported. The fast search proposes
positions; `keepReal` confirms each one. -/
def findMatches (doc : Document) (query : String) (caseSensitive : Bool) : Except String (Array Nat) := do
  let needle := (normalizeNewlines query).toList.toArray
  if needle.isEmpty then throw "Enter text to find."
  let proposed := searchPositions doc (needle.map fun c => if caseSensitive then c else unicodeLower c) caseSensitive
  return (proposed.foldl (keepReal doc needle caseSensitive) (#[], 0)).1

/-- Which match Find selects: the first at or after the selection, or when
searching backwards the last before it, wrapping around if there is none. -/
def chooseMatch (found : Array Nat) (first last : Nat) (backwards : Bool) : Nat := Id.run do
  let mut chosen := if backwards then (found.getD (found.size - 1) default) else (found.getD (0) default)
  if backwards then
    for i in found do
      if i < first then chosen := i
  else
    for i in found do
      if i ≥ last then
        chosen := i
        break
  return chosen

def State.findText (e : State) (query : String) (caseSensitive backwards : Bool) : Except String (State × Bool × Nat) := do
  let found ← findMatches e.now.doc query caseSensitive
  if found.isEmpty then return (e, false, 0)
  let chosen := chooseMatch found e.now.first e.now.last backwards
  let selected ← e.select chosen (chosen + (normalizeNewlines query).length)
  return (selected, true, found.size)

def State.replaceMatch (e : State) (query replacement : String) (caseSensitive : Bool) : Except String (State × Nat) := do
  let needle := (normalizeNewlines query).toList.toArray
  if needle.isEmpty then throw "Enter text to find."
  unless e.now.last - e.now.first == needle.size && matchAt e.now.doc needle e.now.first caseSensitive do
    return (e, 0)
  let next ← e.replace e.now.first e.now.last replacement
  return (next, 1)

/-- Replace each listed occurrence, last first, giving each replacement the
formatting the original document had at that position. -/
def replaceEach (original : Document) (replacement : String) (querySize : Nat) :
    List Nat → State → Except String State
  | [], s => pure s
  | start :: rest, s => do
    let s ← s.replaceRich start (start + querySize) (textDocument replacement (original.getD (start) default).style)
    replaceEach original replacement querySize rest s

/-- Replace the occurrences found, put the cursor after the last one, and
record the whole operation as a single Undo step. -/
def State.replaceFound (e : State) (found : Array Nat) (replacement : String) (querySize : Nat) : Except String State := do
  let next ← replaceEach e.now.doc replacement querySize found.toList.reverse e
  let caret := (found.getD (found.size - 1) default) + replacement.length + (found.size - 1) * replacement.length - (found.size - 1) * querySize
  let selected ← next.select caret caret
  return e.commit selected.now

def State.replaceAll (e : State) (query replacement : String) (caseSensitive : Bool) : Except String (State × Nat) := do
  let found ← findMatches e.now.doc query caseSensitive
  if found.isEmpty then return (e, 0)
  let replacement := normalizeNewlines replacement
  checkText replacement
  let querySize := (normalizeNewlines query).length
  let finalSize := e.now.doc.size - found.size * querySize + found.size * replacement.length
  if finalSize > maxCharacters then throw "Replacement would exceed 10 million Unicode characters."
  return (← e.replaceFound found replacement querySize, found.size)

/-! ### Find with options: Whole Words and wildcards

The plain search above is unchanged. These functions serve Find when Whole
Words or Wildcards is switched on. A match is a pair: where it starts and
where it ends. -/

/-- One element of a search pattern: a given character, `?` (any one
character except a line break) or `*` (any run of characters within a line,
as short as possible). -/
inductive Pat where
  | lit (c : Char)
  | one
  | many
  deriving BEq, Repr, Inhabited

/-- Turn the search text into a pattern. Without wildcards every character
stands for itself. With wildcards `?` and `*` are special, and a backslash
makes the next character stand for itself. -/
def parsePattern (wildcards : Bool) : List Char → List Pat
  | [] => []
  | '\\' :: c :: rest => if wildcards then .lit c :: parsePattern wildcards rest
                         else .lit '\\' :: parsePattern wildcards (c :: rest)
  | c :: rest =>
    (if wildcards && c == '?' then .one else if wildcards && c == '*' then .many else .lit c)
      :: parsePattern wildcards rest

/-- The first position from `i` on, at most `fuel` characters further along
the same line, at which `next` succeeds; the result is what `next` gave. -/
def firstFrom (doc : Document) (next : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, i => next i
  | fuel + 1, i =>
    match next i with
    | some j => some j
    | none => if i < doc.size && (doc.getD i default).char != '\n' then firstFrom doc next fuel (i + 1) else none

/-- Where a match of the pattern that starts at `i` ends, if there is one. -/
def matchEnd (doc : Document) (caseSensitive : Bool) : List Pat → Nat → Option Nat
  | [], i => some i
  | .lit c :: rest, i =>
    if i < doc.size && sameChar caseSensitive (doc.getD i default).char c then matchEnd doc caseSensitive rest (i + 1) else none
  | .one :: rest, i =>
    if i < doc.size && (doc.getD i default).char != '\n' then matchEnd doc caseSensitive rest (i + 1) else none
  | .many :: rest, i => firstFrom doc (matchEnd doc caseSensitive rest) 1000 i

/-- Letters, digits, the underscore and every character outside ASCII count as parts of a word. -/
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 127

/-- `i`..`j` is a whole word: no word character directly before or after it. -/
def wholeWord (doc : Document) (i j : Nat) : Bool :=
  (i == 0 || !wordChar (doc.getD (i - 1) default).char) && (j ≥ doc.size || !wordChar (doc.getD j default).char)

/-- All matches from position `i` on, left to right, none overlapping
another and none empty. `fuel` counts the positions left to try. -/
def patternMatches (doc : Document) (caseSensitive wholeWords : Bool) (pat : List Pat) :
    Nat → Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, found => found
  | fuel + 1, i, found =>
    match matchEnd doc caseSensitive pat i with
    | some j =>
      if j > i && j ≤ doc.size && (!wholeWords || wholeWord doc i j)
      then patternMatches doc caseSensitive wholeWords pat fuel j (found.push (i, j))
      else patternMatches doc caseSensitive wholeWords pat fuel (i + 1) found
    | none => patternMatches doc caseSensitive wholeWords pat fuel (i + 1) found

def searchPattern (doc : Document) (query : String) (caseSensitive wholeWords wildcards : Bool) :
    Except String (Array (Nat × Nat)) := do
  let pat := parsePattern wildcards (normalizeNewlines query).toList
  if pat.isEmpty then throw "Enter text to find."
  if pat.length > 1000 then throw "The search text is limited to 1000 characters when options are on."
  if pat.all (· == .many) then throw "A wildcard search needs at least one character besides *."
  -- Each further * multiplies the time a search can take; with three it can take minutes (#28).
  if (pat.filter (· == .many)).length > 2 then throw "A wildcard search can use * at most twice."
  return patternMatches doc caseSensitive wholeWords pat doc.size 0 #[]

/-- Which match Find selects, as `chooseMatch` does for the plain search. -/
def choosePair (found : Array (Nat × Nat)) (first last : Nat) (backwards : Bool) : Nat × Nat := Id.run do
  let mut chosen := if backwards then (found.getD (found.size - 1) default) else (found.getD 0 default)
  if backwards then
    for m in found do
      if m.1 < first then chosen := m
  else
    for m in found do
      if m.1 ≥ last then
        chosen := m
        break
  return chosen

def State.findPattern (e : State) (query : String) (caseSensitive wholeWords wildcards backwards : Bool) :
    Except String (State × Bool × Nat) := do
  let found ← searchPattern e.now.doc query caseSensitive wholeWords wildcards
  if found.isEmpty then return (e, false, 0)
  let chosen := choosePair found e.now.first e.now.last backwards
  let selected ← e.select chosen.1 chosen.2
  return (selected, true, found.size)

/-- Replace the selection, if it is exactly one of the matches. -/
def State.replacePattern (e : State) (query replacement : String) (caseSensitive wholeWords wildcards : Bool) :
    Except String (State × Nat) := do
  let found ← searchPattern e.now.doc query caseSensitive wholeWords wildcards
  unless found.contains (e.now.first, e.now.last) do return (e, 0)
  let next ← e.replace e.now.first e.now.last replacement
  return (next, 1)

/-- Replace each listed range, last first, giving each replacement the
formatting the original document had where the range starts. -/
def replaceRanges (original : Document) (replacement : String) : List (Nat × Nat) → State → Except String State
  | [], s => pure s
  | m :: rest, s => do
    let s ← s.replaceRich m.1 m.2 (textDocument replacement (original.getD m.1 default).style)
    replaceRanges original replacement rest s

/-- Replace every match, put the cursor after the last one, and record the
whole operation as a single Undo step. -/
def State.replaceAllPattern (e : State) (query replacement : String) (caseSensitive wholeWords wildcards : Bool) :
    Except String (State × Nat) := do
  let found ← searchPattern e.now.doc query caseSensitive wholeWords wildcards
  if found.isEmpty then return (e, 0)
  let replacement := normalizeNewlines replacement
  checkText replacement
  let next ← replaceRanges e.now.doc replacement found.toList.reverse e
  -- The text after the last match is unchanged, so the cursor sits that far from the end.
  let caret := next.now.doc.size - (e.now.doc.size - (found.getD (found.size - 1) default).2)
  let selected ← next.select caret caret
  return (e.commit selected.now, found.size)

def State.undo (e : State) : State :=
  match e.history.past with
  | [] => e
  | s :: rest => { e with now := s, history := { past := rest, future := e.now :: e.history.future } }

def State.redo (e : State) : State :=
  match e.history.future with
  | [] => e
  | s :: rest => { e with now := s, history := { past := e.now :: e.history.past, future := rest } }

/-- Record that the file on disk now holds the current document. -/
def State.markSaved (e : State) : State :=
  { e with saved := {
      doc := e.now.doc, page := e.now.page, annotations := e.now.annotations, styles := e.now.styles,
      revisions := e.now.revisions, tracking := e.now.tracking, nextId := e.now.nextId } }

end LeanWrite
