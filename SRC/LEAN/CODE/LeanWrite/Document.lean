import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson.Basic

namespace LeanWrite

def maxCharacters : Nat := 100000

structure Style where
  bold : Bool := false
  italic : Bool := false
  underline : Bool := false
  font : String := "Helvetica"
  size : Nat := 24
  color : String := "auto"
  colorSpace : String := "srgb"
  alignment : String := "left"
  indent : Int := 0
  firstIndent : Int := 0
  rightIndent : Nat := 0
  lineSpacing : Nat := 240
  lineMultiple : Bool := true
  spaceBefore : Nat := 0
  spaceAfter : Nat := 0
  deriving BEq, Inhabited, Repr

instance : Lean.ToJson Style where
  toJson s := Lean.Json.mkObj [("bold", Lean.toJson s.bold),
    ("italic", Lean.toJson s.italic), ("underline", Lean.toJson s.underline),
    ("font", Lean.toJson s.font), ("size", Lean.toJson s.size), ("color", Lean.toJson s.color), ("colorSpace", Lean.toJson s.colorSpace),
    ("alignment", Lean.toJson s.alignment), ("indent", Lean.toJson s.indent),
    ("firstIndent", Lean.toJson s.firstIndent), ("rightIndent", Lean.toJson s.rightIndent),
    ("lineSpacing", Lean.toJson s.lineSpacing), ("lineMultiple", Lean.toJson s.lineMultiple),
    ("spaceBefore", Lean.toJson s.spaceBefore), ("spaceAfter", Lean.toJson s.spaceAfter)]

structure Glyph where
  char : Char
  style : Style := {}
  deriving BEq, Inhabited, Repr

abbrev Document := Array Glyph

def plainText (doc : Document) : String := String.ofList (doc.toList.map (·.char))

def textDocument (s : String) (style : Style := {}) : Document :=
  s.toList.toArray.map fun c => ⟨c, style⟩

structure PageSettings where
  width : Nat := 612
  height : Nat := 792
  left : Nat := 72
  right : Nat := 72
  top : Nat := 72
  bottom : Nat := 72
  header : String := ""
  footer : String := ""
  numbers : Bool := true
  deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

structure Annotation where
  id : Nat
  kind : String
  first : Nat
  last : Nat
  text : String := ""
  data : String := ""
  level : Nat := 1
  deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

structure NamedStyle where
  name : String
  paragraph : Bool := true
  patch : Lean.Json
  deriving BEq, Inhabited, Lean.ToJson, Lean.FromJson

instance : Repr NamedStyle where
  reprPrec s _ := repr s.name

-- Ranges use Unicode scalar indices. Stable IDs are never recycled by edits.
structure Revision where
  id : Nat
  first : Nat
  last : Nat
  before : Document
  deriving BEq, Inhabited, Repr

structure Snapshot where
  doc : Document := #[]
  first : Nat := 0
  last : Nat := 0
  typing : Style := {}
  page : PageSettings := {}
  annotations : Array Annotation := #[]
  styles : Array NamedStyle := #[]
  revisions : Array Revision := #[]
  tracking : Bool := false
  nextId : Nat := 1
  deriving BEq, Inhabited, Repr

structure Editor where
  now : Snapshot := {}
  saved : Document := #[]
  savedExtras : String := ""
  past : List Snapshot := []
  future : List Snapshot := []
  fontCatalog : Lean.Json := Lean.Json.mkObj []
  deriving Inhabited

-- The prefix reserves the empty string for an editor without a recorded snapshot.
def snapshotExtras (s : Snapshot) : String :=
  "v1:" ++ (Lean.Json.mkObj [("page", Lean.toJson s.page), ("annotations", Lean.toJson s.annotations),
    ("styles", Lean.toJson s.styles), ("tracking", Lean.toJson s.tracking),
    ("revisions", Lean.toJson (s.revisions.map fun r => (r.id, r.first, r.last, plainText r.before))) ]).compress

def Editor.dirty (e : Editor) : Bool := e.now.doc != e.saved ||
  snapshotExtras e.now != (if e.savedExtras.isEmpty then snapshotExtras {} else e.savedExtras)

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

def Editor.select (e : Editor) (a b : Nat) : Except String Editor := do
  checkRange e.now.doc a b
  let index := if a == b && a > 0 then a - 1 else a
  let style := if h : index < e.now.doc.size then e.now.doc[index].style else e.now.typing
  return { e with now := { e.now with first := a, last := b, typing := style } }

def Editor.commit (e : Editor) (s : Snapshot) : Editor :=
  if s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now then { e with now := s }
  else { e with now := s, past := (e.now :: e.past).take 100, future := [] }

def normalizeNewlines (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"

-- Paragraph properties are carried on glyphs but are uniform within each paragraph.
def copyParagraph (target source : Style) : Style :=
  { target with
    alignment := source.alignment, indent := source.indent
    firstIndent := source.firstIndent, rightIndent := source.rightIndent
    lineSpacing := source.lineSpacing, lineMultiple := source.lineMultiple
    spaceBefore := source.spaceBefore, spaceAfter := source.spaceAfter }

def normalizeParagraphs (doc : Document) : Document := Id.run do
  let mut result : Document := #[]
  let mut beginning := true
  let mut paragraph : Style := {}
  for g in doc do
    if beginning then paragraph := g.style
    result := result.push { g with style := copyParagraph g.style paragraph }
    beginning := g.char == '\n'
  return result

def checkText (s : String) : Except String Unit := do
  if s.toList.any (fun c => c.toNat < 32 && c != '\n' && c != '\t' && c.toNat != 12) then
    throw "Control characters other than tabs and newlines are not supported."

def Editor.replaceRich (e : Editor) (a b : Nat) (added : Document) : Except String Editor := do
  checkRange e.now.doc a b
  if e.now.doc.size - (b - a) + added.size > maxCharacters then
    throw "Documents are limited to 100,000 Unicode characters."
  if e.now.tracking && e.now.annotations.any (fun m => a < m.last && b > m.first) then
    throw "Tracked edits cannot overlap document annotations. Disable tracking for this structural edit."
  if e.now.revisions.any (fun r =>
      (a < r.last && b > r.first) || (a == b && r.first < a && a < r.last) ||
        (r.first == r.last && a ≤ r.first && r.first ≤ b)) then
    throw "Accept or reject the overlapping tracked change before editing here."
  let doc := normalizeParagraphs (e.now.doc.extract 0 a ++ added ++ e.now.doc.extract b e.now.doc.size)
  let caret := a + added.size
  let typing := if added.isEmpty then e.now.typing else doc[caret - 1]!.style
  let annotations := moveAnnotations e.now.annotations a b added.size
  let mut revisions := e.now.revisions.map fun r => { r with
    first := moveBoundary r.first a b added.size, last := if a == b && r.first < r.last && r.last == a then r.last else moveBoundary r.last a b added.size }
  let record := e.now.tracking && (a != b || !added.isEmpty)
  if record then revisions := revisions.push { id := e.now.nextId, first := a, last := a + added.size, before := e.now.doc.extract a b }
  return e.commit { e.now with doc, first := caret, last := caret, typing, annotations, revisions, nextId := e.now.nextId + (if record then 1 else 0) }

def listPrefixLength (line : Document) : Nat := Id.run do
  if line.size ≥ 2 && line[0]!.char == '•' && (line[1]!.char == '\t' || line[1]!.char == ' ') then return 2
  let mut i := 0
  while i < line.size && line[i]!.char.isDigit && i < 9 do i := i + 1
  if i > 0 && i + 1 < line.size && line[i]!.char == '.' && (line[i + 1]!.char == '\t' || line[i + 1]!.char == ' ') then
    return i + 2
  return 0


def Editor.replace (e : Editor) (a b : Nat) (input : String) : Except String Editor := do
  checkRange e.now.doc a b
  let s := normalizeNewlines input
  checkText s
  -- Return at the end of an explicitly formatted basic list continues its marker.
  if s == "\n" && a == b && (a == e.now.doc.size || e.now.doc[a]!.char == '\n') then
    let mut start := a
    while start > 0 && e.now.doc[start - 1]!.char != '\n' do start := start - 1
    let line := e.now.doc.extract start a
    let markerSize := listPrefixLength line
    if markerSize > 0 && line[0]!.style.indent == 720 && line[0]!.style.firstIndent == -360 then
      if line.size == markerSize then
        unless e.now.annotations.isEmpty && e.now.revisions.isEmpty && !e.now.tracking do
          throw "Remove annotations or resolve tracking before ending this list."
        let typing := { e.now.typing with indent := 0, firstIndent := 0 }
        let mut doc := e.now.doc.extract 0 start ++ e.now.doc.extract a e.now.doc.size
        if start < doc.size then
          let g := doc[start]!
          doc := doc.set! start { g with style := copyParagraph g.style typing }
        return e.commit { e.now with doc, first := start, last := start, typing }
      let marker := if line[0]!.char == '•' then "•\t" else
        let digits := plainText (line.extract 0 (markerSize - 2))
        toString (digits.toNat?.getD 0 + 1) ++ ".\t"
      return ← e.replaceRich a b (textDocument ("\n" ++ marker) e.now.typing)
  e.replaceRich a b (textDocument s e.now.typing)

def styleValue (s : Style) (kind : String) : Bool :=
  if kind == "bold" then s.bold else if kind == "italic" then s.italic else s.underline

def setStyle (s : Style) (kind : String) (value : Bool) : Style :=
  if kind == "bold" then { s with bold := value }
  else if kind == "italic" then { s with italic := value }
  else { s with underline := value }

def Editor.format (e : Editor) (kind : String) : Except String Editor := do
  unless ["bold", "italic", "underline"].contains kind do throw "Unknown formatting command."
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
  unless ["srgb", "generic"].contains colorSpace do throw "Color space must be srgb or generic."
  let colorSpace := if color == "auto" then "srgb" else colorSpace
  if font.isEmpty || font.length > 128 || font.toList.any (fun c => c.toNat < 32) then
    throw "Font family must contain 1 to 128 characters and no control characters."
  unless size ≥ 2 && size ≤ 400 do throw "Font size must be between 1 and 200 points."
  unless validColor color do throw "Text color must be auto or an RGB value such as #336699."
  return { style with font, size, color, colorSpace, bold := ← fieldOr patch "bold" style.bold, italic := ← fieldOr patch "italic" style.italic, underline := ← fieldOr patch "underline" style.underline }

def Editor.setInline (e : Editor) (patch : Lean.Json) : Except String Editor := do
  let typing ← inlinePatch e.now.typing patch
  let mut doc := e.now.doc
  for i in [e.now.first:e.now.last] do
    let g := doc[i]!
    doc := doc.set! i { g with style := ← inlinePatch g.style patch }
  return e.commit { e.now with doc, typing }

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

def paragraphRange (doc : Document) (a b : Nat) : Nat × Nat := Id.run do
  let mut first := a
  while first > 0 && doc[first - 1]!.char != '\n' do first := first - 1
  let mut last := if b > a then b - 1 else b
  while last < doc.size && doc[last]!.char != '\n' do last := last + 1
  if last < doc.size then last := last + 1
  return (first, last)

def Editor.setParagraph (e : Editor) (patch : Lean.Json) : Except String Editor := do
  let (a,b) := paragraphRange e.now.doc e.now.first e.now.last
  let typing ← paragraphPatch e.now.typing patch
  let mut doc := e.now.doc
  for i in [a:b] do
    let g := doc[i]!
    doc := doc.set! i { g with style := ← paragraphPatch g.style patch }
  return e.commit { e.now with doc := normalizeParagraphs doc, typing }


def Editor.makeList (e : Editor) (kind : String) : Except String Editor := do
  unless e.now.annotations.isEmpty && e.now.revisions.isEmpty && !e.now.tracking do
    throw "List conversion requires no annotations or tracked changes. Use ordinary paragraph formatting here."
  unless ["bullet", "number", "none"].contains kind do throw "Unknown list type."
  let (a,b) := paragraphRange e.now.doc e.now.first e.now.last
  let slice := e.now.doc.extract a b
  let mut changed : Document := #[]
  let mut i := 0
  let mut number := 1
  repeat
    let start := i
    while i < slice.size && slice[i]!.char != '\n' do i := i + 1
    let hasBreak := i < slice.size
    let line := slice.extract start i
    let body := line.extract (listPrefixLength line) line.size
    let original := if line.isEmpty then e.now.typing else line[0]!.style
    let style := { original with
      indent := if kind == "none" then 0 else 720
      firstIndent := if kind == "none" then 0 else -360 }
    let prefixText := if kind == "bullet" then "•\t" else if kind == "number" then toString number ++ ".\t" else ""
    changed := changed ++ textDocument prefixText style ++ body.map (fun g => { g with style := copyParagraph g.style style })
    if hasBreak then changed := changed.push ⟨'\n', style⟩
    number := number + 1
    i := i + 1
    if i ≥ slice.size then break
  if e.now.doc.size - (b-a) + changed.size > maxCharacters then throw "List exceeds the document size limit."
  let doc := e.now.doc.extract 0 a ++ changed ++ e.now.doc.extract b e.now.doc.size
  let typing := if changed.isEmpty then { e.now.typing with indent := 0, firstIndent := 0 } else changed[0]!.style
  if e.now.first == e.now.last then
    let oldPrefix := listPrefixLength slice
    let newPrefix := if kind == "bullet" then 2 else if kind == "number" then 3 else 0
    let caret := a + min changed.size (newPrefix + (e.now.first - a - oldPrefix))
    return e.commit { e.now with doc, first := caret, last := caret, typing := copyParagraph e.now.typing typing }
  return e.commit { e.now with doc, first := a, last := a + changed.size, typing }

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

def unicodeLower (c : Char) : Char := Id.run do
  let n := c.toNat
  let mut lo := 0
  let mut hi := lowercaseRanges.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let (first, last, step, delta) := lowercaseRanges[mid]!
    if n < first then hi := mid
    else if n > last then lo := mid + 1
    else
      if (n - first) % step == 0 then return Char.ofNat (Int.ofNat n + delta).toNat
      return c
  return c

def matchAt (doc : Document) (needle : Array Char) (i : Nat) (caseSensitive : Bool) : Bool := Id.run do
  if needle.isEmpty || i + needle.size > doc.size then return false
  for k in [:needle.size] do
    let a := doc[i + k]!.char
    let b := needle[k]!
    if (if caseSensitive then a != b else unicodeLower a != unicodeLower b) then return false
  return true

-- KMP search keeps long repeated-prefix queries linear in document plus query size.
def findMatches (doc : Document) (query : String) (caseSensitive : Bool) : Except String (Array Nat) := do
  let needle := (normalizeNewlines query).toList.toArray.map (fun c => if caseSensitive then c else unicodeLower c)
  if needle.isEmpty then throw "Enter text to find."
  let mut table : Array Nat := Array.replicate needle.size 0
  let mut matched := 0
  for i in [1:needle.size] do
    while matched > 0 && needle[i]! != needle[matched]! do matched := table[matched - 1]!
    if needle[i]! == needle[matched]! then matched := matched + 1
    table := table.set! i matched
  let mut found := #[]
  matched := 0
  for i in [:doc.size] do
    let c := if caseSensitive then doc[i]!.char else unicodeLower doc[i]!.char
    while matched > 0 && c != needle[matched]! do matched := table[matched - 1]!
    if c == needle[matched]! then matched := matched + 1
    if matched == needle.size then
      found := found.push (i + 1 - needle.size)
      matched := 0
  return found

def Editor.findText (e : Editor) (query : String) (caseSensitive backwards : Bool) : Except String (Editor × Bool × Nat) := do
  let found ← findMatches e.now.doc query caseSensitive
  if found.isEmpty then return (e, false, 0)
  let mut chosen := if backwards then found[found.size - 1]! else found[0]!
  if backwards then
    for i in found do
      if i < e.now.first then chosen := i
  else
    for i in found do
      if i ≥ e.now.last then
        chosen := i
        break
  let selected ← e.select chosen (chosen + (normalizeNewlines query).length)
  return (selected, true, found.size)

def Editor.replaceMatch (e : Editor) (query replacement : String) (caseSensitive : Bool) : Except String (Editor × Nat) := do
  let needle := (normalizeNewlines query).toList.toArray
  if needle.isEmpty then throw "Enter text to find."
  unless e.now.last - e.now.first == needle.size && matchAt e.now.doc needle e.now.first caseSensitive do
    return (e, 0)
  let next ← e.replace e.now.first e.now.last replacement
  return (next, 1)

def Editor.replaceAll (e : Editor) (query replacement : String) (caseSensitive : Bool) : Except String (Editor × Nat) := do
  let found ← findMatches e.now.doc query caseSensitive
  if found.isEmpty then return (e, 0)
  let replacement := normalizeNewlines replacement
  checkText replacement
  let querySize := (normalizeNewlines query).length
  let finalSize := e.now.doc.size - found.size * querySize + found.size * replacement.length
  if finalSize > maxCharacters then throw "Replacement would exceed 100,000 Unicode characters."
  let mut next := e
  for start in found.toList.reverse do
    let added := textDocument replacement e.now.doc[start]!.style
    next ← next.replaceRich start (start + querySize) added
  let caret := found[found.size - 1]! + replacement.length + (found.size - 1) * replacement.length - (found.size - 1) * querySize
  let selected ← next.select caret caret
  return (e.commit selected.now, found.size)

def Editor.undo (e : Editor) : Editor :=
  match e.past with
  | [] => e
  | s :: rest => { e with now := s, past := rest, future := e.now :: e.future }

def Editor.redo (e : Editor) : Editor :=
  match e.future with
  | [] => e
  | s :: rest => { e with now := s, past := e.now :: e.past, future := rest }

def Editor.markSaved (e : Editor) : Editor := { e with saved := e.now.doc, savedExtras := snapshotExtras e.now }

end LeanWrite
