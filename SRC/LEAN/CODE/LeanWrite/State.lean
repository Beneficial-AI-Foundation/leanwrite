import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson.Basic
import Std.Data.HashSet

/-!
# The state of the word processor

This file contains data only: every type that makes up the state of one open
document window, and nothing that changes it.

The whole state is the structure `State` at the end of the file. It is built
up in four layers:

1. `Style`, `Glyph`, `Document`: the text buffer. One `Glyph` per character,
   each carrying its own formatting.
2. `PageSettings`, `Annotation`, `NamedStyle`, `Revision`: everything else that
   belongs to the document and is saved with it.
3. `Snapshot`: the document plus the cursor. This is the part of the state
   that Undo and Redo move between.
4. `State`: the current snapshot plus what surrounds it: the undo and redo
   history, the record of what was last saved, the user preferences
   (`Preferences`), and the fonts this computer offers.

The functions that alter a `State` are listed, one constructor each, by the
type `Command` in `LeanWrite/Command.lean`.
-/

namespace LeanWrite

/-- Upper limit on the number of characters (Unicode scalars) in one document. -/
def maxCharacters : Nat := 10000000

/-! ## Layer 1: the text buffer -/

/-- The formatting of one character. The first group of fields is character
formatting; the second group is paragraph formatting, which is stored on every
character but kept identical within a paragraph. Sizes are in half-points;
indents and spacing are in twentieths of a point. -/
structure Style where
  -- character formatting
  bold : Bool := false
  italic : Bool := false
  underline : Bool := false
  strike : Bool := false
  /-- 0 on the line, 1 superscript, 2 subscript. -/
  position : Nat := 0
  /-- 0 none; 1 to 7 name a highlight colour in `highlightColors`. -/
  highlight : Nat := 0
  font : String := "Helvetica"
  size : Nat := 24
  color : String := "auto"
  colorSpace : String := "srgb"
  -- paragraph formatting
  alignment : String := "left"
  indent : Int := 0
  firstIndent : Int := 0
  rightIndent : Nat := 0
  lineSpacing : Nat := 240
  lineMultiple : Bool := true
  spaceBefore : Nat := 0
  spaceAfter : Nat := 0
  /-- Whether the paragraph is a list item, and of what kind: 0 is no list;
  an odd number 2k-1 is a bulleted item at level k; an even number 2k is a
  numbered item at level k. Levels are 1 to 9, so the value is at most 18.
  The bullet or number is not part of the text; it is worked out from this. -/
  list : Nat := 0
  deriving BEq, DecidableEq, Inhabited, Repr

/-- The highlight colours, by number: none, yellow, green, blue, pink, orange,
purple, grey. -/
def highlightColors : Array String :=
  #["transparent", "#ffff00", "#a8f0a8", "#a8d8ff", "#ffb3d9", "#ffd08a", "#d9b3ff", "#d9d9d9"]

instance : Lean.ToJson Style where
  toJson s := Lean.Json.mkObj [("bold", Lean.toJson s.bold),
    ("italic", Lean.toJson s.italic), ("underline", Lean.toJson s.underline),
    ("strike", Lean.toJson s.strike), ("position", Lean.toJson s.position), ("highlight", Lean.toJson s.highlight),
    ("font", Lean.toJson s.font), ("size", Lean.toJson s.size), ("color", Lean.toJson s.color), ("colorSpace", Lean.toJson s.colorSpace),
    ("alignment", Lean.toJson s.alignment), ("indent", Lean.toJson s.indent),
    ("firstIndent", Lean.toJson s.firstIndent), ("rightIndent", Lean.toJson s.rightIndent),
    ("lineSpacing", Lean.toJson s.lineSpacing), ("lineMultiple", Lean.toJson s.lineMultiple),
    ("spaceBefore", Lean.toJson s.spaceBefore), ("spaceAfter", Lean.toJson s.spaceAfter),
    ("list", Lean.toJson s.list)]

/-- One character of the document together with its formatting. -/
structure Glyph where
  char : Char
  style : Style := {}
  deriving BEq, DecidableEq, Inhabited, Repr

/-- The text buffer: the document's characters in order. Positions in the
document are indices into this array, from 0 to its size. -/
abbrev Document := Array Glyph

/-! ## Layer 2: the rest of the document -/

/-- Page size, margins (all in points), running header and footer, and whether
pages are numbered. -/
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
  /-- Tab stops for the whole document: whole numbers of points from the left
  margin, separated by commas, such as "72,144,360". None or empty means the
  usual stops every 28 points. Optional so that files and settings written
  before tab stops existed still load. -/
  tabs : Option String := none
  deriving BEq, DecidableEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- Something attached to the range of text from `first` to `last`: a heading,
bookmark, link, comment, footnote, endnote, section, image, table, applied
named style, table of contents, or cross-reference, as named by `kind`. The
meaning of `text`, `data` and `level` depends on the kind. -/
structure Annotation where
  id : Nat
  kind : String
  first : Nat
  last : Nat
  text : String := ""
  data : String := ""
  level : Nat := 1
  /-- For an image: six numbers separated by commas, "rotation,left,top,
  right,bottom,wrap". Rotation is 0, 90, 180 or 270 degrees clockwise; the
  next four are the percentage cropped off each side; wrap is 0 (in the line
  of text), 1 (at the left, text flows round it) or 2 (at the right).
  Optional so that files written before these existed still load. -/
  options : Option String := none
  deriving BEq, DecidableEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- A formatting recipe the user has saved under a name. -/
structure NamedStyle where
  name : String
  paragraph : Bool := true
  patch : Lean.Json
  deriving BEq, Inhabited, Lean.ToJson, Lean.FromJson

instance : Repr NamedStyle where
  reprPrec s _ := repr s.name

/-- One tracked change awaiting review: the range `first` to `last` now holds
the new text, and `before` is the text it replaced. Ranges use Unicode scalar
indices. Stable IDs are never recycled by edits. -/
structure Revision where
  id : Nat
  first : Nat
  last : Nat
  before : Document
  /-- Who made the change and when, as the user's settings and the computer's
  clock gave them. Empty in files written before these were recorded. -/
  author : String := ""
  date : String := ""
  /-- Only for a tracked deletion (a point in the text) that a later tracked
  edit deleted across. Each entry is the number of that later change and how
  far into the text it removed this point stood. Rejecting the later change
  puts this point back there. Empty in files written before this was recorded. -/
  parked : Array (Nat × Nat) := #[]
  deriving BEq, DecidableEq, Inhabited, Repr

/-! ## Layer 3: document plus cursor -/

/-- The document and the cursor at one moment. Undo and Redo replace the
current snapshot with an earlier or later one. -/
structure Snapshot where
  -- the text buffer
  doc : Document := #[]
  -- the cursor: the selection runs from `first` to `last` (equal when nothing
  -- is selected), and `typing` is the formatting the next typed character gets
  first : Nat := 0
  last : Nat := 0
  typing : Style := {}
  -- the rest of the document
  page : PageSettings := {}
  annotations : Array Annotation := #[]
  styles : Array NamedStyle := #[]
  revisions : Array Revision := #[]
  tracking : Bool := false
  -- the identifier the next annotation or revision will receive
  nextId : Nat := 1
  deriving BEq, Inhabited, Repr

/-! ## Layer 4: the complete state -/

/-- The word list used by the built-in spelling checker. -/
abbrev Dictionary := Std.HashSet String

/-- Settings the user chooses in LeanWrite > Preferences. They are part of the
state but not part of the document: they are not saved in document files, are
not affected by Undo, and are kept when another document is opened. Every
future setting is a new field here.

`privateMode`: when on, document content may leave the application only when
the user explicitly saves or prints. Copy and Cut go to a buffer inside
LeanWrite and not to the system clipboard, and no recovery copies are written.
See `Purpose` in `Command.lean` for how the engine enforces its share of this. -/
structure Preferences where
  privateMode : Bool := false
  /-- Underline words the built-in checker does not recognise. On by default. -/
  checkSpelling : Bool := true
  /-- Files opened or saved lately, most recent first; at most ten. Always
  empty while Private mode is on. These are file paths, not document content. -/
  recentFiles : List String := []
  /-- Typing a straight quote gives a curly one. Off by default. -/
  smartQuotes : Bool := false
  /-- Typing a second hyphen gives an em dash. Off by default. -/
  smartDashes : Bool := false
  /-- The name recorded with tracked changes; empty for none. -/
  author : String := ""
  /-- The font, size (in half points) and page layout that File > New starts with. -/
  defaultFont : String := "Helvetica"
  defaultSize : Nat := 24
  defaultPage : PageSettings := {}
  deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- The undo and redo history. `past` holds the snapshots Undo can return to,
most recent first; `future` holds those Redo can return to. -/
structure History where
  past : List Snapshot := []
  future : List Snapshot := []
  deriving Inhabited

/-- The record of what the file on disk holds, kept only to work out whether
there are unsaved changes. It has the seven things a LeanWrite file is
computed from (see `nativeFile`): the text with its formatting, the page
settings, the attached items, the named styles, the tracked changes, the Track
Changes switch and the next identifier. -/
structure SavedRecord where
  doc : Document := #[]
  page : PageSettings := {}
  annotations : Array Annotation := #[]
  styles : Array NamedStyle := #[]
  revisions : Array Revision := #[]
  tracking : Bool := false
  nextId : Nat := 1
  deriving Inhabited

/-- What this computer supplies, as opposed to what the user chose: the font
names it offers (with aliases) and the word list for the built-in spelling
checker. Not part of the document, not saved with it, not affected by Undo. -/
structure SystemConfiguration where
  fontCatalog : Lean.Json := Lean.Json.mkObj []
  dictionary : Dictionary := {}
  deriving Inhabited

/-- The complete state of one document window. Every command the application
accepts is a function from one `State` to the next; see `Command`. -/
structure State where
  -- the document and cursor as they are now
  now : Snapshot := {}
  -- snapshots Undo and Redo can return to
  history : History := {}
  -- what the file on disk holds
  saved : SavedRecord := {}
  -- settings the user chose, such as Private mode
  preferences : Preferences := {}
  -- what this computer supplies: fonts and the spelling word list
  system : SystemConfiguration := {}
  deriving Inhabited

end LeanWrite
