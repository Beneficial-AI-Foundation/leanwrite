import LeanWrite.Document

namespace LeanWrite.Rtf

def maxBytes : Nat := 200000000

-- Input is a byte-preserving Latin-1 string supplied by the platform adapter.
-- The supported document encoding is Windows-1252 plus RTF UTF-16 escapes.
def cp1252 (n : Nat) : Except String Char := do
  let table := #[0x20ac,0,0x201a,0x0192,0x201e,0x2026,0x2020,0x2021,
    0x02c6,0x2030,0x0160,0x2039,0x0152,0,0x017d,0,
    0,0x2018,0x2019,0x201c,0x201d,0x2022,0x2013,0x2014,
    0x02dc,0x2122,0x0161,0x203a,0x0153,0,0x017e,0x0178]
  let k := if n ≥ 128 && n < 160 then (table.getD (n - 128) default) else n
  if k == 0 || k > 255 && n ≥ 160 then throw "Invalid Windows-1252 byte."
  return Char.ofNat k

structure Scope where
  style : Style := {}
  uc : Nat := 1
  skip : Bool := false
  start : Bool := true
  starred : Bool := false
  colorTable : Bool := false
  expandedColorTable : Bool := false
  fontTable : Bool := false
  fontIndex : Option Nat := none
  underlineColor : String × String := ("auto", "srgb")
  defaultTabs : Nat := 0
  slZero : Bool := true
  lineMode : Bool := false
  deriving Inhabited

structure Parser where
  scope : Scope := {}
  stack : List Scope := []
  doc : Document := #[]
  fallback : Nat := 0
  highSurrogate : Option (Nat × Style) := none
  header : Bool := false
  closed : Bool := false
  colors : Array (String × String) := #[]
  expandedSeen : Bool := false
  expandedIndex : Nat := 0
  expandedMode : String := ""
  expandedComponents : Array Nat := #[]
  expandedName : String := ""
  captureColorName : Bool := false
  red : Nat := 0
  green : Nat := 0
  blue : Nat := 0
  explicitColor : Bool := false
  fonts : Array (Nat × String) := #[]
  defaultFont : Nat := 0
  fontId : Option Nat := none
  fontName : String := ""
  paragraphStart : Nat := 0
  paragraphStyle : Style := {}
  deriving Inhabited

def hexByte (n : Nat) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList [(digits.getD (n / 16 % 16) default), (digits.getD (n % 16) default)]

def fontName (p : Parser) : Except String String := do
  let index := p.scope.fontIndex.getD p.defaultFont
  if p.fonts.isEmpty && index == 0 then return "Helvetica"
  match p.fonts.find? (fun entry => entry.1 == index) with
  | some entry => return entry.2
  | none => throw s!"Unknown font table index {index}."

def resolveColor (p : Parser) (n : Int) : Except String (String × String) := do
  unless n ≥ 0 do throw "Invalid color index."
  if n == 0 && p.colors.isEmpty then return ("auto", "srgb")
  unless n.toNat < p.colors.size do throw "Undefined color table index."
  return (p.colors.getD (n.toNat) default)

def paragraphFrom (target source : Style) : Style :=
  { target with
    alignment := source.alignment
    indent := source.indent
    firstIndent := source.firstIndent
    rightIndent := source.rightIndent
    lineSpacing := source.lineSpacing
    lineMultiple := source.lineMultiple
    spaceBefore := source.spaceBefore
    spaceAfter := source.spaceAfter
    list := source.list }

/-- Give `count` characters, starting at position `i`, the paragraph
formatting of `style`. -/
def restyle (style : Style) : Nat → Nat → Document → Document
  | 0, _, doc => doc
  | count + 1, i, doc =>
    let g := (doc.getD (i) default)
    restyle style count (i + 1) (doc.set! i { g with style := paragraphFrom g.style style })

/-- End a paragraph: every character in it takes the paragraph formatting of
`style`, and the next paragraph starts after it. -/
def flushParagraph (p : Parser) (style : Style) : Parser :=
  let doc := restyle style (p.doc.size - p.paragraphStart) p.paragraphStart p.doc
  { p with doc, paragraphStart := doc.size }

def paragraph (p : Parser) (style : Style) : Parser :=
  -- Defer propagation until the paragraph ends. Each glyph is visited once,
  -- avoiding repeated whole-paragraph rewrites for adversarial control runs.
  { p with scope := { p.scope with style }, paragraphStyle := style }

/-- The state after adding the character `c` with formatting `style`. A
newline also ends the paragraph. -/
def emitted (p : Parser) (c : Char) (style : Style) : Parser :=
  let next := { p with doc := p.doc.push ⟨c, style⟩, paragraphStyle := style }
  if c == '\n' then flushParagraph next style else next

/-- Add one character of text: to the document, or to the font name being
read when inside the font table. -/
def emit (p : Parser) (c : Char) : Except String Parser :=
  if p.scope.skip && !p.scope.fontTable then pure p
  else if p.fallback > 0 then pure { p with fallback := p.fallback - 1 }
  else if p.highSurrogate.isSome then throw "Incomplete Unicode surrogate pair."
  else if p.scope.fontTable then
    if p.fontId.isSome then
      if p.fontName.length ≥ 128 then throw "Font name is too long."
      else pure { p with fontName := p.fontName.push c }
    else if c == ' ' || c == '\t' then pure p
    else throw "Font name without a font index."
  else if !(p.scope.defaultTabs == 0 || p.scope.defaultTabs == 12) then
    throw "Custom tab stops are not supported."
  else if p.doc.size ≥ maxCharacters then throw "Document exceeds 10 million characters."
  else if c.toNat < 32 && c != '\n' && c != '\t' && c.toNat != 12 then throw "Unsupported text control character."
  else match fontName p with
    | .error message => .error message
    | .ok font =>
      let style := { p.scope.style with font }
      if !(style.indent ≥ 0 && style.indent + style.firstIndent ≥ 0) then
        throw "Paragraph indentation outside the writing area is not supported."
      else if !(!style.underline || p.scope.underlineColor.1 == "auto" || p.scope.underlineColor == (style.color, style.colorSpace)) then
        throw "An underline color different from the text color is not supported."
      else pure (emitted p c style)

def unicode (p : Parser) (n : Int) : Except String Parser := do
  if p.scope.skip && !p.scope.fontTable then return p
  if n < -32768 || n > 65535 then throw "Unicode escape is outside the UTF-16 range."
  let unit := (if n < 0 then n + 65536 else n).toNat
  let mut p := { p with fallback := 0 }
  if unit ≥ 0xd800 && unit ≤ 0xdbff then
    if p.highSurrogate.isSome then throw "Two high Unicode surrogates."
    return { p with highSurrogate := some (unit, p.scope.style), fallback := p.scope.uc }
  else if unit ≥ 0xdc00 && unit ≤ 0xdfff then
    let some (hi, style) := p.highSurrogate | throw "Low Unicode surrogate without a high surrogate."
    if style != p.scope.style then throw "Formatting splits a Unicode surrogate pair."
    p := { p with highSurrogate := none }
    p ← emit p (Char.ofNat (0x10000 + (hi - 0xd800) * 1024 + unit - 0xdc00))
  else
    p ← emit p (Char.ofNat unit)
  return { p with fallback := p.scope.uc }

def number (n : Option Int) : Except String Int :=
  match n with
  | some v => .ok v
  | none => .error "Missing RTF control parameter."

/-- Remove spaces, tabs and line breaks from both ends of `s`. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def finishFont (p : Parser) : Except String Parser := do
  let some id := p.fontId | throw "Font table entry lacks an index."
  let name := trim p.fontName
  if name.isEmpty then throw "Font table entry lacks a name."
  if name.toList.any (fun c => c.toNat < 32) then throw "Control character in font name."
  if p.fonts.any (fun entry => entry.1 == id) then throw "Duplicate font index."
  if p.fonts.size ≥ 256 then throw "Font table exceeds 256 fonts."
  return { p with fonts := p.fonts.push (id, name), fontId := none, fontName := "" }

/-- A control word met in ordinary document text: formatting, special
characters, and the few document settings that are accepted. -/
def formatting (p : Parser) (word : String) (n : Option Int) : Except String Parser := do
  match word with
  | "rtf" =>
    unless n == some 1 && !p.header && p.stack.length == 1 do throw "Expected one RTF 1 header."
    return { p with header := true }
  | "ansi" => return p
  | "ansicpg" =>
    unless n == some 1252 do throw "Only Windows-1252 RTF encoding is supported."
    return p
  | "uc" =>
    let v ← number n
    unless v ≥ 0 && v ≤ 16 do throw "Unsupported Unicode fallback length."
    return { p with scope := { p.scope with uc := v.toNat } }
  | "u" => unicode p (← number n)
  | "b" | "i" | "ul" =>
    unless n.isNone || n == some 0 || n == some 1 do throw "Invalid style parameter."
    let kind := if word == "b" then "bold" else if word == "i" then "italic" else "underline"
    return { p with scope := { p.scope with style := setStyle p.scope.style kind (n != some 0) } }
  | "strike" =>
    unless n.isNone || n == some 0 || n == some 1 do throw "Invalid style parameter."
    return { p with scope := { p.scope with style := { p.scope.style with strike := n != some 0 } } }
  | "super" | "sub" | "nosupersub" =>
    unless n.isNone do throw "Invalid style parameter."
    let position := if word == "super" then 1 else if word == "sub" then 2 else 0
    return { p with scope := { p.scope with style := { p.scope.style with position := position } } }
  | "lwhl" =>
    -- LeanWrite's own control for a highlight colour, by number. Other
    -- applications skip it, as RTF readers do with words they do not know.
    let v ← number n
    unless v ≥ 0 && v ≤ 7 do throw "Unknown highlight colour."
    return { p with scope := { p.scope with style := { p.scope.style with highlight := v.toNat } } }
  | "ulnone" => return { p with scope := { p.scope with style := { p.scope.style with underline := false } } }
  | "plain" =>
    let style := paragraphFrom ({} : Style) p.scope.style
    return { p with scope := { p.scope with style, fontIndex := none, underlineColor := ("auto", "srgb") } }
  | "par" => emit p '\n'
  | "page" => emit p (Char.ofNat 12)
  | "tab" => emit p '\t'
  | "emdash" => emit p '—'
  | "endash" => emit p '–'
  | "bullet" => emit p '•'
  | "lquote" => emit p '‘'
  | "rquote" => emit p '’'
  | "ldblquote" => emit p '“'
  | "rdblquote" => emit p '”'
  | "pard" =>
    return paragraph { p with scope := { p.scope with defaultTabs := 0, slZero := true, lineMode := false } }
      (paragraphFrom p.scope.style ({} : Style))
  | "ql" | "qc" | "qr" | "qj" =>
    let alignment := if word == "qc" then "center" else if word == "qr" then "right" else if word == "qj" then "justify" else "left"
    return paragraph p { p.scope.style with alignment }
  | "ltrpar" => return p
  | "li" | "fi" | "ri" | "sb" | "sa" =>
    let v ← number n
    unless v ≥ -14400 && v ≤ 14400 do throw "Paragraph dimension exceeds the supported range."
    if ["ri", "sb", "sa"].contains word && v < 0 then throw "Negative paragraph dimension is not supported."
    let s := p.scope.style
    let style := if word == "li" then { s with indent := v }
      else if word == "fi" then { s with firstIndent := v }
      else if word == "ri" then { s with rightIndent := v.toNat }
      else if word == "sb" then { s with spaceBefore := v.toNat }
      else { s with spaceAfter := v.toNat }
    return paragraph p style
  | "lwlist" =>
    -- LeanWrite's own control: the paragraph's list kind and level.
    let v ← number n
    unless v ≥ 0 && v ≤ 18 do throw "List level is outside the supported range."
    return paragraph p { p.scope.style with list := v.toNat }
  | "sl" =>
    let v ← number n
    unless v ≥ 0 && v ≤ 28800 do throw "Line height must be nonnegative and at most 1,440 points."
    return paragraph { p with scope := { p.scope with slZero := v == 0 } } { p.scope.style with
      lineSpacing := if v == 0 then 240 else v.toNat
      lineMultiple := v == 0 || p.scope.lineMode }
  | "slmult" =>
    unless n == some 0 || n == some 1 do throw "Invalid line-spacing mode."
    return paragraph { p with scope := { p.scope with lineMode := n == some 1 } }
      { p.scope.style with lineMultiple := p.scope.slZero || n == some 1 }
  | "tx" =>
    let v ← number n
    unless p.scope.defaultTabs < 12 && v == Int.ofNat (560 * (p.scope.defaultTabs + 1)) do
      throw "Custom tab stops are not supported."
    return { p with scope := { p.scope with defaultTabs := p.scope.defaultTabs + 1 } }
  | "cf" =>
    let (color, colorSpace) ← resolveColor p (← number n)
    return { p with scope := { p.scope with style := { p.scope.style with color, colorSpace } } }
  | "ulc" => return { p with scope := { p.scope with underlineColor := ← resolveColor p (← number n) } }
  | "deff" =>
    let v ← number n
    unless v ≥ 0 && v ≤ 65535 do throw "Invalid default font index."
    return { p with defaultFont := v.toNat }
  | "f" =>
    let v ← number n
    unless v ≥ 0 && v ≤ 65535 do throw "Invalid font index."
    return { p with scope := { p.scope with fontIndex := some v.toNat } }
  | "fs" =>
    let v ← number n
    unless v ≥ 2 && v ≤ 400 do throw "Font size must be between 1 and 200 points."
    return { p with scope := { p.scope with style := { p.scope.style with size := v.toNat } } }
  | "highlight" | "partightenfactor" | "expnd" | "expndtw" =>
    unless n == some 0 do throw s!"Unsupported formatting: {word}."
    return p
  | "viewkind" | "vieww" | "viewh" | "viewscale" | "cocoartf" | "cocoatextscaling"
  | "cocoaplatform" | "deflang" => return p
  | "pardirnatural" => return p
  | _ => throw s!"Unsupported RTF control: {word}. The original file was not changed."

def control (p : Parser) (word : String) (n : Option Int) : Except String Parser := do
  if word == "bin" then throw "Binary RTF payloads are not supported."
  if p.fallback > 0 then return { p with fallback := p.fallback - 1 }
  if p.scope.skip then
    if p.scope.expandedColorTable then
      match word with
      | "cssrgb" | "csgenericrgb" | "csgray" =>
        unless p.expandedMode.isEmpty do throw "Multiple color spaces in an expanded color entry."
        return { p with expandedMode := word }
      | "c" =>
        let v ← number n
        unless !p.expandedMode.isEmpty && v ≥ 0 && v ≤ 100000 && p.expandedComponents.size < 3 do
          throw "Invalid expanded color component."
        return { p with expandedComponents := p.expandedComponents.push v.toNat }
      | "cname" => return { p with captureColorName := true }
      | _ => throw s!"Unsupported expanded color space/control: {word}."
    if p.scope.fontTable then
      if word == "f" then
        let v ← number n
        unless v ≥ 0 && v ≤ 65535 && p.fontId.isNone do throw "Invalid font table entry."
        return { p with fontId := some v.toNat, fontName := "" }
      if word == "fcharset" && n != some 0 && n != some 1 then
        throw "Only ANSI/default font character sets are supported."
      if word == "cpg" && n != some 1252 then throw "Unsupported font code page."
      if word == "u" then return ← unicode p (← number n)
      if word == "uc" then
        let v ← number n
        unless v ≥ 0 && v ≤ 16 do throw "Unsupported Unicode fallback length."
        return { p with scope := { p.scope with uc := v.toNat } }
      unless ["fcharset", "cpg", "fnil", "froman", "fswiss", "fmodern", "fscript",
        "fdecor", "ftech", "fbidi", "fprq"].contains word do
        throw s!"Unsupported font metadata: {word}."
    if p.scope.colorTable then
      unless ["red", "green", "blue"].contains word do throw "Unsupported color table."
      let v ← number n
      unless v ≥ 0 && v ≤ 255 do throw "Invalid color component."
      return { p with
        red := if word == "red" then v.toNat else p.red
        green := if word == "green" then v.toNat else p.green
        blue := if word == "blue" then v.toNat else p.blue
        explicitColor := true }
    return p
  if p.scope.starred then
    unless ["generator", "expandedcolortbl"].contains word do throw s!"Unsupported RTF destination: {word}."
    if word == "expandedcolortbl" then
      unless !p.expandedSeen && !p.colors.isEmpty do throw "Missing base color table or duplicate expanded color table."
      return { p with expandedSeen := true, scope := { p.scope with skip := true, start := false, expandedColorTable := true } }
    return { p with scope := { p.scope with skip := true, start := false } }
  if ["fonttbl", "colortbl", "info", "generator"].contains word then
    unless p.scope.start && p.stack.length > 1 do throw "Misplaced RTF metadata group."
    if word == "colortbl" then
      unless p.colors.isEmpty do throw "Duplicate RTF color table."
      return { p with scope := { p.scope with skip := true, start := false, colorTable := true } }
    if word == "fonttbl" && !p.fonts.isEmpty then throw "Duplicate font table."
    return { p with scope := { p.scope with skip := true, start := false, fontTable := word == "fonttbl" } }
  formatting { p with scope := { p.scope with start := false } } word n

def finishExpandedColor (p : Parser) : Except String Parser := do
  unless p.expandedIndex < p.colors.size do throw "Expanded color table has too many entries."
  let mut entry := (p.colors.getD (p.expandedIndex) default)
  if !p.expandedMode.isEmpty then
    if p.expandedMode == "csgray" then
      unless p.expandedComponents.size == 1 && ((p.expandedComponents.getD (0) default) == 0 || (p.expandedComponents.getD (0) default) == 100000) do
        throw "Only black and white grayscale entries are supported."
      entry := (if (p.expandedComponents.getD (0) default) == 0 then "#000000" else "#ffffff", "srgb")
    else
      unless p.expandedComponents.size == 3 do throw "Expanded RGB color needs three components."
      let bytes := p.expandedComponents.map (fun n => (n * 255 + 50000) / 100000)
      let color := "#" ++ hexByte (bytes.getD (0) default) ++ hexByte (bytes.getD (1) default) ++ hexByte (bytes.getD (2) default)
      entry := (color, if p.expandedMode == "cssrgb" then "srgb" else "generic")
  else unless p.expandedComponents.isEmpty do throw "Expanded color has no color-space declaration."
  if trim p.expandedName == "textColor" then entry := ("auto", "srgb")
  return { p with
    colors := p.colors.set! p.expandedIndex entry
    expandedIndex := p.expandedIndex + 1
    expandedMode := ""
    expandedComponents := #[]
    expandedName := ""
    captureColorName := false }

def hexDigit (c : Char) : Option Nat :=
  if c ≥ '0' && c ≤ '9' then some (c.toNat - 48)
  else if c ≥ 'a' && c ≤ 'f' then some (c.toNat - 87)
  else if c ≥ 'A' && c ≤ 'F' then some (c.toNat - 55) else none

/-! ## Reading: tokens

The reader works in two layers. `lexOne` cuts the next token off the input;
it does not look at the parser state. `step` applies one token to the state. -/

/-- One lexical item of RTF. -/
inductive Token where
  /-- `{` -/
  | openGroup
  /-- `}` -/
  | closeGroup
  /-- a raw carriage return or line feed, which RTF ignores -/
  | lineBreak
  /-- an ordinary character -/
  | text (c : Char)
  /-- a control word such as `\b` or `\fs24`, with its number if it has one -/
  | word (w : String) (n : Option Int)
  /-- a byte written as `\'hh` -/
  | hex (v : Nat)
  /-- a control symbol: a backslash followed by one character that is not a letter -/
  | symbol (c : Char)
  deriving Inhabited, BEq, Repr

def isLetter (c : Char) : Bool := c.isAlpha && c.toNat < 128

/-- Read the remaining letters of a control word. `acc` holds the letters so
far, last first. -/
def lexLetters : List Char → List Char → Except String (List Char × List Char)
  | acc, [] => pure (acc, [])
  | acc, c :: rest =>
    if isLetter c then
      if (c :: acc).length > 64 then throw "RTF control word is too long."
      else lexLetters (c :: acc) rest
    else pure (acc, c :: rest)

/-- Read the digits of a control word's number: the value, the number of
digits, and what follows. -/
def lexDigits : Nat → Nat → List Char → Except String (Nat × Nat × List Char)
  | n, digits, [] => pure (n, digits, [])
  | n, digits, c :: rest =>
    if c.isDigit then
      if digits + 1 > 10 then throw "RTF parameter is too large."
      else lexDigits (n * 10 + c.toNat - 48) (digits + 1) rest
    else pure (n, digits, c :: rest)

/-- Remove a leading minus sign, reporting whether there was one. -/
def takeSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | r => (false, r)

/-- Remove the single space that may end a control word. -/
def dropSpace : List Char → List Char
  | ' ' :: r => r
  | r => r

/-- Read a control word whose first letter is `first`: its remaining letters,
an optional number, and the space that may end it. -/
def lexWord (first : Char) (rest : List Char) : Except String (Token × List Char) := do
  let letters ← lexLetters [first] rest
  let sign := takeSign letters.2
  let number ← lexDigits 0 0 sign.2
  if sign.1 && number.2.1 == 0 then throw "Missing negative RTF parameter."
  let param := if number.2.1 == 0 then none
    else some (if sign.1 then -(Int.ofNat number.1) else Int.ofNat number.1)
  pure (.word (String.ofList letters.1.reverse) param, dropSpace number.2.2)

/-- Read the two hexadecimal digits of `\'hh`. -/
def lexHex : List Char → Except String (Token × List Char)
  | a :: b :: rest =>
    match hexDigit a, hexDigit b with
    | some x, some y => pure (.hex (x * 16 + y), rest)
    | _, _ => throw "Invalid hexadecimal RTF escape."
  | _ => throw "Truncated hexadecimal RTF escape."

/-- Cut one token off the input `c :: rest`, returning it and what follows. -/
def lexOne (c : Char) (rest : List Char) : Except String (Token × List Char) :=
  if c == '{' then pure (.openGroup, rest)
  else if c == '}' then pure (.closeGroup, rest)
  else if c == '\r' || c == '\n' then pure (.lineBreak, rest)
  else if c != '\\' then pure (.text c, rest)
  else match rest with
    | [] => throw "Truncated RTF escape."
    | next :: rest =>
      if isLetter next then lexWord next rest
      else if next == '\'' then lexHex rest
      else pure (.symbol next, rest)

/-- Apply an ordinary character. -/
def stepText (p : Parser) (c : Char) : Except String Parser := do
  if p.scope.expandedColorTable then
    if c == ';' then finishExpandedColor p
    else if p.captureColorName then
      if p.expandedName.length ≥ 128 then throw "Expanded color name is too long."
      return { p with expandedName := p.expandedName.push c }
    else
      unless c == ' ' || c == '\t' do throw "Invalid expanded color table text."
      return p
  else if p.scope.colorTable then
    if c == ';' then
      let color := if p.explicitColor then "#" ++ hexByte p.red ++ hexByte p.green ++ hexByte p.blue else "auto"
      if p.colors.size ≥ 256 then throw "Color table exceeds 256 entries."
      return { p with colors := p.colors.push (color, if color == "auto" then "srgb" else "generic"), red := 0, green := 0, blue := 0, explicitColor := false }
    else
      unless c == ' ' || c == '\t' do throw "Invalid color table text."
      return p
  else if p.scope.fontTable && c == ';' && p.fallback == 0 then finishFont p
  else
    if c.toNat > 255 then throw "RTF must use Unicode escapes for non-ANSI characters."
    let p ← if p.fallback > 0 then pure { p with fallback := p.fallback - 1 } else emit p (← cp1252 c.toNat)
    return { p with scope := { p.scope with start := false } }

/-- Apply one token to the parser state. -/
def step (p : Parser) : Token → Except String Parser
  | .openGroup => do
    if p.stack.length ≥ 128 then throw "RTF nesting exceeds 128 groups."
    if p.highSurrogate.isSome then throw "Group boundary splits a Unicode surrogate pair."
    return { p with
      stack := p.scope :: p.stack
      scope := { p.scope with start := true, starred := false }
      fallback := 0 }
  | .closeGroup => do
    if p.highSurrogate.isSome then throw "Incomplete Unicode surrogate pair."
    match p.stack with
    | [] => throw "Unmatched closing RTF brace."
    | s :: rest =>
      if p.scope.fontTable && !s.fontTable && p.fontId.isSome then throw "Unterminated font name."
      if p.scope.expandedColorTable && !s.expandedColorTable then
        unless p.expandedMode.isEmpty && p.expandedName.isEmpty && p.expandedComponents.isEmpty && p.expandedIndex == p.colors.size do
          throw "Incomplete expanded color table."
      return { p with scope := s, stack := rest, closed := rest.isEmpty, fallback := 0 }
  | .lineBreak => pure p
  | .text c => stepText p c
  | .word w n => control p w n
  | .hex v =>
    if p.fallback > 0 then pure { p with fallback := p.fallback - 1 }
    else do emit p (← cp1252 v)
  | .symbol next =>
    if p.fallback > 0 then pure { p with fallback := p.fallback - 1 }
    else if next == '*' then do
      unless p.scope.start do throw "Misplaced RTF destination marker."
      return { p with scope := { p.scope with starred := true } }
    else if next == '\\' || next == '{' || next == '}' then emit p next
    else if next == '~' then emit p ' '
    else if next == '\n' || next == '\r' then emit p '\n'
    else if p.scope.skip && !p.scope.fontTable then pure p
    else throw "Unsupported RTF control symbol."

/-- Read tokens and apply them until the input is used up. Each round removes
at least one character, so `fuel` rounds are enough when `fuel` exceeds the
length of the input. -/
def run : Nat → List Char → Parser → Except String Parser
  | _, [], p => pure p
  | 0, _ :: _, _ => throw "The RTF reader stopped early."
  | fuel + 1, c :: rest, p =>
    if p.closed then
      if c == '\r' || c == '\n' || c == ' ' || c == '\t' then run fuel rest p
      else throw "Content after the RTF root group."
    else do
      let (token, rest) ← lexOne c rest
      run fuel rest (← step p token)

def read (input : String) : Except String Document := do
  if input.utf8ByteSize > maxBytes then throw "RTF input exceeds 200 MB."
  let chars := input.toList
  unless "{\\rtf1".toList.isPrefixOf chars do throw "This file is not an RTF 1 document."
  let p ← run (chars.length + 1) chars {}
  unless p.closed && p.stack.isEmpty && p.header do throw "Unclosed or invalid RTF document."
  let p := flushParagraph p p.paragraphStyle
  unless p.doc.all (fun g => g.style.indent ≥ 0 && g.style.indent + g.style.firstIndent ≥ 0) do
    throw "Paragraph indentation outside the writing area is not supported."
  return p.doc

def unicodeEscape (n : Nat) : String :=
  let signed := if n ≥ 32768 then Int.ofNat n - 65536 else Int.ofNat n
  "\\u" ++ toString signed ++ "?"

def escape (c : Char) : String :=
  if c == '\n' then "\\par\n"
  else if c == '\t' then "\\tab "
  else if c == '\\' || c == '{' || c == '}' then "\\".push c
  else if c.toNat ≥ 32 && c.toNat < 127 then String.singleton c
  else if c.toNat ≤ 65535 then unicodeEscape c.toNat
  else
    let n := c.toNat - 65536
    unicodeEscape (0xd800 + n / 1024) ++ unicodeEscape (0xdc00 + n % 1024)

def paragraphControls (s : Style) : String :=
  "\\pard" ++ (if s.alignment == "center" then "\\qc" else if s.alignment == "right" then "\\qr"
    else if s.alignment == "justify" then "\\qj" else "\\ql") ++
    "\\li" ++ toString s.indent ++ "\\fi" ++ toString s.firstIndent ++ "\\ri" ++ toString s.rightIndent ++
    "\\sb" ++ toString s.spaceBefore ++ "\\sa" ++ toString s.spaceAfter ++
    "\\lwlist" ++ toString s.list ++
    "\\sl" ++ toString s.lineSpacing ++ "\\slmult" ++ (if s.lineMultiple then "1" else "0") ++ " "

def fontEscape (name : String) : String :=
  String.join (name.toList.map fun c => if c == ';' then unicodeEscape 59 else escape c)

def colorComponent (color : String) (index : Nat) : Nat :=
  let cs := color.toList.toArray
  (hexDigit (cs.getD (index) default)).getD 0 * 16 + (hexDigit (cs.getD (index + 1) default)).getD 0

-- The protocol invokes this before committing edits/imports. Seed the exact
-- mandatory defaults used by the writer, so every accepted document remains
-- readable within the bounded tables even after normalization.
def validateDocumentTables (doc : Document) : Except String Unit := do
  let mut fonts : Array String := #["Helvetica"]
  let mut colors : Array (String × String) := #[("auto", "srgb")]
  for g in doc do
    unless fonts.contains g.style.font do
      if fonts.size ≥ 256 then throw "A document can use Helvetica and at most 255 additional fonts."
      fonts := fonts.push g.style.font
    unless colors.contains (g.style.color, g.style.colorSpace) do
      if colors.size ≥ 256 then throw "A document can use at most 255 explicit text colors."
      colors := colors.push (g.style.color, g.style.colorSpace)

/-! ## Writing

The writer is built from small pure pieces so that each can be reasoned about:
the two tables, the header that lists them, and the text of each character. -/

/-- The fonts and colours a document uses, in order of first use. Helvetica
and the automatic colour always come first. -/
def tables (doc : Document) : Array String × Array (String × String) :=
  doc.foldl (fun t g =>
    (if t.1.contains g.style.font then t.1 else t.1.push g.style.font,
     if t.2.contains (g.style.color, g.style.colorSpace) then t.2 else t.2.push (g.style.color, g.style.colorSpace)))
    (#["Helvetica"], #[("auto", "srgb")])

/-! ## What RTF can carry

`fits` is the test the engine applies to every changed document: if it
holds, writing the document as RTF and reading it back gives the same
document. -/

/-- A font name RTF can carry. -/
def fontFits (name : String) : Bool :=
  !name.isEmpty && name.length ≤ 128 && !name.toList.any (fun c => decide (c.toNat < 32)) && trim name == name

/-- A colour RTF can carry: automatic, or `#rrggbb` in lower-case hexadecimal. -/
def colorFits (color : String × String) : Bool :=
  color == ("auto", "srgb") ||
    (colorComponent color.1 1 ≤ 255 && colorComponent color.1 3 ≤ 255 && colorComponent color.1 5 ≤ 255 &&
      color.1 == "#" ++ hexByte (colorComponent color.1 1) ++ hexByte (colorComponent color.1 3) ++
        hexByte (colorComponent color.1 5) &&
      (color.2 == "srgb" || color.2 == "generic"))

/-- The alignment and the lengths of a formatting are ones RTF can carry. -/
def numbersFit (s : Style) : Bool :=
  (s.alignment == "left" || s.alignment == "center" || s.alignment == "right" || s.alignment == "justify") &&
  0 ≤ s.indent && s.indent ≤ 14400 && 0 ≤ s.indent + s.firstIndent && s.firstIndent ≤ 14400 &&
  s.rightIndent ≤ 14400 && s.spaceBefore ≤ 14400 && s.spaceAfter ≤ 14400 &&
  1 ≤ s.lineSpacing && s.lineSpacing ≤ 28800 && 2 ≤ s.size && s.size ≤ 400 &&
  s.position ≤ 2 && s.highlight ≤ 7 && s.list ≤ 18

/-- A character RTF can carry. -/
def charFits (c : Char) : Bool := 32 ≤ c.toNat || c == '\n' || c == '\t' || c.toNat == 12

/-- The test the engine applies to every changed document. Font names and
colours are tested once per table entry, not once per character. Together
with the engine's rule that a paragraph has one set of paragraph settings,
it implies RTF can carry the document without loss. -/
def fitsWith (t : Array String × Array (String × String)) (doc : Document) : Bool :=
  doc.size ≤ 10000000 && t.1.size ≤ 256 && t.2.size ≤ 256 && t.1.all fontFits && t.2.all colorFits &&
  doc.all (fun g => numbersFit g.style && charFits g.char)

def fits (doc : Document) : Bool := fitsWith (tables doc) doc

/-- One entry of the font table. -/
def fontEntry (i : Nat) (name : String) : String :=
  "{\\f" ++ toString i ++ "\\fnil\\fcharset0 " ++ fontEscape name ++ ";}"

/-- One entry of the colour table. -/
def colorEntry (color : String × String) : String :=
  "\\red" ++ toString (colorComponent color.1 1) ++
    "\\green" ++ toString (colorComponent color.1 3) ++ "\\blue" ++ toString (colorComponent color.1 5) ++ ";"

/-- One entry of the expanded colour table, which also records the colour space. -/
def expandedEntry (color : String × String) : String :=
  (if color.2 == "generic" then "\\csgenericrgb" else "\\cssrgb") ++
    "\\c" ++ toString ((colorComponent color.1 1 * 100000 + 127) / 255) ++
    "\\c" ++ toString ((colorComponent color.1 3 * 100000 + 127) / 255) ++
    "\\c" ++ toString ((colorComponent color.1 5 * 100000 + 127) / 255) ++ ";"

/-- Everything before the document text. -/
def header (fonts : Array String) (colors : Array (String × String)) : String :=
  let out := "{\\rtf1\\ansi\\ansicpg1252\\deff0\\uc1{\\fonttbl"
  let out := (List.range fonts.size).foldl (fun out i => out ++ fontEntry i (fonts.getD (i) default)) out
  let out := out ++ "}{\\colortbl;"
  let out := (colors.extract 1 colors.size).foldl (fun out color => out ++ colorEntry color) out
  let out := out ++ "}{\\*\\expandedcolortbl;"
  let out := (colors.extract 1 colors.size).foldl (fun out color => out ++ expandedEntry color) out
  out ++ "}"

/-- The controls that set font, size, colour, bold, italic, strikethrough,
superscript or subscript, highlight and underline. -/
def characterControls (fonts : Array String) (colors : Array (String × String)) (s : Style) : String :=
  let fi := (fonts.findIdx? (· == s.font)).getD 0
  let ci := (colors.findIdx? (· == (s.color, s.colorSpace))).getD 0
  "\\f" ++ toString fi ++ "\\fs" ++ toString s.size ++
    "\\cf" ++ toString ci ++ "\\b" ++ (if s.bold then "1" else "0") ++
    "\\i" ++ (if s.italic then "1" else "0") ++
    "\\strike" ++ (if s.strike then "1" else "0") ++
    (if s.position == 1 then "\\super" else if s.position == 2 then "\\sub" else "\\nosupersub") ++
    "\\lwhl" ++ toString s.highlight ++
    "\\ul" ++ (if s.underline then "1" else "0") ++ " "

/-- What is written for one character: paragraph controls if it starts a
paragraph, character controls if its formatting differs from the character
before it, then the character itself. -/
def glyphText (fonts : Array String) (colors : Array (String × String))
    (previous : Option Style) (paraStart : Bool) (g : Glyph) : String :=
  (if paraStart then paragraphControls g.style else "") ++
    (if previous != some g.style then characterControls fonts colors g.style else "") ++
    (if g.char.toNat == 12 then "\\page " else escape g.char)

/-- Add one character to the output. The state is the output so far, the
formatting of the character before, and whether a paragraph starts here. -/
def bodyStep (fonts : Array String) (colors : Array (String × String))
    (state : String × Option Style × Bool) (g : Glyph) : String × Option Style × Bool :=
  (state.1 ++ glyphText fonts colors state.2.1 state.2.2 g, some g.style, g.char == '\n')

/-- The RTF file for a document, given its tables. The tables are a
parameter so that a caller that already has them need not compute them again. -/
def writeWith (t : Array String × Array (String × String)) (doc : Document) : String :=
  (doc.foldl (bodyStep t.1 t.2) (header t.1 t.2, none, true)).1 ++ "}"

def write (doc : Document) : String := writeWith (tables doc) doc

/-- `bodyStep`, keeping only the size in bytes of the output so far. -/
def sizeStep (fonts : Array String) (colors : Array (String × String))
    (state : Nat × Option Style × Bool) (g : Glyph) : Nat × Option Style × Bool :=
  (state.1 + (glyphText fonts colors state.2.1 state.2.2 g).utf8ByteSize, some g.style, g.char == '\n')

/-- The size in bytes of the RTF file, found without building the file. It
always equals `(writeWith t doc).utf8ByteSize`. -/
def writeSize (t : Array String × Array (String × String)) (doc : Document) : Nat :=
  (doc.foldl (sizeStep t.1 t.2) ((header t.1 t.2).utf8ByteSize, none, true)).1 + 1

end LeanWrite.Rtf
