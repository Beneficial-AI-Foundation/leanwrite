import LeanWrite.Document

namespace LeanWrite.Rtf

def maxBytes : Nat := 2000000

-- Input is a byte-preserving Latin-1 string supplied by the platform adapter.
-- The supported document encoding is Windows-1252 plus RTF UTF-16 escapes.
def cp1252 (n : Nat) : Except String Char := do
  let table := #[0x20ac,0,0x201a,0x0192,0x201e,0x2026,0x2020,0x2021,
    0x02c6,0x2030,0x0160,0x2039,0x0152,0,0x017d,0,
    0,0x2018,0x2019,0x201c,0x201d,0x2022,0x2013,0x2014,
    0x02dc,0x2122,0x0161,0x203a,0x0153,0,0x017e,0x0178]
  let k := if n ≥ 128 && n < 160 then table[n - 128]! else n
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
  highSurrogate : Option Nat := none
  highStyle : Style := {}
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
  String.ofList [digits[n / 16 % 16]!, digits[n % 16]!]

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
  return p.colors[n.toNat]!

def paragraphFrom (target source : Style) : Style :=
  { target with
    alignment := source.alignment
    indent := source.indent
    firstIndent := source.firstIndent
    rightIndent := source.rightIndent
    lineSpacing := source.lineSpacing
    lineMultiple := source.lineMultiple
    spaceBefore := source.spaceBefore
    spaceAfter := source.spaceAfter }

def flushParagraph (p : Parser) (style : Style) : Parser := Id.run do
  let mut doc := p.doc
  for i in [p.paragraphStart:doc.size] do
    let g := doc[i]!
    doc := doc.set! i { g with style := paragraphFrom g.style style }
  return { p with doc, paragraphStart := doc.size }

def paragraph (p : Parser) (style : Style) : Parser :=
  -- Defer propagation until the paragraph ends. Each glyph is visited once,
  -- avoiding repeated whole-paragraph rewrites for adversarial control runs.
  { p with scope := { p.scope with style }, paragraphStyle := style }

def emit (p : Parser) (c : Char) : Except String Parser := do
  if p.scope.skip && !p.scope.fontTable then return p
  if p.fallback > 0 then return { p with fallback := p.fallback - 1 }
  if p.highSurrogate.isSome then throw "Incomplete Unicode surrogate pair."
  if p.scope.fontTable then
    unless p.fontId.isSome do
      if c == ' ' || c == '\t' then return p
      throw "Font name without a font index."
    if p.fontName.length ≥ 128 then throw "Font name is too long."
    return { p with fontName := p.fontName.push c }
  unless p.scope.defaultTabs == 0 || p.scope.defaultTabs == 12 do
    throw "Custom tab stops are not supported."
  if p.doc.size ≥ maxCharacters then throw "Document exceeds 100,000 characters."
  if c.toNat < 32 && c != '\n' && c != '\t' && c.toNat != 12 then throw "Unsupported text control character."
  let style := { p.scope.style with font := ← fontName p }
  unless style.indent ≥ 0 && style.indent + style.firstIndent ≥ 0 do
    throw "Paragraph indentation outside the writing area is not supported."
  unless !style.underline || p.scope.underlineColor.1 == "auto" || p.scope.underlineColor == (style.color, style.colorSpace) do
    throw "An underline color different from the text color is not supported."
  let p := { p with doc := p.doc.push ⟨c, style⟩, paragraphStyle := style }
  return if c == '\n' then flushParagraph p style else p

def unicode (p : Parser) (n : Int) : Except String Parser := do
  if p.scope.skip && !p.scope.fontTable then return p
  if n < -32768 || n > 65535 then throw "Unicode escape is outside the UTF-16 range."
  let unit := (if n < 0 then n + 65536 else n).toNat
  let mut p := { p with fallback := 0 }
  if unit ≥ 0xd800 && unit ≤ 0xdbff then
    if p.highSurrogate.isSome then throw "Two high Unicode surrogates."
    return { p with highSurrogate := some unit, highStyle := p.scope.style, fallback := p.scope.uc }
  else if unit ≥ 0xdc00 && unit ≤ 0xdfff then
    let some hi := p.highSurrogate | throw "Low Unicode surrogate without a high surrogate."
    if p.highStyle != p.scope.style then throw "Formatting splits a Unicode surrogate pair."
    p := { p with highSurrogate := none }
    p ← emit p (Char.ofNat (0x10000 + (hi - 0xd800) * 1024 + unit - 0xdc00))
  else
    p ← emit p (Char.ofNat unit)
  return { p with fallback := p.scope.uc }

def number (n : Option Int) : Except String Int :=
  match n with
  | some v => .ok v
  | none => .error "Missing RTF control parameter."

def finishFont (p : Parser) : Except String Parser := do
  let some id := p.fontId | throw "Font table entry lacks an index."
  let name := p.fontName.trimAscii.toString
  if name.isEmpty then throw "Font table entry lacks a name."
  if name.toList.any (fun c => c.toNat < 32) then throw "Control character in font name."
  if p.fonts.any (fun entry => entry.1 == id) then throw "Duplicate font index."
  if p.fonts.size ≥ 256 then throw "Font table exceeds 256 fonts."
  return { p with fonts := p.fonts.push (id, name), fontId := none, fontName := "" }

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
  let p := { p with scope := { p.scope with start := false } }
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

def finishExpandedColor (p : Parser) : Except String Parser := do
  unless p.expandedIndex < p.colors.size do throw "Expanded color table has too many entries."
  let mut entry := p.colors[p.expandedIndex]!
  if !p.expandedMode.isEmpty then
    if p.expandedMode == "csgray" then
      unless p.expandedComponents.size == 1 && (p.expandedComponents[0]! == 0 || p.expandedComponents[0]! == 100000) do
        throw "Only black and white grayscale entries are supported."
      entry := (if p.expandedComponents[0]! == 0 then "#000000" else "#ffffff", "srgb")
    else
      unless p.expandedComponents.size == 3 do throw "Expanded RGB color needs three components."
      let bytes := p.expandedComponents.map (fun n => (n * 255 + 50000) / 100000)
      let color := "#" ++ hexByte bytes[0]! ++ hexByte bytes[1]! ++ hexByte bytes[2]!
      entry := (color, if p.expandedMode == "cssrgb" then "srgb" else "generic")
  else unless p.expandedComponents.isEmpty do throw "Expanded color has no color-space declaration."
  if p.expandedName.trimAscii.toString == "textColor" then entry := ("auto", "srgb")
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

def read (input : String) : Except String Document := do
  if input.utf8ByteSize > maxBytes then throw "RTF input exceeds 2 MB."
  unless input.startsWith "{\\rtf1" do throw "This file is not an RTF 1 document."
  let chars := input.toList.toArray
  let mut p : Parser := {}
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    i := i + 1
    if p.closed then
      unless c == '\r' || c == '\n' || c == ' ' || c == '\t' do throw "Content after the RTF root group."
      continue
    if c == '{' then
      if p.stack.length ≥ 128 then throw "RTF nesting exceeds 128 groups."
      if p.highSurrogate.isSome then throw "Group boundary splits a Unicode surrogate pair."
      p := { p with
        stack := p.scope :: p.stack
        scope := { p.scope with start := true, starred := false }
        fallback := 0 }
    else if c == '}' then
      if p.highSurrogate.isSome then throw "Incomplete Unicode surrogate pair."
      match p.stack with
      | [] => throw "Unmatched closing RTF brace."
      | s :: rest =>
        if p.scope.fontTable && !s.fontTable && p.fontId.isSome then throw "Unterminated font name."
        if p.scope.expandedColorTable && !s.expandedColorTable then
          unless p.expandedMode.isEmpty && p.expandedName.isEmpty && p.expandedComponents.isEmpty && p.expandedIndex == p.colors.size do
            throw "Incomplete expanded color table."
        p := { p with scope := s, stack := rest, closed := rest.isEmpty, fallback := 0 }
    else if c == '\r' || c == '\n' then pure ()
    else if c != '\\' then
      if p.scope.expandedColorTable then
        if c == ';' then p ← finishExpandedColor p
        else if p.captureColorName then
          if p.expandedName.length ≥ 128 then throw "Expanded color name is too long."
          p := { p with expandedName := p.expandedName.push c }
        else unless c == ' ' || c == '\t' do throw "Invalid expanded color table text."
        continue
      if p.scope.colorTable then
        if c == ';' then
          let color := if p.explicitColor then "#" ++ hexByte p.red ++ hexByte p.green ++ hexByte p.blue else "auto"
          if p.colors.size ≥ 256 then throw "Color table exceeds 256 entries."
          p := { p with colors := p.colors.push (color, if color == "auto" then "srgb" else "generic"), red := 0, green := 0, blue := 0, explicitColor := false }
        else unless c == ' ' || c == '\t' do throw "Invalid color table text."
        continue
      if p.scope.fontTable && c == ';' && p.fallback == 0 then
        p ← finishFont p
        continue
      if c.toNat > 255 then throw "RTF must use Unicode escapes for non-ANSI characters."
      if p.fallback > 0 then p := { p with fallback := p.fallback - 1 }
      else p ← emit p (← cp1252 c.toNat)
      p := { p with scope := { p.scope with start := false } }
    else
      if i ≥ chars.size then throw "Truncated RTF escape."
      let next := chars[i]!
      i := i + 1
      if p.fallback > 0 && !(next.isAlpha && next.toNat < 128) && next != '\'' then
        p := { p with fallback := p.fallback - 1 }
        continue
      if next.isAlpha && next.toNat < 128 then
        let mut letters := [next]
        while i < chars.size && chars[i]!.isAlpha && chars[i]!.toNat < 128 do
          letters := chars[i]! :: letters
          i := i + 1
          if letters.length > 64 then throw "RTF control word is too long."
        let word := String.ofList letters.reverse
        let mut negative := false
        if i < chars.size && chars[i]! == '-' then
          negative := true
          i := i + 1
        let mut n : Nat := 0
        let mut digits := 0
        while i < chars.size && chars[i]!.isDigit do
          n := n * 10 + chars[i]!.toNat - 48
          digits := digits + 1
          i := i + 1
          if digits > 10 then throw "RTF parameter is too large."
        if negative && digits == 0 then throw "Missing negative RTF parameter."
        let param := if digits == 0 then none else some (if negative then -(Int.ofNat n) else Int.ofNat n)
        if i < chars.size && chars[i]! == ' ' then i := i + 1
        p ← control p word param
      else if next == '\'' then
        if i + 1 ≥ chars.size then throw "Truncated hexadecimal RTF escape."
        let some a := hexDigit chars[i]! | throw "Invalid hexadecimal RTF escape."
        let some b := hexDigit chars[i + 1]! | throw "Invalid hexadecimal RTF escape."
        i := i + 2
        if p.fallback > 0 then p := { p with fallback := p.fallback - 1 }
        else p ← emit p (← cp1252 (a * 16 + b))
      else if next == '*' then
        unless p.scope.start do throw "Misplaced RTF destination marker."
        p := { p with scope := { p.scope with starred := true } }
      else if next == '\\' || next == '{' || next == '}' then p ← emit p next
      else if next == '~' then p ← emit p '\u00a0'
      else if next == '\n' || next == '\r' then p ← emit p '\n'
      else if p.scope.skip && !p.scope.fontTable then pure ()
      else throw "Unsupported RTF control symbol."
  unless p.closed && p.stack.isEmpty && p.header do throw "Unclosed or invalid RTF document."
  p := flushParagraph p p.paragraphStyle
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
    "\\sl" ++ toString s.lineSpacing ++ "\\slmult" ++ (if s.lineMultiple then "1" else "0") ++ " "

def fontEscape (name : String) : String :=
  String.join (name.toList.map fun c => if c == ';' then unicodeEscape 59 else escape c)

def colorComponent (color : String) (index : Nat) : Nat :=
  let cs := color.toList.toArray
  (hexDigit cs[index]!).getD 0 * 16 + (hexDigit cs[index + 1]!).getD 0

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

def write (doc : Document) : String := Id.run do
  let mut fonts : Array String := #["Helvetica"]
  let mut colors : Array (String × String) := #[("auto", "srgb")]
  for g in doc do
    unless fonts.contains g.style.font do fonts := fonts.push g.style.font
    unless colors.contains (g.style.color, g.style.colorSpace) do colors := colors.push (g.style.color, g.style.colorSpace)
  let mut out := "{\\rtf1\\ansi\\ansicpg1252\\deff0\\uc1{\\fonttbl"
  for i in [:fonts.size] do
    out := out ++ "{\\f" ++ toString i ++ "\\fnil\\fcharset0 " ++ fontEscape fonts[i]! ++ ";}"
  out := out ++ "}{\\colortbl;"
  for color in colors.extract 1 colors.size do
    out := out ++ "\\red" ++ toString (colorComponent color.1 1) ++
      "\\green" ++ toString (colorComponent color.1 3) ++ "\\blue" ++ toString (colorComponent color.1 5) ++ ";"
  out := out ++ "}{\\*\\expandedcolortbl;"
  for color in colors.extract 1 colors.size do
    out := out ++ (if color.2 == "generic" then "\\csgenericrgb" else "\\cssrgb")
    for index in #[1,3,5] do
      out := out ++ "\\c" ++ toString ((colorComponent color.1 index * 100000 + 127) / 255)
    out := out ++ ";"
  out := out ++ "}"
  let mut previous : Option Style := none
  let mut paraStart := true
  for g in doc do
    if paraStart then out := out ++ paragraphControls g.style
    if previous != some g.style then
      let fi := (fonts.findIdx? (· == g.style.font)).getD 0
      let ci := (colors.findIdx? (· == (g.style.color, g.style.colorSpace))).getD 0
      out := out ++ "\\f" ++ toString fi ++ "\\fs" ++ toString g.style.size ++
        "\\cf" ++ toString ci ++ "\\b" ++ (if g.style.bold then "1" else "0") ++
        "\\i" ++ (if g.style.italic then "1" else "0") ++
        "\\ul" ++ (if g.style.underline then "1" else "0") ++ " "
      previous := some g.style
    out := out ++ (if g.char.toNat == 12 then "\\page " else escape g.char)
    paraStart := g.char == '\n'
  return out ++ "}"

end LeanWrite.Rtf
