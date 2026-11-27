import LeanWrite.Structure

open Lean
namespace LeanWrite.Odt

def xml (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def textXml (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := out ++ (if c == ' ' then "<text:s/>" else if c == '\t' then "<text:tab/>" else xml (String.singleton c))
  return out

def write (s : Snapshot) : Except String String := do
  unless s.annotations.isEmpty && s.styles.isEmpty && s.revisions.isEmpty && !s.tracking && s.page == ({} : PageSettings) do
    throw "The initial ODT profile supports text and formatting only. Keep structured/review documents in .leanwrite."
  let mut styles : Array Style := #[]
  for g in s.doc do
    if g.char.toNat == 12 || g.char.toNat == 65532 then throw "ODT page breaks and embedded objects are outside this profile."
    unless styles.contains g.style do styles := styles.push g.style
  let mut out := "<?xml version=\"1.0\" encoding=\"UTF-8\"?><office:document-content xmlns:office=\"urn:oasis:names:tc:opendocument:xmlns:office:1.0\" xmlns:text=\"urn:oasis:names:tc:opendocument:xmlns:text:1.0\" xmlns:style=\"urn:oasis:names:tc:opendocument:xmlns:style:1.0\" xmlns:fo=\"urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0\" office:version=\"1.3\"><office:automatic-styles>"
  for i in [:styles.size] do
    let st := styles[i]!
    -- The strict exchange profile intentionally excludes calibrated colors and
    -- paragraph metrics until their physical-unit conversion is implemented.
    unless st.colorSpace == "srgb" && st.indent == 0 && st.firstIndent == 0 && st.rightIndent == 0 && st.lineSpacing == 240 && st.lineMultiple && st.spaceBefore == 0 && st.spaceAfter == 0 do
      throw "ODT currently supports sRGB text with default paragraph spacing and indents."
    let size := toString (st.size / 2) ++ (if st.size % 2 == 1 then ".5" else "")
    let properties := "<style:text-properties fo:font-family=\"" ++ xml st.font ++ "\" fo:font-size=\"" ++ size ++ "pt\" fo:font-weight=\"" ++ (if st.bold then "bold" else "normal") ++ "\" fo:font-style=\"" ++ (if st.italic then "italic" else "normal") ++ "\" style:text-underline-style=\"" ++ (if st.underline then "solid" else "none") ++ "\"" ++ (if st.color == "auto" then "" else " fo:color=\"" ++ st.color ++ "\"") ++ "/>"
    out := out ++ s!"<style:style style:name=\"P{i}\" style:family=\"paragraph\"><style:paragraph-properties fo:text-align=\"{st.alignment}\"/>" ++ properties ++ "</style:style>" ++ s!"<style:style style:name=\"T{i}\" style:family=\"text\">" ++ properties ++ "</style:style>"
  out := out ++ "</office:automatic-styles><office:body><office:text>"
  let mut start := true
  let mut active : Option Nat := none
  for index in [:s.doc.size] do
    let g := s.doc[index]!
    let i := (styles.findIdx? (· == g.style)).getD 0
    if start then
      let mut ending := index
      while ending < s.doc.size && s.doc[ending]!.char != '\n' do ending := ending + 1
      let ps := if ending < s.doc.size then s.doc[ending]!.style else g.style
      let pi := (styles.findIdx? (· == ps)).getD i
      out := out ++ s!"<text:p text:style-name=\"P{pi}\">"
      start := false
    if g.char == '\n' then
      if active.isSome then out := out ++ "</text:span>"
      out := out ++ "</text:p>"
      active := none
      start := true
    else
      if active != some i then
        if active.isSome then out := out ++ "</text:span>"
        out := out ++ s!"<text:span text:style-name=\"T{i}\">"
        active := some i
      out := out ++ textXml (String.singleton g.char)
  if active.isSome then out := out ++ "</text:span>"
  if !start then out := out ++ "</text:p>" else out := out ++ "<text:p/>"
  return out ++ "</office:text></office:body></office:document-content>"

def tag (j : Json) : String := (j.getObjValAs? String "tag").toOption.getD ""
def children (j : Json) : Array Json := (j.getObjValAs? (Array Json) "children").toOption.getD #[]
def attr (j : Json) (key : String) : String := ((j.getObjVal? "attrs").bind (·.getObjValAs? String key)).toOption.getD ""

def checkAttrs (j : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in (← (← j.getObjVal? "attrs").getObj?).toList do
    unless allowed.contains key do throw s!"Unsupported ODT attribute: {key}."

def propertyStyle (j : Json) (style : Style) : Except String Style := do
  let mut patch : List (String × Json) := []
  for (key, value) in (← (← j.getObjVal? "attrs").getObj?).toList do
    let v ← value.getStr?
    match key with
    | "fo:font-family" => patch := ("font", toJson v) :: patch
    | "fo:font-size" =>
      unless v.endsWith "pt" do throw "ODT font sizes must use points."
      let n := (v.dropEnd 2).toString
      let parts := n.splitOn "."
      let some whole := parts[0]!.toNat? | throw "Invalid ODT font size."
      let fraction := if parts.length == 1 then 0 else if parts.length == 2 && parts[1]! == "5" then 1 else if parts.length == 2 && parts[1]! == "0" then 0 else 999
      if fraction == 999 then throw "ODT font sizes must be half-point increments."
      patch := ("size", toJson (whole * 2 + fraction)) :: patch
    | "fo:font-weight" =>
      unless ["bold", "normal"].contains v do throw "Unsupported ODT font weight."
      patch := ("bold", toJson (v == "bold")) :: patch
    | "fo:font-style" =>
      unless ["italic", "normal"].contains v do throw "Unsupported ODT font style."
      patch := ("italic", toJson (v == "italic")) :: patch
    | "style:text-underline-style" =>
      unless ["solid", "none"].contains v do throw "Unsupported ODT underline."
      patch := ("underline", toJson (v == "solid")) :: patch
    | "fo:color" => patch := ("color", toJson v) :: patch
    | "fo:text-align" => patch := ("alignment", toJson (if v == "start" then "left" else if v == "end" then "right" else v)) :: patch
    | _ => throw s!"Unsupported ODT style property: {key}."
  let s ← inlinePatch style (Json.mkObj patch)
  paragraphPatch s (Json.mkObj patch)

def collectStyles (nodes : Array Json) : Except String (Array (String × Style)) := do
  let mut result := #[]
  for n in nodes do
    checkAttrs n ["style:name", "style:family"]
    unless tag n == "style:style" do throw s!"Unsupported ODT style element: {tag n}."
    unless attr n "style:parent-style-name" == "" do throw "ODT inherited named styles are not yet supported."
    unless ["paragraph", "text"].contains (attr n "style:family") do throw "Unsupported ODT style family."
    let mut style : Style := {}
    for p in children n do
      unless ["style:text-properties", "style:paragraph-properties"].contains (tag p) do throw s!"Unsupported ODT property group: {tag p}."
      style ← propertyStyle p style
    result := result.push (attr n "style:name", style)
  return result

def lookupStyle (styles : Array (String × Style)) (name : String) (fallback : Style) : Except String Style := do
  if name.isEmpty then return fallback
  let some pair := styles.find? (·.1 == name) | throw s!"ODT references an unknown style: {name}."
  return pair.2

def inlineContent (fuel : Nat) (nodes : Array Json) (styles : Array (String × Style)) (style : Style) : Except String Document := do
  match fuel with
  | 0 => throw "ODT text nesting exceeds 64 levels."
  | fuel + 1 =>
    let mut doc := #[]
    for n in nodes do
      match n with
      | .str text => doc := doc ++ textDocument text style
      | _ =>
        checkAttrs n (if tag n == "text:span" then ["text:style-name"] else if tag n == "text:s" then ["text:c"] else [])
        match tag n with
        | "text:span" => doc := doc ++ (← inlineContent fuel (children n) styles (copyParagraph (← lookupStyle styles (attr n "text:style-name") style) style))
        | "text:s" =>
          let count := if (attr n "text:c").isEmpty then 1 else ((attr n "text:c").toNat?).getD 100001
          if count > maxCharacters then throw "ODT space count exceeds the document limit."
          doc := doc ++ textDocument (String.ofList (List.replicate count ' ')) style
        | "text:tab" => doc := doc.push ⟨'\t', style⟩
        | _ => throw s!"Unsupported ODT text element: {tag n}."
      if doc.size > maxCharacters then throw "ODT document exceeds 100,000 characters."
    return doc

def read (root : Json) : Except String Document := do
  checkAttrs root ["office:version"]
  unless tag root == "office:document-content" do throw "ODT content.xml has an invalid root."
  let mut styles := #[]
  let mut paragraphs := #[]
  for n in children root do
    checkAttrs n []
    match tag n with
    | "office:automatic-styles" => styles ← collectStyles (children n)
    | "office:body" =>
      let body := children n
      unless body.size == 1 && tag body[0]! == "office:text" do throw "ODT body is not a text document."
      paragraphs := children body[0]!
    | _ => throw s!"Unsupported ODT content group: {tag n}."
  let mut doc : Document := #[]
  for i in [:paragraphs.size] do
    let p := paragraphs[i]!
    checkAttrs p ["text:style-name"]
    unless tag p == "text:p" do throw s!"Unsupported ODT paragraph/structure: {tag p}."
    let style ← lookupStyle styles (attr p "text:style-name") {}
    doc := doc ++ (← inlineContent 64 (children p) styles style)
    if i + 1 < paragraphs.size then doc := doc.push ⟨'\n', style⟩
    if doc.size > maxCharacters then throw "ODT document exceeds 100,000 characters."
  checkText (plainText doc)
  return normalizeParagraphs doc
end LeanWrite.Odt
