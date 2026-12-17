import LeanWrite.Structure

open Lean
namespace LeanWrite.Odt

/-- One character as it is written inside XML text or an attribute value:
the four characters with a meaning in XML are replaced by their entities. -/
def xmlChar (c : Char) : String :=
  if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;"
  else if c == '"' then "&quot;" else String.singleton c

/-- Text made safe for XML, character by character. -/
def xml (s : String) : String := String.join (s.toList.map xmlChar)

/-- One character of document text as ODT writes it. -/
def textChar (c : Char) : String :=
  if c == ' ' then "<text:s/>" else if c == '\t' then "<text:tab/>" else xmlChar c

def textXml (s : String) : String := String.join (s.toList.map textChar)

/-- The different formattings a document uses, in order of first use. -/
def stylesOf (doc : Document) : Array Style :=
  doc.foldl (fun styles g => if styles.contains g.style then styles else styles.push g.style) #[]

/-- Formatting this ODT profile can carry: sRGB colour, default spacing and indents. -/
def styleFits (st : Style) : Bool :=
  st.colorSpace == "srgb" && st.indent == 0 && st.firstIndent == 0 && st.rightIndent == 0 && st.lineSpacing == 240 && st.lineMultiple && st.spaceBefore == 0 && st.spaceAfter == 0 && st.list == 0

/-- Everything before the style definitions. It is fixed text. -/
def header : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?><office:document-content xmlns:office=\"urn:oasis:names:tc:opendocument:xmlns:office:1.0\" xmlns:text=\"urn:oasis:names:tc:opendocument:xmlns:text:1.0\" xmlns:style=\"urn:oasis:names:tc:opendocument:xmlns:style:1.0\" xmlns:fo=\"urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0\" office:version=\"1.3\"><office:automatic-styles>"

/-- The two style definitions written for formatting number `i`. The font
name and the alignment name are the only text taken from the document, and
both go through `xml`. -/
def styleEntry (i : Nat) (st : Style) : String :=
  let size := toString (st.size / 2) ++ (if st.size % 2 == 1 then ".5" else "")
  let properties := "<style:text-properties fo:font-family=\"" ++ xml st.font ++ "\" fo:font-size=\"" ++ size ++ "pt\" fo:font-weight=\"" ++ (if st.bold then "bold" else "normal") ++ "\" fo:font-style=\"" ++ (if st.italic then "italic" else "normal") ++ "\" style:text-underline-style=\"" ++ (if st.underline then "solid" else "none") ++ "\" style:text-line-through-style=\"" ++ (if st.strike then "solid" else "none") ++ "\" style:text-position=\"" ++ (if st.position == 1 then "super 58%" else if st.position == 2 then "sub 58%" else "0% 100%") ++ "\" fo:background-color=\"" ++ highlightColors.getD st.highlight "transparent" ++ "\"" ++ (if st.color == "auto" then "" else " fo:color=\"" ++ xml st.color ++ "\"") ++ "/>"
  s!"<style:style style:name=\"P{i}\" style:family=\"paragraph\"><style:paragraph-properties fo:text-align=\"{xml st.alignment}\"/>" ++ properties ++ "</style:style>" ++ s!"<style:style style:name=\"T{i}\" style:family=\"text\">" ++ properties ++ "</style:style>"

/-- The tag that opens a paragraph with paragraph style number `pi`. -/
def paragraphOpen (pi : Nat) : String := s!"<text:p text:style-name=\"P{pi}\">"

/-- The tag that opens a run of text with text style number `i`. -/
def spanOpen (i : Nat) : String := s!"<text:span text:style-name=\"T{i}\">"

/-- Add character number `index` to the output. The state is the output so
far, whether a paragraph starts here, and the style number of the open run. -/
def bodyStep (doc : Document) (styles : Array Style) (state : String × Bool × Option Nat) (index : Nat) :
    String × Bool × Option Nat :=
  let g := doc.getD index default
  let i := (styles.findIdx? (· == g.style)).getD 0
  let opened := if state.2.1 then
      let ending := lineEnd doc index
      let ps := if ending < doc.size then (doc.getD ending default).style else g.style
      state.1 ++ paragraphOpen ((styles.findIdx? (· == ps)).getD i)
    else state.1
  let closed := if state.2.2.isSome then opened ++ "</text:span>" else opened
  if g.char == '\n' then (closed ++ "</text:p>", true, none)
  else ((if state.2.2 != some i then closed ++ spanOpen i else opened) ++ textXml (String.singleton g.char), false, some i)

def write (s : Snapshot) : Except String String :=
  if !(s.annotations.isEmpty && s.styles.isEmpty && s.revisions.isEmpty && !s.tracking && s.page == ({} : PageSettings)) then
    throw "The initial ODT profile supports text and formatting only. Keep structured/review documents in .leanwrite."
  else if s.doc.any (fun g => g.char.toNat == 12 || g.char.toNat == 65532) then
    throw "ODT page breaks and embedded objects are outside this profile."
  else
    let styles := stylesOf s.doc
    if !styles.all styleFits then throw "ODT currently supports sRGB text with default paragraph spacing and indents."
    else
      let body := (List.range s.doc.size).foldl (bodyStep s.doc styles)
        (header ++ String.join ((List.range styles.size).map fun i => styleEntry i (styles.getD i default)) ++
          "</office:automatic-styles><office:body><office:text>", true, none)
      pure ((if body.2.2.isSome then body.1 ++ "</text:span>" else body.1) ++
        (if !body.2.1 then "</text:p>" else "<text:p/>") ++ "</office:text></office:body></office:document-content>")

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
      let some whole := (parts.getD (0) default).toNat? | throw "Invalid ODT font size."
      let fraction := if parts.length == 1 then 0 else if parts.length == 2 && (parts.getD (1) default) == "5" then 1 else if parts.length == 2 && (parts.getD (1) default) == "0" then 0 else 999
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
    | "style:text-line-through-style" =>
      unless ["solid", "none"].contains v do throw "Unsupported ODT strikethrough."
      patch := ("strike", toJson (v == "solid")) :: patch
    | "style:text-position" =>
      unless ["super 58%", "sub 58%", "0% 100%"].contains v do throw "Unsupported ODT text position."
      patch := ("position", toJson (if v == "super 58%" then 1 else if v == "sub 58%" then 2 else 0 : Nat)) :: patch
    | "fo:background-color" =>
      match highlightColors.findIdx? (· == v) with
      | some i => patch := ("highlight", toJson i) :: patch
      | none => throw "Unsupported ODT highlight colour."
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

/-- The text of one node inside a paragraph: a piece of text, a span (whose
content is read by `recur`), a run of spaces or a tab. -/
def inlineNode (recur : Array Json → Style → Except String Document) (styles : Array (String × Style))
    (style : Style) (n : Json) : Except String Document := do
  match n with
  | .str text => return textDocument text style
  | _ =>
    checkAttrs n (if tag n == "text:span" then ["text:style-name"] else if tag n == "text:s" then ["text:c"] else [])
    match tag n with
    | "text:span" => recur (children n) (copyParagraph (← lookupStyle styles (attr n "text:style-name") style) style)
    | "text:s" =>
      let count := if (attr n "text:c").isEmpty then 1 else ((attr n "text:c").toNat?).getD 100001
      if count > maxCharacters then throw "ODT space count exceeds the document limit."
      return textDocument (String.ofList (List.replicate count ' ')) style
    | "text:tab" => return #[⟨'\t', style⟩]
    | _ => throw s!"Unsupported ODT text element: {tag n}."

/-- Read the nodes one after another, adding the text of each to `doc`. -/
def inlineList (recur : Array Json → Style → Except String Document) (styles : Array (String × Style))
    (style : Style) : List Json → Document → Except String Document
  | [], doc => pure doc
  | n :: rest, doc => do
    let doc := doc ++ (← inlineNode recur styles style n)
    if doc.size > maxCharacters then throw "ODT document exceeds 10 million characters."
    inlineList recur styles style rest doc

/-- The text inside a paragraph or span. `fuel` is the number of nesting
levels still allowed: each span inside uses one. -/
def inlineContent : Nat → Array Json → Array (String × Style) → Style → Except String Document
  | 0, _, _, _ => throw "ODT text nesting exceeds 64 levels."
  | fuel + 1, nodes, styles, style =>
    inlineList (fun inner innerStyle => inlineContent fuel inner styles innerStyle) styles style nodes.toList #[]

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
      unless body.size == 1 && tag (body.getD (0) default) == "office:text" do throw "ODT body is not a text document."
      paragraphs := children (body.getD (0) default)
    | _ => throw s!"Unsupported ODT content group: {tag n}."
  let mut doc : Document := #[]
  for i in [:paragraphs.size] do
    let p := (paragraphs.getD (i) default)
    checkAttrs p ["text:style-name"]
    unless tag p == "text:p" do throw s!"Unsupported ODT paragraph/structure: {tag p}."
    let style ← lookupStyle styles (attr p "text:style-name") {}
    doc := doc ++ (← inlineContent 64 (children p) styles style)
    if i + 1 < paragraphs.size then doc := doc.push ⟨'\n', style⟩
    if doc.size > maxCharacters then throw "ODT document exceeds 10 million characters."
  checkText (plainText doc)
  return normalizeParagraphs doc
end LeanWrite.Odt
