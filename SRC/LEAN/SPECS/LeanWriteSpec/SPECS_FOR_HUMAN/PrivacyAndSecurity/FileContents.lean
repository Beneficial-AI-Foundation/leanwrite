import LeanWrite

/-!
Primary root specifications: FileContents.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
A saved LeanWrite file holds only the listed content. The file is computed from seven things and nothing else: the text with its formatting, the page settings, the attached items (comments, bookmarks and the like), the named styles, whether Track Changes is on, the tracked changes not yet accepted or rejected, and the counter used to number attached items. Two documents that agree on these seven give the same file. So the cursor position, the formatting chosen for the next typed text, the Undo history, the clipboard and the preferences cannot be in it. That the file gives each of the seven back when opened is the specification `save_and_reopen_loses_nothing`.
-/
def file_holds_only_the_listed_content : Prop :=
  ∀ (s t : Snapshot), s.doc = t.doc → s.page = t.page → s.annotations = t.annotations →
    s.styles = t.styles → s.tracking = t.tracking → s.nextId = t.nextId → s.revisions = t.revisions →
    nativeFile s = nativeFile t

/-- The nodes contain a span, which contains a span, and so on, `depth` spans deep. -/
def nestedSpans : Nat → Array Lean.Json → Prop
  | 0, _ => True
  | depth + 1, nodes => ∃ n ∈ nodes.toList, Odt.tag n = "text:span" ∧ nestedSpans depth (Odt.children n)

/--PRIMARY SPEC
Nesting limits are enforced. The RTF reader refuses to open a group when 128 groups are already open. The ODT reader allows a fixed number of nesting levels for the text of a paragraph, and refuses the text whenever it contains spans nested that many deep; the engine reads every paragraph with 64 levels, so a paragraph holding 64 spans one inside another is always refused. Not proved here: how long reading takes.
-/
def nesting_limits_are_enforced : Prop :=
  (∀ (p : Rtf.Parser), p.stack.length ≥ 128 →
    Rtf.step p .openGroup = .error "RTF nesting exceeds 128 groups.") ∧
  (∀ (levels : Nat) (nodes : Array Lean.Json) (styles : Array (String × Style)) (style : Style),
    nestedSpans levels nodes → ∃ message, Odt.inlineContent levels nodes styles style = .error message)

/--PRIMARY SPEC
Text cannot add structure to an ODT file. The ODT writer passes every font name and alignment name through one escaping function, and its output never contains a less-than sign, a greater-than sign or a double quote, whatever the text. Each character of document text is written as the element for a space, the element for a tab, or that same escaped form of the character. So text cannot open or close an XML element or end an attribute. That the writer uses these two functions at every place where text enters the file is `odt_file_is_built_from_escaped_text`.
-/
def odt_text_is_escaped : Prop :=
  (∀ (s : String) (c : Char), c ∈ (Odt.xml s).toList → c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"') ∧
  (∀ (s : String), Odt.textXml s = String.join (s.toList.map fun c =>
    if c = ' ' then "<text:s/>" else if c = '\t' then "<text:tab/>" else Odt.xml (String.singleton c)))

/--PRIMARY SPEC
Text cannot add structure to an RTF file. This holds for every document, with no conditions. The RTF writer writes each character of text in one of six ways: a newline as the paragraph command; a tab as the tab command; a backslash or a brace with a backslash put in front of it; any other printable ASCII character as itself; and every other character as one or two Unicode escapes, each of which is a backslash, the letter u, a whole number and a question mark. So a brace or backslash in the text never reaches the file without a backslash in front of it. What is written for a character is its paragraph commands if it starts a paragraph, its character commands if its formatting changed, and then that escaped form (or the page-break command). A font name is written the same way, character by character, with a semicolon written as a Unicode escape. Not proved here: a statement about the whole file, such as that its braces balance; for documents that meet the conditions of `rtf_export_reads_back` that follows from reading the file back.
-/
def rtf_text_is_escaped : Prop :=
  (∀ c : Char,
    Rtf.escape c = "\\par\n" ∨ Rtf.escape c = "\\tab " ∨
    ((c = '\\' ∨ c = '{' ∨ c = '}') ∧ Rtf.escape c = "\\".push c) ∨
    (c ≠ '\\' ∧ c ≠ '{' ∧ c ≠ '}' ∧ 32 ≤ c.toNat ∧ c.toNat < 127 ∧ Rtf.escape c = String.singleton c) ∨
    (∃ n, Rtf.escape c = Rtf.unicodeEscape n) ∨
    (∃ n m, Rtf.escape c = Rtf.unicodeEscape n ++ Rtf.unicodeEscape m)) ∧
  (∀ n : Nat, Rtf.unicodeEscape n =
    "\\u" ++ toString (if n ≥ 32768 then Int.ofNat n - 65536 else Int.ofNat n) ++ "?") ∧
  (∀ (fonts : Array String) (colors : Array (String × String)) (previous : Option Style) (paraStart : Bool)
      (g : Glyph), Rtf.glyphText fonts colors previous paraStart g =
    (if paraStart then Rtf.paragraphControls g.style else "") ++
    (if previous != some g.style then Rtf.characterControls fonts colors g.style else "") ++
    (if g.char.toNat == 12 then "\\page " else Rtf.escape g.char)) ∧
  (∀ name : String, Rtf.fontEscape name =
    String.join (name.toList.map fun c => if c == ';' then Rtf.unicodeEscape 59 else Rtf.escape c))

/--PRIMARY SPEC
Every piece of an ODT file is fixed text, a number, or escaped text. Whenever the ODT writer produces a file, the file is exactly: a fixed header; two style definitions for each formatting the document uses; a fixed line; what each character of the document adds, in order; and a fixed ending. A style definition consists of fixed text, whole numbers, and the font name, the alignment name and the colour, each passed through the escaping function `Odt.xml`. What a character adds is some of four tags (open paragraph, open run, close run, close paragraph), which contain only fixed text and a whole number, followed for every character except a paragraph end by the character itself in the escaped form `Odt.textXml`. Together with `odt_text_is_escaped` this says no text from the document reaches the file unescaped. Not proved: that the result is a valid ODT file.
-/
def odt_file_is_built_from_escaped_text : Prop :=
  (∀ (s : Snapshot) (text : String), Odt.write s = .ok text →
    let styles := Odt.stylesOf s.doc
    let body := (List.range s.doc.size).foldl (Odt.bodyStep s.doc styles)
      (Odt.header ++ String.join ((List.range styles.size).map fun i => Odt.styleEntry i (styles.getD i default)) ++
        "</office:automatic-styles><office:body><office:text>", true, none)
    text = (if body.2.2.isSome then body.1 ++ "</text:span>" else body.1) ++
      (if body.2.1 then "<text:p/>" else "</text:p>") ++ "</office:text></office:body></office:document-content>") ∧
  (∀ (i : Nat) (st : Style),
    let properties := "<style:text-properties fo:font-family=\"" ++ Odt.xml st.font ++ "\" fo:font-size=\"" ++
      (toString (st.size / 2) ++ (if st.size % 2 == 1 then ".5" else "")) ++ "pt\" fo:font-weight=\"" ++
      (if st.bold then "bold" else "normal") ++ "\" fo:font-style=\"" ++ (if st.italic then "italic" else "normal") ++
      "\" style:text-underline-style=\"" ++ (if st.underline then "solid" else "none") ++
      "\" style:text-line-through-style=\"" ++ (if st.strike then "solid" else "none") ++
      "\" style:text-position=\"" ++
      (if st.position == 1 then "super 58%" else if st.position == 2 then "sub 58%" else "0% 100%") ++
      "\" fo:background-color=\"" ++ highlightColors.getD st.highlight "transparent" ++ "\"" ++
      (if st.color == "auto" then "" else " fo:color=\"" ++ Odt.xml st.color ++ "\"") ++ "/>"
    Odt.styleEntry i st =
      "<style:style style:name=\"P" ++ toString i ++
      "\" style:family=\"paragraph\"><style:paragraph-properties fo:text-align=\"" ++ Odt.xml st.alignment ++ "\"/>" ++
      properties ++ "</style:style>" ++ ("<style:style style:name=\"T" ++ toString i ++ "\" style:family=\"text\">") ++
      properties ++ "</style:style>") ∧
  (∀ n : Nat, Odt.paragraphOpen n = "<text:p text:style-name=\"P" ++ toString n ++ "\">" ∧
    Odt.spanOpen n = "<text:span text:style-name=\"T" ++ toString n ++ "\">") ∧
  (∀ (doc : Document) (styles : Array Style) (state : String × Bool × Option Nat) (index : Nat),
    ∃ tags : List String,
      (∀ t ∈ tags, t = "</text:span>" ∨ t = "</text:p>" ∨ ∃ n, t = Odt.paragraphOpen n ∨ t = Odt.spanOpen n) ∧
      ((Odt.bodyStep doc styles state index).1 = state.1 ++ String.join tags ∨
       (Odt.bodyStep doc styles state index).1 =
         state.1 ++ String.join tags ++ Odt.textXml (String.singleton (doc.getD index default).char)))

end LeanWrite.Spec
