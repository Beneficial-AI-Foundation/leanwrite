import LeanWrite
import LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Editing

/-!
Primary root specifications: Formatting.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary: a character together with its paragraph
-- settings (alignment, indents, spacing, list kind and level), leaving out the character formatting.
abbrev paragraphPart (g : Glyph) : Char × String × Int × Int × Nat × Nat × Bool × Nat × Nat × Nat :=
  (g.char, g.style.alignment, g.style.indent, g.style.firstIndent, g.style.rightIndent,
    g.style.lineSpacing, g.style.lineMultiple, g.style.spaceBefore, g.style.spaceAfter, g.style.list)

/--PRIMARY SPEC
List commands never change the text. A successful list command (make the selected paragraphs bulleted or numbered items, move them a level deeper or shallower, or make them ordinary paragraphs again) leaves every character of the document and the character count exactly as they were. The selection, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged too. Bullets and numbers are not characters of the document: `listMarkers` works them out from each paragraph's list setting whenever the document is shown, so renumbering a list cannot alter the text. This statement does not say which paragraphs get which bullet or number.
-/
def list_commands_never_change_the_text : Prop :=
  ∀ (e next : State) (kind : String)
    (_h : e.setList kind = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char) ∧ next.now.doc.size = e.now.doc.size ∧
    next.now.first = e.now.first ∧ next.now.last = e.now.last ∧
    next.now.annotations = e.now.annotations ∧ next.now.revisions = e.now.revisions ∧
    next.now.page = e.now.page ∧ next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking

/--PRIMARY SPEC
Successfully applying a saved set of formatting choices by name leaves the text and its character count unchanged.
-/
def applyNamedStyle_plainText_and_size : Prop :=
  ∀ (e next : State) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/--PRIMARY SPEC
Character formatting touches only the selection. A successful character formatting command (font, size, colour, bold, italic, underline given as a set of values) leaves every character before the selection and after it exactly as it was, formatting included. Inside the selection it never changes a character, and never changes alignment, indents or spacing. The selection itself, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged. What happens inside the selection is the separate specification `character_formatting_changes_only_named_properties`. Paragraph formatting is covered by `paragraph_formatting_touches_only_the_selected_paragraphs`, and the Bold, Italic and Underline commands by `bold_italic_underline_touch_only_the_selection`.
-/
def character_formatting_touches_only_the_selection : Prop :=
  ∀ (e next : State) (patch : Lean.Json), e.setInline patch = .ok next →
    e.now.first ≤ e.now.last ∧ e.now.last ≤ e.now.doc.size ∧
    next.now.doc.toList.take e.now.first = e.now.doc.toList.take e.now.first ∧
    next.now.doc.toList.drop e.now.last = e.now.doc.toList.drop e.now.last ∧
    next.now.doc.toList.map paragraphPart = e.now.doc.toList.map paragraphPart ∧
    next.now.first = e.now.first ∧ next.now.last = e.now.last ∧
    next.now.annotations = e.now.annotations ∧ next.now.revisions = e.now.revisions ∧
    next.now.page = e.now.page ∧ next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking

/--PRIMARY SPEC
Character formatting changes only the properties it names. After a successful character formatting command, each character in the selection is the same character, and its new formatting is exactly what the patch gives for its old formatting (`inlinePatch`). In particular a property the command does not mention keeps its value: bold, italic, underline and size are unchanged when not named. A font that is not named is unchanged except that spaces at its ends are removed, and a colour that is not named is unchanged except that it is written in lower case. Not stated here: the colour space, which follows the colour.
-/
def character_formatting_changes_only_named_properties : Prop :=
  ∀ (e next : State) (patch : Lean.Json), e.setInline patch = .ok next →
    ∀ i, e.now.first ≤ i → i < e.now.last →
      next.now.doc[i]!.char = e.now.doc[i]!.char ∧
      inlinePatch e.now.doc[i]!.style patch = .ok next.now.doc[i]!.style ∧
      (∀ m, patch.getObjVal? "bold" = .error m → next.now.doc[i]!.style.bold = e.now.doc[i]!.style.bold) ∧
      (∀ m, patch.getObjVal? "italic" = .error m → next.now.doc[i]!.style.italic = e.now.doc[i]!.style.italic) ∧
      (∀ m, patch.getObjVal? "underline" = .error m →
        next.now.doc[i]!.style.underline = e.now.doc[i]!.style.underline) ∧
      (∀ m, patch.getObjVal? "size" = .error m → next.now.doc[i]!.style.size = e.now.doc[i]!.style.size) ∧
      (∀ m, patch.getObjVal? "font" = .error m →
        next.now.doc[i]!.style.font = e.now.doc[i]!.style.font.trimAscii.toString) ∧
      (∀ m, patch.getObjVal? "color" = .error m →
        next.now.doc[i]!.style.color = e.now.doc[i]!.style.color.toLower)

/--PRIMARY SPEC
Bold, Italic and Underline touch only the selection. With a selection, the command leaves every character before and after it exactly as it was, formatting included. Each character in the selection stays the same character and keeps all its formatting except the one property, which is set to the same value for the whole selection: off if every selected character had it, otherwise on. With no selection the document is unchanged; only the formatting for the next typed text changes.
-/
def bold_italic_underline_touch_only_the_selection : Prop :=
  ∀ (e next : State) (kind : String), e.format kind = .ok next →
    (e.now.first = e.now.last → next.now.doc = e.now.doc) ∧
    (e.now.first < e.now.last →
      next.now.doc.toList.take e.now.first = e.now.doc.toList.take e.now.first ∧
      next.now.doc.toList.drop e.now.last = e.now.doc.toList.drop e.now.last ∧
      ∀ i, e.now.first ≤ i → i < e.now.last →
        next.now.doc[i]!.char = e.now.doc[i]!.char ∧
        next.now.doc[i]!.style = setStyle e.now.doc[i]!.style kind
          (!(e.now.doc.extract e.now.first e.now.last).all fun g => styleValue g.style kind))

/--PRIMARY SPEC
Paragraph formatting touches only the selected paragraphs. A successful paragraph formatting command (alignment, indents, spacing) works on whole paragraphs: from the start of the paragraph in which the selection begins to the end of the paragraph in which it ends (`paragraphRange`). Every character before that range and after it is exactly as it was, formatting included. Everywhere in the document, each character is the same character with the same bold, italic, underline, font, size and colour. The selection, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged. Hypothesis: in the document before the command, all characters of a paragraph have the same paragraph settings; the engine keeps this true of every document it holds. What happens inside the range is the separate specification `paragraph_formatting_sets_the_named_settings`.
-/
def paragraph_formatting_touches_only_the_selected_paragraphs : Prop :=
  ∀ (e next : State) (patch : Lean.Json), e.setParagraph patch = .ok next →
    paragraphsUniform e.now.doc = true →
    next.now.doc.toList.take (paragraphRange e.now.doc e.now.first e.now.last).1 =
      e.now.doc.toList.take (paragraphRange e.now.doc e.now.first e.now.last).1 ∧
    next.now.doc.toList.drop (paragraphRange e.now.doc e.now.first e.now.last).2 =
      e.now.doc.toList.drop (paragraphRange e.now.doc e.now.first e.now.last).2 ∧
    next.now.doc.toList.map characterPart = e.now.doc.toList.map characterPart ∧
    next.now.first = e.now.first ∧ next.now.last = e.now.last ∧
    next.now.annotations = e.now.annotations ∧ next.now.revisions = e.now.revisions ∧
    next.now.page = e.now.page ∧ next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking

/--PRIMARY SPEC
Paragraph formatting sets exactly the settings it names. After a successful paragraph formatting command, the first character of every paragraph in the affected range (`paragraphRange`) has exactly the formatting the patch gives for its old formatting (`paragraphPatch`). In particular a setting the command does not mention keeps its value there: alignment, left indent, first-line indent, right indent, space before and space after. The other characters of each paragraph have the same paragraph settings as its first character, because the engine keeps that true of every document it holds. Not stated here: line spacing, where the value 0 is replaced by the default.
-/
def paragraph_formatting_sets_the_named_settings : Prop :=
  ∀ (e next : State) (patch : Lean.Json), e.setParagraph patch = .ok next →
    ∀ i, (paragraphRange e.now.doc e.now.first e.now.last).1 ≤ i →
      i < (paragraphRange e.now.doc e.now.first e.now.last).2 →
      (i = 0 ∨ e.now.doc[i - 1]!.char = '\n') →
      paragraphPatch e.now.doc[i]!.style patch = .ok next.now.doc[i]!.style ∧
      (∀ m, patch.getObjVal? "alignment" = .error m →
        next.now.doc[i]!.style.alignment = e.now.doc[i]!.style.alignment) ∧
      (∀ m, patch.getObjVal? "indent" = .error m → next.now.doc[i]!.style.indent = e.now.doc[i]!.style.indent) ∧
      (∀ m, patch.getObjVal? "firstIndent" = .error m →
        next.now.doc[i]!.style.firstIndent = e.now.doc[i]!.style.firstIndent) ∧
      (∀ m, patch.getObjVal? "rightIndent" = .error m →
        next.now.doc[i]!.style.rightIndent = e.now.doc[i]!.style.rightIndent) ∧
      (∀ m, patch.getObjVal? "spaceBefore" = .error m →
        next.now.doc[i]!.style.spaceBefore = e.now.doc[i]!.style.spaceBefore) ∧
      (∀ m, patch.getObjVal? "spaceAfter" = .error m →
        next.now.doc[i]!.style.spaceAfter = e.now.doc[i]!.style.spaceAfter)

/--PRIMARY SPEC
The target receives all nine paragraph settings, including the list setting from the source style.
-/
def copyParagraph_copies_settings : Prop :=
  ∀ (target source : Style),
    let result := copyParagraph target source
    result.alignment = source.alignment ∧ result.indent = source.indent ∧
    result.firstIndent = source.firstIndent ∧ result.rightIndent = source.rightIndent ∧
    result.lineSpacing = source.lineSpacing ∧ result.lineMultiple = source.lineMultiple ∧
    result.spaceBefore = source.spaceBefore ∧ result.spaceAfter = source.spaceAfter ∧
    result.list = source.list

/--PRIMARY SPEC
Setting bold, italic, underline or strike changes only the requested flag.
-/
def setStyle_updates_only_flag : Prop :=
  ∀ (s : Style) (value : Bool),
    setStyle s "bold" value = { s with bold := value } ∧
    setStyle s "italic" value = { s with italic := value } ∧
    setStyle s "underline" value = { s with underline := value } ∧
    setStyle s "strike" value = { s with strike := value }

/--PRIMARY SPEC
Successful bold, italic, underline and strike commands update the typing style and the selected glyphs, preserving all glyphs outside the selection.
-/
def format_updates_selected_styles : Prop :=
  ∀ (e next : State) (kind : String), e.format kind = .ok next →
    let s := e.now
    if s.first = s.last then
      next.now.doc = s.doc ∧
      next.now.typing = setStyle s.typing kind (!styleValue s.typing kind)
    else
      let selected := s.doc.extract s.first s.last
      let value := !selected.all (fun g => styleValue g.style kind)
      next.now.doc = s.doc.extract 0 s.first ++
          selected.map (fun g => { g with style := setStyle g.style kind value }) ++
          s.doc.extract s.last s.doc.size ∧
      next.now.typing = setStyle s.typing kind value

end LeanWrite.Spec
