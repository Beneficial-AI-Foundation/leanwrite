import LeanWrite

/-!
Primary root specifications: Formatting.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
A successful formatting action preserves both the plain text and its character count.
-/
def format_plainText_and_size : Prop :=
  ∀ (e next : Editor) (kind : String)
    (_h : e.format kind = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/--PRIMARY SPEC
A successful inline-style patch preserves plain text and document length.
-/
def setInline_plainText_and_size : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setInline patch = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/--PRIMARY SPEC
A successful paragraph-style patch preserves plain text and character count.
-/
def setParagraph_plainText_and_size : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setParagraph patch = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/--PRIMARY SPEC
Successfully applying a named style preserves plain text and length.
-/
def applyNamedStyle_plainText_and_size : Prop :=
  ∀ (e next : Editor) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/--PRIMARY SPEC
Paragraph normalization preserves the string visible as plain text.
-/
def normalizeParagraphs_plainText : Prop :=
  ∀ (d : Document),
    plainText (normalizeParagraphs d) = plainText d

/--PRIMARY SPEC
Changing only the style field of each glyph preserves its text and the document length.
-/
def restyle_characters : Prop :=
  ∀ (d : Document) (f : Style → Style),
    plainText (d.map fun g => { g with style := f g.style }) = plainText d ∧
    (d.map fun g => { g with style := f g.style }).size = d.size

/--PRIMARY SPEC
Copying paragraph settings leaves the target font, emphasis, size and color unchanged.
-/
def copyParagraph_preserves_inline : Prop :=
  ∀ (target source : Style),
    let result := copyParagraph target source
    result.bold = target.bold ∧ result.italic = target.italic ∧
    result.underline = target.underline ∧ result.font = target.font ∧
    result.size = target.size ∧ result.color = target.color ∧
    result.colorSpace = target.colorSpace

/--PRIMARY SPEC
Copying the same paragraph settings twice is equivalent to copying them once.
-/
def copyParagraph_idempotent : Prop :=
  ∀ (target source : Style),
    copyParagraph (copyParagraph target source) source = copyParagraph target source

/--PRIMARY SPEC
Setting an emphasis flag makes its corresponding getter return the requested Boolean value.
-/
def setStyle_value : Prop :=
  ∀ (s : Style) (kind : String) (v : Bool),
    styleValue (setStyle s kind v) kind = v

/--PRIMARY SPEC
Setting the same emphasis flag to the same value twice has the same result as once.
-/
def setStyle_idempotent : Prop :=
  ∀ (s : Style) (kind : String) (v : Bool),
    setStyle (setStyle s kind v) kind v = setStyle s kind v

/--PRIMARY SPEC
Setting bold, italic or underline changes only the requested flag.
-/
def setStyle_updates_only_flag : Prop :=
  ∀ (s : Style) (value : Bool),
    setStyle s "bold" value = { s with bold := value } ∧
    setStyle s "italic" value = { s with italic := value } ∧
    setStyle s "underline" value = { s with underline := value }

/--PRIMARY SPEC
The target receives all eight paragraph settings from the source style.
-/
def copyParagraph_copies_settings : Prop :=
  ∀ (target source : Style),
    let result := copyParagraph target source
    result.alignment = source.alignment ∧ result.indent = source.indent ∧
    result.firstIndent = source.firstIndent ∧ result.rightIndent = source.rightIndent ∧
    result.lineSpacing = source.lineSpacing ∧ result.lineMultiple = source.lineMultiple ∧
    result.spaceBefore = source.spaceBefore ∧ result.spaceAfter = source.spaceAfter

/--PRIMARY SPEC
Successful emphasis toggles the typing style and the selected glyphs, preserving all glyphs outside the selection.
-/
def format_updates_selected_styles : Prop :=
  ∀ (e next : Editor) (kind : String), e.format kind = .ok next →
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
