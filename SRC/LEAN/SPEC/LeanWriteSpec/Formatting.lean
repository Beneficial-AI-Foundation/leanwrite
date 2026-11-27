import LeanWrite

/-!
# 3. Formatting integrity — appearance changes must not rewrite text

High priority: character formatting, paragraph normalization and named styles preserve the exact character sequence. Auxiliary laws explain repeated formatting and separation of inline and paragraph settings.
-/
namespace LeanWrite.Spec

/-- A successful built-in formatting action preserves the exact ordered character sequence. -/
def format_characters : Prop :=
  ∀ (e next : Editor) (kind : String)
    (_h : e.format kind = .ok next),
    next.now.doc.toList.map (·.char) = e.now.doc.toList.map (·.char)

/-- A successful formatting action preserves both the plain text and its character count. -/
def format_plainText_and_size : Prop :=
  ∀ (e next : Editor) (kind : String)
    (_h : e.format kind = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/-- A successful inline-style patch changes no characters. -/
def setInline_characters : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setInline patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/-- A successful inline-style patch preserves plain text and document length. -/
def setInline_plainText_and_size : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setInline patch = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/-- A successful paragraph-style patch, including its normalization step, changes no characters. -/
def setParagraph_characters : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setParagraph patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/-- A successful paragraph-style patch preserves plain text and character count. -/
def setParagraph_plainText_and_size : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setParagraph patch = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/-- Successfully applying a named style preserves the exact characters, including paragraph-style applications. -/
def applyNamedStyle_characters : Prop :=
  ∀ (e next : Editor) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/-- Successfully applying a named style preserves plain text and length. -/
def applyNamedStyle_plainText_and_size : Prop :=
  ∀ (e next : Editor) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size

/-- Normalizing paragraph formatting preserves every character in its original order. -/
def normalizeParagraphs_characters : Prop :=
  ∀ (d : Document),
    (normalizeParagraphs d).toList.map (·.char) = d.toList.map (·.char)

/-- Paragraph normalization preserves the string visible as plain text. -/
def normalizeParagraphs_plainText : Prop :=
  ∀ (d : Document),
    plainText (normalizeParagraphs d) = plainText d

/-- Paragraph normalization preserves the number of glyphs. -/
def normalizeParagraphs_size : Prop :=
  ∀ (d : Document),
    (normalizeParagraphs d).size = d.size

/-- Changing only the style field of each glyph preserves its text and the document length. -/
def restyle_characters : Prop :=
  ∀ (d : Document) (f : Style → Style),
    plainText (d.map fun g => { g with style := f g.style }) = plainText d ∧
    (d.map fun g => { g with style := f g.style }).size = d.size

/-- Copying paragraph settings leaves the target font, emphasis, size and color unchanged. -/
def copyParagraph_preserves_inline : Prop :=
  ∀ (target source : Style),
    let result := copyParagraph target source
    result.bold = target.bold ∧ result.italic = target.italic ∧
    result.underline = target.underline ∧ result.font = target.font ∧
    result.size = target.size ∧ result.color = target.color ∧
    result.colorSpace = target.colorSpace

/-- Copying the same paragraph settings twice is equivalent to copying them once. -/
def copyParagraph_idempotent : Prop :=
  ∀ (target source : Style),
    copyParagraph (copyParagraph target source) source = copyParagraph target source

/-- Setting an emphasis flag makes its corresponding getter return the requested Boolean value. -/
def setStyle_value : Prop :=
  ∀ (s : Style) (kind : String) (v : Bool),
    styleValue (setStyle s kind v) kind = v

/-- Setting the same emphasis flag to the same value twice has the same result as once. -/
def setStyle_idempotent : Prop :=
  ∀ (s : Style) (kind : String) (v : Bool),
    setStyle (setStyle s kind v) kind v = setStyle s kind v

end LeanWrite.Spec
