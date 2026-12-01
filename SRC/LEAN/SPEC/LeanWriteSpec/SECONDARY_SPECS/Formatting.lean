import LeanWrite

/-!
Secondary dependency specifications: Formatting.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
A successful built-in formatting action preserves the exact ordered character sequence.
-/
def format_characters : Prop :=
  ∀ (e next : Editor) (kind : String)
    (_h : e.format kind = .ok next),
    next.now.doc.toList.map (·.char) = e.now.doc.toList.map (·.char)

/--SECONDARY SPEC
A successful inline-style patch changes no characters.
-/
def setInline_characters : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setInline patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
A successful paragraph-style patch, including its normalization step, changes no characters.
-/
def setParagraph_characters : Prop :=
  ∀ (e next : Editor) (patch : Lean.Json)
    (_h : e.setParagraph patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
Successfully applying a named style preserves the exact characters, including paragraph-style applications.
-/
def applyNamedStyle_characters : Prop :=
  ∀ (e next : Editor) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
Normalizing paragraph formatting preserves every character in its original order.
-/
def normalizeParagraphs_characters : Prop :=
  ∀ (d : Document),
    (normalizeParagraphs d).toList.map (·.char) = d.toList.map (·.char)

/--SECONDARY SPEC
Paragraph normalization preserves the number of glyphs.
-/
def normalizeParagraphs_size : Prop :=
  ∀ (d : Document),
    (normalizeParagraphs d).size = d.size

end LeanWrite.Spec
