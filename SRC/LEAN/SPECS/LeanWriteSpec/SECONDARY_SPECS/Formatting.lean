import LeanWrite

/-!
Secondary dependency specifications: Formatting.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
A successful inline-style patch changes no characters.
-/
def setInline_characters : Prop :=
  ∀ (e next : State) (patch : Lean.Json)
    (_h : e.setInline patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
A successful paragraph-style patch, including its normalization step, changes no characters.
-/
def setParagraph_characters : Prop :=
  ∀ (e next : State) (patch : Lean.Json)
    (_h : e.setParagraph patch = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
Successfully applying a named style preserves the exact characters, including paragraph-style applications.
-/
def applyNamedStyle_characters : Prop :=
  ∀ (e next : State) (name : String)
    (_h : e.applyNamedStyle name = .ok next),
    next.now.doc.map (·.char) = e.now.doc.map (·.char)

/--SECONDARY SPEC
Normalizing paragraph formatting preserves every character in its original order.
-/
def normalizeParagraphs_characters : Prop :=
  ∀ (d : Document),
    (normalizeParagraphs d).toList.map (·.char) = d.toList.map (·.char)

end LeanWrite.Spec
