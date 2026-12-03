import LeanWrite

/-!
Primary root specifications: Editing.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue.
-/
def select_spec : Prop :=
  ∀ (e next : Editor) (a b : Nat)
    (_h : e.select a b = .ok next),
    a ≤ b ∧ b ≤ e.now.doc.size ∧ next.now.first = a ∧ next.now.last = b ∧
    next.now.doc = e.now.doc ∧ next.now.annotations = e.now.annotations ∧
    next.now.revisions = e.now.revisions ∧ next.now.page = e.now.page ∧
    next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking ∧
    next.now.nextId = e.now.nextId ∧ next.past = e.past ∧ next.future = e.future ∧
    next.saved = e.saved ∧ next.savedExtras = e.savedExtras ∧
    next.fontCatalog = e.fontCatalog

/--PRIMARY SPEC
Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
-/
def textDocument_size : Prop :=
  ∀ (s : String) (style : Style),
    (textDocument s style).size = s.length

/--PRIMARY SPEC
Converting text to styled glyphs and extracting the characters recovers the original string.
-/
def textDocument_plainText : Prop :=
  ∀ (s : String) (style : Style),
    plainText (textDocument s style) = s

/--PRIMARY SPEC
The plain text and its glyph array always have the same Unicode-scalar count.
-/
def plainText_length : Prop :=
  ∀ (d : Document),
    (plainText d).length = d.size

/--PRIMARY SPEC
A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text.
-/
def replaceRich_size_and_caret : Prop :=
  ∀ (e next : Editor) (a b : Nat) (added : Document)
    (_h : e.replaceRich a b added = .ok next),
    next.now.doc.size = e.now.doc.size - (b - a) + added.size ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size ∧
    next.now.first ≤ next.now.last ∧ next.now.last ≤ next.now.doc.size ∧
    next.now.doc.size ≤ maxCharacters

/--PRIMARY SPEC
A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order.
-/
def replaceRich_characters : Prop :=
  ∀ (e next : Editor) (a b : Nat) (added : Document)
    (_h : e.replaceRich a b added = .ok next),
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
      (e.now.doc.toList.drop b).map (·.char)

end LeanWrite.Spec
