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
A successful collapsed selection inherits the preceding glyph's style, uses the first glyph at the start, and retains the typing style in an empty document.
-/
def select_caret_typing : Prop :=
  ∀ (e next : Editor) (a : Nat), e.select a a = .ok next →
    (e.now.doc.size = 0 → next.now.typing = e.now.typing) ∧
    (a = 0 → ∀ h : 0 < e.now.doc.size, next.now.typing = (e.now.doc[0]'h).style) ∧
    (0 < a → ∃ h : a - 1 < e.now.doc.size, next.now.typing = (e.now.doc[a - 1]'h).style)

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
Rich replacement succeeds for ordered in-bounds endpoints within the character limit, away from conflicting annotations and revisions.
-/
def replaceRich_succeeds : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document),
    a ≤ b → b ≤ e.now.doc.size → e.now.doc.size - (b - a) + added.size ≤ maxCharacters →
    (e.now.tracking = true →
      ∀ m ∈ e.now.annotations, m.last ≤ a ∨ b ≤ m.first) →
    (∀ r ∈ e.now.revisions,
      ¬ ((a < r.last ∧ r.first < b) ∨ (a = b ∧ r.first < a ∧ a < r.last) ∨
        (r.first = r.last ∧ a ≤ r.first ∧ r.first ≤ b))) →
    ∃ next, e.replaceRich a b added = .ok next

end LeanWrite.Spec
