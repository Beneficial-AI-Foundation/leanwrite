import LeanWrite

/-!
# 1. Editing correctness — preserve text and keep selections valid

Highest priority: accepted edits must affect exactly the intended characters and leave a valid caret. These are logical core properties, not whole-app crash guarantees.
-/
namespace LeanWrite.Spec

/-- The range checker succeeds exactly for ordered selection endpoints inside the document. -/
def checkRange_iff : Prop :=
  ∀ (d : Document) (a b : Nat),
    checkRange d a b = .ok () ↔ a ≤ b ∧ b ≤ d.size

/-- An unordered or out-of-document selection is rejected with the stated error. -/
def checkRange_rejects : Prop :=
  ∀ (d : Document) (a b : Nat)
    (_h : ¬ (a ≤ b ∧ b ≤ d.size)),
    checkRange d a b = .error "Selection is outside the document."

/-- Successful selection changes only selection/typing context; it preserves document content, metadata, history, saved state and the font catalogue. -/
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

/-- An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case. -/
def select_indices_safe : Prop :=
  ∀ (e : Editor) (a b : Nat)
    (_h : checkRange e.now.doc a b = .ok ()),
    (a < e.now.doc.size ∨ (a > 0 ∧ a - 1 < e.now.doc.size) ∨ a = 0)

/-- Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure. -/
def select_succeeds_iff : Prop :=
  ∀ (e : Editor) (a b : Nat),
    (∃ next, e.select a b = .ok next) ↔ a ≤ b ∧ b ≤ e.now.doc.size

/-- Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte. -/
def textDocument_size : Prop :=
  ∀ (s : String) (style : Style),
    (textDocument s style).size = s.length

/-- Converting text to styled glyphs and extracting the characters recovers the original string. -/
def textDocument_plainText : Prop :=
  ∀ (s : String) (style : Style),
    plainText (textDocument s style) = s

/-- The plain text and its glyph array always have the same Unicode-scalar count. -/
def plainText_length : Prop :=
  ∀ (d : Document),
    (plainText d).length = d.size

/-- Replacing an invalid selection is rejected before a replacement can succeed. -/
def replaceRich_rejects_range : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_h : ¬ (a ≤ b ∧ b ≤ e.now.doc.size)),
    e.replaceRich a b added = .error "Selection is outside the document."

/-- With a valid selection, replacement that would exceed the character limit is rejected. -/
def replaceRich_rejects_size : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_hr : a ≤ b ∧ b ≤ e.now.doc.size)
    (_hs : maxCharacters < e.now.doc.size - (b - a) + added.size),
    e.replaceRich a b added = .error "Documents are limited to 100,000 Unicode characters."

/-- A successful replacement has the exact expected length, respects the size limit, and places a valid collapsed caret after inserted text. -/
def replaceRich_size_and_caret : Prop :=
  ∀ (e next : Editor) (a b : Nat) (added : Document)
    (_h : e.replaceRich a b added = .ok next),
    next.now.doc.size = e.now.doc.size - (b - a) + added.size ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size ∧
    next.now.first ≤ next.now.last ∧ next.now.last ≤ next.now.doc.size ∧
    next.now.doc.size ≤ maxCharacters

/-- A successful replacement produces exactly the untouched prefix, inserted characters and untouched suffix, in that order. -/
def replaceRich_characters : Prop :=
  ∀ (e next : Editor) (a b : Nat) (added : Document)
    (_h : e.replaceRich a b added = .ok next),
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
      (e.now.doc.toList.drop b).map (·.char)

end LeanWrite.Spec
