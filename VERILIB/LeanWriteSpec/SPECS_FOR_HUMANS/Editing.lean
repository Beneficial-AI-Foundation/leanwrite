import LeanWrite

/-!
# 1. Editing correctness — preserve text and keep selections valid

Highest priority: accepted edits must affect exactly the intended characters and leave a valid caret. These are logical core properties, not whole-app crash guarantees.


PRIMARY specifications: User-facing guarantees and documented limits. Read the explicit hypotheses and scope of each promise.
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
Selection has a successful logical result exactly when its endpoints are valid. This does not cover native crashes or allocation failure.
-/
def select_succeeds_iff : Prop :=
  ∀ (e : Editor) (a b : Nat),
    (∃ next, e.select a b = .ok next) ↔ a ≤ b ∧ b ≤ e.now.doc.size

/--PRIMARY SPEC
Replacing an invalid selection is rejected before a replacement can succeed.
-/
def replaceRich_rejects_range : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_h : ¬ (a ≤ b ∧ b ≤ e.now.doc.size)),
    e.replaceRich a b added = .error "Selection is outside the document."

/--PRIMARY SPEC
With a valid selection, replacement that would exceed the character limit is rejected.
-/
def replaceRich_rejects_size : Prop :=
  ∀ (e : Editor) (a b : Nat) (added : Document)
    (_hr : a ≤ b ∧ b ≤ e.now.doc.size)
    (_hs : maxCharacters < e.now.doc.size - (b - a) + added.size),
    e.replaceRich a b added = .error "Documents are limited to 100,000 Unicode characters."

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
