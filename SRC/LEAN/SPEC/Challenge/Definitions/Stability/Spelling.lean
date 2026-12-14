import LeanWrite

/-!
Primary root specifications: Spelling.
Classification follows the elaborated proof dependency graph.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Spelling checks never change the document. Changing a preference, which includes turning spelling checks on or off, and supplying the spelling word list both leave the document, the selection, the Undo history and the record of the last saved file exactly as they were. Every spelling mark lies inside the document and covers at least one character. A word is marked only if the checker does not accept it, and a word that is in the word list exactly as written is always accepted, so it is never marked. Not covered: whether the word list itself is correct, and how the marks are drawn.
-/
def spelling_never_changes_the_document : Prop :=
  (∀ (e next : State) (patch : Lean.Json), e.setPreferences patch = .ok next →
    next.now = e.now ∧ next.history = e.history ∧ next.saved = e.saved) ∧
  (∀ (e : State) (words : String),
    (e.configureDictionary words).now = e.now ∧ (e.configureDictionary words).history = e.history ∧
    (e.configureDictionary words).saved = e.saved) ∧
  (∀ (d : Dictionary) (doc : Document) (a b : Nat), (a, b) ∈ misspellings d doc →
    a < b ∧ b ≤ doc.size ∧ knownWord d (wordAt doc a b) = false) ∧
  (∀ (d : Dictionary) (raw : String), d.contains (normalizeWord raw) = true → knownWord d raw = true)

end LeanWrite.Spec
