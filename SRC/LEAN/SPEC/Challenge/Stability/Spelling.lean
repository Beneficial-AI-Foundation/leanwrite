import Challenge.Definitions.Stability.Spelling

namespace LeanWrite.Proofs

/-- Spelling checks never change the document. Changing a preference, which includes turning spelling checks on or off, and supplying the spelling word list both leave the document, the selection, the Undo history and the record of the last saved file exactly as they were. Every spelling mark lies inside the document and covers at least one character. A word is marked only if the checker does not accept it, and a word that is in the word list exactly as written is always accepted, so it is never marked. Not covered: whether the word list itself is correct, and how the marks are drawn. -/
theorem spelling_never_changes_the_document : Spec.spelling_never_changes_the_document := sorry

end LeanWrite.Proofs
