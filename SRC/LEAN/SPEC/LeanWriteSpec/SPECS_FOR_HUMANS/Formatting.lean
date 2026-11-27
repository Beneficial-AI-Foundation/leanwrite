import LeanWrite

/-!
# 3. Formatting integrity — appearance changes must not rewrite text

High priority: character formatting, paragraph normalization and named styles preserve the exact character sequence. Auxiliary laws explain repeated formatting and separation of inline and paragraph settings.


PRIMARY specifications: User-facing guarantees and documented limits. Read the explicit hypotheses and scope of each promise.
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

end LeanWrite.Spec
