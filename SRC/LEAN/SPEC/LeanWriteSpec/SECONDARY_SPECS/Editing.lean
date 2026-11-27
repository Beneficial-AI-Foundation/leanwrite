import LeanWrite

/-!
# 1. Editing correctness — preserve text and keep selections valid

Highest priority: accepted edits must affect exactly the intended characters and leave a valid caret. These are logical core properties, not whole-app crash guarantees.


SECONDARY specifications: Internal supporting laws for reasoning about the user-facing contracts. Users need not read these helper statements.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
The range checker succeeds exactly for ordered selection endpoints inside the document.
-/
def checkRange_iff : Prop :=
  ∀ (d : Document) (a b : Nat),
    checkRange d a b = .ok () ↔ a ≤ b ∧ b ≤ d.size

/--SECONDARY SPEC
An unordered or out-of-document selection is rejected with the stated error.
-/
def checkRange_rejects : Prop :=
  ∀ (d : Document) (a b : Nat)
    (_h : ¬ (a ≤ b ∧ b ≤ d.size)),
    checkRange d a b = .error "Selection is outside the document."

/--SECONDARY SPEC
An accepted selection gives a valid neighboring character index, or the safe empty/start-of-document case.
-/
def select_indices_safe : Prop :=
  ∀ (e : Editor) (a b : Nat)
    (_h : checkRange e.now.doc a b = .ok ()),
    (a < e.now.doc.size ∨ (a > 0 ∧ a - 1 < e.now.doc.size) ∨ a = 0)

/--SECONDARY SPEC
Building styled text creates one glyph for each Unicode scalar, not for each UTF-8 byte.
-/
def textDocument_size : Prop :=
  ∀ (s : String) (style : Style),
    (textDocument s style).size = s.length

/--SECONDARY SPEC
Converting text to styled glyphs and extracting the characters recovers the original string.
-/
def textDocument_plainText : Prop :=
  ∀ (s : String) (style : Style),
    plainText (textDocument s style) = s

/--SECONDARY SPEC
The plain text and its glyph array always have the same Unicode-scalar count.
-/
def plainText_length : Prop :=
  ∀ (d : Document),
    (plainText d).length = d.size

end LeanWrite.Spec
