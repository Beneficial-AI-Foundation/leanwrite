import LeanWrite

/-!
# 4. Annotation anchoring — keep notes attached to sensible positions

Important for structured editing: positions move consistently with replacements. Surviving annotations retain their identity and metadata; annotations inside deleted content may intentionally disappear.


SECONDARY specifications: Internal supporting laws for reasoning about the user-facing contracts. Users need not read these helper statements.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
A boundary strictly before the edited range does not move.
-/
def moveBoundary_before : Prop :=
  ∀ (p a b n : Nat) (_h : p < a),
    moveBoundary p a b n = p

/--SECONDARY SPEC
A boundary at or after a valid edited range shifts by the replacement length difference.
-/
def moveBoundary_after : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ b) (_hp : b ≤ p),
    moveBoundary p a b n = a + n + (p - b)

/--SECONDARY SPEC
A boundary inside replaced text moves to the start of that replacement.
-/
def moveBoundary_inside : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ p) (_hb : p < b),
    moveBoundary p a b n = a

/--SECONDARY SPEC
A valid old boundary remains inside the new document after replacing a valid range.
-/
def moveBoundary_bounded : Prop :=
  ∀ (p a b n size : Nat)
    (_hab : a ≤ b) (_hb : b ≤ size) (_hp : p ≤ size),
    moveBoundary p a b n ≤ size - (b - a) + n

/--SECONDARY SPEC
Moving two boundaries never reverses their order.
-/
def moveBoundary_monotone : Prop :=
  ∀ (p q a b n : Nat) (_hpq : p ≤ q),
    moveBoundary p a b n ≤ moveBoundary q a b n

/--SECONDARY SPEC
An empty edit at a position leaves every boundary unchanged.
-/
def moveBoundary_empty_edit : Prop :=
  ∀ (p a : Nat),
    moveBoundary p a a 0 = p

end LeanWrite.Spec
