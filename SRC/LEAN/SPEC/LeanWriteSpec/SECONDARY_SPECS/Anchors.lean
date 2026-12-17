import LeanWrite

/-!
Secondary dependency specifications: Anchors.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
A valid old boundary remains inside the new document after replacing a valid range.
-/
def moveBoundary_bounded : Prop :=
  ∀ (p a b n size : Nat)
    (_hab : a ≤ b) (_hb : b ≤ size) (_hp : p ≤ size),
    moveBoundary p a b n ≤ size - (b - a) + n

/--SECONDARY SPEC
An empty edit at a position leaves every boundary unchanged.
-/
def moveBoundary_empty_edit : Prop :=
  ∀ (p a : Nat),
    moveBoundary p a a 0 = p

end LeanWrite.Spec
