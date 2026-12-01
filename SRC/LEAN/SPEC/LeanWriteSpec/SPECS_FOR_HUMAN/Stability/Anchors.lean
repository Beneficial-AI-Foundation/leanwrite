import LeanWrite

/-!
Primary root specifications: Anchors.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Moving two boundaries never reverses their order.
-/
def moveBoundary_monotone : Prop :=
  ∀ (p q a b n : Nat) (_hpq : p ≤ q),
    moveBoundary p a b n ≤ moveBoundary q a b n

/--PRIMARY SPEC
Moving annotations cannot create additional annotations; it may remove ones covered by deletion.
-/
def moveAnnotations_count : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat),
    (moveAnnotations marks a b n).size ≤ marks.size

/--PRIMARY SPEC
Given valid original annotations and a valid edit range, every surviving annotation has ordered endpoints within the new document.
-/
def moveAnnotations_bounds : Prop :=
  ∀ (marks : Array Annotation) (a b n size : Nat)
    (_hab : a ≤ b) (_hb : b ≤ size)
    (_valid : ∀ m ∈ marks, m.first ≤ m.last ∧ m.last ≤ size)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    out.first ≤ out.last ∧ out.last ≤ size - (b-a) + n

end LeanWrite.Spec
