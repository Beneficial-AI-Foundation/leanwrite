import LeanWrite

/-!
Primary root specifications: Anchors.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
A boundary strictly before the edited range does not move.
-/
def moveBoundary_before : Prop :=
  ∀ (p a b n : Nat) (_h : p < a),
    moveBoundary p a b n = p

/--PRIMARY SPEC
A boundary at or after a valid edited range shifts by the replacement length difference.
-/
def moveBoundary_after : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ b) (_hp : b ≤ p),
    moveBoundary p a b n = a + n + (p - b)

/--PRIMARY SPEC
A boundary inside replaced text moves to the start of that replacement.
-/
def moveBoundary_inside : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ p) (_hb : p < b),
    moveBoundary p a b n = a

/--PRIMARY SPEC
An empty edit at a position leaves every boundary unchanged.
-/
def moveBoundary_empty_edit : Prop :=
  ∀ (p a : Nat),
    moveBoundary p a a 0 = p

/--PRIMARY SPEC
Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
-/
def moveAnnotations_preserves_identity : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    ∃ original ∈ marks, out.id = original.id ∧ out.kind = original.kind ∧
      out.text = original.text ∧ out.data = original.data ∧ out.level = original.level

end LeanWrite.Spec
