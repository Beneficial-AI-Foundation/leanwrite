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
Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
-/
def moveAnnotations_preserves_identity : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    ∃ original ∈ marks, out.id = original.id ∧ out.kind = original.kind ∧
      out.text = original.text ∧ out.data = original.data ∧ out.level = original.level

/--PRIMARY SPEC
An empty edit leaves the entire annotation array unchanged when all its ranges are ordered.
-/
def moveAnnotations_empty_edit : Prop :=
  ∀ (marks : Array Annotation) (a : Nat),
    (∀ m ∈ marks, m.first ≤ m.last) → moveAnnotations marks a a 0 = marks

/--PRIMARY SPEC
An annotation survives exactly when it is outside the deletion rule, with its original fields and the specified shifted endpoints. Insertion at a table start preserves its start, and insertion at a nonempty annotation end preserves its end.
-/
def moveAnnotations_survivors : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat) (out : Annotation),
    out ∈ moveAnnotations marks a b n ↔
      ∃ m ∈ marks,
        ¬ (a < b ∧ a ≤ m.first ∧
          ((m.first = m.last ∧ m.first < b) ∨ (m.first ≠ m.last ∧ m.last ≤ b))) ∧
        out = { m with
          first := if m.kind = "table" ∧ a = b ∧ m.first = a then m.first
            else moveBoundary m.first a b n
          last := max (moveBoundary m.first a b n)
            (if a = b ∧ m.first < m.last ∧ m.last = a then m.last
              else moveBoundary m.last a b n) }

end LeanWrite.Spec
