import LeanWrite

/-!
# 4. Annotation anchoring — keep notes attached to sensible positions

Important for structured editing: positions move consistently with replacements. Surviving annotations retain their identity and metadata; annotations inside deleted content may intentionally disappear.
-/
namespace LeanWrite.Spec

/-- A boundary strictly before the edited range does not move. -/
def moveBoundary_before : Prop :=
  ∀ (p a b n : Nat) (_h : p < a),
    moveBoundary p a b n = p

/-- A boundary at or after a _valid edited range shifts by the replacement length difference. -/
def moveBoundary_after : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ b) (_hp : b ≤ p),
    moveBoundary p a b n = a + n + (p - b)

/-- A boundary inside replaced text moves to the start of that replacement. -/
def moveBoundary_inside : Prop :=
  ∀ (p a b n : Nat) (_ha : a ≤ p) (_hb : p < b),
    moveBoundary p a b n = a

/-- A _valid old boundary remains inside the new document after replacing a _valid range. -/
def moveBoundary_bounded : Prop :=
  ∀ (p a b n size : Nat)
    (_hab : a ≤ b) (_hb : b ≤ size) (_hp : p ≤ size),
    moveBoundary p a b n ≤ size - (b - a) + n

/-- Moving two boundaries never reverses their order. -/
def moveBoundary_monotone : Prop :=
  ∀ (p q a b n : Nat) (_hpq : p ≤ q),
    moveBoundary p a b n ≤ moveBoundary q a b n

/-- An empty edit at a position leaves every boundary unchanged. -/
def moveBoundary_empty_edit : Prop :=
  ∀ (p a : Nat),
    moveBoundary p a a 0 = p

/-- Moving annotations cannot create additional annotations; it may remove ones covered by deletion. -/
def moveAnnotations_count : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat),
    (moveAnnotations marks a b n).size ≤ marks.size

/-- Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level. -/
def moveAnnotations_preserves_identity : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    ∃ original ∈ marks, out.id = original.id ∧ out.kind = original.kind ∧
      out.text = original.text ∧ out.data = original.data ∧ out.level = original.level

/-- Given _valid original annotations and a _valid edit range, every surviving annotation has ordered endpoints within the new document. -/
def moveAnnotations_bounds : Prop :=
  ∀ (marks : Array Annotation) (a b n size : Nat)
    (_hab : a ≤ b) (_hb : b ≤ size)
    (_valid : ∀ m ∈ marks, m.first ≤ m.last ∧ m.last ≤ size)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    out.first ≤ out.last ∧ out.last ≤ size - (b-a) + n

end LeanWrite.Spec
