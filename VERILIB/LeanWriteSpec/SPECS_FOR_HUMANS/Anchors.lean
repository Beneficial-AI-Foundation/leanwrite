import LeanWrite

/-!
# 4. Annotation anchoring — keep notes attached to sensible positions

Important for structured editing: positions move consistently with replacements. Surviving annotations retain their identity and metadata; annotations inside deleted content may intentionally disappear.


PRIMARY specifications: User-facing guarantees and documented limits. Read the explicit hypotheses and scope of each promise.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Moving annotations cannot create additional annotations; it may remove ones covered by deletion.
-/
def moveAnnotations_count : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat),
    (moveAnnotations marks a b n).size ≤ marks.size

/--PRIMARY SPEC
Every surviving annotation comes from an original annotation with the same identifier, kind, text, data and level.
-/
def moveAnnotations_preserves_identity : Prop :=
  ∀ (marks : Array Annotation) (a b n : Nat)
    (out : Annotation) (_h : out ∈ moveAnnotations marks a b n),
    ∃ original ∈ marks, out.id = original.id ∧ out.kind = original.kind ∧
      out.text = original.text ∧ out.data = original.data ∧ out.level = original.level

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
