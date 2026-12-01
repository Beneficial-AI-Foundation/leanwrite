import LeanWrite

/-!
Primary root specifications: Validation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Accepted page settings satisfy the supported size limits and leave at least a 72-point body in both directions.
-/
def validatePage_dimensions : Prop :=
  ∀ (p : PageSettings) (_h : validatePage p = .ok ()),
    144 ≤ p.width ∧ p.width ≤ 2880 ∧ 144 ≤ p.height ∧ p.height ≤ 2880 ∧
    p.left + p.right + 72 ≤ p.width ∧ p.top + p.bottom + 72 ≤ p.height

/--PRIMARY SPEC
An accepted annotation has ordered endpoints inside the document.
-/
def validateAnnotation_range : Prop :=
  ∀ (d : Document) (m : Annotation)
    (_h : validateAnnotation d m = .ok ()),
    m.first ≤ m.last ∧ m.last ≤ d.size

/--PRIMARY SPEC
Successful batch mail merge has between 1 and 1000 input records.
-/
def mergeFiles_record_limit : Prop :=
  ∀ (s : Snapshot) (records : Array Lean.Json)
    (out : Lean.Json) (_h : mergeFiles s records = .ok out),
    0 < records.size ∧ records.size ≤ 1000

end LeanWrite.Spec
