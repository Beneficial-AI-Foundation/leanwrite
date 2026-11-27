import LeanWrite

/-!
# 5. Input validation — state exactly which constraints are checked

These contracts establish particular rejection rules and successful-input bounds. They do not prove every parser safe, all memory use bounded, or the whole application crash-free.


PRIMARY specifications: User-facing guarantees and documented limits. Read the explicit hypotheses and scope of each promise.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Text validation accepts exactly text without forbidden control characters; newline, tab and form feed are allowed.
-/
def checkText_iff : Prop :=
  ∀ (s : String),
    checkText s = .ok () ↔
    ∀ c ∈ s.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)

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

/--PRIMARY SPEC
Successful record merging requires no pending revisions and tracking to be disabled.
-/
def mergeRecord_requires_resolved_tracking : Prop :=
  ∀ (s out : Snapshot) (record : Lean.Json)
    (_h : mergeRecord s record = .ok out),
    s.revisions.isEmpty = true ∧ s.tracking = false

end LeanWrite.Spec
