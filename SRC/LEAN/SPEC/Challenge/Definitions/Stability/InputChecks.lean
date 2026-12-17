import LeanWrite

/-!
Primary root specifications: InputChecks.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Accepted page settings have a width and height of 2 to 40 inches and leave a text area at least 1 inch wide and 1 inch high inside the margins.
-/
def validatePage_dimensions : Prop :=
  ∀ (p : PageSettings) (_h : validatePage p = .ok ()),
    144 ≤ p.width ∧ p.width ≤ 2880 ∧ 144 ≤ p.height ∧ p.height ≤ 2880 ∧
    p.left + p.right + 72 ≤ p.width ∧ p.top + p.bottom + 72 ≤ p.height

/--PRIMARY SPEC
A successful mail merge, which creates personalized documents from a list of entries, uses between 1 and 1,000 entries.
-/
def mergeFiles_record_limit : Prop :=
  ∀ (s : Snapshot) (records : Array Lean.Json)
    (out : Lean.Json) (_h : mergeFiles s records = .ok out),
    0 < records.size ∧ records.size ≤ 1000

/--PRIMARY SPEC
Oversized files are refused. RTF text larger than 200 MB is always refused by the RTF reader, whatever it contains. A LeanWrite file is accepted only if it is at most 1 GB and the document in it has at most 10 million characters. Other limits are separate statements: at most 1,000 mail-merge records (`mergeFiles_record_limit`) and at most 10 million characters after any edit (`invariants_always_hold`). Not proved here: the limit of 128 nested groups in RTF and 64 levels in ODT, which are tested only; and how long a file takes to process.
-/
def oversized_files_are_refused : Prop :=
  (∀ (input : String), input.utf8ByteSize > 200000000 → ∃ message, Rtf.read input = .error message) ∧
  (∀ (file : Lean.Json) (s : Snapshot), readNative file = .ok s →
    file.compress.utf8ByteSize ≤ 1000000000 ∧ s.doc.size ≤ 10000000)

end LeanWrite.Spec
