import Challenge.Definitions.Stability.InputChecks

namespace LeanWrite.Proofs

/-- Accepted page settings have a width and height of 2 to 40 inches and leave a text area at least 1 inch wide and 1 inch high inside the margins. -/
theorem validatePage_dimensions : Spec.validatePage_dimensions := sorry

/-- A successful mail merge, which creates personalized documents from a list of entries, uses between 1 and 1,000 entries. -/
theorem mergeFiles_record_limit : Spec.mergeFiles_record_limit := sorry

/-- Oversized files are refused. RTF text larger than 200 MB is always refused by the RTF reader, whatever it contains. A LeanWrite file is accepted only if it is at most 1 GB and the document in it has at most 10 million characters. Other limits are separate statements: at most 1,000 mail-merge records (`mergeFiles_record_limit`) and at most 10 million characters after any edit (`invariants_always_hold`). Not proved here: the limit of 128 nested groups in RTF and 64 levels in ODT, which are tested only; and how long a file takes to process. -/
theorem oversized_files_are_refused : Spec.oversized_files_are_refused := sorry

/-- Page settings pass validation exactly when dimensions, margins, headers, footers, page numbers, running text and tab stops meet their limits. -/
theorem validatePage_iff : Spec.validatePage_iff := sorry

/-- An annotation passes validation exactly when its range, kind, fields, text and kind-specific requirements are valid. Document-wide count, identifier uniqueness and bookmark uniqueness are enforced at their respective entry points. -/
theorem validateAnnotation_iff : Spec.validateAnnotation_iff := sorry

end LeanWrite.Proofs
