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

/--PRIMARY SPEC
Page settings pass validation exactly when dimensions, margins, headers, footers, page numbers, running text and tab stops meet their limits.
-/
def validatePage_iff : Prop :=
  ∀ (p : PageSettings), validatePage p = .ok () ↔
    144 ≤ p.width ∧ p.width ≤ 2880 ∧ 144 ≤ p.height ∧ p.height ≤ 2880 ∧
    p.left + p.right + 72 ≤ p.width ∧ p.top + p.bottom + 72 ≤ p.height ∧
    (p.header.isEmpty = false → 36 ≤ p.top) ∧
    (p.footer.isEmpty = false → 36 ≤ p.bottom) ∧
    (p.numbers = true → 24 ≤ p.bottom) ∧
    p.header.length ≤ 256 ∧ p.footer.length ≤ 256 ∧
    (∀ c ∈ p.header.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)) ∧
    (∀ c ∈ p.footer.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)) ∧
    (tabStops p).isSome = true

/--PRIMARY SPEC
An annotation passes validation exactly when its range, kind, fields, text and kind-specific requirements are valid. Document-wide count, identifier uniqueness and bookmark uniqueness are enforced at their respective entry points.
-/
def validateAnnotation_iff : Prop :=
  ∀ (doc : Document) (m : Annotation), validateAnnotation doc m = .ok () ↔
    m.first ≤ m.last ∧ m.last ≤ doc.size ∧
    m.kind ∈ ["heading", "bookmark", "link", "comment", "endnote", "section",
      "image", "table", "style", "toc", "reference", "footnote", "pagenumber", "pagecount"] ∧
    0 < m.id ∧ m.text.length ≤ 10000 ∧ m.data.utf8ByteSize ≤ 4000000 ∧
    0 < m.level ∧ m.level ≤ 1000 ∧
    (∀ c ∈ m.text.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)) ∧
    (m.kind = "heading" → m.level ≤ 6) ∧
    (m.kind = "link" → m.text.startsWith "https://" = true ∨
      m.text.startsWith "http://" = true ∨ m.text.startsWith "mailto:" = true ∨
      m.text.startsWith "#" = true) ∧
    (m.kind = "image" → m.level ≤ 480 ∧ m.last = m.first + 1 ∧
      doc[m.first]!.char.toNat = 65532 ∧ 0 < m.data.length ∧
      (∀ c ∈ m.data.toList, c.isAlphanum = true ∨ "+/=".contains c = true) ∧
      imageOptionsOk m = true) ∧
    (m.kind = "table" → m.level ≤ 20 ∧
      let cells := doc.extract m.first m.last
      let count := cells.foldl (fun n g => n + (if g.char = '\n' then 1 else 0)) 0
      0 < count ∧ count % m.level = 0 ∧ cells[cells.size - 1]!.char = '\n' ∧
      (0 < m.first → doc[m.first - 1]!.char = '\n') ∧
      (tableOptions m).isSome = true)

end LeanWrite.Spec
