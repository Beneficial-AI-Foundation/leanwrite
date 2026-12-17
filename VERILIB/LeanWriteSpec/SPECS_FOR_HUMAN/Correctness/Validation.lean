import LeanWrite

/-!
Primary root specifications: Validation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Successful record merging requires no pending revisions and tracking to be disabled.
-/
def mergeRecord_requires_resolved_tracking : Prop :=
  ∀ (s out : Snapshot) (record : Lean.Json)
    (_h : mergeRecord s record = .ok out),
    s.revisions.isEmpty = true ∧ s.tracking = false

/--PRIMARY SPEC
Page settings pass validation exactly when dimensions, margins, headers, footers, page numbers and running text meet their limits.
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
    (∀ c ∈ p.footer.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12))

/--PRIMARY SPEC
An annotation passes validation exactly when its range, kind, fields, text and kind-specific requirements are valid. Document-wide count, identifier uniqueness and bookmark uniqueness are enforced at their respective entry points.
-/
def validateAnnotation_iff : Prop :=
  ∀ (doc : Document) (m : Annotation), validateAnnotation doc m = .ok () ↔
    m.first ≤ m.last ∧ m.last ≤ doc.size ∧
    m.kind ∈ ["heading", "bookmark", "link", "comment", "endnote", "section",
      "image", "table", "style", "toc", "reference", "footnote"] ∧
    0 < m.id ∧ m.text.length ≤ 10000 ∧ m.data.utf8ByteSize ≤ 4000000 ∧
    0 < m.level ∧ m.level ≤ 1000 ∧
    (∀ c ∈ m.text.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12)) ∧
    (m.kind = "heading" → m.level ≤ 6) ∧
    (m.kind = "link" → m.text.startsWith "https://" = true ∨
      m.text.startsWith "http://" = true ∨ m.text.startsWith "mailto:" = true ∨
      m.text.startsWith "#" = true) ∧
    (m.kind = "image" → m.level ≤ 480 ∧ m.last = m.first + 1 ∧
      doc[m.first]!.char.toNat = 65532 ∧ 0 < m.data.length ∧
      (∀ c ∈ m.data.toList, c.isAlphanum = true ∨ "+/=".contains c = true)) ∧
    (m.kind = "table" → m.level ≤ 20 ∧
      let cells := doc.extract m.first m.last
      let count := cells.foldl (fun n g => n + (if g.char = '\n' then 1 else 0)) 0
      0 < count ∧ count % m.level = 0 ∧ cells[cells.size - 1]!.char = '\n' ∧
      (0 < m.first → doc[m.first - 1]!.char = '\n'))

end LeanWrite.Spec
