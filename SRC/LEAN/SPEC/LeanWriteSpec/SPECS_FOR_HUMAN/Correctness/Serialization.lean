import LeanWrite

/-!
Primary root specifications: Serialization.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem.
-/
def supplementary_unicode_roundtrip : Prop :=
  ∀ (c : Char) (_h : 65536 ≤ c.toNat),
    (do
      let high ← Rtf.unicode {} ((0xd800 + (c.toNat - 65536) / 1024 : Nat) - 65536 : Int)
      let done ← Rtf.unicode high ((0xdc00 + (c.toNat - 65536) % 1024 : Nat) - 65536 : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document)

/--PRIMARY SPEC
The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
-/
def escape_supplementary : Prop :=
  ∀ (c : Char) (_h : 65536 ≤ c.toNat),
    Rtf.escape c = Rtf.unicodeEscape (0xd800 + (c.toNat - 65536) / 1024) ++
      Rtf.unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)

/--PRIMARY SPEC
No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.
-/
def no_full_snapshot_decoder : Prop :=
    ¬ ∃ decode : Lean.Json → Except String Snapshot,
    ∀ (s : Snapshot), (s.first ≤ s.last ∧ s.last ≤ s.doc.size) →
      decode (nativeFile s) = .ok s

/--PRIMARY SPEC
A document with default metadata reopens unchanged in the native format if its RTF round trip succeeds and the native size is within 10 MB.
-/
def nativeFile_roundtrip_unstructured : Prop :=
  ∀ (doc : Document), Rtf.read (Rtf.write doc) = .ok doc →
    (nativeFile {doc}).compress.utf8ByteSize ≤ 10000000 →
    readNative (nativeFile {doc}) = .ok {doc}

end LeanWrite.Spec
