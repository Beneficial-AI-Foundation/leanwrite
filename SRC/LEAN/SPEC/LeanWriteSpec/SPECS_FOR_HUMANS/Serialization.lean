import LeanWrite

/-!
# 6. File representation and Unicode — distinguish guarantees from limits

Interchange matters for data integrity, but the proved scope is narrow: Unicode-unit conversion and intentional native-state omissions. These contracts do not promise lossless whole-file I/O, filesystem reliability, network privacy or file privacy.


PRIMARY specifications: User-facing guarantees and documented limits. Read the explicit hypotheses and scope of each promise.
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
Changing selection endpoints does not change the saved native representation: the format intentionally omits selection.
-/
def nativeFile_omits_selection : Prop :=
  ∀ (s : Snapshot) (a b : Nat),
    nativeFile {s with first := a, last := b} = nativeFile s

/--PRIMARY SPEC
Changing the style for future typing does not change the native file: this transient state is not serialized.
-/
def nativeFile_omits_typing : Prop :=
  ∀ (s : Snapshot) (st : Style),
    nativeFile {s with typing := st} = nativeFile s

/--PRIMARY SPEC
No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim.
-/
def no_full_snapshot_decoder : Prop :=
    ¬ ∃ decode : Lean.Json → Except String Snapshot,
    ∀ (s : Snapshot), (s.first ≤ s.last ∧ s.last ≤ s.doc.size) →
      decode (nativeFile s) = .ok s

end LeanWrite.Spec
