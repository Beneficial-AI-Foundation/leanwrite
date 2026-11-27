import LeanWrite

/-!
# 6. File representation and Unicode — distinguish guarantees from limits

Interchange matters for data integrity, but the proved scope is narrow: Unicode-unit conversion and intentional native-state omissions. These contracts do not promise lossless whole-file I/O, filesystem reliability, network privacy or file privacy.
-/
namespace LeanWrite.Spec

/-- Every supplementary Unicode character is reconstructed from the signed surrogate pair used by the RTF encoder, starting with the default parser. This is not a complete-file round-trip theorem. -/
def supplementary_unicode_roundtrip : Prop :=
  ∀ (c : Char) (_h : 65536 ≤ c.toNat),
    (do
      let high ← Rtf.unicode {} ((0xd800 + (c.toNat - 65536) / 1024 : Nat) - 65536 : Int)
      let done ← Rtf.unicode high ((0xdc00 + (c.toNat - 65536) % 1024 : Nat) - 65536 : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document)

/-- The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula. -/
def escape_supplementary : Prop :=
  ∀ (c : Char) (_h : 65536 ≤ c.toNat),
    Rtf.escape c = Rtf.unicodeEscape (0xd800 + (c.toNat - 65536) / 1024) ++
      Rtf.unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)

/-- A valid high surrogate is stored as pending state with one fallback character in the default Unicode-unit decoder. -/
def utf16_high_unit : Prop :=
  ∀ (hi : Nat) (_hlo : 0xd800 ≤ hi) (_hhi : hi ≤ 0xdbff),
    Rtf.unicode {} ((hi : Int)) = .ok {highSurrogate := some hi, fallback := 1}

/-- For a 16-bit unit in the upper half, its signed RTF representation decodes exactly like the unsigned value. -/
def utf16_signed_unit : Prop :=
  ∀ (p : Rtf.Parser) (n : Nat) (_hlo : 32768 ≤ n) (_hhi : n ≤ 65535),
    Rtf.unicode p ((n : Int) - 65536) = Rtf.unicode p ((n : Int))

/-- A valid surrogate pair denoting a supplementary character decodes to exactly that character with default style. -/
def utf16_pair_decodes : Prop :=
  ∀ (hi lo : Nat) (_hh : 0xd800 ≤ hi ∧ hi ≤ 0xdbff) (_hl : 0xdc00 ≤ lo ∧ lo ≤ 0xdfff)
    (c : Char) (_hc : 0x10000 + (hi - 0xd800) * 1024 + lo - 0xdc00 = c.toNat)
    (_large : 65536 ≤ c.toNat),
    (do
      let high ← Rtf.unicode {} (hi : Int)
      let done ← Rtf.unicode high (lo : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document)

/-- Changing selection endpoints does not change the saved native representation: the format intentionally omits selection. -/
def nativeFile_omits_selection : Prop :=
  ∀ (s : Snapshot) (a b : Nat),
    nativeFile {s with first := a, last := b} = nativeFile s

/-- Changing the style for future typing does not change the native file: this transient state is not serialized. -/
def nativeFile_omits_typing : Prop :=
  ∀ (s : Snapshot) (st : Style),
    nativeFile {s with typing := st} = nativeFile s

/-- No decoder can recover every valid complete snapshot from the current native format, because distinct valid selections serialize identically. This is a proved limitation, not a lossless-content claim. -/
def no_full_snapshot_decoder : Prop :=
    ¬ ∃ decode : Lean.Json → Except String Snapshot,
    ∀ (s : Snapshot), (s.first ≤ s.last ∧ s.last ≤ s.doc.size) →
      decode (nativeFile s) = .ok s

end LeanWrite.Spec
