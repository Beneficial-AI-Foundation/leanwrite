import LeanWrite

/-!
# 6. File representation and Unicode — distinguish guarantees from limits

Interchange matters for data integrity, but the proved scope is narrow: Unicode-unit conversion and intentional native-state omissions. These contracts do not promise lossless whole-file I/O, filesystem reliability, network privacy or file privacy.


SECONDARY specifications: Internal supporting laws for reasoning about the user-facing contracts. Users need not read these helper statements.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
The RTF writer encodes each supplementary character using the stated high-surrogate and low-surrogate escape formula.
-/
def escape_supplementary : Prop :=
  ∀ (c : Char) (_h : 65536 ≤ c.toNat),
    Rtf.escape c = Rtf.unicodeEscape (0xd800 + (c.toNat - 65536) / 1024) ++
      Rtf.unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)

/--SECONDARY SPEC
A valid high surrogate is stored as pending state with one fallback character in the default Unicode-unit decoder.
-/
def utf16_high_unit : Prop :=
  ∀ (hi : Nat) (_hlo : 0xd800 ≤ hi) (_hhi : hi ≤ 0xdbff),
    Rtf.unicode {} ((hi : Int)) = .ok {highSurrogate := some hi, fallback := 1}

/--SECONDARY SPEC
For a 16-bit unit in the upper half, its signed RTF representation decodes exactly like the unsigned value.
-/
def utf16_signed_unit : Prop :=
  ∀ (p : Rtf.Parser) (n : Nat) (_hlo : 32768 ≤ n) (_hhi : n ≤ 65535),
    Rtf.unicode p ((n : Int) - 65536) = Rtf.unicode p ((n : Int))

/--SECONDARY SPEC
A valid surrogate pair denoting a supplementary character decodes to exactly that character with default style.
-/
def utf16_pair_decodes : Prop :=
  ∀ (hi lo : Nat) (_hh : 0xd800 ≤ hi ∧ hi ≤ 0xdbff) (_hl : 0xdc00 ≤ lo ∧ lo ≤ 0xdfff)
    (c : Char) (_hc : 0x10000 + (hi - 0xd800) * 1024 + lo - 0xdc00 = c.toNat)
    (_large : 65536 ≤ c.toNat),
    (do
      let high ← Rtf.unicode {} (hi : Int)
      let done ← Rtf.unicode high (lo : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document)

end LeanWrite.Spec
