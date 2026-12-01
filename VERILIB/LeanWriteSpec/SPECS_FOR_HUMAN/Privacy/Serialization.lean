import LeanWrite

/-!
Primary root specifications: Serialization.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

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

end LeanWrite.Spec
