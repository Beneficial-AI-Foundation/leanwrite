import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Privacy.Serialization

namespace LeanWrite.Proofs

/-- Changing which text is selected does not change the contents saved in a LeanWrite file. The selection is not saved. -/
theorem nativeFile_omits_selection : Spec.nativeFile_omits_selection := sorry

/-- Changing the formatting for text you will type next does not change the contents saved in a LeanWrite file. That setting is not saved. -/
theorem nativeFile_omits_typing : Spec.nativeFile_omits_typing := sorry

end LeanWrite.Proofs
