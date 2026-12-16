import Challenge.Definitions.LeanWriteSpec.SPECS_FOR_HUMAN.Correctness.Protocol

namespace LeanWrite.Proofs

/-- The running editing program uses the same command-processing steps described by the mathematical model checked in the proofs. -/
theorem main_uses_dispatch : Spec.main_uses_dispatch := sorry

/-- In the proved command-processing model, rejecting a command produces an error reply and keeps the original stored editing state for the next step. -/
theorem rejected_command_preserves_state : Spec.rejected_command_preserves_state := sorry

/-- In the proved command-processing model, accepting a command passes its resulting stored editing state and reply to the next step. -/
theorem accepted_command_uses_next : Spec.accepted_command_uses_next := sorry

end LeanWrite.Proofs
