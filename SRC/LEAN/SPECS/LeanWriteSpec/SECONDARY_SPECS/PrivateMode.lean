import LeanWrite

/-!
Secondary dependency specifications: PrivateMode.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
While Private mode is on, a query whose purpose is the system clipboard or an automatic recovery copy is answered with an error and no content.
-/
def private_mode_refuses_outbound_queries : Prop :=
  ∀ (s : State) (q : Query),
    s.preferences.privateMode = true →
    (q.purpose = .systemClipboard ∨ q.purpose = .recovery) →
    ∃ msg, s.answer q = .error msg

end LeanWrite.Spec
