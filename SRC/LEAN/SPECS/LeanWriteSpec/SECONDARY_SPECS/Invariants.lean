import LeanWrite

/-!
Secondary dependency specifications: Invariants.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
Whenever the engine accepts a request, the resulting state passes the well-formedness check.
-/
def accepted_request_is_well_formed : Prop :=
  ∀ (e next : State) (j reply : Lean.Json),
    handle e j = .ok (next, reply) → next.wellFormed = true

/--SECONDARY SPEC
One turn of the engine keeps a well-formed state well formed, whether the request is accepted or rejected.
-/
def engine_step_keeps_well_formed : Prop :=
  ∀ (e : State) (line : String),
    e.wellFormed = true → (engineStep e line).1.wellFormed = true

/--SECONDARY SPEC
After any sequence of requests, starting from a new empty document, the state passes the well-formedness check.
-/
def engine_states_pass_check : Prop :=
  ∀ (lines : List String),
    (lines.foldl (fun e line => (engineStep e line).1) ({} : State)).wellFormed = true

/--SECONDARY SPEC
Call a state sound if it is well formed and every document that Undo or Redo could bring back is well formed too. Whenever a command other than the five that open a file succeeds on a sound state, the resulting state is sound.
-/
def editing_commands_keep_state_sound : Prop :=
  ∀ (e next : State) (c : Command) (extra : Extras),
    e.sound = true → c.opensFile = false →
    e.apply c = .ok (next, extra) → next.sound = true

/--SECONDARY SPEC
After any sequence of requests, starting from a new empty document, the state is sound: it is well formed, and so is every document that Undo or Redo could bring back.
-/
def engine_states_are_sound : Prop :=
  ∀ (lines : List String),
    (lines.foldl (fun e line => (engineStep e line).1) ({} : State)).sound = true

end LeanWrite.Spec
