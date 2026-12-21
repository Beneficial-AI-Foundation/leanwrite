import Challenge.Definitions.Correctness.CommandHandling

namespace LeanWrite.Proofs

/-- When the Lean engine rejects a request, it replies with the error message and keeps exactly the state it had before the request. -/
theorem rejected_command_preserves_state : Spec.rejected_command_preserves_state := sorry

/-- When the Lean engine accepts a request, the state it keeps for the next request is the one the request produced, and the reply it writes is that request's reply. -/
theorem accepted_command_uses_next : Spec.accepted_command_uses_next := sorry

/-- Each request name selects exactly one command or query, with the values given in the request. For every name the app can send, the request is decoded into the command or query listed here, reading the listed values from the request; if a required value is missing or has the wrong type, the request is refused. A request whose name is not in the list is refused as an unknown operation. The step from a menu item to the request is in the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) and is not covered. -/
theorem request_names_select_the_listed_commands : Spec.request_names_select_the_listed_commands := sorry

/-- Each command runs exactly the engine function of that name, with the values the command carries. This is the complete table: for every command there is, carrying it out is the listed function applied to the current state. Three search commands also report what they found. The five file-opening commands first check what was read from the file (`admitDocument`, `admitSnapshot`) and refuse it if the check fails. Not covered here: the preferences guard applied afterwards, which is the subject of the Private mode specifications. -/
theorem commands_run_the_named_functions : Spec.commands_run_the_named_functions := sorry

/-- An ordinary JSON replacement returns the expected characters and cursor when the edit and the resulting document pass their respective checks, including the engine limits, consistency check and native reopen checks. The single-newline insertion case can continue or end a list and has separate behavior. -/
theorem handle_replace_result : Spec.handle_replace_result := sorry

end LeanWrite.Proofs
