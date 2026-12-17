import LeanWrite

/-!
Primary root specifications: Protocol.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary. The main_uses_dispatch contract ties this model to production.
def dispatchReply {α : Type} (e : Editor) (result : Except String (Editor × Lean.Json))
    (k : Lean.Json → Editor → IO α) : IO α :=
  match result with
  | .ok (next, reply) => do
    let reply ← pure reply
    k reply next
  | .error message => do
    let reply ← pure (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)])
    k reply e

/--PRIMARY SPEC
The real executable entry point is definitionally the modeled command loop, so the dispatch results describe production control flow.
-/
def main_uses_dispatch : Prop :=
    main = (do
    let input ← IO.getStdin
    let output ← IO.getStdout
    let _ ← forIn ({} : Lean.Loop) ({} : Editor) fun _ editor => do
      let line ← input.getLine
      if line.isEmpty then pure (.done editor)
      else
        let result := do
          if line.utf8ByteSize > 12000000 then throw "Request exceeds the protocol size limit."
          handle editor (← Lean.Json.parse line)
        dispatchReply editor result fun reply next => do
          output.putStrLn reply.compress
          output.flush
          pure (.yield next)
    pure ())

/--PRIMARY SPEC
In the dispatch model, a rejected command sends an error reply and passes the original editor unchanged to the continuation.
-/
def rejected_command_preserves_state : Prop :=
  ∀ {α : Type} (e : Editor)
    (result : Except String (Editor × Lean.Json)) (message : String)
    (k : Lean.Json → Editor → IO α) (_h : result = .error message),
    dispatchReply e result k =
      k (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)]) e

/--PRIMARY SPEC
In the dispatch model, an accepted command passes its returned editor and reply to the continuation.
-/
def accepted_command_uses_next : Prop :=
  ∀ {α : Type} (e next : Editor) (reply : Lean.Json)
    (k : Lean.Json → Editor → IO α),
    dispatchReply e (.ok (next, reply)) k = k reply next

/--PRIMARY SPEC
An ordinary JSON replacement returns the expected characters and cursor when the edit and the resulting document pass their respective checks. The single-newline insertion case can continue or end a list and has separate behavior.
-/
def handle_replace_result : Prop :=
  ∀ (e next : Editor) (request : Lean.Json) (a b : Nat) (input : String),
    request.getObjValAs? String "op" = .ok "replace" →
    request.getObjValAs? Nat "first" = .ok a →
    request.getObjValAs? Nat "last" = .ok b →
    request.getObjValAs? String "text" = .ok input →
    (a ≠ b ∨ normalizeNewlines input ≠ "\n") →
    checkText (normalizeNewlines input) = .ok () →
    let added := textDocument (normalizeNewlines input) e.now.typing
    e.replaceRich a b added = .ok next →
    validateCommandResult e next = .ok () →
    let cursor := a + added.size
    handle e request = .ok (next, response next) ∧
    next.now.first = cursor ∧ next.now.last = cursor ∧
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
        (e.now.doc.toList.drop b).map (·.char)

end LeanWrite.Spec
