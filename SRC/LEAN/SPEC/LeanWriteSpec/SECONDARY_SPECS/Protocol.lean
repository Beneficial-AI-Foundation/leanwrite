import LeanWriteSpec.SPECS_FOR_HUMANS.Protocol

/-!
# 7. Command dispatch — retain state when a command is rejected

These contracts connect a small continuation model to the actual Lean command loop. They concern which editor state reaches the next step; they do not constrain AppKit, filesystem effects, networking or operating-system behavior.


SECONDARY specifications: Internal supporting laws for reasoning about the user-facing contracts. Users need not read these helper statements.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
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

end LeanWrite.Spec
