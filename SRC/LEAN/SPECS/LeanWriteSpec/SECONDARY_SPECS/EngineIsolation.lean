import LeanWrite

/-!
Secondary dependency specifications: EngineIsolation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--SECONDARY SPEC
The running Lean engine is exactly the request-and-reply loop, connected to the channel the app provides. The loop is written against an interface that offers two operations only, read a line and write a line, so it is handed no operation for files, the network, devices or other programs.
-/
def engine_only_reads_requests_and_writes_replies : Prop :=
  main = (do
    let input ← IO.getStdin
    let output ← IO.getStdout
    engineLoop input.getLine (fun reply => do output.putStrLn reply; output.flush))

end LeanWrite.Spec
