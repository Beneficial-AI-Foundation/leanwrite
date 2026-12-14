import LeanWrite

/-!
Primary root specifications: EngineIsolation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.

All five statements below are the same formal fact, stated once in
`SECONDARY_SPECS/EngineIsolation.lean`: the running engine is the
request-and-reply loop. Each description draws one consequence of it. The
step from "the loop is handed only two operations" to "it cannot do anything
else" rests on how Lean's types work and is not itself a Lean theorem.
They are about the Lean engine, not the macOS part of the app.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary: the fact all five descriptions rest on. The
-- running engine is the request-and-reply loop, connected to the channel the
-- app provides. The same equation is the secondary specification
-- `engine_only_reads_requests_and_writes_replies`, whose proof these use.
abbrev engineIsRequestReplyLoop : Prop :=
  main = (do
    let input ← IO.getStdin
    let output ← IO.getStdout
    engineLoop input.getLine (fun reply => do output.putStrLn reply; output.flush))

/--PRIMARY SPEC
The Lean engine never uses the camera. It has no way to: its only contact with the outside world is reading requests from the app and writing replies to it. This is about the Lean engine, not the macOS part of the app.
-/
def engine_never_uses_camera : Prop :=
  engineIsRequestReplyLoop

/--PRIMARY SPEC
The Lean engine never uses the microphone. It has no way to: its only contact with the outside world is reading requests from the app and writing replies to it. This is about the Lean engine, not the macOS part of the app.
-/
def engine_never_uses_microphone : Prop :=
  engineIsRequestReplyLoop

/--PRIMARY SPEC
The Lean engine never opens a network connection and never reads or writes a file itself. Its only contact with the outside world is reading requests from the app and writing replies to it, so a document can leave the engine only inside a reply to the app.
-/
def engine_has_no_network_or_file_access : Prop :=
  engineIsRequestReplyLoop

/--PRIMARY SPEC
Opening a document in the Lean engine never runs anything and never fetches anything. The engine can only read requests from the app and write replies to it, so no file it is given can make it start a program, run a script or load anything from elsewhere. This is about the Lean engine, not the software that reads Word, HTML and Pages files before the engine sees them.
-/
def engine_opening_never_runs_anything : Prop :=
  engineIsRequestReplyLoop

/--PRIMARY SPEC
A document cannot make the Lean engine read or write any other file. Links and images in a document are stored as data and are never followed by the engine, which can only read requests from the app and write replies to it.
-/
def engine_document_cannot_touch_other_files : Prop :=
  engineIsRequestReplyLoop

end LeanWrite.Spec
