import LeanWrite

/-!
Primary root specifications: EngineIsolation.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.

There is one statement here. Until 16 December 2026 there were five more, about
the camera, the microphone, the network and files, running things on opening, and
other files. All five were this same equation under different names, so they were
withdrawn and are now listed as consequences in the description below. The step
from "the loop is handed only two operations" to "it cannot do anything else"
rests on how Lean's types work and is not itself a Lean theorem.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
The Lean engine's only contact with the outside world is reading requests from the app and writing replies to it. What Lean checks is one equation, which holds by definition: the running engine is exactly the request-and-reply loop, connected to the one channel the app provides. That loop is written against an interface with two operations only, read a line and write a line. The following are consequences. They are true by construction, through Lean's types, and are not themselves theorems: a function that is handed only those two operations has no other way to act. The engine has no way to use the camera or the microphone. It cannot open a network connection, and it cannot read or write a file itself, so a document can leave the engine only inside a reply to the app. Opening a document cannot make the engine start a program, run a script or fetch anything. A document cannot make the engine read or write any other file: links and images are stored as data and are never followed. All of this is about the Lean engine. It is not about the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux), which does use files and the screen, nor about the software that reads Word, HTML and Pages files before the engine sees them.
-/
def engine_only_reads_requests_and_writes_replies : Prop :=
  main = (do
    let input ← IO.getStdin
    let output ← IO.getStdout
    engineLoop input.getLine (fun reply => do output.putStrLn reply; output.flush))

end LeanWrite.Spec
