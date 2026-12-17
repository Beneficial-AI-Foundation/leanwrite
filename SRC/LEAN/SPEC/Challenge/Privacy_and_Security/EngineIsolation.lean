import Challenge.Definitions.Privacy_and_Security.EngineIsolation

namespace LeanWrite.Proofs

/-- The Lean engine's only contact with the outside world is reading requests from the app and writing replies to it. What Lean checks is one equation, which holds by definition: the running engine is exactly the request-and-reply loop, connected to the one channel the app provides. That loop is written against an interface with two operations only, read a line and write a line. The following are consequences. They are true by construction, through Lean's types, and are not themselves theorems: a function that is handed only those two operations has no other way to act. The engine has no way to use the camera or the microphone. It cannot open a network connection, and it cannot read or write a file itself, so a document can leave the engine only inside a reply to the app. Opening a document cannot make the engine start a program, run a script or fetch anything. A document cannot make the engine read or write any other file: links and images are stored as data and are never followed. All of this is about the Lean engine. It is not about the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux), which does use files and the screen, nor about the software that reads Word, HTML and Pages files before the engine sees them. -/
theorem engine_only_reads_requests_and_writes_replies : Spec.engine_only_reads_requests_and_writes_replies := sorry

end LeanWrite.Proofs
