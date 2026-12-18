import LeanWrite.Protocol

/-!
# The engine's contact with the outside world

The engine is a loop: read one request line, answer with one reply line.
It is written in three parts so that this is visible in the types.

* `engineResult` and `engineStep` are ordinary functions. They compute the
  reply to one request line and the state to keep. They perform no input or
  output at all.
* `engineLoop` is the loop. It is written for *any* setting `m` and is handed
  exactly two operations: `readLine` and `writeLine`. It is given nothing
  else, so it has no operation with which to open a file, use the network,
  use a device or start another program.
* `main` is the running program: `engineLoop` connected to the request and
  reply channel the app provides (standard input and standard output).
-/
namespace LeanWrite

/-- What one request line asks for, carried out: the next state and the reply,
or an error message. -/
def engineResult (editor : State) (line : String) : Except String (State × Lean.Json) := do
  if line.utf8ByteSize > 1200000000 then throw "Request exceeds the protocol size limit."
  if hasHugeExponent line then throw "The file holds a number that is too large (an exponent of 1000 or more)."
  handle editor (← Lean.Json.parse line)

/-- One turn of the engine: the state to keep and the reply line to write.
A rejected request keeps the state it had. -/
def engineStep (editor : State) (line : String) : State × String :=
  match engineResult editor line with
  | .ok (next, reply) => (next, reply.compress)
  | .error message => (editor, (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)]).compress)

/-- The engine's whole behaviour, given only a way to read a request line and
a way to write a reply line. An empty line (end of input) stops it. -/
def engineLoop {m : Type → Type} [Monad m] (readLine : m String) (writeLine : String → m Unit) : m Unit := do
  let mut editor : State := {}
  repeat
    let line ← readLine
    if line.isEmpty then break
    let (next, reply) := engineStep editor line
    editor := next
    writeLine reply

end LeanWrite

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  LeanWrite.engineLoop input.getLine (fun reply => do output.putStrLn reply; output.flush)
