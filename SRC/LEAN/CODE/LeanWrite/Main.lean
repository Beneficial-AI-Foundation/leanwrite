import LeanWrite.Protocol

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut editor : LeanWrite.Editor := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      if line.utf8ByteSize > 12000000 then throw "Request exceeds the protocol size limit."
      LeanWrite.handle editor (← Lean.Json.parse line)
    let reply ← match result with
      | .ok (next, reply) =>
        editor := next
        pure reply
      | .error message => pure (LeanWrite.obj [("ok", Lean.toJson false), ("error", Lean.toJson message)])
    output.putStrLn reply.compress
    output.flush
