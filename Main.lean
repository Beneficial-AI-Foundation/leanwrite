import LeanWord.Protocol

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut editor : LeanWord.Editor := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      if line.utf8ByteSize > 12000000 then throw "Request exceeds the protocol size limit."
      LeanWord.handle editor (← Lean.Json.parse line)
    let reply ← match result with
      | .ok (next, reply) =>
        editor := next
        pure reply
      | .error message => pure (LeanWord.obj [("ok", Lean.toJson false), ("error", Lean.toJson message)])
    output.putStrLn reply.compress
    output.flush
