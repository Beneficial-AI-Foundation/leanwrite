import LeanWrite.Structure
open Lean
namespace LeanWrite

-- Merge fields are discovered in the original template. Replacement strings
-- are literal: a value containing another {{field}} is never expanded again.
def mergeRecord (template : Snapshot) (record : Json) : Except String Snapshot := do
  unless template.revisions.isEmpty && !template.tracking do throw "Resolve changes and disable tracking in the merge template."
  let chars := template.doc.map (·.char)
  let mut edits : Array (Nat × Nat × String) := #[]
  let mut i := 0
  while i + 1 < chars.size do
    if chars[i]! == '{' && chars[i+1]! == '{' then
      let start := i
      i := i + 2
      let keyStart := i
      while i + 1 < chars.size && !(chars[i]! == '}' && chars[i+1]! == '}') do i := i + 1
      unless i + 1 < chars.size do throw "Unclosed {{field}} in the template."
      let key := (String.ofList ((chars.extract keyStart i).toList)).trimAscii.toString
      if key.isEmpty then throw "Merge field name is empty."
      let value ← record.getObjValAs? String key
      checkText value
      edits := edits.push (start, i+2, value)
      i := i+2
    else i := i+1
  let mut e : Editor := { now := template }
  for (a,b,value) in edits.toList.reverse do
    e ← e.replaceRich a b (textDocument (normalizeNewlines value) template.doc[a]!.style)
  return { e.now with first := 0, last := 0 }

def mergeFiles (s : Snapshot) (records : Array Json) : Except String Json := do
  unless records.size > 0 && records.size ≤ 1000 do throw "Merge requires 1 to 1000 JSON records."
  let mut files := #[]
  let mut bytes := 0
  for record in records do
    let result ← mergeRecord s record
    let file := nativeFile result
    bytes := bytes + file.compress.utf8ByteSize
    if bytes > 10000000 then throw "Merged batch exceeds 10 MB. Split it into smaller batches."
    files := files.push file
  return .arr files
end LeanWrite
