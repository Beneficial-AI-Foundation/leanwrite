import LeanWrite.Structure
open Lean
namespace LeanWrite

/-- The first position at or after `i` where `}}` begins, or the position
where fewer than two characters remain. -/
def fieldEnd (chars : Array Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if i + 1 < chars.size && !((chars.getD (i) default) == '}' && (chars.getD (i+1) default) == '}') then fieldEnd chars fuel (i + 1) else i

/-- Collect every `{{field}}` from position `i` on, with the text that replaces it. -/
def mergeFields (chars : Array Char) (record : Json) :
    Nat → Nat → Array (Nat × Nat × String) → Except String (Array (Nat × Nat × String))
  | 0, _, edits => pure edits
  | fuel + 1, i, edits =>
    if i + 1 < chars.size then
      if (chars.getD (i) default) == '{' && (chars.getD (i+1) default) == '{' then do
        let close := fieldEnd chars chars.size (i + 2)
        unless close + 1 < chars.size do throw "Unclosed {{field}} in the template."
        let key := (String.ofList ((chars.extract (i + 2) close).toList)).trimAscii.toString
        if key.isEmpty then throw "Merge field name is empty."
        let value ← record.getObjValAs? String key
        checkText value
        mergeFields chars record fuel (close + 2) (edits.push (i, close + 2, value))
      else mergeFields chars record fuel (i + 1) edits
    else pure edits

-- Merge fields are discovered in the original template. Replacement strings
-- are literal: a value containing another {{field}} is never expanded again.
def mergeRecord (template : Snapshot) (record : Json) : Except String Snapshot := do
  unless template.revisions.isEmpty && !template.tracking do throw "Resolve changes and disable tracking in the merge template."
  let chars := template.doc.map (·.char)
  let edits ← mergeFields chars record (chars.size + 1) 0 #[]
  let mut e : State := { now := template }
  for (a,b,value) in edits.toList.reverse do
    e ← e.replaceRich a b (textDocument (normalizeNewlines value) (template.doc.getD (a) default).style)
  return { e.now with first := 0, last := 0 }

/-- Merge each remaining record in turn. `bytes` is the size of the files
made so far, `files` the files themselves. -/
def mergeEach (s : Snapshot) : List Json → Nat → Array Json → Except String (Array Json)
  | [], _, files => pure files
  | record :: rest, bytes, files => do
    let result ← mergeRecord s record
    if bytes + (nativeFile result).compress.utf8ByteSize > 10000000 then
      throw "Merged batch exceeds 10 MB. Split it into smaller batches."
    mergeEach s rest (bytes + (nativeFile result).compress.utf8ByteSize) (files.push (nativeFile result))

def mergeFiles (s : Snapshot) (records : Array Json) : Except String Json := do
  unless records.size > 0 && records.size ≤ 1000 do throw "Merge requires 1 to 1000 JSON records."
  return .arr (← mergeEach s records.toList 0 #[])
end LeanWrite
