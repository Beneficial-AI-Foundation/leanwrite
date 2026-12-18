import LeanWrite.Command

/-!
# Showing the state and answering requests

Two things live here.

`response` is the view: it describes the state to the native adapter, which
draws the window from it. It is computed from the state and changes nothing.
Lean itself never draws on the screen; this description is all the adapter
receives.

`handle` processes one request: decode it, carry it out with `State.apply` or
`State.answer`, check the size limits, and build the reply. `Main.lean` calls
`handle` once per line of input.
-/

open Lean
namespace LeanWrite

/-! ## The view -/

def runs (doc : Document) : Json := Id.run do
  let mut result : Array Json := #[]
  let mut text := ""
  let mut style : Style := {}
  for g in doc do
    if g.style != style && !text.isEmpty then
      result := result.push (obj [("text", toJson text), ("style", toJson style)])
      text := ""
    style := g.style
    text := text.push g.char
  if !text.isEmpty then result := result.push (obj [("text", toJson text), ("style", toJson style)])
  return .arr result

def response (e : State) (extra : List (String × Json) := []) : Json :=
  obj ([("ok", toJson true), ("runs", runs e.now.doc),
    ("first", toJson e.now.first), ("last", toJson e.now.last),
    ("typing", toJson e.now.typing), ("dirty", toJson e.dirty),
    ("canUndo", toJson (!e.history.past.isEmpty)), ("canRedo", toJson (!e.history.future.isEmpty)),
    ("page", toJson e.now.page), ("annotations", toJson e.now.annotations),
    ("styles", toJson e.now.styles), ("tracking", toJson e.now.tracking),
    ("revisions", .arr (e.now.revisions.map fun r => obj [("id", toJson r.id),
      ("first", toJson r.first), ("last", toJson r.last), ("deleted", toJson (plainText r.before)),
      ("author", toJson r.author), ("date", toJson r.date),
      -- the later changes that deleted across this deletion, and where in their text it stood
      ("parked", toJson r.parked),
      -- a formatting change keeps the text and changes only how it looks
      ("formatting", toJson (plainText r.before == plainText (e.now.doc.extract r.first r.last)))])),
    ("outline", outline e.now), ("characters", toJson e.now.doc.size),
    -- the bullet or number of each list item: paragraph start, text to show
    ("markers", .arr ((listMarkers e.now).map fun (p, m) => .arr #[toJson p, toJson m])),
    ("preferences", toJson e.preferences),
    -- words to underline: computed only when the user has spelling checks on
    ("misspelled", toJson (if e.preferences.checkSpelling then
      (misspellings e.system.dictionary e.now.doc).map (fun (a, b) => #[a, b]) else #[]))] ++ extra)

/-! ## Limits every state must meet

A command whose result breaks one of these limits is rejected, so the state
stays as it was.
-/

def checkLimits (before after : State) : Except String Unit := do
  if after.now.doc != before.now.doc then
    -- The tables are computed once and shared by the three checks below.
    let t := Rtf.tables after.now.doc
    -- More than 256 fonts or colours: the full check finds which limit was passed first.
    if t.1.size > 256 || t.2.size > 256 then Rtf.validateDocumentTables after.now.doc
    if Rtf.writeSize t after.now.doc > Rtf.maxBytes then
      throw "This change would exceed the 200 MB RTF save limit. The document was not changed."
    unless Rtf.fitsWith t after.now.doc do
      throw "This change would give text that cannot be saved without loss. The document was not changed."
  if after.now.annotations.size > 1000 then throw "At most 1000 document annotations are supported."
  if after.now.revisions.size > 1000 then throw "Resolve some tracked changes before adding more."
  for m in after.now.annotations do validateAnnotation after.now.doc m

/-! ## The well-formedness check

`State.wellFormed` says what every state the engine keeps must satisfy.
`handle` evaluates it on the result of every request and refuses the request
if it fails, so a state that is not well formed is never kept, whatever the
commands do. -/

def State.wellFormed (e : State) : Bool :=
  e.now.wellFormed && e.history.past.length + e.history.future.length ≤ 100

/-- Every snapshot kept for Undo or Redo is well formed. Not evaluated while
the engine runs; used to state what the commands preserve. -/
def State.historyWellFormed (e : State) : Bool :=
  e.history.past.all Snapshot.wellFormed && e.history.future.all Snapshot.wellFormed

/-- Well formed now, and everything Undo or Redo could bring back is too. -/
def State.sound (e : State) : Bool := e.wellFormed && e.historyWellFormed

/-! ## One request -/

/-- A document is kept only if the file Save would write for it can be opened
again: it passes the checks applied to opened files and fits in 1 GB. -/
def reopenCheck (s : Snapshot) : Except String Unit := do
  validateNative s
  if (nativeFile s).compress.utf8ByteSize > 1000000000 then
    throw "Document exceeds the 1 GB native format limit."


def handle (e : State) (j : Json) : Except String (State × Json) := do
  let (next, extra) ← match ← parseRequest j with
    | .command c => e.apply c
    | .query q => do pure (e, ← e.answer q)
  checkLimits e next
  unless next.wellFormed do
    throw "Internal consistency check failed. The document was not changed."
  reopenCheck next.now
  return (next, response next extra)

/-- The scan state of `hasHugeExponent`: inside a string, after a backslash in one, the
previous character, digits seen in a positive exponent (`none` when not in one), and
whether a too large exponent was found. -/
structure ExponentScan where
  inString : Bool := false
  escaped : Bool := false
  previous : Char := ' '
  exponent : Option Nat := none
  found : Bool := false

/-- One character of `hasHugeExponent`'s scan. Only numbers outside JSON strings count. -/
def ExponentScan.step (s : ExponentScan) (c : Char) : ExponentScan :=
  if s.found then s
  else if s.inString then
    if s.escaped then { s with escaped := false, previous := c }
    else if c == '\\' then { s with escaped := true, previous := c }
    else if c == '"' then { s with inString := false, previous := c }
    else { s with previous := c }
  else
    match s.exponent with
    | some n =>
      if c.isDigit then
        if n + 1 > 3 then { s with found := true } else { s with exponent := some (n + 1), previous := c }
      else if c == '+' && n == 0 then { s with previous := c }
      else { s with exponent := none, previous := c, inString := c == '"' }
    | none =>
      if (c == 'e' || c == 'E') && s.previous.isDigit then { s with exponent := some 0, previous := c }
      else { s with previous := c, inString := c == '"' }

/-- True when a JSON text holds a number whose positive exponent has more than three digits
(1e1000 or larger). Reading such a number computes a power of ten of that size, which can take
minutes and gigabytes, or stop the engine; no document or merge file needs one. -/
def hasHugeExponent (line : String) : Bool :=
  (line.foldl ExponentScan.step {}).found

end LeanWrite
