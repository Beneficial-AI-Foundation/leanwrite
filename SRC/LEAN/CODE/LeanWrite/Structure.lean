import LeanWrite.Rtf

open Lean
namespace LeanWrite

def validatePage (p : PageSettings) : Except String Unit := do
  unless 144 ≤ p.width && p.width ≤ 2880 && 144 ≤ p.height && p.height ≤ 2880 do
    throw "Page dimensions must be 144 to 2880 points."
  unless p.left + p.right + 72 ≤ p.width && p.top + p.bottom + 72 ≤ p.height do
    throw "Margins must leave at least 72 points of content in each dimension."
  if (!p.header.isEmpty && p.top < 36) || (!p.footer.isEmpty && p.bottom < 36) || (p.numbers && p.bottom < 24) then
    throw "Running headers/footers need 36-point margins; page numbers need 24 points below the body."
  unless p.header.length ≤ 256 && p.footer.length ≤ 256 do throw "Headers and footers are limited to 256 characters."
  checkText p.header
  checkText p.footer

def Editor.setPage (e : Editor) (j : Json) : Except String Editor := do
  let p := e.now.page
  let p : PageSettings := {
    width := ← fieldOr j "width" p.width, height := ← fieldOr j "height" p.height
    left := ← fieldOr j "left" p.left, right := ← fieldOr j "right" p.right
    top := ← fieldOr j "top" p.top, bottom := ← fieldOr j "bottom" p.bottom
    header := ← fieldOr j "header" p.header, footer := ← fieldOr j "footer" p.footer
    numbers := ← fieldOr j "numbers" p.numbers }
  validatePage p
  return e.commit { e.now with page := p }

def validateAnnotation (doc : Document) (m : Annotation) : Except String Unit := do
  checkRange doc m.first m.last
  unless ["heading", "bookmark", "link", "comment", "endnote", "section", "image", "table", "style", "toc", "reference", "footnote"].contains m.kind do
    throw "Unknown document annotation kind."
  unless m.id > 0 && m.text.length ≤ 10000 && m.data.utf8ByteSize ≤ 4000000 && m.level > 0 && m.level ≤ 1000 do
    throw "Annotation exceeds its limits."
  checkText m.text
  if m.kind == "heading" && m.level > 6 then throw "Heading levels are 1 to 6."
  if m.kind == "link" && !(m.text.startsWith "https://" || m.text.startsWith "http://" || m.text.startsWith "mailto:" || m.text.startsWith "#") then
    throw "Links must use http, https, mailto, or an internal #bookmark name."
  if m.kind == "image" then
    if m.level > 480 then throw "Image width is limited to 480 points."
    unless m.last == m.first + 1 && doc[m.first]!.char.toNat == 65532 do throw "Image must anchor one object replacement character."
    unless m.data.length > 0 && m.data.toList.all (fun c => c.isAlphanum || "+/=".contains c) do throw "Invalid image encoding."
  if m.kind == "table" then
    if m.level > 20 then throw "Tables support up to 20 columns."
    let cells := doc.extract m.first m.last
    let count := cells.foldl (fun n g => n + (if g.char == '\n' then 1 else 0)) 0
    unless count > 0 && count % m.level == 0 && cells[cells.size - 1]!.char == '\n' do
      throw "Table cells must remain newline-terminated with a complete number of rows."
    if m.first > 0 && doc[m.first - 1]!.char != '\n' then throw "A table must start at a paragraph boundary."

def Editor.annotate (e : Editor) (j : Json) : Except String Editor := do
  if e.now.annotations.size ≥ 1000 then throw "At most 1000 document annotations are supported."
  let m : Annotation := { id := e.now.nextId, kind := ← j.getObjValAs? String "kind", first := e.now.first, last := e.now.last, text := ← fieldOr j "text" "", data := ← fieldOr j "data" "", level := ← fieldOr j "level" 1 }
  validateAnnotation e.now.doc m
  if m.kind == "bookmark" && (m.text.isEmpty || e.now.annotations.any (fun a => a.kind == "bookmark" && a.text == m.text)) then
    throw "Bookmark names must be nonempty and unique."
  return e.commit { e.now with annotations := e.now.annotations.push m, nextId := e.now.nextId + 1 }

def Editor.removeAnnotation (e : Editor) (id : Nat) : Except String Editor := do
  let some m := e.now.annotations.find? (·.id == id) | throw "Annotation not found."
  if m.kind == "image" || m.kind == "footnote" then
    let next ← e.replaceRich m.first m.last #[]
    return e.commit next.now
  return e.commit { e.now with annotations := e.now.annotations.filter (·.id != id) }

def Editor.review (e : Editor) (id : Nat) (accept : Bool) : Except String Editor := do
  let some r := e.now.revisions.find? (·.id == id) | throw "Tracked change not found."
  let removed := { e with now := { e.now with revisions := e.now.revisions.filter (·.id != id), tracking := false } }
  if accept then return e.commit { removed.now with tracking := e.now.tracking }
  let restored ← removed.replaceRich r.first r.last r.before
  return e.commit { restored.now with tracking := e.now.tracking }

def nativeFile (s : Snapshot) : Json := Json.mkObj [
  ("format", toJson "LeanWrite"), ("version", toJson (1 : Nat)), ("rtf", toJson (Rtf.write s.doc)),
  ("page", toJson s.page), ("annotations", toJson s.annotations), ("styles", toJson s.styles),
  ("tracking", toJson s.tracking), ("nextId", toJson s.nextId),
  ("revisions", .arr (s.revisions.map fun r => Json.mkObj [("id", toJson r.id),
    ("first", toJson r.first), ("last", toJson r.last), ("before", toJson (Rtf.write r.before))]))]

def readNative (j : Json) : Except String Snapshot := do
  -- Accept the old persisted marker so existing user documents remain readable.
  let format ← j.getObjValAs? String "format"
  unless ["LeanWrite", "LeanWord"].contains format && (← j.getObjValAs? Nat "version") == 1 do
    throw "Unsupported LeanWrite file format or version."
  if j.compress.utf8ByteSize > 10000000 then throw "LeanWrite files are limited to 10 MB."
  let doc ← Rtf.read (← j.getObjValAs? String "rtf")
  let page ← j.getObjValAs? PageSettings "page"
  validatePage page
  let annotations ← j.getObjValAs? (Array Annotation) "annotations"
  if annotations.size > 1000 then throw "Too many annotations."
  let mut ids : Array Nat := #[]
  let mut bookmarks : Array String := #[]
  for m in annotations do
    validateAnnotation doc m
    if ids.contains m.id then throw "Duplicate annotation ID."
    ids := ids.push m.id
    if m.kind == "bookmark" then
      if m.text.isEmpty || bookmarks.contains m.text then throw "Bookmark names must be nonempty and unique."
      bookmarks := bookmarks.push m.text
  let styles ← j.getObjValAs? (Array NamedStyle) "styles"
  if styles.size > 100 then throw "Too many named styles."
  let mut names : Array String := #[]
  for s in styles do
    if names.contains s.name then throw "Duplicate named style."
    names := names.push s.name
    if s.name.isEmpty || s.name.length > 100 then throw "Invalid style name."
    let _ ← inlinePatch {} s.patch
    let _ ← paragraphPatch {} s.patch
  let tracking ← j.getObjValAs? Bool "tracking"
  let nextId ← j.getObjValAs? Nat "nextId"
  let mut revisions := #[]
  for r in (← (← j.getObjVal? "revisions").getArr?) do
    let id ← r.getObjValAs? Nat "id"
    let first ← r.getObjValAs? Nat "first"
    let last ← r.getObjValAs? Nat "last"
    checkRange doc first last
    if id == 0 || ids.contains id then throw "Duplicate revision ID."
    ids := ids.push id
    if revisions.any (fun r => (first < r.last && last > r.first) || (first == last && r.first < first && first < r.last)) then
      throw "Overlapping stored revisions are unsupported."
    revisions := revisions.push { id, first, last, before := ← Rtf.read (← r.getObjValAs? String "before") : Revision }
  if revisions.size > 1000 || ids.any (· ≥ nextId) then throw "Invalid revision count or next ID."
  return { doc, page, annotations, styles, tracking, revisions, nextId }

def Editor.defineStyle (e : Editor) (j : Json) : Except String Editor := do
  let name ← j.getObjValAs? String "name"
  unless !name.isEmpty && name.length ≤ 100 do throw "Style names must be 1 to 100 characters."
  let patch ← j.getObjVal? "patch"
  let _ ← inlinePatch {} patch
  let _ ← paragraphPatch {} patch
  let styles := (e.now.styles.filter (·.name != name)).push { name, patch, paragraph := ← fieldOr j "paragraph" true }
  if styles.size > 100 then throw "At most 100 named styles."
  let mut next := { e with now := { e.now with styles } }
  for m in e.now.annotations do
    if m.kind == "style" && m.text == name then
      next ← next.select m.first m.last
      next ← next.setInline patch
      if m.level == 1 then next ← next.setParagraph patch
  let selected ← next.select e.now.first e.now.last
  return e.commit selected.now

def Editor.applyNamedStyle (e : Editor) (name : String) : Except String Editor := do
  let some style := e.now.styles.find? (·.name == name) | throw "Named style not found."
  let next ← e.setInline style.patch
  let next ← if style.paragraph then next.setParagraph style.patch else pure next
  if e.now.first == e.now.last then return e.commit next.now
  let (a,b) := if style.paragraph then paragraphRange e.now.doc e.now.first e.now.last else (e.now.first,e.now.last)
  let marks := next.now.annotations.filter (fun m => !(m.kind == "style" && m.first < b && m.last > a))
  let m : Annotation := { id := e.now.nextId, kind := "style", first := a, last := b, text := name, level := if style.paragraph then 1 else 2 }
  return e.commit { next.now with annotations := marks.push m, nextId := e.now.nextId + 1 }

def fieldText (s : Snapshot) (kind target : String) : Except String String := do
  if kind == "toc" then
    let headings := (s.annotations.filter (·.kind == "heading")).qsort (fun a b => a.first < b.first)
    if headings.isEmpty then throw "Mark headings before generating a contents list."
    let mut text := "Contents\n"
    for m in headings do
      if s.annotations.any (fun f => (f.kind == "reference" || f.kind == "toc") && f.first < m.last && f.last > m.first) then
        throw "A heading cannot contain generated fields."
      text := text ++ String.ofList (List.replicate ((m.level - 1) * 2) ' ') ++ plainText (s.doc.extract m.first m.last) ++ "\n"
    return text
  let some m := s.annotations.find? (fun m => m.kind == "bookmark" && m.text == target) |
    return "[missing bookmark: " ++ target ++ "]"
  if s.annotations.any (fun f => (f.kind == "reference" || f.kind == "toc") && f.first < m.last && f.last > m.first) then
    throw "A cross-reference target cannot contain generated fields."
  return plainText (s.doc.extract m.first m.last)

def Editor.insertField (e : Editor) (kind target : String) : Except String Editor := do
  unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve changes and disable tracking before changing generated fields."
  let text ← fieldText e.now kind target
  let a := e.now.first
  let inserted ← e.replace a e.now.last text
  let selected ← inserted.select a (a + text.length)
  let marked ← selected.annotate (Json.mkObj [("kind", toJson kind), ("text", toJson target)])
  return e.commit marked.now

def Editor.updateFields (e : Editor) : Except String Editor := do
  unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve changes and disable tracking before updating fields."
  let ids := (e.now.annotations.filter (fun m => m.kind == "toc" || m.kind == "reference")).map (·.id)
  let mut next := e
  for id in ids do
    let some m := next.now.annotations.find? (·.id == id) | throw "Generated fields must not overlap."
    let replacement ← fieldText next.now m.kind m.text
    if plainText (next.now.doc.extract m.first m.last) != replacement then
      let updated ← next.replaceRich m.first m.last (textDocument replacement (if m.first < next.now.doc.size then next.now.doc[m.first]!.style else {}))
      next := { updated with now := { updated.now with annotations := (updated.now.annotations.filter (·.id != id)).push { m with last := m.first + replacement.length } } }
  return e.commit next.now

def outline (s : Snapshot) : Json := .arr (s.annotations.filterMap fun m =>
  if m.kind == "heading" || m.kind == "bookmark" || m.kind == "section" then
    some (Json.mkObj [("id", toJson m.id), ("kind", toJson m.kind), ("level", toJson m.level),
      ("first", toJson m.first), ("last", toJson m.last),
      ("text", toJson (if m.kind == "heading" then plainText (s.doc.extract m.first m.last) else m.text))])
  else none)

end LeanWrite
