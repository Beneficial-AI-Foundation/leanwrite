import LeanWrite.Odt
import LeanWrite.Merge

open Lean
namespace LeanWrite

def obj := Json.mkObj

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

def response (e : Editor) (extra : List (String × Json) := []) : Json :=
  obj ([("ok", toJson true), ("runs", runs e.now.doc),
    ("first", toJson e.now.first), ("last", toJson e.now.last),
    ("typing", toJson e.now.typing), ("dirty", toJson e.dirty),
    ("canUndo", toJson (!e.past.isEmpty)), ("canRedo", toJson (!e.future.isEmpty)),
    ("page", toJson e.now.page), ("annotations", toJson e.now.annotations),
    ("styles", toJson e.now.styles), ("tracking", toJson e.now.tracking),
    ("revisions", .arr (e.now.revisions.map fun r => obj [("id", toJson r.id),
      ("first", toJson r.first), ("last", toJson r.last), ("deleted", toJson (plainText r.before))])),
    ("outline", outline e.now), ("characters", toJson e.now.doc.size)] ++ extra)

def validFontCatalogName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 128 && !(s.toList.any (fun c => c.toNat < 32))

-- Configuration belongs to the editor process, not to undoable document state.
def validateFontCatalog (catalog : Json) : Except String Json := do
  let entries ← catalog.getObj?
  let entries := entries.toList
  if entries.length > 16384 then throw "Font catalogue exceeds 16,384 entries."
  let mut normalized := []
  for (alias, value) in entries do
    let family := (← value.getObjValAs? String "font").trimAscii.toString
    let bold ← value.getObjValAs? Bool "bold"
    let italic ← value.getObjValAs? Bool "italic"
    unless validFontCatalogName alias && validFontCatalogName family do
      throw "Font catalogue names must have 1 to 128 characters and no control characters."
    normalized := (alias, obj [("font", toJson family), ("bold", toJson bold), ("italic", toJson italic)]) :: normalized
  return obj normalized

def normalizeFontStyle (catalog : Json) (style : Style) : Style :=
  match (do
    let alias ← catalog.getObjVal? style.font
    let font ← alias.getObjValAs? String "font"
    let bold ← alias.getObjValAs? Bool "bold"
    let italic ← alias.getObjValAs? Bool "italic"
    return { style with font, bold := style.bold || bold, italic := style.italic || italic }
    : Except String Style) with
  | .ok result => result
  | .error _ => style

def normalizeFontAliases (catalog : Json) (doc : Document) : Document :=
  doc.map fun g => { g with style := normalizeFontStyle catalog g.style }

-- Native format adapters provide data only; Lean validates and owns the snapshot.
def readInterchange (j : Json) : Except String Snapshot := do
  let entries ← j.getObjValAs? (Array Json) "runs"
  if entries.size > maxCharacters then throw "Too many imported text runs."
  let mut doc : Document := #[]
  for entry in entries do
    let text := normalizeNewlines (← entry.getObjValAs? String "text")
    checkText text
    if doc.size + text.length > maxCharacters then throw "Imported document exceeds 100,000 characters."
    let patch ← entry.getObjVal? "style"
    let style ← inlinePatch {} patch
    let style ← paragraphPatch style patch
    doc := doc ++ textDocument text style
  return { doc := normalizeParagraphs doc }

def validateCommandResult (e next : Editor) : Except String Unit := do
  if next.now.doc != e.now.doc then
    Rtf.validateDocumentTables next.now.doc
    if (Rtf.write next.now.doc).utf8ByteSize > Rtf.maxBytes then
      throw "This change would exceed the 2 MB RTF save limit. The document was not changed."
  if next.now.annotations.size > 1000 then throw "At most 1000 document annotations are supported."
  if next.now.revisions.size > 1000 then throw "Resolve some tracked changes before adding more."
  for m in next.now.annotations do validateAnnotation next.now.doc m
  if (nativeFile next.now).compress.utf8ByteSize > 10000000 then throw "Document exceeds the 10 MB native format limit."

def handle (e : Editor) (j : Json) : Except String (Editor × Json) := do
  let op ← j.getObjValAs? String "op"
  let mut next := e
  let mut extra := []
  match op with
  | "state" => pure ()
  | "openInterchange" =>
    let snapshot ← readInterchange j
    let snapshot := { snapshot with doc := normalizeFontAliases e.fontCatalog snapshot.doc }
    next := ({ now := snapshot, fontCatalog := e.fontCatalog } : Editor).markSaved
  | "mailMerge" => extra := [("files", ← mergeFiles e.now (← j.getObjValAs? (Array Json) "records"))]
  | "exportODT" => extra := [("content", toJson (← Odt.write e.now))]
  | "openODT" =>
    let doc ← Odt.read (← j.getObjVal? "xml")
    next := ({ now := { doc }, fontCatalog := e.fontCatalog } : Editor).markSaved
  | "page" => next ← e.setPage j
  | "annotate" => next ← e.annotate j
  | "removeAnnotation" => next ← e.removeAnnotation (← j.getObjValAs? Nat "id")
  | "defineStyle" => next ← e.defineStyle j
  | "applyNamedStyle" => next ← e.applyNamedStyle (← j.getObjValAs? String "name")
  | "tracking" => next := e.commit { e.now with tracking := ← j.getObjValAs? Bool "enabled" }
  | "review" => next ← e.review (← j.getObjValAs? Nat "id") (← j.getObjValAs? Bool "accept")
  | "exportNative" => extra := [("file", nativeFile e.now)]
  | "recoverNative" =>
    next := { now := ← readNative (← j.getObjVal? "file"), fontCatalog := e.fontCatalog }
  | "openNative" =>
    let snapshot ← readNative (← j.getObjVal? "file")
    next := ({ now := snapshot, fontCatalog := e.fontCatalog } : Editor).markSaved
  | "insertImage" =>
    unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve revisions and disable tracking before inserting an image."
    let a := e.now.first
    let inserted ← e.replace a e.now.last (String.singleton (Char.ofNat 65532))
    let selected ← inserted.select a (a + 1)
    let marked ← selected.annotate (obj [("kind", toJson "image"),
      ("text", toJson (← fieldOr j "caption" "" : String)), ("data", ← j.getObjVal? "data"),
      ("level", toJson (← fieldOr j "width" 240 : Nat))])
    next := e.commit marked.now
  | "insertTable" =>
    unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve revisions and disable tracking before inserting a table."
    let rows ← j.getObjValAs? Nat "rows"
    let columns ← j.getObjValAs? Nat "columns"
    unless rows > 0 && rows ≤ 100 && columns > 0 && columns ≤ 20 do throw "Tables support 1 to 100 rows and 1 to 20 columns."
    let mut text := ""
    for r in [:rows] do
      for c in [:columns] do
        text := text ++ s!"Cell {r+1},{c+1}" ++ "\n"
    let a := e.now.first
    let inserted ← e.replace a e.now.last text
    let selected ← inserted.select a (a + text.length)
    let marked ← selected.annotate (obj [("kind", toJson "table"), ("level", toJson columns)])
    next := e.commit marked.now
  | "insertTOC" => next ← e.insertField "toc" ""
  | "insertReference" => next ← e.insertField "reference" (← j.getObjValAs? String "target")
  | "updateFields" => next ← e.updateFields
  | "insertFootnote" =>
    unless e.now.revisions.isEmpty && !e.now.tracking do throw "Resolve revisions and disable tracking before inserting a footnote."
    let a := e.now.first
    let marker := s!"[{e.now.nextId}]"
    let inserted ← e.replace a e.now.last marker
    let selected ← inserted.select a (a + marker.length)
    let marked ← selected.annotate (obj [("kind", toJson "footnote"), ("text", ← j.getObjVal? "text")])
    next := e.commit marked.now
  | "new" => next := { fontCatalog := e.fontCatalog }
  | "configureFonts" => next := { e with fontCatalog := ← validateFontCatalog (← j.getObjVal? "fonts") }
  | "select" => next ← e.select (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last")
  | "replace" =>
    next ← e.replace (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last")
      (← j.getObjValAs? String "text")
  | "format" => next ← e.format (← j.getObjValAs? String "kind")
  | "setStyle" => next ← e.setInline j
  | "paragraph" => next ← e.setParagraph j
  | "list" => next ← e.makeList (← j.getObjValAs? String "kind")
  | "find" =>
    let (selected, found, count) ← e.findText (← j.getObjValAs? String "query")
      (← fieldOr j "caseSensitive" true) (← fieldOr j "backwards" false)
    next := selected
    extra := [("found", toJson found), ("matchCount", toJson count)]
  | "replaceMatch" =>
    let (edited, count) ← e.replaceMatch (← j.getObjValAs? String "query")
      (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true)
    next := edited
    extra := [("replaced", toJson count), ("replacedCount", toJson count)]
  | "replaceAll" =>
    let (edited, count) ← e.replaceAll (← j.getObjValAs? String "query")
      (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true)
    next := edited
    extra := [("replaced", toJson count), ("replacedCount", toJson count)]
  | "pasteRtf" =>
    let doc := normalizeFontAliases e.fontCatalog (← Rtf.read (← j.getObjValAs? String "rtf"))
    next ← e.replaceRich (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") doc
  | "exportSelection" =>
    if e.now.annotations.any (fun m => m.first < e.now.last && m.last > e.now.first) then
      throw "This selection contains structure. Copy plain text explicitly or save the LeanWrite document."
    let doc := e.now.doc.extract e.now.first e.now.last
    extra := [("rtf", toJson (Rtf.write doc)), ("text", toJson (plainText doc))]
  | "undo" => next := e.undo
  | "redo" => next := e.redo
  | "open" =>
    let doc := normalizeFontAliases e.fontCatalog (← Rtf.read (← j.getObjValAs? String "rtf"))
    next := { now := { doc, typing := if doc.isEmpty then {} else doc[0]!.style }, saved := doc, fontCatalog := e.fontCatalog }
  | "export" =>
    unless e.now.page == ({} : PageSettings) && e.now.annotations.isEmpty && e.now.styles.isEmpty && e.now.revisions.isEmpty && !e.now.tracking do
      throw "Use Save As with .leanwrite to preserve page settings, structure, styles, and review data. RTF cannot retain these features."
    extra := [("rtf", toJson (Rtf.write e.now.doc))]
  | "saved" => next := e.markSaved
  | _ => throw s!"Unknown operation: {op}."
  validateCommandResult e next
  return (next, response next extra)

end LeanWrite
