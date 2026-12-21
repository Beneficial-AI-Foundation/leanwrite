import LeanWrite

/-!
Primary root specifications: CommandHandling.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
When the Lean engine rejects a request, it replies with the error message and keeps exactly the state it had before the request.
-/
def rejected_command_preserves_state : Prop :=
  ∀ (e : State) (line message : String) (_h : engineResult e line = .error message),
    engineStep e line =
      (e, (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)]).compress)

/--PRIMARY SPEC
When the Lean engine accepts a request, the state it keeps for the next request is the one the request produced, and the reply it writes is that request's reply.
-/
def accepted_command_uses_next : Prop :=
  ∀ (e next : State) (line : String) (reply : Lean.Json)
    (_h : engineResult e line = .ok (next, reply)),
    engineStep e line = (next, reply.compress)

/--PRIMARY SPEC
Each request name selects exactly one command or query, with the values given in the request. For every name the app can send, the request is decoded into the command or query listed here, reading the listed values from the request; if a required value is missing or has the wrong type, the request is refused. A request whose name is not in the list is refused as an unknown operation. The step from a menu item to the request is in the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) and is not covered.
-/
def request_names_select_the_listed_commands : Prop :=
  ∀ (j : Lean.Json) (op : String), j.getObjValAs? String "op" = .ok op →
    (op = "state" → parseRequest j =
      (do return .query .state)) ∧
    (op = "export" → parseRequest j =
      (do return .query .exportRtf)) ∧
    (op = "exportNative" → parseRequest j =
      (do return .query .exportNative)) ∧
    (op = "exportODT" → parseRequest j =
      (do return .query .exportOdt)) ∧
    (op = "exportSelection" → parseRequest j =
      (do return .query (.exportSelection (← fieldOr j "system" true)))) ∧
    (op = "exportStructured" → parseRequest j =
      (do return .query (.exportStructured (← fieldOr j "system" true)))) ∧
    (op = "exportRecovery" → parseRequest j =
      (do return .query .recoveryCopy)) ∧
    (op = "exportSettings" → parseRequest j =
      (do return .query .exportSettings)) ∧
    (op = "suggest" → parseRequest j =
      (do return .query (.suggest (← j.getObjValAs? String "word")))) ∧
    (op = "mailMerge" → parseRequest j =
      (do return .query (.mailMerge (← j.getObjValAs? (Array Lean.Json) "records")))) ∧
    (op = "new" → parseRequest j =
      (do return .command .newDocument)) ∧
    (op = "open" → parseRequest j =
      (do return .command (.openRtf (← Rtf.read (← j.getObjValAs? String "rtf"))))) ∧
    (op = "openNative" → parseRequest j =
      (do return .command (.openNative (← readNative (← j.getObjVal? "file"))))) ∧
    (op = "recoverNative" → parseRequest j =
      (do return .command (.recoverNative (← readNative (← j.getObjVal? "file"))))) ∧
    (op = "openODT" → parseRequest j =
      (do return .command (.openOdt (← Odt.read (← j.getObjVal? "xml"))))) ∧
    (op = "openInterchange" → parseRequest j =
      (do return .command (.openInterchange (← readInterchange j)))) ∧
    (op = "saved" → parseRequest j =
      (do return .command .markSaved)) ∧
    (op = "preferences" → parseRequest j =
      (do return .command (.setPreferences j))) ∧
    (op = "configureDictionary" → parseRequest j =
      (do return .command (.configureDictionary (← j.getObjValAs? String "words")))) ∧
    (op = "configureFonts" → parseRequest j =
      (do return .command (.configureFonts (← validateFontCatalog (← j.getObjVal? "fonts"))))) ∧
    (op = "select" → parseRequest j =
      (do return .command (.select (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last")))) ∧
    (op = "find" → parseRequest j =
      (do return .command (.find (← j.getObjValAs? String "query") (← fieldOr j "caseSensitive" true) (← fieldOr j "backwards" false)))) ∧
    (op = "replace" → parseRequest j =
      (do return .command (.replace (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") (← j.getObjValAs? String "text")))) ∧
    (op = "type" → parseRequest j =
      (do return .command (.typeText (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") (← j.getObjValAs? String "text")))) ∧
    (op = "pasteRtf" → parseRequest j =
      (j.getObjValAs? String "rtf" >>= Rtf.read >>= fun doc => do return .command (.pasteRich (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") doc))) ∧
    (op = "replaceMatch" → parseRequest j =
      (do return .command (.replaceMatch (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true)))) ∧
    (op = "replaceAll" → parseRequest j =
      (do return .command (.replaceAll (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true)))) ∧
    (op = "pasteStructured" → parseRequest j =
      (j.getObjValAs? String "rtf" >>= Rtf.read >>= fun doc => do return .command (.pasteStructured (← j.getObjValAs? Nat "first") (← j.getObjValAs? Nat "last") doc (← fieldOr j "marks" #[])))) ∧
    (op = "findWith" → parseRequest j =
      (do return .command (.findPattern (← j.getObjValAs? String "query") (← fieldOr j "caseSensitive" true) (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false) (← fieldOr j "backwards" false)))) ∧
    (op = "replaceMatchWith" → parseRequest j =
      (do return .command (.replacePattern (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true) (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false)))) ∧
    (op = "replaceAllWith" → parseRequest j =
      (do return .command (.replaceAllPattern (← j.getObjValAs? String "query") (← j.getObjValAs? String "replacement") (← fieldOr j "caseSensitive" true) (← fieldOr j "wholeWords" false) (← fieldOr j "wildcards" false)))) ∧
    (op = "format" → parseRequest j =
      (do return .command (.format (← j.getObjValAs? String "kind")))) ∧
    (op = "resize" → parseRequest j =
      (do return .command (.resize (← j.getObjValAs? Bool "bigger")))) ∧
    (op = "setStyle" → parseRequest j =
      (do return .command (.setInline j))) ∧
    (op = "paragraph" → parseRequest j =
      (do return .command (.setParagraph j))) ∧
    (op = "list" → parseRequest j =
      (do return .command (.makeList (← j.getObjValAs? String "kind")))) ∧
    (op = "defineStyle" → parseRequest j =
      (do return .command (.defineStyle j))) ∧
    (op = "applyNamedStyle" → parseRequest j =
      (do return .command (.applyNamedStyle (← j.getObjValAs? String "name")))) ∧
    (op = "pasteStyle" → parseRequest j =
      (do return .command (.pasteStyle j))) ∧
    (op = "paragraphStyle" → parseRequest j =
      (do return .command (.applyBuiltInStyle (← j.getObjValAs? String "name")))) ∧
    (op = "page" → parseRequest j =
      (do return .command (.setPage j))) ∧
    (op = "annotate" → parseRequest j =
      (do return .command (.annotate j))) ∧
    (op = "removeAnnotation" → parseRequest j =
      (do return .command (.removeAnnotation (← j.getObjValAs? Nat "id")))) ∧
    (op = "replyComment" → parseRequest j =
      (do return .command (.replyToComment (← j.getObjValAs? Nat "id") (← j.getObjValAs? String "text")))) ∧
    (op = "setList" → parseRequest j =
      (do return .command (.setList (← j.getObjValAs? String "kind")))) ∧
    (op = "table" → parseRequest j =
      (do return .command (.table (← j.getObjValAs? String "action") j))) ∧
    (op = "setImage" → parseRequest j =
      (do return .command (.setImage (← j.getObjValAs? Nat "id") j))) ∧
    (op = "resolveComment" → parseRequest j =
      (do return .command (.resolveComment (← j.getObjValAs? Nat "id") (← fieldOr j "resolved" true)))) ∧
    (op = "removeComment" → parseRequest j =
      (do return .command (.removeComment (← j.getObjValAs? Nat "id")))) ∧
    (op = "insertImage" → parseRequest j =
      (do return .command (.insertImage (← fieldOr j "caption" "") (← j.getObjVal? "data") (← fieldOr j "width" 240)))) ∧
    (op = "insertTable" → parseRequest j =
      (do return .command (.insertTable (← j.getObjValAs? Nat "rows") (← j.getObjValAs? Nat "columns")))) ∧
    (op = "insertFootnote" → parseRequest j =
      (do return .command (.insertFootnote (← j.getObjVal? "text")))) ∧
    (op = "insertTOC" → parseRequest j =
      (do return .command .insertContents)) ∧
    (op = "insertReference" → parseRequest j =
      (do return .command (.insertReference (← j.getObjValAs? String "target")))) ∧
    (op = "updateFields" → parseRequest j =
      (do return .command (.updateFields (← fieldOr j "pageStarts" #[])))) ∧
    (op = "insertPageField" → parseRequest j =
      (do return .command (.insertPageField (← fieldOr j "count" false) (← fieldOr j "pageStarts" #[])))) ∧
    (op = "tracking" → parseRequest j =
      (do return .command (.setTracking (← j.getObjValAs? Bool "enabled")))) ∧
    (op = "review" → parseRequest j =
      (do return .command (.review (← j.getObjValAs? Nat "id") (← j.getObjValAs? Bool "accept")))) ∧
    (op = "formatTracked" → parseRequest j =
      (do return .command (.formatTracked (← j.getObjValAs? String "kind")))) ∧
    (op = "setStyleTracked" → parseRequest j = .ok (.command (.setInlineTracked j))) ∧
    (op = "resizeTracked" → parseRequest j =
      (do return .command (.resizeTracked (← j.getObjValAs? Bool "bigger")))) ∧
    (op = "stampRevisions" → parseRequest j =
      (do return .command (.stampRevisions (← j.getObjValAs? String "author") (← j.getObjValAs? String "date")))) ∧
    (op = "undo" → parseRequest j =
      (do return .command .undo)) ∧
    (op = "redo" → parseRequest j =
      (do return .command .redo)) ∧
    (op ∉ ["state", "export", "exportNative", "exportODT", "exportSelection", "exportStructured", "setImage", "table", "setList", "exportRecovery", "exportSettings", "suggest", "mailMerge", "new", "open", "openNative", "recoverNative", "openODT", "openInterchange", "saved", "preferences", "configureDictionary", "configureFonts", "select", "find", "replace", "type", "pasteRtf", "pasteStructured", "replaceMatch", "replaceAll", "findWith", "replaceMatchWith", "replaceAllWith", "format", "resize", "setStyle", "paragraph", "list", "defineStyle", "applyNamedStyle", "pasteStyle", "paragraphStyle", "page", "annotate", "removeAnnotation", "replyComment", "resolveComment", "removeComment", "insertImage", "insertTable", "insertFootnote", "insertTOC", "insertReference", "updateFields", "insertPageField", "tracking", "review", "formatTracked", "setStyleTracked", "resizeTracked", "stampRevisions", "undo", "redo"] →
      parseRequest j = .error s!"Unknown operation: {op}.")

/--PRIMARY SPEC
Each command runs exactly the engine function of that name, with the values the command carries. This is the complete table: for every command there is, carrying it out is the listed function applied to the current state. Three search commands also report what they found. The five file-opening commands first check what was read from the file (`admitDocument`, `admitSnapshot`) and refuse it if the check fails. Not covered here: the preferences guard applied afterwards, which is the subject of the Private mode specifications.
-/
def commands_run_the_named_functions : Prop :=
  ∀ (s : State),
    (s.applyCommand .newDocument =
      (do return (s.newDocument, []))) ∧
    (∀ (doc : Document), s.applyCommand (.openRtf doc) =
      (do return (s.openRtf (← admitDocument doc), []))) ∧
    (∀ (snapshot : Snapshot), s.applyCommand (.openNative snapshot) =
      (do return (s.openNative (← admitSnapshot snapshot), []))) ∧
    (∀ (snapshot : Snapshot), s.applyCommand (.recoverNative snapshot) =
      (do return (s.recoverNative (← admitSnapshot snapshot), []))) ∧
    (∀ (doc : Document), s.applyCommand (.openOdt doc) =
      (do return (s.openOdt (← admitDocument doc), []))) ∧
    (∀ (snapshot : Snapshot), s.applyCommand (.openInterchange snapshot) =
      (do return (s.openInterchange (← admitSnapshot snapshot), []))) ∧
    (s.applyCommand .markSaved =
      (do return (s.markSaved, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.setPreferences patch) =
      (do return (← s.setPreferences patch, []))) ∧
    (∀ (words : String), s.applyCommand (.configureDictionary words) =
      (do return (s.configureDictionary words, []))) ∧
    (∀ (catalog : Lean.Json), s.applyCommand (.configureFonts catalog) =
      (do return (s.configureFonts catalog, []))) ∧
    (∀ (first : Nat) (last : Nat), s.applyCommand (.select first last) =
      (do return (← s.select first last, []))) ∧
    (∀ (query : String) (caseSensitive : Bool) (backwards : Bool), s.applyCommand (.find query caseSensitive backwards) =
      (s.findText query caseSensitive backwards >>= fun r =>
        pure (r.1, [("found", Lean.toJson r.2.1), ("matchCount", Lean.toJson r.2.2)]))) ∧
    (∀ (first : Nat) (last : Nat) (text : String), s.applyCommand (.replace first last text) =
      (do return (← s.replace first last text, []))) ∧
    (∀ (first : Nat) (last : Nat) (text : String), s.applyCommand (.typeText first last text) =
      (do return (← s.typeText first last text, []))) ∧
    (∀ (first : Nat) (last : Nat) (doc : Document), s.applyCommand (.pasteRich first last doc) =
      (do return (← s.pasteRich first last doc, []))) ∧
    (∀ (first : Nat) (last : Nat) (doc : Document) (marks : Array Annotation), s.applyCommand (.pasteStructured first last doc marks) =
      (do return (← s.pasteStructured first last doc marks, []))) ∧
    (∀ (query : String) (replacement : String) (caseSensitive : Bool), s.applyCommand (.replaceMatch query replacement caseSensitive) =
      (s.replaceMatch query replacement caseSensitive >>= fun r =>
        pure (r.1, [("replaced", Lean.toJson r.2), ("replacedCount", Lean.toJson r.2)]))) ∧
    (∀ (query : String) (replacement : String) (caseSensitive : Bool), s.applyCommand (.replaceAll query replacement caseSensitive) =
      (s.replaceAll query replacement caseSensitive >>= fun r =>
        pure (r.1, [("replaced", Lean.toJson r.2), ("replacedCount", Lean.toJson r.2)]))) ∧
    (∀ (query : String) (caseSensitive wholeWords wildcards backwards : Bool), s.applyCommand (.findPattern query caseSensitive wholeWords wildcards backwards) =
      (s.findPattern query caseSensitive wholeWords wildcards backwards >>= fun r =>
        pure (r.1, [("found", Lean.toJson r.2.1), ("matchCount", Lean.toJson r.2.2)]))) ∧
    (∀ (query : String) (replacement : String) (caseSensitive wholeWords wildcards : Bool), s.applyCommand (.replacePattern query replacement caseSensitive wholeWords wildcards) =
      (s.replacePattern query replacement caseSensitive wholeWords wildcards >>= fun r =>
        pure (r.1, [("replaced", Lean.toJson r.2), ("replacedCount", Lean.toJson r.2)]))) ∧
    (∀ (query : String) (replacement : String) (caseSensitive wholeWords wildcards : Bool), s.applyCommand (.replaceAllPattern query replacement caseSensitive wholeWords wildcards) =
      (s.replaceAllPattern query replacement caseSensitive wholeWords wildcards >>= fun r =>
        pure (r.1, [("replaced", Lean.toJson r.2), ("replacedCount", Lean.toJson r.2)]))) ∧
    (∀ (kind : String), s.applyCommand (.format kind) =
      (do return (← s.format kind, []))) ∧
    (∀ (bigger : Bool), s.applyCommand (.resize bigger) =
      (do return (← s.resize bigger, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.setInline patch) =
      (do return (← s.setInline patch, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.setParagraph patch) =
      (do return (← s.setParagraph patch, []))) ∧
    (∀ (kind : String), s.applyCommand (.makeList kind) =
      (do return (← s.makeList kind, []))) ∧
    (∀ (fields : Lean.Json), s.applyCommand (.defineStyle fields) =
      (do return (← s.defineStyle fields, []))) ∧
    (∀ (name : String), s.applyCommand (.applyNamedStyle name) =
      (do return (← s.applyNamedStyle name, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.pasteStyle patch) =
      (do return (← s.pasteStyle patch, []))) ∧
    (∀ (name : String), s.applyCommand (.applyBuiltInStyle name) =
      (do return (← s.applyBuiltInStyle name, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.setPage patch) =
      (do return (← s.setPage patch, []))) ∧
    (∀ (fields : Lean.Json), s.applyCommand (.annotate fields) =
      (do return (← s.annotate fields, []))) ∧
    (∀ (id : Nat), s.applyCommand (.removeAnnotation id) =
      (do return (← s.removeAnnotation id, []))) ∧
    (∀ (id : Nat) (text : String), s.applyCommand (.replyToComment id text) =
      (do return (← s.replyToComment id text, []))) ∧
    (∀ (kind : String), s.applyCommand (.setList kind) =
      (do return (← s.setList kind, []))) ∧
    (∀ (action : String) (settings : Lean.Json), s.applyCommand (.table action settings) =
      (do return (← s.tableEdit action settings, []))) ∧
    (∀ (id : Nat) (settings : Lean.Json), s.applyCommand (.setImage id settings) =
      (do return (← s.setImage id settings, []))) ∧
    (∀ (id : Nat) (resolved : Bool), s.applyCommand (.resolveComment id resolved) =
      (do return (← s.resolveComment id resolved, []))) ∧
    (∀ (id : Nat), s.applyCommand (.removeComment id) =
      (do return (← s.removeComment id, []))) ∧
    (∀ (caption : String) (data : Lean.Json) (width : Nat), s.applyCommand (.insertImage caption data width) =
      (do return (← s.insertImage caption data width, []))) ∧
    (∀ (rows : Nat) (columns : Nat), s.applyCommand (.insertTable rows columns) =
      (do return (← s.insertTable rows columns, []))) ∧
    (∀ (text : Lean.Json), s.applyCommand (.insertFootnote text) =
      (do return (← s.insertFootnote text, []))) ∧
    (s.applyCommand .insertContents =
      (do return (← s.insertField "toc" "" #[], []))) ∧
    (∀ (target : String), s.applyCommand (.insertReference target) =
      (do return (← s.insertField "reference" target #[], []))) ∧
    (∀ (pageStarts : Array Nat), s.applyCommand (.updateFields pageStarts) =
      (do return (← s.updateFields pageStarts, []))) ∧
    (∀ (count : Bool) (pageStarts : Array Nat), s.applyCommand (.insertPageField count pageStarts) =
      (do return (← s.insertField (if count then "pagecount" else "pagenumber") "" pageStarts, []))) ∧
    (∀ (enabled : Bool), s.applyCommand (.setTracking enabled) =
      (do return (s.setTracking enabled, []))) ∧
    (∀ (id : Nat) (accept : Bool), s.applyCommand (.review id accept) =
      (do return (← s.review id accept, []))) ∧
    (∀ (kind : String), s.applyCommand (.formatTracked kind) =
      (do return (← s.formatTracked kind, []))) ∧
    (∀ (patch : Lean.Json), s.applyCommand (.setInlineTracked patch) =
      (do return (← s.setInlineTracked patch, []))) ∧
    (∀ (bigger : Bool), s.applyCommand (.resizeTracked bigger) =
      (do return (← s.resizeTracked bigger, []))) ∧
    (∀ (author date : String), s.applyCommand (.stampRevisions author date) =
      (do return (← s.stampRevisions author date, []))) ∧
    (s.applyCommand .undo =
      (do return (s.undo, []))) ∧
    (s.applyCommand .redo =
      (do return (s.redo, [])))

/--PRIMARY SPEC
An ordinary JSON replacement returns the expected characters and cursor when the edit and the resulting document pass their respective checks, including the engine limits, consistency check and native reopen checks. The single-newline insertion case can continue or end a list and has separate behavior.
-/
def handle_replace_result : Prop :=
  ∀ (e next : State) (request : Lean.Json) (a b : Nat) (input : String),
    request.getObjValAs? String "op" = .ok "replace" →
    request.getObjValAs? Nat "first" = .ok a →
    request.getObjValAs? Nat "last" = .ok b →
    request.getObjValAs? String "text" = .ok input →
    (a ≠ b ∨ normalizeNewlines input ≠ "\n") →
    checkText (normalizeNewlines input) = .ok () →
    let added := textDocument (normalizeNewlines input) e.now.typing
    e.replaceRich a b added = .ok next →
    checkLimits e { next with preferences := e.preferences } = .ok () →
    next.wellFormed = true → reopenCheck next.now = .ok () →
    let cursor := a + added.size
    let result := { next with preferences := e.preferences }
    handle e request = .ok (result, response result) ∧
    next.now.first = cursor ∧ next.now.last = cursor ∧
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
        (e.now.doc.toList.drop b).map (·.char)

end LeanWrite.Spec
