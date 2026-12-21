import LeanWrite.Protocol

open LeanWrite

def require {α : Type} (r : Except String α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError e)

def check (name : String) (value : Bool) : IO Unit := do
  unless value do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

def rejects {α : Type} (r : Except String α) : Bool :=
  match r with | .error _ => true | .ok _ => false

def preferencesTests : IO Unit := do
  let empty : State := {}
  -- Preferences and Private mode
  let op (name : String) (rest : List (String × Lean.Json) := []) := obj (("op", Lean.toJson name) :: rest)
  let hasKey (j : Lean.Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | .error _ => false
  let privateFlag (j : Lean.Json) : Option Bool := ((j.getObjVal? "preferences") >>= (·.getObjValAs? Bool "privateMode")).toOption
  let textOf (j : Lean.Json) : Option String := (j.getObjValAs? String "text").toOption
  let (typed, typedReply) ← require (handle empty (op "replace" [("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat)), ("text", Lean.toJson "secret text")]))
  check "Private mode is off by default and reported in the view"
    (!typed.preferences.privateMode && privateFlag typedReply == some false)
  let (sel, _) ← require (handle typed (op "select" [("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (6 : Nat))]))
  let (priv, privReply) ← require (handle sel (op "preferences" [("privateMode", Lean.toJson true)]))
  check "turning Private mode on changes only the preferences"
    (priv.preferences.privateMode && priv.now == sel.now && priv.history.past == sel.history.past && priv.history.future == sel.history.future &&
      priv.dirty == sel.dirty && privateFlag privReply == some true)
  check "Private mode refuses copying to the system clipboard" (rejects (handle priv (op "exportSelection")))
  check "Private mode refuses an explicit system-clipboard request" (rejects (handle priv (op "exportSelection" [("system", Lean.toJson true)])))
  let (_, internal) ← require (handle priv (op "exportSelection" [("system", Lean.toJson false)]))
  check "Private mode allows copying to the internal buffer" (textOf internal == some "secret")
  check "Private mode refuses recovery copies" (rejects (handle priv (op "exportRecovery")))
  let (_, savedFile) ← require (handle priv (op "exportNative"))
  check "Private mode still allows an explicit save" (hasKey savedFile "file")
  let (_, offCopy) ← require (handle sel (op "exportSelection"))
  let (_, offRecovery) ← require (handle sel (op "exportRecovery"))
  check "without Private mode the system clipboard and recovery copies work" (hasKey offCopy "rtf" && hasKey offRecovery "file")
  let (privNew, _) ← require (handle priv (op "new"))
  let (privOpen, _) ← require (handle priv (op "open" [("rtf", Lean.toJson "{\\rtf1 x}")]))
  check "Private mode survives New and Open" (privNew.preferences.privateMode && privOpen.preferences.privateMode)
  let (privEdit, _) ← require (handle priv (op "replace" [("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat)), ("text", Lean.toJson "x")]))
  check "Undo does not change preferences" (privEdit.undo.preferences.privateMode && privEdit.undo.now.doc == priv.now.doc)
  check "malformed preference rejected" (rejects (handle sel (op "preferences" [("privateMode", Lean.toJson "yes")])))
  let (unchangedPrefs, _) ← require (handle priv (op "preferences"))
  check "a preferences request naming no setting changes nothing" (unchangedPrefs.preferences == priv.preferences)
  let (privOff, _) ← require (handle priv (op "preferences" [("privateMode", Lean.toJson false)]))
  check "Private mode can be turned off again" (!privOff.preferences.privateMode && !rejects (handle privOff (op "exportSelection")))

def exponentTests : IO Unit := do
  check "a number with a huge exponent is found (#25)" (hasHugeExponent "{\"op\":\"state\",\"x\":1e4999999999}")
  check "also with a plus sign and a capital E" (hasHugeExponent "[1.5E+1000]")
  check "ordinary numbers pass" (!hasHugeExponent "{\"a\":1e308,\"b\":-2.5e-4000,\"c\":12345678901234567890}")
  check "text inside strings is not a number" (!hasHugeExponent "{\"text\":\"1e99999 and \\\"2e88888\\\"\"}")
  check "a number after a string is still checked" (hasHugeExponent "[\"a\\\\\",7e12345]")

def typingStyleTests : IO Unit := do
  -- "Hello" with "ell" bold: a cursor after a bold letter continues bold (#22); one at the
  -- start of a line takes the formatting of the first letter.
  let hello ← require (({} : State).replace 0 0 "Hello")
  let bold ← require ((← require (hello.select 1 4)).format "bold")
  check "typing after a bold letter continues bold" ((← require (bold.select 4 4)).now.typing.bold)
  check "a cursor at the start of a line takes the formatting of the first letter" (!(← require (bold.select 0 0)).now.typing.bold)
  check "typing after a plain letter is plain" (!(← require (bold.select 1 1)).now.typing.bold)
  let lineStart : State := { now := { doc := textDocument "A\n" { bold := true } ++ textDocument "B" } }
  let caret ← require (lineStart.select 2 2)
  let typed ← require (caret.replace 2 2 "x")
  check "typing after a newline takes the next character's style"
    (plainText typed.now.doc == "A\nxB" && !typed.now.doc[2]!.style.bold)
  let emptyTyping ← require (({} : State).format "bold")
  let emptyCaret ← require (emptyTyping.select 0 0)
  let emptyTyped ← require (emptyCaret.replace 0 0 "B")
  check "selecting in an empty document preserves the style for the next character"
    emptyTyped.now.doc[0]!.style.bold

private def nativeMetadataRoundTripTest : IO Unit := do
  let snapshot : Snapshot := {
    doc := textDocument "A😀\nβ" { bold := true, font := "Georgia" }
    page := { header := "Review" }
    annotations := #[{ id := 1, kind := "comment", first := 0, last := 1, text := "Keep" }]
    styles := #[{ name := "Emphasis", paragraph := false, patch := obj [("bold", Lean.toJson true)] }]
    revisions := #[{ id := 2, first := 2, last := 3, before := textDocument "old" }]
    tracking := true
    nextId := 3
    first := 1
    last := 2
    typing := { italic := true } }
  let file ← require (Lean.Json.parse (nativeFile snapshot).compress)
  let restored ← require (readNative file)
  check "native JSON round trip preserves Unicode, formatting and stored metadata"
    (restored == { snapshot with first := 0, last := 0, typing := {} })

def wildcardLimitTests : IO Unit := do
  let doc := textDocument "a lot of text" {}
  check "a wildcard search with two * works" (!rejects (searchPattern doc "a*o*t" false false true))
  check "a wildcard search with three * is refused (#28)" (rejects (searchPattern doc "a*o*t*x" false false true))
  check "without wildcards * is an ordinary character" (!rejects (searchPattern doc "a*o*t*x" false false false))

-- This function holds many checks in one block; the default limit is too low for it.
set_option maxRecDepth 8000 in
def spellingTests : IO Unit := do
  let op (name : String) (rest : List (String × Lean.Json) := []) := obj (("op", Lean.toJson name) :: rest)
  let empty : State := {}
  let words := "the\ncat\ncats\nsits\nstop\ncity\nmake\nhappy\nis\nwasn't\nParis\nword\nquick\n"
  check "spelling checks are on by default" empty.preferences.checkSpelling
  let (spellingOff, _) ← require (handle empty (op "preferences" [("checkSpelling", Lean.toJson false)]))
  let (dict, _) ← require (handle spellingOff (op "configureDictionary" [("words", Lean.toJson words)]))
  let d := dict.system.dictionary
  check "dictionary loads one word per line" (d.size == 13 && d.contains "cat" && !d.contains "")
  check "listed words are known, also when capitals are added" (knownWord d "cat" && knownWord d "Cat" && knownWord d "CAT" && knownWord d "Paris" && knownWord d "PARIS")
  check "a name written without its capital is not known" (!knownWord d "paris")
  check "a word written wholly in capitals, such as an acronym, is not judged" (knownWord d "DOCX" && knownWord d "NASA" && !knownWord d "Docx" && !knownWord d "docx")
  check "unlisted words are not known" (!knownWord d "catt" && !knownWord d "teh" && !knownWord d "qwerty")
  check "plurals and other inflected forms are known only if listed"
    (knownWord d "cats" && !knownWord d "citys" && !knownWord d "stoped" && !knownWord d "makeing" && !knownWord d "happyer")
  check "possessives and contractions are known" (knownWord d "cat's" && knownWord d "cat’s" && knownWord d "cats'" && knownWord d "Paris's" && knownWord d "wasn't" && !knownWord d "can't" && knownWord d "'cat'" && !knownWord d "catt's")
  check "numbers, single letters and non-English words are not judged" (knownWord d "x86" && knownWord d "b" && knownWord d "café" && knownWord d "世界")
  let text := "The catt sits; “teh” city’s 3rd café—qwerty."
  let (typed, offReply) ← require (handle dict (op "replace" [("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat)), ("text", Lean.toJson text)]))
  let ranges (j : Lean.Json) : Option (Array (Array Nat)) := (j.getObjValAs? (Array (Array Nat)) "misspelled").toOption
  check "nothing is marked while spelling checks are off" (ranges offReply == some #[])
  let (on, onReply) ← require (handle typed (op "preferences" [("checkSpelling", Lean.toJson true)]))
  check "turning spelling checks on is a preference and marks exactly the unknown words"
    (on.preferences.checkSpelling && ranges onReply == some #[#[4, 8], #[16, 19], #[37, 43]])
  let (noDict, noDictReply) ← require (handle (← require (typed.setPreferences (op "preferences" [("checkSpelling", Lean.toJson true)]))) (op "configureDictionary" [("words", Lean.toJson "")]))
  check "a missing word list marks nothing" (noDict.system.dictionary.isEmpty && ranges noDictReply == some #[])
  let (_, suggestReply) ← require (handle on (op "suggest" [("word", Lean.toJson "catt")]))
  check "suggestions are listed words one slip away" ((suggestReply.getObjValAs? (List String) "suggestions").toOption == some ["cat", "cats"])
  let (_, capReply) ← require (handle on (op "suggest" [("word", Lean.toJson "Teh")]))
  check "suggestions keep the capital letter" ((capReply.getObjValAs? (List String) "suggestions").toOption == some ["The"])
  let (ranked, _) ← require (handle spellingOff (op "configureDictionary" [("words", Lean.toJson "eh\nmeh\nTh\nthe\ntea\nten\neth\n")]))
  let (_, rankedReply) ← require (handle ranked (op "suggest" [("word", Lean.toJson "teh")]))
  check "the most likely suggestion comes first, and names come last"
    ((rankedReply.getObjValAs? (List String) "suggestions").toOption == some ["the", "eth", "eh", "meh", "tea", "ten", "Th"])
  let (reopened, _) ← require (handle on (op "new"))
  check "word list and spelling preference survive New" (reopened.system.dictionary.size == 13 && reopened.preferences.checkSpelling)
  -- settings file
  let settings (s : State) : Option String := match handle s (op "exportSettings") with
    | .ok (_, j) => (j.getObjValAs? String "settings").toOption | .error _ => none
  check "settings file holds exactly the preferences" (settings on == some "{\"author\":\"\",\"checkSpelling\":true,\"defaultFont\":\"Helvetica\",\"defaultPage\":{\"bottom\":72,\"footer\":\"\",\"header\":\"\",\"height\":792,\"left\":72,\"numbers\":true,\"right\":72,\"tabs\":null,\"top\":72,\"width\":612},\"defaultSize\":24,\"privateMode\":false,\"recentFiles\":[],\"smartDashes\":false,\"smartQuotes\":false}")
  check "settings file is the same whatever the document" (settings on == settings reopened && settings typed != settings on)
  let (priv, _) ← require (handle on (op "preferences" [("privateMode", Lean.toJson true)]))
  check "settings file can be written in Private mode" (settings priv == some "{\"author\":\"\",\"checkSpelling\":true,\"defaultFont\":\"Helvetica\",\"defaultPage\":{\"bottom\":72,\"footer\":\"\",\"header\":\"\",\"height\":792,\"left\":72,\"numbers\":true,\"right\":72,\"tabs\":null,\"top\":72,\"width\":612},\"defaultSize\":24,\"privateMode\":true,\"recentFiles\":[],\"smartDashes\":false,\"smartQuotes\":false}")
  check "a preferences request keeps the settings it does not name" (priv.preferences.checkSpelling)
  let (afterEdit, _) ← require (handle priv (op "replace" [("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (3 : Nat)), ("text", Lean.toJson "A")]))
  check "editing leaves every preference alone" (afterEdit.preferences == priv.preferences)
  -- recent files, smart typing and defaults for new documents
  let nat (n : Nat) := Lean.toJson n
  let chars (s : State) : String := String.ofList (s.now.doc.toList.map (·.char))
  let many : List String := (List.range 14).map (fun i => s!"/tmp/file{i}.leanwrite")
  let (rec, _) ← require (handle on (op "preferences" [("recentFiles", Lean.toJson many)]))
  check "at most ten recent files are kept" (rec.preferences.recentFiles == many.take 10)
  let (recPriv, _) ← require (handle rec (op "preferences" [("privateMode", Lean.toJson true)]))
  check "turning Private mode on empties the recent-file list" (recPriv.preferences.recentFiles == [])
  let (recPriv2, _) ← require (handle recPriv (op "preferences" [("recentFiles", Lean.toJson many)]))
  check "Private mode keeps no recent files" (recPriv2.preferences.recentFiles == [])
  let typeAt (s : State) (a b : Nat) (t : String) := handle s (op "type" [("first", nat a), ("last", nat b), ("text", Lean.toJson t)])
  let (plain, _) ← require (typeAt empty 0 0 "\"")
  check "typing is unchanged while smart quotes are off" (chars plain == "\"")
  let (smart, _) ← require (handle empty (op "preferences" [("smartQuotes", Lean.toJson true), ("smartDashes", Lean.toJson true)]))
  let (q1, _) ← require (typeAt smart 0 0 "\"")
  let (q2, _) ← require (typeAt q1 1 1 "a")
  let (q3, _) ← require (typeAt q2 2 2 "\"")
  let (q4, _) ← require (typeAt q3 3 3 "'")
  check "smart quotes open at the start and close after a letter" (chars q4 == "“a”’")
  let (d1, _) ← require (typeAt q4 4 4 "-")
  let (d2, _) ← require (typeAt d1 5 5 "-")
  check "two hyphens become an em dash" (chars d2 == "“a”’—")
  let (d3, _) ← require (handle d2 (op "undo"))
  check "a smart dash is one undoable replacement" (chars d3 == "“a”’-")
  let (pasted, _) ← require (handle smart (op "replace" [("first", nat 0), ("last", nat 0), ("text", Lean.toJson "\"")]))
  check "smart typing applies to typing only, not to other replacements" (chars pasted == "\"")
  -- Find with Whole Words and wildcards
  let (pets, _) ← require (handle empty (op "replace" [("first", nat 0), ("last", nat 0), ("text", Lean.toJson "The cat sat. Concatenate the cats!\nA cut, a c*t.")]))
  let pairs (q : String) (cs ww wc : Bool) : Option (Array (Nat × Nat)) := (searchPattern pets.now.doc q cs ww wc).toOption
  check "Whole Words skips matches inside longer words" (pairs "cat" true true false == some #[(4, 7)])
  check "without Whole Words every occurrence is found" (pairs "cat" true false false == some #[(4, 7), (16, 19), (29, 32)])
  check "a question mark matches any one character" (pairs "c?t" true true true == some #[(4, 7), (37, 40), (44, 47)])
  check "an asterisk matches a run within one line" (pairs "T*t" true false true == some #[(0, 7)])
  check "a wildcard never crosses a line break" (pairs "s!?A" true false true == some #[])
  check "a backslash makes a wildcard character ordinary" (pairs "c\\*t" true false true == some #[(44, 47)])
  check "without wildcards the asterisk is ordinary" (pairs "c*t" true false false == some #[(44, 47)])
  check "ignoring case" (pairs "the" false true false == some #[(0, 3), (25, 28)])
  check "an empty or asterisk-only search is refused" (rejects (searchPattern pets.now.doc "" true false true) && rejects (searchPattern pets.now.doc "**" true false true))
  let (allDogs, allReply) ← require (handle pets (op "replaceAllWith" [("query", Lean.toJson "c?t"), ("replacement", Lean.toJson "lion"), ("wildcards", Lean.toJson true), ("wholeWords", Lean.toJson true)]))
  check "Replace All with a pattern replaces every match and reports the count"
    (chars allDogs == "The lion sat. Concatenate the cats!\nA lion, a lion." && (allReply.getObjValAs? Nat "replaced").toOption == some 3 && allDogs.now.first == allDogs.now.doc.size - 1)
  let (undone, _) ← require (handle allDogs (op "undo"))
  check "a pattern Replace All is one Undo step" (chars undone == chars pets)
  let (found1, _) ← require (handle pets (op "findWith" [("query", Lean.toJson "cat"), ("wholeWords", Lean.toJson true)]))
  let (one, oneReply) ← require (handle found1 (op "replaceMatchWith" [("query", Lean.toJson "cat"), ("replacement", Lean.toJson "dog"), ("wholeWords", Lean.toJson true)]))
  check "Replace with a pattern replaces the selected match only" (chars one == "The dog sat. Concatenate the cats!\nA cut, a c*t." && (oneReply.getObjValAs? Nat "replaced").toOption == some 1)
  let (none1, noneReply) ← require (handle pets (op "replaceMatchWith" [("query", Lean.toJson "cat"), ("replacement", Lean.toJson "dog"), ("wholeWords", Lean.toJson true)]))
  check "Replace with a pattern does nothing unless a match is selected" (chars none1 == chars pets && (noneReply.getObjValAs? Nat "replaced").toOption == some 0)
  -- comment replies and Resolve
  let (c0, _) ← require (handle pets (op "select" [("first", nat 4), ("last", nat 7)]))
  let (c1, _) ← require (handle c0 (op "annotate" [("kind", Lean.toJson "comment"), ("text", Lean.toJson "Which cat?")]))
  let cid := (c1.now.annotations.getD 0 default).id
  let (c2, _) ← require (handle c1 (op "select" [("first", nat 0), ("last", nat 0)]))
  let (c3, _) ← require (handle c2 (op "replyComment" [("id", nat cid), ("text", Lean.toJson "The grey one.")]))
  let reply := c3.now.annotations.getD 1 default
  check "a reply is a comment on the same text that names its comment" (c3.now.annotations.size == 2 && reply.kind == "comment" && reply.first == 4 && reply.last == 7 && reply.data == replyTag cid && reply.text == "The grey one.")
  check "replying keeps the selection and the text" (c3.now.first == 0 && c3.now.last == 0 && chars c3 == chars pets)
  check "a reply cannot be replied to, and an unknown comment is refused" (rejects (handle c3 (op "replyComment" [("id", nat reply.id), ("text", Lean.toJson "x")])) && rejects (handle c3 (op "replyComment" [("id", nat 999), ("text", Lean.toJson "x")])))
  let (c4, _) ← require (handle c3 (op "resolveComment" [("id", nat cid)]))
  check "Resolve marks the comment and keeps its text and replies" ((c4.now.annotations.getD 0 default).data == "resolved" && (c4.now.annotations.getD 0 default).text == "Which cat?" && c4.now.annotations.size == 2 && (c4.now.annotations.getD 1 default) == reply)
  let (c5, _) ← require (handle c4 (op "resolveComment" [("id", nat cid), ("resolved", Lean.toJson false)]))
  check "a resolved comment can be opened again" (c5.now.annotations == c3.now.annotations)
  let (c6, _) ← require (handle c4 (op "removeComment" [("id", nat cid)]))
  check "deleting a thread removes the comment and its replies only" (c6.now.annotations.size == 0 && chars c6 == chars pets)
  let (c7, _) ← require (handle c6 (op "undo"))
  check "deleting a thread is one Undo step" (c7.now.annotations == c4.now.annotations)
  -- automatic lists: markers are worked out, never stored in the text
  let (m0, _) ← require (handle empty (op "replace" [("first", nat 0), ("last", nat 0), ("text", Lean.toJson "one\ntwo\nthree\nfour")]))
  let listAt (s : State) (a b : Nat) (kind : String) : Except String State := do
    let (placed, _) ← handle s (op "select" [("first", nat a), ("last", nat b)])
    let (changed, _) ← handle placed (op "setList" [("kind", Lean.toJson kind)])
    return changed
  let m1 ← require (listAt m0 0 11 "number")
  check "Numbered List numbers the selected paragraphs without changing the text" (listMarkers m1.now == #[(0, "1."), (4, "2."), (8, "3.")] && chars m1 == chars m0 && (m1.now.doc.getD 5 default).style.list == 2 && (m1.now.doc.getD 5 default).style.indent == 720 && (m1.now.doc.getD 15 default).style.list == 0 && m1.history.past.length == m0.history.past.length + 1)
  let m2 ← require (listAt m1 5 5 "deeper")
  check "an item moved a level deeper gets a letter, and the items after it are renumbered" (listMarkers m2.now == #[(0, "1."), (4, "a."), (8, "2.")] && (m2.now.doc.getD 5 default).style.list == 4 && (m2.now.doc.getD 5 default).style.indent == 1080 && chars m2 == chars m0)
  let (m2c, _) ← require (handle m2 (op "select" [("first", nat 3), ("last", nat 3)]))
  let (m3, _) ← require (handle m2c (op "replace" [("first", nat 3), ("last", nat 3), ("text", Lean.toJson "\nnew")]))
  check "Return in an item makes a new item, and the list renumbers itself" (chars m3 == "one\nnew\ntwo\nthree\nfour" && listMarkers m3.now == #[(0, "1."), (4, "2."), (8, "a."), (12, "3.")])
  let (m4, _) ← require (handle m3 (op "replace" [("first", nat 0), ("last", nat 4), ("text", Lean.toJson "")]))
  check "deleting an item renumbers the rest" (chars m4 == "new\ntwo\nthree\nfour" && listMarkers m4.now == #[(0, "1."), (4, "a."), (8, "2.")])
  let m5 ← require (listAt m2 5 5 "shallower")
  check "Decrease List Level undoes Increase List Level" (listMarkers m5.now == listMarkers m1.now && m5.now.doc == m1.now.doc)
  let m6 ← require (listAt m1 5 5 "none")
  check "one ordinary paragraph between items does not restart the numbering" (listMarkers m6.now == #[(0, "1."), (8, "2.")] && (m6.now.doc.getD 5 default).style.list == 0 && (m6.now.doc.getD 5 default).style.indent == 0)
  let m7 ← require (listAt m1 14 18 "bullet")
  let m8 ← require (listAt m7 16 16 "deeper")
  let m9 ← require (listAt m8 16 16 "deeper")
  check "bullets have a different shape at each level" (listMarkers m7.now == #[(0, "1."), (4, "2."), (8, "3."), (14, "•")] && (listMarkers m8.now).getD 3 default == (14, "◦") && (listMarkers m9.now).getD 3 default == (14, "▪"))
  let m10 ← require (listAt m9 16 16 "number")
  check "a bulleted item can become a numbered one at the same level" ((listMarkers m10.now).getD 3 default == (14, "i.") && (m10.now.doc.getD 16 default).style.list == 6)
  check "numbers are written 1. a. i. by level" (numberFor 1 12 == "12." && numberFor 2 1 == "a." && numberFor 2 27 == "aa." && numberFor 3 14 == "xiv." && numberFor 4 3 == "3." && numberFor 3 1994 == "mcmxciv.")
  let deepest := (List.range 12).foldl (fun (s : Except String State) _ => s.bind (fun t => listAt t 5 5 "deeper")) (Except.ok m1)
  check "levels stop at nine; Decrease at level one changes nothing" ((match deepest with
    | .ok t => (t.now.doc.getD 5 default).style.list == 18
    | .error _ => false) && (match listAt m1 5 5 "shallower" with
    | .ok t => t.now.doc == m1.now.doc
    | .error _ => false))
  check "Increase List Level leaves an ordinary paragraph alone" (match listAt m0 5 5 "deeper" with
    | .ok t => t.now.doc == m0.now.doc
    | .error _ => false)
  let (m1c, _) ← require (handle m1 (op "select" [("first", nat 18), ("last", nat 18)]))
  let (m11, _) ← require (handle m1c (op "replace" [("first", nat 18), ("last", nat 18), ("text", Lean.toJson "\n")]))
  let m12 ← require (listAt m11 19 19 "number")
  check "an empty last paragraph can be a list item too" (listMarkers m12.now == #[(0, "1."), (4, "2."), (8, "3."), (19, "4.")] && m12.now.typing.list == 2)
  check "list settings survive the LeanWrite file and RTF" ((match readNative (nativeFile m2.now) with
    | .ok back => back.doc == m2.now.doc
    | .error _ => false) && (match Rtf.read (Rtf.write m2.now.doc) with
    | .ok back => back == m2.now.doc
    | .error _ => false))
  check "an unknown list command is refused" (rejects (listAt m0 0 3 "fancy"))
  let (m13, _) ← require (handle m2 (op "undo" []))
  check "a list command is one Undo step" (m13.now.doc == m1.now.doc)
  -- the Table menu: rows, columns, joined cells, table settings
  let (g0, _) ← require (handle empty (op "insertTable" [("rows", nat 2), ("columns", nat 3)]))
  let tableOf (s : State) : Annotation := (s.now.annotations.find? (·.kind == "table")).getD default
  let act (s : State) (cursor : Nat) (action : String) (more : List (String × Lean.Json)) : Except String State := do
    let (placed, _) ← handle s (op "select" [("first", nat cursor), ("last", nat cursor)])
    let (changed, _) ← handle placed (op "table" (("action", Lean.toJson action) :: more))
    return changed
  check "a new table has plain settings" (chars g0 == "Cell 1,1\nCell 1,2\nCell 1,3\nCell 2,1\nCell 2,2\nCell 2,3\n" && (tableOf g0).options == none && (tableOf g0).level == 3)
  let g1 ← require (act g0 11 "rowBelow" [])
  check "Insert Row Below adds a row of empty cells under the cursor's row" (chars g1 == "Cell 1,1\nCell 1,2\nCell 1,3\n\n\n\nCell 2,1\nCell 2,2\nCell 2,3\n" && (tableOf g1).first == 0 && (tableOf g1).last == 57 && (tableOf g1).level == 3 && g1.now.first == 27 && g1.history.past.length == g0.history.past.length + 1)
  let g2 ← require (act g0 11 "rowAbove" [])
  check "Insert Row Above adds a row before the cursor's row" (chars g2 == "\n\n\nCell 1,1\nCell 1,2\nCell 1,3\nCell 2,1\nCell 2,2\nCell 2,3\n" && (tableOf g2).first == 0 && (tableOf g2).last == 57)
  let g3 ← require (act g0 50 "rowBelow" [])
  check "a row can be added after the last row and stays inside the table" (chars g3 == "Cell 1,1\nCell 1,2\nCell 1,3\nCell 2,1\nCell 2,2\nCell 2,3\n\n\n\n" && (tableOf g3).last == 57 && g3.now.doc.size == 57)
  let g4 ← require (act g1 28 "deleteRow" [])
  check "Delete Row removes the cursor's row" (chars g4 == chars g0 && (tableOf g4).last == 54)
  let g5 ← require (act g0 11 "columnRight" [])
  check "Insert Column Right adds an empty cell to every row" (chars g5 == "Cell 1,1\nCell 1,2\n\nCell 1,3\nCell 2,1\nCell 2,2\n\nCell 2,3\n" && (tableOf g5).level == 4 && (tableOf g5).last == 56)
  let g6 ← require (act g0 0 "columnLeft" [])
  let g7 ← require (act g0 50 "columnRight" [])
  check "a column can be added at the left and right edges" (chars g6 == "\nCell 1,1\nCell 1,2\nCell 1,3\n\nCell 2,1\nCell 2,2\nCell 2,3\n" && (tableOf g6).first == 0 && chars g7 == "Cell 1,1\nCell 1,2\nCell 1,3\n\nCell 2,1\nCell 2,2\nCell 2,3\n\n" && (tableOf g7).last == 56 && (tableOf g7).level == 4)
  let g8 ← require (act g0 11 "deleteColumn" [])
  check "Delete Column removes the cursor's column from every row" (chars g8 == "Cell 1,1\nCell 1,3\nCell 2,1\nCell 2,3\n" && (tableOf g8).level == 2 && (tableOf g8).last == 36)
  let g9 ← require (act g0 11 "deleteTable" [])
  check "Delete Table removes the cells and the table" (chars g9 == "" && g9.now.annotations.size == 0)
  let g10 ← require (act g0 11 "merge" [])
  check "Merge joins the next cell of the row to this one; the text stays" ((tableOf g10).options == some "0;1;;0,0,10,0,0,0" && chars g10 == chars g0)
  check "there must be a cell to the right to merge with" (rejects (act g10 11 "merge" []) && rejects (act g0 20 "merge" []))
  let g11 ← require (act g10 20 "split" [])
  check "Split undoes the join, from any cell of the group" ((tableOf g11).options == some "0;1;;0,0,0,0,0,0" && rejects (act g0 11 "split" []))
  let (g12, _) ← require (handle g0 (op "select" [("first", nat 11), ("last", nat 20)]))
  let (g13, _) ← require (handle g12 (op "table" [("action", Lean.toJson "set"), ("header", nat 1), ("border", nat 2), ("widths", Lean.toJson "1,2,3"), ("background", nat 3)]))
  check "header rows, border, column widths and the selected cells' background are kept with the table" ((tableOf g13).options == some "1;2;1,2,3;0,3,3,0,0,0" && chars g13 == chars g0 && tableOptions (tableOf g13) == some { header := 1, border := 2, widths := [1, 2, 3], cells := [0, 3, 3, 0, 0, 0] })
  let g14 ← require (act g13 0 "rowAbove" [])
  let g15 ← require (act g13 11 "deleteColumn" [])
  check "settings follow the cells when rows and columns change" ((tableOf g14).options == some "2;2;1,2,3;0,0,0,0,3,3,0,0,0" && (tableOf g15).options == some "1;2;1,3;0,3,0,0")
  let g16 ← require (act g0 0 "merge" [])
  let g17 ← require (act g16 0 "deleteColumn" [])
  check "deleting the first cell of a joined pair leaves the other as an ordinary cell" ((tableOf g16).options == some "0;1;;0,10,0,0,0,0" && (tableOf g17).options == some "0;1;100,100;0,0,0,0")
  check "unusable table settings are refused" (rejects (act g0 11 "set" [("header", nat 3)]) && rejects (act g0 11 "set" [("border", nat 9)]) && rejects (act g0 11 "set" [("widths", Lean.toJson "1,2")]) && rejects (act g0 11 "set" [("widths", Lean.toJson "1,x,3")]) && rejects (act g0 11 "set" [("background", nat 8)]) && rejects (act g0 11 "nonsense" []))
  let (g18, _) ← require (handle g0 (op "replace" [("first", nat 54), ("last", nat 54), ("text", Lean.toJson "After")]))
  check "table commands need the cursor in a table, and Track Changes off" (rejects (act g18 57 "rowBelow" []) && (match handle g0 (op "tracking" [("enabled", Lean.toJson true)]) with
    | .ok (tracked, _) => rejects (act tracked 11 "rowBelow" [])
    | .error _ => false))
  let (g19, _) ← require (handle g0 (op "select" [("first", nat 32), ("last", nat 35)]))
  let (g20, _) ← require (handle g19 (op "annotate" [("kind", Lean.toJson "bookmark"), ("text", Lean.toJson "here")]))
  let g21 ← require (act g20 11 "rowBelow" [])
  let g22 ← require (act g20 11 "columnLeft" [])
  let mark (s : State) : Annotation := (s.now.annotations.find? (·.kind == "bookmark")).getD default
  check "a bookmark in another cell keeps its words when rows and columns are added" ((mark g21).first == 35 && (mark g21).last == 38 && (mark g22).first == 33 && (mark g22).last == 36)
  check "table settings survive the LeanWrite file" (match readNative (nativeFile g13.now) with
    | .ok back => back.annotations == g13.now.annotations
    | .error _ => false)
  let (g23, _) ← require (handle g1 (op "undo" []))
  check "a table command is one Undo step" (chars g23 == chars g0 && (tableOf g23).last == 54)
  -- image rotation, crop and wrap
  let (i0, _) ← require (handle pets (op "insertImage" [("data", Lean.toJson "iVBORw0KGgo="), ("caption", Lean.toJson "A picture"), ("width", nat 200)]))
  let picture := i0.now.annotations.getD 0 default
  let (i1, _) ← require (handle i0 (op "setImage" [("id", nat picture.id), ("options", Lean.toJson "90,10,0,20,5,1")]))
  let turned := i1.now.annotations.getD 0 default
  check "an image can be rotated, cropped and wrapped; picture, caption, width and text stay" (turned.options == some "90,10,0,20,5,1" && turned.data == picture.data && turned.text == "A picture" && turned.level == 200 && turned.first == picture.first && chars i1 == chars i0 && i1.history.past.length == i0.history.past.length + 1 && picture.options == none)
  let (i2, _) ← require (handle i1 (op "setImage" [("id", nat picture.id), ("width", nat 120), ("caption", Lean.toJson "Smaller")]))
  check "width and caption can change while rotation, crop and wrap stay" ((i2.now.annotations.getD 0 default).level == 120 && (i2.now.annotations.getD 0 default).text == "Smaller" && (i2.now.annotations.getD 0 default).options == some "90,10,0,20,5,1")
  let bad (options : String) : Bool := rejects (handle i0 (op "setImage" [("id", nat picture.id), ("options", Lean.toJson options)]))
  check "unusable image settings are refused" (bad "45,0,0,0,0,0" && bad "0,60,0,40,0,0" && bad "0,0,50,0,50,0" && bad "0,0,0,0,0,3" && bad "0,0,0,0,0" && bad "0,0,0,x,0,0" && rejects (handle i0 (op "setImage" [("id", nat 999), ("options", Lean.toJson "0,0,0,0,0,0")])) && rejects (handle i0 (op "setImage" [("id", nat picture.id), ("width", nat 481)])))
  check "image settings survive the LeanWrite file, and an image without them still opens" (match readNative (nativeFile i1.now), readNative (nativeFile i0.now) with
    | .ok back, .ok plain => back.annotations == i1.now.annotations && (plain.annotations.getD 0 default).options == none
    | _, _ => false)
  -- tab stops for the document
  let (r0, _) ← require (handle pets (op "page" [("tabs", Lean.toJson "72,144,360")]))
  check "tab stops are kept with the page settings and leave the text alone" (tabStops r0.now.page == some [72, 144, 360] && chars r0 == chars pets && tabStops pets.now.page == some [])
  check "tab stops that are not numbers, or out of range, are refused" (rejects (handle pets (op "page" [("tabs", Lean.toJson "72,abc")])) && rejects (handle pets (op "page" [("tabs", Lean.toJson "0")])) && rejects (handle pets (op "page" [("tabs", Lean.toJson "5000")])))
  check "tab stops survive the LeanWrite file, and a file without them still opens" (match readNative (nativeFile r0.now), readNative (nativeFile pets.now) with
    | .ok back, .ok plain => back.page == r0.now.page && plain.page.tabs == none
    | _, _ => false)
  -- tracked formatting changes, with author and date
  let (t0, _) ← require (handle pets (op "tracking" [("enabled", Lean.toJson true)]))
  let (t1, _) ← require (handle t0 (op "select" [("first", nat 4), ("last", nat 7)]))
  let (t2, _) ← require (handle t1 (op "formatTracked" [("kind", Lean.toJson "bold")]))
  let rev := t2.now.revisions.getD 0 default
  check "a tracked formatting change keeps the text and records the old formatting" (chars t2 == chars pets && (t2.now.doc.getD 4 default).style.bold && t2.now.revisions.size == 1 && rev.first == 4 && rev.last == 7 && rev.before == pets.now.doc.extract 4 7 && t2.now.first == 4 && t2.now.last == 7)
  let (t3, _) ← require (handle t2 (op "stampRevisions" [("author", Lean.toJson "Ada"), ("date", Lean.toJson "2026-12-13 09:30")]))
  check "a new tracked change is given its author and date, without an Undo step" ((t3.now.revisions.getD 0 default).author == "Ada" && (t3.now.revisions.getD 0 default).date == "2026-12-13 09:30" && t3.history.past.length == t2.history.past.length && t3.now.doc == t2.now.doc)
  let (t4, _) ← require (handle t3 (op "stampRevisions" [("author", Lean.toJson "Bob"), ("date", Lean.toJson "2027-01-01 00:00")]))
  check "a change that has its author and date keeps them" (t4.now.revisions == t3.now.revisions)
  check "author and date survive the LeanWrite file" (match readNative (nativeFile t3.now) with
    | .ok back => back.revisions == t3.now.revisions
    | .error _ => false)
  let (t5, _) ← require (handle t3 (op "review" [("id", nat rev.id), ("accept", Lean.toJson false)]))
  check "rejecting a formatting change puts the old formatting back" (t5.now.doc == pets.now.doc && t5.now.revisions.size == 0)
  let (t6, _) ← require (handle t3 (op "review" [("id", nat rev.id), ("accept", Lean.toJson true)]))
  check "accepting a formatting change keeps the new formatting" (t6.now.doc == t2.now.doc && t6.now.revisions.size == 0)
  let (t7, _) ← require (handle t1 (op "setStyleTracked" [("highlight", nat 2)]))
  let (t8, _) ← require (handle t1 (op "resizeTracked" [("bigger", Lean.toJson true)]))
  check "tracked highlight and tracked Bigger are recorded the same way" (t7.now.revisions.size == 1 && (t7.now.doc.getD 5 default).style.highlight == 2 && t8.now.revisions.size == 1 && (t8.now.doc.getD 5 default).style.size == (pets.now.doc.getD 5 default).style.size + 2 && chars t7 == chars pets && chars t8 == chars pets)
  -- page-number and page-count fields
  check "the page of a position is the number of pages that start at or before it" (pageOf #[0, 10, 20] 0 == 1 && pageOf #[0, 10, 20] 9 == 1 && pageOf #[0, 10, 20] 10 == 2 && pageOf #[0, 10, 20] 99 == 3 && pageOf #[] 5 == 1)
  let (g0, _) ← require (handle pets (op "select" [("first", nat 13), ("last", nat 13)]))
  let (g1, _) ← require (handle g0 (op "insertPageField" [("pageStarts", Lean.toJson #[0, 5, 12])]))
  check "a page-number field shows the page it is on" (plainText (g1.now.doc.extract 13 14) == "3" && (g1.now.annotations.getD 0 default).kind == "pagenumber" && g1.now.doc.size == pets.now.doc.size + 1)
  let (g2, _) ← require (handle g1 (op "insertPageField" [("count", Lean.toJson true), ("pageStarts", Lean.toJson #[0, 5, 12])]))
  let (g3, _) ← require (handle g2 (op "updateFields" [("pageStarts", Lean.toJson #[0, 5, 12, 13, 14])]))
  check "updating gives the fields their new page and count, as one Undo step" ((g3.now.annotations.filter (·.kind == "pagecount")).all (fun m => plainText (g3.now.doc.extract m.first m.last) == "5") && (g3.now.annotations.filter (·.kind == "pagenumber")).all (fun m => plainText (g3.now.doc.extract m.first m.last) == toString (pageOf #[0, 5, 12, 13, 14] m.first)) && (match handle g3 (op "undo") with
    | .ok (back, _) => back.now.doc == g2.now.doc
    | .error _ => false))
  -- more character formatting
  let (f0, _) ← require (handle pets (op "select" [("first", nat 4), ("last", nat 7)]))
  let (f1, _) ← require (handle f0 (op "format" [("kind", Lean.toJson "strike")]))
  let (f2, _) ← require (handle f1 (op "setStyle" [("position", nat 1), ("highlight", nat 3)]))
  let st := (f2.now.doc.getD 4 default).style
  check "strikethrough, superscript and highlight are set on the selection only" (st.strike && st.position == 1 && st.highlight == 3 && !(f2.now.doc.getD 3 default).style.strike && (f2.now.doc.getD 7 default).style.highlight == 0 && chars f2 == chars pets)
  check "position and highlight outside their ranges are refused" (rejects (handle f0 (op "setStyle" [("position", nat 3)])) && rejects (handle f0 (op "setStyle" [("highlight", nat 8)])))
  check "the new formatting survives RTF" (match Rtf.read (Rtf.write f2.now.doc) with
    | .ok back => back == f2.now.doc
    | .error _ => false)
  check "the new formatting survives the native file" (match readNative (nativeFile f2.now) with
    | .ok back => back.doc == f2.now.doc
    | .error _ => false)
  let (f3, _) ← require (handle f2 (op "resize" [("bigger", Lean.toJson true)]))
  let (f4, _) ← require (handle f3 (op "resize" [("bigger", Lean.toJson false)]))
  check "Bigger adds one point to each selected character and Smaller takes it away" ((f3.now.doc.getD 4 default).style.size == st.size + 2 && (f3.now.doc.getD 3 default).style.size == st.size && f4.now.doc == f2.now.doc && chars f3 == chars pets)
  let (f5, _) ← require (handle f2 (op "setStyle" [("bold", Lean.toJson false), ("italic", Lean.toJson false), ("underline", Lean.toJson false), ("strike", Lean.toJson false), ("position", nat 0), ("highlight", nat 0), ("color", Lean.toJson "auto")]))
  check "clearing puts the character formatting back" (f5.now.doc == f0.now.doc)
  let (f6, _) ← require (handle f5 (op "undo"))
  check "clearing formatting is one Undo step" (f6.now.doc == f2.now.doc)
  -- copy and paste with structure
  let (k0, _) ← require (handle c4 (op "select" [("first", nat 2), ("last", nat 9)]))
  let copied ← match handle k0 (op "exportStructured" [("system", Lean.toJson false)]) with
    | .ok (_, r) => pure r
    | .error m => throw (IO.userError m)
  let marks := (copied.getObjVal? "marks").toOption.getD Lean.Json.null
  let rtf := (copied.getObjValAs? String "rtf").toOption.getD ""
  check "structured copy lists the items inside the selection, counted from its start" (match Lean.fromJson? (α := Array Annotation) marks with
    | .ok ms => ms.size == 2 && ms.all (fun m => m.first == 2 && m.last == 5) && (ms.getD 0 default).data == "resolved"
    | .error _ => false)
  let (k1, _) ← require (handle pets (op "pasteStructured" [("rtf", Lean.toJson rtf), ("marks", marks), ("first", nat 0), ("last", nat 0)]))
  let p0 := k1.now.annotations.getD 0 default
  let p1 := k1.now.annotations.getD 1 default
  check "structured paste attaches the items to the pasted text with new numbers" (k1.now.annotations.size == 2 && p0.first == 2 && p0.last == 5 && p0.text == "Which cat?" && p0.data == "resolved" && p0.id != p1.id && p0.id ≥ pets.now.nextId && k1.now.nextId > p1.id)
  check "a pasted reply answers the pasted comment" (p1.data == replyTag p0.id && p1.text == "The grey one.")
  check "structured paste puts in the same text as an ordinary paste" (match handle pets (op "pasteRtf" [("rtf", Lean.toJson rtf), ("first", nat 0), ("last", nat 0)]) with
    | .ok (plainPaste, _) => plainPaste.now.doc == k1.now.doc
    | .error _ => false)
  let (k2, _) ← require (handle k1 (op "undo"))
  check "structured paste is one Undo step" (k2.now.doc == pets.now.doc && k2.now.annotations == pets.now.annotations)
  check "an item that does not fit the pasted text is refused" (rejects (handle pets (op "pasteStructured" [("rtf", Lean.toJson rtf), ("marks", Lean.toJson #[({ id := 1, kind := "comment", first := 0, last := 99, text := "x" } : Annotation)]), ("first", nat 0), ("last", nat 0)])))
  check "Private mode refuses a structured copy to the system clipboard" (match handle k0 (op "preferences" [("privateMode", Lean.toJson true)]) with
    | .ok (priv, _) => rejects (handle priv (op "exportStructured" [("system", Lean.toJson true)])) && !rejects (handle priv (op "exportStructured" [("system", Lean.toJson false)]))
    | .error _ => false)
  let a4 := obj [("width", nat 595), ("height", nat 842), ("left", nat 50), ("right", nat 50), ("top", nat 60), ("bottom", nat 60), ("header", Lean.toJson ""), ("footer", Lean.toJson ""), ("numbers", Lean.toJson true)]
  let (dflt, _) ← require (handle empty (op "preferences" [("defaultFont", Lean.toJson "Georgia"), ("defaultSize", nat 28), ("defaultPage", a4)]))
  let (fresh, _) ← require (handle dflt (op "new"))
  check "a new document starts with the chosen font, size and page" (fresh.now.typing.font == "Georgia" && fresh.now.typing.size == 28 && fresh.now.page.width == 595 && fresh.now.page.top == 60)
  check "a new document has no unsaved changes" (!fresh.dirty)
  check "unusable defaults are refused" (rejects (handle empty (op "preferences" [("defaultSize", nat 1000)])) && rejects (handle empty (op "preferences" [("defaultPage", obj [("width", nat 10), ("height", nat 10), ("left", nat 0), ("right", nat 0), ("top", nat 0), ("bottom", nat 0), ("header", Lean.toJson ""), ("footer", Lean.toJson ""), ("numbers", Lean.toJson false)])])))

def main : IO Unit := do
  let empty : State := {}
  let e ← require (empty.replace 0 0 "Hello")
  check "insert into empty document" (plainText e.now.doc == "Hello" && e.now.first == 5 && e.dirty)
  let middle ← require (e.replace 2 2 "!")
  check "insert in middle" (plainText middle.now.doc == "He!llo")
  let start ← require (e.replace 0 0 "A")
  check "insert at start" (plainText start.now.doc == "AHello")
  let finish ← require (e.replace 5 5 "!")
  check "insert at end" (plainText finish.now.doc == "Hello!")
  let removed ← require (e.replace 0 5 "")
  check "delete entire document" (removed.now.doc.isEmpty && removed.now.first == 0)
  let replaced ← require (e.replace 1 4 "i")
  check "replace selection" (plainText replaced.now.doc == "Hio")
  check "reject reversed ranges" (rejects (e.replace 4 2 "x"))
  check "reject out of bounds" (rejects (e.replace 0 6 "x"))
  check "reject invalid selection" (rejects (e.select 6 6))
  check "reject text control codes" (rejects (e.replace 0 0 (String.singleton (Char.ofNat 0))))
  let lines ← require (empty.replace 0 0 "a\r\nb\rc\n\t")
  check "normalize newlines and retain tabs" (plainText lines.now.doc == "a\nb\nc\n\t")
  let unicode ← require (empty.replace 0 0 "A😀é界")
  check "Unicode scalar cursor units" (unicode.now.doc.size == 5 && unicode.now.first == 5)
  let deleted ← require (unicode.replace 1 2 "")
  check "delete emoji as one scalar" (plainText deleted.now.doc == "Aé界")
  let selection ← require (e.select 1 4)
  let bold ← require (selection.format "bold")
  check "bold partial range preserves text" (plainText bold.now.doc == "Hello" &&
    !bold.now.doc[0]!.style.bold && bold.now.doc[1]!.style.bold && !bold.now.doc[4]!.style.bold)
  let italic ← require (bold.format "italic")
  let underline ← require (italic.format "underline")
  check "combine three formatting attributes" (underline.now.doc[2]!.style == { bold := true, italic := true, underline := true })
  let unbold ← require (underline.format "bold")
  check "toggle one attribute without removing others" (unbold.now.doc[2]!.style == { italic := true, underline := true })
  let mixed ← require ((← require (bold.select 0 5)).format "bold")
  check "mixed selection becomes uniformly bold" (mixed.now.doc.all (·.style.bold))
  let typing ← require (empty.format "bold")
  check "insertion formatting does not dirty empty document" (!typing.dirty && typing.now.typing.bold)
  let typed ← require (typing.replace 0 0 "B")
  check "typing style applies to inserted text" typed.now.doc[0]!.style.bold
  check "reject unknown style" (rejects (e.format "color"))
  check "undo restores selection and style" (bold.undo.now == selection.now)
  check "redo restores exact snapshot" (bold.undo.redo.now == bold.now)
  check "undo to initial state" (e.undo.now == empty.now && !e.undo.dirty)
  let saved := e.markSaved
  check "save marks clean" (!saved.dirty)
  check "undo past save point marks dirty" saved.undo.dirty
  check "redo to saved content marks clean" (!saved.undo.redo.dirty)
  let branch ← require (middle.undo.replace 0 0 "new")
  check "new edit clears redo" branch.history.future.isEmpty
  let noop ← require (middle.undo.replace 0 0 "")
  check "no-op edit retains redo" (!noop.history.future.isEmpty)
  let selected ← require (saved.select 0 2)
  check "selection alone is not an edit" (!selected.dirty && selected.history.past.length == saved.history.past.length)
  let mut history : State := {}
  for _ in [:105] do history ← require (history.replace 0 0 "x")
  check "undo history bounded to 100 snapshots" (history.history.past.length == 100)

  let cases : List (String × String × String) := [
    ("empty RTF", "{\\rtf1}", ""),
    ("plain RTF", "{\\rtf1\\ansi hello}", "hello"),
    ("escaped syntax", "{\\rtf1 \\{a\\}\\\\}", "{a}\\"),
    ("paragraph and tab", "{\\rtf1 a\\par b\\tab c}", "a\nb\tc"),
    ("hex CP1252", "{\\rtf1 Caf\\'e9 \\'80}", "Café €"),
    ("raw CP1252", "{\\rtf1 Café}", "Café"),
    ("Unicode fallback", "{\\rtf1\\uc1 \\u233?x}", "éx"),
    ("Unicode zero fallback", "{\\rtf1\\uc0 \\u233x}", "éx"),
    ("Unicode hex fallback", "{\\rtf1 \\u233\\'e9x}", "éx"),
    ("Unicode escaped fallback", "{\\rtf1 \\u233\\{x}", "éx"),
    ("Unicode surrogate pair", "{\\rtf1 \\u-10179?\\u-8704?}", "😀"),
    ("Unicode scoped fallback", "{\\rtf1{\\uc0\\u233}\\u233?}", "éé"),
    ("punctuation controls", "{\\rtf1\\emdash\\endash\\bullet\\lquote\\rquote\\ldblquote\\rdblquote}", "—–•‘’“”"),
    ("metadata is not text", "{\\rtf1{\\info{\\title Hidden}}{\\*\\generator Test;}Visible}", "Visible"),
    ("default font metadata", "{\\rtf1{\\fonttbl{\\f0 Helvetica;}}\\f0\\fs24 Text}", "Text")]
  for (name, input, expected) in cases do
    let doc ← require (Rtf.read input)
    check name (plainText doc == expected)
  let nested ← require (Rtf.read "{\\rtf1 a{\\b b{\\i c}d}e}")
  check "nested group style restoration" (nested.map (·.style) ==
    #[{}, { bold := true }, { bold := true, italic := true }, { bold := true }, {}])
  let reset ← require (Rtf.read "{\\rtf1\\b\\i\\ul x\\plain y}")
  check "plain resets formatting" (reset[0]!.style == { bold := true, italic := true, underline := true } && reset[1]!.style == {})
  let unsigned ← require (Rtf.read "{\\rtf1\\uc0\\u55357\\u56832}")
  check "Cocoa unsigned surrogate escapes" (plainText unsigned == "😀")
  let black ← require (Rtf.read "{\\rtf1{\\colortbl;\\red255\\green255\\blue255;\\red0\\green0\\blue0;}\\cf2 a}")
  check "explicit black text accepted" (plainText black == "a")
  let red ← require (Rtf.read "{\\rtf1{\\colortbl;\\red255\\green0\\blue0;}\\cf1 red}")
  check "colored text retained" (red[0]!.style.color == "#ff0000")
  check "undefined color index rejected" (rejects (Rtf.read "{\\rtf1{\\colortbl;}\\cf2 x}"))
  let tabs := String.join ((List.range 12).map fun i => "\\tx" ++ toString (560 * (i + 1)))
  let tabDoc ← require (Rtf.read ("{\\rtf1\\pard" ++ tabs ++ " a\\tab b}"))
  check "Cocoa default tab stops accepted" (plainText tabDoc == "a\tb")
  check "custom tab stops rejected" (rejects (Rtf.read "{\\rtf1\\tx999 a\\tab b}"))
  check "incomplete default tab sequence rejected" (rejects (Rtf.read "{\\rtf1\\tx560 a\\tab b}"))
  let fallbackControl ← require (Rtf.read "{\\rtf1\\u233\\b x}")
  check "fallback control word is skipped without applying style" (plainText fallbackControl == "éx" && !fallbackControl[1]!.style.bold)
  let fallbackSymbol ← require (Rtf.read "{\\rtf1\\u233\\*x}")
  check "fallback symbol counts as one character" (plainText fallbackSymbol == "éx")
  let fallbackUndefined ← require (Rtf.read "{\\rtf1\\u233\\'81x}")
  check "fallback bytes skipped before code-page decoding" (plainText fallbackUndefined == "éx")
  check "font-specific non-ANSI code page rejected" (rejects (Rtf.read "{\\rtf1{\\fonttbl{\\f0\\fcharset128 Font;}}\\f0 text}"))
  check "binary payload rejected even inside metadata" (rejects (Rtf.read "{\\rtf1{\\info\\bin4 abcd}text}"))
  let invalid := ["", "plain text", "{\\rtf2 a}", "{\\rtf1", "{\\rtf1 a}}", "{\\rtf1}junk",
    "{\\rtf1 \\'xx}", "{\\rtf1 \\'a}", "{\\rtf1 \\u99999?}",
    "{\\rtf1 \\u-10179?}", "{\\rtf1 \\u-8704?}", "{\\rtf1 \\u-10179?x}",
    "{\\rtf1 \\ansicpg932 a}", "{\\rtf1\\fs9999 a}",
    "{\\rtf1{\\pict 123}}", "{\\rtf1{\\object x}}", "{\\rtf1{\\field x}}",
    "{\\rtf1\\trowd a}", "{\\rtf1{\\*\\unknown hidden}}", "{\\rtf1\\cf1 a}",
    "{\\rtf1\\f1 a}", "{\\rtf1\\v hidden}", "{\\rtf1\\uc99 a}",
    "{\\rtf1\\b2 a}", "{\\rtf1\\u-?}", "{\\rtf1\\b12345678901 a}"]
  for input in invalid do check s!"reject malformed/unsupported {repr input}" (rejects (Rtf.read input))
  check "nesting limit" (rejects (Rtf.read ("{\\rtf1" ++ String.ofList (List.replicate 129 '{') ++ String.ofList (List.replicate 130 '}'))))
  let sample := textDocument "Braces {} and \\; café €; é; 😀 界\n\tLast line" { bold := true, italic := true, underline := true }
  let round ← require (Rtf.read (Rtf.write sample))
  check "writer-reader Unicode and formatting round trip" (round == sample)
  check "writer emits ASCII only" ((Rtf.write sample).toList.all (·.toNat < 128))
  check "writer uses surrogate-pair escapes" ((Rtf.write (textDocument "😀")).endsWith "\\u-10179?\\u-8704?}")
  for seed in [:80] do
    let alphabet := #['a','{','}','\\','\n','\t','é','€','😀','界','́']
    let doc := (List.range (seed + 1)).toArray.map fun i =>
      ({ char := alphabet[(i * 7 + seed) % alphabet.size]!,
         style := { bold := i % 2 == 0, italic := i % 3 == 0, underline := i % 5 == 0 } } : Glyph)
    let restored ← require (Rtf.read (Rtf.write doc))
    unless restored == doc do throw (IO.userError s!"Generated round trip {seed}")
  check "80 generated rich Unicode round trips" true
  let limitDoc := "".pushn 'x' maxCharacters
  let atLimit ← require (empty.replace 0 0 limitDoc)
  check "10 million character boundary accepted" (atLimit.now.doc.size == maxCharacters)
  check "over-limit edit rejected" (rejects (atLimit.replace 0 0 "x"))
  check "over-limit RTF rejected" (rejects (Rtf.read ("{\\rtf1 " ++ limitDoc ++ "x}")))
  check "over-limit RTF bytes rejected" (rejects (Rtf.read ("".pushn 'x' (Rtf.maxBytes + 1))))
  check "bad protocol operation" (rejects (handle e (obj [("op", Lean.toJson "deleteAllFiles")])) )
  check "bad protocol parameter type" (rejects (handle e (obj [("op", Lean.toJson "select"), ("first", Lean.toJson "x")])) )

  -- Stage 2: inline attributes, whole-paragraph commands, lists, searching, clipboard.
  let two ← require (empty.replace 0 0 "first\nsecond\nthird")
  let twoSelected ← require (two.select 1 4)
  let fancy ← require (twoSelected.setInline (obj [("font", Lean.toJson "Times New Roman"),
    ("size", Lean.toJson (36 : Nat)), ("color", Lean.toJson "#3366CC")]))
  check "font, half-point size, and color apply only to selected text" (fancy.now.doc[1]!.style.font == "Times New Roman" &&
    fancy.now.doc[1]!.style.size == 36 && fancy.now.doc[1]!.style.color == "#3366cc" && fancy.now.doc[0]!.style == {})
  check "font command is one undo step" (fancy.undo.now == twoSelected.now)
  check "invalid zero font size rejected" (rejects (two.setInline (obj [("size", Lean.toJson (0 : Nat))])))
  check "invalid RGB color rejected" (rejects (two.setInline (obj [("color", Lean.toJson "#gg0000")])))
  check "font control characters rejected" (rejects (two.setInline (obj [("font", Lean.toJson "Bad\nFont")])) )
  check "typed style patch rejects wrong JSON type" (rejects (two.setInline (obj [("size", Lean.toJson "large")])))
  let trimmedFont ← require (empty.setInline (obj [("font", Lean.toJson " Courier ")]))
  check "font family whitespace canonicalized" (trimmedFont.now.typing.font == "Courier")
  let fontTyping ← require (empty.setInline (obj [("font", Lean.toJson "Courier"), ("size", Lean.toJson (28 : Nat))]))
  let fontTyped ← require (fontTyping.replace 0 0 "code")
  check "font at caret applies to subsequent typing" (fontTyped.now.doc.all (fun g => g.style.font == "Courier" && g.style.size == 28))
  let centered ← require (twoSelected.setParagraph (obj [("alignment", Lean.toJson "center")]))
  check "paragraph command expands a partial selection" ((centered.now.doc.extract 0 6).all (fun g => g.style.alignment == "center") &&
    centered.now.doc[6]!.style.alignment == "left")
  let boundary ← require ((← require (two.select 0 6)).setParagraph (obj [("alignment", Lean.toJson "right")]))
  check "selection ending at next paragraph start excludes that paragraph" (boundary.now.doc[5]!.style.alignment == "right" && boundary.now.doc[6]!.style.alignment == "left")
  let indented ← require (centered.setParagraph (obj [("indent", Lean.toJson (720 : Int)),
    ("firstIndent", Lean.toJson (-360 : Int)), ("rightIndent", Lean.toJson (180 : Nat)),
    ("lineSpacing", Lean.toJson (360 : Nat)), ("spaceAfter", Lean.toJson (120 : Nat))]))
  check "paragraph indent and spacing fields retained" (indented.now.doc[0]!.style.indent == 720 &&
    indented.now.doc[0]!.style.firstIndent == -360 && indented.now.doc[0]!.style.lineSpacing == 360 && indented.now.doc[0]!.style.spaceAfter == 120)
  check "paragraph formatting undo restores complete snapshot" (indented.undo.now == centered.now)
  check "negative resulting first-line indent rejected" (rejects (two.setParagraph (obj [("firstIndent", Lean.toJson (-50 : Int))])))
  check "unknown paragraph alignment rejected" (rejects (two.setParagraph (obj [("alignment", Lean.toJson "diagonal")])))
  let inserted ← require ((← require (centered.select 2 2)).replace 2 2 "X\nY")
  check "inserted paragraphs inherit paragraph properties" ((inserted.now.doc.extract 0 9).all (fun g => g.style.alignment == "center"))
  let source ← require (empty.replace 0 0 "one\ntwo\n")
  let listed ← require ((← require (source.select 0 source.now.doc.size)).makeList "bullet")
  check "bulleted list inserts literal prefixes with no extra trailing item" (plainText listed.now.doc == "•\tone\n•\ttwo\n")
  check "list hanging indentation is a paragraph property" (listed.now.doc[0]!.style.indent == 720 && listed.now.doc[0]!.style.firstIndent == -360)
  let numbered ← require (listed.makeList "number")
  check "number list replaces existing bullet prefixes" (plainText numbered.now.doc == "1.\tone\n2.\ttwo\n")
  let unlisted ← require (numbered.makeList "none")
  check "remove list preserves paragraph text" (plainText unlisted.now.doc == "one\ntwo\n" && unlisted.now.doc[0]!.style.indent == 0)
  check "list edit undo restores prior list" (numbered.undo.now == listed.now)
  let emptyBullet ← require (empty.makeList "bullet")
  check "list can begin in an empty document with caret after marker" (plainText emptyBullet.now.doc == "•\t" && emptyBullet.now.first == 2 && emptyBullet.now.last == 2)
  let singleList ← require ((← require (empty.replace 0 0 "one")).makeList "bullet")
  let continued ← require ((← require (singleList.select singleList.now.doc.size singleList.now.doc.size)).replace singleList.now.doc.size singleList.now.doc.size "\n")
  check "Return continues a basic bullet list" (plainText continued.now.doc == "•\tone\n•\t")
  let ended ← require (continued.replace continued.now.doc.size continued.now.doc.size "\n")
  check "Return in marker-only paragraph ends list" (plainText ended.now.doc == "•\tone\n" && ended.now.typing.indent == 0 && ended.now.typing.firstIndent == 0)
  check "ending a list is one undo step" (ended.undo.now == continued.now)
  let numberLine ← require ((← require (empty.replace 0 0 "one")).makeList "number")
  let numberContinued ← require ((← require (numberLine.select numberLine.now.doc.size numberLine.now.doc.size)).replace numberLine.now.doc.size numberLine.now.doc.size "\n")
  check "Return increments a basic numbered list" (plainText numberContinued.now.doc == "1.\tone\n2.\t")
  let searchDoc ← require (empty.replace 0 0 "Alpha alpha ALPHA\nÉté été 😀")
  let searchStart ← require (searchDoc.select 0 0)
  let (match1, found1, count1) ← require (searchStart.findText "alpha" false false)
  check "case-insensitive find selects first match and counts matches" (found1 && count1 == 3 && match1.now.first == 0 && match1.now.last == 5)
  let (match2, _, _) ← require (match1.findText "alpha" false false)
  check "find next advances after current match" (match2.now.first == 6)
  let (backward, _, _) ← require (searchStart.findText "alpha" false true)
  check "find previous wraps to final match" (backward.now.first == 12)
  let (wrapped, _, _) ← require (backward.findText "alpha" false false)
  check "find next wraps to first match" (wrapped.now.first == 0)
  let (_, _, sensitiveCount) ← require (searchStart.findText "alpha" true false)
  check "case-sensitive find respects letter case" (sensitiveCount == 1)
  let (_, _, accentCount) ← require (searchStart.findText "été" false false)
  check "simple Unicode lowercase search handles accented letters" (accentCount == 2)
  let (noMatch, didFind, noCount) ← require (searchStart.findText "missing" true false)
  check "unsuccessful search leaves document and selection unchanged" (!didFind && noCount == 0 && noMatch.now == searchStart.now)
  let repetitive := textDocument (String.ofList (List.replicate 20000 'a'))
  let longQuery := String.ofList (List.replicate 10000 'a') ++ "b"
  check "long repeated-prefix query terminates without a match" ((← require (findMatches repetitive longQuery true)).isEmpty)
  check "empty search rejected" (rejects (searchStart.findText "" true false))
  let (oneReplacement, replaced1) ← require (match2.replaceMatch "alpha" "word" false)
  check "replace match edits only current matching selection" (replaced1 == 1 && plainText oneReplacement.now.doc == "Alpha word ALPHA\nÉté été 😀")
  let (notReplaced, mismatchCount) ← require (searchStart.replaceMatch "alpha" "word" false)
  check "replace match does not alter nonmatching selection" (mismatchCount == 0 && notReplaced.now == searchStart.now)
  let (allReplaced, replacedCount) ← require (searchStart.replaceAll "alpha" "X" false)
  check "replace all edits every nonoverlapping match" (replacedCount == 3 && plainText allReplaced.now.doc == "X X X\nÉté été 😀")
  check "replace all is one undo step" (allReplaced.undo.now == searchStart.now)
  let overlap ← require (empty.replace 0 0 "aaaaa")
  let (overlapResult, overlapCount) ← require (overlap.replaceAll "aa" "b" true)
  check "replace all has deterministic nonoverlapping semantics" (overlapCount == 2 && plainText overlapResult.now.doc == "bba")
  let cross ← require (empty.replace 0 0 "abcdef")
  let cross ← require ((← require (cross.select 2 4)).format "bold")
  let cross ← require (cross.select 0 0)
  let (crossFound, _, _) ← require (cross.findText "bcde" true false)
  check "find crosses inline formatting boundaries" (crossFound.now.first == 1 && crossFound.now.last == 5)
  let (crossReplaced, _) ← require (cross.replaceAll "bcde" "Q" true)
  check "replacement across style boundaries preserves exterior text" (plainText crossReplaced.now.doc == "aQf" &&
    crossReplaced.now.doc[0]!.style == cross.now.doc[0]!.style && crossReplaced.now.doc[2]!.style == cross.now.doc[5]!.style)
  let rich : Document := textDocument "RED" { font := "Courier", size := 32, color := "#ff0000", bold := true }
  let pasted ← require (e.replaceRich 1 4 rich)
  check "rich paste inserts styles without changing exterior text" (plainText pasted.now.doc == "HREDo" && pasted.now.doc[1]!.style == rich[0]!.style && pasted.now.doc[0]!.style == e.now.doc[0]!.style)
  let paraRich := textDocument "Q" { alignment := "right", bold := true }
  let paraPasted ← require (centered.replaceRich 2 2 paraRich)
  check "rich paste caret uses normalized destination paragraph properties" (paraPasted.now.typing.alignment == "center" && paraPasted.now.typing.bold)
  check "rich paste is undoable" (pasted.undo.now == e.now)
  let (_, copied) ← require (handle (← require (pasted.select 1 4)) (obj [("op", Lean.toJson "exportSelection")]))
  let copiedRtf ← require (copied.getObjValAs? String "rtf")
  let copiedText ← require (copied.getObjValAs? String "text")
  check "rich selection export includes text and matching RTF" (copiedText == "RED" && (← require (Rtf.read copiedRtf)) == rich)
  let (protocolPaste, _) ← require (handle empty (obj [("op", Lean.toJson "pasteRtf"),
    ("rtf", Lean.toJson copiedRtf), ("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat))]))
  check "protocol rich paste uses Lean parser and preserves attributes" (protocolPaste.now.doc == rich)
  check "malformed rich clipboard rejected transactionally" (rejects (handle e (obj [("op", Lean.toJson "pasteRtf"),
    ("rtf", Lean.toJson "broken"), ("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat))])))
  let (_, replacementReply) ← require (handle searchStart (obj [("op", Lean.toJson "replaceAll"),
    ("query", Lean.toJson "alpha"), ("replacement", Lean.toJson "X"), ("caseSensitive", Lean.toJson false)]))
  check "protocol replacement reports count" ((← require (replacementReply.getObjValAs? Nat "replacedCount")) == 3)
  let fancyRound ← require (Rtf.read (Rtf.write fancy.now.doc))
  check "font size and RGB round trip in RTF" (fancyRound == fancy.now.doc)
  let paraRound ← require (Rtf.read (Rtf.write indented.now.doc))
  check "alignment indent and spacing round trip in RTF" (paraRound == indented.now.doc)
  let listRound ← require (Rtf.read (Rtf.write numbered.now.doc))
  check "basic numbered lists round trip as text plus paragraph properties" (listRound == numbered.now.doc)

  let manyFonts : Document := (List.range 256).toArray.map fun i => ⟨'x', { font := "Family" ++ toString i }⟩
  check "excess font diversity rejected before saving" (rejects (Rtf.validateDocumentTables manyFonts))
  let manyColors : Document := (List.range 256).toArray.map fun i => ⟨'x', { color := "#0000" ++ Rtf.hexByte i }⟩
  check "excess color diversity rejected before saving" (rejects (Rtf.validateDocumentTables manyColors))
  let boundedFonts := manyFonts.extract 0 255
  check "255 additional fonts are within table bound" (!rejects (Rtf.validateDocumentTables boundedFonts))

  let genericStyle : Style := { color := "#336699", colorSpace := "generic" }
  let untouchedProfile ← require (inlinePatch genericStyle (obj [("size", Lean.toJson (32 : Nat))]))
  check "font size change preserves imported color profile" (untouchedProfile.colorSpace == "generic" && untouchedProfile.color == "#336699")
  let explicitColor ← require (inlinePatch genericStyle (obj [("color", Lean.toJson "#112233")]))
  check "explicit user RGB defaults to sRGB" (explicitColor.colorSpace == "srgb")
  let automaticColor ← require (inlinePatch genericStyle (obj [("color", Lean.toJson "auto"), ("colorSpace", Lean.toJson "generic")]))
  check "automatic color has canonical sRGB profile" (automaticColor.colorSpace == "srgb")
  check "unknown color profile rejected" (rejects (inlinePatch genericStyle (obj [("colorSpace", Lean.toJson "unknown")])) )
  let profileDoc := textDocument "profile" genericStyle
  check "generic RGB profile round trips" ((← require (Rtf.read (Rtf.write profileDoc))) == profileDoc)
  let aliasEntry := obj [("font", Lean.toJson "Helvetica"), ("bold", Lean.toJson true), ("italic", Lean.toJson false)]
  let catalog := obj [("Helvetica-Bold", aliasEntry)]
  let (configured, configReply) ← require (handle empty (obj [("op", Lean.toJson "configureFonts"), ("fonts", catalog)]))
  check "font catalogue configuration is private and not a document edit" (!configured.dirty && configured.history.past.isEmpty && rejects (configReply.getObjVal? "fontCatalog"))
  let aliasRtf := "{\\rtf1{\\fonttbl{\\f0 Helvetica-Bold;}}\\f0\\b0 x}"
  let (aliasOpened, _) ← require (handle configured (obj [("op", Lean.toJson "open"), ("rtf", Lean.toJson aliasRtf)]))
  check "intrinsically bold imported font becomes family plus bold flag" (aliasOpened.now.doc[0]!.style.font == "Helvetica" && aliasOpened.now.doc[0]!.style.bold)
  let aliasSelected ← require (aliasOpened.select 0 1)
  let aliasUnbold ← require (aliasSelected.format "bold")
  check "intrinsic bold can toggle off after import" (!aliasUnbold.now.doc[0]!.style.bold && aliasUnbold.now.doc[0]!.style.font == "Helvetica")
  let (aliasReopened, _) ← require (handle aliasUnbold (obj [("op", Lean.toJson "open"), ("rtf", Lean.toJson (Rtf.write aliasUnbold.now.doc))]))
  check "toggled intrinsic style remains off after save and reopen" (!aliasReopened.now.doc[0]!.style.bold)
  let (configuredNew, _) ← require (handle aliasOpened (obj [("op", Lean.toJson "new")]))
  let (aliasPasted, _) ← require (handle configuredNew (obj [("op", Lean.toJson "pasteRtf"), ("rtf", Lean.toJson aliasRtf),
    ("first", Lean.toJson (0 : Nat)), ("last", Lean.toJson (0 : Nat))]))
  check "font catalogue survives new and normalizes rich clipboard" (aliasPasted.now.doc[0]!.style.font == "Helvetica" && aliasPasted.now.doc[0]!.style.bold)
  let unknownFont := "{\\rtf1{\\fonttbl{\\f0 Uncatalogued-Bold;}}\\f0 x}"
  let (unmapped, _) ← require (handle configured (obj [("op", Lean.toJson "open"), ("rtf", Lean.toJson unknownFont)]))
  check "unmapped font names remain unchanged" (unmapped.now.doc[0]!.style.font == "Uncatalogued-Bold" && !unmapped.now.doc[0]!.style.bold)
  check "invalid font catalogue shape rejected" (rejects (handle configured (obj [("op", Lean.toJson "configureFonts"), ("fonts", Lean.Json.arr #[])])))
  let badAlias := obj [("font", Lean.toJson "Helvetica"), ("bold", Lean.toJson "yes"), ("italic", Lean.toJson false)]
  check "invalid font catalogue flags rejected" (rejects (validateFontCatalog (obj [("Helvetica-Bold", badAlias)])))
  let manyAliases := obj ((List.range 16385).map fun i => ("Alias" ++ toString i, aliasEntry))
  check "font catalogue entry limit enforced" (rejects (validateFontCatalog manyAliases))
  preferencesTests
  exponentTests
  wildcardLimitTests
  typingStyleTests
  nativeMetadataRoundTripTest
  spellingTests
  IO.println "All Lean unit tests passed."
