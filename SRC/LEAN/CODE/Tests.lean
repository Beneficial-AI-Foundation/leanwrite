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

private def testCaretTyping (bold typing : Editor) : IO Unit := do
  let caret ← require (bold.select 4 4)
  let inserted ← require (caret.replace 4 4 "X")
  check "typing at a style boundary inherits the preceding glyph" (
    plainText inserted.now.doc == "HellXo" &&
    inserted.now.doc[4]!.style.bold && !inserted.now.doc[5]!.style.bold)
  let emptyCaret ← require (typing.select 0 0)
  let typed ← require (emptyCaret.replace 0 0 "B")
  check "typing style applies to inserted text after selecting in an empty document"
    typed.now.doc[0]!.style.bold

private def testNativeRoundTrip : IO Unit := do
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
  check "native export and reopen preserve styled text, page, annotations, styles and revisions"
    (restored == { snapshot with first := 0, last := 0, typing := {} })

def main : IO Unit := do
  testNativeRoundTrip
  let empty : Editor := {}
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
  testCaretTyping bold typing
  check "reject unknown style" (rejects (e.format "color"))
  check "undo restores selection and style" (bold.undo.now == selection.now)
  check "redo restores exact snapshot" (bold.undo.redo.now == bold.now)
  check "undo to initial state" (e.undo.now == empty.now && !e.undo.dirty)
  let saved := e.markSaved
  check "save marks clean" (!saved.dirty)
  check "undo past save point marks dirty" saved.undo.dirty
  check "redo to saved content marks clean" (!saved.undo.redo.dirty)
  let branch ← require (middle.undo.replace 0 0 "new")
  check "new edit clears redo" branch.future.isEmpty
  let noop ← require (middle.undo.replace 0 0 "")
  check "no-op edit retains redo" (!noop.future.isEmpty)
  let selected ← require (saved.select 0 2)
  check "selection alone is not an edit" (!selected.dirty && selected.past.length == saved.past.length)
  let mut history : Editor := {}
  for _ in [:105] do history ← require (history.replace 0 0 "x")
  check "undo history bounded to 100 snapshots" (history.past.length == 100)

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
  let limitDoc := String.ofList (List.replicate maxCharacters 'x')
  let atLimit ← require (empty.replace 0 0 limitDoc)
  check "100,000 character boundary accepted" (atLimit.now.doc.size == maxCharacters)
  check "over-limit edit rejected" (rejects (atLimit.replace 0 0 "x"))
  check "over-limit RTF rejected" (rejects (Rtf.read ("{\\rtf1 " ++ limitDoc ++ "x}")))
  check "over-limit RTF bytes rejected" (rejects (Rtf.read (String.ofList (List.replicate (Rtf.maxBytes + 1) 'x'))))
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
  check "font catalogue configuration is private and not a document edit" (!configured.dirty && configured.past.isEmpty && rejects (configReply.getObjVal? "fontCatalog"))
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
  IO.println "All Lean unit tests passed."
