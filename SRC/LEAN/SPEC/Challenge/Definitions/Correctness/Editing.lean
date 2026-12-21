import LeanWrite

/-!
Primary root specifications: Editing.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary: a character together with its character
-- formatting (bold, italic, underline, font, size, colour), leaving out the
-- paragraph settings (alignment, indents, spacing).
abbrev characterPart (g : Glyph) : Char × Bool × Bool × Bool × String × Nat × String × String :=
  (g.char, g.style.bold, g.style.italic, g.style.underline, g.style.font, g.style.size,
    g.style.color, g.style.colorSpace)

/--PRIMARY SPEC
Selecting text successfully updates the selection and may change formatting for future typing. It preserves the document and its settings, undo and redo history, saved-state records and font list.
-/
def select_spec : Prop :=
  ∀ (e next : State) (a b : Nat)
    (_h : e.select a b = .ok next),
    a ≤ b ∧ b ≤ e.now.doc.size ∧ next.now.first = a ∧ next.now.last = b ∧
    next.now.doc = e.now.doc ∧ next.now.annotations = e.now.annotations ∧
    next.now.revisions = e.now.revisions ∧ next.now.page = e.now.page ∧
    next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking ∧
    next.now.nextId = e.now.nextId ∧ next.history.past = e.history.past ∧ next.history.future = e.history.future ∧
    next.saved = e.saved ∧
    next.system.fontCatalog = e.system.fontCatalog

/--PRIMARY SPEC
Typing does what it says. The replace operation behind typing, deleting and pasting replaces exactly the chosen range with the new text. Every character before the range and after it is the same character as before, with the same bold, italic, underline, font, size and colour; the new characters arrive with the character formatting they were given. Page settings, named styles and the Track Changes switch are unchanged, and the caret ends up just after the new text. Not claimed: that alignment, indents and spacing outside the range are unchanged. They are the same throughout a paragraph, so text that joins a paragraph takes that paragraph's settings. The extra steps typing performs inside lists are not covered here.
-/
def typing_replaces_exactly_the_selection : Prop :=
  ∀ (e next : State) (a b : Nat) (added : Document),
    e.replaceRich a b added = .ok next →
    next.now.doc.toList.map characterPart =
      (e.now.doc.toList.take a).map characterPart ++ added.toList.map characterPart ++
      (e.now.doc.toList.drop b).map characterPart ∧
    next.now.page = e.now.page ∧ next.now.styles = e.now.styles ∧
    next.now.tracking = e.now.tracking ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size

/--PRIMARY SPEC
A tracked edit records what it replaced. With Track Changes on, every successful replacement that removes or inserts something adds one tracked change. It carries a fresh number, covers exactly the inserted text, and holds the text that was replaced, with its formatting. With Track Changes off, no tracked change is added or removed. This is the replace operation behind typing, deleting and pasting. Not stated here: what the edit does to the tracked changes already present. It moves them with their text; and a tracked deletion that lies in the removed range (allowed since 15 December 2026) also gets a note of this edit's number and of where it stood, which only the statement about rejecting every change, latest first, relies on.
-/
def tracked_edit_records_what_it_replaced : Prop :=
  ∀ (e next : State) (a b : Nat) (added : Document), e.replaceRich a b added = .ok next →
    (e.now.tracking = true → (a ≠ b ∨ added.size ≠ 0) →
      ∃ r ∈ next.now.revisions.toList, r.id = e.now.nextId ∧ r.first = a ∧ r.last = a + added.size ∧
        r.before = e.now.doc.extract a b) ∧
    (e.now.tracking = false → next.now.revisions.size = e.now.revisions.size)

/--PRIMARY SPEC
Accepting a tracked change keeps the edit; rejecting it puts the old text back. A successful Accept leaves the document exactly as it is and removes that one tracked change from the list. A successful Reject replaces the text the change covers by the text it had recorded: before and after that place every character is the same, with the same bold, italic, underline, font, size and colour, and in between stand the recorded characters with their recorded character formatting. Neither changes whether Track Changes is on. A Reject need not succeed: it is refused while a later tracked change that deleted across this one is still pending, because the old text belongs inside the text that later change removed. Not proved here: what a Reject does to the other tracked changes (it moves them, and puts back in its place each earlier deletion that this change had deleted across); that rejecting every change, latest first, gives back the document as it was when tracking was turned on; and what happens to alignment, indents and spacing, which are kept the same throughout each paragraph.
-/
def accepting_keeps_and_rejecting_restores : Prop :=
  ∀ (e next : State) (id : Nat) (accept : Bool), e.review id accept = .ok next →
    ∃ r, e.now.revisions.find? (·.id == id) = some r ∧
      next.now.tracking = e.now.tracking ∧
      (accept = true →
        next.now.doc = e.now.doc ∧ next.now.revisions = e.now.revisions.filter (·.id != id)) ∧
      (accept = false →
        next.now.doc.toList.map characterPart =
          (e.now.doc.toList.take r.first).map characterPart ++ r.before.toList.map characterPart ++
          (e.now.doc.toList.drop r.last).map characterPart)

/--PRIMARY SPEC
Rejecting a tracked change straight away undoes the edit. Make any replacement with Track Changes on, then reject the tracked change it recorded. Every character of the document is then what it was before the replacement, with the same bold, italic, underline, font, size and colour. The condition is that no earlier tracked change already carries the number given to the new one; the engine checks this for every document it keeps. Not claimed, because it is not always true: that alignment, indents and spacing also return to what they were. Not proved: the same for several tracked changes rejected latest first; in 400 random trials the characters were always restored.
-/
def rejecting_at_once_undoes_a_tracked_edit : Prop :=
  ∀ (e next final : State) (a b : Nat) (added : Document),
    e.now.tracking = true → (a ≠ b ∨ added.size ≠ 0) →
    (∀ r ∈ e.now.revisions.toList, r.id ≠ e.now.nextId) →
    e.replaceRich a b added = .ok next → next.review e.now.nextId false = .ok final →
    final.now.doc.toList.map characterPart = e.now.doc.toList.map characterPart

/--PRIMARY SPEC
Typing does what it says, lists included. After a successful typing command the text is one of exactly three things. Ordinarily: the old text with the chosen range replaced by the typed text (with line endings converted to plain newlines). Or, only when Return is pressed with nothing selected: the old text with a newline and the next list marker inserted at the cursor, the marker being a bullet and a tab, or a number, a full stop and a tab. Or, also only when Return is pressed with nothing selected: the old text with everything from the start of the cursor's line up to the cursor removed, which is how Return on an empty list item ends the list. Not proved here: exactly when each of the two list cases applies, and which number the marker carries.
-/
def typing_text_including_lists : Prop :=
  ∀ (e next : State) (a b : Nat) (input : String), e.replace a b input = .ok next →
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ (normalizeNewlines input).toList ++
      (e.now.doc.toList.drop b).map (·.char) ∨
    (normalizeNewlines input = "\n" ∧ a = b ∧
      ((∃ marker : String, (marker = "•\t" ∨ ∃ n : Nat, marker = toString n ++ ".\t") ∧
          next.now.doc.toList.map (·.char) =
            (e.now.doc.toList.take a).map (·.char) ++ ('\n' :: marker.toList) ++
            (e.now.doc.toList.drop a).map (·.char)) ∨
        next.now.doc.toList.map (·.char) =
          (e.now.doc.toList.take (lineStart e.now.doc a)).map (·.char) ++
          (e.now.doc.toList.drop a).map (·.char)))

/-- Return is pressed with nothing selected, at the end of a line. -/
abbrev returnAtLineEnd (e : State) (a b : Nat) (input : String) : Prop :=
  normalizeNewlines input = "\n" ∧ a = b ∧ (a = e.now.doc.size ∨ e.now.doc[a]!.char = '\n')

/-- The text of the cursor's line, from its start to the cursor. -/
abbrev lineBefore (e : State) (a : Nat) : Document := e.now.doc.extract (lineStart e.now.doc a) a

/-- The line starts with a list marker and has the indents of a list item (half an inch, hanging by a quarter). -/
abbrev listItem (line : Document) : Prop :=
  listPrefixLength line > 0 ∧ line[0]!.style.indent = 720 ∧ line[0]!.style.firstIndent = -360

/--PRIMARY SPEC
Exactly when typing treats a list specially. Take any successful typing command. Unless Return is pressed with nothing selected at the end of a line that is a list item, the result is the ordinary one: the chosen range replaced by the typed text. If it is such a Return and the line has text after its marker, a newline and the next marker are inserted at the cursor: a bullet and a tab if the line starts with a bullet, otherwise the line's number plus one, a full stop and a tab. If it is such a Return and the line is only a marker, the line is removed up to the cursor, which ends the list; this happens only when the document has no attached items, no tracked changes and Track Changes off (otherwise the command is refused). A line is a list item when it starts with a list marker and has the indents of a list item.
-/
def typing_list_cases_apply_exactly_when : Prop :=
  ∀ (e next : State) (a b : Nat) (input : String), e.replace a b input = .ok next →
    (¬(returnAtLineEnd e a b input ∧ listItem (lineBefore e a)) →
      next.now.doc.toList.map (·.char) =
        (e.now.doc.toList.take a).map (·.char) ++ (normalizeNewlines input).toList ++
        (e.now.doc.toList.drop b).map (·.char)) ∧
    (returnAtLineEnd e a b input ∧ listItem (lineBefore e a) ∧
        (lineBefore e a).size ≠ listPrefixLength (lineBefore e a) →
      next.now.doc.toList.map (·.char) =
        (e.now.doc.toList.take a).map (·.char) ++
        ('\n' :: (if (lineBefore e a)[0]!.char = '•' then "•\t" else
          toString ((plainText ((lineBefore e a).extract 0 (listPrefixLength (lineBefore e a) - 2))).toNat?.getD 0 + 1)
            ++ ".\t").toList) ++
        (e.now.doc.toList.drop a).map (·.char)) ∧
    (returnAtLineEnd e a b input ∧ listItem (lineBefore e a) ∧
        (lineBefore e a).size = listPrefixLength (lineBefore e a) →
      next.now.doc.toList.map (·.char) =
        (e.now.doc.toList.take (lineStart e.now.doc a)).map (·.char) ++ (e.now.doc.toList.drop a).map (·.char) ∧
      e.now.annotations = #[] ∧ e.now.revisions = #[] ∧ e.now.tracking = false)

/-- Make the listed replacements one after another. Each is a start, an end and the new text. -/
def replaceEachRich : List (Nat × Nat × Document) → State → Except String State
  | [], s => pure s
  | (a, b, added) :: rest, s => do replaceEachRich rest (← s.replaceRich a b added)

/-- Reject the tracked changes with the listed numbers, in the order listed. -/
def rejectEach : List Nat → State → Except String State
  | [], s => pure s
  | id :: rest, s => do rejectEach rest (← s.review id false)

/--PRIMARY SPEC
Rejecting every tracked change, latest first, gives back the text. Start with Track Changes on. Make any number of replacements, each of which removes or inserts something, and then reject the tracked changes they recorded, the latest first. If all of that succeeds, every character of the document is what it was at the start, with the same bold, italic, underline, font, size and colour, and the list of tracked changes is exactly what it was at the start. Since 15 December 2026 this includes replacements that delete across an earlier tracked deletion, which used to be refused: such a deletion is told the number of the change that deleted across it and how far into the removed text it stood, and rejecting that change puts it back there. The condition is that each tracked change present at the start carries a number below the next number to be given out, does not end before it starts, and (new with that change) carries no such note naming a number that has not been given out yet; the engine checks the second for every document it keeps and the first and third when it opens a file. Not claimed, because it is not always true: that alignment, indents and spacing also return to what they were. Not claimed either: anything about rejecting in another order. In particular, a tracked deletion cannot be rejected while a later change that deleted across it is pending, and if that later change is accepted first, the earlier deletion's text returns at the place where the accepted change removed its surroundings.
-/
def rejecting_all_latest_first_restores_the_text : Prop :=
  ∀ (edits : List (Nat × Nat × Document)) (e last final : State),
    e.now.tracking = true →
    (∀ r ∈ e.now.revisions.toList, r.id < e.now.nextId ∧ r.first ≤ r.last ∧ ∀ p ∈ r.parked, p.1 < e.now.nextId) →
    (∀ x ∈ edits, x.1 ≠ x.2.1 ∨ x.2.2.size ≠ 0) →
    replaceEachRich edits e = .ok last →
    rejectEach ((List.range edits.length).reverse.map (e.now.nextId + ·)) last = .ok final →
    final.now.doc.toList.map characterPart = e.now.doc.toList.map characterPart ∧
    final.now.revisions = e.now.revisions

/--PRIMARY SPEC
A successful collapsed selection takes the preceding character's style inside a line, the following character's style at the start of a nonempty line, and the preceding character's style at the end of the document. In an empty document it retains the typing style.
-/
def select_caret_typing : Prop :=
  ∀ (e next : State) (a : Nat), e.select a a = .ok next →
    (e.now.doc.size = 0 → next.now.typing = e.now.typing) ∧
    (0 < a → a = e.now.doc.size → next.now.typing = e.now.doc[a - 1]!.style) ∧
    (0 < a → e.now.doc[a - 1]!.char ≠ '\n' →
      next.now.typing = e.now.doc[a - 1]!.style) ∧
    (a < e.now.doc.size → (a = 0 ∨ e.now.doc[a - 1]!.char = '\n') →
      next.now.typing = e.now.doc[a]!.style)

/--PRIMARY SPEC
Rich replacement succeeds for ordered in-bounds endpoints within the character limit, if the inserted characters are allowed and the edit does not overlap conflicting annotations or tracked insertions and formatting changes. Tracked deletions are points and do not block edits.
-/
def replaceRich_succeeds : Prop :=
  ∀ (e : State) (a b : Nat) (added : Document),
    a ≤ b → b ≤ e.now.doc.size → e.now.doc.size - (b - a) + added.size ≤ maxCharacters →
    (e.now.tracking = true → ∀ m ∈ e.now.annotations, m.last ≤ a ∨ b ≤ m.first) →
    (∀ r ∈ e.now.revisions,
      ¬ ((r.first < r.last ∧ a < r.last ∧ r.first < b) ∨
        (a = b ∧ r.first < a ∧ a < r.last))) →
    (∀ g ∈ added, allowedChar g.char = true) →
    ∃ next, e.replaceRich a b added = .ok next

end LeanWrite.Spec
