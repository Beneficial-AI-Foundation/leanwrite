import LeanWrite

/-!
Primary root specifications: Invariants.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

-- Shared statement vocabulary: the state the engine holds after reading the
-- given request lines one after another, starting from a new empty document.
abbrev stateAfter (lines : List String) : State :=
  lines.foldl (fun e line => (engineStep e line).1) {}

/--PRIMARY SPEC
After any sequence of requests, starting from a new empty document, the state the Lean engine holds is well formed: the selection lies inside the document; every comment, bookmark and other attached item, and every tracked change, starts and ends inside the document, with its start not after its end; the document has at most 10 million characters; Undo and Redo together hold at most 100 steps; the text contains no control characters other than newline, tab and page break; and alignment, indents and spacing are the same throughout each paragraph. The engine enforces this itself: it checks every new state and refuses any request whose result would break one of these rules, leaving the state as it was.
-/
def invariants_always_hold : Prop :=
  ∀ (lines : List String),
    let e := stateAfter lines
    let s := e.now
    -- the selection lies inside the document
    s.first ≤ s.last ∧ s.last ≤ s.doc.size ∧
    -- size limit
    s.doc.size ≤ 10000000 ∧
    -- attached items and tracked changes lie inside the document
    (∀ m ∈ s.annotations, m.first ≤ m.last ∧ m.last ≤ s.doc.size) ∧
    (∀ r ∈ s.revisions, r.first ≤ r.last ∧ r.last ≤ s.doc.size) ∧
    -- no control characters other than newline (10), tab (9) and page break (12)
    (∀ g ∈ s.doc, g.char.toNat < 32 → g.char = '\n' ∨ g.char = '\t' ∨ g.char.toNat = 12) ∧
    -- neighbouring characters agree on paragraph settings unless a newline separates them
    (∀ i, i + 1 < s.doc.size →
      s.doc[i]!.char = '\n' ∨ sameParagraphSettings s.doc[i]!.style s.doc[i + 1]!.style = true) ∧
    -- history limit
    e.history.past.length + e.history.future.length ≤ 100

/--PRIMARY SPEC
The engine's consistency check never refuses an editing command. Start from a new empty document and send any sequence of requests. In the state reached, take any command other than the five that open a file. If the command itself succeeds, the state it produces is well formed, so the consistency check that follows has nothing to object to. This holds for all 30 such commands: typing, deleting and pasting, formatting, lists, styles, Find and Replace, attached items, inserted objects, fields, page settings, Track Changes, Undo and Redo, and the rest. For the five commands that open a file, the check is the validation of the file: a file is accepted only if the document read from it is well formed. Other limits, such as the maximum file size, can still refuse a command.
-/
def consistency_check_never_refuses_an_edit : Prop :=
  ∀ (lines : List String) (c : Command) (next : State) (extra : Extras),
    c.opensFile = false →
    (stateAfter lines).apply c = .ok (next, extra) → next.wellFormed = true

/--PRIMARY SPEC
No path bypasses the checks on text. After any sequence of requests, whether the text arrived by typing, pasting, opening a file, importing, mail merge fields, Replace All or any other command, the document's whole text would be accepted by the same check that typing applies, and the document has at most 10 million characters.
-/
def no_path_bypasses_text_checks : Prop :=
  ∀ (lines : List String),
    checkText (plainText (stateAfter lines).now.doc) = .ok () ∧
    (stateAfter lines).now.doc.size ≤ maxCharacters

/--PRIMARY SPEC
An opened file always passes the consistency check. Whenever one of the five file-opening commands succeeds (open RTF, open a LeanWrite file, restore a recovery copy, open ODT, open a converted document), the new state passes the same consistency check that is applied after every request: the selection, the attached items and the tracked changes lie inside the document, the document has at most 10 million characters and no forbidden control character, each paragraph has one set of paragraph settings, and the Undo history is within its limit. This holds because each opening command checks what was read from the file and refuses it otherwise; it does not say that the file readers never produce such content. Not covered: the two further checks made after every request (the RTF size limit and that the document can be saved and reopened), which can still refuse an opened file.
-/
def opened_files_pass_the_consistency_check : Prop :=
  ∀ (s next : State) (c : Command) (extra : Extras), c.opensFile = true →
    s.apply c = .ok (next, extra) → next.wellFormed = true

end LeanWrite.Spec
