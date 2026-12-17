import LeanWrite

/-!
Primary root specifications: Queries.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
No request that only asks for something (the current state, a file to save, the selection to copy, a recovery copy, the settings file, spelling suggestions, a mail merge) changes the Lean engine's state in any way: when such a request is accepted, the state afterwards is exactly the state before.
-/
def queries_never_change_state : Prop :=
  ∀ (e next : State) (j reply : Lean.Json) (q : Query),
    parseRequest j = .ok (.query q) → handle e j = .ok (next, reply) → next = e

/--PRIMARY SPEC
Whenever the Lean engine produces a recovery copy, its content is identical to the content the engine would produce for Save at that moment. In Private mode the engine produces no recovery copy.
-/
def recovery_copy_is_what_save_writes : Prop :=
  ∀ (s : State) (x : Extras),
    s.answer .recoveryCopy = .ok x →
      s.preferences.privateMode = false ∧ s.answer .exportNative = .ok x

/--PRIMARY SPEC
The window shows the state and nothing else. The description from which the window is drawn is exactly the following 18 entries, each computed from the engine's state as listed, followed by whatever the request itself returned (a file to save, search results and so on): the text runs, the selection, the formatting for the next typed character, the unsaved-changes indicator, whether Undo and Redo are available, the page settings, the attached items, the named styles, the Track Changes switch, the tracked changes (with the plain text each replaced, and for a deletion that a later change deleted across, the number of that change and where in its text the deletion stood), the outline, the character count, the preferences, and the words to underline as misspelled, which are computed only when spelling checks are on. The font list and the spelling word list are not in it. Not covered: how the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) draws the description.
-/
def window_description_is_exactly_the_listed_entries : Prop :=
  ∀ (e : State) (extra : List (String × Lean.Json)), response e extra = Lean.Json.mkObj ([
    ("ok", Lean.toJson true), ("runs", runs e.now.doc),
    ("first", Lean.toJson e.now.first), ("last", Lean.toJson e.now.last),
    ("typing", Lean.toJson e.now.typing), ("dirty", Lean.toJson e.dirty),
    ("canUndo", Lean.toJson (!e.history.past.isEmpty)), ("canRedo", Lean.toJson (!e.history.future.isEmpty)),
    ("page", Lean.toJson e.now.page), ("annotations", Lean.toJson e.now.annotations),
    ("styles", Lean.toJson e.now.styles), ("tracking", Lean.toJson e.now.tracking),
    ("revisions", .arr (e.now.revisions.map fun r => Lean.Json.mkObj [("id", Lean.toJson r.id),
      ("first", Lean.toJson r.first), ("last", Lean.toJson r.last), ("deleted", Lean.toJson (plainText r.before)),
      ("author", Lean.toJson r.author), ("date", Lean.toJson r.date),
      ("parked", Lean.toJson r.parked),
      ("formatting", Lean.toJson (plainText r.before == plainText (e.now.doc.extract r.first r.last)))])),
    ("outline", outline e.now), ("characters", Lean.toJson e.now.doc.size),
    ("markers", .arr ((listMarkers e.now).map fun (p, m) => .arr #[Lean.toJson p, Lean.toJson m])),
    ("preferences", Lean.toJson e.preferences),
    ("misspelled", Lean.toJson (if e.preferences.checkSpelling then
      (misspellings e.system.dictionary e.now.doc).map (fun (a, b) => #[a, b]) else #[]))] ++ extra)

end LeanWrite.Spec
