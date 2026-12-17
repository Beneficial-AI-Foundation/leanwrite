import LeanWrite

/-!
Primary root specifications: PrivateMode.
Classification follows the elaborated proof dependency graph.
Explicit hypotheses and proof scope remain part of each statement.
-/
namespace LeanWrite.Spec

/--PRIMARY SPEC
While Private mode is on, the Lean engine answers a request only for one of four purposes: to draw the window (which is all that printing, a screenshot or screen sharing can show), for a save the user asked for, for Copy or Cut into LeanWrite's own internal buffer, or to write the settings file. Every request to put content on the system clipboard or into an automatic recovery copy fails. This covers the Lean engine only: the app's window code (AppKit on macOS, Tcl/Tk on Windows and Linux) is tested, not proved, and is trusted to state each request's purpose honestly.
-/
def private_mode_confines_content : Prop :=
  ∀ (e next : State) (j reply : Lean.Json),
    e.preferences.privateMode = true →
    handle e j = .ok (next, reply) →
    ∃ r, parseRequest j = .ok r ∧
      (r.purpose = .display ∨ r.purpose = .save ∨
       r.purpose = .internalClipboard ∨ r.purpose = .settings)

/--PRIMARY SPEC
Only the Preferences command can change a preference. After any other command succeeds, every preference, including Private mode, is exactly what it was before. So nothing but the user's own setting can turn Private mode off.
-/
def only_preferences_command_changes_preferences : Prop :=
  ∀ (s next : State) (c : Command) (extra : Extras),
    s.apply c = .ok (next, extra) →
    (∀ patch, c ≠ .setPreferences patch) →
    next.preferences = s.preferences

/--PRIMARY SPEC
The contents the engine produces for the settings file depend on the preferences and on nothing else. Two states with the same preferences produce exactly the same settings file, whatever their documents, selections, histories or fonts. So the settings file cannot contain any document content.
-/
def settings_file_holds_only_preferences : Prop :=
  ∀ (s t : State),
    s.preferences = t.preferences →
    s.answer .exportSettings = t.answer .exportSettings

end LeanWrite.Spec
