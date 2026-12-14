import Challenge.Definitions.Privacy_and_Security.EngineIsolation

namespace LeanWrite.Proofs

/-- The Lean engine never uses the camera. It has no way to: its only contact with the outside world is reading requests from the app and writing replies to it. This is about the Lean engine, not the macOS part of the app. -/
theorem engine_never_uses_camera : Spec.engine_never_uses_camera := sorry

/-- The Lean engine never uses the microphone. It has no way to: its only contact with the outside world is reading requests from the app and writing replies to it. This is about the Lean engine, not the macOS part of the app. -/
theorem engine_never_uses_microphone : Spec.engine_never_uses_microphone := sorry

/-- The Lean engine never opens a network connection and never reads or writes a file itself. Its only contact with the outside world is reading requests from the app and writing replies to it, so a document can leave the engine only inside a reply to the app. -/
theorem engine_has_no_network_or_file_access : Spec.engine_has_no_network_or_file_access := sorry

/-- Opening a document in the Lean engine never runs anything and never fetches anything. The engine can only read requests from the app and write replies to it, so no file it is given can make it start a program, run a script or load anything from elsewhere. This is about the Lean engine, not the software that reads Word, HTML and Pages files before the engine sees them. -/
theorem engine_opening_never_runs_anything : Spec.engine_opening_never_runs_anything := sorry

/-- A document cannot make the Lean engine read or write any other file. Links and images in a document are stored as data and are never followed by the engine, which can only read requests from the app and write replies to it. -/
theorem engine_document_cannot_touch_other_files : Spec.engine_document_cannot_touch_other_files := sorry

end LeanWrite.Proofs
