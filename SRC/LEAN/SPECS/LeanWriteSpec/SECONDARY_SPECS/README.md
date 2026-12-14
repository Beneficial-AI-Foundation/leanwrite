# Secondary specifications: proof dependencies

These **14 SECONDARY specifications** are used by another specification's proof.
All are reachable from at least one PRIMARY root in the
[dependency graph](../../DEPENDENCIES.md). Arrows go from a spec to a spec used
in its proof, with private/generated helpers expanded. Adjacent descriptions
begin with `/--SECONDARY SPEC`. Statements and hypotheses are unchanged.

This is the structural definition requested by the user. An unused helper-looking
statement is PRIMARY, not SECONDARY. Dependency means use in the current proof;
it does not assert that every possible proof must use this lemma.

## Editing

Source: [Editing.lean](Editing.lean).

- `checkRange_rejects`: An unordered or out-of-document selection is rejected with the stated error. Used by: `editing_commands_keep_state_sound`, `engine_states_are_sound`.

## History

Source: [History.lean](History.lean).

- `commit_snapshot`: Committing a snapshot makes precisely that snapshot the current document state. Used by: `applyNamedStyle_characters`, `replace_all_replaces_every_reported_occurrence`, `typing_list_cases_apply_exactly_when`, `typing_text_including_lists`.

## Formatting

Source: [Formatting.lean](Formatting.lean).

- `setInline_characters`: A successful inline-style patch changes no characters. Used by: `applyNamedStyle_characters`.
- `setParagraph_characters`: A successful paragraph-style patch, including its normalization step, changes no characters. Used by: `applyNamedStyle_characters`.
- `applyNamedStyle_characters`: Successfully applying a named style preserves the exact characters, including paragraph-style applications. Used by: `applyNamedStyle_plainText_and_size`.
- `normalizeParagraphs_characters`: Normalizing paragraph formatting preserves every character in its original order. Used by: `replace_all_replaces_every_reported_occurrence`, `typing_list_cases_apply_exactly_when`, `typing_text_including_lists`.

## FileContents

Source: [FileContents.lean](FileContents.lean).

- `file_decodes_to_stored_document`: Decoding the LeanWrite file written for a document, before any checks are applied, gives back every stored part of that document: characters with formatting, page settings, attached items, named styles, tracked changes, the Track Changes switch and the next identifier. Used by: `every_kept_document_reopens`, `save_and_reopen_loses_nothing`, `saved_file_reopens`.

## Invariants

Source: [Invariants.lean](Invariants.lean).

- `accepted_request_is_well_formed`: Whenever the engine accepts a request, the resulting state passes the well-formedness check. Used by: `engine_step_keeps_well_formed`.
- `engine_step_keeps_well_formed`: One turn of the engine keeps a well-formed state well formed, whether the request is accepted or rejected. Used by: `engine_states_pass_check`.
- `engine_states_pass_check`: After any sequence of requests, starting from a new empty document, the state passes the well-formedness check. Used by: `invariants_always_hold`, `no_path_bypasses_text_checks`.
- `editing_commands_keep_state_sound`: Call a state sound if it is well formed and every document that Undo or Redo could bring back is well formed too. Whenever a command other than the five that open a file succeeds on a sound state, the resulting state is sound. Used by: `consistency_check_never_refuses_an_edit`.
- `engine_states_are_sound`: After any sequence of requests, starting from a new empty document, the state is sound: it is well formed, and so is every document that Undo or Redo could bring back. Used by: `consistency_check_never_refuses_an_edit`.

## EngineIsolation

Source: [EngineIsolation.lean](EngineIsolation.lean).

- `engine_only_reads_requests_and_writes_replies`: The running Lean engine is exactly the request-and-reply loop, connected to the channel the app provides. The loop is written against an interface that offers two operations only, read a line and write a line, so it is handed no operation for files, the network, devices or other programs. Used by: `engine_document_cannot_touch_other_files`, `engine_has_no_network_or_file_access`, `engine_never_uses_camera`, `engine_never_uses_microphone`, `engine_opening_never_runs_anything`.

## PrivateMode

Source: [PrivateMode.lean](PrivateMode.lean).

- `private_mode_refuses_outbound_queries`: While Private mode is on, a query whose purpose is the system clipboard or an automatic recovery copy is answered with an error and no content. Used by: `private_mode_confines_content`.

[Primary roots](../SPECS_FOR_HUMAN/README.md).
