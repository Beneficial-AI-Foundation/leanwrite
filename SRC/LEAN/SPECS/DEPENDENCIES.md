# Specification dependency graph

[Open the complete graph](dependencies.svg) · [JSON with proof paths](dependencies.json) · [Graphviz source](dependencies.dot)

**87 specifications, 72 primary roots,
15 secondary dependencies, 27 edges.**

An arrow `A -> B` means the elaborated proof of A uses the public proof of B,
possibly through private or compiler-generated helpers. We expand those helpers
and stop at the next catalogued public proof. Transitive dependencies follow the
arrows. Standard library lemmas and internal helpers are not additional spec nodes.
Each JSON edge includes a witness path of Lean declaration names.

PRIMARY means zero incoming arrows; SECONDARY means at least one incoming arrow.
Isolated specs are PRIMARY. Every SECONDARY is reachable from a PRIMARY root.
This records dependencies of the current proof terms, not logical necessity or
human relevance. A helper-looking theorem unused by other spec proofs is PRIMARY
under this rule. Changing a proof can change this classification without changing
its statement. Module imports are a separate graph in `verification.json`.

Regenerate with `make spec-graph`; validate with `make test-proofs`. The fresh
proof audit independently re-extracts the graph and rejects stale classifications,
folder placement, markers or generated artifacts. All original propositions and their
hypotheses are retained.

## All nodes and direct dependencies

| Specification | Kind | Uses |
| --- | --- | --- |
| [`accepted_command_uses_next`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/CommandHandling.lean) | PRIMARY | None |
| [`accepted_request_is_well_formed`](LeanWriteSpec/SECONDARY_SPECS/Invariants.lean) | SECONDARY | None |
| [`accepting_keeps_and_rejecting_restores`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`applyNamedStyle_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `commit_snapshot`, `setInline_characters`, `setParagraph_characters` |
| [`applyNamedStyle_plainText_and_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `applyNamedStyle_characters` |
| [`attached_items_stay_attached`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/TextAttachmentPositions.lean) | PRIMARY | None |
| [`bold_italic_underline_touch_only_the_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`character_formatting_changes_only_named_properties`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`character_formatting_touches_only_the_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`checkRange_rejects`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | None |
| [`checkText_iff`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | None |
| [`commands_run_the_named_functions`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/CommandHandling.lean) | PRIMARY | None |
| [`commit_snapshot`](LeanWriteSpec/SECONDARY_SPECS/History.lean) | SECONDARY | None |
| [`consistency_check_never_refuses_an_edit`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Invariants.lean) | PRIMARY | `editing_commands_keep_state_sound`, `engine_states_are_sound` |
| [`copyParagraph_copies_settings`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`copy_takes_exactly_the_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`deleted_text_is_gone`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`editing_commands_keep_state_sound`](LeanWriteSpec/SECONDARY_SPECS/Invariants.lean) | SECONDARY | `checkRange_rejects` |
| [`engine_only_reads_requests_and_writes_replies`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/EngineIsolation.lean) | PRIMARY | None |
| [`engine_states_are_sound`](LeanWriteSpec/SECONDARY_SPECS/Invariants.lean) | SECONDARY | `checkRange_rejects` |
| [`engine_states_pass_check`](LeanWriteSpec/SECONDARY_SPECS/Invariants.lean) | SECONDARY | `engine_step_keeps_well_formed` |
| [`engine_step_keeps_well_formed`](LeanWriteSpec/SECONDARY_SPECS/Invariants.lean) | SECONDARY | `accepted_request_is_well_formed` |
| [`every_kept_document_reopens`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | `file_decodes_to_stored_document` |
| [`export_depends_only_on_document`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`export_refuses_what_it_cannot_hold`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | None |
| [`file_decodes_to_stored_document`](LeanWriteSpec/SECONDARY_SPECS/FileContents.lean) | SECONDARY | None |
| [`file_holds_only_the_listed_content`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/FileContents.lean) | PRIMARY | None |
| [`find_misses_no_occurrence`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FindAndReplace.lean) | PRIMARY | None |
| [`find_reports_only_real_occurrences`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FindAndReplace.lean) | PRIMARY | None |
| [`format_updates_selected_styles`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`handle_replace_result`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/CommandHandling.lean) | PRIMARY | `commit_snapshot`, `normalizeParagraphs_characters` |
| [`invariants_always_hold`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Invariants.lean) | PRIMARY | `engine_states_pass_check` |
| [`kept_documents_fit_rtf`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | None |
| [`list_commands_never_change_the_text`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`mail_merge_does_not_leak`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`mergeFiles_record_limit`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/InputChecks.lean) | PRIMARY | None |
| [`mergeRecord_requires_resolved_tracking`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/InputChecks.lean) | PRIMARY | None |
| [`moveAnnotations_empty_edit`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/TextAttachmentPositions.lean) | PRIMARY | `moveBoundary_empty_edit` |
| [`moveAnnotations_survivors`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/TextAttachmentPositions.lean) | PRIMARY | None |
| [`moveBoundary_empty_edit`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | None |
| [`nesting_limits_are_enforced`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/FileContents.lean) | PRIMARY | None |
| [`no_path_bypasses_text_checks`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Invariants.lean) | PRIMARY | `engine_states_pass_check` |
| [`normalizeParagraphs_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | None |
| [`odt_file_is_built_from_escaped_text`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/FileContents.lean) | PRIMARY | None |
| [`odt_text_is_escaped`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/FileContents.lean) | PRIMARY | None |
| [`only_preferences_command_changes_preferences`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/PrivateMode.lean) | PRIMARY | None |
| [`opened_files_pass_the_consistency_check`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Invariants.lean) | PRIMARY | None |
| [`opening_leaves_nothing_of_previous_document`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`oversized_files_are_refused`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/InputChecks.lean) | PRIMARY | None |
| [`paragraph_formatting_sets_the_named_settings`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`paragraph_formatting_touches_only_the_selected_paragraphs`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`pattern_search_reports_only_real_matches`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FindAndReplace.lean) | PRIMARY | None |
| [`private_mode_confines_content`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/PrivateMode.lean) | PRIMARY | `private_mode_refuses_outbound_queries` |
| [`private_mode_refuses_outbound_queries`](LeanWriteSpec/SECONDARY_SPECS/PrivateMode.lean) | SECONDARY | None |
| [`queries_never_change_state`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Queries.lean) | PRIMARY | None |
| [`recovery_copy_is_what_save_writes`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Queries.lean) | PRIMARY | None |
| [`rejected_command_preserves_state`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/CommandHandling.lean) | PRIMARY | None |
| [`rejecting_all_latest_first_restores_the_text`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`rejecting_at_once_undoes_a_tracked_edit`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`replaceRich_succeeds`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`replace_all_replaces_every_reported_occurrence`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FindAndReplace.lean) | PRIMARY | `commit_snapshot`, `normalizeParagraphs_characters` |
| [`request_names_select_the_listed_commands`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/CommandHandling.lean) | PRIMARY | None |
| [`rtf_character_reads_back`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | None |
| [`rtf_export_reads_back`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | None |
| [`rtf_text_is_escaped`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/FileContents.lean) | PRIMARY | None |
| [`save_and_reopen_loses_nothing`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | `file_decodes_to_stored_document` |
| [`saved_file_depends_only_on_document`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`saved_file_reopens`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/FileContents.lean) | PRIMARY | `file_decodes_to_stored_document` |
| [`select_caret_typing`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`select_spec`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`setInline_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | None |
| [`setParagraph_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | None |
| [`setStyle_updates_only_flag`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`settings_file_holds_only_preferences`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/PrivateMode.lean) | PRIMARY | None |
| [`spelling_never_changes_the_document`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Spelling.lean) | PRIMARY | None |
| [`structured_copy_takes_exactly_the_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy & Security/DocumentOnly.lean) | PRIMARY | None |
| [`tracked_edit_records_what_it_replaced`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`typing_list_cases_apply_exactly_when`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | `commit_snapshot`, `normalizeParagraphs_characters` |
| [`typing_replaces_exactly_the_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`typing_text_including_lists`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | `commit_snapshot`, `normalizeParagraphs_characters` |
| [`unchanged_commit_history`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/UndoAndRedo.lean) | PRIMARY | None |
| [`undo_is_a_true_inverse`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/UndoAndRedo.lean) | PRIMARY | None |
| [`unsaved_changes_indicator_is_exact`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/UndoAndRedo.lean) | PRIMARY | None |
| [`validateAnnotation_iff`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/InputChecks.lean) | PRIMARY | `checkText_iff` |
| [`validatePage_dimensions`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/InputChecks.lean) | PRIMARY | None |
| [`validatePage_iff`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/InputChecks.lean) | PRIMARY | `checkText_iff` |
| [`window_description_is_exactly_the_listed_entries`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Queries.lean) | PRIMARY | None |

## Mermaid source

```mermaid
flowchart LR
  accepted_command_uses_next["accepted_command_uses_next"]:::primary
  accepted_request_is_well_formed["accepted_request_is_well_formed"]:::secondary
  accepting_keeps_and_rejecting_restores["accepting_keeps_and_rejecting_restores"]:::primary
  applyNamedStyle_characters["applyNamedStyle_characters"]:::secondary
  applyNamedStyle_plainText_and_size["applyNamedStyle_plainText_and_size"]:::primary
  attached_items_stay_attached["attached_items_stay_attached"]:::primary
  bold_italic_underline_touch_only_the_selection["bold_italic_underline_touch_only_the_selection"]:::primary
  character_formatting_changes_only_named_properties["character_formatting_changes_only_named_properties"]:::primary
  character_formatting_touches_only_the_selection["character_formatting_touches_only_the_selection"]:::primary
  checkRange_rejects["checkRange_rejects"]:::secondary
  checkText_iff["checkText_iff"]:::secondary
  commands_run_the_named_functions["commands_run_the_named_functions"]:::primary
  commit_snapshot["commit_snapshot"]:::secondary
  consistency_check_never_refuses_an_edit["consistency_check_never_refuses_an_edit"]:::primary
  copyParagraph_copies_settings["copyParagraph_copies_settings"]:::primary
  copy_takes_exactly_the_selection["copy_takes_exactly_the_selection"]:::primary
  deleted_text_is_gone["deleted_text_is_gone"]:::primary
  editing_commands_keep_state_sound["editing_commands_keep_state_sound"]:::secondary
  engine_only_reads_requests_and_writes_replies["engine_only_reads_requests_and_writes_replies"]:::primary
  engine_states_are_sound["engine_states_are_sound"]:::secondary
  engine_states_pass_check["engine_states_pass_check"]:::secondary
  engine_step_keeps_well_formed["engine_step_keeps_well_formed"]:::secondary
  every_kept_document_reopens["every_kept_document_reopens"]:::primary
  export_depends_only_on_document["export_depends_only_on_document"]:::primary
  export_refuses_what_it_cannot_hold["export_refuses_what_it_cannot_hold"]:::primary
  file_decodes_to_stored_document["file_decodes_to_stored_document"]:::secondary
  file_holds_only_the_listed_content["file_holds_only_the_listed_content"]:::primary
  find_misses_no_occurrence["find_misses_no_occurrence"]:::primary
  find_reports_only_real_occurrences["find_reports_only_real_occurrences"]:::primary
  format_updates_selected_styles["format_updates_selected_styles"]:::primary
  handle_replace_result["handle_replace_result"]:::primary
  invariants_always_hold["invariants_always_hold"]:::primary
  kept_documents_fit_rtf["kept_documents_fit_rtf"]:::primary
  list_commands_never_change_the_text["list_commands_never_change_the_text"]:::primary
  mail_merge_does_not_leak["mail_merge_does_not_leak"]:::primary
  mergeFiles_record_limit["mergeFiles_record_limit"]:::primary
  mergeRecord_requires_resolved_tracking["mergeRecord_requires_resolved_tracking"]:::primary
  moveAnnotations_empty_edit["moveAnnotations_empty_edit"]:::primary
  moveAnnotations_survivors["moveAnnotations_survivors"]:::primary
  moveBoundary_empty_edit["moveBoundary_empty_edit"]:::secondary
  nesting_limits_are_enforced["nesting_limits_are_enforced"]:::primary
  no_path_bypasses_text_checks["no_path_bypasses_text_checks"]:::primary
  normalizeParagraphs_characters["normalizeParagraphs_characters"]:::secondary
  odt_file_is_built_from_escaped_text["odt_file_is_built_from_escaped_text"]:::primary
  odt_text_is_escaped["odt_text_is_escaped"]:::primary
  only_preferences_command_changes_preferences["only_preferences_command_changes_preferences"]:::primary
  opened_files_pass_the_consistency_check["opened_files_pass_the_consistency_check"]:::primary
  opening_leaves_nothing_of_previous_document["opening_leaves_nothing_of_previous_document"]:::primary
  oversized_files_are_refused["oversized_files_are_refused"]:::primary
  paragraph_formatting_sets_the_named_settings["paragraph_formatting_sets_the_named_settings"]:::primary
  paragraph_formatting_touches_only_the_selected_paragraphs["paragraph_formatting_touches_only_the_selected_paragraphs"]:::primary
  pattern_search_reports_only_real_matches["pattern_search_reports_only_real_matches"]:::primary
  private_mode_confines_content["private_mode_confines_content"]:::primary
  private_mode_refuses_outbound_queries["private_mode_refuses_outbound_queries"]:::secondary
  queries_never_change_state["queries_never_change_state"]:::primary
  recovery_copy_is_what_save_writes["recovery_copy_is_what_save_writes"]:::primary
  rejected_command_preserves_state["rejected_command_preserves_state"]:::primary
  rejecting_all_latest_first_restores_the_text["rejecting_all_latest_first_restores_the_text"]:::primary
  rejecting_at_once_undoes_a_tracked_edit["rejecting_at_once_undoes_a_tracked_edit"]:::primary
  replaceRich_succeeds["replaceRich_succeeds"]:::primary
  replace_all_replaces_every_reported_occurrence["replace_all_replaces_every_reported_occurrence"]:::primary
  request_names_select_the_listed_commands["request_names_select_the_listed_commands"]:::primary
  rtf_character_reads_back["rtf_character_reads_back"]:::primary
  rtf_export_reads_back["rtf_export_reads_back"]:::primary
  rtf_text_is_escaped["rtf_text_is_escaped"]:::primary
  save_and_reopen_loses_nothing["save_and_reopen_loses_nothing"]:::primary
  saved_file_depends_only_on_document["saved_file_depends_only_on_document"]:::primary
  saved_file_reopens["saved_file_reopens"]:::primary
  select_caret_typing["select_caret_typing"]:::primary
  select_spec["select_spec"]:::primary
  setInline_characters["setInline_characters"]:::secondary
  setParagraph_characters["setParagraph_characters"]:::secondary
  setStyle_updates_only_flag["setStyle_updates_only_flag"]:::primary
  settings_file_holds_only_preferences["settings_file_holds_only_preferences"]:::primary
  spelling_never_changes_the_document["spelling_never_changes_the_document"]:::primary
  structured_copy_takes_exactly_the_selection["structured_copy_takes_exactly_the_selection"]:::primary
  tracked_edit_records_what_it_replaced["tracked_edit_records_what_it_replaced"]:::primary
  typing_list_cases_apply_exactly_when["typing_list_cases_apply_exactly_when"]:::primary
  typing_replaces_exactly_the_selection["typing_replaces_exactly_the_selection"]:::primary
  typing_text_including_lists["typing_text_including_lists"]:::primary
  unchanged_commit_history["unchanged_commit_history"]:::primary
  undo_is_a_true_inverse["undo_is_a_true_inverse"]:::primary
  unsaved_changes_indicator_is_exact["unsaved_changes_indicator_is_exact"]:::primary
  validateAnnotation_iff["validateAnnotation_iff"]:::primary
  validatePage_dimensions["validatePage_dimensions"]:::primary
  validatePage_iff["validatePage_iff"]:::primary
  window_description_is_exactly_the_listed_entries["window_description_is_exactly_the_listed_entries"]:::primary
  applyNamedStyle_characters --> commit_snapshot
  applyNamedStyle_characters --> setInline_characters
  applyNamedStyle_characters --> setParagraph_characters
  applyNamedStyle_plainText_and_size --> applyNamedStyle_characters
  consistency_check_never_refuses_an_edit --> editing_commands_keep_state_sound
  consistency_check_never_refuses_an_edit --> engine_states_are_sound
  editing_commands_keep_state_sound --> checkRange_rejects
  engine_states_are_sound --> checkRange_rejects
  engine_states_pass_check --> engine_step_keeps_well_formed
  engine_step_keeps_well_formed --> accepted_request_is_well_formed
  every_kept_document_reopens --> file_decodes_to_stored_document
  handle_replace_result --> commit_snapshot
  handle_replace_result --> normalizeParagraphs_characters
  invariants_always_hold --> engine_states_pass_check
  moveAnnotations_empty_edit --> moveBoundary_empty_edit
  no_path_bypasses_text_checks --> engine_states_pass_check
  private_mode_confines_content --> private_mode_refuses_outbound_queries
  replace_all_replaces_every_reported_occurrence --> commit_snapshot
  replace_all_replaces_every_reported_occurrence --> normalizeParagraphs_characters
  save_and_reopen_loses_nothing --> file_decodes_to_stored_document
  saved_file_reopens --> file_decodes_to_stored_document
  typing_list_cases_apply_exactly_when --> commit_snapshot
  typing_list_cases_apply_exactly_when --> normalizeParagraphs_characters
  typing_text_including_lists --> commit_snapshot
  typing_text_including_lists --> normalizeParagraphs_characters
  validateAnnotation_iff --> checkText_iff
  validatePage_iff --> checkText_iff
  classDef primary fill:#e6f2ff,stroke:#2563a6
  classDef secondary fill:#fff2dc,stroke:#9a650b
```
