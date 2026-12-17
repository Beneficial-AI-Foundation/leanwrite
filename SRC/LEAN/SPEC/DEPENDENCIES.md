# Specification dependency graph

[Open the complete graph](dependencies.svg) · [JSON with proof paths](dependencies.json) · [Graphviz source](dependencies.dot)

**83 specifications, 67 primary roots,
16 secondary dependencies, 37 edges.**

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
catalog dependencies or generated artifacts. All original propositions and their
hypotheses are retained.

## All nodes and direct dependencies

| Specification | Kind | Uses |
| --- | --- | --- |
| [`accepted_command_uses_next`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean) | PRIMARY | None |
| [`applyNamedStyle_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `commit_snapshot`, `setInline_characters`, `setParagraph_characters` |
| [`applyNamedStyle_plainText_and_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `applyNamedStyle_characters` |
| [`changed_commit_history`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean) | PRIMARY | None |
| [`changed_commit_undo`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`checkRange_iff`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | None |
| [`checkRange_rejects`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | None |
| [`checkText_iff`](LeanWriteSpec/SECONDARY_SPECS/Validation.lean) | SECONDARY | None |
| [`commit_history_bound`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean) | PRIMARY | None |
| [`commit_preserves_saved`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`commit_snapshot`](LeanWriteSpec/SECONDARY_SPECS/History.lean) | SECONDARY | None |
| [`commit_total_history_bound`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean) | PRIMARY | None |
| [`copyParagraph_copies_settings`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`copyParagraph_idempotent`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`copyParagraph_preserves_inline`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`escape_supplementary`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean) | PRIMARY | None |
| [`format_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `checkRange_iff`, `commit_snapshot` |
| [`format_plainText_and_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `format_characters` |
| [`format_updates_selected_styles`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `commit_snapshot` |
| [`handle_replace_result`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean) | PRIMARY | `checkRange_iff`, `commit_snapshot`, `replaceRich_characters` |
| [`main_uses_dispatch`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean) | PRIMARY | None |
| [`markSaved_clean`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`markSaved_clears_dirty`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`markSaved_idempotent`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`markSaved_preserves_state`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`mergeFiles_record_limit`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean) | PRIMARY | None |
| [`mergeRecord_requires_resolved_tracking`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Validation.lean) | PRIMARY | None |
| [`moveAnnotations_bounds`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean) | PRIMARY | `moveBoundary_bounded` |
| [`moveAnnotations_count`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean) | PRIMARY | None |
| [`moveAnnotations_empty_edit`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | `moveBoundary_empty_edit` |
| [`moveAnnotations_preserves_identity`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | None |
| [`moveAnnotations_survivors`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | None |
| [`moveBoundary_after`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | None |
| [`moveBoundary_before`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | None |
| [`moveBoundary_bounded`](LeanWriteSpec/SECONDARY_SPECS/Anchors.lean) | SECONDARY | None |
| [`moveBoundary_empty_edit`](LeanWriteSpec/SECONDARY_SPECS/Anchors.lean) | SECONDARY | None |
| [`moveBoundary_inside`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean) | PRIMARY | None |
| [`moveBoundary_monotone`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean) | PRIMARY | None |
| [`nativeFile_omits_selection`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy/Serialization.lean) | PRIMARY | None |
| [`nativeFile_omits_typing`](LeanWriteSpec/SPECS_FOR_HUMAN/Privacy/Serialization.lean) | PRIMARY | None |
| [`nativeFile_roundtrip_unstructured`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean) | PRIMARY | None |
| [`no_full_snapshot_decoder`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean) | PRIMARY | None |
| [`normalizeParagraphs_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | None |
| [`normalizeParagraphs_plainText`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `normalizeParagraphs_characters` |
| [`normalizeParagraphs_size`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `normalizeParagraphs_characters` |
| [`plainText_length`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`redo_empty`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`redo_history_total`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean) | PRIMARY | None |
| [`redo_preserves_saved`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`redo_undo`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`rejected_command_preserves_state`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean) | PRIMARY | None |
| [`replaceRich_characters`](LeanWriteSpec/SECONDARY_SPECS/Editing.lean) | SECONDARY | `checkRange_iff`, `commit_snapshot`, `normalizeParagraphs_characters` |
| [`replaceRich_rejects_range`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean) | PRIMARY | `checkRange_rejects` |
| [`replaceRich_rejects_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean) | PRIMARY | `checkRange_iff` |
| [`replaceRich_size_and_caret`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | `checkRange_iff`, `commit_snapshot`, `normalizeParagraphs_size` |
| [`replaceRich_succeeds`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | `checkRange_iff` |
| [`restyle_characters`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`select_caret_typing`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`select_indices_safe`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean) | PRIMARY | `checkRange_iff` |
| [`select_spec`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`select_succeeds_iff`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean) | PRIMARY | None |
| [`setInline_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `commit_snapshot` |
| [`setInline_plainText_and_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `setInline_characters` |
| [`setParagraph_characters`](LeanWriteSpec/SECONDARY_SPECS/Formatting.lean) | SECONDARY | `commit_snapshot`, `normalizeParagraphs_characters` |
| [`setParagraph_plainText_and_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | `setParagraph_characters` |
| [`setStyle_idempotent`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`setStyle_updates_only_flag`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`setStyle_value`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean) | PRIMARY | None |
| [`supplementary_unicode_roundtrip`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean) | PRIMARY | `utf16_pair_decodes`, `utf16_signed_unit` |
| [`textDocument_plainText`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`textDocument_size`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean) | PRIMARY | None |
| [`unchanged_commit_history`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`undo_empty`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`undo_history_total`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean) | PRIMARY | None |
| [`undo_preserves_saved`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`undo_redo`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean) | PRIMARY | None |
| [`utf16_high_unit`](LeanWriteSpec/SECONDARY_SPECS/Serialization.lean) | SECONDARY | None |
| [`utf16_pair_decodes`](LeanWriteSpec/SECONDARY_SPECS/Serialization.lean) | SECONDARY | `utf16_high_unit` |
| [`utf16_signed_unit`](LeanWriteSpec/SECONDARY_SPECS/Serialization.lean) | SECONDARY | None |
| [`validateAnnotation_iff`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Validation.lean) | PRIMARY | `checkRange_iff`, `checkText_iff` |
| [`validateAnnotation_range`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean) | PRIMARY | `checkRange_rejects` |
| [`validatePage_dimensions`](LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean) | PRIMARY | None |
| [`validatePage_iff`](LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Validation.lean) | PRIMARY | `checkText_iff` |

## Mermaid source

```mermaid
flowchart LR
  accepted_command_uses_next["accepted_command_uses_next"]:::primary
  applyNamedStyle_characters["applyNamedStyle_characters"]:::secondary
  applyNamedStyle_plainText_and_size["applyNamedStyle_plainText_and_size"]:::primary
  changed_commit_history["changed_commit_history"]:::primary
  changed_commit_undo["changed_commit_undo"]:::primary
  checkRange_iff["checkRange_iff"]:::secondary
  checkRange_rejects["checkRange_rejects"]:::secondary
  checkText_iff["checkText_iff"]:::secondary
  commit_history_bound["commit_history_bound"]:::primary
  commit_preserves_saved["commit_preserves_saved"]:::primary
  commit_snapshot["commit_snapshot"]:::secondary
  commit_total_history_bound["commit_total_history_bound"]:::primary
  copyParagraph_copies_settings["copyParagraph_copies_settings"]:::primary
  copyParagraph_idempotent["copyParagraph_idempotent"]:::primary
  copyParagraph_preserves_inline["copyParagraph_preserves_inline"]:::primary
  escape_supplementary["escape_supplementary"]:::primary
  format_characters["format_characters"]:::secondary
  format_plainText_and_size["format_plainText_and_size"]:::primary
  format_updates_selected_styles["format_updates_selected_styles"]:::primary
  handle_replace_result["handle_replace_result"]:::primary
  main_uses_dispatch["main_uses_dispatch"]:::primary
  markSaved_clean["markSaved_clean"]:::primary
  markSaved_clears_dirty["markSaved_clears_dirty"]:::primary
  markSaved_idempotent["markSaved_idempotent"]:::primary
  markSaved_preserves_state["markSaved_preserves_state"]:::primary
  mergeFiles_record_limit["mergeFiles_record_limit"]:::primary
  mergeRecord_requires_resolved_tracking["mergeRecord_requires_resolved_tracking"]:::primary
  moveAnnotations_bounds["moveAnnotations_bounds"]:::primary
  moveAnnotations_count["moveAnnotations_count"]:::primary
  moveAnnotations_empty_edit["moveAnnotations_empty_edit"]:::primary
  moveAnnotations_preserves_identity["moveAnnotations_preserves_identity"]:::primary
  moveAnnotations_survivors["moveAnnotations_survivors"]:::primary
  moveBoundary_after["moveBoundary_after"]:::primary
  moveBoundary_before["moveBoundary_before"]:::primary
  moveBoundary_bounded["moveBoundary_bounded"]:::secondary
  moveBoundary_empty_edit["moveBoundary_empty_edit"]:::secondary
  moveBoundary_inside["moveBoundary_inside"]:::primary
  moveBoundary_monotone["moveBoundary_monotone"]:::primary
  nativeFile_omits_selection["nativeFile_omits_selection"]:::primary
  nativeFile_omits_typing["nativeFile_omits_typing"]:::primary
  nativeFile_roundtrip_unstructured["nativeFile_roundtrip_unstructured"]:::primary
  no_full_snapshot_decoder["no_full_snapshot_decoder"]:::primary
  normalizeParagraphs_characters["normalizeParagraphs_characters"]:::secondary
  normalizeParagraphs_plainText["normalizeParagraphs_plainText"]:::primary
  normalizeParagraphs_size["normalizeParagraphs_size"]:::secondary
  plainText_length["plainText_length"]:::primary
  redo_empty["redo_empty"]:::primary
  redo_history_total["redo_history_total"]:::primary
  redo_preserves_saved["redo_preserves_saved"]:::primary
  redo_undo["redo_undo"]:::primary
  rejected_command_preserves_state["rejected_command_preserves_state"]:::primary
  replaceRich_characters["replaceRich_characters"]:::secondary
  replaceRich_rejects_range["replaceRich_rejects_range"]:::primary
  replaceRich_rejects_size["replaceRich_rejects_size"]:::primary
  replaceRich_size_and_caret["replaceRich_size_and_caret"]:::primary
  replaceRich_succeeds["replaceRich_succeeds"]:::primary
  restyle_characters["restyle_characters"]:::primary
  select_caret_typing["select_caret_typing"]:::primary
  select_indices_safe["select_indices_safe"]:::primary
  select_spec["select_spec"]:::primary
  select_succeeds_iff["select_succeeds_iff"]:::primary
  setInline_characters["setInline_characters"]:::secondary
  setInline_plainText_and_size["setInline_plainText_and_size"]:::primary
  setParagraph_characters["setParagraph_characters"]:::secondary
  setParagraph_plainText_and_size["setParagraph_plainText_and_size"]:::primary
  setStyle_idempotent["setStyle_idempotent"]:::primary
  setStyle_updates_only_flag["setStyle_updates_only_flag"]:::primary
  setStyle_value["setStyle_value"]:::primary
  supplementary_unicode_roundtrip["supplementary_unicode_roundtrip"]:::primary
  textDocument_plainText["textDocument_plainText"]:::primary
  textDocument_size["textDocument_size"]:::primary
  unchanged_commit_history["unchanged_commit_history"]:::primary
  undo_empty["undo_empty"]:::primary
  undo_history_total["undo_history_total"]:::primary
  undo_preserves_saved["undo_preserves_saved"]:::primary
  undo_redo["undo_redo"]:::primary
  utf16_high_unit["utf16_high_unit"]:::secondary
  utf16_pair_decodes["utf16_pair_decodes"]:::secondary
  utf16_signed_unit["utf16_signed_unit"]:::secondary
  validateAnnotation_iff["validateAnnotation_iff"]:::primary
  validateAnnotation_range["validateAnnotation_range"]:::primary
  validatePage_dimensions["validatePage_dimensions"]:::primary
  validatePage_iff["validatePage_iff"]:::primary
  applyNamedStyle_characters --> commit_snapshot
  applyNamedStyle_characters --> setInline_characters
  applyNamedStyle_characters --> setParagraph_characters
  applyNamedStyle_plainText_and_size --> applyNamedStyle_characters
  format_characters --> checkRange_iff
  format_characters --> commit_snapshot
  format_plainText_and_size --> format_characters
  format_updates_selected_styles --> commit_snapshot
  handle_replace_result --> checkRange_iff
  handle_replace_result --> commit_snapshot
  handle_replace_result --> replaceRich_characters
  moveAnnotations_bounds --> moveBoundary_bounded
  moveAnnotations_empty_edit --> moveBoundary_empty_edit
  normalizeParagraphs_plainText --> normalizeParagraphs_characters
  normalizeParagraphs_size --> normalizeParagraphs_characters
  replaceRich_characters --> checkRange_iff
  replaceRich_characters --> commit_snapshot
  replaceRich_characters --> normalizeParagraphs_characters
  replaceRich_rejects_range --> checkRange_rejects
  replaceRich_rejects_size --> checkRange_iff
  replaceRich_size_and_caret --> checkRange_iff
  replaceRich_size_and_caret --> commit_snapshot
  replaceRich_size_and_caret --> normalizeParagraphs_size
  replaceRich_succeeds --> checkRange_iff
  select_indices_safe --> checkRange_iff
  setInline_characters --> commit_snapshot
  setInline_plainText_and_size --> setInline_characters
  setParagraph_characters --> commit_snapshot
  setParagraph_characters --> normalizeParagraphs_characters
  setParagraph_plainText_and_size --> setParagraph_characters
  supplementary_unicode_roundtrip --> utf16_pair_decodes
  supplementary_unicode_roundtrip --> utf16_signed_unit
  utf16_pair_decodes --> utf16_high_unit
  validateAnnotation_iff --> checkRange_iff
  validateAnnotation_iff --> checkText_iff
  validateAnnotation_range --> checkRange_rejects
  validatePage_iff --> checkText_iff
  classDef primary fill:#e6f2ff,stroke:#2563a6
  classDef secondary fill:#fff2dc,stroke:#9a650b
```
