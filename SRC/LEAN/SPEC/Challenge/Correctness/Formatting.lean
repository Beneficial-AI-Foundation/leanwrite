import Challenge.Definitions.Correctness.Formatting

namespace LeanWrite.Proofs

/-- List commands never change the text. A successful list command (make the selected paragraphs bulleted or numbered items, move them a level deeper or shallower, or make them ordinary paragraphs again) leaves every character of the document and the character count exactly as they were. The selection, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged too. Bullets and numbers are not characters of the document: `listMarkers` works them out from each paragraph's list setting whenever the document is shown, so renumbering a list cannot alter the text. This statement does not say which paragraphs get which bullet or number. -/
theorem list_commands_never_change_the_text : Spec.list_commands_never_change_the_text := sorry

/-- Successfully applying a saved set of formatting choices by name leaves the text and its character count unchanged. -/
theorem applyNamedStyle_plainText_and_size : Spec.applyNamedStyle_plainText_and_size := sorry

/-- Character formatting touches only the selection. A successful character formatting command (font, size, colour, bold, italic, underline given as a set of values) leaves every character before the selection and after it exactly as it was, formatting included. Inside the selection it never changes a character, and never changes alignment, indents or spacing. The selection itself, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged. What happens inside the selection is the separate specification `character_formatting_changes_only_named_properties`. Paragraph formatting is covered by `paragraph_formatting_touches_only_the_selected_paragraphs`, and the Bold, Italic and Underline commands by `bold_italic_underline_touch_only_the_selection`. -/
theorem character_formatting_touches_only_the_selection : Spec.character_formatting_touches_only_the_selection := sorry

/-- Character formatting changes only the properties it names. After a successful character formatting command, each character in the selection is the same character, and its new formatting is exactly what the patch gives for its old formatting (`inlinePatch`). In particular a property the command does not mention keeps its value: bold, italic, underline and size are unchanged when not named. A font that is not named is unchanged except that spaces at its ends are removed, and a colour that is not named is unchanged except that it is written in lower case. Not stated here: the colour space, which follows the colour. -/
theorem character_formatting_changes_only_named_properties : Spec.character_formatting_changes_only_named_properties := sorry

/-- Bold, Italic and Underline touch only the selection. With a selection, the command leaves every character before and after it exactly as it was, formatting included. Each character in the selection stays the same character and keeps all its formatting except the one property, which is set to the same value for the whole selection: off if every selected character had it, otherwise on. With no selection the document is unchanged; only the formatting for the next typed text changes. -/
theorem bold_italic_underline_touch_only_the_selection : Spec.bold_italic_underline_touch_only_the_selection := sorry

/-- Paragraph formatting touches only the selected paragraphs. A successful paragraph formatting command (alignment, indents, spacing) works on whole paragraphs: from the start of the paragraph in which the selection begins to the end of the paragraph in which it ends (`paragraphRange`). Every character before that range and after it is exactly as it was, formatting included. Everywhere in the document, each character is the same character with the same bold, italic, underline, font, size and colour. The selection, attached items, tracked changes, page settings, named styles and the Track Changes switch are unchanged. Hypothesis: in the document before the command, all characters of a paragraph have the same paragraph settings; the engine keeps this true of every document it holds. What happens inside the range is the separate specification `paragraph_formatting_sets_the_named_settings`. -/
theorem paragraph_formatting_touches_only_the_selected_paragraphs : Spec.paragraph_formatting_touches_only_the_selected_paragraphs := sorry

/-- Paragraph formatting sets exactly the settings it names. After a successful paragraph formatting command, the first character of every paragraph in the affected range (`paragraphRange`) has exactly the formatting the patch gives for its old formatting (`paragraphPatch`). In particular a setting the command does not mention keeps its value there: alignment, left indent, first-line indent, right indent, space before and space after. The other characters of each paragraph have the same paragraph settings as its first character, because the engine keeps that true of every document it holds. Not stated here: line spacing, where the value 0 is replaced by the default. -/
theorem paragraph_formatting_sets_the_named_settings : Spec.paragraph_formatting_sets_the_named_settings := sorry

/-- The target receives all nine paragraph settings, including the list setting from the source style. -/
theorem copyParagraph_copies_settings : Spec.copyParagraph_copies_settings := sorry

/-- Setting bold, italic, underline or strike changes only the requested flag. -/
theorem setStyle_updates_only_flag : Spec.setStyle_updates_only_flag := sorry

/-- Successful bold, italic, underline and strike commands update the typing style and the selected glyphs, preserving all glyphs outside the selection. -/
theorem format_updates_selected_styles : Spec.format_updates_selected_styles := sorry

end LeanWrite.Proofs
