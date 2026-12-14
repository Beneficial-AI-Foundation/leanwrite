import Challenge.Definitions.Correctness.FindAndReplace

namespace LeanWrite.Proofs

/-- Find reports only places where the search text really occurs. Every reported position lies inside the document, and the characters starting there are the characters of the search text, one for one. Unless Match Case is on, two characters count as the same when their lower-case forms are the same. The reported positions are in increasing order and never overlap: each occurrence ends before the next one begins. So searching for "aa" in "aaa" can report one occurrence, not two overlapping ones. An empty search text is refused. That Find misses no occurrence is the separate specification `find_misses_no_occurrence`. -/
theorem find_reports_only_real_occurrences : Spec.find_reports_only_real_occurrences := sorry

/-- Find with Whole Words or wildcards reports only real matches. Every reported match is a stretch of the document that is not empty and lies inside the document; the search pattern, matched from where the stretch starts, ends exactly where the stretch ends; and when Whole Words is on, there is no letter, digit or underscore directly before or after it. In a wildcard search a question mark stands for any one character and an asterisk for any run of characters, neither crossing a line break; a backslash makes the next character stand for itself. This says nothing about whether every possible match is reported. -/
theorem pattern_search_reports_only_real_matches : Spec.pattern_search_reports_only_real_matches := sorry

/-- Find misses no occurrence. Every place where the search text occurs in the document is either reported, or overlaps a reported occurrence that starts earlier. The second case is unavoidable because reported occurrences never overlap: searching for "aa" in "aaa" reports position 0, and the occurrence at position 1 overlaps it. Unless Match Case is on, two characters count as the same when their lower-case forms are the same. Together with `find_reports_only_real_occurrences` this fixes the result exactly: scanning from the start, each occurrence that does not overlap the previous reported one is reported. -/
theorem find_misses_no_occurrence : Spec.find_misses_no_occurrence := sorry

/-- Replace All replaces exactly the occurrences Find reports, and reports how many there were. The text afterwards is the original text in which each reported occurrence, taken from the last to the first, has been removed and the replacement text put in its place; all other characters are unchanged and in the same order. Line endings in the search text and the replacement are first converted to plain newlines. If nothing is found, the document is unchanged and the count is 0. Not stated here: the formatting of the inserted text, and what happens to comments, bookmarks and tracked changes. -/
theorem replace_all_replaces_every_reported_occurrence : Spec.replace_all_replaces_every_reported_occurrence := sorry

end LeanWrite.Proofs
