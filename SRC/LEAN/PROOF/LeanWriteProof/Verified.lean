import LeanWriteSpec
import Init.Data.Array.Lemmas
import Init.Data.String.Lemmas
import Init.Data.Char.Lemmas

/-!
Universal properties of the production LeanWrite definitions. This module is
not imported by the application. No replacement implementation is used.
Run `make test-proofs` to rebuild dependencies, check these proofs, and audit
every public theorem's axioms. Native UI, filesystems, and C are out of scope.
-/
namespace LeanWrite.Proofs
open LeanWrite.Spec (dispatchReply)

@[simp] private theorem except_pure {α : Type} (a : α) :
    (pure a : Except String α) = .ok a := rfl
@[simp] private theorem except_throw {α : Type} (e : String) :
    (throw e : Except String α) = .error e := rfl
@[simp] private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl
@[simp] private theorem except_bind_error {α β : Type} (e : String) (f : α → Except String β) :
    (Except.error e >>= f) = .error e := rfl
@[simp] private theorem except_map_ok {α β : Type} (a : α) (f : α → β) :
    f <$> (Except.ok a : Except String α) = .ok (f a) := rfl
@[simp] private theorem except_map_error {α β : Type} (e : String) (f : α → β) :
    f <$> (Except.error e : Except String α) = .error e := rfl


theorem checkRange_iff : Spec.checkRange_iff := by
  unfold Spec.checkRange_iff
  intro d a b
  unfold checkRange; split <;> simp_all

theorem checkRange_rejects : Spec.checkRange_rejects := by
  unfold Spec.checkRange_rejects
  intro d a b h
  have hn : ¬ (a ≤ b && b ≤ d.size) = true := by simpa using h
  simp [checkRange, hn]

theorem select_spec : Spec.select_spec := by
  unfold Spec.select_spec
  intro e next a b h
  unfold Editor.select checkRange at h
  split at h <;> simp_all
  cases h
  simp_all

theorem select_caret_typing : Spec.select_caret_typing := by
  intro e next a h
  unfold Editor.select checkRange at h
  split at h <;> simp_all
  obtain ⟨ha, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hEmpty
    simp [hEmpty]
  · intro hStart hNonempty
    subst a
    simp [hNonempty]
  · intro hPos
    have hPrev : a - 1 < e.now.doc.size := by omega
    exact ⟨hPrev, by simp [hPos, hPrev]⟩

theorem select_indices_safe : Spec.select_indices_safe := by
  unfold Spec.select_indices_safe
  intro e a b h
  have := (checkRange_iff _ _ _).mp h
  omega

theorem undo_empty : Spec.undo_empty := by
  unfold Spec.undo_empty
  intro e h
  simp [Editor.undo, h]

theorem redo_empty : Spec.redo_empty := by
  unfold Spec.redo_empty
  intro e h
  simp [Editor.redo, h]

-- These two results restore the entire Editor, stronger than just its snapshot.
theorem undo_redo : Spec.undo_redo := by
  unfold Spec.undo_redo
  intro e s rest h
  cases e; simp_all [Editor.undo, Editor.redo]

theorem redo_undo : Spec.redo_undo := by
  unfold Spec.redo_undo
  intro e s rest h
  cases e; simp_all [Editor.undo, Editor.redo]

theorem commit_snapshot : Spec.commit_snapshot := by
  unfold Spec.commit_snapshot
  intro e s
  unfold Editor.commit; split <;> rfl

-- Expose the equality shape for the simplifier while the public proof is typed
-- directly by its named specification. This helper belongs only in PROOF.
private theorem commit_snapshot_eq (e : Editor) (s : Snapshot) :
    (e.commit s).now = s := commit_snapshot e s

theorem commit_preserves_saved : Spec.commit_preserves_saved := by
  unfold Spec.commit_preserves_saved
  intro e s
  unfold Editor.commit; split <;> exact ⟨rfl, rfl, rfl⟩

theorem changed_commit_history : Spec.changed_commit_history := by
  unfold Spec.changed_commit_history
  intro e s h
  simp [Editor.commit, h]; omega

theorem unchanged_commit_history : Spec.unchanged_commit_history := by
  unfold Spec.unchanged_commit_history
  intro e s h
  simp [Editor.commit, h]

theorem commit_history_bound : Spec.commit_history_bound := by
  unfold Spec.commit_history_bound
  intro e s h
  unfold Editor.commit; split <;> simp_all; omega

theorem changed_commit_undo : Spec.changed_commit_undo := by
  unfold Spec.changed_commit_undo
  intro e s h
  simp [Editor.commit, Editor.undo, h]

theorem undo_preserves_saved : Spec.undo_preserves_saved := by
  unfold Spec.undo_preserves_saved
  intro e
  unfold Editor.undo; split <;> exact ⟨rfl, rfl, rfl⟩

theorem redo_preserves_saved : Spec.redo_preserves_saved := by
  unfold Spec.redo_preserves_saved
  intro e
  unfold Editor.redo; split <;> exact ⟨rfl, rfl, rfl⟩

theorem moveBoundary_before : Spec.moveBoundary_before := by
  unfold Spec.moveBoundary_before
  intro p a b n h
  simp [moveBoundary, h]

theorem moveBoundary_after : Spec.moveBoundary_after := by
  unfold Spec.moveBoundary_after
  intro p a b n ha hp
  simp [moveBoundary, show ¬ p < a by omega, hp]

theorem moveBoundary_inside : Spec.moveBoundary_inside := by
  unfold Spec.moveBoundary_inside
  intro p a b n ha hb
  simp [moveBoundary, show ¬ p < a by omega, show ¬ b ≤ p by omega]

theorem moveBoundary_bounded : Spec.moveBoundary_bounded := by
  unfold Spec.moveBoundary_bounded
  intro p a b n size hab hb hp
  unfold moveBoundary; split <;> (try split) <;> omega

theorem moveBoundary_monotone : Spec.moveBoundary_monotone := by
  unfold Spec.moveBoundary_monotone
  intro p q a b n hpq
  unfold moveBoundary; split <;> split <;> (try split) <;> (try split) <;> omega

theorem moveBoundary_empty_edit : Spec.moveBoundary_empty_edit := by
  unfold Spec.moveBoundary_empty_edit
  intro p a
  unfold moveBoundary; split <;> (try split) <;> omega

theorem textDocument_size : Spec.textDocument_size := by
  unfold Spec.textDocument_size
  intro s style
  simp [textDocument, String.length]

theorem textDocument_plainText : Spec.textDocument_plainText := by
  unfold Spec.textDocument_plainText
  intro s style
  simp [plainText, textDocument, List.map_map, Function.comp_def]

theorem plainText_length : Spec.plainText_length := by
  unfold Spec.plainText_length
  intro d
  simp [plainText]

theorem restyle_characters : Spec.restyle_characters := by
  unfold Spec.restyle_characters
  intro d f
  simp [plainText, List.map_map, Function.comp_def]

theorem copyParagraph_copies_settings : Spec.copyParagraph_copies_settings := by
  intro target source
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem copyParagraph_preserves_inline : Spec.copyParagraph_preserves_inline := by
  unfold Spec.copyParagraph_preserves_inline
  intro target source
  simp [copyParagraph]

theorem copyParagraph_idempotent : Spec.copyParagraph_idempotent := by
  unfold Spec.copyParagraph_idempotent
  intro target source
  exact rfl

theorem setStyle_updates_only_flag : Spec.setStyle_updates_only_flag := by
  intro s value
  exact ⟨rfl, rfl, rfl⟩

theorem setStyle_value : Spec.setStyle_value := by
  unfold Spec.setStyle_value
  intro s kind v
  simp only [styleValue, setStyle]; split <;> (try split) <;> simp_all

theorem setStyle_idempotent : Spec.setStyle_idempotent := by
  unfold Spec.setStyle_idempotent
  intro s kind v
  unfold setStyle; split <;> (try split) <;> simp_all

theorem markSaved_preserves_state : Spec.markSaved_preserves_state := by
  unfold Spec.markSaved_preserves_state
  intro e
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem markSaved_idempotent : Spec.markSaved_idempotent := by
  unfold Spec.markSaved_idempotent
  intro e
  exact rfl

-- The helper is definitionally the body of the production normalization loop.
private def paragraphStep (g : Glyph) (s : Document × Bool × Style) :
    Id (ForInStep (Document × Bool × Style)) :=
  if s.2.1 then
    pure (.yield (s.1.push {g with style := copyParagraph g.style g.style}, g.char == '\n', g.style))
  else
    pure (.yield (s.1.push {g with style := copyParagraph g.style s.2.2}, g.char == '\n', s.2.2))

private theorem normalize_loop_eq (d : Document) :
    normalizeParagraphs d =
    (forIn d (#[], true, ({} : Style)) paragraphStep : Id _).run.1 := rfl

private theorem paragraph_loop_chars (gs : List Glyph) (s : Document × Bool × Style) :
    ((forIn gs s paragraphStep : Id _).run.1.toList.map (·.char)) =
      s.1.toList.map (·.char) ++ gs.map (·.char) := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    rw [List.forIn_cons]
    cases hb : s.2.1 <;>
      simp [paragraphStep, hb, ih, List.append_assoc]

theorem normalizeParagraphs_characters : Spec.normalizeParagraphs_characters := by
  unfold Spec.normalizeParagraphs_characters
  intro d
  rw [normalize_loop_eq, ← Array.forIn_toList]
  simpa using paragraph_loop_chars d.toList (#[], true, {})

theorem normalizeParagraphs_plainText : Spec.normalizeParagraphs_plainText := by
  unfold Spec.normalizeParagraphs_plainText
  intro d
  exact congrArg String.ofList (normalizeParagraphs_characters d)

theorem normalizeParagraphs_size : Spec.normalizeParagraphs_size := by
  unfold Spec.normalizeParagraphs_size
  intro d
  have := congrArg List.length (normalizeParagraphs_characters d)
  simpa using this

deriving instance ReflBEq for Style
deriving instance LawfulBEq for Style
deriving instance ReflBEq for Glyph
deriving instance LawfulBEq for Glyph

-- Json.compress is partial/opaque in the pinned Lean library. Its nonempty
-- output is an explicit hypothesis, not an invented serialization axiom.
theorem markSaved_clears_dirty : Spec.markSaved_clears_dirty := by
  intro e
  refine ⟨rfl, rfl, ?_⟩
  have nonempty : (snapshotExtras e.now).isEmpty = false := by
    simp [snapshotExtras]
  simp [Editor.dirty, Editor.markSaved, nonempty]

theorem markSaved_clean : Spec.markSaved_clean := by
  unfold Spec.markSaved_clean
  intro e h
  simp [Editor.dirty, Editor.markSaved, h]

theorem checkText_iff : Spec.checkText_iff := by
  unfold Spec.checkText_iff
  intro s
  unfold checkText
  split <;> simp_all [and_assoc]


theorem replaceRich_rejects_range : Spec.replaceRich_rejects_range := by
  unfold Spec.replaceRich_rejects_range
  intro e a b added h
  simp [Editor.replaceRich, checkRange_rejects _ _ _ h]

theorem replaceRich_rejects_size : Spec.replaceRich_rejects_size := by
  unfold Spec.replaceRich_rejects_size
  intro e a b added hr hs
  simp [Editor.replaceRich, (checkRange_iff _ _ _).mpr hr, hs]

-- Capture the exact successful replacement result before deriving its bounds.
private theorem replaceRich_result (e next : Editor) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok next) :
    a ≤ b ∧ b ≤ e.now.doc.size ∧ e.now.doc.size - (b-a) + added.size ≤ maxCharacters ∧
    next.now.doc = normalizeParagraphs
      (e.now.doc.extract 0 a ++ added ++ e.now.doc.extract b e.now.doc.size) ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size := by
  unfold Editor.replaceRich at h
  cases hr : checkRange e.now.doc a b with
  | error msg => simp [hr] at h
  | ok u =>
    cases u
    have bounds := (checkRange_iff _ _ _).mp hr
    simp only [hr, except_bind_ok] at h
    split at h
    · simp at h
    · rename_i hs
      simp only [bind, Except.bind] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;>
            simp only [except_pure, Except.ok.injEq] at h <;>
            subst next <;>
            simp [commit_snapshot_eq, bounds.1, bounds.2, Nat.le_of_not_gt hs]

theorem replaceRich_succeeds : Spec.replaceRich_succeeds := by
  intro e a b added ordered inside cap annotations revisions
  have checked := (checkRange_iff e.now.doc a b).mpr ⟨ordered, inside⟩
  have marks : (e.now.tracking && e.now.annotations.any
      (fun m => a < m.last && b > m.first)) = false := by
    rw [Bool.and_eq_false_iff]
    cases h : e.now.tracking
    · exact Or.inl rfl
    · right
      rw [Array.any_eq_false']
      intro m hm
      have allowed := annotations h m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  have changes : (e.now.revisions.any (fun r =>
      (a < r.last && b > r.first) || (a == b && r.first < a && a < r.last) ||
        (r.first == r.last && a ≤ r.first && r.first ≤ b))) = false := by
    rw [Array.any_eq_false']
    intro r hr
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc, or_assoc] using
      revisions r hr
  simp [Editor.replaceRich, checked, Nat.not_lt_of_ge cap, marks, changes]
  split <;> exact ⟨_, rfl⟩

theorem replaceRich_size_and_caret : Spec.replaceRich_size_and_caret := by
  unfold Spec.replaceRich_size_and_caret
  intro e next a b added h
  obtain ⟨hab, hb, cap, hd, hf, hl⟩ := replaceRich_result e next a b added h
  have hn : next.now.doc.size = e.now.doc.size - (b-a) + added.size := by
    rw [hd, normalizeParagraphs_size]
    simp only [Array.size_append, Array.size_extract]
    omega
  exact ⟨hn, hf, hl, by omega, by omega, by omega⟩

-- Exact character sequence; normalization may change styles outside the edit.
theorem replaceRich_characters : Spec.replaceRich_characters := by
  unfold Spec.replaceRich_characters
  intro e next a b added h
  obtain ⟨_, _, _, hd, _, _⟩ := replaceRich_result e next a b added h
  rw [hd, normalizeParagraphs_characters]
  simp [List.map_append]
  exact List.take_of_length_le (by simp)

theorem handle_replace_result : Spec.handle_replace_result := by
  intro e next request a b input op first last text ordinary validText
  dsimp only
  intro rich validated
  obtain ⟨ordered, inside, _, _, cursorFirst, cursorLast⟩ := replaceRich_result e next a b _ rich
  have checked := (checkRange_iff e.now.doc a b).mpr ⟨ordered, inside⟩
  have noList : (normalizeNewlines input == "\n" && a == b &&
      (a == e.now.doc.size || e.now.doc[a]!.char == '\n')) = false := by
    rcases ordinary with separated | different
    · simp [separated]
    · simp [different]
  have replacement : e.replace a b input = .ok next := by
    simp only [Editor.replace, checked, except_bind_ok, validText, noList,
      Bool.false_eq_true, ite_false]
    exact rich
  refine ⟨?_, cursorFirst, cursorLast, replaceRich_characters e next a b _ rich⟩
  simp only [handle, op, first, last, text, except_bind_ok, replacement, validated, except_pure]

theorem main_uses_dispatch : Spec.main_uses_dispatch := by
  unfold Spec.main_uses_dispatch
  exact rfl

theorem rejected_command_preserves_state : Spec.rejected_command_preserves_state := by
  unfold Spec.rejected_command_preserves_state
  intro α e result message k h
  subst result; rfl

theorem accepted_command_uses_next : Spec.accepted_command_uses_next := by
  unfold Spec.accepted_command_uses_next
  intro α e next reply k
  exact rfl

-- Formatting is permitted only after range checking; no ASCII restriction.
theorem format_characters : Spec.format_characters := by
  unfold Spec.format_characters
  intro e next kind h
  unfold Editor.format at h
  split at h
  · simp only [except_pure] at h
    cases hr : checkRange e.now.doc e.now.first e.now.last with
    | error msg => simp [hr] at h
    | ok u =>
      cases u
      have bounds := (checkRange_iff _ _ _).mp hr
      simp only [hr, except_bind_ok] at h
      split at h
      · simp only [Except.ok.injEq] at h
        subst next; rfl
      · simp only [Except.ok.injEq] at h
        subst next
        simp only [commit_snapshot_eq]
        simp [List.map_append, List.map_map, Function.comp_def]
        rw [List.take_of_length_le (show (List.drop e.now.last
          (e.now.doc.toList.map (·.char))).length ≤ e.now.doc.size - e.now.last by simp)]
        rw [← List.append_assoc, ← List.take_add]
        rw [show e.now.first + (e.now.last - e.now.first) = e.now.last by omega]
        exact List.take_append_drop _ _
  · simp at h

theorem format_updates_selected_styles : Spec.format_updates_selected_styles := by
  intro e next kind h
  unfold Editor.format at h
  split at h
  · cases hr : checkRange e.now.doc e.now.first e.now.last with
    | error msg => simp [hr] at h
    | ok u =>
      cases u
      simp only [hr, except_bind_ok, except_pure, beq_iff_eq] at h
      split at h <;> rename_i hs <;> simp only [Except.ok.injEq] at h <;>
        subst next <;> simp [hs, commit_snapshot_eq]
  · simp at h

theorem format_plainText_and_size : Spec.format_plainText_and_size := by
  unfold Spec.format_plainText_and_size
  intro e next kind h
  have hc := format_characters e next kind h
  constructor
  · exact congrArg String.ofList hc
  · have := congrArg List.length hc; simpa using this

private theorem guarded_ok (p : Prop) [Decidable p] (next : Except String Unit)
    (message : String) :
    (if p then next else .error message) = .ok () ↔ p ∧ next = .ok () := by
  by_cases h : p <;> simp [h]

private theorem guarded_ok_fail (p : Prop) [Decidable p] (next : Except String Unit)
    (message : String) :
    (if p then .error message else next) = .ok () ↔ ¬p ∧ next = .ok () := by
  by_cases h : p <;> simp [h]

private theorem checked_ok (first next : Except String Unit) :
    (first >>= fun _ => next) = .ok () ↔ first = .ok () ∧ next = .ok () := by
  cases first with
  | error message => simp
  | ok u => cases u; simp

theorem validatePage_iff : Spec.validatePage_iff := by
  intro p
  unfold validatePage
  simp only [except_throw, except_bind_error, guarded_ok, guarded_ok_fail, checked_ok,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  rw [checkText_iff p.header, checkText_iff p.footer]
  cases p.header.isEmpty <;> cases p.footer.isEmpty <;> cases p.numbers <;> simp <;> grind

theorem validatePage_dimensions : Spec.validatePage_dimensions := by
  unfold Spec.validatePage_dimensions
  intro p h
  unfold validatePage at h
  simp only [bind, Except.bind, except_throw] at h
  repeat first
    | contradiction
    | (split at h <;> try simp only [Except.bind, except_pure, except_throw] at h)
  all_goals simp_all [and_assoc]

private theorem set_style_chars (d : Document) (i : Nat) (st : Style) :
    (d.set! i {d[i]! with style := st}).map (·.char) = d.map (·.char) := by
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds_def, hi, getElem!_pos]
    rw [← Array.getElem_map (fun (g : Glyph) => g.char) (by simpa using hi)]
    exact Array.set_getElem_self _
  · simp [Array.setIfInBounds_def, hi]

private def patchStep (f : Style → Except String Style) (i : Nat) (d : Document) :
    Except String (ForInStep Document) := do
  let style ← f d[i]!.style
  pure (.yield (d.set! i {d[i]! with style}))

private theorem patch_loop_chars (f : Style → Except String Style) (indices : List Nat)
    (d out : Document) (h : forIn indices d (patchStep f) = .ok out) :
    out.map (·.char) = d.map (·.char) := by
  induction indices generalizing d with
  | nil =>
    simp only [List.forIn_nil, except_pure, Except.ok.injEq] at h
    subst out; rfl
  | cons i indices ih =>
    rw [List.forIn_cons] at h
    unfold patchStep at h
    cases hf : f d[i]!.style with
    | error msg => simp [hf] at h
    | ok st =>
      simp only [hf, except_bind_ok, except_pure] at h
      have hx := ih _ h
      exact hx.trans (set_style_chars d i st)

theorem setInline_characters : Spec.setInline_characters := by
  unfold Spec.setInline_characters
  intro e next patch h
  unfold Editor.setInline at h
  cases ht : inlinePatch e.now.typing patch with
  | error msg => simp [ht] at h
  | ok st =>
    simp only [ht, except_bind_ok] at h
    change (do
      let d ← forIn [e.now.first:e.now.last] e.now.doc (patchStep (inlinePatch · patch))
      pure (e.commit {e.now with doc := d, typing := st})) = .ok next at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
    generalize hl : (forIn (List.range' _ _ _) _ (patchStep (inlinePatch · patch)) : Except String Document) = result at h
    cases result with
    | error msg => simp at h
    | ok d =>
      simp only [except_bind_ok, except_pure, Except.ok.injEq] at h
      subst next
      rw [commit_snapshot_eq]
      exact patch_loop_chars _ _ _ _ hl

theorem setInline_plainText_and_size : Spec.setInline_plainText_and_size := by
  unfold Spec.setInline_plainText_and_size
  intro e next patch h
  have hc := setInline_characters e next patch h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

theorem setParagraph_characters : Spec.setParagraph_characters := by
  unfold Spec.setParagraph_characters
  intro e next patch h
  unfold Editor.setParagraph at h
  cases hp : paragraphRange e.now.doc e.now.first e.now.last with
  | mk a b =>
    simp only [hp] at h
    cases ht : paragraphPatch e.now.typing patch with
    | error msg => simp [ht] at h
    | ok st =>
      simp only [ht, except_bind_ok] at h
      change (do
        let d ← forIn [a:b] e.now.doc (patchStep (paragraphPatch · patch))
        pure (e.commit {e.now with doc := normalizeParagraphs d, typing := st})) = .ok next at h
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      generalize hl : (forIn (List.range' _ _ _) _ (patchStep (paragraphPatch · patch)) : Except String Document) = result at h
      cases result with
      | error msg => simp at h
      | ok d =>
        simp only [except_bind_ok, except_pure, Except.ok.injEq] at h
        subst next
        rw [commit_snapshot_eq]
        have hc := patch_loop_chars _ _ _ _ hl
        apply Array.toList_inj.mp
        have hh : d.toList.map (·.char) = e.now.doc.toList.map (·.char) := by
          simpa using congrArg (fun (arr : Array Char) => arr.toList) hc
        simpa using (normalizeParagraphs_characters d).trans hh

theorem setParagraph_plainText_and_size : Spec.setParagraph_plainText_and_size := by
  unfold Spec.setParagraph_plainText_and_size
  intro e next patch h
  have hc := setParagraph_characters e next patch h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

theorem applyNamedStyle_characters : Spec.applyNamedStyle_characters := by
  unfold Spec.applyNamedStyle_characters
  intro e next name h
  unfold Editor.applyNamedStyle at h
  cases hs : e.now.styles.find? (·.name == name) with
  | none => simp [hs] at h
  | some st =>
    simp only [hs] at h
    cases hi : e.setInline st.patch with
    | error msg => simp [hi] at h
    | ok middle =>
      have hc := setInline_characters e middle st.patch hi
      simp only [hi, except_bind_ok] at h
      cases hb : st.paragraph with
      | false =>
        simp only [hb, Bool.false_eq_true, ite_false, except_pure, except_bind_ok] at h
        split at h <;> simp only [Except.ok.injEq] at h <;>
          subst next <;> simpa only [commit_snapshot_eq] using hc
      | true =>
        simp only [hb, ite_true] at h
        cases hp : middle.setParagraph st.patch with
        | error msg => simp [hp] at h
        | ok last =>
          have hpchars := setParagraph_characters middle last st.patch hp
          simp only [hp, except_bind_ok] at h
          split at h <;> simp only [except_pure, Except.ok.injEq] at h <;>
            subst next <;> simpa only [commit_snapshot_eq] using hpchars.trans hc

theorem applyNamedStyle_plainText_and_size : Spec.applyNamedStyle_plainText_and_size := by
  unfold Spec.applyNamedStyle_plainText_and_size
  intro e next name h
  have hc := applyNamedStyle_characters e next name h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

set_option maxHeartbeats 800000 in
theorem validateAnnotation_iff : Spec.validateAnnotation_iff := by
  intro doc m
  have range := checkRange_iff doc m.first m.last
  have text := checkText_iff m.text
  unfold validateAnnotation
  simp only [except_throw, except_bind_error, except_pure, guarded_ok, guarded_ok_fail,
    checked_ok, range, text]
  simp only [List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  grind

theorem validateAnnotation_range : Spec.validateAnnotation_range := by
  unfold Spec.validateAnnotation_range
  intro d m h
  by_cases hr : m.first ≤ m.last ∧ m.last ≤ d.size
  · exact hr
  · simp [validateAnnotation, checkRange_rejects _ _ _ hr] at h

theorem mergeFiles_record_limit : Spec.mergeFiles_record_limit := by
  unfold Spec.mergeFiles_record_limit
  intro s records out h
  by_cases hb : 0 < records.size ∧ records.size ≤ 1000
  · exact hb
  · have bad : (records.size > 0 && records.size ≤ 1000) = false := by simpa using hb
    simp [mergeFiles, bad] at h

theorem mergeRecord_requires_resolved_tracking : Spec.mergeRecord_requires_resolved_tracking := by
  unfold Spec.mergeRecord_requires_resolved_tracking
  intro s out record h
  by_cases hb : s.revisions.isEmpty = true ∧ s.tracking = false
  · exact hb
  · have bad : (s.revisions.isEmpty && !s.tracking) = false := by simpa using hb
    simp [mergeRecord, bad] at h

theorem moveAnnotations_empty_edit : Spec.moveAnnotations_empty_edit := by
  intro marks a ordered
  unfold moveAnnotations
  rw [← Array.toList_inj, Array.toList_filterMap]
  have valid : ∀ m ∈ marks.toList, m.first ≤ m.last :=
    fun m hm => ordered m (by simpa using hm)
  clear ordered
  generalize marks.toList = entries at valid ⊢
  induction entries with
  | nil => rfl
  | cons m rest ih =>
    have first := moveBoundary_empty_edit m.first a
    have last := moveBoundary_empty_edit m.last a
    have here := valid m (by simp)
    have tail := ih (fun x hx => valid x (by simp [hx]))
    simp only [List.filterMap_cons]
    rw [tail]
    simp [first, last, Nat.max_eq_right here]

theorem moveAnnotations_survivors : Spec.moveAnnotations_survivors := by
  intro marks a b n out
  simp only [moveAnnotations, Array.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc]
  apply exists_congr
  intro m
  have sameGuard (m : Annotation) :
      (a < b ∧ a ≤ m.first ∧
        (if m.first = m.last then decide (m.first < b) else decide (m.last ≤ b)) = true) ↔
      (a < b ∧ a ≤ m.first ∧
        ((m.first = m.last ∧ m.first < b) ∨ (m.first ≠ m.last ∧ m.last ≤ b))) := by
    by_cases point : m.first = m.last <;> simp [point]
  simp only [sameGuard]
  by_cases deleted : a < b ∧ a ≤ m.first ∧
      ((m.first = m.last ∧ m.first < b) ∨ (m.first ≠ m.last ∧ m.last ≤ b))
  · simp [deleted]
  · simp only [deleted, ite_false, Option.some.injEq, not_false_eq_true, true_and]
    exact and_congr_right (fun _ => eq_comm)

theorem moveAnnotations_count : Spec.moveAnnotations_count := by
  unfold Spec.moveAnnotations_count
  intro marks a b n
  exact Array.size_filterMap_le

theorem moveAnnotations_preserves_identity : Spec.moveAnnotations_preserves_identity := by
  unfold Spec.moveAnnotations_preserves_identity
  intro marks a b n out h
  simp only [moveAnnotations, Array.mem_filterMap] at h
  obtain ⟨m, hm, heq⟩ := h
  by_cases hd : (a < b && a ≤ m.first &&
      (if m.first == m.last then m.first < b else m.last ≤ b)) = true
  · simp only [ite_eq_left hd] at heq; contradiction
  · simp only [ite_eq_right hd, Option.some.injEq] at heq
    subst out
    exact ⟨m, hm, rfl, rfl, rfl, rfl, rfl⟩

theorem moveAnnotations_bounds : Spec.moveAnnotations_bounds := by
  unfold Spec.moveAnnotations_bounds
  intro marks a b n size hab hb valid out h
  simp only [moveAnnotations, Array.mem_filterMap] at h
  obtain ⟨m, hm, heq⟩ := h
  have hv := valid m hm
  have hfirst := moveBoundary_bounded m.first a b n size hab hb (by omega)
  have hlast := moveBoundary_bounded m.last a b n size hab hb hv.2
  by_cases hd : (a < b && a ≤ m.first &&
      (if m.first == m.last then m.first < b else m.last ≤ b)) = true
  · simp only [ite_eq_left hd] at heq; contradiction
  · simp only [ite_eq_right hd, Option.some.injEq] at heq
    subst out
    simp only
    split <;> split <;> simp_all [moveBoundary] <;> omega

theorem undo_history_total : Spec.undo_history_total := by
  unfold Spec.undo_history_total
  intro e
  unfold Editor.undo
  split <;> simp_all <;> omega

theorem redo_history_total : Spec.redo_history_total := by
  unfold Spec.redo_history_total
  intro e
  unfold Editor.redo
  split <;> simp_all <;> omega

theorem commit_total_history_bound : Spec.commit_total_history_bound := by
  unfold Spec.commit_total_history_bound
  intro e s h
  unfold Editor.commit
  split <;> simp_all <;> omega

/-! Stronger-guarantee investigation: explicit limits and Unicode codec results. -/
set_option maxHeartbeats 600000 in
theorem nativeFile_roundtrip_unstructured : Spec.nativeFile_roundtrip_unstructured := by
  intro doc hRtf hSize
  have hf : (nativeFile {doc}).getObjValAs? String "format" = .ok "LeanWrite" := rfl
  have hv : (nativeFile {doc}).getObjValAs? Nat "version" = .ok 1 := rfl
  have hr : (nativeFile {doc}).getObjValAs? String "rtf" = .ok (Rtf.write doc) := rfl
  have hp : (nativeFile {doc}).getObjValAs? PageSettings "page" = .ok {} := rfl
  have ha : (nativeFile {doc}).getObjValAs? (Array Annotation) "annotations" = .ok #[] := by
    have h : (nativeFile {doc}).getObjVal? "annotations" = .ok (.arr #[]) := by
      simp only [nativeFile, Lean.toJson, Lean.Array.toJson, Array.map_empty]
      rfl
    simp only [Lean.Json.getObjValAs?, Lean.Json.getObjValD, h, Except.toOption, Option.getD]
    change (#[] : Array Lean.Json).mapM (Lean.fromJson? (α := Annotation)) = .ok #[]
    simp
  have hs : (nativeFile {doc}).getObjValAs? (Array NamedStyle) "styles" = .ok #[] := by
    have h : (nativeFile {doc}).getObjVal? "styles" = .ok (.arr #[]) := by
      simp only [nativeFile, Lean.toJson, Lean.Array.toJson, Array.map_empty]
      rfl
    simp only [Lean.Json.getObjValAs?, Lean.Json.getObjValD, h, Except.toOption, Option.getD]
    change (#[] : Array Lean.Json).mapM (Lean.fromJson? (α := NamedStyle)) = .ok #[]
    simp
  have ht : (nativeFile {doc}).getObjValAs? Bool "tracking" = .ok false := rfl
  have hn : (nativeFile {doc}).getObjValAs? Nat "nextId" = .ok 1 := rfl
  have he : (nativeFile {doc}).getObjVal? "revisions" = .ok (.arr #[]) := by
    simp only [nativeFile, Lean.toJson, Lean.Array.toJson, Array.map_empty]
    rfl
  have hPage : validatePage {} = .ok () := rfl
  simp [readNative, hf, hv, hr, hp, ha, hs, ht, hn, he, hPage, hRtf,
    Nat.not_lt_of_ge hSize, bind, Except.bind, Lean.Json.getArr?]

-- Any two choices of the current selection encode identically.
theorem nativeFile_omits_selection : Spec.nativeFile_omits_selection := by
  unfold Spec.nativeFile_omits_selection
  intro s a b
  exact rfl
-- The same applies to the style to use for the next typed character.
theorem nativeFile_omits_typing : Spec.nativeFile_omits_typing := by
  unfold Spec.nativeFile_omits_typing
  intro s st
  exact rfl

-- Even valid selections on a one-character document cannot both be recovered.
theorem no_full_snapshot_decoder : Spec.no_full_snapshot_decoder := by
  unfold Spec.no_full_snapshot_decoder
  rintro ⟨decode, h⟩
  let left : Snapshot := {doc := #[⟨'x', {}⟩], first := 0, last := 0}
  let right : Snapshot := {doc := #[⟨'x', {}⟩], first := 1, last := 1}
  have hl := h left (by decide)
  have hr := h right (by decide)
  have same : nativeFile left = nativeFile right := rfl
  rw [same, hr] at hl
  have eq : right = left := Except.ok.inj hl
  have impossible := congrArg Snapshot.first eq
  change 1 = 0 at impossible
  contradiction


theorem utf16_high_unit : Spec.utf16_high_unit := by
  unfold Spec.utf16_high_unit
  intro hi hlo hhi
  simp [Rtf.unicode, show ¬ ((hi : Int) < -32768 ∨ (hi : Int) > 65535) by omega,
    show ¬ (hi : Int) < 0 by omega, hlo, hhi]

theorem utf16_signed_unit : Spec.utf16_signed_unit := by
  unfold Spec.utf16_signed_unit
  intro p n hlo hhi
  unfold Rtf.unicode
  simp [show ¬ ((n : Int) - 65536 < -32768 ∨ (n : Int) - 65536 > 65535) by omega,
    show ¬ ((n : Int) < -32768 ∨ (n : Int) > 65535) by omega,
    show (n : Int) - 65536 < 0 by omega, show ¬ (n : Int) < 0 by omega]


theorem utf16_pair_decodes : Spec.utf16_pair_decodes := by
  unfold Spec.utf16_pair_decodes
  intro hi lo hh hl c hc large
  rw [utf16_high_unit hi hh.1 hh.2]
  simp only [except_bind_ok]
  have hn : c ≠ '\n' := by
    intro heq
    have hc10 : c.toNat = 10 := by rw [heq]; rfl
    omega
  simp [Rtf.unicode, show ¬ ((lo : Int) < -32768 ∨ (lo : Int) > 65535) by omega,
    show ¬ (lo : Int) < 0 by omega, show ¬ lo ≤ 0xdbff by omega, hl.1, hl.2,
    hc, Rtf.emit, Rtf.fontName, maxCharacters, show ¬ c.toNat < 32 by omega, hn]

theorem supplementary_unicode_roundtrip : Spec.supplementary_unicode_roundtrip := by
  unfold Spec.supplementary_unicode_roundtrip
  intro c h
  have bound : c.toNat ≤ 1114111 := by
    have hv := c.valid
    change c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) at hv
    omega
  have hh : 0xd800 ≤ 0xd800 + (c.toNat - 65536) / 1024 ∧
      0xd800 + (c.toNat - 65536) / 1024 ≤ 0xdbff := by omega
  have hl : 0xdc00 ≤ 0xdc00 + (c.toNat - 65536) % 1024 ∧
      0xdc00 + (c.toNat - 65536) % 1024 ≤ 0xdfff := by omega
  simp only [utf16_signed_unit _ _ (by omega : 32768 ≤ 0xd800 + (c.toNat - 65536) / 1024)
      (by omega : 0xd800 + (c.toNat - 65536) / 1024 ≤ 65535),
    utf16_signed_unit _ _ (by omega : 32768 ≤ 0xdc00 + (c.toNat - 65536) % 1024)
      (by omega : 0xdc00 + (c.toNat - 65536) % 1024 ≤ 65535)]
  exact utf16_pair_decodes _ _ hh hl c (by omega) h

theorem escape_supplementary : Spec.escape_supplementary := by
  unfold Spec.escape_supplementary
  intro c h
  have neSmall (d : Char) (hd : d.toNat < 65536) : c ≠ d := by
    intro heq; have heqn := congrArg Char.toNat heq; omega
  simp [Rtf.escape, neSmall '\n' (by decide), neSmall '\t' (by decide),
    neSmall '\\' (by decide), neSmall '{' (by decide), neSmall '}' (by decide),
    show ¬ c.toNat < 127 by omega, show ¬ c.toNat ≤ 65535 by omega]

-- Logical success and index safety for this operation, not whole-app safety.
theorem select_succeeds_iff : Spec.select_succeeds_iff := by
  unfold Spec.select_succeeds_iff
  intro e a b
  unfold Editor.select checkRange
  split <;> simp_all

end LeanWrite.Proofs
