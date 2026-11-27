import Main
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


theorem checkRange_iff (d : Document) (a b : Nat) :
    checkRange d a b = .ok () ↔ a ≤ b ∧ b ≤ d.size := by
  unfold checkRange; split <;> simp_all

theorem checkRange_rejects (d : Document) (a b : Nat)
    (h : ¬ (a ≤ b ∧ b ≤ d.size)) :
    checkRange d a b = .error "Selection is outside the document." := by
  have hn : ¬ (a ≤ b && b ≤ d.size) = true := by simpa using h
  simp [checkRange, hn]

theorem select_spec (e next : Editor) (a b : Nat)
    (h : e.select a b = .ok next) :
    a ≤ b ∧ b ≤ e.now.doc.size ∧ next.now.first = a ∧ next.now.last = b ∧
    next.now.doc = e.now.doc ∧ next.now.annotations = e.now.annotations ∧
    next.now.revisions = e.now.revisions ∧ next.now.page = e.now.page ∧
    next.now.styles = e.now.styles ∧ next.now.tracking = e.now.tracking ∧
    next.now.nextId = e.now.nextId ∧ next.past = e.past ∧ next.future = e.future ∧
    next.saved = e.saved ∧ next.savedExtras = e.savedExtras ∧
    next.fontCatalog = e.fontCatalog := by
  unfold Editor.select checkRange at h
  split at h <;> simp_all
  cases h
  simp_all

theorem select_indices_safe (e : Editor) (a b : Nat)
    (h : checkRange e.now.doc a b = .ok ()) :
    (a < e.now.doc.size ∨ (a > 0 ∧ a - 1 < e.now.doc.size) ∨ a = 0) := by
  have := (checkRange_iff _ _ _).mp h
  omega

theorem undo_empty (e : Editor) (h : e.past = []) : e.undo = e := by
  simp [Editor.undo, h]

theorem redo_empty (e : Editor) (h : e.future = []) : e.redo = e := by
  simp [Editor.redo, h]

-- These two results restore the entire Editor, stronger than just its snapshot.
theorem undo_redo (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (h : e.past = s :: rest) : e.undo.redo = e := by
  cases e; simp_all [Editor.undo, Editor.redo]

theorem redo_undo (e : Editor) (s : Snapshot) (rest : List Snapshot)
    (h : e.future = s :: rest) : e.redo.undo = e := by
  cases e; simp_all [Editor.undo, Editor.redo]

theorem commit_snapshot (e : Editor) (s : Snapshot) : (e.commit s).now = s := by
  unfold Editor.commit; split <;> rfl

theorem commit_preserves_saved (e : Editor) (s : Snapshot) :
    (e.commit s).saved = e.saved ∧ (e.commit s).savedExtras = e.savedExtras ∧
    (e.commit s).fontCatalog = e.fontCatalog := by
  unfold Editor.commit; split <;> exact ⟨rfl, rfl, rfl⟩

theorem changed_commit_history (e : Editor) (s : Snapshot)
    (h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false) :
    (e.commit s).future = [] ∧ (e.commit s).past = (e.now :: e.past).take 100 ∧
    (e.commit s).past.length ≤ 100 := by
  simp [Editor.commit, h]; omega

theorem unchanged_commit_history (e : Editor) (s : Snapshot)
    (h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = true) :
    (e.commit s).past = e.past ∧ (e.commit s).future = e.future := by
  simp [Editor.commit, h]

theorem commit_history_bound (e : Editor) (s : Snapshot) (h : e.past.length ≤ 100) :
    (e.commit s).past.length ≤ 100 := by
  unfold Editor.commit; split <;> simp_all; omega

theorem changed_commit_undo (e : Editor) (s : Snapshot)
    (h : (s.doc == e.now.doc && snapshotExtras s == snapshotExtras e.now) = false) :
    (e.commit s).undo.now = e.now := by
  simp [Editor.commit, Editor.undo, h]

theorem undo_preserves_saved (e : Editor) :
    e.undo.saved = e.saved ∧ e.undo.savedExtras = e.savedExtras ∧
    e.undo.fontCatalog = e.fontCatalog := by
  unfold Editor.undo; split <;> exact ⟨rfl, rfl, rfl⟩

theorem redo_preserves_saved (e : Editor) :
    e.redo.saved = e.saved ∧ e.redo.savedExtras = e.savedExtras ∧
    e.redo.fontCatalog = e.fontCatalog := by
  unfold Editor.redo; split <;> exact ⟨rfl, rfl, rfl⟩

theorem moveBoundary_before (p a b n : Nat) (h : p < a) :
    moveBoundary p a b n = p := by simp [moveBoundary, h]

theorem moveBoundary_after (p a b n : Nat) (ha : a ≤ b) (hp : b ≤ p) :
    moveBoundary p a b n = a + n + (p - b) := by
  simp [moveBoundary, show ¬ p < a by omega, hp]

theorem moveBoundary_inside (p a b n : Nat) (ha : a ≤ p) (hb : p < b) :
    moveBoundary p a b n = a := by simp [moveBoundary, show ¬ p < a by omega, show ¬ b ≤ p by omega]

theorem moveBoundary_bounded (p a b n size : Nat)
    (hab : a ≤ b) (hb : b ≤ size) (hp : p ≤ size) :
    moveBoundary p a b n ≤ size - (b - a) + n := by
  unfold moveBoundary; split <;> (try split) <;> omega

theorem moveBoundary_monotone (p q a b n : Nat) (hpq : p ≤ q) :
    moveBoundary p a b n ≤ moveBoundary q a b n := by
  unfold moveBoundary; split <;> split <;> (try split) <;> (try split) <;> omega

theorem moveBoundary_empty_edit (p a : Nat) : moveBoundary p a a 0 = p := by
  unfold moveBoundary; split <;> (try split) <;> omega

theorem textDocument_size (s : String) (style : Style) :
    (textDocument s style).size = s.length := by simp [textDocument, String.length]

theorem textDocument_plainText (s : String) (style : Style) :
    plainText (textDocument s style) = s := by
  simp [plainText, textDocument, List.map_map, Function.comp_def]

theorem plainText_length (d : Document) : (plainText d).length = d.size := by
  simp [plainText]

theorem restyle_characters (d : Document) (f : Style → Style) :
    plainText (d.map fun g => { g with style := f g.style }) = plainText d ∧
    (d.map fun g => { g with style := f g.style }).size = d.size := by
  simp [plainText, List.map_map, Function.comp_def]

theorem copyParagraph_preserves_inline (target source : Style) :
    let result := copyParagraph target source
    result.bold = target.bold ∧ result.italic = target.italic ∧
    result.underline = target.underline ∧ result.font = target.font ∧
    result.size = target.size ∧ result.color = target.color ∧
    result.colorSpace = target.colorSpace := by simp [copyParagraph]

theorem copyParagraph_idempotent (target source : Style) :
    copyParagraph (copyParagraph target source) source = copyParagraph target source := rfl

theorem setStyle_value (s : Style) (kind : String) (v : Bool) :
    styleValue (setStyle s kind v) kind = v := by
  simp only [styleValue, setStyle]; split <;> (try split) <;> simp_all

theorem setStyle_idempotent (s : Style) (kind : String) (v : Bool) :
    setStyle (setStyle s kind v) kind v = setStyle s kind v := by
  unfold setStyle; split <;> (try split) <;> simp_all

theorem markSaved_preserves_state (e : Editor) :
    e.markSaved.now = e.now ∧ e.markSaved.past = e.past ∧
    e.markSaved.future = e.future ∧ e.markSaved.fontCatalog = e.fontCatalog := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem markSaved_idempotent (e : Editor) : e.markSaved.markSaved = e.markSaved := rfl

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

theorem normalizeParagraphs_characters (d : Document) :
    (normalizeParagraphs d).toList.map (·.char) = d.toList.map (·.char) := by
  rw [normalize_loop_eq, ← Array.forIn_toList]
  simpa using paragraph_loop_chars d.toList (#[], true, {})

theorem normalizeParagraphs_plainText (d : Document) :
    plainText (normalizeParagraphs d) = plainText d := by
  simp only [plainText, normalizeParagraphs_characters]

theorem normalizeParagraphs_size (d : Document) :
    (normalizeParagraphs d).size = d.size := by
  have := congrArg List.length (normalizeParagraphs_characters d)
  simpa using this

deriving instance ReflBEq for Style
deriving instance LawfulBEq for Style
deriving instance ReflBEq for Glyph
deriving instance LawfulBEq for Glyph

-- Json.compress is partial/opaque in the pinned Lean library. Its nonempty
-- output is an explicit hypothesis, not an invented serialization axiom.
theorem markSaved_clean (e : Editor) (h : (snapshotExtras e.now).isEmpty = false) :
    e.markSaved.dirty = false := by
  simp [Editor.dirty, Editor.markSaved, h]

theorem checkText_iff (s : String) : checkText s = .ok () ↔
    ∀ c ∈ s.toList, ¬ (c.toNat < 32 ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c.toNat ≠ 12) := by
  unfold checkText
  split <;> simp_all [and_assoc]


theorem replaceRich_rejects_range (e : Editor) (a b : Nat) (added : Document)
    (h : ¬ (a ≤ b ∧ b ≤ e.now.doc.size)) :
    e.replaceRich a b added = .error "Selection is outside the document." := by
  simp [Editor.replaceRich, checkRange_rejects _ _ _ h]

theorem replaceRich_rejects_size (e : Editor) (a b : Nat) (added : Document)
    (hr : a ≤ b ∧ b ≤ e.now.doc.size)
    (hs : maxCharacters < e.now.doc.size - (b - a) + added.size) :
    e.replaceRich a b added = .error "Documents are limited to 100,000 Unicode characters." := by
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
            simp [commit_snapshot, bounds.1, bounds.2, Nat.le_of_not_gt hs]

theorem replaceRich_size_and_caret (e next : Editor) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok next) :
    next.now.doc.size = e.now.doc.size - (b - a) + added.size ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size ∧
    next.now.first ≤ next.now.last ∧ next.now.last ≤ next.now.doc.size ∧
    next.now.doc.size ≤ maxCharacters := by
  obtain ⟨hab, hb, cap, hd, hf, hl⟩ := replaceRich_result e next a b added h
  have hn : next.now.doc.size = e.now.doc.size - (b-a) + added.size := by
    rw [hd, normalizeParagraphs_size]
    simp only [Array.size_append, Array.size_extract]
    omega
  exact ⟨hn, hf, hl, by omega, by omega, by omega⟩

-- Exact character sequence; normalization may change styles outside the edit.
theorem replaceRich_characters (e next : Editor) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok next) :
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
      (e.now.doc.toList.drop b).map (·.char) := by
  obtain ⟨_, _, _, hd, _, _⟩ := replaceRich_result e next a b added h
  rw [hd, normalizeParagraphs_characters]
  simp [List.map_append]
  exact List.take_of_length_le (by simp)

-- The continuation form matches the actual compiled do-block in Main.lean.
-- main_uses_dispatch below connects it to the complete entry point by rfl.
def dispatchReply {α : Type} (e : Editor) (result : Except String (Editor × Lean.Json))
    (k : Lean.Json → Editor → IO α) : IO α :=
  match result with
  | .ok (next, reply) => do
    let reply ← pure reply
    k reply next
  | .error message => do
    let reply ← pure (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)])
    k reply e

theorem main_uses_dispatch : main = (do
    let input ← IO.getStdin
    let output ← IO.getStdout
    let _ ← forIn ({} : Lean.Loop) ({} : Editor) fun _ editor => do
      let line ← input.getLine
      if line.isEmpty then pure (.done editor)
      else
        let result := do
          if line.utf8ByteSize > 12000000 then throw "Request exceeds the protocol size limit."
          handle editor (← Lean.Json.parse line)
        dispatchReply editor result fun reply next => do
          output.putStrLn reply.compress
          output.flush
          pure (.yield next)
    pure ()) := rfl

theorem rejected_command_preserves_state {α : Type} (e : Editor)
    (result : Except String (Editor × Lean.Json)) (message : String)
    (k : Lean.Json → Editor → IO α) (h : result = .error message) :
    dispatchReply e result k =
      k (obj [("ok", Lean.toJson false), ("error", Lean.toJson message)]) e := by
  subst result; rfl

theorem accepted_command_uses_next {α : Type} (e next : Editor) (reply : Lean.Json)
    (k : Lean.Json → Editor → IO α) :
    dispatchReply e (.ok (next, reply)) k = k reply next := rfl

-- Formatting is permitted only after range checking; no ASCII restriction.
theorem format_characters (e next : Editor) (kind : String)
    (h : e.format kind = .ok next) :
    next.now.doc.toList.map (·.char) = e.now.doc.toList.map (·.char) := by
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
        simp only [commit_snapshot]
        simp [List.map_append, List.map_map, Function.comp_def]
        rw [List.take_of_length_le (show (List.drop e.now.last
          (e.now.doc.toList.map (·.char))).length ≤ e.now.doc.size - e.now.last by simp)]
        rw [← List.append_assoc, ← List.take_add]
        rw [show e.now.first + (e.now.last - e.now.first) = e.now.last by omega]
        exact List.take_append_drop _ _
  · simp at h

theorem format_plainText_and_size (e next : Editor) (kind : String)
    (h : e.format kind = .ok next) :
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size := by
  have hc := format_characters e next kind h
  constructor
  · exact congrArg String.ofList hc
  · have := congrArg List.length hc; simpa using this

theorem validatePage_dimensions (p : PageSettings) (h : validatePage p = .ok ()) :
    144 ≤ p.width ∧ p.width ≤ 2880 ∧ 144 ≤ p.height ∧ p.height ≤ 2880 ∧
    p.left + p.right + 72 ≤ p.width ∧ p.top + p.bottom + 72 ≤ p.height := by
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

theorem setInline_characters (e next : Editor) (patch : Lean.Json)
    (h : e.setInline patch = .ok next) :
    next.now.doc.map (·.char) = e.now.doc.map (·.char) := by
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
      rw [commit_snapshot]
      exact patch_loop_chars _ _ _ _ hl

theorem setInline_plainText_and_size (e next : Editor) (patch : Lean.Json)
    (h : e.setInline patch = .ok next) :
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size := by
  have hc := setInline_characters e next patch h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

theorem setParagraph_characters (e next : Editor) (patch : Lean.Json)
    (h : e.setParagraph patch = .ok next) :
    next.now.doc.map (·.char) = e.now.doc.map (·.char) := by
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
        rw [commit_snapshot]
        have hc := patch_loop_chars _ _ _ _ hl
        apply Array.toList_inj.mp
        have hh : d.toList.map (·.char) = e.now.doc.toList.map (·.char) := by
          simpa using congrArg (fun (arr : Array Char) => arr.toList) hc
        simpa using (normalizeParagraphs_characters d).trans hh

theorem setParagraph_plainText_and_size (e next : Editor) (patch : Lean.Json)
    (h : e.setParagraph patch = .ok next) :
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size := by
  have hc := setParagraph_characters e next patch h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

theorem applyNamedStyle_characters (e next : Editor) (name : String)
    (h : e.applyNamedStyle name = .ok next) :
    next.now.doc.map (·.char) = e.now.doc.map (·.char) := by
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
          subst next <;> simpa only [commit_snapshot] using hc
      | true =>
        simp only [hb, ite_true] at h
        cases hp : middle.setParagraph st.patch with
        | error msg => simp [hp] at h
        | ok last =>
          have hpchars := setParagraph_characters middle last st.patch hp
          simp only [hp, except_bind_ok] at h
          split at h <;> simp only [except_pure, Except.ok.injEq] at h <;>
            subst next <;> simpa only [commit_snapshot] using hpchars.trans hc

theorem applyNamedStyle_plainText_and_size (e next : Editor) (name : String)
    (h : e.applyNamedStyle name = .ok next) :
    plainText next.now.doc = plainText e.now.doc ∧ next.now.doc.size = e.now.doc.size := by
  have hc := applyNamedStyle_characters e next name h
  constructor
  · simpa [plainText] using congrArg (fun d => String.ofList d.toList) hc
  · simpa using congrArg Array.size hc

theorem validateAnnotation_range (d : Document) (m : Annotation)
    (h : validateAnnotation d m = .ok ()) : m.first ≤ m.last ∧ m.last ≤ d.size := by
  by_cases hr : m.first ≤ m.last ∧ m.last ≤ d.size
  · exact hr
  · simp [validateAnnotation, checkRange_rejects _ _ _ hr] at h

theorem mergeFiles_record_limit (s : Snapshot) (records : Array Lean.Json)
    (out : Lean.Json) (h : mergeFiles s records = .ok out) :
    0 < records.size ∧ records.size ≤ 1000 := by
  by_cases hb : 0 < records.size ∧ records.size ≤ 1000
  · exact hb
  · have bad : (records.size > 0 && records.size ≤ 1000) = false := by simpa using hb
    simp [mergeFiles, bad] at h

theorem mergeRecord_requires_resolved_tracking (s out : Snapshot) (record : Lean.Json)
    (h : mergeRecord s record = .ok out) : s.revisions.isEmpty = true ∧ s.tracking = false := by
  by_cases hb : s.revisions.isEmpty = true ∧ s.tracking = false
  · exact hb
  · have bad : (s.revisions.isEmpty && !s.tracking) = false := by simpa using hb
    simp [mergeRecord, bad] at h

theorem moveAnnotations_count (marks : Array Annotation) (a b n : Nat) :
    (moveAnnotations marks a b n).size ≤ marks.size := by
  exact Array.size_filterMap_le

theorem moveAnnotations_preserves_identity (marks : Array Annotation) (a b n : Nat)
    (out : Annotation) (h : out ∈ moveAnnotations marks a b n) :
    ∃ original ∈ marks, out.id = original.id ∧ out.kind = original.kind ∧
      out.text = original.text ∧ out.data = original.data ∧ out.level = original.level := by
  simp only [moveAnnotations, Array.mem_filterMap] at h
  obtain ⟨m, hm, heq⟩ := h
  by_cases hd : (a < b && a ≤ m.first &&
      (if m.first == m.last then m.first < b else m.last ≤ b)) = true
  · simp only [ite_eq_left hd] at heq; contradiction
  · simp only [ite_eq_right hd, Option.some.injEq] at heq
    subst out
    exact ⟨m, hm, rfl, rfl, rfl, rfl, rfl⟩

theorem moveAnnotations_bounds (marks : Array Annotation) (a b n size : Nat)
    (hab : a ≤ b) (hb : b ≤ size)
    (valid : ∀ m ∈ marks, m.first ≤ m.last ∧ m.last ≤ size)
    (out : Annotation) (h : out ∈ moveAnnotations marks a b n) :
    out.first ≤ out.last ∧ out.last ≤ size - (b-a) + n := by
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

theorem undo_history_total (e : Editor) :
    e.undo.past.length + e.undo.future.length = e.past.length + e.future.length := by
  unfold Editor.undo
  split <;> simp_all <;> omega

theorem redo_history_total (e : Editor) :
    e.redo.past.length + e.redo.future.length = e.past.length + e.future.length := by
  unfold Editor.redo
  split <;> simp_all <;> omega

theorem commit_total_history_bound (e : Editor) (s : Snapshot)
    (h : e.past.length + e.future.length ≤ 100) :
    (e.commit s).past.length + (e.commit s).future.length ≤ 100 := by
  unfold Editor.commit
  split <;> simp_all <;> omega

/-! Stronger-guarantee investigation: explicit limits and Unicode codec results. -/
-- Any two choices of the current selection encode identically.
theorem nativeFile_omits_selection (s : Snapshot) (a b : Nat) :
    nativeFile {s with first := a, last := b} = nativeFile s := rfl
-- The same applies to the style to use for the next typed character.
theorem nativeFile_omits_typing (s : Snapshot) (st : Style) :
    nativeFile {s with typing := st} = nativeFile s := rfl

-- Even valid selections on a one-character document cannot both be recovered.
theorem no_full_snapshot_decoder : ¬ ∃ decode : Lean.Json → Except String Snapshot,
    ∀ (s : Snapshot), (s.first ≤ s.last ∧ s.last ≤ s.doc.size) →
      decode (nativeFile s) = .ok s := by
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


theorem utf16_high_unit (hi : Nat) (hlo : 0xd800 ≤ hi) (hhi : hi ≤ 0xdbff) :
    Rtf.unicode {} ((hi : Int)) = .ok {highSurrogate := some hi, fallback := 1} := by
  simp [Rtf.unicode, show ¬ ((hi : Int) < -32768 ∨ (hi : Int) > 65535) by omega,
    show ¬ (hi : Int) < 0 by omega, hlo, hhi]

theorem utf16_signed_unit (p : Rtf.Parser) (n : Nat) (hlo : 32768 ≤ n) (hhi : n ≤ 65535) :
    Rtf.unicode p ((n : Int) - 65536) = Rtf.unicode p ((n : Int)) := by
  unfold Rtf.unicode
  simp [show ¬ ((n : Int) - 65536 < -32768 ∨ (n : Int) - 65536 > 65535) by omega,
    show ¬ ((n : Int) < -32768 ∨ (n : Int) > 65535) by omega,
    show (n : Int) - 65536 < 0 by omega, show ¬ (n : Int) < 0 by omega]


theorem utf16_pair_decodes (hi lo : Nat) (hh : 0xd800 ≤ hi ∧ hi ≤ 0xdbff) (hl : 0xdc00 ≤ lo ∧ lo ≤ 0xdfff)
    (c : Char) (hc : 0x10000 + (hi - 0xd800) * 1024 + lo - 0xdc00 = c.toNat)
    (large : 65536 ≤ c.toNat) :
    (do
      let high ← Rtf.unicode {} (hi : Int)
      let done ← Rtf.unicode high (lo : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document) := by
  rw [utf16_high_unit hi hh.1 hh.2]
  simp only [except_bind_ok]
  have hn : c ≠ '\n' := by
    intro heq
    have hc10 : c.toNat = 10 := by rw [heq]; rfl
    omega
  simp [Rtf.unicode, show ¬ ((lo : Int) < -32768 ∨ (lo : Int) > 65535) by omega,
    show ¬ (lo : Int) < 0 by omega, show ¬ lo ≤ 0xdbff by omega, hl.1, hl.2,
    hc, Rtf.emit, Rtf.fontName, maxCharacters, show ¬ c.toNat < 32 by omega, hn]

theorem supplementary_unicode_roundtrip (c : Char) (h : 65536 ≤ c.toNat) :
    (do
      let high ← Rtf.unicode {} ((0xd800 + (c.toNat - 65536) / 1024 : Nat) - 65536 : Int)
      let done ← Rtf.unicode high ((0xdc00 + (c.toNat - 65536) % 1024 : Nat) - 65536 : Int)
      pure done.doc) = (Except.ok #[⟨c, {}⟩] : Except String Document) := by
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

theorem escape_supplementary (c : Char) (h : 65536 ≤ c.toNat) :
    Rtf.escape c = Rtf.unicodeEscape (0xd800 + (c.toNat - 65536) / 1024) ++
      Rtf.unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024) := by
  have neSmall (d : Char) (hd : d.toNat < 65536) : c ≠ d := by
    intro heq; have heqn := congrArg Char.toNat heq; omega
  simp [Rtf.escape, neSmall '\n' (by decide), neSmall '\t' (by decide),
    neSmall '\\' (by decide), neSmall '{' (by decide), neSmall '}' (by decide),
    show ¬ c.toNat < 127 by omega, show ¬ c.toNat ≤ 65535 by omega]

-- Logical success and index safety for this operation, not whole-app safety.
theorem select_succeeds_iff (e : Editor) (a b : Nat) :
    (∃ next, e.select a b = .ok next) ↔ a ≤ b ∧ b ≤ e.now.doc.size := by
  unfold Editor.select checkRange
  split <;> simp_all

end LeanWrite.Proofs
