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

/-- A checked read with a fallback gives the same value as the unchecked read it replaced. -/
private theorem getD_bang {α : Type} [Inhabited α] (a : Array α) (i : Nat) : a.getD i default = a[i]! := rfl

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


theorem checkRange_rejects : Spec.checkRange_rejects := by
  unfold Spec.checkRange_rejects
  intro d a b h
  have hn : ¬ (a ≤ b && b ≤ d.size) = true := by simpa using h
  simp [checkRange, hn]

theorem select_spec : Spec.select_spec := by
  unfold Spec.select_spec
  intro e next a b h
  unfold State.select checkRange at h
  split at h <;> simp_all
  cases h
  simp_all

theorem commit_snapshot : Spec.commit_snapshot := by
  unfold Spec.commit_snapshot
  intro e s
  unfold State.commit; split <;> rfl

-- Expose the equality shape for the simplifier while the public proof is typed
-- directly by its named specification. This helper belongs only in PROOF.
private theorem commit_snapshot_eq (e : State) (s : Snapshot) :
    (e.commit s).now = s := commit_snapshot e s

/-! ## Soundness library: every command keeps the state well formed -/

private theorem commit_sound (e : State) (s : Snapshot) (he : e.sound = true) (hs : s.wellFormed = true) :
    (e.commit s).sound = true := by
  simp only [State.sound, State.wellFormed, State.historyWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he ⊢
  obtain ⟨⟨hn, hl⟩, hp, hf⟩ := he
  unfold State.commit
  split
  · exact ⟨⟨hs, hl⟩, hp, hf⟩
  · refine ⟨⟨hs, ?_⟩, ?_, ?_⟩
    · simp [List.length_take]; omega
    · intro x hx
      have := List.mem_of_mem_take hx
      simp at this
      rcases this with rfl | h
      · exact hn
      · exact hp x h
    · simp
private theorem undo_sound (e : State) (he : e.sound = true) : e.undo.sound = true := by
  simp only [State.sound, State.wellFormed, State.historyWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he ⊢
  obtain ⟨⟨hn, hl⟩, hp, hf⟩ := he
  unfold State.undo
  split
  · exact ⟨⟨hn, hl⟩, hp, hf⟩
  · rename_i s rest h
    simp only [h, List.length_cons, List.mem_cons] at hl hp ⊢
    refine ⟨⟨hp s (Or.inl rfl), by omega⟩, fun x hx => hp x (Or.inr hx), ?_⟩
    intro x hx; rcases hx with rfl | hx
    · exact hn
    · exact hf x hx
private theorem select_sound (e n : State) (a b : Nat) (he : e.sound = true) (h : e.select a b = .ok n) : n.sound = true := by
  unfold State.select checkRange at h
  by_cases hr : (a ≤ b && b ≤ e.now.doc.size) = true
  · simp [hr, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp only [State.sound, State.wellFormed, State.historyWellFormed, Snapshot.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at he ⊢ hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := he
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hr.1, hr.2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  · simp [hr, bind, Except.bind] at h


private theorem paragraphGlyph_eq (g : Glyph) (p : Style) :
    paragraphGlyph g p = { g with style := copyParagraph g.style p } := by
  unfold paragraphGlyph
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨c, s⟩ := g
    cases s; cases p
    simp only [copyParagraph] at *
    simp_all
  · rfl

private def normL : Bool → Style → List Glyph → List Glyph
  | _, _, [] => []
  | b, p, g :: t =>
    { g with style := copyParagraph g.style (if b then g.style else p) } ::
      normL (g.char == '\n') (if b then g.style else p) t

private theorem fold_normL (l : List Glyph) : ∀ (acc : Document) (b : Bool) (p : Style),
    (l.foldl normalizeStep (acc, b, p)).1 = acc ++ (normL b p l).toArray := by
  induction l with
  | nil => intro acc b p; simp [normL]
  | cons g t ih =>
    intro acc b p
    simp only [List.foldl_cons, normalizeStep, paragraphGlyph_eq, normL, ih]
    apply Array.ext'
    simp

private theorem normalize_toList (doc : Document) :
    (normalizeParagraphs doc).toList = normL true {} doc.toList := by
  unfold normalizeParagraphs
  rw [← Array.foldl_toList, fold_normL]
  simp

private theorem normL_length (l : List Glyph) : ∀ b p, (normL b p l).length = l.length := by
  induction l with
  | nil => intro b p; simp [normL]
  | cons g t ih => intro b p; simp [normL, ih]

private theorem normL_chars (l : List Glyph) : ∀ b p, ∀ g ∈ normL b p l, ∃ g' ∈ l, g.char = g'.char := by
  induction l with
  | nil => intro b p g hg; simp [normL] at hg
  | cons h t ih =>
    intro b p g hg
    simp only [normL, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨h, by simp, rfl⟩
    · obtain ⟨g', hg', e⟩ := ih _ _ g hg
      exact ⟨g', by simp [hg'], e⟩

private def chainOK : Char → Style → List Glyph → Bool
  | _, _, [] => true
  | c, s, g :: t => (c == '\n' || sameParagraphSettings s g.style) && chainOK g.char g.style t

private def uniformL : List Glyph → Bool
  | [] => true
  | g :: t => chainOK g.char g.style t

private theorem chain_normL (l : List Glyph) : ∀ (c : Char) (s : Style) (b : Bool) (p : Style),
    b = (c == '\n') → (b = false → sameParagraphSettings s p = true) →
    chainOK c s (normL b p l) = true := by
  induction l with
  | nil => intro c s b p _ _; simp [normL, chainOK]
  | cons g t ih =>
    intro c s b p hb hp
    simp only [normL, chainOK, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, ih _ _ _ _ rfl ?_⟩
    · cases b with
      | true => left; exact hb.symm
      | false =>
        right
        have := hp rfl
        simp only [sameParagraphSettings, copyParagraph, Bool.and_eq_true] at this ⊢
        simpa using this
    · intro _
      simp [sameParagraphSettings, copyParagraph]

private theorem uniform_normL (l : List Glyph) : uniformL (normL true {} l) = true := by
  cases l with
  | nil => simp [normL, uniformL]
  | cons g t =>
    simp only [normL, uniformL]
    apply chain_normL
    · rfl
    · intro _; simp [sameParagraphSettings, copyParagraph]

private def PU (l : List Glyph) : Prop :=
  ∀ i, i + 1 < l.length → (l[i]!.char == '\n' || sameParagraphSettings l[i]!.style l[i + 1]!.style) = true

private theorem chain_iff (t : List Glyph) : ∀ g : Glyph, chainOK g.char g.style t = true ↔ PU (g :: t) := by
  induction t with
  | nil => intro g; simp [chainOK, PU]
  | cons h t ih =>
    intro g
    simp only [chainOK, Bool.and_eq_true, ih h]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa using hr i (by simpa using hi)
    · intro hp
      refine ⟨by simpa using hp 0 (by simp), ?_⟩
      intro i hi
      simpa using hp (i + 1) (by simpa using hi)

private theorem uniform_iff (doc : Document) : paragraphsUniform doc = true ↔ uniformL doc.toList = true := by
  have key : paragraphsUniform doc = true ↔ PU doc.toList := by
    have e : ∀ i : Nat, (doc.toList[i]! : Glyph) = (doc[i]! : Glyph) := by intro i; cases doc; simp
    simp only [paragraphsUniform, List.all_eq_true, List.mem_range, PU, Array.length_toList, e]
    constructor
    · intro h i hi; exact h i (by omega)
    · intro h i hi; exact h i (by omega)
  rw [key]
  cases hl : doc.toList with
  | nil => simp [uniformL, PU]
  | cons g t => simp [uniformL, chain_iff]

private theorem snap_wf_iff (s : Snapshot) : s.wellFormed = true ↔
    (s.first ≤ s.last ∧ s.last ≤ s.doc.size ∧ s.doc.size ≤ 10000000 ∧
     (∀ m ∈ s.annotations, m.first ≤ m.last ∧ m.last ≤ s.doc.size) ∧
     (∀ r ∈ s.revisions, r.first ≤ r.last ∧ r.last ≤ s.doc.size) ∧
     (∀ g ∈ s.doc, allowedChar g.char = true) ∧ paragraphsUniform s.doc = true) := by
  simp only [Snapshot.wellFormed, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, maxCharacters]
  simp [and_assoc]
  intros; exact decide_eq_true_iff

private theorem replaceRich_eq (e n : State) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok n) :
    a ≤ b ∧ b ≤ e.now.doc.size ∧ e.now.doc.size - (b - a) + added.size ≤ 10000000 ∧
    (∀ g ∈ added, allowedChar g.char = true) ∧ n = e.commit (e.now.splice a b added) := by
  unfold State.replaceRich checkRange at h
  by_cases c : (decide (a ≤ b) && decide (b ≤ e.now.doc.size)) = true
  · simp only [c, bind, Except.bind, pure, Except.pure] at h
    repeat (split at h <;> try (simp at h; done))
    rename_i h2 _ _ h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    simp only [maxCharacters] at h2
    refine ⟨c.1, c.2, by omega, ?_, ?_⟩
    · exact Array.all_eq_true_iff_forall_mem.mp h3
    · simpa using h.symm
  · simp [c, bind, Except.bind] at h

private theorem replaceRich_apart (e n : State) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok n) :
    ∀ r ∈ e.now.revisions, ¬(r.first < r.last ∧ a < r.last ∧ r.first < b) ∧ ¬(a = b ∧ r.first < a ∧ a < r.last) := by
  unfold State.replaceRich checkRange at h
  by_cases c : (decide (a ≤ b) && decide (b ≤ e.now.doc.size)) = true
  · simp only [c, bind, Except.bind, pure, Except.pure] at h
    repeat (split at h <;> try (simp at h; done))
    rename_i _ _ hrev _
    intro r hr
    have hall : ∀ x ∈ e.now.revisions, ¬((decide (x.first < x.last) && decide (a < x.last) && decide (b > x.first) ||
        a == b && decide (x.first < a) && decide (a < x.last)) = true) := by
      intro x hx hc
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
      exact hrev (Array.any_eq_true.mpr ⟨i, hi, hc⟩)
    have := hall r hr
    simp at this
    omega
  · simp [c, bind, Except.bind] at h

private theorem moveBoundary_le (p a b n size : Nat) (hab : a ≤ b) (hb : b ≤ size) (hp : p ≤ size) :
    moveBoundary p a b n ≤ a + n + (size - b) := by
  unfold moveBoundary
  have := hab
  split
  · omega
  · split <;> omega

private theorem splice_size (s : Snapshot) (a b : Nat) (added : Document) (hab : a ≤ b) (hb : b ≤ s.doc.size) :
    (s.splice a b added).doc.size = a + added.size + (s.doc.size - b) := by
  have : (s.splice a b added).doc.toList.length = a + added.size + (s.doc.size - b) := by
    simp only [Snapshot.splice, normalize_toList, normL_length]
    simp; omega
  simpa using this

private theorem mem_splice (s : Snapshot) (a b : Nat) (added : Document) (g : Glyph)
    (hg : g ∈ (s.splice a b added).doc) : ∃ g', (g' ∈ s.doc ∨ g' ∈ added) ∧ g.char = g'.char := by
  have hg' : g ∈ (s.splice a b added).doc.toList := by simpa using hg
  simp only [Snapshot.splice, normalize_toList] at hg'
  obtain ⟨g', hm, e⟩ := normL_chars _ _ _ g hg'
  refine ⟨g', ?_, e⟩
  simp only [Array.toList_append, List.mem_append, Array.toList_extract, List.extract_eq_take_drop] at hm
  rcases hm with (hm | hm) | hm
  · left; simpa using List.mem_of_mem_drop (List.mem_of_mem_take hm) 
  · right; simpa using hm
  · left; simpa using List.mem_of_mem_drop (List.mem_of_mem_take hm)

private theorem splice_uniform (s : Snapshot) (a b : Nat) (added : Document) :
    paragraphsUniform (s.splice a b added).doc = true := by
  rw [uniform_iff]
  simp only [Snapshot.splice, normalize_toList]
  exact uniform_normL _

private theorem mem_moveAnnotations (marks : Array Annotation) (a b n size : Nat) (hab : a ≤ b) (hb : b ≤ size)
    (hm : ∀ m ∈ marks, m.first ≤ m.last ∧ m.last ≤ size) :
    ∀ m ∈ moveAnnotations marks a b n, m.first ≤ m.last ∧ m.last ≤ a + n + (size - b) := by
  intro m' h'
  simp only [moveAnnotations, Array.mem_filterMap] at h'
  obtain ⟨m, hmem, hf⟩ := h'
  obtain ⟨h1, h2⟩ := hm m hmem
  rw [Option.ite_none_left_eq_some] at hf
  obtain ⟨_, hf⟩ := hf
  have hf := Option.some.inj hf
  subst hf
  have b1 := moveBoundary_le m.first a b n size hab hb (by omega)
  have b2 := moveBoundary_le m.last a b n size hab hb h2
  simp only
  refine ⟨?_, ?_⟩
  · split
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨_, c1⟩, c2⟩ := c
      have : moveBoundary m.first a b n ≥ m.first := by
        unfold moveBoundary
        split
        · omega
        · split <;> omega
      omega
    · omega
  · apply Nat.max_le.mpr
    refine ⟨b1, ?_⟩
    split
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
      omega
    · exact b2

private theorem splice_wf (s : Snapshot) (a b : Nat) (added : Document) (hs : s.wellFormed = true)
    (hab : a ≤ b) (hb : b ≤ s.doc.size) (hsize : s.doc.size - (b - a) + added.size ≤ 10000000)
    (hadd : ∀ g ∈ added, allowedChar g.char = true) : (s.splice a b added).wellFormed = true := by
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have hsz := splice_size s a b added hab hb
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, splice_uniform s a b added⟩
  · simp [Snapshot.splice]
  · rw [hsz]; simp [Snapshot.splice]
  · rw [hsz]; exact mem_moveAnnotations _ a b _ _ hab hb h4
  · rw [hsz]
    intro r hr
    have moved : ∀ (pk : Revision → Array (Nat × Nat)), ∀ r ∈ (s.revisions.map fun r => { r with
        first := moveBoundary r.first a b added.size, last := if a == b && r.first < r.last && r.last == a then r.last else moveBoundary r.last a b added.size
        parked := pk r }),
        r.first ≤ r.last ∧ r.last ≤ a + added.size + (s.doc.size - b) := by
      intro pk r hr
      simp only [Array.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨g1, g2⟩ := h5 r0 hr0
      have b1 := moveBoundary_le r0.first a b added.size s.doc.size hab hb (by omega)
      have b2 := moveBoundary_le r0.last a b added.size s.doc.size hab hb g2
      simp only
      split
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
        have : moveBoundary r0.first a b added.size = r0.first := by
          unfold moveBoundary; simp; omega
        omega
      · have : moveBoundary r0.first a b added.size ≤ moveBoundary r0.last a b added.size := by
          unfold moveBoundary
          repeat' split
          all_goals omega
        omega
    simp only [Snapshot.splice] at hr
    split at hr
    · simp only [Array.mem_push] at hr
      rcases hr with hr | rfl
      · exact moved _ r hr
      · simp
    · exact moved _ r hr
  · intro g hg
    obtain ⟨g', hm, e⟩ := mem_splice s a b added g hg
    rw [e]
    rcases hm with hm | hm
    · exact h6 g' hm
    · exact hadd g' hm

private theorem replaceRich_sound (e n : State) (a b : Nat) (added : Document) (he : e.sound = true)
    (h : e.replaceRich a b added = .ok n) : n.sound = true := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := replaceRich_eq e n a b added h
  apply commit_sound e _ he
  have : e.now.wellFormed = true := by
    simp only [State.sound, State.wellFormed, Bool.and_eq_true] at he; exact he.1.1
  exact splice_wf e.now a b added this h1 h2 h3 h4

local macro "peel" h:ident : tactic =>
  `(tactic| (simp only [bind, Except.bind, pure, Except.pure] at $h:ident
             repeat (split at $h:ident <;> try (simp at $h:ident; done))))

private theorem now_wf (e : State) (he : e.sound = true) : e.now.wellFormed = true := by
  simp only [State.sound, State.wellFormed, Bool.and_eq_true] at he; exact he.1.1

private theorem sound_of_eq (e n : State) (he : e.sound = true) (h1 : n.now = e.now)
    (h2 : n.history = e.history) : n.sound = true := by
  simp only [State.sound, State.wellFormed, State.historyWellFormed, h1, h2] at he ⊢; exact he

private theorem sound_with_now (e : State) (s : Snapshot) (he : e.sound = true) (hs : s.wellFormed = true) :
    ({ e with now := s } : State).sound = true := by
  simp only [State.sound, State.wellFormed, State.historyWellFormed, Bool.and_eq_true] at he ⊢
  exact ⟨⟨hs, he.1.2⟩, he.2⟩

/-- A snapshot that differs from a well-formed one only outside the text,
selection, attached items and tracked changes is well formed. -/
private theorem wf_same (s t : Snapshot) (hs : s.wellFormed = true) (h1 : t.doc = s.doc)
    (h2 : t.first = s.first) (h3 : t.last = s.last) (h4 : ∀ m ∈ t.annotations, m ∈ s.annotations)
    (h5 : ∀ r ∈ t.revisions, r ∈ s.revisions) : t.wellFormed = true := by
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs
  rw [h1, h2, h3]
  exact ⟨a1, a2, a3, fun m hm => a4 m (h4 m hm), fun r hr => a5 r (h5 r hr), a6, a7⟩

private theorem redo_sound (e : State) (he : e.sound = true) : e.redo.sound = true := by
  simp only [State.sound, State.wellFormed, State.historyWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he ⊢
  obtain ⟨⟨hn, hl⟩, hp, hf⟩ := he
  unfold State.redo
  split
  · exact ⟨⟨hn, hl⟩, hp, hf⟩
  · rename_i s rest h
    simp only [h, List.length_cons, List.mem_cons] at hl hf ⊢
    refine ⟨⟨hf s (Or.inl rfl), by omega⟩, ?_, fun x hx => hf x (Or.inr hx)⟩
    intro x hx; rcases hx with rfl | hx
    · exact hn
    · exact hp x hx

private theorem setTracking_sound (e : State) (b : Bool) (he : e.sound = true) : (e.setTracking b).sound = true :=
  commit_sound e _ he (wf_same e.now _ (now_wf e he) rfl rfl rfl (fun _ h => h) (fun _ h => h))

private theorem markSaved_sound (e : State) (he : e.sound = true) : e.markSaved.sound = true :=
  sound_of_eq e _ he rfl rfl

private theorem setPage_sound (e n : State) (j : Lean.Json) (he : e.sound = true)
    (h : e.setPage j = .ok n) : n.sound = true := by
  unfold State.setPage at h
  peel h
  all_goals
    cases h
    exact commit_sound e _ he (wf_same e.now _ (now_wf e he) rfl rfl rfl (fun _ h => h) (fun _ h => h))

private theorem annotate_sound (e n : State) (j : Lean.Json) (he : e.sound = true)
    (h : e.annotate j = .ok n) : n.sound = true := by
  unfold State.annotate at h
  peel h
  all_goals
    cases h
    apply commit_sound e _ he
    have hw := now_wf e he
    rw [snap_wf_iff] at hw ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw
    refine ⟨a1, a2, a3, ?_, a5, a6, a7⟩
    intro m hm
    simp only [Array.mem_push] at hm
    rcases hm with hm | rfl
    · exact a4 m hm
    · exact ⟨a1, a2⟩

private theorem commit_now (e : State) (s : Snapshot) : (e.commit s).now = s := by
  unfold State.commit; split <;> rfl

private theorem wf_revs (s t : Snapshot) (hs : s.wellFormed = true) (h1 : t.doc = s.doc)
    (h2 : t.first = s.first) (h3 : t.last = s.last) (h4 : ∀ m ∈ t.annotations, m ∈ s.annotations)
    (h5 : ∀ r ∈ t.revisions, r.first ≤ r.last ∧ r.last ≤ s.doc.size) : t.wellFormed = true := by
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs
  rw [h1, h2, h3]
  exact ⟨a1, a2, a3, fun m hm => a4 m (h4 m hm), h5, a6, a7⟩

private theorem unpark_bounds (x : Revision) (id a n size : Nat) (hx : x.first ≤ x.last ∧ x.last ≤ size)
    (ha : a + n ≤ size) :
    (x.unpark id a n).first ≤ (x.unpark id a n).last ∧ (x.unpark id a n).last ≤ size := by
  unfold Revision.unpark
  split
  · rename_i p _
    have := Nat.min_le_right p.2 n
    simp only
    omega
  · exact hx

private theorem review_sound (e n : State) (id : Nat) (accept : Bool) (he : e.sound = true)
    (h : e.review id accept = .ok n) : n.sound = true := by
  unfold State.review at h
  have hw := now_wf e he
  have hrem : ({ e.now with revisions := e.now.revisions.filter (·.id != id), tracking := false } : Snapshot).wellFormed = true :=
    wf_same e.now _ hw rfl rfl rfl (fun _ h => h) (fun r hr => (Array.mem_filter.mp hr).1)
  cases hf : e.now.revisions.find? (·.id == id) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some r =>
    have hrm : r ∈ e.now.revisions := Array.mem_of_find?_eq_some hf
    have hrb : r.first ≤ r.last ∧ r.last ≤ e.now.doc.size := by
      rw [snap_wf_iff] at hw
      exact hw.2.2.2.2.1 r hrm
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    cases accept with
    | true =>
      simp only [↓reduceIte, Except.ok.injEq] at h
      subst h
      exact commit_sound e _ he (wf_same _ _ hrem rfl rfl rfl (fun _ h => h) (fun _ h => h))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · split at h
        · simp at h
        · rename_i restored hr
          cases h
          have hs := replaceRich_sound _ _ _ _ _ (sound_with_now e _ he hrem) hr
          have hrw := now_wf _ hs
          obtain ⟨h1, h2, _, _, hre⟩ := replaceRich_eq _ restored r.first r.last r.before hr
          have hsz : restored.now.doc.size = r.first + r.before.size + (e.now.doc.size - r.last) := by
            rw [hre, commit_now]
            exact splice_size _ r.first r.last r.before h1 h2
          apply commit_sound e _ he
          refine wf_revs restored.now { restored.now with
            tracking := e.now.tracking
            revisions := restored.now.revisions.map fun x => x.unpark id r.first r.before.size } hrw rfl rfl rfl
            (fun _ h => h) ?_
          intro x hx
          simp only [Array.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          have hyb : y.first ≤ y.last ∧ y.last ≤ restored.now.doc.size := by
            have := hrw
            rw [snap_wf_iff] at this
            exact this.2.2.2.2.1 y hy
          exact unpark_bounds y id r.first r.before.size _ hyb (by omega)

private theorem removeAnnotation_sound (e n : State) (id : Nat) (he : e.sound = true)
    (h : e.removeAnnotation id = .ok n) : n.sound = true := by
  unfold State.removeAnnotation at h
  peel h
  all_goals cases h
  · have hr := ‹State.replaceRich _ _ _ _ = Except.ok _›
    exact commit_sound e _ he (now_wf _ (replaceRich_sound _ _ _ _ _ he hr))
  · exact commit_sound e _ he (wf_same e.now _ (now_wf e he) rfl rfl rfl
      (fun m hm => (Array.mem_filter.mp hm).1) (fun _ h => h))

private theorem pasteRich_sound (e n : State) (a b : Nat) (d : Document) (he : e.sound = true)
    (h : e.pasteRich a b d = .ok n) : n.sound = true :=
  replaceRich_sound e n a b _ he h

private theorem normalize_size (d : Document) : (normalizeParagraphs d).size = d.size := by
  have : (normalizeParagraphs d).toList.length = d.toList.length := by
    rw [normalize_toList, normL_length]
  simpa using this

private theorem normalize_mem (d : Document) (g : Glyph) (hg : g ∈ normalizeParagraphs d) :
    ∃ g' ∈ d, g.char = g'.char := by
  have hg' : g ∈ (normalizeParagraphs d).toList := by simpa using hg
  rw [normalize_toList] at hg'
  obtain ⟨g', hm, e⟩ := normL_chars _ _ _ g hg'
  exact ⟨g', by simpa using hm, e⟩

/-- A snapshot whose text is a normalised document is well formed once the
positions and characters are in order. -/
private theorem wf_mk (t : Snapshot) (d : Document) (h1 : t.doc = normalizeParagraphs d)
    (hf : t.first ≤ t.last) (hl : t.last ≤ d.size) (hsz : d.size ≤ 10000000)
    (ha : ∀ m ∈ t.annotations, m.first ≤ m.last ∧ m.last ≤ d.size)
    (hr : ∀ r ∈ t.revisions, r.first ≤ r.last ∧ r.last ≤ d.size)
    (hc : ∀ g ∈ d, allowedChar g.char = true) : t.wellFormed = true := by
  rw [snap_wf_iff, h1, normalize_size]
  refine ⟨hf, hl, hsz, ha, hr, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hm, e⟩ := normalize_mem d g hg
    rw [e]; exact hc g' hm
  · rw [uniform_iff, normalize_toList]; exact uniform_normL _

private theorem lineStart_le (doc : Document) (i : Nat) : lineStart doc i ≤ i := by
  induction i with
  | zero => simp [lineStart]
  | succ i ih => unfold lineStart; split <;> omega

private theorem lineEndFrom_bounds (doc : Document) (fuel : Nat) :
    ∀ i, i ≤ lineEndFrom doc fuel i ∧ (i ≤ doc.size → lineEndFrom doc fuel i ≤ doc.size) := by
  induction fuel with
  | zero => intro i; simp [lineEndFrom]
  | succ f ih =>
    intro i
    unfold lineEndFrom
    split
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      have := ih (i + 1)
      exact ⟨by omega, fun _ => this.2 (by omega)⟩
    · exact ⟨Nat.le_refl _, fun h => h⟩

private theorem paragraphRange_bounds (doc : Document) (a b : Nat) (hab : a ≤ b) (hb : b ≤ doc.size) :
    (paragraphRange doc a b).1 ≤ (paragraphRange doc a b).2 ∧ (paragraphRange doc a b).2 ≤ doc.size := by
  have h1 := lineStart_le doc a
  have h4 : a ≤ (if b > a then b - 1 else b) ∧ (if b > a then b - 1 else b) ≤ doc.size := by
    split <;> omega
  simp only [paragraphRange, lineEnd]
  generalize (if b > a then b - 1 else b) = q at h4 ⊢
  have h2 := lineEndFrom_bounds doc (doc.size - q) q
  have h3 := h2.2 h4.2
  have h5 := h2.1
  constructor <;> omega

private theorem checkText_allowed (s : String) (h : checkText s = .ok ()) :
    ∀ g ∈ textDocument s st, allowedChar g.char = true := by
  intro g hg
  unfold checkText at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i c
    simp only [textDocument, Array.mem_map, List.mem_toArray] at hg
    obtain ⟨ch, hch, rfl⟩ := hg
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at c
    have := c ch hch
    simp [allowedChar, this]

private theorem mem_two_extracts (d : Document) (i j k l : Nat) (g : Glyph)
    (hg : g ∈ d.extract i j ++ d.extract k l) : g ∈ d := by
  have hg' : g ∈ (d.extract i j ++ d.extract k l).toList := Array.mem_def.mp hg
  simp only [Array.toList_append, List.mem_append, Array.toList_extract, List.extract_eq_take_drop] at hg'
  rcases hg' with hm | hm <;> simpa using List.mem_of_mem_drop (List.mem_of_mem_take hm)

private theorem set!_chars (xs : Document) (i : Nat) (st : Style) (P : Char → Prop)
    (h : ∀ g ∈ xs, P g.char) : ∀ g ∈ xs.set! i { xs[i]! with style := st }, P g.char := by
  intro g hg
  by_cases hi : i < xs.size
  · rcases Array.mem_or_eq_of_mem_setIfInBounds hg with h1 | rfl
    · exact h g h1
    · simp only [getElem!_pos xs i hi]
      exact h _ (Array.getElem_mem hi)
  · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)] at hg
    exact h g hg

private theorem replace_sound (e n : State) (a b : Nat) (text : String) (he : e.sound = true)
    (h : e.replace a b text = .ok n) : n.sound = true := by
  unfold State.replace checkRange at h
  try simp only [getD_bang] at h
  by_cases c : (decide (a ≤ b) && decide (b ≤ e.now.doc.size)) = true
  · simp only [c, bind, Except.bind, pure, Except.pure] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    repeat (split at h <;> try (simp at h; done))
    all_goals first
      | exact replaceRich_sound _ _ _ _ _ he h
      | (cases h; exact replaceRich_sound _ _ _ _ _ he ‹State.replaceRich _ _ _ _ = Except.ok _›)
      | skip
    all_goals
      cases h
      apply commit_sound e _ he
      have hw := now_wf e he
      rw [snap_wf_iff] at hw
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw
      have hstart := lineStart_le e.now.doc a
      rename_i hempty _
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hempty
      apply wf_mk _ _ rfl
      · exact Nat.le_refl _
      · simp; omega
      · simp; omega
      · intro m hm; simp [hempty.1.1] at hm
      · intro r hr; simp [hempty.1.2] at hr
      · first
          | exact set!_chars _ _ _ (fun c => allowedChar c = true) (fun g hg => a6 g (mem_two_extracts _ _ _ _ _ g hg))
          | exact fun g hg => a6 g (mem_two_extracts _ _ _ _ _ g hg)
  · simp [c, bind, Except.bind] at h

local macro "chain" he:ident : tactic =>
  `(tactic| (
      have h1 := replace_sound _ _ _ _ _ $he ‹State.replace _ _ _ _ = Except.ok _›
      have h2 := select_sound _ _ _ _ h1 ‹State.select _ _ _ = Except.ok _›
      have h3 := annotate_sound _ _ _ h2 ‹State.annotate _ _ = Except.ok _›
      exact commit_sound _ _ $he (now_wf _ h3)))


-- Typing: either the replacement as it is, or the replacement with the
-- history left as it was (a character that continues the word being typed).
private theorem typeText_cases (e n : State) (a b : Nat) (t : String) (h : e.typeText a b t = .ok n) :
    ∃ v a' b' t', e.replace a' b' t' = .ok v ∧ (n = v ∨ n = { v with history := e.history }) := by
  unfold State.typeText at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i v hv
    refine ⟨v, _, _, _, hv, ?_⟩
    cases h
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
private theorem typeText_sound (e n : State) (a b : Nat) (t : String) (he : e.sound = true)
    (h : e.typeText a b t = .ok n) : n.sound = true := by
  obtain ⟨v, a', b', t', hv, hn⟩ := typeText_cases e n a b t h
  have hs := replace_sound _ _ _ _ _ he hv
  rcases hn with rfl | rfl
  · exact hs
  · simp only [State.sound, State.wellFormed, State.historyWellFormed, Bool.and_eq_true] at he hs ⊢
    exact ⟨⟨hs.1.1, he.1.2⟩, he.2⟩
private theorem insertImage_sound (e n : State) (c : String) (d : Lean.Json) (w : Nat) (he : e.sound = true)
    (h : e.insertImage c d w = .ok n) : n.sound = true := by
  unfold State.insertImage at h
  peel h
  all_goals (cases h; chain he)

private theorem insertTable_sound (e n : State) (r c : Nat) (he : e.sound = true)
    (h : e.insertTable r c = .ok n) : n.sound = true := by
  unfold State.insertTable at h
  peel h
  all_goals (cases h; chain he)

-- Renumbering footnote markers is a series of ordinary replacements.
private theorem renumberStep_sound (e : State) (m : Annotation) (k : Nat) (he : e.sound = true) :
    (e.renumberStep m k).sound = true := by
  unfold State.renumberStep
  split
  · exact he
  · split
    · exact replace_sound _ _ _ _ _ he ‹State.replace _ _ _ _ = Except.ok _›
    · exact he

private theorem renumberFootnotes_sound (fuel : Nat) : ∀ (k : Nat) (e : State), e.sound = true →
    (State.renumberFootnotes fuel k e).sound = true := by
  induction fuel with
  | zero => intro k e he; simpa [State.renumberFootnotes] using he
  | succ f ih =>
    intro k e he
    unfold State.renumberFootnotes
    split
    · exact he
    · exact ih _ _ (renumberStep_sound _ _ _ he)

private theorem placeFootnote_sound (e n : State) (t : Lean.Json) (he : e.sound = true)
    (h : e.placeFootnote t = .ok n) : n.sound = true := by
  unfold State.placeFootnote at h
  peel h
  all_goals (
    have h1 := replace_sound _ _ _ _ _ he ‹State.replace _ _ _ _ = Except.ok _›
    have h2 := select_sound _ _ _ _ h1 ‹State.select _ _ _ = Except.ok _›
    exact annotate_sound _ _ _ h2 h)

attribute [local irreducible] State.renumberFootnotes State.placeFootnote in
private theorem insertFootnote_sound (e n : State) (t : Lean.Json) (he : e.sound = true)
    (h : e.insertFootnote t = .ok n) : n.sound = true := by
  unfold State.insertFootnote at h
  peel h
  all_goals (
    cases h
    have h3 := placeFootnote_sound _ _ _ he ‹State.placeFootnote _ _ = Except.ok _›
    have h5 := select_sound _ _ _ _ (renumberFootnotes_sound _ 0 _ h3) ‹State.select _ _ _ = Except.ok _›
    exact commit_sound _ _ he (now_wf _ h5))

private theorem insertField_sound (e n : State) (k t : String) (ps : Array Nat) (he : e.sound = true)
    (h : e.insertField k t ps = .ok n) : n.sound = true := by
  unfold State.insertField at h
  peel h
  all_goals (cases h; chain he)

private theorem replaceMatch_sound (e n : State) (q r : String) (cs : Bool) (k : Nat) (he : e.sound = true)
    (h : e.replaceMatch q r cs = .ok (n, k)) : n.sound = true := by
  unfold State.replaceMatch at h
  peel h
  all_goals cases h
  all_goals first
    | exact he
    | exact replace_sound _ _ _ _ _ he ‹State.replace _ _ _ _ = Except.ok _›

private theorem findText_sound (e n : State) (q : String) (cs bw : Bool) (x : Bool × Nat) (he : e.sound = true)
    (h : e.findText q cs bw = .ok (n, x)) : n.sound = true := by
  unfold State.findText at h
  peel h
  all_goals (try (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first
    | exact he
    | exact select_sound _ _ _ _ he ‹State.select _ _ _ = Except.ok _›

private def pkey (s : Style) : String × Int × Int × Nat × Nat × Bool × Nat × Nat × Nat :=
  (s.alignment, s.indent, s.firstIndent, s.rightIndent, s.lineSpacing, s.lineMultiple, s.spaceBefore, s.spaceAfter, s.list)

private def gkey (g : Glyph) := (g.char, pkey g.style)

private theorem same_key (a a' b b' : Style) (ha : pkey a = pkey a') (hb : pkey b = pkey b') :
    sameParagraphSettings a b = sameParagraphSettings a' b' := by
  simp only [pkey, Prod.mk.injEq] at ha hb
  simp [sameParagraphSettings, ha, hb]

private theorem chain_key (l : List Glyph) : ∀ (l' : List Glyph) (c : Char) (s s' : Style),
    pkey s = pkey s' → l.map gkey = l'.map gkey → chainOK c s l = chainOK c s' l' := by
  induction l with
  | nil => intro l' c s s' _ h; cases l' <;> simp_all [chainOK]
  | cons g t ih =>
    intro l' c s s' hs h
    cases l' with
    | nil => simp at h
    | cons g' t' =>
      simp only [List.map_cons, List.cons.injEq, gkey, Prod.mk.injEq] at h
      obtain ⟨⟨hc, hk⟩, ht⟩ := h
      simp only [chainOK]
      rw [same_key s s' g.style g'.style hs hk, hc, ih t' g'.char g.style g'.style hk ht]

private theorem uniform_key (l l' : List Glyph) (h : l.map gkey = l'.map gkey) : uniformL l = uniformL l' := by
  cases l with
  | nil => cases l' <;> simp_all [uniformL]
  | cons g t =>
    cases l' with
    | nil => simp at h
    | cons g' t' =>
      simp only [List.map_cons, List.cons.injEq, gkey, Prod.mk.injEq] at h
      obtain ⟨⟨hc, hk⟩, ht⟩ := h
      simp only [uniformL]
      rw [hc]; exact chain_key t t' g'.char g.style g'.style hk ht

/-- Replacing the glyphs in a range by glyphs with the same characters and
paragraph settings keeps a snapshot well formed. -/
private theorem wf_restyle (s : Snapshot) (G : Glyph → Glyph) (a b : Nat) (st : Style)
    (hs : s.wellFormed = true) (hab : a ≤ b) (hb : b ≤ s.doc.size) (hG : ∀ g, gkey (G g) = gkey g) :
    ({ s with doc := s.doc.extract 0 a ++ (s.doc.extract a b).map G ++ s.doc.extract b s.doc.size,
              typing := st } : Snapshot).wellFormed = true := by
  have hlist : (s.doc.extract 0 a ++ (s.doc.extract a b).map G ++ s.doc.extract b s.doc.size).toList.map gkey
      = s.doc.toList.map gkey := by
    simp only [Array.toList_append, Array.toList_map, Array.toList_extract, List.extract_eq_take_drop,
      List.map_append, List.map_map]
    have : (gkey ∘ G) = gkey := funext hG
    rw [this, ← List.map_append, ← List.map_append]
    congr 1
    have e1 : List.take (s.doc.size - b) (List.drop b s.doc.toList) = List.drop b s.doc.toList := by
      apply List.take_of_length_le; simp
    have e2 : List.drop b s.doc.toList = List.drop (b - a) (List.drop a s.doc.toList) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e1, e2, List.append_assoc, List.take_append_drop]
    simp
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have hsize : (s.doc.extract 0 a ++ (s.doc.extract a b).map G ++ s.doc.extract b s.doc.size).size = s.doc.size := by
    have := congrArg List.length hlist
    simp at this ⊢
    omega
  simp only [hsize]
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro g hg
    have hg' : gkey g ∈ (s.doc.extract 0 a ++ (s.doc.extract a b).map G ++ s.doc.extract b s.doc.size).toList.map gkey :=
      List.mem_map_of_mem (Array.mem_def.mp hg)
    rw [hlist] at hg'
    obtain ⟨g', hm, e⟩ := List.mem_map.mp hg'
    have : g.char = g'.char := by simp only [gkey, Prod.mk.injEq] at e; exact e.1.symm
    rw [this]; exact h6 g' (Array.mem_def.mpr hm)
  · rw [uniform_iff] at h7 ⊢
    rw [uniform_key _ _ hlist]; exact h7

private theorem setStyle_key (s : Style) (kind : String) (v : Bool) : pkey (setStyle s kind v) = pkey s := by
  unfold setStyle
  repeat' split
  all_goals rfl

private theorem format_sound (e n : State) (kind : String) (he : e.sound = true)
    (h : e.format kind = .ok n) : n.sound = true := by
  unfold State.format checkRange at h
  have hw := now_wf e he
  peel h
  all_goals cases h
  · exact sound_with_now e _ he (wf_same e.now _ hw rfl rfl rfl (fun _ h => h) (fun _ h => h))
  · apply commit_sound e _ he
    have hb := (snap_wf_iff e.now).mp hw
    exact wf_restyle e.now _ _ _ _ hw hb.1 hb.2.1 (by intro g; simp [gkey, setStyle_key])


private theorem resize_sound (e n : State) (bigger : Bool) (he : e.sound = true)
    (h : e.resize bigger = .ok n) : n.sound = true := by
  unfold State.resize checkRange at h
  have hw := now_wf e he
  peel h
  all_goals cases h
  · exact sound_with_now e _ he (wf_same e.now _ hw rfl rfl rfl (fun _ h => h) (fun _ h => h))
  · apply commit_sound e _ he
    have hb := (snap_wf_iff e.now).mp hw
    exact wf_restyle e.now _ _ _ _ hw hb.1 hb.2.1 (by intro g; cases g; rfl)

private theorem mapM_key {κ : Type} (key : Glyph → κ) (f : Glyph → Except String Glyph)
    (hf : ∀ a b, f a = .ok b → key b = key a) :
    ∀ (l l' : List Glyph), l.mapM f = .ok l' → l'.map key = l.map key := by
  intro l
  induction l with
  | nil => intro l' h; simp [pure, Except.pure] at h; subst h; rfl
  | cons a t ih =>
    intro l' h
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · cases h
        simp [hf _ _ ‹f a = Except.ok _›, ih _ ‹_›]

private theorem arr_mapM_key {κ : Type} (key : Glyph → κ) (f : Glyph → Except String Glyph)
    (hf : ∀ a b, f a = .ok b → key b = key a) (xs ys : Document) (h : xs.mapM f = .ok ys) :
    ys.toList.map key = xs.toList.map key := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : xs.toList.mapM f with
  | error m => simp [hm, Functor.map, Except.map] at h
  | ok l =>
    simp [hm, Functor.map, Except.map] at h
    subst h
    exact mapM_key key f hf _ _ hm

private theorem splice_map_key {κ : Type} (key : Glyph → κ) (d mid : Document) (a b : Nat) (hab : a ≤ b)
    (hmid : mid.toList.map key = (d.extract a b).toList.map key) :
    (d.extract 0 a ++ mid ++ d.extract b d.size).toList.map key = d.toList.map key := by
  simp only [Array.toList_append, List.map_append, hmid]
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  rw [← List.map_append, ← List.map_append]
  congr 1
  have e1 : List.take (d.size - b) (List.drop b d.toList) = List.drop b d.toList := by
    apply List.take_of_length_le; simp
  have e2 : List.drop b d.toList = List.drop (b - a) (List.drop a d.toList) := by
    rw [List.drop_drop]; congr 1; omega
  rw [e1, e2, List.append_assoc, List.take_append_drop]
  simp

private theorem wf_splice_mid (s : Snapshot) (mid : Document) (a b : Nat) (st : Style)
    (hs : s.wellFormed = true) (hab : a ≤ b)
    (hmid : mid.toList.map gkey = (s.doc.extract a b).toList.map gkey) :
    ({ s with doc := s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size, typing := st } : Snapshot).wellFormed = true := by
  have hlist := splice_map_key gkey s.doc mid a b hab hmid
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  have hsize : (s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size).size = s.doc.size := by
    have := congrArg List.length hlist
    simpa using this
  simp only [hsize]
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro g hg
    have hg' : gkey g ∈ (s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size).toList.map gkey :=
      List.mem_map_of_mem (Array.mem_def.mp hg)
    rw [hlist] at hg'
    obtain ⟨g', hm, e⟩ := List.mem_map.mp hg'
    have : g.char = g'.char := by simp only [gkey, Prod.mk.injEq] at e; exact e.1.symm
    rw [this]; exact h6 g' (Array.mem_def.mpr hm)
  · rw [uniform_iff] at h7 ⊢
    rw [uniform_key _ _ hlist]; exact h7

private theorem wf_splice_norm (s : Snapshot) (mid : Document) (a b : Nat) (st : Style)
    (hs : s.wellFormed = true) (hab : a ≤ b)
    (hmid : mid.toList.map (·.char) = (s.doc.extract a b).toList.map (·.char)) :
    ({ s with doc := normalizeParagraphs (s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size), typing := st } : Snapshot).wellFormed = true := by
  have hlist := splice_map_key (·.char) s.doc mid a b hab hmid
  have hw := (snap_wf_iff s).mp hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  have hsize : (s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size).size = s.doc.size := by
    have := congrArg List.length hlist
    simpa using this
  apply wf_mk _ _ rfl
  · exact h1
  · rw [hsize]; exact h2
  · rw [hsize]; exact h3
  · rw [hsize]; exact h4
  · rw [hsize]; exact h5
  · intro g hg
    have hg' : g.char ∈ (s.doc.extract 0 a ++ mid ++ s.doc.extract b s.doc.size).toList.map (·.char) :=
      List.mem_map_of_mem (Array.mem_def.mp hg)
    rw [hlist] at hg'
    obtain ⟨g', hm, e⟩ := List.mem_map.mp hg'
    rw [← e]; exact h6 g' (Array.mem_def.mpr hm)

private theorem inlinePatch_key (st st' : Style) (p : Lean.Json) (h : inlinePatch st p = .ok st') :
    pkey st' = pkey st := by
  unfold inlinePatch at h
  peel h
  all_goals (cases h; rfl)

private theorem setInline_sound (e n : State) (p : Lean.Json) (he : e.sound = true)
    (h : e.setInline p = .ok n) : n.sound = true := by
  unfold State.setInline at h
  have hw := now_wf e he
  have hb := (snap_wf_iff e.now).mp hw
  peel h
  all_goals
    cases h
    apply commit_sound e _ he
    apply wf_splice_mid e.now _ _ _ _ hw hb.1
    apply arr_mapM_key gkey _ ?_ _ _ ‹Array.mapM _ _ = Except.ok _›
    intro a b hab
    repeat (split at hab <;> try (simp at hab; done))
    cases hab
    simp [gkey, inlinePatch_key _ _ _ ‹inlinePatch _ _ = Except.ok _›]

private theorem setParagraph_sound (e n : State) (p : Lean.Json) (he : e.sound = true)
    (h : e.setParagraph p = .ok n) : n.sound = true := by
  unfold State.setParagraph at h
  have hw := now_wf e he
  have hb := (snap_wf_iff e.now).mp hw
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last hb.1 hb.2.1
  peel h
  all_goals
    cases h
    apply commit_sound e _ he
    apply wf_splice_norm e.now _ _ _ _ hw hr.1
    apply arr_mapM_key (·.char) _ ?_ _ _ ‹Array.mapM _ _ = Except.ok _›
    intro a b hab
    repeat (split at hab <;> try (simp at hab; done))
    cases hab
    rfl

private theorem setList_sound (e n : State) (kind : String) (he : e.sound = true)
    (h : e.setList kind = .ok n) : n.sound = true := by
  unfold State.setList at h
  have hw := now_wf e he
  have hb := (snap_wf_iff e.now).mp hw
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last hb.1 hb.2.1
  peel h
  all_goals
    cases h
    apply commit_sound e _ he
    apply wf_splice_norm e.now _ _ _ _ hw hr.1
    apply arr_mapM_key (·.char) _ ?_ _ _ ‹Array.mapM _ _ = Except.ok _›
    intro a b hab
    cases hab
    rfl

private theorem restyleMarked_sound (name : String) (p : Lean.Json) (l : List Annotation) :
    ∀ (s n : State), s.sound = true → restyleMarked name p l s = .ok n → n.sound = true := by
  induction l with
  | nil => intro s n hs h; simp [restyleMarked, pure, Except.pure] at h; subst h; exact hs
  | cons m t ih =>
    intro s n hs h
    unfold restyleMarked at h
    split at h
    · peel h
      all_goals
        have h1 := select_sound _ _ _ _ hs ‹State.select _ _ _ = Except.ok _›
        have h2 := setInline_sound _ _ _ h1 ‹State.setInline _ _ = Except.ok _›
        first
          | exact ih _ _ (setParagraph_sound _ _ _ h2 ‹State.setParagraph _ _ = Except.ok _›) h
          | exact ih _ _ h2 h
    · exact ih _ _ hs h

private theorem defineStyle_sound (e n : State) (j : Lean.Json) (he : e.sound = true)
    (h : e.defineStyle j = .ok n) : n.sound = true := by
  unfold State.defineStyle at h
  have hw := now_wf e he
  peel h
  all_goals
    cases h
    have hr := ‹restyleMarked _ _ _ _ = Except.ok _›
    have h0 := fun hs => restyleMarked_sound _ _ _ _ _ hs hr
    have h0 := h0 (sound_with_now e _ he (wf_same e.now _ hw rfl rfl rfl (fun _ h => h) (fun _ h => h)))
    have h1 := select_sound _ _ _ _ h0 ‹State.select _ _ _ = Except.ok _›
    exact commit_sound e _ he (now_wf _ h1)

private theorem replaceEach_sound (orig : Document) (r : String) (q : Nat) (l : List Nat) :
    ∀ (s n : State), s.sound = true → replaceEach orig r q l s = .ok n → n.sound = true := by
  induction l with
  | nil => intro s n hs h; simp [replaceEach, pure, Except.pure] at h; subst h; exact hs
  | cons m t ih =>
    intro s n hs h
    unfold replaceEach at h
    peel h
    exact ih _ _ (replaceRich_sound _ _ _ _ _ hs ‹State.replaceRich _ _ _ _ = Except.ok _›) h

private theorem replaceFound_sound (e n : State) (found : Array Nat) (r : String) (q : Nat) (he : e.sound = true)
    (h : e.replaceFound found r q = .ok n) : n.sound = true := by
  unfold State.replaceFound at h
  peel h
  all_goals
    cases h
    have h0 := replaceEach_sound _ _ _ _ _ _ he ‹replaceEach _ _ _ _ _ = Except.ok _›
    have h1 := select_sound _ _ _ _ h0 ‹State.select _ _ _ = Except.ok _›
    exact commit_sound e _ he (now_wf _ h1)

private theorem replaceAll_sound (e n : State) (q r : String) (cs : Bool) (k : Nat) (he : e.sound = true)
    (h : e.replaceAll q r cs = .ok (n, k)) : n.sound = true := by
  unfold State.replaceAll at h
  cases hf : findMatches e.now.doc q cs with
  | error m => simp [hf, bind, Except.bind] at h
  | ok found =>
    simp only [hf, bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure] at h; cases h; exact he
    · cases hc : checkText (normalizeNewlines r) with
      | error m => simp [hc] at h
      | ok u =>
        simp only [hc] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases hr : e.replaceFound found (normalizeNewlines r) (normalizeNewlines q).length with
          | error m => simp [hr] at h
          | ok v =>
            simp only [hr, pure, Except.pure] at h
            cases h
            exact replaceFound_sound _ _ _ _ _ he hr

private theorem findPattern_sound (e n : State) (q : String) (cs ww wc bw : Bool) (x : Bool × Nat) (he : e.sound = true)
    (h : e.findPattern q cs ww wc bw = .ok (n, x)) : n.sound = true := by
  unfold State.findPattern at h
  peel h
  all_goals (try (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first
    | exact he
    | exact select_sound _ _ _ _ he ‹State.select _ _ _ = Except.ok _›

private theorem replacePattern_sound (e n : State) (q r : String) (cs ww wc : Bool) (k : Nat) (he : e.sound = true)
    (h : e.replacePattern q r cs ww wc = .ok (n, k)) : n.sound = true := by
  unfold State.replacePattern at h
  peel h
  all_goals cases h
  all_goals first
    | exact he
    | exact replace_sound _ _ _ _ _ he ‹State.replace _ _ _ _ = Except.ok _›

private theorem replaceRanges_sound (orig : Document) (r : String) (l : List (Nat × Nat)) :
    ∀ (s n : State), s.sound = true → replaceRanges orig r l s = .ok n → n.sound = true := by
  induction l with
  | nil => intro s n hs h; simp [replaceRanges, pure, Except.pure] at h; subst h; exact hs
  | cons m t ih =>
    intro s n hs h
    unfold replaceRanges at h
    peel h
    exact ih _ _ (replaceRich_sound _ _ _ _ _ hs ‹State.replaceRich _ _ _ _ = Except.ok _›) h

private theorem replaceAllPattern_sound (e n : State) (q r : String) (cs ww wc : Bool) (k : Nat) (he : e.sound = true)
    (h : e.replaceAllPattern q r cs ww wc = .ok (n, k)) : n.sound = true := by
  unfold State.replaceAllPattern at h
  peel h
  all_goals (repeat (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first
    | exact he
    | (have h0 := replaceRanges_sound _ _ _ _ _ he ‹replaceRanges _ _ _ _ = Except.ok _›
       have h1 := select_sound _ _ _ _ h0 ‹State.select _ _ _ = Except.ok _›
       exact commit_sound e _ he (now_wf _ h1))

private theorem patternMatches_real (doc : Document) (cs ww : Bool) (pat : List Pat) :
    ∀ (fuel i : Nat) (found : Array (Nat × Nat)),
      (∀ m ∈ found, m.1 < m.2 ∧ m.2 ≤ doc.size ∧ matchEnd doc cs pat m.1 = some m.2 ∧ (ww = true → wholeWord doc m.1 m.2 = true)) →
      ∀ m ∈ patternMatches doc cs ww pat fuel i found,
        m.1 < m.2 ∧ m.2 ≤ doc.size ∧ matchEnd doc cs pat m.1 = some m.2 ∧ (ww = true → wholeWord doc m.1 m.2 = true) := by
  intro fuel
  induction fuel with
  | zero => intro i found h; unfold patternMatches; exact h
  | succ k ih =>
    intro i found h
    unfold patternMatches
    split
    · rename_i j hj
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc
        apply ih
        intro m hm
        rcases Array.mem_push.mp hm with hm | rfl
        · exact h m hm
        · refine ⟨hc.1.1, hc.1.2, hj, ?_⟩
          intro hw
          rcases hc.2 with h2 | h2
          · rw [hw] at h2; cases h2
          · exact h2
      · exact ih _ _ h
    · exact ih _ _ h

theorem pattern_search_reports_only_real_matches : Spec.pattern_search_reports_only_real_matches := by
  intro doc query cs ww wc found h
  unfold searchPattern at h
  peel h
  all_goals cases h
  all_goals exact patternMatches_real doc cs ww _ _ _ _ (by intro m hm; simp at hm)

private theorem setInline_size (e n : State) (p : Lean.Json) (he : e.sound = true)
    (h : e.setInline p = .ok n) : n.now.doc.size = e.now.doc.size := by
  unfold State.setInline at h
  have hb := (snap_wf_iff e.now).mp (now_wf e he)
  peel h
  all_goals
    cases h
    rw [commit_now]
    have hy := ‹Array.mapM _ _ = Except.ok _›
    have hm := arr_mapM_key (fun g : Glyph => g.char) _ (by
      intro a b hab
      repeat (split at hab <;> try (simp at hab; done))
      cases hab
      rfl) _ _ hy
    have := congrArg List.length (splice_map_key (fun g : Glyph => g.char) e.now.doc _ e.now.first e.now.last hb.1 hm)
    simpa using this

private theorem setParagraph_size (e n : State) (p : Lean.Json) (he : e.sound = true)
    (h : e.setParagraph p = .ok n) : n.now.doc.size = e.now.doc.size := by
  unfold State.setParagraph at h
  have hb := (snap_wf_iff e.now).mp (now_wf e he)
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last hb.1 hb.2.1
  peel h
  all_goals
    cases h
    rw [commit_now]
    simp only [normalize_size]
    have hy := ‹Array.mapM _ _ = Except.ok _›
    have hm := arr_mapM_key (fun g : Glyph => g.char) _ (by
      intro a b hab
      repeat (split at hab <;> try (simp at hab; done))
      cases hab
      rfl) _ _ hy
    have := congrArg List.length (splice_map_key (fun g : Glyph => g.char) e.now.doc _ _ _ hr.1 hm)
    simpa using this

private theorem wf_push_mark (s : Snapshot) (keep : Array Annotation) (m : Annotation) (k : Nat)
    (hs : s.wellFormed = true) (hk : ∀ x ∈ keep, x ∈ s.annotations)
    (hm : m.first ≤ m.last ∧ m.last ≤ s.doc.size) :
    ({ s with annotations := keep.push m, nextId := k } : Snapshot).wellFormed = true := by
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hs
  refine ⟨a1, a2, a3, ?_, a5, a6, a7⟩
  intro x hx
  simp only [Array.mem_push] at hx
  rcases hx with hx | rfl
  · exact a4 x (hk x hx)
  · exact hm

private theorem applyNamedStyle_sound (e n : State) (name : String) (he : e.sound = true)
    (h : e.applyNamedStyle name = .ok n) : n.sound = true := by
  unfold State.applyNamedStyle at h
  have hb := (snap_wf_iff e.now).mp (now_wf e he)
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last hb.1 hb.2.1
  by_cases hc : (e.now.first == e.now.last) = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h <;> peel h
  all_goals cases h
  all_goals
    have h1 := setInline_sound _ _ _ he ‹State.setInline _ _ = Except.ok _›
    have z1 := setInline_size _ _ _ he ‹State.setInline _ _ = Except.ok _›
  all_goals first
    | exact commit_sound e _ he (now_wf _ h1)
    | exact commit_sound e _ he (now_wf _ (setParagraph_sound _ _ _ h1 ‹State.setParagraph _ _ = Except.ok _›))
    | (apply commit_sound e _ he
       apply wf_push_mark _ _ _ _ (now_wf _ h1) (fun x hx => (Array.mem_filter.mp hx).1)
       simp only [z1]; first | exact ⟨hb.1, hb.2.1⟩ | exact hr)
    | (have h2 := setParagraph_sound _ _ _ h1 ‹State.setParagraph _ _ = Except.ok _›
       have z2 := setParagraph_size _ _ _ h1 ‹State.setParagraph _ _ = Except.ok _›
       apply commit_sound e _ he
       apply wf_push_mark _ _ _ _ (now_wf _ h2) (fun x hx => (Array.mem_filter.mp hx).1)
       simp only [z2, z1]; first | exact ⟨hb.1, hb.2.1⟩ | exact hr)

private theorem pasteStyle_sound (e n : State) (p : Lean.Json) (he : e.sound = true)
    (h : e.pasteStyle p = .ok n) : n.sound = true := by
  unfold State.pasteStyle at h
  peel h
  cases h
  have h1 := setInline_sound _ _ _ he ‹State.setInline _ _ = Except.ok _›
  exact commit_sound e _ he (now_wf _ (setParagraph_sound _ _ _ h1 ‹State.setParagraph _ _ = Except.ok _›))

private theorem select_doc (e n : State) (a b : Nat) (h : e.select a b = .ok n) : n.now.doc = e.now.doc := by
  unfold State.select at h; peel h; all_goals (cases h; rfl)

private theorem wf_marks (s : Snapshot) (keep : Array Annotation) (t : Style) (k : Nat)
    (hs : s.wellFormed = true) (hk : ∀ x ∈ keep, x.first ≤ x.last ∧ x.last ≤ s.doc.size) :
    ({ s with annotations := keep, typing := t, nextId := k } : Snapshot).wellFormed = true := by
  rw [snap_wf_iff] at hs ⊢
  obtain ⟨a1, a2, a3, _, a5, a6, a7⟩ := hs
  exact ⟨a1, a2, a3, hk, a5, a6, a7⟩

private theorem restyleTracked_sound (e n : State) (f : Style → Except String Style) (he : e.sound = true)
    (h : e.restyleTracked f = .ok n) : n.sound = true := by
  unfold State.restyleTracked at h
  peel h
  all_goals cases h
  all_goals
    have s1 := replaceRich_sound _ _ _ _ _ he ‹State.replaceRich _ _ _ _ = Except.ok _›
    have s2 := select_sound _ _ _ _ s1 ‹State.select _ _ _ = Except.ok _›
    exact commit_sound e _ he (now_wf _ s2)

private theorem formatTracked_sound (e n : State) (k : String) (he : e.sound = true)
    (h : e.formatTracked k = .ok n) : n.sound = true := by
  unfold State.formatTracked at h
  peel h
  all_goals exact restyleTracked_sound _ _ _ he h

/-- Joining a run of typing keeps every tracked change inside the document. -/
private theorem joinTyping_bounds (revisions : Array Revision) (author : String) (size : Nat)
    (h : ∀ r ∈ revisions, r.first ≤ r.last ∧ r.last ≤ size) :
    ∀ r ∈ joinTyping revisions author, r.first ≤ r.last ∧ r.last ≤ size := by
  unfold joinTyping
  split
  · rename_i earlier newest he hn
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have h1 := h earlier (Array.mem_of_getElem? he)
      have h2 := h newest (Array.mem_of_getElem? hn)
      intro r hr
      rcases Array.mem_push.mp hr with hr | rfl
      · exact h r (by
          have := List.mem_of_mem_take (List.mem_toArray.mp hr)
          exact Array.mem_toList_iff.mp this)
      · simp only; omega
    · exact h
  · exact h

private theorem stampRevisions_sound (e n : State) (a d : String) (he : e.sound = true)
    (h : e.stampRevisions a d = .ok n) : n.sound = true := by
  unfold State.stampRevisions at h
  peel h
  all_goals cases h
  all_goals
    apply sound_with_now e _ he
    have hw := now_wf e he
    rw [snap_wf_iff] at hw ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw
    refine ⟨a1, a2, a3, a4, ?_, a6, a7⟩
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hr
    have := joinTyping_bounds _ a _ a5 x hx
    split <;> exact this

private theorem headingRange_bounds (doc : Document) (p q : Nat) (h : p ≤ q) :
    (headingRange doc p q).1 ≤ (headingRange doc p q).2 ∧ (headingRange doc p q).2 ≤ q := by
  unfold headingRange
  by_cases hc : (q > p && (doc.getD (q - 1) default).char == '\n') = true
  · have hq : q > p := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
    simp only [hc, ↓reduceIte]; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega

private theorem applyBuiltInStyle_sound (e n : State) (name : String) (he : e.sound = true)
    (h : e.applyBuiltInStyle name = .ok n) : n.sound = true := by
  unfold State.applyBuiltInStyle at h
  have hb := (snap_wf_iff e.now).mp (now_wf e he)
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last hb.1 hb.2.1
  have hh := headingRange_bounds e.now.doc _ _ hr.1
  peel h
  all_goals cases h
  all_goals
    have s1 := select_sound _ _ _ _ he ‹State.select e _ _ = Except.ok _›
    have d1 := select_doc _ _ _ _ ‹State.select e _ _ = Except.ok _›
    have s2 := setInline_sound _ _ _ s1 ‹State.setInline _ _ = Except.ok _›
    have d2 := setInline_size _ _ _ s1 ‹State.setInline _ _ = Except.ok _›
    have s3 := setParagraph_sound _ _ _ s2 ‹State.setParagraph _ _ = Except.ok _›
    have d3 := setParagraph_size _ _ _ s2 ‹State.setParagraph _ _ = Except.ok _›
    have s4 := select_sound _ _ _ _ s3 ‹State.select _ e.now.first e.now.last = Except.ok _›
    have d4 := select_doc _ _ _ _ ‹State.select _ e.now.first e.now.last = Except.ok _›
    have old := ((snap_wf_iff _).mp (now_wf _ s4)).2.2.2.1
    apply commit_sound e _ he
    apply wf_marks _ _ _ _ (now_wf _ s4)
    intro x hx
    (try split at hx) <;> first
      | exact old x (Array.mem_filter.mp hx).1
      | (rcases Array.mem_push.mp hx with hx | rfl
         · exact old x (Array.mem_filter.mp hx).1
         · refine ⟨hh.1, ?_⟩
           show (headingRange _ _ _).2 ≤ Array.size _
           rw [d4, d3, d2, d1]; omega)

private theorem replyToComment_sound (e n : State) (id : Nat) (t : String) (he : e.sound = true)
    (h : e.replyToComment id t = .ok n) : n.sound = true := by
  unfold State.replyToComment at h
  peel h
  all_goals cases h
  all_goals
    have s1 := select_sound _ _ _ _ he ‹State.select e _ _ = Except.ok _›
    have s2 := annotate_sound _ _ _ s1 ‹State.annotate _ _ = Except.ok _›
    have s3 := select_sound _ _ _ _ s2 ‹State.select _ e.now.first e.now.last = Except.ok _›
    exact commit_sound e _ he (now_wf _ s3)

private theorem resolveComment_sound (e n : State) (id : Nat) (r : Bool) (he : e.sound = true)
    (h : e.resolveComment id r = .ok n) : n.sound = true := by
  unfold State.resolveComment at h
  peel h
  all_goals cases h
  all_goals
    have old := ((snap_wf_iff _).mp (now_wf e he)).2.2.2.1
    apply commit_sound e _ he
    apply wf_marks e.now _ e.now.typing e.now.nextId (now_wf e he)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hx
    have hb := old a ha
    split <;> exact hb

private theorem setImage_sound (e n : State) (id : Nat) (j : Lean.Json) (he : e.sound = true)
    (h : e.setImage id j = .ok n) : n.sound = true := by
  unfold State.setImage at h
  peel h
  all_goals cases h
  all_goals
    have old := ((snap_wf_iff _).mp (now_wf e he)).2.2.2.1
    apply commit_sound e _ he
    apply wf_marks e.now _ e.now.typing e.now.nextId (now_wf e he)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hx
    have hb := old a ha
    split
    · rename_i hv _ _
      rcases a with ⟨_, _, _, _, _, _, _, _⟩
      first
        | exact hb
        | (have hm := old _ (Array.mem_of_find?_eq_some ‹_›); exact hm)
    · exact hb

private theorem editAll_sound : ∀ (l : List (Nat × Nat × Nat)) (e n : State), e.sound = true →
    e.editAll l = .ok n → n.sound = true
  | [], e, n, he, h => by
    simp only [State.editAll, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact he
  | (a, b, k) :: rest, e, n, he, h => by
    simp only [State.editAll, bind, Except.bind] at h
    split at h
    · simp at h
    · exact editAll_sound rest _ n (replaceRich_sound _ _ _ _ _ he ‹_›) h

private theorem tableEdit_sound (e n : State) (action : String) (j : Lean.Json) (he : e.sound = true)
    (h : e.tableEdit action j = .ok n) : n.sound = true := by
  unfold State.tableEdit at h
  peel h
  all_goals try (split at h <;> try (simp at h; done))
  all_goals cases h
  all_goals
    have hn := editAll_sound _ _ _ he ‹State.editAll _ _ = Except.ok _›
    have hm := select_sound _ _ _ _ hn ‹State.select _ _ _ = Except.ok _›
    apply commit_sound e _ he
  · exact now_wf _ hm
  · have old := ((snap_wf_iff _).mp (now_wf _ hm)).2.2.2.1
    apply wf_marks _ _ _ _ (now_wf _ hm)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hx
    split
    · have hv := ‹validateAnnotation _ _ = Except.ok _›
      exact Classical.byContradiction fun hr => by
        simp [validateAnnotation, checkRange_rejects _ _ _ hr] at hv
    · exact old a ha

private theorem removeComment_sound (e n : State) (id : Nat) (he : e.sound = true)
    (h : e.removeComment id = .ok n) : n.sound = true := by
  unfold State.removeComment at h
  peel h
  all_goals cases h
  all_goals exact commit_sound e _ he (wf_same e.now _ (now_wf e he) rfl rfl rfl
      (fun m hm => (Array.mem_filter.mp hm).1) (fun _ h => h))

private theorem placeMarks_fit (doc : Document) (start base : Nat) (all : Array Annotation) :
    ∀ (l : List Annotation) (k : Nat) (placed out : Array Annotation),
      (∀ x ∈ placed, x.first ≤ x.last ∧ x.last ≤ doc.size) →
      placeMarks doc start base all l k placed = .ok out →
      ∀ x ∈ out, x.first ≤ x.last ∧ x.last ≤ doc.size := by
  intro l
  induction l with
  | nil => intro k placed out hp h; simp [placeMarks, pure, Except.pure] at h; subst h; exact hp
  | cons m t ih =>
    intro k placed out hp h
    unfold placeMarks at h
    by_cases hfit : (start + m.first ≤ start + m.last ∧ start + m.last ≤ doc.size)
    · peel h
      all_goals first | exact ih _ _ _ hp h | skip
      all_goals
        refine ih _ _ _ ?_ h
        intro x hx
        rcases Array.mem_push.mp hx with hx | rfl
        · exact hp x hx
        · exact hfit
    · exfalso
      simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · omega
      · cases h

private theorem pasteStructured_sound (e n : State) (a b : Nat) (d : Document) (ms : Array Annotation)
    (he : e.sound = true) (h : e.pasteStructured a b d ms = .ok n) : n.sound = true := by
  unfold State.pasteStructured at h
  peel h
  all_goals cases h
  all_goals
    have s1 := pasteRich_sound _ _ _ _ _ he ‹State.pasteRich _ _ _ _ = Except.ok _›
    apply commit_sound e _ he
    apply wf_marks _ _ _ _ (now_wf _ s1)
    exact placeMarks_fit _ _ _ _ _ _ _ _ ((snap_wf_iff _).mp (now_wf _ s1)).2.2.2.1 ‹placeMarks _ _ _ _ _ _ _ = Except.ok _›

private theorem updateField_sound (s n : State) (id : Nat) (ps : Array Nat) (hs : s.sound = true)
    (h : s.updateField id ps = .ok n) : n.sound = true := by
  unfold State.updateField at h
  peel h
  all_goals cases h
  all_goals first
    | exact hs
    | (have hr := ‹State.replaceRich _ _ _ _ = Except.ok _›
       obtain ⟨h1, h2, _, _, rfl⟩ := replaceRich_eq _ _ _ _ _ hr
       have hc := replaceRich_sound _ _ _ _ _ hs hr
       apply sound_with_now _ _ hc
       apply wf_push_mark _ _ _ _ (now_wf _ hc) (fun x hx => (Array.mem_filter.mp hx).1)
       have hz := fun added => splice_size s.now _ _ added h1 h2
       simp only [commit_now, hz]
       have hl : ∀ t : String, t.toList.length = t.length := fun t => by
         first | exact String.length_toList | simp | rfl | simp [String.length]
       simp [textDocument, hl])

private theorem updateEach_sound (ps : Array Nat) (l : List Nat) :
    ∀ (s n : State), s.sound = true → updateEach ps l s = .ok n → n.sound = true := by
  induction l with
  | nil => intro s n hs h; simp [updateEach, pure, Except.pure] at h; subst h; exact hs
  | cons m t ih =>
    intro s n hs h
    unfold updateEach at h
    peel h
    exact ih _ _ (updateField_sound _ _ _ _ hs ‹State.updateField _ _ _ = Except.ok _›) h

private theorem updateFields_sound (e n : State) (ps : Array Nat) (he : e.sound = true)
    (h : e.updateFields ps = .ok n) : n.sound = true := by
  unfold State.updateFields at h
  peel h
  all_goals
    cases h
    exact commit_sound e _ he (now_wf _ (updateEach_sound _ _ _ _ he ‹updateEach _ _ _ = Except.ok _›))

private theorem mem_extract (d : Document) (i j : Nat) (g : Glyph) (hg : g ∈ d.extract i j) : g ∈ d := by
  have hg' : g ∈ (d.extract i j).toList := Array.mem_def.mp hg
  simp only [Array.toList_extract, List.extract_eq_take_drop] at hg'
  exact Array.mem_def.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hg'))

private theorem digit_allowed (c : Char) (h : c.isDigit = true) : allowedChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have : 48 ≤ c.toNat := h.1
  simp [allowedChar]; omega

private theorem prefix_allowed (kind : String) (number : Nat) (st : Style) :
    ∀ g ∈ textDocument (if kind == "bullet" then "•\t" else if kind == "number" then toString number ++ ".\t" else "") st,
      allowedChar g.char = true := by
  intro g hg
  simp only [textDocument, Array.mem_map, List.mem_toArray] at hg
  obtain ⟨c, hc, rfl⟩ := hg
  split at hc
  · simp at hc; rcases hc with rfl | rfl <;> rfl
  · split at hc
    · simp only [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · have : c ∈ Nat.toDigits 10 number := by
          have e : (toString number).toList = Nat.toDigits 10 number := Nat.toList_repr
          rw [← e]; exact hc
        exact digit_allowed c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) this)
      · simp at hc; rcases hc with rfl | rfl <;> rfl
    · simp at hc

private theorem listLine_allowed (slice : Document) (kind : String) (typing : Style) (start stop number : Nat)
    (hs : ∀ g ∈ slice, allowedChar g.char = true) :
    ∀ g ∈ listLine slice kind typing start stop number, allowedChar g.char = true := by
  intro g hg
  simp only [listLine] at hg
  split at hg
  · simp only [Array.mem_push, Array.mem_append, Array.mem_map] at hg
    rcases hg with (hg | ⟨g0, hg0, rfl⟩) | rfl
    · exact prefix_allowed kind number _ g hg
    · exact hs g0 (mem_extract _ _ _ _ (mem_extract _ _ _ _ hg0))
    · rfl
  · simp only [Array.mem_append, Array.mem_map] at hg
    rcases hg with hg | ⟨g0, hg0, rfl⟩
    · exact prefix_allowed kind number _ g hg
    · exact hs g0 (mem_extract _ _ _ _ (mem_extract _ _ _ _ hg0))

private theorem listLines_allowed (slice : Document) (kind : String) (typing : Style)
    (hs : ∀ g ∈ slice, allowedChar g.char = true) (fuel : Nat) :
    ∀ (i number : Nat) (changed : Document), (∀ g ∈ changed, allowedChar g.char = true) →
      ∀ g ∈ listLines slice kind typing fuel i number changed, allowedChar g.char = true := by
  induction fuel with
  | zero => intro i number changed hc; simpa [listLines] using hc
  | succ f ih =>
    intro i number changed hc
    have step : ∀ g ∈ changed ++ listLine slice kind typing i (lineEnd slice i) number, allowedChar g.char = true := by
      intro g hg
      simp only [Array.mem_append] at hg
      rcases hg with hg | hg
      · exact hc g hg
      · exact listLine_allowed slice kind typing _ _ _ hs g hg
    unfold listLines
    simp only
    split
    · exact step
    · exact ih _ _ _ step

private theorem makeList_sound (e n : State) (kind : String) (he : e.sound = true)
    (h : e.makeList kind = .ok n) : n.sound = true := by
  unfold State.makeList at h
  have hw := now_wf e he
  have hb := (snap_wf_iff e.now).mp hw
  obtain ⟨b1, b2, b3, _, _, b6, _⟩ := hb
  have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last b1 b2
  by_cases hc : (e.now.first == e.now.last) = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h <;> peel h
  all_goals
    cases h
    have hempty := ‹(_ && _ && _) = true›
    have hcap := ‹¬ _ > maxCharacters›
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hempty
    simp only [maxCharacters] at hcap
    apply commit_sound e _ he
    apply wf_mk _ _ rfl
    · simp
    · simp only [Array.size_append, Array.size_extract] at hcap ⊢; omega
    · simp only [Array.size_append, Array.size_extract] at hcap ⊢; omega
    · intro m hm; simp [hempty.1.1] at hm
    · intro r hr'; simp [hempty.1.2] at hr'
    · intro g hg
      simp only [Array.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact b6 g (mem_extract _ _ _ _ hg)
      · exact listLines_allowed _ _ _ (fun g hg => b6 g (mem_extract _ _ _ _ hg)) _ _ _ _ (by simp) g hg
      · exact b6 g (mem_extract _ _ _ _ hg)

private theorem newDocument_sound (e : State) : e.newDocument.sound = true := by
  simp [State.newDocument, State.markSaved, State.sound, State.wellFormed, State.historyWellFormed, Snapshot.wellFormed, paragraphsUniform]

private theorem setPreferences_sound (e n : State) (j : Lean.Json) (he : e.sound = true)
    (h : e.setPreferences j = .ok n) : n.sound = true := by
  unfold State.setPreferences at h
  peel h
  all_goals (cases h; exact sound_of_eq e _ he rfl rfl)

private theorem applyCommand_sound (e n : State) (c : Command) (x : Extras) (he : e.sound = true)
    (hc : c.opensFile = false) (h : e.applyCommand c = .ok (n, x)) : n.sound = true := by
  cases c with
  | newDocument  =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact newDocument_sound e)
  | markSaved  =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact markSaved_sound e he)
  | setPreferences p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setPreferences_sound _ _ _ he ‹State.setPreferences _ _ = Except.ok _›)
  | configureFonts p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact sound_of_eq e _ he rfl rfl)
  | configureDictionary p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact sound_of_eq e _ he rfl rfl)
  | select a b =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact select_sound _ _ _ _ he ‹State.select _ _ _ = Except.ok _›)
  | find q cs bw =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact findText_sound _ _ _ _ _ _ he ‹State.findText _ _ _ _ = Except.ok _›)
  | replace a b t =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replace_sound _ _ _ _ _ he ‹State.replace _ _ _ _ = Except.ok _›)
  | findPattern q cs ww wc bw =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact findPattern_sound _ _ _ _ _ _ _ _ he ‹State.findPattern _ _ _ _ _ _ = Except.ok _›)
  | replacePattern q r cs ww wc =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replacePattern_sound _ _ _ _ _ _ _ _ he ‹State.replacePattern _ _ _ _ _ _ = Except.ok _›)
  | replaceAllPattern q r cs ww wc =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replaceAllPattern_sound _ _ _ _ _ _ _ _ he ‹State.replaceAllPattern _ _ _ _ _ _ = Except.ok _›)
  | typeText a b t =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact typeText_sound _ _ _ _ _ he ‹State.typeText _ _ _ _ = Except.ok _›)
  | pasteRich a b d =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact pasteRich_sound _ _ _ _ _ he ‹State.pasteRich _ _ _ _ = Except.ok _›)
  | replaceMatch q r cs =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replaceMatch_sound _ _ _ _ _ _ he ‹State.replaceMatch _ _ _ _ = Except.ok _›)
  | replaceAll q r cs =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replaceAll_sound _ _ _ _ _ _ he ‹State.replaceAll _ _ _ _ = Except.ok _›)
  | resize b =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact resize_sound _ _ _ he ‹State.resize _ _ = Except.ok _›)
  | format k =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact format_sound _ _ _ he ‹State.format _ _ = Except.ok _›)
  | setInline p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setInline_sound _ _ _ he ‹State.setInline _ _ = Except.ok _›)
  | setParagraph p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setParagraph_sound _ _ _ he ‹State.setParagraph _ _ = Except.ok _›)
  | setList k =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setList_sound _ _ _ he ‹State.setList _ _ = Except.ok _›)
  | makeList k =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact makeList_sound _ _ _ he ‹State.makeList _ _ = Except.ok _›)
  | defineStyle p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact defineStyle_sound _ _ _ he ‹State.defineStyle _ _ = Except.ok _›)
  | applyNamedStyle nm =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact applyNamedStyle_sound _ _ _ he ‹State.applyNamedStyle _ _ = Except.ok _›)
  | pasteStructured a b d ms =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact pasteStructured_sound _ _ _ _ _ _ he ‹State.pasteStructured _ _ _ _ _ = Except.ok _›)
  | replyToComment i t =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact replyToComment_sound _ _ _ _ he ‹State.replyToComment _ _ _ = Except.ok _›)
  | table a j =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact tableEdit_sound _ _ _ _ he ‹State.tableEdit _ _ _ = Except.ok _›)
  | setImage i j =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setImage_sound _ _ _ _ he ‹State.setImage _ _ _ = Except.ok _›)
  | resolveComment i r =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact resolveComment_sound _ _ _ _ he ‹State.resolveComment _ _ _ = Except.ok _›)
  | removeComment i =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact removeComment_sound _ _ _ he ‹State.removeComment _ _ = Except.ok _›)
  | pasteStyle p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact pasteStyle_sound _ _ _ he ‹State.pasteStyle _ _ = Except.ok _›)
  | applyBuiltInStyle nm =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact applyBuiltInStyle_sound _ _ _ he ‹State.applyBuiltInStyle _ _ = Except.ok _›)
  | setPage p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setPage_sound _ _ _ he ‹State.setPage _ _ = Except.ok _›)
  | annotate p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact annotate_sound _ _ _ he ‹State.annotate _ _ = Except.ok _›)
  | removeAnnotation i =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact removeAnnotation_sound _ _ _ he ‹State.removeAnnotation _ _ = Except.ok _›)
  | insertImage cap d w =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertImage_sound _ _ _ _ _ he ‹State.insertImage _ _ _ _ = Except.ok _›)
  | insertTable r k =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertTable_sound _ _ _ _ he ‹State.insertTable _ _ _ = Except.ok _›)
  | insertFootnote t =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertFootnote_sound _ _ _ he ‹State.insertFootnote _ _ = Except.ok _›)
  | insertContents  =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertField_sound _ _ _ _ _ he ‹State.insertField _ _ _ _ = Except.ok _›)
  | insertReference t =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertField_sound _ _ _ _ _ he ‹State.insertField _ _ _ _ = Except.ok _›)
  | insertPageField c ps =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact insertField_sound _ _ _ _ _ he ‹State.insertField _ _ _ _ = Except.ok _›)
  | updateFields ps =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact updateFields_sound _ _ _ he ‹State.updateFields _ _ = Except.ok _›)
  | setTracking b =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact setTracking_sound e _ he)
  | formatTracked k =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact formatTracked_sound _ _ _ he ‹State.formatTracked _ _ = Except.ok _›)
  | setInlineTracked p =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact restyleTracked_sound _ _ _ he ‹State.setInlineTracked _ _ = Except.ok _›)
  | resizeTracked b =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact restyleTracked_sound _ _ _ he ‹State.resizeTracked _ _ = Except.ok _›)
  | stampRevisions a d =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact stampRevisions_sound _ _ _ _ he ‹State.stampRevisions _ _ _ = Except.ok _›)
  | review i acc =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact review_sound _ _ _ _ he ‹State.review _ _ _ = Except.ok _›)
  | undo  =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact undo_sound e he)
  | redo  =>
    simp only [State.applyCommand] at h
    peel h
    all_goals (cases h; exact redo_sound e he)
  | openRtf d => simp [Command.opensFile] at hc
  | openNative d => simp [Command.opensFile] at hc
  | recoverNative d => simp [Command.opensFile] at hc
  | openOdt d => simp [Command.opensFile] at hc
  | openInterchange d => simp [Command.opensFile] at hc

private theorem apply_sound (e n : State) (c : Command) (x : Extras) (he : e.sound = true)
    (hc : c.opensFile = false) (h : e.apply c = .ok (n, x)) : n.sound = true := by
  unfold State.apply at h
  peel h
  all_goals cases h
  all_goals have := applyCommand_sound e _ c _ he hc ‹State.applyCommand _ _ = Except.ok _›
  all_goals first
    | exact this
    | exact sound_of_eq _ _ this rfl rfl

private theorem open_history (e n : State) (c : Command) (x : Extras) (hc : c.opensFile = true)
    (h : e.apply c = .ok (n, x)) : n.history = {} := by
  cases c <;> simp [Command.opensFile] at hc <;>
    simp [State.apply, State.applyCommand, bind, Except.bind, pure, Except.pure, Command.isSetPreferences,
      State.openRtf, State.openNative, State.recoverNative, State.openOdt, State.openInterchange, State.markSaved] at h <;>
    (split at h
     · simp at h
     · simp at h; obtain ⟨rfl, _⟩ := h
       rename_i hq _; split at hq
       · simp at hq
       · cases hq; rfl)

private theorem handle_sound (e next : State) (j reply : Lean.Json) (he : e.sound = true)
    (h : handle e j = .ok (next, reply)) : next.sound = true := by
  unfold handle at h
  cases hr : parseRequest j with
  | error m => simp [hr, bind, Except.bind] at h
  | ok r =>
    cases r with
    | command c =>
      cases ha : e.apply c with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok p =>
        obtain ⟨n, x⟩ := p
        cases hl : checkLimits e n with
        | error m => simp [hr, ha, hl, bind, Except.bind] at h
        | ok u =>
          have hk : reopenCheck n.now = .ok () := by
            cases hk : reopenCheck n.now with
            | error m => exfalso; by_cases hw : n.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
            | ok u => rfl
          by_cases hw : n.wellFormed = true
          · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, _⟩ := h
            cases ho : c.opensFile with
            | false => exact apply_sound e n c x he ho ha
            | true =>
              have hh := open_history e n c x ho ha
              simp [State.sound, State.historyWellFormed, hw, hh]
          · simp [hr, ha, hl, hw, bind, Except.bind] at h
    | query q =>
      cases ha : e.answer q with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok x =>
        cases hl : checkLimits e e with
        | error m => simp [hr, ha, hl, bind, Except.bind, pure, Except.pure] at h
        | ok u =>
          have hk : reopenCheck e.now = .ok () := by
            cases hk : reopenCheck e.now with
            | error m => exfalso; by_cases hw : e.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
            | ok u => rfl
          by_cases hw : e.wellFormed = true
          · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, _⟩ := h
            exact he
          · simp only [State.sound, Bool.and_eq_true] at he
            exact absurd he.1 hw

private theorem step_sound (e : State) (line : String) (he : e.sound = true) : (engineStep e line).1.sound = true := by
  unfold engineStep
  cases hr : engineResult e line with
  | error m => simpa using he
  | ok p =>
    obtain ⟨next, reply⟩ := p
    simp only
    unfold engineResult at hr
    by_cases hs : line.utf8ByteSize > 1200000000
    · simp [hs, bind, Except.bind] at hr
    · by_cases hx : hasHugeExponent line = true
      · simp [hs, hx, bind, Except.bind] at hr
      · cases hj : Lean.Json.parse line with
        | error m => simp [hs, hx, hj, bind, Except.bind] at hr
        | ok j =>
          simp [hs, hx, hj, bind, Except.bind] at hr
          exact handle_sound e next j reply he hr

private theorem fold_sound (lines : List String) :
    ∀ e : State, e.sound = true →
      (lines.foldl (fun e line => (engineStep e line).1) e).sound = true := by
  induction lines with
  | nil => intro e he; simpa using he
  | cons line rest ih =>
    intro e he
    simp only [List.foldl_cons]
    exact ih _ (step_sound e line he)

theorem editing_commands_keep_state_sound : Spec.editing_commands_keep_state_sound := by
  unfold Spec.editing_commands_keep_state_sound
  intro e next c extra he hc h
  exact apply_sound e next c extra he hc h

theorem engine_states_are_sound : Spec.engine_states_are_sound := by
  unfold Spec.engine_states_are_sound
  intro lines
  exact fold_sound lines {} (by
    simp [State.sound, State.wellFormed, State.historyWellFormed, Snapshot.wellFormed, paragraphsUniform])

theorem consistency_check_never_refuses_an_edit : Spec.consistency_check_never_refuses_an_edit := by
  unfold Spec.consistency_check_never_refuses_an_edit
  intro lines c next extra hc h
  have hs := engine_states_are_sound lines
  have hn := editing_commands_keep_state_sound _ _ _ _ hs hc h
  simp only [State.sound, Bool.and_eq_true] at hn
  exact hn.1

private theorem normL_map_char (l : List Glyph) : ∀ b p, (normL b p l).map (·.char) = l.map (·.char) := by
  induction l with
  | nil => intro b p; simp [normL]
  | cons g t ih => intro b p; simp [normL, ih]

theorem normalizeParagraphs_characters : Spec.normalizeParagraphs_characters := by
  unfold Spec.normalizeParagraphs_characters
  intro d
  rw [normalize_toList]
  exact normL_map_char _ _ _

deriving instance ReflBEq for Style
deriving instance LawfulBEq for Style
deriving instance ReflBEq for Glyph
deriving instance LawfulBEq for Glyph

theorem unsaved_changes_indicator_is_exact : Spec.unsaved_changes_indicator_is_exact := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simp [State.dirty, and_assoc]
  · simp [State.dirty, State.markSaved]

-- Capture the exact successful replacement result before deriving its bounds.
private theorem replaceRich_result (e next : State) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok next) :
    a ≤ b ∧ b ≤ e.now.doc.size ∧ e.now.doc.size - (b-a) + added.size ≤ maxCharacters ∧
    next.now.doc = normalizeParagraphs
      (e.now.doc.extract 0 a ++ added ++ e.now.doc.extract b e.now.doc.size) ∧
    next.now.first = a + added.size ∧ next.now.last = a + added.size := by
  obtain ⟨h1, h2, h3, _, rfl⟩ := replaceRich_eq e next a b added h
  refine ⟨h1, h2, by simpa [maxCharacters] using h3, ?_, ?_, ?_⟩ <;> simp [commit_snapshot_eq, Snapshot.splice]

theorem rejected_command_preserves_state : Spec.rejected_command_preserves_state := by
  unfold Spec.rejected_command_preserves_state
  intro e line message h
  simp [engineStep, h]

theorem accepted_command_uses_next : Spec.accepted_command_uses_next := by
  unfold Spec.accepted_command_uses_next
  intro e next line reply h
  simp [engineStep, h]

/-! ## The engine's contact with the outside world -/

theorem engine_only_reads_requests_and_writes_replies :
    Spec.engine_only_reads_requests_and_writes_replies := by
  unfold Spec.engine_only_reads_requests_and_writes_replies
  exact rfl

theorem validatePage_dimensions : Spec.validatePage_dimensions := by
  unfold Spec.validatePage_dimensions
  intro p h
  unfold validatePage at h
  simp only [bind, Except.bind, except_throw] at h
  repeat first
    | contradiction
    | (split at h <;> try simp only [except_pure] at h)
  all_goals simp_all [and_assoc]

private theorem set_style_chars (d : Document) (i : Nat) (st : Style) :
    (d.set! i {d[i]! with style := st}).map (·.char) = d.map (·.char) := by
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds_def, hi, getElem!_pos]
    rw [← Array.getElem_map (fun (g : Glyph) => g.char) (by simpa using hi)]
    exact Array.set_getElem_self _
  · simp [Array.setIfInBounds_def, hi]

private theorem charsOf_mapM (f : Glyph → Except String Glyph) (xs ys : Document)
    (hf : ∀ a b, f a = .ok b → b.char = a.char) (h : xs.mapM f = .ok ys) :
    ys.toList.map (fun g : Glyph => g.char) = xs.toList.map (fun g : Glyph => g.char) :=
  arr_mapM_key (fun g : Glyph => g.char) f hf xs ys h

theorem setInline_characters : Spec.setInline_characters := by
  unfold Spec.setInline_characters
  intro e next patch h
  unfold State.setInline checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hm := charsOf_mapM _ _ _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        rfl) hy
      have hl := splice_map_key (fun g : Glyph => g.char) e.now.doc _ e.now.first e.now.last c.1 hm
      apply Array.toList_inj.mp
      simpa using hl
  · simp [c, bind, Except.bind] at h

theorem setParagraph_characters : Spec.setParagraph_characters := by
  unfold Spec.setParagraph_characters
  intro e next patch h
  unfold State.setParagraph checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last c.1 c.2
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hm := charsOf_mapM _ _ _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        rfl) hy
      have hl := splice_map_key (fun g : Glyph => g.char) e.now.doc _ _ _ hr.1 hm
      apply Array.toList_inj.mp
      simp only [Array.toList_map, normalize_toList, normL_map_char]
      simpa using hl
  · simp [c, bind, Except.bind] at h

theorem list_commands_never_change_the_text : Spec.list_commands_never_change_the_text := by
  unfold Spec.list_commands_never_change_the_text
  intro e next kind h
  unfold State.setList checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last c.1 c.2
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hm := charsOf_mapM _ _ _ (by
        intro a b hab
        cases hab
        rfl) hy
      have hl := splice_map_key (fun g : Glyph => g.char) e.now.doc _ _ _ hr.1 hm
      have hk : ∀ X : Document, X.toList.map (fun g : Glyph => g.char) = e.now.doc.toList.map (fun g : Glyph => g.char) →
          (normalizeParagraphs X).map (·.char) = e.now.doc.map (·.char) := by
        intro X hX
        apply Array.toList_inj.mp
        simp only [Array.toList_map, normalize_toList, normL_map_char]
        simpa using hX
      have hc := hk _ hl
      refine ⟨hc, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa using congrArg Array.size hc
  · simp only [c, bind, Except.bind] at h
    repeat (split at h <;> try (simp at h; done))

theorem applyNamedStyle_characters : Spec.applyNamedStyle_characters := by
  unfold Spec.applyNamedStyle_characters
  intro e next name h
  unfold State.applyNamedStyle at h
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

/-! ## Private mode and preferences -/

theorem private_mode_refuses_outbound_queries : Spec.private_mode_refuses_outbound_queries := by
  unfold Spec.private_mode_refuses_outbound_queries
  intro s q hp hq
  unfold State.answer
  rcases hq with h | h <;> simp [hp, h, Purpose.allowedInPrivateMode] <;> exact ⟨_, rfl⟩

theorem private_mode_confines_content : Spec.private_mode_confines_content := by
  unfold Spec.private_mode_confines_content
  intro e next j reply hp h
  unfold handle at h
  cases hr : parseRequest j with
  | error m => simp [hr, bind, Except.bind] at h
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    cases r with
    | command c => exact Or.inl rfl
    | query q =>
      show q.purpose = _ ∨ q.purpose = _ ∨ q.purpose = _ ∨ q.purpose = _
      cases hq : q.purpose with
      | display => simp
      | save => simp
      | internalClipboard => simp
      | settings => simp
      | systemClipboard =>
        obtain ⟨msg, hm⟩ := private_mode_refuses_outbound_queries e q hp (Or.inl hq)
        simp [hr, hm, bind, Except.bind] at h
      | recovery =>
        obtain ⟨msg, hm⟩ := private_mode_refuses_outbound_queries e q hp (Or.inr hq)
        simp [hr, hm, bind, Except.bind] at h

theorem only_preferences_command_changes_preferences :
    Spec.only_preferences_command_changes_preferences := by
  unfold Spec.only_preferences_command_changes_preferences
  intro s next c extra h hc
  have hno : c.isSetPreferences = false := by
    cases c <;> first | rfl | exact absurd rfl (hc _)
  unfold State.apply at h
  cases hr : s.applyCommand c with
  | error m => simp [hr, bind, Except.bind] at h
  | ok p =>
    obtain ⟨n, x⟩ := p
    simp [hr, hno, bind, Except.bind] at h
    obtain ⟨rfl, _⟩ := h
    rfl

theorem settings_file_holds_only_preferences : Spec.settings_file_holds_only_preferences := by
  unfold Spec.settings_file_holds_only_preferences
  intro s t h
  simp [State.answer, State.answerUnchecked, Query.purpose, Purpose.allowedInPrivateMode, h]

/-! ## Document invariants -/

theorem accepted_request_is_well_formed : Spec.accepted_request_is_well_formed := by
  unfold Spec.accepted_request_is_well_formed
  intro e next j reply h
  unfold handle at h
  cases hr : parseRequest j with
  | error m => simp [hr, bind, Except.bind] at h
  | ok r =>
    cases r with
    | command c =>
      cases ha : e.apply c with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok p =>
        obtain ⟨n, x⟩ := p
        cases hl : checkLimits e n with
        | error m => simp [hr, ha, hl, bind, Except.bind] at h
        | ok u =>
          have hk : reopenCheck n.now = .ok () := by
            cases hk : reopenCheck n.now with
            | error m => exfalso; by_cases hw : n.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
            | ok u => rfl
          by_cases hw : n.wellFormed = true
          · simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
            obtain ⟨rfl, _⟩ := h
            exact hw
          · simp [hr, ha, hl, hw, bind, Except.bind] at h
    | query q =>
      cases ha : e.answer q with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok x =>
        cases hl : checkLimits e e with
        | error m => simp [hr, ha, hl, bind, Except.bind, pure, Except.pure] at h
        | ok u =>
          have hk : reopenCheck e.now = .ok () := by
            cases hk : reopenCheck e.now with
            | error m => exfalso; by_cases hw : e.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
            | ok u => rfl
          by_cases hw : e.wellFormed = true
          · simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
            obtain ⟨rfl, _⟩ := h
            exact hw
          · simp [hr, ha, hl, hw, bind, Except.bind] at h

theorem engine_step_keeps_well_formed : Spec.engine_step_keeps_well_formed := by
  unfold Spec.engine_step_keeps_well_formed
  intro e line he
  unfold engineStep
  cases hr : engineResult e line with
  | error m => simpa using he
  | ok p =>
    obtain ⟨next, reply⟩ := p
    simp only
    unfold engineResult at hr
    by_cases hs : line.utf8ByteSize > 1200000000
    · simp [hs, bind, Except.bind] at hr
    · by_cases hx : hasHugeExponent line = true
      · simp [hs, hx, bind, Except.bind] at hr
      · cases hj : Lean.Json.parse line with
        | error m => simp [hs, hx, hj, bind, Except.bind] at hr
        | ok j =>
          simp [hs, hx, hj, bind, Except.bind] at hr
          exact accepted_request_is_well_formed e next j reply hr

private theorem fold_keeps_well_formed (lines : List String) :
    ∀ e : State, e.wellFormed = true →
      (lines.foldl (fun e line => (engineStep e line).1) e).wellFormed = true := by
  induction lines with
  | nil => intro e he; simpa using he
  | cons line rest ih =>
    intro e he
    simp only [List.foldl_cons]
    exact ih _ (engine_step_keeps_well_formed e line he)

theorem engine_states_pass_check : Spec.engine_states_pass_check := by
  unfold Spec.engine_states_pass_check
  intro lines
  exact fold_keeps_well_formed lines {} (by simp [State.wellFormed, Snapshot.wellFormed, paragraphsUniform])

theorem invariants_always_hold : Spec.invariants_always_hold := by
  unfold Spec.invariants_always_hold
  intro lines
  have h := engine_states_pass_check lines
  show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  unfold Spec.stateAfter
  generalize (lines.foldl (fun e line => (engineStep e line).1) ({} : State)) = e at h ⊢
  simp only [State.wellFormed, Snapshot.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, by simpa [maxCharacters] using h3, ?_, ?_, ?_, ?_, h8⟩
  · intro m hm
    have := Array.all_eq_true_iff_forall_mem.mp h4 m hm
    simpa using this
  · intro r hr
    have := Array.all_eq_true_iff_forall_mem.mp h5 r hr
    simpa using this
  · intro g hg hlt
    have := Array.all_eq_true_iff_forall_mem.mp h6 g hg
    simp [allowedChar] at this
    rcases this with ((h | h) | h) | h
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro i hi
    simp only [getD_bang, paragraphsUniform, List.all_eq_true, List.mem_range] at h7
    have := h7 i (by omega)
    simpa using this

/-! ## What output and opening depend on; queries -/

theorem saved_file_depends_only_on_document : Spec.saved_file_depends_only_on_document := by
  unfold Spec.saved_file_depends_only_on_document
  intro s t h1 h2 h3 h4 h5 h6 h7
  simp [State.answer, State.answerUnchecked, Query.purpose, Purpose.allowedInPrivateMode, nativeFile, h1, h2, h3, h4, h5, h6, h7]

theorem export_depends_only_on_document : Spec.export_depends_only_on_document := by
  unfold Spec.export_depends_only_on_document
  intro s t h
  simp [State.answer, State.answerUnchecked, Query.purpose, Purpose.allowedInPrivateMode, h]

theorem opening_leaves_nothing_of_previous_document : Spec.opening_leaves_nothing_of_previous_document := by
  unfold Spec.opening_leaves_nothing_of_previous_document
  intro s t hp hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [State.apply, State.applyCommand, Command.isSetPreferences, State.newDocument, State.openRtf, State.openNative, State.recoverNative, State.openOdt, State.openInterchange, hp, hs]

theorem queries_never_change_state : Spec.queries_never_change_state := by
  unfold Spec.queries_never_change_state
  intro e next j reply q hq h
  unfold handle at h
  cases ha : e.answer q with
  | error m => simp [hq, ha, bind, Except.bind] at h
  | ok x =>
    cases hl : checkLimits e e with
    | error m => simp [hq, ha, hl, bind, Except.bind, pure, Except.pure] at h
    | ok u =>
      have hk : reopenCheck e.now = .ok () := by
        cases hk : reopenCheck e.now with
        | error m => exfalso; by_cases hw : e.wellFormed = true <;> simp [hq, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
        | ok u => rfl
      by_cases hw : e.wellFormed = true
      · simp [hq, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
        exact h.1.symm
      · simp [hq, ha, hl, hw, bind, Except.bind, pure, Except.pure] at h

theorem recovery_copy_is_what_save_writes : Spec.recovery_copy_is_what_save_writes := by
  unfold Spec.recovery_copy_is_what_save_writes
  intro s x h
  cases hp : s.preferences.privateMode with
  | true => simp [State.answer, Query.purpose, Purpose.allowedInPrivateMode, hp, bind, Except.bind] at h
  | false =>
    refine ⟨rfl, ?_⟩
    simpa [State.answer, State.answerUnchecked, Query.purpose, Purpose.allowedInPrivateMode, hp] using h

theorem copy_takes_exactly_the_selection : Spec.copy_takes_exactly_the_selection := by
  unfold Spec.copy_takes_exactly_the_selection
  intro s b x h
  unfold State.answerUnchecked at h
  peel h
  all_goals (cases h; rfl)

theorem structured_copy_takes_exactly_the_selection : Spec.structured_copy_takes_exactly_the_selection := by
  unfold Spec.structured_copy_takes_exactly_the_selection
  intro s b x h
  unfold State.answerUnchecked at h
  peel h
  all_goals (cases h; rfl)

theorem no_path_bypasses_text_checks : Spec.no_path_bypasses_text_checks := by
  unfold Spec.no_path_bypasses_text_checks
  intro lines
  have h := engine_states_pass_check lines
  unfold Spec.stateAfter
  generalize (lines.foldl (fun e line => (engineStep e line).1) ({} : State)) = e at h ⊢
  simp only [State.wellFormed, Bool.and_eq_true] at h
  have hw := (snap_wf_iff e.now).mp h.1
  obtain ⟨_, _, h3, _, _, h6, _⟩ := hw
  refine ⟨?_, by simpa [maxCharacters] using h3⟩
  unfold checkText
  split
  · rename_i c
    simp only [plainText, List.any_eq_true] at c
    obtain ⟨ch, hch, hbad⟩ := c
    simp only [String.toList_ofList, List.mem_map, Array.mem_toList_iff] at hch
    obtain ⟨g, hg, rfl⟩ := hch
    have := h6 g hg
    simp [allowedChar, hbad] at this
  · rfl

/-! ## The LeanWrite file format: save and reopen -/


private def expand (runs : List (List Char × Style)) : List Glyph :=
  runs.flatMap (fun r => r.1.map (fun c => (⟨c, r.2⟩ : Glyph)))

private theorem expand_runStep (g : Glyph) (acc : List (List Char × Style)) :
    expand (runStep g acc) = g :: expand acc := by
  unfold runStep
  cases acc with
  | nil => simp [expand]
  | cons r rest =>
    obtain ⟨cs, st⟩ := r
    simp only
    split
    · rename_i h; cases g; simp_all [expand]
    · simp [expand]

private theorem expand_docRuns (doc : Document) : expand (docRuns doc) = doc.toList := by
  unfold docRuns
  rw [← Array.foldr_toList]
  induction doc.toList with
  | nil => simp [expand]
  | cons g t ih => simp [List.foldr_cons, expand_runStep, ih]

private theorem fold_expand (L : List (List Char × Style)) : ∀ acc : Document,
    (L.map (fun r => (String.ofList r.1, r.2))).foldl
      (fun acc (r : String × Style) => acc ++ r.1.toList.toArray.map (fun c => (⟨c, r.2⟩ : Glyph))) acc
    = acc ++ (expand L).toArray := by
  induction L with
  | nil => intro acc; simp [expand]
  | cons r t ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, ih]
    apply Array.ext'
    simp [expand]

private theorem list_mapM_rt {α β γ : Type} (enc : α → γ) (dec : γ → Except String β) (f : α → β)
    (h : ∀ x, dec (enc x) = .ok (f x)) : ∀ l : List α, (l.map enc).mapM dec = .ok (l.map f) := by
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, h, ih, bind, Except.bind, pure, Except.pure]

private theorem arr_mapM_rt {α β γ : Type} (enc : α → γ) (dec : γ → Except String β) (f : α → β)
    (h : ∀ x, dec (enc x) = .ok (f x)) (xs : Array α) : (xs.map enc).mapM dec = .ok (xs.map f) := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [Array.toList_map, list_mapM_rt enc dec f h, Functor.map, Except.map]
  congr 1
  apply Array.toList_inj.mp
  simp

private theorem style_rt (st : Style) : readStyle (styleJson st) = .ok st := by
  cases st; rfl

private theorem readRun_rt (r : List Char × Style) : readRun (runJson r) = .ok (String.ofList r.1, r.2) := by
  obtain ⟨cs, st⟩ := r
  have h1 : (runJson (cs, st)).getObjValAs? String "text" = .ok (String.ofList cs) := rfl
  have h2 : (runJson (cs, st)).getObjVal? "style" = .ok (styleJson st) := rfl
  simp only [readRun, h1, h2, style_rt, bind, Except.bind, pure, Except.pure]

private theorem readRuns_rt (doc : Document) : readRuns (runsJson doc) = .ok doc := by
  unfold runsJson readRuns
  simp only [arr_mapM_rt runJson readRun _ readRun_rt, bind, Except.bind, pure, Except.pure]
  congr 1
  unfold runsDocument
  rw [← Array.foldl_toList]
  simp only [Array.toList_map]
  rw [fold_expand, expand_docRuns]
  simp

private theorem array_json_rt {α : Type} [Lean.ToJson α] [Lean.FromJson α]
    (h : ∀ x : α, (Lean.fromJson? (Lean.toJson x) : Except String α) = .ok x) (xs : Array α) :
    (Lean.fromJson? (Lean.toJson xs) : Except String (Array α)) = .ok xs := by
  have e : (Lean.fromJson? (Lean.toJson xs) : Except String (Array α)) = (xs.map Lean.toJson).mapM Lean.fromJson? := rfl
  rw [e, arr_mapM_rt Lean.toJson Lean.fromJson? id h]
  simp

private theorem readRevision_rt (r : Revision) : readRevision (revisionJson r) = .ok r := by
  have h1 : (revisionJson r).getObjValAs? Nat "id" = .ok r.id := rfl
  have h2 : (revisionJson r).getObjValAs? Nat "first" = .ok r.first := rfl
  have h3 : (revisionJson r).getObjValAs? Nat "last" = .ok r.last := rfl
  have h4 : (revisionJson r).getObjVal? "before" = .ok (runsJson r.before) := rfl
  have h5 : fieldOr (revisionJson r) "author" "" = .ok r.author := rfl
  have h6 : fieldOr (revisionJson r) "date" "" = .ok r.date := rfl
  have h7 : fieldOr (revisionJson r) "parked" (#[] : Array (Nat × Nat)) = .ok r.parked := by
    have hd : (revisionJson r).getObjVal? "parked" = .ok (Lean.toJson r.parked) := rfl
    unfold fieldOr; simp only [hd]
    exact array_json_rt (fun x : Nat × Nat => by cases x; rfl) _
  simp [readRevision, h1, h2, h3, h4, h5, h6, h7, readRuns_rt, bind, Except.bind, pure, Except.pure]

set_option maxHeartbeats 2000000 in
private theorem annotation_rt (x : Annotation) : (Lean.fromJson? (Lean.toJson x) : Except String Annotation) = .ok x := by
  cases x with
  | mk id kind first last text data level options =>
    cases options with
    | none => rfl
    | some o => rfl

set_option maxHeartbeats 2000000 in
private theorem page_rt (p : PageSettings) : (Lean.fromJson? (Lean.toJson p) : Except String PageSettings) = .ok p := by
  cases p with
  | mk w h l r t b hd ft nm tabs =>
    cases tabs with
    | none => rfl
    | some x => rfl

theorem file_decodes_to_stored_document : Spec.file_decodes_to_stored_document := by
  unfold Spec.file_decodes_to_stored_document
  intro s
  have h1 : (nativeFile s).getObjVal? "runs" = .ok (runsJson s.doc) := rfl
  have h2 : (nativeFile s).getObjValAs? PageSettings "page" = .ok s.page := by
    have hd : (nativeFile s).getObjValD "page" = Lean.toJson s.page := rfl
    unfold Lean.Json.getObjValAs?; rw [hd]
    exact page_rt s.page
  have h3 : (nativeFile s).getObjVal? "annotations" = .ok (Lean.toJson s.annotations) := rfl
  have h4 : (nativeFile s).getObjVal? "styles" = .ok (Lean.toJson s.styles) := rfl
  have h5 : (nativeFile s).getObjValAs? Bool "tracking" = .ok s.tracking := rfl
  have h6 : (nativeFile s).getObjValAs? Nat "nextId" = .ok s.nextId := rfl
  have h7 : (nativeFile s).getObjVal? "revisions" = .ok (.arr (s.revisions.map revisionJson)) := rfl
  have a3 : (nativeFile s).getObjValAs? (Array Annotation) "annotations" = .ok s.annotations := by
    have hd : (nativeFile s).getObjValD "annotations" = Lean.toJson s.annotations := rfl
    unfold Lean.Json.getObjValAs?; rw [hd]
    exact array_json_rt annotation_rt _
  have a4 : (nativeFile s).getObjValAs? (Array NamedStyle) "styles" = .ok s.styles := by
    have hd : (nativeFile s).getObjValD "styles" = Lean.toJson s.styles := rfl
    unfold Lean.Json.getObjValAs?; rw [hd]
    exact array_json_rt (fun x : NamedStyle => by cases x; rfl) _
  simp [parseNative, h1, h2, a3, a4, h5, h6, h7, readRuns_rt, Lean.Json.getArr?,
    arr_mapM_rt revisionJson readRevision id readRevision_rt, bind, Except.bind, pure, Except.pure]


theorem save_and_reopen_loses_nothing : Spec.save_and_reopen_loses_nothing := by
  unfold Spec.save_and_reopen_loses_nothing
  intro s t h
  have h1 : (nativeFile s).getObjValAs? String "format" = .ok "LeanWrite" := rfl
  have h2 : (nativeFile s).getObjValAs? Nat "version" = .ok 2 := rfl
  simp only [readNative, h1, h2, file_decodes_to_stored_document s, bind, Except.bind, pure, Except.pure] at h
  repeat (split at h <;> try (simp at h; done))
  all_goals first | (cases h; rfl) | (simp_all; done)

private theorem reopens_of_valid (s : Snapshot) (hv : validateNative (Spec.storedPart s) = .ok ())
    (hs : (nativeFile s).compress.utf8ByteSize ≤ 1000000000) :
    readNative (nativeFile s) = .ok (Spec.storedPart s) := by
  have h1 : (nativeFile s).getObjValAs? String "format" = .ok "LeanWrite" := rfl
  have h2 : (nativeFile s).getObjValAs? Nat "version" = .ok 2 := rfl
  have hn : ¬ (nativeFile s).compress.utf8ByteSize > 1000000000 := by omega
  simp [readNative, h1, h2, file_decodes_to_stored_document s, bind, Except.bind, pure, Except.pure, hn] at hv ⊢
  simp [hv]

theorem saved_file_reopens : Spec.saved_file_reopens := by
  unfold Spec.saved_file_reopens
  intro s hv hs
  exact reopens_of_valid s hv hs

/-! ## Typing replaces exactly the selection -/

private theorem normL_map_part (l : List Glyph) : ∀ b p,
    (normL b p l).map Spec.characterPart = l.map Spec.characterPart := by
  induction l with
  | nil => intro b p; simp [normL]
  | cons g t ih => intro b p; simp [normL, ih, Spec.characterPart, copyParagraph]

theorem typing_replaces_exactly_the_selection : Spec.typing_replaces_exactly_the_selection := by
  unfold Spec.typing_replaces_exactly_the_selection
  intro e next a b added h
  obtain ⟨_, _, _, _, rfl⟩ := replaceRich_eq e next a b added h
  rw [commit_now]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Snapshot.splice]
  rw [normalize_toList, normL_map_part]
  simp [List.map_append]
  exact List.take_of_length_le (by simp)

/-! ## Undo is a true inverse: every command is one Undo step or none -/

private def HS (e n : State) : Prop :=
  n.history = e.history ∨ n.history = { past := (e.now :: e.history.past).take 100, future := [] }

private theorem commit_HS (e : State) (s : Snapshot) : HS e (e.commit s) := by
  unfold State.commit; split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem HS_now (e e1 : State) (s : Snapshot) (h : HS e e1) : HS e { e1 with now := s } := h

local macro "hs" : tactic => `(tactic| first
  | exact commit_HS _ _ | assumption | exact Or.inl rfl | exact Or.inr rfl)

local macro "fin " h:ident : tactic => `(tactic| first
  | (cases $h:ident; hs)
  | (have h' := Except.ok.inj $h; subst h'; hs)
  | (have h' := Except.ok.inj $h; rw [← h']; hs)
  | (have h' := congrArg Prod.fst (Except.ok.inj $h); simp only at h'; rw [← h']; hs))

local macro "auto " f:ident : tactic => `(tactic| (unfold $f at *; (peel h); all_goals (try cases h); all_goals hs))

private theorem replaceRich_HS (e n : State) (a b : Nat) (d : Document) (h : e.replaceRich a b d = .ok n) : HS e n := by
  unfold State.replaceRich at h; peel h; all_goals fin h
private theorem select_HS (e n : State) (a b : Nat) (h : e.select a b = .ok n) : HS e n := by
  unfold State.select at h; peel h; all_goals fin h
private theorem setInline_HS (e n : State) (p : Lean.Json) (h : e.setInline p = .ok n) : HS e n := by
  unfold State.setInline at h; peel h; all_goals fin h
private theorem setParagraph_HS (e n : State) (p : Lean.Json) (h : e.setParagraph p = .ok n) : HS e n := by
  unfold State.setParagraph at h; peel h; all_goals fin h
private theorem setPage_HS (e n : State) (p : Lean.Json) (h : e.setPage p = .ok n) : HS e n := by
  unfold State.setPage at h; peel h; all_goals fin h
private theorem annotate_HS (e n : State) (p : Lean.Json) (h : e.annotate p = .ok n) : HS e n := by
  unfold State.annotate at h; peel h; all_goals fin h
private theorem removeAnnotation_HS (e n : State) (p : Nat) (h : e.removeAnnotation p = .ok n) : HS e n := by
  unfold State.removeAnnotation at h; peel h; all_goals fin h
private theorem review_HS (e n : State) (p : Nat) (b : Bool) (h : e.review p b = .ok n) : HS e n := by
  unfold State.review at h; peel h
  · cases h; hs
  · split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp at h
      · cases h; hs
private theorem format_HS (e n : State) (k : String) (h : e.format k = .ok n) : HS e n := by
  unfold State.format at h; peel h; all_goals fin h
private theorem restyleTracked_HS (e n : State) (f : Style → Except String Style) (h : e.restyleTracked f = .ok n) : HS e n := by
  unfold State.restyleTracked at h; peel h; all_goals fin h
private theorem formatTracked_HS (e n : State) (k : String) (h : e.formatTracked k = .ok n) : HS e n := by
  unfold State.formatTracked at h; peel h; all_goals exact restyleTracked_HS _ _ _ h
private theorem stampRevisions_HS (e n : State) (a d : String) (h : e.stampRevisions a d = .ok n) : HS e n := by
  unfold State.stampRevisions at h; peel h; all_goals fin h
private theorem resize_HS (e n : State) (b : Bool) (h : e.resize b = .ok n) : HS e n := by
  unfold State.resize at h; peel h; all_goals fin h
private theorem setList_HS (e n : State) (k : String) (h : e.setList k = .ok n) : HS e n := by
  unfold State.setList at h; peel h; all_goals fin h
private theorem makeList_HS (e n : State) (k : String) (h : e.makeList k = .ok n) : HS e n := by
  unfold State.makeList at h; peel h; all_goals fin h
private theorem defineStyle_HS (e n : State) (k : Lean.Json) (h : e.defineStyle k = .ok n) : HS e n := by
  unfold State.defineStyle at h; peel h; all_goals fin h
private theorem updateFields_HS (e n : State) (ps : Array Nat) (h : e.updateFields ps = .ok n) : HS e n := by
  unfold State.updateFields at h; peel h; all_goals fin h
private theorem setTracking_HS (e : State) (b : Bool) : HS e (e.setTracking b) := by
  exact commit_HS _ _
private theorem markSaved_HS (e : State) : HS e e.markSaved := Or.inl rfl
private theorem setPreferences_HS (e n : State) (k : Lean.Json) (h : e.setPreferences k = .ok n) : HS e n := by
  unfold State.setPreferences at h; peel h
  all_goals (cases h; exact Or.inl rfl)
private theorem replace_HS (e n : State) (a b : Nat) (t : String) (h : e.replace a b t = .ok n) : HS e n := by
  unfold State.replace at h; peel h
  all_goals first | exact replaceRich_HS _ _ _ _ _ h | fin h
private theorem typeText_HS (e n : State) (a b : Nat) (t : String) (h : e.typeText a b t = .ok n) : HS e n := by
  obtain ⟨v, a', b', t', hv, hn⟩ := typeText_cases e n a b t h
  rcases hn with rfl | rfl
  · exact replace_HS _ _ _ _ _ hv
  · exact Or.inl rfl
private theorem pasteRich_HS (e n : State) (a b : Nat) (t : Document) (h : e.pasteRich a b t = .ok n) : HS e n := by
  unfold State.pasteRich at h; exact replaceRich_HS _ _ _ _ _ h
private theorem insertImage_HS (e n : State) (c : String) (d : Lean.Json) (w : Nat) (h : e.insertImage c d w = .ok n) : HS e n := by
  unfold State.insertImage at h; peel h; all_goals fin h
private theorem insertTable_HS (e n : State) (c w : Nat) (h : e.insertTable c w = .ok n) : HS e n := by
  unfold State.insertTable at h; peel h; all_goals fin h
attribute [local irreducible] State.renumberFootnotes State.placeFootnote in
private theorem insertFootnote_HS (e n : State) (d : Lean.Json) (h : e.insertFootnote d = .ok n) : HS e n := by
  unfold State.insertFootnote at h; peel h; all_goals fin h
private theorem insertField_HS (e n : State) (k t : String) (ps : Array Nat) (h : e.insertField k t ps = .ok n) : HS e n := by
  unfold State.insertField at h; peel h; all_goals fin h
private theorem applyNamedStyle_HS (e n : State) (k : String) (h : e.applyNamedStyle k = .ok n) : HS e n := by
  unfold State.applyNamedStyle at h
  by_cases hc : (e.now.first == e.now.last) = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h <;> peel h
  all_goals cases h
  all_goals hs
private theorem pasteStyle_HS (e n : State) (k : Lean.Json) (h : e.pasteStyle k = .ok n) : HS e n := by
  unfold State.pasteStyle at h; peel h; all_goals fin h
private theorem applyBuiltInStyle_HS (e n : State) (k : String) (h : e.applyBuiltInStyle k = .ok n) : HS e n := by
  unfold State.applyBuiltInStyle at h; peel h; all_goals fin h
private theorem findText_HS (e n : State) (q : String) (c b : Bool) (r : Bool × Nat) (h : e.findText q c b = .ok (n, r)) : HS e n := by
  unfold State.findText at h; peel h
  all_goals (try (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first | exact Or.inl rfl | exact select_HS _ _ _ _ ‹State.select _ _ _ = Except.ok _›
private theorem replaceMatch_HS (e n : State) (q r : String) (c : Bool) (k : Nat) (h : e.replaceMatch q r c = .ok (n, k)) : HS e n := by
  unfold State.replaceMatch at h; peel h
  all_goals cases h
  all_goals first | exact Or.inl rfl | exact replace_HS _ _ _ _ _ ‹State.replace _ _ _ _ = Except.ok _›
private theorem replaceAll_HS (e n : State) (q r : String) (c : Bool) (k : Nat) (h : e.replaceAll q r c = .ok (n, k)) : HS e n := by
  unfold State.replaceAll at h
  cases hf : findMatches e.now.doc q c with
  | error m => simp [hf, bind, Except.bind] at h
  | ok found =>
    simp only [hf, bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure] at h; cases h; exact Or.inl rfl
    · cases hc : checkText (normalizeNewlines r) with
      | error m => simp [hc] at h
      | ok u =>
        simp only [hc] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases hr : e.replaceFound found (normalizeNewlines r) (normalizeNewlines q).length with
          | error m => simp [hr] at h
          | ok v =>
            simp only [hr, pure, Except.pure] at h
            cases h
            unfold State.replaceFound at hr; peel hr
            all_goals (cases hr; exact commit_HS _ _)
private theorem pasteStructured_HS (e n : State) (a b : Nat) (d : Document) (ms : Array Annotation)
    (h : e.pasteStructured a b d ms = .ok n) : HS e n := by
  unfold State.pasteStructured at h; peel h; all_goals fin h
private theorem replyToComment_HS (e n : State) (i : Nat) (t : String) (h : e.replyToComment i t = .ok n) : HS e n := by
  unfold State.replyToComment at h; peel h; all_goals fin h
private theorem tableEdit_HS (e n : State) (a : String) (j : Lean.Json) (h : e.tableEdit a j = .ok n) : HS e n := by
  unfold State.tableEdit at h; peel h
  all_goals try (split at h <;> try (simp at h; done))
  all_goals fin h

private theorem setImage_HS (e n : State) (i : Nat) (j : Lean.Json) (h : e.setImage i j = .ok n) : HS e n := by
  unfold State.setImage at h; peel h; all_goals fin h

private theorem resolveComment_HS (e n : State) (i : Nat) (r : Bool) (h : e.resolveComment i r = .ok n) : HS e n := by
  unfold State.resolveComment at h; peel h; all_goals fin h
private theorem removeComment_HS (e n : State) (i : Nat) (h : e.removeComment i = .ok n) : HS e n := by
  unfold State.removeComment at h; peel h; all_goals fin h
private theorem findPattern_HS (e n : State) (q : String) (c w d b : Bool) (r : Bool × Nat) (h : e.findPattern q c w d b = .ok (n, r)) : HS e n := by
  unfold State.findPattern at h; peel h
  all_goals (try (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first | exact Or.inl rfl | exact select_HS _ _ _ _ ‹State.select _ _ _ = Except.ok _›
private theorem replacePattern_HS (e n : State) (q r : String) (c w d : Bool) (k : Nat) (h : e.replacePattern q r c w d = .ok (n, k)) : HS e n := by
  unfold State.replacePattern at h; peel h
  all_goals cases h
  all_goals first | exact Or.inl rfl | exact replace_HS _ _ _ _ _ ‹State.replace _ _ _ _ = Except.ok _›
private theorem replaceAllPattern_HS (e n : State) (q r : String) (c w d : Bool) (k : Nat) (h : e.replaceAllPattern q r c w d = .ok (n, k)) : HS e n := by
  unfold State.replaceAllPattern at h; peel h
  all_goals (repeat (split at h <;> try (simp at h; done)))
  all_goals cases h
  all_goals first | exact Or.inl rfl | exact commit_HS _ _
-- The case analysis below matches each command with its lemma by name. These
-- are kept folded so that the matching never has to compare their bodies.
attribute [local irreducible] State.typeText State.setList State.tableEdit State.setImage State.formatTracked State.restyleTracked State.stampRevisions State.resize State.replyToComment State.resolveComment State.removeComment State.pasteStructured
  State.findPattern State.replacePattern State.replaceAllPattern State.pasteStyle State.applyBuiltInStyle in
set_option maxHeartbeats 1600000 in
private theorem applyCommand_HS (e n : State) (c : Command) (x : Extras) (hc : c.opensFile = false)
    (h1 : c ≠ .newDocument) (h2 : c ≠ .undo) (h3 : c ≠ .redo)
    (h : e.applyCommand c = .ok (n, x)) : HS e n := by
  cases c <;> simp only [State.applyCommand] at h <;> first
    | (exact absurd rfl h1) | (exact absurd rfl h2) | (exact absurd rfl h3) | (simp [Command.opensFile] at hc; done)
    | (peel h
       all_goals cases h
       all_goals first
         | exact Or.inl rfl
         | exact markSaved_HS _ | exact setTracking_HS _ _
         | exact setPreferences_HS _ _ _ ‹_› | exact select_HS _ _ _ _ ‹_› | exact findText_HS _ _ _ _ _ _ ‹_›
         | exact replace_HS _ _ _ _ _ ‹_› | exact typeText_HS _ _ _ _ _ ‹_› | exact pasteRich_HS _ _ _ _ _ ‹_› | exact replaceMatch_HS _ _ _ _ _ _ ‹_›
         | exact replaceAll_HS _ _ _ _ _ _ ‹_› | exact findPattern_HS _ _ _ _ _ _ _ _ ‹_› | exact replacePattern_HS _ _ _ _ _ _ _ _ ‹_›
         | exact replaceAllPattern_HS _ _ _ _ _ _ _ _ ‹_› | exact format_HS _ _ _ ‹_› | exact resize_HS _ _ _ ‹_› | exact setInline_HS _ _ _ ‹_›
         | exact setParagraph_HS _ _ _ ‹_› | exact makeList_HS _ _ _ ‹_› | exact setList_HS _ _ _ ‹_› | exact defineStyle_HS _ _ _ ‹_›
         | exact applyNamedStyle_HS _ _ _ ‹_› | exact pasteStyle_HS _ _ _ ‹_› | exact applyBuiltInStyle_HS _ _ _ ‹_› | exact setPage_HS _ _ _ ‹_› | exact annotate_HS _ _ _ ‹_›
         | exact removeAnnotation_HS _ _ _ ‹_› | exact replyToComment_HS _ _ _ _ ‹_› | exact resolveComment_HS _ _ _ _ ‹_› | exact setImage_HS _ _ _ _ ‹_› | exact tableEdit_HS _ _ _ _ ‹_›
         | exact removeComment_HS _ _ _ ‹_› | exact pasteStructured_HS _ _ _ _ _ _ ‹_› | exact insertImage_HS _ _ _ _ _ ‹_› | exact insertTable_HS _ _ _ _ ‹_›
         | exact insertFootnote_HS _ _ _ ‹_› | exact insertField_HS _ _ _ _ _ ‹_› | exact updateFields_HS _ _ _ ‹_›
         | exact review_HS _ _ _ _ ‹_› | exact formatTracked_HS _ _ _ ‹_› | exact restyleTracked_HS _ _ _ ‹_›
         | exact stampRevisions_HS _ _ _ _ ‹_›)

private theorem HS_undo (e n : State) (h : n.history = { past := (e.now :: e.history.past).take 100, future := [] }) :
    n.undo.now = e.now ∧ n.undo.redo = n := by
  cases n with
  | mk now hist saved prefs sys =>
    simp only at h; subst h
    simp [State.undo, State.redo]

theorem undo_is_a_true_inverse : Spec.undo_is_a_true_inverse := by
  unfold Spec.undo_is_a_true_inverse
  intro e next c extra hc h1 h2 h3 h
  have key : HS e next := by
    unfold State.apply at h
    peel h
    all_goals cases h
    all_goals have hv := ‹State.applyCommand _ _ = Except.ok _›
    all_goals have := applyCommand_HS e _ c _ hc h1 h2 h3 (show e.applyCommand c = .ok (_, _) from hv)
    all_goals exact this.elim (fun k => Or.inl k) (fun k => Or.inr k)
  rcases key with hk | hk
  · exact Or.inl hk
  · exact Or.inr (HS_undo e next hk)

/-! ## Attached items stay attached; deleted text is gone -/

theorem attached_items_stay_attached : Spec.attached_items_stay_attached := by
  unfold Spec.attached_items_stay_attached
  intro e next a b added h
  obtain ⟨_, _, _, _, rfl⟩ := replaceRich_eq e next a b added h
  rw [commit_now]
  simp only [Snapshot.splice, moveAnnotations, Array.mem_filterMap]
  constructor
  · rintro m' ⟨m, hm, hf⟩
    refine ⟨m, hm, ?_⟩
    rw [Option.ite_none_left_eq_some] at hf
    obtain ⟨_, hf⟩ := hf
    have := Option.some.inj hf
    subst this
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro m hm
    by_cases hc : (decide (a < b) && decide (a ≤ m.first) &&
        (if (m.first == m.last) = true then decide (m.first < b) else decide (m.last ≤ b))) = true
    · left
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hc.1.1, hc.1.2, ?_⟩
      have h3 := hc.2
      by_cases he : m.first = m.last
      · simp only [he, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h3 ⊢; exact h3
      · have : (m.first == m.last) = false := by simpa using he
        simp only [this, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
        simp only [he, ↓reduceIte]; exact h3
    · right
      refine ⟨{ m with
          first := (if m.kind == "table" && a == b && m.first == a then m.first else moveBoundary m.first a b added.size),
          last := max (moveBoundary m.first a b added.size)
            (if a == b && m.first < m.last && m.last == a then m.last else moveBoundary m.last a b added.size) },
        ⟨m, hm, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem deleted_text_is_gone : Spec.deleted_text_is_gone := by
  unfold Spec.deleted_text_is_gone
  intro e next a b added ht h
  obtain ⟨_, _, _, _, rfl⟩ := replaceRich_eq e next a b added h
  rw [commit_now]
  refine ⟨rfl, ?_, rfl, rfl⟩
  simp only [Snapshot.splice, ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply Array.ext' ; simp [Function.comp_def]

/-! ## Spelling -/

private theorem spellScan_marks (d : Dictionary) (doc : Document) : ∀ (fuel i : Nat) (start : Option Nat)
    (out : Array (Nat × Nat)), i + fuel = doc.size + 1 →
    (∀ a, start = some a → a < i) →
    (∀ a b, (a, b) ∈ out → a < b ∧ b ≤ doc.size ∧ knownWord d (wordAt doc a b) = false) →
    ∀ a b, (a, b) ∈ spellScan d doc fuel i start out →
      a < b ∧ b ≤ doc.size ∧ knownWord d (wordAt doc a b) = false := by
  intro fuel
  induction fuel with
  | zero => intro i start out _ _ ho a b h; exact ho a b (by simpa [spellScan] using h)
  | succ k ih =>
    intro i start out hi hs ho a b h
    unfold spellScan at h
    simp only at h
    try simp only [getD_bang] at h
    cases start with
    | none =>
      cases hw : (decide (i < doc.size) && isWordChar doc[i]!.char) <;> simp only [hw] at h
      · exact ih (i + 1) none out (by omega) (fun a ha => by cases ha) ho a b h
      · exact ih (i + 1) (some i) out (by omega) (fun a ha => by cases ha; omega) ho a b h
    | some a0 =>
      have ha0 := hs a0 rfl
      cases hw : (decide (i < doc.size) && isWordChar doc[i]!.char) <;> simp only [hw] at h
      · refine ih (i + 1) none _ (by omega) (fun a ha => by cases ha) ?_ a b h
        intro x y hxy
        cases hk : knownWord d (wordAt doc a0 i) <;> simp only [hk, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Array.mem_push] at hxy
        · rcases hxy with hxy | hxy
          · exact ho x y hxy
          · cases hxy; exact ⟨ha0, by omega, hk⟩
        · exact ho x y hxy
      · exact ih (i + 1) (some a0) out (by omega) (fun a ha => by cases ha; omega) ho a b h

theorem spelling_never_changes_the_document : Spec.spelling_never_changes_the_document := by
  unfold Spec.spelling_never_changes_the_document
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e next patch h
    unfold State.setPreferences at h
    peel h
    all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)
  · intro e words; exact ⟨rfl, rfl, rfl⟩
  · intro d doc a b h
    unfold misspellings at h
    split at h
    · simp at h
    · exact spellScan_marks d doc _ 0 none #[] (by omega) (fun a ha => by cases ha) (fun a b hab => by simp at hab) a b h
  · intro d raw h
    simp [knownWord, inDictionary, h]

/-! ## Find reports only real occurrences -/

private theorem keepReal_fold (doc : Document) (needle : Array Char) (cs : Bool) (l : List Nat) :
    ∀ acc : Array Nat × Nat,
      ((∀ p ∈ acc.1, matchAt doc needle p cs = true ∧ p + needle.size ≤ acc.2) ∧
        acc.1.toList.Pairwise (fun p q => p + needle.size ≤ q)) →
      ((∀ p ∈ (l.foldl (keepReal doc needle cs) acc).1, matchAt doc needle p cs = true) ∧
        (l.foldl (keepReal doc needle cs) acc).1.toList.Pairwise (fun p q => p + needle.size ≤ q)) := by
  induction l with
  | nil => intro acc h; exact ⟨fun p hp => (h.1 p hp).1, h.2⟩
  | cons x t ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    unfold keepReal
    by_cases hc : (decide (x ≥ acc.2) && matchAt doc needle x cs) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases Array.mem_push.mp hp with hp | hp
        · have := h.1 p hp; exact ⟨this.1, by omega⟩
        · subst hp; exact ⟨hc.2, Nat.le_refl _⟩
      · rw [Array.toList_push, List.pairwise_append]
        refine ⟨h.2, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        have hb' : b = x := by simpa using hb
        subst hb'
        have := (h.1 a (Array.mem_toList_iff.mp ha)).2
        omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h

theorem find_reports_only_real_occurrences : Spec.find_reports_only_real_occurrences := by
  unfold Spec.find_reports_only_real_occurrences
  intro doc query cs found h
  unfold findMatches at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i hne
    cases h
    have hpos : 0 < (normalizeNewlines query).toList.toArray.size := by
      cases hq : (normalizeNewlines query).toList with
      | nil => simp [hq] at hne
      | cons c t => simp
    refine ⟨hpos, ?_, ?_⟩
    · intro p hp
      rw [← Array.foldl_toList] at hp
      have hm := (keepReal_fold doc _ cs _ (#[], 0) ⟨fun p hp => by simp at hp, by simp⟩).1 p hp
      simp only [matchAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm
      exact ⟨hm.1.2, hm.2⟩
    · rw [← Array.foldl_toList]
      exact (keepReal_fold doc _ cs _ (#[], 0) ⟨fun p hp => by simp at hp, by simp⟩).2

/-! ## Mail merge does not leak between records -/

private theorem mergeEach_spec (s : Snapshot) (l : List Lean.Json) : ∀ (bytes : Nat) (files out : Array Lean.Json),
    mergeEach s l bytes files = .ok out →
    out.size = files.size + l.length ∧ (∀ j, j < files.size → out[j]! = files[j]!) ∧
    ∀ i, i < l.length → ∃ doc, mergeRecord s l[i]! = .ok doc ∧ out[files.size + i]! = nativeFile doc := by
  induction l with
  | nil =>
    intro bytes files out h
    simp only [mergeEach, pure, Except.pure] at h
    cases h
    exact ⟨by simp, fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons r t ih =>
    intro bytes files out h
    simp only [mergeEach] at h
    peel h
    rename_i doc hdoc _
    obtain ⟨h1, h2, h3⟩ := ih _ _ _ h
    simp only [Array.size_push] at h1 h2 h3
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro j hj
      rw [h2 j (by omega)]
      rw [getElem!_pos _ j (by simp only [Array.size_push]; omega), getElem!_pos _ j hj, Array.getElem_push_lt]
    · intro i hi
      cases i with
      | zero =>
        refine ⟨doc, by simpa using hdoc, ?_⟩
        rw [Nat.add_zero, h2 files.size (by omega)]
        simp
      | succ k =>
        obtain ⟨d, hd1, hd2⟩ := h3 k (by simp only [List.length_cons] at hi; omega)
        refine ⟨d, by simpa using hd1, ?_⟩
        have e : files.size + (k + 1) = files.size + 1 + k := by omega
        rw [e]; exact hd2

theorem mail_merge_does_not_leak : Spec.mail_merge_does_not_leak := by
  unfold Spec.mail_merge_does_not_leak
  intro template records files h
  unfold mergeFiles at h
  peel h
  cases h
  obtain ⟨h1, _, h3⟩ := mergeEach_spec template records.toList 0 #[] _ ‹mergeEach _ _ _ _ = Except.ok _›
  refine ⟨by simpa using h1, ?_⟩
  intro i hi
  obtain ⟨d, hd1, hd2⟩ := h3 i (by simpa using hi)
  refine ⟨d, ?_, by simpa using hd2⟩
  have e : records.toList[i]! = records[i]! := by cases records; simp
  rw [← e]; exact hd1

/-! ## Character formatting touches only the selection -/

private theorem three_take {α : Type} (p m s : List α) (a : Nat) (hp : p.length = a) : (p ++ m ++ s).take a = p := by
  subst hp; simp
private theorem three_drop {α : Type} (p m s : List α) (b : Nat) (h : p.length + m.length = b) :
    (p ++ m ++ s).drop b = s := by
  subst h; rw [← List.length_append]; simp
private theorem ext_pre {α : Type} (d : Array α) (a : Nat) (h : a ≤ d.size) :
    (d.extract 0 a).toList = d.toList.take a ∧ (d.extract 0 a).toList.length = a := by
  simp [Array.toList_extract, List.extract_eq_take_drop]; omega
private theorem ext_post {α : Type} (d : Array α) (b : Nat) : (d.extract b d.size).toList = d.toList.drop b := by
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem character_formatting_touches_only_the_selection :
    Spec.character_formatting_touches_only_the_selection := by
  unfold Spec.character_formatting_touches_only_the_selection
  intro e next patch h
  unfold State.setInline checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hk := arr_mapM_key Spec.paragraphPart _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        have hp := inlinePatch_key _ _ _ ‹inlinePatch _ _ = Except.ok _›
        simp only [pkey, Prod.mk.injEq] at hp
        simp only [Spec.paragraphPart, hp]) _ _ hy
      have hlen := congrArg List.length hk
      simp only [List.length_map, Array.length_toList, Array.size_extract] at hlen
      obtain ⟨hp1, hp2⟩ := ext_pre e.now.doc e.now.first (by omega)
      refine ⟨c.1, c.2, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [Array.toList_append]
        rw [three_take _ _ _ _ hp2, hp1]
      · simp only [Array.toList_append]
        rw [three_drop _ _ _ e.now.last (by rw [hp2, Array.length_toList, hlen]; omega), ext_post]
      · exact splice_map_key Spec.paragraphPart e.now.doc _ e.now.first e.now.last c.1 hk
  · simp [c, bind, Except.bind] at h

/-! ## Oversized files are refused -/

private theorem validate_size (s : Snapshot) (hv : validateNative s = .ok ()) : s.doc.size ≤ 10000000 := by
  unfold validateNative at hv
  by_cases hgt : s.doc.size > maxCharacters
  · simp [hgt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hv
  · simp only [maxCharacters] at hgt; omega

theorem oversized_files_are_refused : Spec.oversized_files_are_refused := by
  unfold Spec.oversized_files_are_refused
  constructor
  · intro input h
    have hb : input.utf8ByteSize > Rtf.maxBytes := h
    exact ⟨"RTF input exceeds 200 MB.", by simp [Rtf.read, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]⟩
  · intro file s h
    unfold readNative at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat (split at h <;> try (simp at h; done))
    all_goals first
      | (cases h; exact ⟨by omega, validate_size _ ‹validateNative _ = Except.ok _›⟩)
      | (cases hp : parseNativeLegacy file with
         | error m => simp [hp] at h
         | ok v =>
           simp only [hp] at h
           cases hv : validateNative v with
           | error m => simp [hv] at h
           | ok u => simp only [hv] at h; cases h; exact ⟨by omega, validate_size _ hv⟩)
      | (cases hp : parseNative file with
         | error m => simp [hp] at h
         | ok v =>
           simp only [hp] at h
           cases hv : validateNative v with
           | error m => simp [hv] at h
           | ok u => simp only [hv] at h; cases h; exact ⟨by omega, validate_size _ hv⟩)

/-! ## Every document the engine keeps can be saved and reopened -/

private theorem handle_reopenCheck (e next : State) (j reply : Lean.Json)
    (h : handle e j = .ok (next, reply)) : reopenCheck next.now = .ok () := by
  unfold handle at h
  cases hr : parseRequest j with
  | error m => simp [hr, bind, Except.bind] at h
  | ok r =>
    cases r with
    | command c =>
      cases ha : e.apply c with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok p =>
        obtain ⟨n, x⟩ := p
        cases hl : checkLimits e n with
        | error m => simp [hr, ha, hl, bind, Except.bind] at h
        | ok u =>
          cases hk : reopenCheck n.now with
          | error m => exfalso; by_cases hw : n.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
          | ok u2 =>
            by_cases hw : n.wellFormed = true
            · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨rfl, _⟩ := h
              exact hk
            · simp [hr, ha, hl, hw, bind, Except.bind] at h
    | query q =>
      cases ha : e.answer q with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok x =>
        cases hl : checkLimits e e with
        | error m => simp [hr, ha, hl, bind, Except.bind, pure, Except.pure] at h
        | ok u =>
          cases hk : reopenCheck e.now with
          | error m => exfalso; by_cases hw : e.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
          | ok u2 =>
            by_cases hw : e.wellFormed = true
            · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨rfl, _⟩ := h
              exact hk
            · simp [hr, ha, hl, hw, bind, Except.bind, pure, Except.pure] at h

theorem every_kept_document_reopens : Spec.every_kept_document_reopens := by
  unfold Spec.every_kept_document_reopens
  intro e next j reply h
  have hk := handle_reopenCheck e next j reply h
  unfold reopenCheck at hk
  simp only [bind, Except.bind] at hk
  cases hv : validateNative next.now with
  | error m => simp [hv] at hk
  | ok u =>
    simp only [hv] at hk
    split at hk
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
    · exact reopens_of_valid next.now hv (by omega)

/-! ## RTF: every written character reads back -/

/-! ## Formatting touches only its target -/

private theorem copy_self (s : Style) : copyParagraph s s = s := by cases s; rfl

private theorem same_iff (a b : Style) : sameParagraphSettings a b = true ↔ pkey a = pkey b := by
  simp [sameParagraphSettings, pkey, and_assoc]

private theorem copy_same (s p : Style) (h : pkey s = pkey p) : copyParagraph s p = s := by
  cases s; cases p
  simp only [pkey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [copyParagraph]
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

private theorem normL_fix : ∀ (l : List Glyph) (c : Char) (s p : Style), chainOK c s l = true →
    ((c == '\n') = false → pkey s = pkey p) → normL (c == '\n') p l = l := by
  intro l
  induction l with
  | nil => intros; simp [normL]
  | cons g t ih =>
    intro c s p hc hp
    simp only [chainOK, Bool.and_eq_true, Bool.or_eq_true] at hc
    simp only [normL]
    cases hb : (c == '\n') with
    | true =>
      simp only [↓reduceIte, copy_self]
      rw [ih g.char g.style g.style hc.2 (fun _ => rfl)]
    | false =>
      have h1 : pkey s = pkey g.style := by
        rcases hc.1 with h | h
        · rw [hb] at h; cases h
        · exact (same_iff _ _).mp h
      have h2 := hp hb
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [copy_same g.style p (h1.symm.trans h2), ih g.char g.style p hc.2 (fun _ => h1.symm.trans h2)]

private theorem uniform_fix (l : List Glyph) (p : Style) (h : uniformL l = true) : normL true p l = l := by
  cases l with
  | nil => simp [normL]
  | cons g t =>
    simp only [uniformL] at h
    simp only [normL, ↓reduceIte, copy_self]
    rw [normL_fix t g.char g.style g.style h (fun _ => rfl)]

private def endsLine (b : Bool) : List Glyph → Bool
  | [] => b
  | [g] => g.char == '\n'
  | _ :: h :: t => endsLine b (h :: t)

private theorem endsLine_cons : ∀ (t : List Glyph) (g : Glyph) (b : Bool),
    endsLine b (g :: t) = endsLine (g.char == '\n') t := by
  intro t
  induction t with
  | nil => intro g b; rfl
  | cons h u ih =>
    intro g b
    show endsLine b (h :: u) = endsLine (g.char == '\n') (h :: u)
    rw [ih h b, ih h (g.char == '\n')]

private theorem normL_append (l2 : List Glyph) : ∀ (l1 : List Glyph) (b : Bool) (p : Style),
    ∃ p2, normL b p (l1 ++ l2) = normL b p l1 ++ normL (endsLine b l1) p2 l2 := by
  intro l1
  induction l1 with
  | nil => intro b p; exact ⟨p, rfl⟩
  | cons g t ih =>
    intro b p
    obtain ⟨p2, e⟩ := ih (g.char == '\n') (if b then g.style else p)
    refine ⟨p2, ?_⟩
    simp only [List.cons_append, normL, e, endsLine_cons]

private theorem endsLine_idx : ∀ (l : List Glyph) (b : Bool), 0 < l.length →
    endsLine b l = ((l.map (·.char))[l.length - 1]! == '\n') := by
  intro l
  induction l with
  | nil => intro b h; simp at h
  | cons g t ih =>
    intro b _
    rw [endsLine_cons]
    cases t with
    | nil => simp [endsLine]
    | cons h u =>
      rw [ih _ (by simp)]
      simp

private theorem chain_take : ∀ (l : List Glyph) (c : Char) (s : Style) (k : Nat),
    chainOK c s l = true → chainOK c s (l.take k) = true := by
  intro l
  induction l with
  | nil => intro c s k h; simp [chainOK]
  | cons g t ih =>
    intro c s k h
    cases k with
    | zero => simp [chainOK]
    | succ k =>
      simp only [chainOK, Bool.and_eq_true, List.take_succ_cons] at h ⊢
      exact ⟨h.1, ih _ _ _ h.2⟩

private theorem uniform_take (l : List Glyph) (k : Nat) (h : uniformL l = true) : uniformL (l.take k) = true := by
  cases l with
  | nil => simp [uniformL]
  | cons g t =>
    cases k with
    | zero => simp [uniformL]
    | succ k =>
      simp only [List.take_succ_cons, uniformL] at h ⊢
      exact chain_take _ _ _ _ h

private theorem uniform_drop : ∀ (k : Nat) (l : List Glyph), uniformL l = true → uniformL (l.drop k) = true := by
  intro k
  induction k with
  | zero => intro l h; simpa using h
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp [uniformL]
    | cons g t =>
      simp only [List.drop_succ_cons]
      apply ih
      cases t with
      | nil => rfl
      | cons x u =>
        simp only [uniformL, chainOK, Bool.and_eq_true] at h ⊢
        exact h.2

private theorem para_core (L mid' : List Glyph) (a b : Nat) (hu : uniformL L = true) (hab : a ≤ b)
    (hb : b ≤ L.length) (ha0 : a = 0 ∨ ((L.map (·.char))[a - 1]! == '\n') = true)
    (hb0 : b = L.length ∨ (a < b ∧ ((L.map (·.char))[b - 1]! == '\n') = true))
    (hm : mid'.map (·.char) = ((L.drop a).take (b - a)).map (·.char)) :
    (normL true {} (L.take a ++ mid' ++ L.drop b)).take a = L.take a ∧
    (normL true {} (L.take a ++ mid' ++ L.drop b)).drop b = L.drop b := by
  have hlen : mid'.length = b - a := by
    have := congrArg List.length hm
    simp only [List.length_map, List.length_take, List.length_drop] at this
    omega
  obtain ⟨p2, e1⟩ := normL_append (mid' ++ L.drop b) (L.take a) true {}
  obtain ⟨p3, e2⟩ := normL_append (L.drop b) mid' (endsLine true (L.take a)) p2
  have hpre : normL true {} (L.take a) = L.take a := uniform_fix _ _ (uniform_take _ _ hu)
  have hpl : (L.take a).length = a := by simp only [List.length_take]; omega
  have hE1 : endsLine true (L.take a) = true := by
    by_cases h0 : a = 0
    · subst h0; rfl
    · rcases ha0 with h | h
      · exact absurd h h0
      · rw [endsLine_idx _ _ (by omega), hpl, ← h]
        congr 1
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_take]
        simp only [show a - 1 < a from by omega, ↓reduceIte]
  rw [List.append_assoc, e1, hpre, e2, hE1]
  constructor
  · rw [List.take_left' hpl]
  · rw [← List.append_assoc, List.drop_left' (by simp only [List.length_append, normL_length, hpl, hlen]; omega)]
    rcases hb0 with h | ⟨h1, h2⟩
    · have : L.drop b = [] := by rw [h]; simp
      rw [this]; simp [normL]
    · have hE2 : endsLine true mid' = true := by
        rw [endsLine_idx _ _ (by omega), hm, hlen, ← h2]
        congr 1
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, List.getElem?_drop]
        simp only [show b - a - 1 < b - a from by omega, ↓reduceIte]
        rw [show a + (b - a - 1) = b - 1 from by omega]
      rw [hE2]
      exact uniform_fix _ _ (uniform_drop _ _ hu)

private theorem lineStart_nl (doc : Document) (i : Nat) :
    lineStart doc i = 0 ∨ doc[lineStart doc i - 1]!.char = '\n' := by
  induction i with
  | zero => left; simp [lineStart]
  | succ i ih =>
    unfold lineStart
    simp only [getD_bang]
    split
    · exact ih
    · rename_i h; right; simpa using h

private theorem lineEndFrom_nl (doc : Document) : ∀ (fuel i : Nat), doc.size ≤ i + fuel →
    lineEndFrom doc fuel i < doc.size → doc[lineEndFrom doc fuel i]!.char = '\n' := by
  intro fuel
  induction fuel with
  | zero => intro i h1 h2; simp only [lineEndFrom] at h2; omega
  | succ f ih =>
    intro i h1
    unfold lineEndFrom
    simp only [getD_bang]
    split
    · exact ih (i + 1) (by omega)
    · rename_i c
      intro h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at c
      simpa using c h2

private theorem paragraphRange_facts (doc : Document) (a b : Nat) (hab : a ≤ b) (hb : b ≤ doc.size) :
    ((paragraphRange doc a b).1 = 0 ∨ doc[(paragraphRange doc a b).1 - 1]!.char = '\n') ∧
    ((paragraphRange doc a b).2 = doc.size ∨
      ((paragraphRange doc a b).1 < (paragraphRange doc a b).2 ∧
        doc[(paragraphRange doc a b).2 - 1]!.char = '\n')) := by
  have h1 := lineStart_le doc a
  have h4 : a ≤ (if b > a then b - 1 else b) ∧ (if b > a then b - 1 else b) ≤ doc.size := by
    split <;> omega
  simp only [paragraphRange, lineEnd]
  generalize (if b > a then b - 1 else b) = q at h4 ⊢
  have h2 := lineEndFrom_bounds doc (doc.size - q) q
  have h3 := lineEndFrom_nl doc (doc.size - q) q (by omega)
  refine ⟨lineStart_nl doc a, ?_⟩
  generalize lineEndFrom doc (doc.size - q) q = r at h2 h3 ⊢
  by_cases hr : r + 1 ≤ doc.size
  · right; rw [Nat.min_eq_left hr]; exact ⟨by omega, by simpa using h3 (by omega)⟩
  · left; rw [Nat.min_eq_right (by omega)]

private theorem map_char_idx (d : Document) (i : Nat) (h : i < d.size) :
    (d.toList.map (·.char))[i]! = d[i]!.char := by
  rw [getElem!_pos d i h, getElem!_pos _ i (by simpa using h)]
  simp

private theorem paragraphPatch_inl (st st' : Style) (p : Lean.Json) (h : paragraphPatch st p = .ok st') :
    (st'.bold, st'.italic, st'.underline, st'.font, st'.size, st'.color, st'.colorSpace) =
      (st.bold, st.italic, st.underline, st.font, st.size, st.color, st.colorSpace) := by
  unfold paragraphPatch at h
  peel h
  all_goals (try (split at h))
  all_goals (first | (cases h; rfl) | (simp [throw, throwThe, MonadExceptOf.throw] at h; done))

private theorem normL_map_cpart (l : List Glyph) : ∀ b p,
    (normL b p l).map Spec.characterPart = l.map Spec.characterPart := by
  induction l with
  | nil => intro b p; simp [normL]
  | cons g t ih => intro b p; simp [normL, ih, Spec.characterPart, copyParagraph]

theorem paragraph_formatting_touches_only_the_selected_paragraphs :
    Spec.paragraph_formatting_touches_only_the_selected_paragraphs := by
  unfold Spec.paragraph_formatting_touches_only_the_selected_paragraphs
  intro e next patch h hu
  unfold State.setParagraph checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last c.1 c.2
    have hf := paragraphRange_facts e.now.doc e.now.first e.now.last c.1 c.2
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hk := arr_mapM_key (fun g : Glyph => g.char) _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        rfl) _ _ hy
      have hc := arr_mapM_key Spec.characterPart _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        have hp := paragraphPatch_inl _ _ _ ‹paragraphPatch _ _ = Except.ok _›
        simp only [Prod.mk.injEq] at hp
        simp only [Spec.characterPart, hp]) _ _ hy
      generalize (paragraphRange e.now.doc e.now.first e.now.last).1 = A at *
      generalize (paragraphRange e.now.doc e.now.first e.now.last).2 = B at *
      obtain ⟨hp1, hp2⟩ := ext_pre e.now.doc A (by omega)
      have ha : A = 0 ∨ ((e.now.doc.toList.map (·.char))[A - 1]! == '\n') = true := by
        by_cases h0 : A = 0
        · exact Or.inl h0
        · rcases hf.1 with h | h
          · exact absurd h h0
          · right; rw [map_char_idx _ _ (by omega), h]; rfl
      have hb : B = e.now.doc.toList.length ∨ (A < B ∧ ((e.now.doc.toList.map (·.char))[B - 1]! == '\n') = true) := by
        rcases hf.2 with h | ⟨h1, h2⟩
        · left; simpa using h
        · right; refine ⟨h1, ?_⟩; rw [map_char_idx _ _ (by omega), h2]; rfl
      have core := para_core e.now.doc.toList _ A B ((uniform_iff _).mp hu) hr.1 (by simpa using hr.2) ha hb (by
        rw [hk]; simp only [Array.toList_extract, List.extract_eq_take_drop])
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [normalize_toList, Array.toList_append, hp1, ext_post]; exact core.1
      · simp only [normalize_toList, Array.toList_append, hp1, ext_post]; exact core.2
      · rw [normalize_toList, normL_map_cpart]
        exact splice_map_key Spec.characterPart e.now.doc _ A B hr.1 hc
  · simp [c, bind, Except.bind] at h

private theorem mapM_rel (f : Glyph → Except String Glyph) :
    ∀ (l l' : List Glyph), l.mapM f = .ok l' → l'.length = l.length ∧
      ∀ i, i < l.length → f l[i]! = .ok l'[i]! := by
  intro l
  induction l with
  | nil => intro l' h; simp [pure, Except.pure] at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons a t ih =>
    intro l' h
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · cases h
        obtain ⟨h1, h2⟩ := ih _ ‹_›
        refine ⟨by simp [h1], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using ‹f a = Except.ok _›
        | succ i => simpa using h2 i (by simpa using hi)

private theorem arr_mapM_rel (f : Glyph → Except String Glyph) (xs ys : Document) (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ i, i < xs.size → f xs[i]! = .ok ys[i]! := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : xs.toList.mapM f with
  | error m => simp [hm, Functor.map, Except.map] at h
  | ok l =>
    simp [hm, Functor.map, Except.map] at h
    subst h
    obtain ⟨h1, h2⟩ := mapM_rel f _ _ hm
    refine ⟨by simpa using h1, ?_⟩
    intro i hi
    have := h2 i (by simpa using hi)
    cases xs
    simpa using this

private theorem splice_get (d mid : Document) (a b i : Nat) (hi1 : a ≤ i) (hi2 : i < b) (hb : b ≤ d.size)
    (hm : mid.size = b - a) : (d.extract 0 a ++ mid ++ d.extract b d.size)[i]! = mid[i - a]! := by
  have hsa : (d.extract 0 a).size = a := by simp; omega
  rw [getElem!_pos _ i (by simp only [Array.size_append, hsa, hm]; omega), getElem!_pos mid (i - a) (by omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, hsa, hm]; omega),
    Array.getElem_append_right (by rw [hsa]; exact hi1)]
  simp only [hsa]

private theorem extract_get (d : Document) (a b k : Nat) (hk : a + k < b) (hb : b ≤ d.size) :
    (d.extract a b)[k]! = d[a + k]! := by
  rw [getElem!_pos _ k (by simp; omega), getElem!_pos d (a + k) (by omega)]
  simp

private theorem splice_rel (f : Glyph → Except String Glyph) (d mid : Document) (a b i : Nat) (hi1 : a ≤ i)
    (hi2 : i < b) (hb : b ≤ d.size) (hy : (d.extract a b).mapM f = .ok mid) :
    ∃ g', (d.extract 0 a ++ mid ++ d.extract b d.size)[i]! = g' ∧ f d[i]! = .ok g' := by
  obtain ⟨hs, hrel⟩ := arr_mapM_rel f _ _ hy
  have hsz : (d.extract a b).size = b - a := by simp; omega
  refine ⟨_, rfl, ?_⟩
  rw [splice_get d mid a b i hi1 hi2 hb (by omega)]
  have := hrel (i - a) (by omega)
  rw [extract_get d a b (i - a) (by omega) hb, show a + (i - a) = i from by omega] at this
  exact this

private theorem fieldOr_absent {α : Type} [Lean.FromJson α] (j : Lean.Json) (key : String) (x : α) (m : String)
    (h : j.getObjVal? key = .error m) : fieldOr j key x = .ok x := by
  unfold fieldOr; simp [h, pure, Except.pure]

private theorem inline_bold (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "bold" = .error m) : s'.bold = s.bold := by
  have hf := fieldOr_absent p "bold" s.bold m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)
private theorem inline_italic (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "italic" = .error m) : s'.italic = s.italic := by
  have hf := fieldOr_absent p "italic" s.italic m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)
private theorem inline_underline (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "underline" = .error m) : s'.underline = s.underline := by
  have hf := fieldOr_absent p "underline" s.underline m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)
private theorem inline_size (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "size" = .error m) : s'.size = s.size := by
  have hf := fieldOr_absent p "size" s.size m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)
private theorem inline_font (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "font" = .error m) : s'.font = s.font.trimAscii.toString := by
  have hf := fieldOr_absent p "font" s.font m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)
private theorem inline_color (s s' : Style) (p : Lean.Json) (m : String) (h : inlinePatch s p = .ok s')
    (hm : p.getObjVal? "color" = .error m) : s'.color = s.color.toLower := by
  have hf := fieldOr_absent p "color" s.color m hm
  unfold inlinePatch at h; simp only [hf] at h; peel h; all_goals (cases h; rfl)

theorem character_formatting_changes_only_named_properties :
    Spec.character_formatting_changes_only_named_properties := by
  unfold Spec.character_formatting_changes_only_named_properties
  intro e next patch h i hi1 hi2
  unfold State.setInline checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      obtain ⟨g', eg, hr⟩ := splice_rel _ e.now.doc _ e.now.first e.now.last i hi1 hi2 c.2 hy
      dsimp only
      rw [eg]
      split at hr
      · simp at hr
      · rename_i st hst
        cases hr
        exact ⟨rfl, hst, fun m hm => inline_bold _ _ _ m hst hm, fun m hm => inline_italic _ _ _ m hst hm,
          fun m hm => inline_underline _ _ _ m hst hm, fun m hm => inline_size _ _ _ m hst hm,
          fun m hm => inline_font _ _ _ m hst hm, fun m hm => inline_color _ _ _ m hst hm⟩
  · simp [c, bind, Except.bind] at h

theorem bold_italic_underline_touch_only_the_selection :
    Spec.bold_italic_underline_touch_only_the_selection := by
  unfold Spec.bold_italic_underline_touch_only_the_selection
  intro e next kind h
  unfold State.format checkRange at h
  peel h
  all_goals cases h
  · rename_i heq
    refine ⟨fun _ => rfl, fun hlt => ?_⟩
    have : e.now.first = e.now.last := by simpa using heq
    omega
  · rename_i hck hne
    have c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true := by
      by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
      · exact c
      · simp [c, throw, throwThe, MonadExceptOf.throw] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    refine ⟨fun heq => ?_, fun hlt => ?_⟩
    · exact absurd (by simpa using heq) hne
    · rw [commit_now]
      obtain ⟨hp1, hp2⟩ := ext_pre e.now.doc e.now.first (by omega)
      have hsz : (e.now.doc.extract e.now.first e.now.last).size = e.now.last - e.now.first := by simp; omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [Array.toList_append]
        rw [three_take _ _ _ _ hp2, hp1]
      · simp only [Array.toList_append]
        rw [three_drop _ _ _ e.now.last (by rw [hp2]; simp only [Array.length_toList, Array.size_map, hsz]; omega),
          ext_post]
      · intro i hi1 hi2
        simp only
        rw [splice_get e.now.doc _ e.now.first e.now.last i hi1 hi2 c.2 (by simp only [Array.size_map, hsz])]
        rw [getElem!_pos _ (i - e.now.first) (by simp only [Array.size_map, hsz]; omega), Array.getElem_map]
        have hx := extract_get e.now.doc e.now.first e.now.last (i - e.now.first) (by omega) c.2
        rw [getElem!_pos _ (i - e.now.first) (by omega), show e.now.first + (i - e.now.first) = i from by omega] at hx
        rw [hx]
        exact ⟨rfl, rfl⟩

private theorem normL_start : ∀ (l : List Glyph) (b : Bool) (p : Style) (i : Nat), i < l.length →
    (i = 0 → b = true) → (0 < i → (l[i - 1]!.char == '\n') = true) → (normL b p l)[i]! = l[i]! := by
  intro l
  induction l with
  | nil => intro b p i h; simp at h
  | cons g t ih =>
    intro b p i hi h0 h1
    cases i with
    | zero =>
      have := h0 rfl
      subst this
      simp [normL, copy_self]
    | succ j =>
      simp only [normL, List.getElem!_cons_succ]
      apply ih _ _ j (by simpa using hi)
      · intro hj; subst hj; simpa using h1 (by omega)
      · intro hj
        have := h1 (by omega)
        rw [show j + 1 - 1 = (j - 1) + 1 from by omega, List.getElem!_cons_succ] at this
        exact this

local macro "ppatch " h:ident hf:ident : tactic =>
  `(tactic| (unfold paragraphPatch at $h:ident
             simp only [$hf:ident] at $h:ident
             simp only [bind, Except.bind, pure, Except.pure] at $h:ident
             repeat (split at $h:ident <;> try (simp at $h:ident; done))
             all_goals (try (split at $h:ident))
             all_goals (first | (cases $h:ident; rfl) | (simp [throw, throwThe, MonadExceptOf.throw] at $h:ident; done))))

private theorem para_alignment (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "alignment" = .error m) : s'.alignment = s.alignment := by
  have hf := fieldOr_absent p "alignment" s.alignment m hm
  ppatch h hf
private theorem para_indent (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "indent" = .error m) : s'.indent = s.indent := by
  have hf := fieldOr_absent p "indent" s.indent m hm
  ppatch h hf
private theorem para_firstIndent (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "firstIndent" = .error m) : s'.firstIndent = s.firstIndent := by
  have hf := fieldOr_absent p "firstIndent" s.firstIndent m hm
  ppatch h hf
private theorem para_rightIndent (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "rightIndent" = .error m) : s'.rightIndent = s.rightIndent := by
  have hf := fieldOr_absent p "rightIndent" s.rightIndent m hm
  ppatch h hf
private theorem para_spaceBefore (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "spaceBefore" = .error m) : s'.spaceBefore = s.spaceBefore := by
  have hf := fieldOr_absent p "spaceBefore" s.spaceBefore m hm
  ppatch h hf
private theorem para_spaceAfter (s s' : Style) (p : Lean.Json) (m : String) (h : paragraphPatch s p = .ok s')
    (hm : p.getObjVal? "spaceAfter" = .error m) : s'.spaceAfter = s.spaceAfter := by
  have hf := fieldOr_absent p "spaceAfter" s.spaceAfter m hm
  ppatch h hf

theorem paragraph_formatting_sets_the_named_settings :
    Spec.paragraph_formatting_sets_the_named_settings := by
  unfold Spec.paragraph_formatting_sets_the_named_settings
  intro e next patch h i hi1 hi2 hstart
  unfold State.setParagraph checkRange at h
  by_cases c : (decide (e.now.first ≤ e.now.last) && decide (e.now.last ≤ e.now.doc.size)) = true
  · simp only [c] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have hr := paragraphRange_bounds e.now.doc e.now.first e.now.last c.1 c.2
    peel h
    all_goals
      cases h
      rw [commit_now]
      have hy := ‹Array.mapM _ _ = Except.ok _›
      have hk := arr_mapM_key (fun g : Glyph => g.char) _ (by
        intro a b hab
        repeat (split at hab <;> try (simp at hab; done))
        cases hab
        rfl) _ _ hy
      generalize (paragraphRange e.now.doc e.now.first e.now.last).1 = A at *
      generalize (paragraphRange e.now.doc e.now.first e.now.last).2 = B at *
      have hl := splice_map_key (fun g : Glyph => g.char) e.now.doc _ A B hr.1 hk
      obtain ⟨g', eg, hrel⟩ := splice_rel _ e.now.doc _ A B i hi1 hi2 hr.2 hy
      dsimp only
      generalize hX : e.now.doc.extract 0 A ++ _ ++ e.now.doc.extract B e.now.doc.size = X at hl eg ⊢
      have hXs : X.toList.length = e.now.doc.size := by
        have := congrArg List.length hl; simpa using this
      have hn : (normalizeParagraphs X)[i]! = X[i]! := by
        have e1 : ∀ (Y : Document) (j : Nat), Y[j]! = Y.toList[j]! := by intro Y j; cases Y; simp
        rw [e1, e1, normalize_toList]
        apply normL_start _ _ _ _ (by omega) (fun _ => rfl)
        intro hpos
        have hc : (X.toList.map (·.char))[i - 1]! = (e.now.doc.toList.map (·.char))[i - 1]! := by rw [hl]
        rw [map_char_idx e.now.doc (i - 1) (by omega), map_char_idx X (i - 1) (by simp at hXs; omega)] at hc
        rw [← e1, hc]
        rcases hstart with h0 | h0
        · omega
        · rw [h0]; rfl
      rw [hn, eg]
      split at hrel
      · simp at hrel
      · rename_i st hst
        cases hrel
        exact ⟨hst, fun m hm => para_alignment _ _ _ m hst hm, fun m hm => para_indent _ _ _ m hst hm,
          fun m hm => para_firstIndent _ _ _ m hst hm, fun m hm => para_rightIndent _ _ _ m hst hm,
          fun m hm => para_spaceBefore _ _ _ m hst hm, fun m hm => para_spaceAfter _ _ _ m hst hm⟩
  · simp [c, bind, Except.bind] at h

/-! ## Request and command tables; file contents; nesting limits -/

theorem commands_run_the_named_functions : Spec.commands_run_the_named_functions := by
  intro s
  repeat' apply And.intro
  all_goals (try intros)
  all_goals first
    | rfl
    | (simp only [State.applyCommand, bind, Except.bind, pure, Except.pure]
       split <;> rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem request_names_select_the_listed_commands :
    Spec.request_names_select_the_listed_commands := by
  intro j op hop
  repeat' apply And.intro
  all_goals intro h
  all_goals first
    | (subst h
       unfold parseRequest
       simp only [hop, bind, Except.bind]
       rfl)
    | (subst h
       simp [parseRequest, hop, bind, Except.bind, pure, Except.pure]; done)
    | (subst h
       simp only [parseRequest, hop, bind, Except.bind]
       cases h1 : j.getObjValAs? String "rtf" with
       | error m => rfl
       | ok v => (cases Rtf.read v <;> rfl))
    | (simp only [List.mem_cons, List.mem_nil_iff, not_or, or_false] at h
       unfold parseRequest
       simp only [hop, bind, Except.bind]
       split <;> first | (simp at h; done) | rfl)
theorem file_holds_only_the_listed_content : Spec.file_holds_only_the_listed_content := by
  intro s t h1 h2 h3 h4 h5 h6 h7
  unfold nativeFile
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem inlineList_error (recur : Array Lean.Json → Style → Except String Document)
    (styles : Array (String × Style)) (style : Style) (n : Lean.Json)
    (hn : ∃ m, Odt.inlineNode recur styles style n = .error m) :
    ∀ (l : List Lean.Json) (doc : Document), n ∈ l → ∃ m, Odt.inlineList recur styles style l doc = .error m := by
  intro l
  induction l with
  | nil => intro doc h; cases h
  | cons x rest ih =>
    intro doc h
    obtain ⟨m, hm⟩ := hn
    simp only [Odt.inlineList, bind, Except.bind]
    by_cases e : n = x
    · subst e; simp [hm]
    · have hin : n ∈ rest := by cases h with | head => exact absurd rfl e | tail _ h => exact h
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ih _ hin

private theorem span_error (recur : Array Lean.Json → Style → Except String Document)
    (styles : Array (String × Style)) (style : Style) (n : Lean.Json) (ht : Odt.tag n = "text:span")
    (hr : ∀ st, ∃ m, recur (Odt.children n) st = .error m) :
    ∃ m, Odt.inlineNode recur styles style n = .error m := by
  unfold Odt.inlineNode
  split
  · rename_i text
    have e : Odt.tag (Lean.Json.str text) = "" := rfl
    rw [e] at ht
    exact absurd ht (by decide)
  · simp only [ht, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact hr _

private theorem nested_refused : ∀ (levels : Nat) (nodes : Array Lean.Json) (styles : Array (String × Style))
    (style : Style), Spec.nestedSpans levels nodes →
    ∃ message, Odt.inlineContent levels nodes styles style = .error message := by
  intro levels
  induction levels with
  | zero => intro nodes styles style _; exact ⟨_, rfl⟩
  | succ k ih =>
    intro nodes styles style h
    obtain ⟨n, hn, ht, hd⟩ := h
    unfold Odt.inlineContent
    exact inlineList_error _ styles style n (span_error _ styles style n ht (fun st => ih _ styles st hd)) _ _ hn

theorem nesting_limits_are_enforced : Spec.nesting_limits_are_enforced := by
  refine ⟨?_, ?_⟩
  · intro p h
    simp [Rtf.step, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · exact nested_refused

/-! ## Tracked changes; the window description -/

theorem window_description_is_exactly_the_listed_entries :
    Spec.window_description_is_exactly_the_listed_entries := fun _ _ => rfl

theorem tracked_edit_records_what_it_replaced : Spec.tracked_edit_records_what_it_replaced := by
  intro e next a b added h
  obtain ⟨_, _, _, _, rfl⟩ := replaceRich_eq e next a b added h
  rw [commit_now]
  refine ⟨fun ht hne => ?_, fun ht => ?_⟩
  · have hrec : (decide (a ≠ b) || !added.isEmpty) = true := by
      rcases hne with h1 | h1
      · simp [h1]
      · have : added.isEmpty = false := by
          cases hh : added.isEmpty with
          | false => rfl
          | true => have := Array.isEmpty_iff.mp hh; subst this; simp at h1
        simp [this]
    refine ⟨{ id := e.now.nextId, first := a, last := a + added.size, before := e.now.doc.extract a b }, ?_,
      rfl, rfl, rfl, rfl⟩
    simp only [Snapshot.splice, ht, Bool.true_and]
    have hrec' : (a != b || !added.isEmpty) = true := by simpa using hrec
    simp [hrec']
  · simp [Snapshot.splice, ht]

theorem accepting_keeps_and_rejecting_restores : Spec.accepting_keeps_and_rejecting_restores := by
  intro e next id accept h
  unfold State.review at h
  cases hf : e.now.revisions.find? (·.id == id) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    cases accept with
    | true =>
      simp only [↓reduceIte, Except.ok.injEq] at h
      subst h
      rw [commit_now]
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun hc => Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · simp at h
      · rename_i restored hr
        cases h
        rw [commit_now]
        obtain ⟨h1, h2, _, _, rfl⟩ := replaceRich_eq _ restored r.first r.last r.before hr
        refine ⟨rfl, fun hc => Bool.noConfusion hc, fun _ => ?_⟩
        rw [commit_now]
        show (normalizeParagraphs (e.now.doc.extract 0 r.first ++ r.before ++
          e.now.doc.extract r.last e.now.doc.size)).toList.map Spec.characterPart = _
        have h2' : r.last ≤ e.now.doc.size := h2
        obtain ⟨hp1, _⟩ := ext_pre e.now.doc r.first (by omega)
        rw [normalize_toList, normL_map_cpart]
        simp only [Array.toList_append, List.map_append, hp1, ext_post]

namespace FindAll

private def Suf (N : Array Char) (f : Nat → Char) (L k : Nat) : Prop :=
  k ≤ L ∧ ∀ t, t < k → N[t]! = f (L - k + t)

private def Best (N : Array Char) (f : Nat → Char) (L B M : Nat) : Prop :=
  M ≤ B ∧ Suf N f L M ∧ ∀ k, k ≤ B → Suf N f L k → k ≤ M

private def G (N : Array Char) (t : Nat) : Char := N[1 + t]!

private def TabOK (N : Array Char) (T : Array Nat) (j : Nat) : Prop :=
  ∀ i, i < j → Best N (G N) i i T[i]!

private theorem best_bound {N : Array Char} {f : Nat → Char} {L B B' M : Nat} (h : Best N f L B M) (h1 : L ≤ B)
    (h2 : L ≤ B') : Best N f L B' M :=
  ⟨Nat.le_trans h.2.1.1 h2, h.2.1, fun k _ hk => h.2.2 k (Nat.le_trans hk.1 h1) hk⟩

private theorem best_weaken {N : Array Char} {f : Nat → Char} {L B B' M : Nat} (h : Best N f L B M) (h1 : B' ≤ B)
    (h2 : M ≤ B') : Best N f L B' M :=
  ⟨h2, h.2.1, fun k hk hs => h.2.2 k (Nat.le_trans hk h1) hs⟩

private theorem suf_border {N : Array Char} {f : Nat → Char} {L x j : Nat} (hx : Suf N f L x) (hj : Suf N f L j)
    (hlt : j < x) : Suf N (G N) (x - 1) j := by
  refine ⟨by omega, fun t ht => ?_⟩
  have a := hj.2 t ht
  have b := hx.2 (x - j + t) (by omega)
  have e1 : L - x + (x - j + t) = L - j + t := by have := hx.1; omega
  rw [e1] at b
  have e2 : 1 + (x - 1 - j + t) = x - j + t := by omega
  show N[t]! = N[1 + (x - 1 - j + t)]!
  rw [e2, a, b]

private theorem border_suf {N : Array Char} {f : Nat → Char} {L x k : Nat} (hx : Suf N f L x)
    (hk : Suf N (G N) (x - 1) k) (hpos : 0 < x) : Suf N f L k := by
  have := hx.1; have := hk.1
  refine ⟨by omega, fun t ht => ?_⟩
  have a : N[t]! = N[1 + (x - 1 - k + t)]! := hk.2 t ht
  have b := hx.2 (x - k + t) (by omega)
  have e1 : L - x + (x - k + t) = L - k + t := by omega
  have e2 : 1 + (x - 1 - k + t) = x - k + t := by omega
  rw [e1] at b; rw [e2] at a; rw [a, b]

private theorem fallback_spec (N : Array Char) (T : Array Nat) (f : Nat → Char) (L : Nat) (c : Char) :
    ∀ fuel x, x < fuel → TabOK N T x → Suf N f L x →
      (∀ j, j < N.size → Suf N f L j → N[j]! = c → j ≤ x) →
      Suf N f L (searchFallback T N c fuel x) ∧ searchFallback T N c fuel x ≤ x ∧
      (∀ j, j < N.size → Suf N f L j → N[j]! = c → j ≤ searchFallback T N c fuel x) ∧
      (searchFallback T N c fuel x = 0 ∨ N[searchFallback T N c fuel x]! = c) := by
  intro fuel
  induction fuel with
  | zero => intro x h; omega
  | succ fuel ih =>
    intro x hx tab suf good
    by_cases hc : (decide (x > 0) && c != N[x]!) = true
    · have e : searchFallback T N c (fuel + 1) x = searchFallback T N c fuel T[x - 1]! := by
        simp only [searchFallback, getD_bang]; simp only [hc, ↓reduceIte]
      have hpos : 0 < x := by simp at hc; exact hc.1
      have hne : N[x]! ≠ c := by simp at hc; exact fun h => hc.2 h.symm
      have b := tab (x - 1) (by omega)
      have hsuf := border_suf suf b.2.1 hpos
      have hle : T[x - 1]! ≤ x - 1 := b.1
      rw [e]
      obtain ⟨r1, r2, r3, r4⟩ := ih T[x - 1]! (by omega) (fun i hi => tab i (by omega)) hsuf (by
        intro j hj sj cj
        have hjx := good j hj sj cj
        have : j ≠ x := by intro e; subst e; exact hne cj
        exact b.2.2 j (by omega) (suf_border suf sj (by omega)))
      exact ⟨r1, by omega, r3, r4⟩
    · have e : searchFallback T N c (fuel + 1) x = x := by
        simp only [searchFallback, getD_bang]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      refine ⟨suf, Nat.le_refl _, good, ?_⟩
      simp at hc
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr (hc (by omega)).symm

private theorem advance_spec (N : Array Char) (T : Array Nat) (f : Nat → Char) (L x : Nat) (hm : 0 < N.size)
    (hx : x < N.size) (tab : TabOK N T x) (best : Best N f L (N.size - 1) x) :
    Best N f (L + 1) N.size (searchAdvance T N (f L) x) := by
  obtain ⟨r1, r2, r3, r4⟩ := fallback_spec N T f L (f L) (x + 1) x (by omega) tab best.2.1
    (fun j hj sj _ => best.2.2 j (by omega) sj)
  unfold searchAdvance
  simp only [getD_bang]
  generalize searchFallback T N (f L) (x + 1) x = r at *
  have step : ∀ k, Suf N f (L + 1) (k + 1) → Suf N f L k ∧ N[k]! = f L := by
    intro k sk
    have := sk.1
    refine ⟨⟨by omega, fun t ht => ?_⟩, ?_⟩
    · have h := sk.2 t (by omega); rw [h]; congr 1; omega
    · have h := sk.2 k (by omega); rw [h]; congr 1; omega
  by_cases hc : (f L == N[r]!) = true
  · simp only [hc, ↓reduceIte]
    have hc' : N[r]! = f L := by simp at hc; exact hc.symm
    have := r1.1
    refine ⟨by omega, ⟨by omega, ?_⟩, ?_⟩
    · intro t ht
      by_cases e : t = r
      · subst e; rw [hc']; congr 1; omega
      · have h := r1.2 t (by omega); rw [h]; congr 1; omega
    · intro k hk sk
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨s', c'⟩ := step k sk
        have := r3 k (by omega) s' c'
        omega
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    have hne : N[r]! ≠ f L := by intro h; apply hc; simp [h]
    have h0 : r = 0 := by
      rcases r4 with h | h
      · exact h
      · exact absurd h hne
    subst h0
    refine ⟨by omega, ⟨by omega, fun t ht => by omega⟩, ?_⟩
    intro k hk sk
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨s', c'⟩ := step k sk
      have h := r3 k (by omega) s' c'
      have : k = 0 := by omega
      subst this
      exact absurd c' hne

private theorem set_get (T : Array Nat) (i j y : Nat) (hi : i < T.size) :
    (T.set! i y)[j]! = if j = i then y else T[j]! := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases e : j = i
  · subst e; simp [hi]
  · simp only [e, ↓reduceIte]
    by_cases hj : j < T.size
    · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj, Array.getElem_setIfInBounds]
      simp [Ne.symm e]
      exact hj
    · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

private theorem table_spec (N : Array Char) (hm : 0 < N.size) : ∀ fuel i x T, 1 ≤ i → i + fuel = N.size →
    T.size = N.size → TabOK N T i → Best N (G N) (i - 1) (N.size - 1) x →
    TabOK N (searchTable N fuel i x T) N.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro i x T h1 h2 _ tab _
    simp only [searchTable]
    have : i = N.size := by omega
    rw [← this]; exact tab
  | succ fuel ih =>
    intro i x T h1 h2 hs tab best
    simp only [searchTable, getD_bang]
    have := best.1
    have := best.2.1.1
    have adv := advance_spec N T (G N) (i - 1) x hm (by omega) (fun j hj => tab j (by omega)) best
    have ec : G N (i - 1) = N[i]! := by
      show N[1 + (i - 1)]! = N[i]!
      rw [show 1 + (i - 1) = i from by omega]
    rw [ec, show i - 1 + 1 = i from by omega] at adv
    generalize searchAdvance T N N[i]! x = y at *
    refine ih (i + 1) y (T.set! i y) (by omega) (by omega) (by simp [hs]) ?_ ?_
    · intro j hj
      rw [set_get T i j y (by omega)]
      by_cases e : j = i
      · subst e; simp only [↓reduceIte]; exact best_bound adv (by omega) (by omega)
      · simp only [e, ↓reduceIte]; exact tab j (by omega)
    · rw [show i + 1 - 1 = i from by omega]
      exact best_bound adv (by omega) (by omega)

private def lc (cs : Bool) (g : Glyph) : Char := if cs then g.char else unicodeLower g.char
private def F (doc : Document) (cs : Bool) (s t : Nat) : Char := lc cs doc[s + t]!
private def Occ (doc : Document) (N : Array Char) (cs : Bool) (p : Nat) : Prop :=
  ∀ t, t < N.size → N[t]! = lc cs doc[p + t]!

private structure Out (doc : Document) (N : Array Char) (cs : Bool) (R : Array Nat) (i s : Nat) : Prop where
  all : ∀ p, p + N.size ≤ i → Occ doc N cs p → ∃ q ∈ R.toList, q ≤ p ∧ p < q + N.size
  last : s = 0 ∨ ∃ q ∈ R.toList, q + N.size = s
  real : ∀ q ∈ R.toList, Occ doc N cs q ∧ q + N.size ≤ s
  apart : R.toList.Pairwise (fun a b => a + N.size ≤ b)

private theorem scan_spec (doc : Document) (N : Array Char) (cs : Bool) (T : Array Nat) (hm : 0 < N.size)
    (tab : TabOK N T N.size) :
    ∀ fuel i x found s, i + fuel = doc.size → s ≤ i → Best N (F doc cs s) (i - s) (N.size - 1) x →
      Out doc N cs found i s →
      ∃ s', s' ≤ doc.size ∧ Out doc N cs (searchScan doc N cs T fuel i x found) doc.size s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro i x found s h1 h2 _ out
    have : i = doc.size := by omega
    subst this
    exact ⟨s, h2, out⟩
  | succ fuel ih =>
    intro i x found s h1 h2 best out
    simp only [searchScan, getD_bang]
    have := best.1
    have ec : (if cs = true then doc[i]!.char else unicodeLower doc[i]!.char) = F doc cs s (i - s) := by
      unfold F lc; rw [show s + (i - s) = i from by omega]
    rw [ec]
    have adv := advance_spec N T (F doc cs s) (i - s) x hm (by omega) (fun j hj => tab j (by omega)) best
    generalize searchAdvance T N (F doc cs s (i - s)) x = y at *
    by_cases hy : (y == N.size) = true
    · simp only [hy, ↓reduceIte]
      have hy' : y = N.size := by simpa using hy
      subst hy'
      have sm := adv.2.1
      have hle := sm.1
      have occ : Occ doc N cs (i + 1 - N.size) := by
        intro t ht
        rw [sm.2 t ht]
        show lc cs doc[s + (i - s + 1 - N.size + t)]! = _
        rw [show s + (i - s + 1 - N.size + t) = i + 1 - N.size + t from by omega]
      refine ih (i + 1) 0 _ (i + 1) (by omega) (Nat.le_refl _)
        ⟨Nat.zero_le _, ⟨Nat.zero_le _, fun t ht => by omega⟩, fun k _ sk => by have := sk.1; omega⟩ ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp op
        by_cases h : p + N.size ≤ i
        · obtain ⟨q, hq, h⟩ := out.all p h op
          exact ⟨q, by simp [hq], h⟩
        · exact ⟨i + 1 - N.size, by simp, by omega, by omega⟩
      · exact Or.inr ⟨i + 1 - N.size, by simp, by omega⟩
      · intro q hq
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | hq
        · have := out.real q hq; exact ⟨this.1, by omega⟩
        · subst hq; exact ⟨occ, by omega⟩
      · simp only [Array.toList_push, List.pairwise_append, List.pairwise_cons, List.mem_singleton]
        refine ⟨out.apart, ⟨(by intro a h; cases h), List.Pairwise.nil⟩, ?_⟩
        intro a ha b hb
        subst hb
        have := (out.real a ha).2
        omega
    · simp only [Bool.eq_false_iff.mpr hy, Bool.false_eq_true, ↓reduceIte]
      have hy' : y ≠ N.size := by simpa using hy
      have := adv.1
      refine ih (i + 1) y found s (by omega) (by omega) ?_ ?_
      · rw [show i + 1 - s = i - s + 1 from by omega]
        exact best_weaken adv (by omega) (by omega)
      · refine ⟨?_, out.last, out.real, out.apart⟩
        intro p hp op
        by_cases h : p + N.size ≤ i
        · exact out.all p h op
        · by_cases hps : s ≤ p
          · exfalso
            have : Suf N (F doc cs s) (i - s + 1) N.size := by
              refine ⟨by omega, fun t ht => ?_⟩
              rw [op t ht]
              show _ = lc cs doc[s + (i - s + 1 - N.size + t)]!
              rw [show s + (i - s + 1 - N.size + t) = p + t from by omega]
            have := adv.2.2 N.size (Nat.le_refl _) this
            omega
          · rcases out.last with h0 | ⟨q, hq, e⟩
            · omega
            · exact ⟨q, hq, by omega, by omega⟩
private theorem positions_spec (doc : Document) (N : Array Char) (cs : Bool) (hm : 0 < N.size) :
    ∃ s', s' ≤ doc.size ∧ Out doc N cs (searchPositions doc N cs) doc.size s' := by
  have z : ∀ B, Best N (G N) 0 B 0 :=
    fun B => ⟨Nat.zero_le _, ⟨Nat.zero_le _, fun t ht => by omega⟩, fun k _ sk => sk.1⟩
  have tab := table_spec N hm (N.size - 1) 1 0 (Array.replicate N.size 0) (Nat.le_refl _) (by omega) (by simp)
    (by
      intro i hi
      have : i = 0 := by omega
      subst this
      have e : (Array.replicate N.size 0)[0]! = 0 := by
        rw [getElem!_pos _ 0 (by simpa using hm)]; simp
      rw [e]; exact z 0)
    (z _)
  unfold searchPositions
  exact scan_spec doc N cs _ hm tab doc.size 0 0 #[] 0 (by omega) (Nat.le_refl _)
    ⟨Nat.zero_le _, ⟨Nat.zero_le _, fun t ht => by omega⟩, fun k _ sk => sk.1⟩
    ⟨fun p hp _ => by omega, Or.inl rfl, fun q hq => by simp at hq, by simp⟩

private def lowered (cs : Bool) (needle : Array Char) : Array Char :=
  needle.map fun c => if cs then c else unicodeLower c

private theorem occ_iff (doc : Document) (needle : Array Char) (cs : Bool) (p : Nat) (hm : 0 < needle.size) :
    matchAt doc needle p cs = true ↔ (p + needle.size ≤ doc.size ∧ Occ doc (lowered cs needle) cs p) := by
  have hne : needle.isEmpty = false := by
    cases h : needle.isEmpty with
    | false => rfl
    | true => have := Array.isEmpty_iff.mp h; subst this; simp at hm
  have key : ∀ t, t < needle.size →
      (sameChar cs doc[p + t]!.char needle[t]! = true ↔ (lowered cs needle)[t]! = lc cs doc[p + t]!) := by
    intro t ht
    have e : (lowered cs needle)[t]! = if cs then needle[t]! else unicodeLower needle[t]! := by
      unfold lowered
      rw [getElem!_pos _ t (by simpa using ht), getElem!_pos needle t ht]
      simp
    rw [e]
    unfold sameChar lc
    cases cs
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]; exact eq_comm
    · simp only [↓reduceIte, beq_iff_eq]; exact eq_comm
  unfold matchAt Occ
  simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  have hs : (lowered cs needle).size = needle.size := by simp [lowered]
  rw [hs]
  exact ⟨fun ⟨a, b⟩ => ⟨a, fun t ht => (key t ht).mp (b t ht)⟩, fun ⟨a, b⟩ => ⟨a, fun t ht => (key t ht).mpr (b t ht)⟩⟩

private theorem keep_all (doc : Document) (needle : Array Char) (cs : Bool) : ∀ (l : List Nat) (acc : Array Nat) (e : Nat),
    l.Pairwise (fun a b => a + needle.size ≤ b) → (∀ q ∈ l, e ≤ q ∧ matchAt doc needle q cs = true) →
    (l.foldl (keepReal doc needle cs) (acc, e)).1.toList = acc.toList ++ l := by
  intro l
  induction l with
  | nil => intro acc e _ _; simp
  | cons q l ih =>
    intro acc e hp hq
    have h1 := hq q (by simp)
    have ek : keepReal doc needle cs (acc, e) q = (acc.push q, q + needle.size) := by
      unfold keepReal
      simp [h1.1, h1.2]
    simp only [List.foldl_cons, ek]
    rw [ih (acc.push q) (q + needle.size) (List.pairwise_cons.mp hp).2
      (fun x hx => ⟨(List.pairwise_cons.mp hp).1 x hx, (hq x (by simp [hx])).2⟩)]
    simp

private theorem find_complete (doc : Document) (query : String) (cs : Bool) (found : Array Nat)
    (h : findMatches doc query cs = .ok found) (p : Nat)
    (hp : matchAt doc (normalizeNewlines query).toList.toArray p cs = true) :
    ∃ q ∈ found, q ≤ p ∧ p < q + (normalizeNewlines query).toList.toArray.size := by
  obtain ⟨needle, en⟩ : ∃ needle : Array Char, needle = (normalizeNewlines query).toList.toArray := ⟨_, rfl⟩
  rw [← en] at hp ⊢
  unfold findMatches at h
  simp only [← en] at h
  have hm : 0 < needle.size := by
    cases hs : needle.size with
    | zero => unfold matchAt at hp; simp [Array.size_eq_zero_iff.mp hs] at hp
    | succ n => omega
  have hne : needle.isEmpty = false := by
    cases h' : needle.isEmpty with
    | false => rfl
    | true => have := Array.isEmpty_iff.mp h'; subst this; simp at hm
  simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  have hsz : (lowered cs needle).size = needle.size := by simp [lowered]
  obtain ⟨s', _, out⟩ := positions_spec doc (lowered cs needle) cs (by omega)
  have hkeep := keep_all doc needle cs (searchPositions doc (lowered cs needle) cs).toList #[] 0
    (by have := out.apart; rw [hsz] at this; exact this)
    (fun q hq => ⟨Nat.zero_le _, (occ_iff doc needle cs q hm).mpr ⟨by
      have := (out.real q hq).2; omega, (out.real q hq).1⟩⟩)
  obtain ⟨hp1, hp2⟩ := (occ_iff doc needle cs p hm).mp hp
  obtain ⟨q, hq, h1, h2⟩ := out.all p (by omega) hp2
  refine ⟨q, ?_, h1, by omega⟩
  rw [← h, ← Array.mem_toList_iff, ← Array.foldl_toList]
  have : q ∈ ((searchPositions doc (lowered cs needle) cs).toList.foldl (keepReal doc needle cs) (#[], 0)).1.toList := by
    rw [hkeep]; simp [hq]
  exact this
/-! ## Replace All -/

private def step1 (rep : List Char) (m : Nat) (t : List Char) (p : Nat) : List Char := t.take p ++ rep ++ t.drop (p + m)

private theorem replaceEach_chars
    (RR : ∀ (e next : State) (a b : Nat) (added : Document), e.replaceRich a b added = .ok next →
      next.now.doc.toList.map (·.char) =
        (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++ (e.now.doc.toList.drop b).map (·.char))
    (orig : Document) (rep : String) (m : Nat) : ∀ (l : List Nat) (s n : State),
    replaceEach orig rep m l s = .ok n →
    n.now.doc.toList.map (·.char) = l.foldl (step1 rep.toList m) (s.now.doc.toList.map (·.char)) := by
  intro l
  induction l with
  | nil => intro s n h; simp [replaceEach, pure, Except.pure] at h; subst h; rfl
  | cons p l ih =>
    intro s n h
    unfold replaceEach at h
    simp only [getD_bang] at h
    cases hr : s.replaceRich p (p + m) (textDocument rep orig[p]!.style) with
    | error msg => simp [hr, bind, Except.bind] at h
    | ok s1 =>
      simp only [hr, bind, Except.bind] at h
      rw [ih s1 n h, List.foldl_cons]
      congr 1
      rw [RR s s1 p (p + m) _ hr]
      simp [step1, textDocument, List.map_take, List.map_drop]
      exact List.map_id' _

private theorem replaceAll_chars
    (RR : ∀ (e next : State) (a b : Nat) (added : Document), e.replaceRich a b added = .ok next →
      next.now.doc.toList.map (·.char) =
        (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++ (e.now.doc.toList.drop b).map (·.char))
    (CS : ∀ (e : State) (s : Snapshot), (e.commit s).now = s)
    (e next : State) (query replacement : String) (cs : Bool) (count : Nat)
    (h : e.replaceAll query replacement cs = .ok (next, count)) :
    ∃ found, findMatches e.now.doc query cs = .ok found ∧ count = found.size ∧
      next.now.doc.toList.map (·.char) =
        found.toList.foldr (fun p t => t.take p ++ (normalizeNewlines replacement).toList ++
          t.drop (p + (normalizeNewlines query).length)) (e.now.doc.toList.map (·.char)) := by
  unfold State.replaceAll at h
  cases hf : findMatches e.now.doc query cs with
  | error m => simp [hf, bind, Except.bind] at h
  | ok found =>
    refine ⟨found, rfl, ?_⟩
    simp only [hf, bind, Except.bind] at h
    split at h
    · rename_i hemp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      have : found = #[] := Array.isEmpty_iff.mp hemp
      subst this
      exact ⟨rfl, rfl⟩
    · cases hc : checkText (normalizeNewlines replacement) with
      | error m => simp [hc] at h
      | ok u =>
        simp only [hc] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases hr : e.replaceFound found (normalizeNewlines replacement) (normalizeNewlines query).length with
          | error m => simp [hr] at h
          | ok v =>
            simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1 h2
            refine ⟨rfl, ?_⟩
            unfold State.replaceFound at hr
            cases h1 : replaceEach e.now.doc (normalizeNewlines replacement) (normalizeNewlines query).length
                found.toList.reverse e with
            | error m => simp [h1, bind, Except.bind] at hr
            | ok s1 =>
              simp only [h1, bind, Except.bind] at hr
              split at hr
              · simp at hr
              · rename_i sel hsel
                simp only [pure, Except.pure, Except.ok.injEq] at hr
                subst hr
                rw [CS]
                have hd : sel.now.doc = s1.now.doc := by
                  unfold State.select at hsel
                  simp only [bind, Except.bind, pure, Except.pure] at hsel
                  split at hsel
                  · simp at hsel
                  · cases hsel; rfl
                rw [hd, replaceEach_chars RR _ _ _ _ _ _ h1, List.foldl_reverse]
                rfl
end FindAll

theorem find_misses_no_occurrence : Spec.find_misses_no_occurrence := by
  unfold Spec.find_misses_no_occurrence
  intro doc query cs found h p hp
  exact FindAll.find_complete doc query cs found h p hp

private theorem replaceRich_chars (e next : State) (a b : Nat) (added : Document)
    (h : e.replaceRich a b added = .ok next) :
    next.now.doc.toList.map (·.char) =
      (e.now.doc.toList.take a).map (·.char) ++ added.toList.map (·.char) ++
      (e.now.doc.toList.drop b).map (·.char) := by
  obtain ⟨_, _, _, hd, _, _⟩ := replaceRich_result e next a b added h
  rw [hd, normalizeParagraphs_characters]
  simp [List.map_append]
  exact List.take_of_length_le (by simp)

theorem replace_all_replaces_every_reported_occurrence :
    Spec.replace_all_replaces_every_reported_occurrence := by
  unfold Spec.replace_all_replaces_every_reported_occurrence
  intro e next query replacement cs count h
  exact FindAll.replaceAll_chars replaceRich_chars commit_snapshot_eq e next query replacement cs count h

/-! ## Typing, lists included -/

private theorem textDocument_chars (s : String) (st : Style) :
    (textDocument s st).toList.map (·.char) = s.toList := by
  simp [textDocument]
  exact List.map_id' _

private theorem set_chars (d : Document) (i : Nat) (g : Glyph) (h : i < d.size → g.char = d[i]!.char) :
    (d.set! i g).toList.map (·.char) = d.toList.map (·.char) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, Array.getElem_toList, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i e; subst e
      have hi : i < d.size := by simpa using h2
      rw [h hi, getElem!_pos d i hi]
    · rfl

private theorem pre_list (d : Document) (k : Nat) : (d.extract 0 k).toList = d.toList.take k := by
  simp [Array.toList_extract, List.extract_eq_take_drop]

theorem typing_text_including_lists : Spec.typing_text_including_lists := by
  intro e next a b input h
  unfold State.replace at h
  try simp only [getD_bang] at h
  peel h
  all_goals first
    | (left
       have := replaceRich_chars _ _ _ _ _ h
       rw [this, textDocument_chars]
       done)
    | (have hc := ‹(normalizeNewlines input == "\n" && a == b &&
          (a == Array.size e.now.doc || e.now.doc[a]!.char == '\n')) = true›
       simp only [Bool.and_eq_true, beq_iff_eq] at hc
       obtain ⟨⟨h1, h2⟩, _⟩ := hc
       subst h2
       right
       refine ⟨h1, rfl, ?_⟩
       first
         | (split at h
            · left
              refine ⟨"•\t", Or.inl rfl, ?_⟩
              rw [replaceRich_chars _ _ _ _ _ h, textDocument_chars]
              simp
            · left
              generalize ((plainText _).toNat?.getD 0 + 1) = n at h
              refine ⟨toString n ++ ".\t", Or.inr ⟨n, rfl⟩, ?_⟩
              rw [replaceRich_chars _ _ _ _ _ h, textDocument_chars]
              simp [String.toList_append])
         | (right
            cases h
            rw [commit_now]
            simp only [normalize_toList, normL_map_char]
            first
              | (simp only [Array.toList_append, List.map_append, pre_list, ext_post]; done)
              | (refine Eq.trans (set_chars _ _ _ ?_) ?_
                 · intro _; rfl
                 · simp only [Array.toList_append, List.map_append, pre_list, ext_post])))

/-! ## Opened files pass the consistency check -/

private theorem admitDocument_wf (d d' : Document) (h : admitDocument d = .ok d') :
    d'.size ≤ 10000000 ∧ (∀ g ∈ d', allowedChar g.char = true) ∧ paragraphsUniform d' = true := by
  unfold admitDocument at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i h1 h2
      cases h
      simp only [maxCharacters] at h1
      refine ⟨by rw [normalize_size]; omega, ?_, ?_⟩
      · intro g hg
        obtain ⟨g', hm, e⟩ := normalize_mem d g hg
        rw [e]
        simp only [Bool.not_eq_true, Bool.not_eq_false', Array.all_eq_true_iff_forall_mem] at h2
        exact h2 g' hm
      · rw [uniform_iff, normalize_toList]; exact uniform_normL _

private theorem fontStyle_pkey (c : Lean.Json) (s : Style) : pkey (normalizeFontStyle c s) = pkey s := by
  unfold normalizeFontStyle
  split
  · rename_i h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat (split at h <;> try (simp at h; done))
    cases h; rfl
  · rfl

private theorem fonts_wf (c : Lean.Json) (d : Document)
    (h : d.size ≤ 10000000 ∧ (∀ g ∈ d, allowedChar g.char = true) ∧ paragraphsUniform d = true) :
    (normalizeFontAliases c d).size ≤ 10000000 ∧ (∀ g ∈ normalizeFontAliases c d, allowedChar g.char = true) ∧
      paragraphsUniform (normalizeFontAliases c d) = true := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa [normalizeFontAliases] using h1, ?_, ?_⟩
  · intro g hg
    simp only [normalizeFontAliases, Array.mem_map] at hg
    obtain ⟨g', hm, rfl⟩ := hg
    exact h2 g' hm
  · rw [uniform_iff] at h3 ⊢
    rw [← h3]
    apply uniform_key
    simp [normalizeFontAliases, gkey, fontStyle_pkey]

private theorem admitSnapshot_wf (s s' : Snapshot) (h : admitSnapshot s = .ok s') : s'.wellFormed = true := by
  unfold admitSnapshot at h
  split at h
  · cases h; assumption
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem wf_parts (s : Snapshot) (h : s.wellFormed = true) :
    s.doc.size ≤ 10000000 ∧ (∀ g ∈ s.doc, allowedChar g.char = true) ∧ paragraphsUniform s.doc = true := by
  rw [snap_wf_iff] at h; exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem doc_wf (d : Document) (ty : Style)
    (h : d.size ≤ 10000000 ∧ (∀ g ∈ d, allowedChar g.char = true) ∧ paragraphsUniform d = true) :
    ({ doc := d, typing := ty } : Snapshot).wellFormed = true := by
  rw [snap_wf_iff]; simp [h.1, h.2.2]; exact h.2.1

private theorem open_now_wf (s n : State) (c : Command) (x : Extras) (hc : c.opensFile = true)
    (h : s.applyCommand c = .ok (n, x)) : n.now.wellFormed = true := by
  cases c <;> simp [Command.opensFile] at hc <;>
    simp only [State.applyCommand, bind, Except.bind, pure, Except.pure] at h <;>
    (split at h <;> try (simp at h; done)) <;> cases h <;> rename_i hq
  · exact doc_wf _ _ (fonts_wf _ _ (admitDocument_wf _ _ hq))
  · exact admitSnapshot_wf _ _ hq
  · exact admitSnapshot_wf _ _ hq
  · exact doc_wf _ _ (admitDocument_wf _ _ hq)
  · have w := admitSnapshot_wf _ _ hq
    have f := fonts_wf s.system.fontCatalog _ (wf_parts _ w)
    rw [snap_wf_iff] at w ⊢
    have sz : (normalizeFontAliases s.system.fontCatalog ‹Snapshot›.doc).size = ‹Snapshot›.doc.size := by
      simp [normalizeFontAliases]
    simp only [State.openInterchange, State.markSaved, sz]
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, f.2.1, f.2.2⟩

theorem opened_files_pass_the_consistency_check : Spec.opened_files_pass_the_consistency_check := by
  intro s next c extra hc h
  have hh := open_history s next c extra hc h
  have key : next.now.wellFormed = true := by
    simp only [State.apply, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · rename_i v hq
      have := open_now_wf s v.1 c v.2 hc hq
      split at h <;> cases h <;> exact this
  simp [State.wellFormed, key, hh]

/-! ## Export refuses what the format cannot hold -/

deriving instance ReflBEq for PageSettings
deriving instance LawfulBEq for PageSettings

theorem export_refuses_what_it_cannot_hold : Spec.export_refuses_what_it_cannot_hold := by
  constructor
  · intro s x h
    simp only [State.answerUnchecked, bind, Except.bind, pure, Except.pure] at h
    by_cases c : (s.now.page == ({} : PageSettings) && s.now.annotations.isEmpty && s.now.styles.isEmpty &&
        s.now.revisions.isEmpty && !s.now.tracking) = true
    · simp only [c] at h
      simp at c
      simp at h
      exact ⟨c.1.1.1.1, c.1.1.1.2, c.1.1.2, c.1.2, c.2, h.symm⟩
    · simp [c, throw, throwThe, MonadExceptOf.throw] at h
  · intro s text h
    by_cases c : (s.annotations.isEmpty && s.styles.isEmpty && s.revisions.isEmpty && !s.tracking &&
        s.page == ({} : PageSettings)) = true
    · simp at c
      exact ⟨c.2, c.1.1.1.1, c.1.1.1.2, c.1.1.2, c.1.2⟩
    · unfold Odt.write at h
      simp [c, throw, throwThe, MonadExceptOf.throw] at h

/-! ## Rejecting a tracked change straight away -/

private theorem reject_core (doc added : Document) (a b : Nat) (hab : a ≤ b) (hb : b ≤ doc.size) :
    let D := normalizeParagraphs (doc.extract 0 a ++ added ++ doc.extract b doc.size)
    (normalizeParagraphs (D.extract 0 a ++ doc.extract a b ++ D.extract (a + added.size) D.size)).toList.map
      Spec.characterPart = doc.toList.map Spec.characterPart := by
  intro D
  have hD : D = normalizeParagraphs (doc.extract 0 a ++ added ++ doc.extract b doc.size) := rfl
  clear_value D
  have hM : D.toList.map Spec.characterPart =
      (doc.toList.take a).map Spec.characterPart ++ added.toList.map Spec.characterPart ++
      (doc.toList.drop b).map Spec.characterPart := by
    rw [hD, normalize_toList, normL_map_cpart]
    simp only [Array.toList_append, List.map_append, (ext_pre doc a (by omega)).1, ext_post]
  have hsz : D.size = doc.size - (b - a) + added.size := by
    rw [hD, normalize_size]; simp; omega
  have hlen : ((doc.toList.take a).map Spec.characterPart).length = a := by simp; omega
  rw [normalize_toList, normL_map_cpart]
  simp only [Array.toList_append, List.map_append, (ext_pre D a (by omega)).1, ext_post]
  rw [List.map_take, List.map_drop, hM]
  have e1 : List.take a ((doc.toList.take a).map Spec.characterPart ++ added.toList.map Spec.characterPart ++
      (doc.toList.drop b).map Spec.characterPart) = (doc.toList.take a).map Spec.characterPart := by
    rw [List.append_assoc, List.take_left' hlen]
  have e2 : List.drop (a + added.size) ((doc.toList.take a).map Spec.characterPart ++
      added.toList.map Spec.characterPart ++ (doc.toList.drop b).map Spec.characterPart) =
      (doc.toList.drop b).map Spec.characterPart := by
    rw [List.drop_left' (by simp; omega)]
  rw [e1, e2, ← List.map_append, ← List.map_append]
  congr 1
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  have hd : List.drop b doc.toList = List.drop (b - a) (List.drop a doc.toList) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hd, List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem reject_once_chars (e next final : State) (a b : Nat) (added : Document)
    (ht : e.now.tracking = true) (hne : a ≠ b ∨ added.size ≠ 0)
    (hfresh : ∀ r ∈ e.now.revisions.toList, r.id ≠ e.now.nextId)
    (h : e.replaceRich a b added = .ok next) (hr : next.review e.now.nextId false = .ok final) :
    final.now.doc.toList.map Spec.characterPart = e.now.doc.toList.map Spec.characterPart := by
  obtain ⟨hab, hb, _, _, rfl⟩ := replaceRich_eq e next a b added h
  have hrec : (a != b || !added.isEmpty) = true := by
    rcases hne with h1 | h1
    · simp [h1]
    · have : added.isEmpty = false := by
        cases hh : added.isEmpty with
        | false => rfl
        | true => have := Array.isEmpty_iff.mp hh; subst this; simp at h1
      simp [this]
  unfold State.review at hr
  rw [commit_now] at hr
  have hfind : (e.now.splice a b added).revisions.find? (·.id == e.now.nextId) =
      some { id := e.now.nextId, first := a, last := a + added.size, before := e.now.doc.extract a b } := by
    simp only [Snapshot.splice, ht, Bool.true_and, hrec, ↓reduceIte]
    rw [← Array.find?_toList]
    simp only [Array.toList_push, Array.toList_map, List.find?_append]
    have hn : e.now.revisions.toList.find? (fun r => r.id == e.now.nextId) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simpa using hfresh x hx
    simp [List.find?_map, Function.comp_def, hn]
  simp only [hfind, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · simp [throw, throwThe, MonadExceptOf.throw] at hr
  split at hr
  · simp at hr
  · rename_i restored hq
    cases hr
    rw [commit_now]
    obtain ⟨h1, h2, _, _, rfl⟩ := replaceRich_eq _ restored _ _ _ hq
    rw [commit_now]
    exact reject_core e.now.doc added a b hab hb

/-! ## ODT escaping -/

private theorem xmlChar_safe (d c : Char) (h : c ∈ (Odt.xmlChar d).toList) : c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' := by
  unfold Odt.xmlChar at h
  split at h
  · have : c ∈ ['&', 'a', 'm', 'p', ';'] := h
    simp at this; rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · split at h
    · have : c ∈ ['&', 'l', 't', ';'] := h
      simp at this; rcases this with rfl | rfl | rfl | rfl <;> decide
    · split at h
      · have : c ∈ ['&', 'g', 't', ';'] := h
        simp at this; rcases this with rfl | rfl | rfl | rfl <;> decide
      · split at h
        · have : c ∈ ['&', 'q', 'u', 'o', 't', ';'] := h
          simp at this; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rename_i h1 h2 h3 h4
          simp at h
          subst h
          simp at h1 h2 h3 h4
          exact ⟨h2, h3, h4⟩

theorem odt_text_is_escaped : Spec.odt_text_is_escaped := by
  constructor
  · intro s c h
    unfold Odt.xml at h
    simp only [String.toList_join, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨d, _, rfl⟩, hc⟩ := h
    exact xmlChar_safe d c hc
  · intro s
    unfold Odt.textXml
    congr 1
    apply List.map_congr_left
    intro c _
    simp [Odt.textChar, Odt.xml]

/-! ## Exactly when typing treats a list specially -/

theorem typing_list_cases_apply_exactly_when : Spec.typing_list_cases_apply_exactly_when := by
  intro e next a b input h
  have hB1 : (normalizeNewlines input == "\n" && a == b &&
      (a == e.now.doc.size || e.now.doc[a]!.char == '\n')) = true ↔ Spec.returnAtLineEnd e a b input := by
    simp [Spec.returnAtLineEnd, and_assoc]
  have hB2 : (decide (listPrefixLength (Spec.lineBefore e a) > 0) && (Spec.lineBefore e a)[0]!.style.indent == 720 &&
      (Spec.lineBefore e a)[0]!.style.firstIndent == -360) = true ↔ Spec.listItem (Spec.lineBefore e a) := by
    simp [Spec.listItem, and_assoc]
  have hB3 : ((Spec.lineBefore e a).size == listPrefixLength (Spec.lineBefore e a)) = true ↔
      (Spec.lineBefore e a).size = listPrefixLength (Spec.lineBefore e a) := by simp
  unfold State.replace at h
  try simp only [getD_bang] at h
  peel h
  all_goals (refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩)
  all_goals first
    | (rw [replaceRich_chars _ _ _ _ _ h, textDocument_chars]; done)
    | (obtain ⟨⟨_, hab, _⟩, _, _⟩ := hc
       subst hab
       rw [replaceRich_chars _ _ _ _ _ h, textDocument_chars]
       simp only [Spec.lineBefore, beq_iff_eq, String.toList_append]
       split <;> simp
       done)
    | (obtain ⟨⟨_, hab, _⟩, _, _⟩ := hc
       subst hab
       have hk := ‹(e.now.annotations.isEmpty && e.now.revisions.isEmpty && !e.now.tracking) = true›
       simp at hk
       refine ⟨?_, hk.1.1, hk.1.2, hk.2⟩
       cases h
       rw [commit_now]
       simp only [normalize_toList, normL_map_char]
       first
         | (simp only [Array.toList_append, List.map_append, pre_list, ext_post]; done)
         | (refine Eq.trans (set_chars _ _ _ ?_) ?_
            · intro _; rfl
            · simp only [Array.toList_append, List.map_append, pre_list, ext_post]))
    | (exfalso
       clear h
       have q1 := hB1; have q2 := hB2; have q3 := hB3
       simp only [Spec.lineBefore] at q1 q2 q3
       try simp only [Spec.lineBefore] at hc
       clear hB1 hB2 hB3
       simp only [q1, q2, q3] at *
       first
         | exact hc ⟨by assumption, by assumption⟩
         | exact absurd hc.2.1 (by assumption)
         | exact absurd hc.1 (by assumption)
         | exact absurd hc.2.2 (by assumption)
         | (have := hc.2.2; contradiction)
         | trace_state)

theorem rejecting_at_once_undoes_a_tracked_edit : Spec.rejecting_at_once_undoes_a_tracked_edit :=
  fun e next final a b added ht hne hfresh h hr => reject_once_chars e next final a b added ht hne hfresh h hr

/-! ## Rejecting every tracked change, latest first -/

set_option linter.unusedSimpArgs false in
private theorem replaceRich_iff (e n : State) (a b : Nat) (added : Document) :
    e.replaceRich a b added = .ok n ↔
      ((a ≤ b ∧ b ≤ e.now.doc.size) ∧ ¬(e.now.doc.size - (b - a) + added.size > maxCharacters) ∧
        (e.now.tracking && e.now.annotations.any (fun m => a < m.last && b > m.first)) = false ∧
        (e.now.revisions.any (fun r => (r.first < r.last && a < r.last && b > r.first) ||
          (a == b && r.first < a && a < r.last))) = false ∧
        added.all (fun g => allowedChar g.char) = true) ∧ n = e.commit (e.now.splice a b added) := by
  unfold State.replaceRich checkRange
  by_cases c1 : a ≤ b ∧ b ≤ e.now.doc.size
  · by_cases c2 : e.now.doc.size - (b - a) + added.size > maxCharacters
    · simp [c1, c2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    · cases c3 : (e.now.tracking && e.now.annotations.any (fun m => decide (a < m.last) && decide (b > m.first)))
      · cases c4 : (e.now.revisions.any (fun r => (decide (r.first < r.last) && decide (a < r.last) && decide (b > r.first)) ||
            (a == b && decide (r.first < a) && decide (a < r.last))))
        · cases c5 : added.all (fun g => allowedChar g.char)
          · simp [c1, c2, c3, c4, c5, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · simp [c1, c2, c3, c4, c5, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
            exact eq_comm
        · simp [c1, c2, c3, c4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      · simp [c1, c2, c3, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [c1, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private def movedRev (a b n : Nat) (r : Revision) : Revision :=
  { r with first := moveBoundary r.first a b n,
           last := if a == b && r.first < r.last && r.last == a then r.last else moveBoundary r.last a b n }

-- What a tracked edit does to an earlier tracked change: it moves it, and a
-- deletion point inside the removed range also notes where it stood.
private def trackedRev (N a b n : Nat) (r : Revision) : Revision :=
  { r with first := moveBoundary r.first a b n,
           last := if a == b && r.first < r.last && r.last == a then r.last else moveBoundary r.last a b n,
           parked := if r.first == r.last && a ≤ r.first && r.first < b then r.parked.push (N, r.first - a) else r.parked }

private def apartB (revs : Array Revision) (a b : Nat) : Bool :=
  revs.any (fun r => (r.first < r.last && a < r.last && b > r.first) || (a == b && r.first < a && a < r.last))

private def parkedB (revs : Array Revision) (r : Revision) : Bool :=
  r.parked.any (fun p => revs.any (·.id == p.1))

private theorem review_data (x x' : State) (id : Nat) (h : x.review id false = .ok x') :
    ∃ r, x.now.revisions.find? (·.id == id) = some r ∧
      ((r.first ≤ r.last ∧ r.last ≤ x.now.doc.size) ∧
        ¬(x.now.doc.size - (r.last - r.first) + r.before.size > maxCharacters) ∧
        apartB (x.now.revisions.filter (·.id != id)) r.first r.last = false ∧
        r.before.all (fun g => allowedChar g.char) = true ∧ parkedB x.now.revisions r = false) ∧
      x'.now.doc = normalizeParagraphs (x.now.doc.extract 0 r.first ++ r.before ++
        x.now.doc.extract r.last x.now.doc.size) ∧
      x'.now.revisions = ((x.now.revisions.filter (·.id != id)).map (movedRev r.first r.last r.before.size)).map
        (fun y => y.unpark id r.first r.before.size) := by
  unfold State.review at h
  cases hf : x.now.revisions.find? (·.id == id) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some r =>
    simp only [hf, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at h
    cases hp : parkedB x.now.revisions r with
    | true => unfold parkedB at hp; simp [hp, throw, throwThe, MonadExceptOf.throw] at h
    | false =>
      have hp' := hp
      unfold parkedB at hp'
      simp only [hp', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i restored hq
        cases h
        rw [replaceRich_iff] at hq
        obtain ⟨⟨c1, c2, _, c4, c5⟩, rfl⟩ := hq
        refine ⟨r, rfl, ⟨c1, c2, c4, c5, hp⟩, ?_, ?_⟩
        · rw [commit_now, commit_now]; rfl
        · rw [commit_now, commit_now]
          simp [Snapshot.splice, movedRev]

private theorem review_ok (x : State) (id : Nat) (r : Revision)
    (hf : x.now.revisions.find? (·.id == id) = some r)
    (c1 : r.first ≤ r.last ∧ r.last ≤ x.now.doc.size)
    (c2 : ¬(x.now.doc.size - (r.last - r.first) + r.before.size > maxCharacters))
    (c4 : apartB (x.now.revisions.filter (·.id != id)) r.first r.last = false)
    (c5 : r.before.all (fun g => allowedChar g.char) = true)
    (c6 : parkedB x.now.revisions r = false) : ∃ x', x.review id false = .ok x' := by
  unfold State.review
  unfold parkedB at c6
  simp only [hf, c6, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
  rw [(replaceRich_iff _ _ _ _ _).mpr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩]
  · exact ⟨_, rfl⟩
  · exact c1
  · exact c2
  · rfl
  · unfold apartB at c4; exact c4
  · exact c5

private theorem movedRev_back (a b n : Nat) (r : Revision) (hab : a ≤ b) (hfl : r.first ≤ r.last)
    (h1 : ¬(a < r.last ∧ r.first < b)) (h2 : ¬(a = b ∧ r.first < a ∧ a < r.last))
    (h3 : ¬(r.first = r.last ∧ a ≤ r.first ∧ r.first < b)) :
    movedRev a (a + n) (b - a) (movedRev a b n r) = r ∧ (movedRev a b n r).first ≤ (movedRev a b n r).last := by
  rcases r with ⟨id, f, l, bf⟩
  simp only at h1 h2 h3 hfl
  simp only [movedRev, moveBoundary, Revision.mk.injEq, true_and, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · repeat' split
    all_goals omega
  · repeat' split
    all_goals (try simp at *)
    all_goals omega
  · repeat' split
    all_goals (try simp at *)
    all_goals omega

private theorem unpark_none (r : Revision) (N a n : Nat) (hp : ∀ p ∈ r.parked, p.1 < N) : r.unpark N a n = r := by
  have hn : r.parked.find? (·.1 == N) = none := by
    rw [← Array.find?_toList, List.find?_eq_none]
    intro x hx
    have := hp x (by simpa using hx)
    simp; omega
  unfold Revision.unpark
  simp only [hn]

private theorem unpark_pushed (y : Revision) (pk : Array (Nat × Nat)) (N a n off : Nat)
    (hy : y.parked = pk.push (N, off)) (hp : ∀ p ∈ pk, p.1 < N) :
    y.unpark N a n = { y with first := a + min off n, last := a + min off n, parked := pk } := by
  have hn : pk.toList.find? (·.1 == N) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := hp x (by simpa using hx)
    simp; omega
  have hf : y.parked.find? (·.1 == N) = some (N, off) := by
    rw [hy, ← Array.find?_toList, Array.toList_push, List.find?_append, hn]
    simp
  have hfilt : y.parked.filter (·.1 != N) = pk := by
    apply Array.ext'
    rw [hy, Array.toList_filter, Array.toList_push, List.filter_append]
    have h1 : pk.toList.filter (·.1 != N) = pk.toList := by
      rw [List.filter_eq_self]
      intro x hx
      have := hp x (by simpa using hx)
      simp; omega
    rw [h1]; simp
  unfold Revision.unpark
  simp only [hf, hfilt]

-- Rejecting a tracked edit puts every earlier tracked change back exactly:
-- its place, and the notes of the deletion points the edit ran across.
private theorem trackedRev_back (N a b n : Nat) (r : Revision) (hab : a ≤ b) (hfl : r.first ≤ r.last)
    (hp : ∀ p ∈ r.parked, p.1 < N)
    (h1 : ¬(r.first < r.last ∧ a < r.last ∧ r.first < b)) (h2 : ¬(a = b ∧ r.first < a ∧ a < r.last)) :
    (movedRev a (a + n) (b - a) (trackedRev N a b n r)).unpark N a (b - a) = r ∧
    (trackedRev N a b n r).first ≤ (trackedRev N a b n r).last ∧
    ∀ p ∈ (trackedRev N a b n r).parked, p.1 < N + 1 := by
  by_cases hs : r.first = r.last ∧ a ≤ r.first ∧ r.first < b
  · rcases r with ⟨id, f, l, bf, au, dt, pk⟩
    simp only at hs hfl hp h1 h2
    obtain ⟨rfl, ha, hb⟩ := hs
    have hc : (f == f && decide (a ≤ f) && decide (f < b)) = true := by simp [ha, hb]
    refine ⟨?_, ?_, ?_⟩
    · rw [unpark_pushed _ pk N a (b - a) (f - a) (by simp [movedRev, trackedRev, ha, hb]) hp]
      simp only [movedRev, trackedRev, Revision.mk.injEq, true_and, and_true]
      omega
    · simp only [trackedRev, moveBoundary]
      repeat' split
      all_goals (try simp at *)
      all_goals omega
    · intro p hpp
      simp only [trackedRev, hc, ↓reduceIte, Array.mem_push] at hpp
      rcases hpp with hpp | rfl
      · have := hp p hpp; omega
      · simp
  · have hc : (r.first == r.last && decide (a ≤ r.first) && decide (r.first < b)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact hs ⟨h.1.1, h.1.2, h.2⟩
    have e : trackedRev N a b n r = movedRev a b n r := by
      simp [trackedRev, movedRev, hc]
    have o1 : ¬(a < r.last ∧ r.first < b) := by omega
    have back := movedRev_back a b n r hab hfl o1 h2 hs
    have hpm : ∀ p ∈ (movedRev a (a + n) (b - a) (movedRev a b n r)).parked, p.1 < N := by
      rw [back.1]; exact hp
    rw [e]
    refine ⟨?_, back.2, ?_⟩
    · rw [unpark_none _ N a (b - a) hpm]; exact back.1
    · intro p hpp
      have : p ∈ r.parked := by simpa [movedRev] using hpp
      have := hp p this; omega

private theorem tracked_step (e next : State) (a b : Nat) (added : Document) (ht : e.now.tracking = true)
    (hne : a ≠ b ∨ added.size ≠ 0) (h : e.replaceRich a b added = .ok next) :
    next.now.tracking = true ∧ next.now.nextId = e.now.nextId + 1 ∧
    next.now.revisions = (e.now.revisions.map (trackedRev e.now.nextId a b added.size)).push
      { id := e.now.nextId, first := a, last := a + added.size, before := e.now.doc.extract a b } ∧
    a ≤ b ∧ b ≤ e.now.doc.size := by
  obtain ⟨hab, hb, _, _, rfl⟩ := replaceRich_eq e next a b added h
  have hrec : (a != b || !added.isEmpty) = true := by
    rcases hne with h1 | h1
    · simp [h1]
    · have : added.isEmpty = false := by
        cases hh : added.isEmpty with
        | false => rfl
        | true => have := Array.isEmpty_iff.mp hh; subst this; simp at h1
      simp [this]
  rw [commit_now]
  refine ⟨?_, ?_, ?_, hab, hb⟩
  · simp [Snapshot.splice, ht]
  · simp [Snapshot.splice, ht, hrec]
  · simp only [Snapshot.splice, ht, hrec, Bool.true_and, ↓reduceIte]
    rfl

private theorem splice_cpart (d mid : Document) (a b : Nat) (ha : a ≤ d.size) :
    (normalizeParagraphs (d.extract 0 a ++ mid ++ d.extract b d.size)).toList.map Spec.characterPart =
      (d.toList.map Spec.characterPart).take a ++ mid.toList.map Spec.characterPart ++
      (d.toList.map Spec.characterPart).drop b := by
  rw [normalize_toList, normL_map_cpart]
  simp only [Array.toList_append, List.map_append, (ext_pre d a ha).1, ext_post, List.map_take, List.map_drop]

private theorem review_congr (x y x' : State) (id : Nat)
    (hd : x.now.doc.toList.map Spec.characterPart = y.now.doc.toList.map Spec.characterPart)
    (hr : x.now.revisions = y.now.revisions) (h : x.review id false = .ok x') :
    ∃ y', y.review id false = .ok y' ∧
      x'.now.doc.toList.map Spec.characterPart = y'.now.doc.toList.map Spec.characterPart ∧
      x'.now.revisions = y'.now.revisions := by
  have hs : x.now.doc.size = y.now.doc.size := by
    have := congrArg List.length hd; simpa using this
  obtain ⟨r, hf, ⟨c1, c2, c4, c5, c6⟩, hdoc, hrev⟩ := review_data x x' id h
  rw [hr] at hf c4 c6
  rw [hs] at c1 c2
  obtain ⟨y', hy⟩ := review_ok y id r hf c1 c2 c4 c5 c6
  obtain ⟨r', hf', _, hdoc', hrev'⟩ := review_data y y' id hy
  rw [hf] at hf'
  cases hf'
  refine ⟨y', hy, ?_, ?_⟩
  · rw [hdoc, hdoc', splice_cpart _ _ _ _ (by omega), splice_cpart _ _ _ _ (by omega), hd]
  · rw [hrev, hrev', hr]

private theorem rejectEach_append (x : Nat) : ∀ (l : List Nat) (s fin : State),
    Spec.rejectEach (l ++ [x]) s = .ok fin → ∃ t, Spec.rejectEach l s = .ok t ∧ t.review x false = .ok fin := by
  intro l
  induction l with
  | nil =>
    intro s fin h
    simp only [List.nil_append, Spec.rejectEach, bind, Except.bind, pure, Except.pure] at h
    refine ⟨s, rfl, ?_⟩
    split at h
    · simp at h
    · rename_i v hv; cases h; exact hv
  | cons id rest ih =>
    intro s fin h
    simp only [List.cons_append, Spec.rejectEach, bind, Except.bind] at h ⊢
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨t, h1, h2⟩ := ih v fin h
      exact ⟨t, by simp [h1], h2⟩

private theorem reject_once_revs (e next final : State) (a b : Nat) (added : Document)
    (ht : e.now.tracking = true) (hne : a ≠ b ∨ added.size ≠ 0)
    (hord : ∀ r ∈ e.now.revisions.toList, r.id < e.now.nextId ∧ r.first ≤ r.last ∧ ∀ p ∈ r.parked, p.1 < e.now.nextId)
    (h : e.replaceRich a b added = .ok next) (hr : next.review e.now.nextId false = .ok final) :
    final.now.revisions = e.now.revisions := by
  obtain ⟨_, _, hrevs, hab, hb⟩ := tracked_step e next a b added ht hne h
  have hapart := replaceRich_apart e next a b added h
  obtain ⟨r, hf, _, _, hrev⟩ := review_data next final e.now.nextId hr
  have hids : ∀ x ∈ (e.now.revisions.map (trackedRev e.now.nextId a b added.size)).toList, x.id ≠ e.now.nextId := by
    intro x hx
    simp only [Array.toList_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := (hord y hy).1
    show y.id ≠ _
    omega
  have hfind : r = { id := e.now.nextId, first := a, last := a + added.size, before := e.now.doc.extract a b } := by
    rw [hrevs, ← Array.find?_toList, Array.toList_push, List.find?_append] at hf
    have hn : (e.now.revisions.map (trackedRev e.now.nextId a b added.size)).toList.find? (fun r => r.id == e.now.nextId) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simpa using hids x hx
    rw [hn] at hf
    simp at hf
    exact hf.symm
  have hfilt : next.now.revisions.filter (·.id != e.now.nextId) =
      e.now.revisions.map (trackedRev e.now.nextId a b added.size) := by
    apply Array.ext'
    rw [hrevs, Array.toList_filter, Array.toList_push, List.filter_append]
    have h1 : ((e.now.revisions.map (trackedRev e.now.nextId a b added.size)).toList.filter (·.id != e.now.nextId)) =
        (e.now.revisions.map (trackedRev e.now.nextId a b added.size)).toList := by
      rw [List.filter_eq_self]
      intro x hx
      simpa using hids x hx
    rw [h1]
    simp
  rw [hrev, hfilt, hfind]
  apply Array.ext'
  simp only [Array.toList_map, List.map_map]
  have hsz : (e.now.doc.extract a b).size = b - a := by simp; omega
  rw [hsz]
  conv => rhs; rw [← List.map_id e.now.revisions.toList]
  apply List.map_congr_left
  intro x hx
  have hx' : x ∈ e.now.revisions := by simpa using hx
  obtain ⟨p1, p2⟩ := hapart x hx'
  exact (trackedRev_back e.now.nextId a b added.size x hab (hord x hx).2.1 (hord x hx).2.2 p1 p2).1

private theorem ids_split (N k : Nat) :
    (List.range (k + 1)).reverse.map (N + ·) = (List.range k).reverse.map (N + 1 + ·) ++ [N] := by
  rw [List.range_succ_eq_map]
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Nat.add_zero, List.map_reverse,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  omega

private theorem reject_all (edits : List (Nat × Nat × Document)) : ∀ (e last final : State),
    e.now.tracking = true →
    (∀ r ∈ e.now.revisions.toList, r.id < e.now.nextId ∧ r.first ≤ r.last ∧ ∀ p ∈ r.parked, p.1 < e.now.nextId) →
    (∀ x ∈ edits, x.1 ≠ x.2.1 ∨ x.2.2.size ≠ 0) →
    Spec.replaceEachRich edits e = .ok last →
    Spec.rejectEach ((List.range edits.length).reverse.map (e.now.nextId + ·)) last = .ok final →
    final.now.doc.toList.map Spec.characterPart = e.now.doc.toList.map Spec.characterPart ∧
    final.now.revisions = e.now.revisions := by
  induction edits with
  | nil =>
    intro e last final _ _ _ h1 h2
    simp [Spec.replaceEachRich, pure, Except.pure] at h1
    simp [Spec.rejectEach, pure, Except.pure] at h2
    subst h1; subst h2; exact ⟨rfl, rfl⟩
  | cons ed rest ih =>
    intro e last final ht hord hrec h1 h2
    obtain ⟨a, b, added⟩ := ed
    simp only [Spec.replaceEachRich, bind, Except.bind] at h1
    split at h1
    · simp at h1
    · rename_i e1 he1
      have hne := hrec (a, b, added) (by simp)
      obtain ⟨t1, t2, t3, hab, hb⟩ := tracked_step e e1 a b added ht hne he1
      have hapart := replaceRich_apart e e1 a b added he1
      rw [List.length_cons, ids_split] at h2
      obtain ⟨t, ht1, ht2⟩ := rejectEach_append _ _ _ _ h2
      have hord1 : ∀ r ∈ e1.now.revisions.toList, r.id < e1.now.nextId ∧ r.first ≤ r.last ∧
          ∀ p ∈ r.parked, p.1 < e1.now.nextId := by
        intro r hr
        rw [t3, Array.toList_push, List.mem_append] at hr
        rw [t2]
        rcases hr with hr | hr
        · simp only [Array.toList_map, List.mem_map] at hr
          obtain ⟨y, hy, rfl⟩ := hr
          have hy' : y ∈ e.now.revisions := by simpa using hy
          obtain ⟨p1, p2⟩ := hapart y hy'
          refine ⟨?_, (trackedRev_back e.now.nextId a b added.size y hab (hord y hy).2.1 (hord y hy).2.2 p1 p2).2⟩
          have := (hord y hy).1
          show y.id < _
          omega
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨by simp, by simp, by simp⟩
      rw [← t2] at ht1
      obtain ⟨i1, i2⟩ := ih e1 last t t1 hord1 (fun x hx => hrec x (by simp [hx])) h1 ht1
      obtain ⟨g, hg, g1, g2⟩ := review_congr t e1 final e.now.nextId i1 i2 ht2
      have hfresh : ∀ r ∈ e.now.revisions.toList, r.id ≠ e.now.nextId := by
        intro r hr; have := (hord r hr).1; omega
      exact ⟨g1.trans (reject_once_chars e e1 g a b added ht hne hfresh he1 hg),
        g2.trans (reject_once_revs e e1 g a b added ht hne hord he1 hg)⟩

theorem rejecting_all_latest_first_restores_the_text : Spec.rejecting_all_latest_first_restores_the_text :=
  fun edits e last final h1 h2 h3 h4 h5 => reject_all edits e last final h1 h2 h3 h4 h5

/-! ## RTF escaping, for every document -/

theorem rtf_text_is_escaped : Spec.rtf_text_is_escaped := by
  refine ⟨fun c => ?_, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl⟩
  unfold Rtf.escape
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · rename_i h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        exact Or.inr (Or.inr (Or.inl ⟨by rcases h with (h | h) | h <;> simp [h], rfl⟩))
      · rename_i h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
        split
        · rename_i h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, h.1.2, h.2, h2.1, h2.2, rfl⟩)))
        · split
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))

/-! ## The whole ODT file is fixed text, numbers and escaped text -/

private abbrev IsTag (t : String) : Prop :=
  t = "</text:span>" ∨ t = "</text:p>" ∨ ∃ n, t = Odt.paragraphOpen n ∨ t = Odt.spanOpen n
private theorem tag_p (n : Nat) : IsTag (Odt.paragraphOpen n) := Or.inr (Or.inr ⟨n, Or.inl rfl⟩)
private theorem tag_s (n : Nat) : IsTag (Odt.spanOpen n) := Or.inr (Or.inr ⟨n, Or.inr rfl⟩)
private theorem tag_c : IsTag "</text:span>" := Or.inl rfl
private theorem tag_e : IsTag "</text:p>" := Or.inr (Or.inl rfl)
private theorem tags0 : ∀ t ∈ ([] : List String), IsTag t := fun _ h => by cases h
private theorem tags1 {a : String} (ha : IsTag a) : ∀ t ∈ [a], IsTag t := by
  intro t h; simp at h; subst h; exact ha
private theorem tags2 {a b : String} (ha : IsTag a) (hb : IsTag b) : ∀ t ∈ [a, b], IsTag t := by
  intro t h; simp at h; rcases h with rfl | rfl
  · exact ha
  · exact hb
private theorem tags3 {a b c : String} (ha : IsTag a) (hb : IsTag b) (hc : IsTag c) : ∀ t ∈ [a, b, c], IsTag t := by
  intro t h; simp at h; rcases h with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem join0 (x : String) : x = x ++ String.join [] := by simp [String.join]
private theorem join1 (x a : String) : x ++ a = x ++ String.join [a] := by simp [String.join]
private theorem join2 (x a b : String) : x ++ a ++ b = x ++ String.join [a, b] := by
  simp [String.join, String.append_assoc]
private theorem join3 (x a b c : String) : x ++ a ++ b ++ c = x ++ String.join [a, b, c] := by
  simp [String.join, String.append_assoc]

theorem odt_file_is_built_from_escaped_text : Spec.odt_file_is_built_from_escaped_text := by
  refine ⟨?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · intro s text h
    unfold Odt.write at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp only at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          rw [← h]
          simp only
          congr 2
          cases ((List.range s.doc.size).foldl (Odt.bodyStep s.doc (Odt.stylesOf s.doc)) _).2.1 <;> rfl
  · intro doc styles state index
    obtain ⟨out, start, active⟩ := state
    unfold Odt.bodyStep
    simp only
    by_cases hn : ((doc.getD index default).char == '\n') = true
    · simp only [hn, ↓reduceIte]
      cases start <;> cases active <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨_, ?_, Or.inl (join1 _ _)⟩; exact tags1 tag_e
      · refine ⟨_, ?_, Or.inl (join2 _ _ _)⟩; exact tags2 tag_c tag_e
      · refine ⟨_, ?_, Or.inl (join2 _ _ _)⟩; exact tags2 (tag_p _) tag_e
      · refine ⟨_, ?_, Or.inl (join3 _ _ _ _)⟩; exact tags3 (tag_p _) tag_c tag_e
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      cases start <;> cases active <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join1 _ _))⟩; exact tags1 (tag_s _)
      · split
        · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join2 _ _ _))⟩; exact tags2 tag_c (tag_s _)
        · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join0 _))⟩; exact tags0
      · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join2 _ _ _))⟩; exact tags2 (tag_p _) (tag_s _)
      · split
        · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join3 _ _ _ _))⟩; exact tags3 (tag_p _) tag_c (tag_s _)
        · refine ⟨_, ?_, Or.inr (congrArg (· ++ _) (join1 _ _))⟩; exact tags1 (tag_p _)

namespace RtfBack
open LeanWrite.Rtf

private structure Ready (p : Parser) : Prop where
  closed : p.closed = false
  fallback : p.fallback = 0
  high : p.highSurrogate = none
  skip : p.scope.skip = false
  starred : p.scope.starred = false
  start : p.scope.start = false
  fontTable : p.scope.fontTable = false
  colorTable : p.scope.colorTable = false
  expanded : p.scope.expandedColorTable = false
  uc : p.scope.uc = 1

private theorem ready_norm (p : Parser) (h : Ready p) :
    ({ p with fallback := 0, scope := { p.scope with start := false, skip := false, starred := false } } : Parser) = p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases p with
  | mk scope =>
    cases scope
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst_vars
    rfl

private theorem start_only (p : Parser) (hstart : p.scope.start = false) :
    ({ p with scope := { p.scope with start := false } } : Parser) = p := by
  cases p with
  | mk scope => cases scope; simp only at hstart; subst hstart; rfl

private theorem control_fmt (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = false) (hst : p.scope.starred = false)
    (hstart : p.scope.start = false) (w : String) (n : Option Int) (h1 : (w == "bin") = false)
    (h2 : ["fonttbl", "colortbl", "info", "generator"].contains w = false) :
    control p w n = formatting p w n := by
  cases p with
  | mk scope =>
    cases scope
    simp only at hf hs hst hstart
    subst_vars
    unfold LeanWrite.Rtf.control
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, gt_iff_lt]

private theorem control_ready (p : Parser) (h : Ready p) (w : String) (n : Option Int) (h1 : (w == "bin") = false)
    (h2 : ["fonttbl", "colortbl", "info", "generator"].contains w = false) :
    control p w n = formatting p w n :=
  control_fmt p h.fallback h.skip h.starred h.start w n h1 h2

private theorem control_par (p : Parser) (h : Ready p) : control p "par" none = emit p '\n' := by
  rw [control_ready p h _ _ (by decide) (by decide)]; rfl

private theorem control_tab (p : Parser) (h : Ready p) : control p "tab" none = emit p '\t' := by
  rw [control_ready p h _ _ (by decide) (by decide)]; rfl

private theorem control_u (p : Parser) (h : Ready p) (n : Int) : control p "u" (some n) = unicode p n := by
  rw [control_ready p h _ _ (by decide) (by decide)]; rfl

/-! ### Fuel does not matter -/

private def runAll (chars : List Char) (p : Parser) : Except String Parser := run (chars.length + 1) chars p

private theorem lexLetters_len : ∀ (l acc a r : List Char), lexLetters acc l = .ok (a, r) → r.length ≤ l.length := by
  intro l
  induction l with
  | nil => intro acc a r h; simp [lexLetters, pure, Except.pure] at h; simp [h.2.symm]
  | cons c t ih =>
    intro acc a r h
    unfold lexLetters at h
    split at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · have := ih _ _ _ h; simp only [List.length_cons]; omega
    · simp [pure, Except.pure] at h; simp [h.2.symm]

private theorem lexDigits_len : ∀ (l : List Char) (n d a b : Nat) (r : List Char),
    lexDigits n d l = .ok (a, b, r) → r.length ≤ l.length := by
  intro l
  induction l with
  | nil => intro n d a b r h; simp [lexDigits, pure, Except.pure] at h; simp [h.2.2.symm]
  | cons c t ih =>
    intro n d a b r h
    unfold lexDigits at h
    split at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · have := ih _ _ _ _ _ h; simp only [List.length_cons]; omega
    · simp [pure, Except.pure] at h; simp [h.2.2.symm]

private theorem takeSign_len (l : List Char) : (takeSign l).2.length ≤ l.length := by
  unfold takeSign; split <;> simp
private theorem dropSpace_len (l : List Char) : (dropSpace l).length ≤ l.length := by
  unfold dropSpace; split <;> simp

private theorem lexWord_len (c : Char) (rest : List Char) (t : Token) (r : List Char)
    (h : lexWord c rest = .ok (t, r)) : r.length ≤ rest.length := by
  unfold lexWord at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases h1 : lexLetters [c] rest with
  | error m => simp [h1] at h
  | ok l =>
    obtain ⟨la, lr⟩ := l
    simp only [h1] at h
    cases h2 : lexDigits 0 0 (takeSign lr).2 with
    | error m => simp [h2] at h
    | ok d =>
      obtain ⟨dn, dd, dr⟩ := d
      simp only [h2] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        have a1 := lexLetters_len _ _ _ _ h1
        have a2 := lexDigits_len _ _ _ _ _ _ h2
        have a3 := takeSign_len lr
        have a4 := dropSpace_len dr
        rw [← h.2]; omega

private theorem lexHex_len (rest : List Char) (t : Token) (r : List Char)
    (h : lexHex rest = .ok (t, r)) : r.length ≤ rest.length := by
  unfold lexHex at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp only [List.length_cons]; omega
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem lexOne_len (c : Char) (rest : List Char) (t : Token) (r : List Char)
    (h : lexOne c rest = .ok (t, r)) : r.length ≤ rest.length := by
  unfold lexOne at h
  have fin : ∀ (x : Token) (l : List Char), (pure (x, l) : Except String (Token × List Char)) = .ok (t, r) → r = l := by
    intro x l hh; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hh; exact hh.2.symm
  split at h
  · rw [fin _ _ h]; exact Nat.le_refl _
  split at h
  · rw [fin _ _ h]; exact Nat.le_refl _
  split at h
  · rw [fin _ _ h]; exact Nat.le_refl _
  split at h
  · rw [fin _ _ h]; exact Nat.le_refl _
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · split at h
    · have := lexWord_len _ _ _ _ h; simp only [List.length_cons]; omega
    · split at h
      · have := lexHex_len _ _ _ h; simp only [List.length_cons]; omega
      · rw [fin _ _ h]; simp

private theorem run_fuel : ∀ (n : Nat) (chars : List Char), chars.length ≤ n → ∀ (f1 f2 : Nat),
    chars.length + 1 ≤ f1 → chars.length + 1 ≤ f2 → ∀ p, run f1 chars p = run f2 chars p := by
  intro n
  induction n with
  | zero =>
    intro chars hl f1 f2 _ _ p
    have : chars = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    cases f1 <;> cases f2 <;> simp [run]
  | succ k ih =>
    intro chars hl f1 f2 h1 h2 p
    cases chars with
    | nil => cases f1 <;> cases f2 <;> simp [run]
    | cons c rest =>
      simp only [List.length_cons] at hl h1 h2
      obtain ⟨a, rfl⟩ : ∃ a, f1 = a + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, f2 = b + 1 := ⟨f2 - 1, by omega⟩
      simp only [run]
      split
      · split
        · exact ih rest (by omega) a b (by omega) (by omega) p
        · rfl
      · simp only [bind, Except.bind]
        cases hx : lexOne c rest with
        | error m => rfl
        | ok tr =>
          obtain ⟨t, r⟩ := tr
          have hr := lexOne_len c rest t r hx
          simp only
          cases hs : step p t with
          | error m => rfl
          | ok p' => exact ih r (by omega) a b (by omega) (by omega) p'

private theorem run_step (c : Char) (r r' : List Char) (p p' : Parser) (t : Token)
    (hc : p.closed = false) (hl : lexOne c r = .ok (t, r')) (hs : step p t = .ok p') :
    runAll (c :: r) p = runAll r' p' := by
  have hr := lexOne_len c r t r' hl
  unfold runAll
  simp only [List.length_cons, run, hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hl, hs]
  exact run_fuel r.length r' hr _ _ (by omega) (by omega) p'
/-! ### Lexing what the writer produces -/

private theorem digit_range (c : Char) (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1; have h2 := h.2
  simp only [GE.ge, UInt32.le_iff_toNat_le] at h1 h2
  have e0 : '0'.val.toNat = 48 := rfl
  have e9 : '9'.val.toNat = 57 := rfl
  have ec : c.val.toNat = c.toNat := rfl
  omega

private theorem letter_range (c : Char) (h : isLetter c = true) : 65 ≤ c.toNat := by
  simp only [isLetter, Char.isAlpha, Char.isUpper, Char.isLower, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, GE.ge, UInt32.le_iff_toNat_le] at h
  have eA : 'A'.val.toNat = 65 := rfl
  have ea : 'a'.val.toNat = 97 := rfl
  have ec : c.val.toNat = c.toNat := rfl
  omega

private theorem digit_not_letter (c : Char) (h : c.isDigit = true) : isLetter c = false := by
  cases hL : isLetter c with
  | false => rfl
  | true => have := letter_range c hL; have := digit_range c h; omega

private theorem lexLetters_run : ∀ (l acc tail : List Char), (∀ c ∈ l, isLetter c = true) → acc.length + l.length ≤ 64 →
    (∀ c t, tail = c :: t → isLetter c = false) → lexLetters acc (l ++ tail) = .ok (l.reverse ++ acc, tail) := by
  intro l
  induction l with
  | nil =>
    intro acc tail _ _ ht
    cases tail with
    | nil => simp [lexLetters, pure, Except.pure]
    | cons c t => simp [lexLetters, ht c t rfl, pure, Except.pure]
  | cons x xs ih =>
    intro acc tail hl hn ht
    have hx := hl x (by simp)
    simp only [List.cons_append, lexLetters, hx, ↓reduceIte, List.length_cons]
    have : ¬ (acc.length + 1 > 64) := by simp only [List.length_cons] at hn; omega
    simp only [this, ↓reduceIte]
    rw [ih (x :: acc) tail (fun c hc => hl c (by simp [hc])) (by simp only [List.length_cons] at hn ⊢; omega) ht]
    simp

private theorem lexDigits_run : ∀ (ds : List Char) (n d : Nat) (tail : List Char), (∀ c ∈ ds, c.isDigit = true) →
    d + ds.length ≤ 10 → (∀ c t, tail = c :: t → c.isDigit = false) →
    lexDigits n d (ds ++ tail) = .ok (Nat.ofDigitChars 10 ds n, d + ds.length, tail) := by
  intro ds
  induction ds with
  | nil =>
    intro n d tail _ _ ht
    cases tail with
    | nil => simp [lexDigits, pure, Except.pure]
    | cons c t => simp [lexDigits, ht c t rfl, pure, Except.pure]
  | cons x xs ih =>
    intro n d tail hl hn ht
    have hx := hl x (by simp)
    simp only [List.cons_append, lexDigits, hx, ↓reduceIte]
    have : ¬ (d + 1 > 10) := by simp only [List.length_cons] at hn; omega
    simp only [this, ↓reduceIte]
    rw [ih _ _ tail (fun c hc => hl c (by simp [hc])) (by simp only [List.length_cons] at hn ⊢; omega) ht]
    have h48 : 48 ≤ x.toNat := (digit_range x hx).1
    simp only [Nat.ofDigitChars_cons, List.length_cons, Except.ok.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, by omega⟩
    congr 1
    simp; omega
private theorem digits_facts (n : Nat) (hn : n < 10000000000) :
    (∀ c ∈ Nat.toDigits 10 n, c.isDigit = true) ∧ (Nat.toDigits 10 n).length ≤ 10 ∧ 0 < (Nat.toDigits 10 n).length :=
  ⟨fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc,
   (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr hn, Nat.length_toDigits_pos⟩

private theorem lexWord_plain (f : Char) (l tail : List Char) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (h1 : ∀ c t, tail = c :: t → isLetter c = false ∧ c ≠ '-' ∧ c.isDigit = false) :
    lexWord f (l ++ tail) = .ok (.word (String.ofList (f :: l)) none, dropSpace tail) := by
  unfold lexWord
  simp only [bind, Except.bind, pure, Except.pure]
  rw [lexLetters_run l [f] tail hl (by simp only [List.length_cons, List.length_nil]; omega) (fun c t e => (h1 c t e).1)]
  have ts : takeSign tail = (false, tail) := by
    unfold takeSign
    split
    · rename_i r; exact absurd rfl (h1 '-' r rfl).2.1
    · rfl
  have ld : lexDigits 0 0 tail = .ok (0, 0, tail) := by
    simpa using lexDigits_run [] 0 0 tail (by simp) (by simp) (fun c t e => (h1 c t e).2.2)
  simp [ts, ld]

private theorem lexWord_nat (f : Char) (l tail : List Char) (n : Nat) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (hv : n < 10000000000) (h1 : ∀ c t, tail = c :: t → c.isDigit = false) :
    lexWord f (l ++ (Nat.toDigits 10 n ++ tail)) = .ok (.word (String.ofList (f :: l)) (some (Int.ofNat n)), dropSpace tail) := by
  obtain ⟨d1, d2, d3⟩ := digits_facts n hv
  have hhead : ∀ c t, Nat.toDigits 10 n ++ tail = c :: t → c.isDigit = true := by
    intro c t e
    cases hd : Nat.toDigits 10 n with
    | nil => simp [hd] at d3
    | cons x xs => rw [hd] at e; simp only [List.cons_append, List.cons.injEq] at e; rw [← e.1]; exact d1 x (by simp [hd])
  unfold lexWord
  simp only [bind, Except.bind, pure, Except.pure]
  rw [lexLetters_run l [f] _ hl (by simp only [List.length_cons, List.length_nil]; omega)
    (fun c t e => digit_not_letter c (hhead c t e))]
  have ts : takeSign (Nat.toDigits 10 n ++ tail) = (false, Nat.toDigits 10 n ++ tail) := by
    unfold takeSign
    split
    · rename_i r heq; have := hhead '-' r heq; simp at this
    · rfl
  have ld := lexDigits_run (Nat.toDigits 10 n) 0 0 tail d1 (by omega) h1
  simp only [Nat.ofDigitChars_ten_toDigits, Nat.zero_add] at ld
  have hz : ((Nat.toDigits 10 n).length == 0) = false := by simp
  simp [ts, ld, hz]

private theorem lexWord_neg (f : Char) (l tail : List Char) (n : Nat) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (hv : n < 10000000000) (h1 : ∀ c t, tail = c :: t → c.isDigit = false) :
    lexWord f (l ++ ('-' :: (Nat.toDigits 10 n ++ tail))) =
      .ok (.word (String.ofList (f :: l)) (some (-(Int.ofNat n))), dropSpace tail) := by
  obtain ⟨d1, d2, d3⟩ := digits_facts n hv
  unfold lexWord
  simp only [bind, Except.bind, pure, Except.pure]
  rw [lexLetters_run l [f] _ hl (by simp only [List.length_cons, List.length_nil]; omega)
    (fun c t e => by simp only [List.cons.injEq] at e; rw [← e.1]; decide)]
  have ts : takeSign ('-' :: (Nat.toDigits 10 n ++ tail)) = (true, Nat.toDigits 10 n ++ tail) := rfl
  have ld := lexDigits_run (Nat.toDigits 10 n) 0 0 tail d1 (by omega) h1
  simp only [Nat.ofDigitChars_ten_toDigits, Nat.zero_add] at ld
  have hz : ((Nat.toDigits 10 n).length == 0) = false := by simp
  simp [ts, ld, hz]

private theorem lexOne_word (f : Char) (rest : List Char) (hf : isLetter f = true) :
    lexOne '\\' (f :: rest) = lexWord f rest := by
  simp [lexOne, hf]
/-! ### Reading back one escaped character -/

local macro "peel " h:ident : tactic => `(tactic| (simp only [bind, Except.bind, pure, Except.pure] at $h:ident; repeat (split at $h:ident <;> try (simp at $h:ident; done))))

private theorem emit_eq (p q : Parser) (c : Char) (h : Ready p) (he : emit p c = .ok q) :
    ∃ font, fontName p = .ok font ∧ q = emitted p c { p.scope.style with font := font } := by
  unfold emit at he
  simp only [h.skip, h.fallback, h.high, h.fontTable, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Nat.lt_irrefl, Option.isSome_none] at he
  repeat (split at he <;> try (simp [throw, throwThe, MonadExceptOf.throw] at he; done))
  rename_i font hf _ _
  exact ⟨font, hf, by simpa [pure, Except.pure] using he.symm⟩

private theorem emitted_ready (p : Parser) (c : Char) (st : Style) (h : Ready p) : Ready (emitted p c st) := by
  unfold emitted
  simp only
  split <;> exact ⟨h.closed, h.fallback, h.high, h.skip, h.starred, h.start, h.fontTable, h.colorTable, h.expanded, h.uc⟩

private theorem emit_ready (p q : Parser) (c : Char) (h : Ready p) (he : emit p c = .ok q) : Ready q := by
  obtain ⟨font, _, rfl⟩ := emit_eq p q c h he
  exact emitted_ready p c _ h

private theorem start_norm (q : Parser) (h : Ready q) :
    ({ q with scope := { q.scope with start := false } } : Parser) = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases q with
  | mk scope =>
    cases scope
    simp only at h6
    subst h6
    rfl

private theorem T_par (p q : Parser) (rest : List Char) (h : Ready p) (he : emit p '\n' = .ok q) :
    runAll ('\\' :: 'p' :: 'a' :: 'r' :: '\n' :: rest) p = runAll rest q := by
  have hl : lexOne '\\' ('p' :: (['a', 'r'] ++ '\n' :: rest)) = .ok (.word "par" none, '\n' :: rest) := by
    rw [lexOne_word _ _ (by decide), lexWord_plain 'p' ['a', 'r'] ('\n' :: rest) (by decide) (by decide)
      (by intro c t e; cases e; decide)]
    rfl
  rw [show ('\\' :: 'p' :: 'a' :: 'r' :: '\n' :: rest) = '\\' :: ('p' :: (['a', 'r'] ++ '\n' :: rest)) from rfl,
    run_step _ _ _ p q _ h.closed hl (by simp only [step]; rw [control_par p h]; exact he)]
  exact run_step '\n' rest rest q q .lineBreak (emit_ready p q _ h he).closed (by simp [lexOne, pure, Except.pure]) rfl

private theorem T_tab (p q : Parser) (rest : List Char) (h : Ready p) (he : emit p '\t' = .ok q) :
    runAll ('\\' :: 't' :: 'a' :: 'b' :: ' ' :: rest) p = runAll rest q := by
  have hl : lexOne '\\' ('t' :: (['a', 'b'] ++ ' ' :: rest)) = .ok (.word "tab" none, rest) := by
    rw [lexOne_word _ _ (by decide), lexWord_plain 't' ['a', 'b'] (' ' :: rest) (by decide) (by decide)
      (by intro c t e; cases e; decide)]
    rfl
  exact run_step _ _ _ p q _ h.closed hl (by simp only [step]; rw [control_tab p h]; exact he)

private theorem T_sym (p q : Parser) (c : Char) (rest : List Char) (h : Ready p)
    (hc : c = '\\' ∨ c = '{' ∨ c = '}') (he : emit p c = .ok q) :
    runAll ('\\' :: c :: rest) p = runAll rest q := by
  have hl : lexOne '\\' (c :: rest) = .ok (.symbol c, rest) := by
    rcases hc with rfl | rfl | rfl <;> simp [lexOne, isLetter, pure, Except.pure] <;> decide
  refine run_step _ _ _ p q _ h.closed hl ?_
  rcases hc with rfl | rfl | rfl <;> simp [step, h.fallback, he]

private theorem cp1252_ascii (c : Char) (h1 : 32 ≤ c.toNat) (h2 : c.toNat < 127) : cp1252 c.toNat = .ok c := by
  have a : ¬ (c.toNat ≥ 128) := by omega
  have b : ¬ (c.toNat = 0) := by omega
  have d : ¬ (c.toNat > 255) := by omega
  simp [cp1252, a, b, d, pure, Except.pure]

private theorem T_text (p q : Parser) (c : Char) (rest : List Char) (h : Ready p)
    (h1 : 32 ≤ c.toNat) (h2 : c.toNat < 127) (h3 : c ≠ '\\' ∧ c ≠ '{' ∧ c ≠ '}')
    (he : emit p c = .ok q) : runAll (c :: rest) p = runAll rest q := by
  have n1 : c ≠ '\r' := by intro e; subst e; simp at h1
  have n2 : c ≠ '\n' := by intro e; subst e; simp at h1
  have hl : lexOne c rest = .ok (.text c, rest) := by
    simp [lexOne, h3.1, h3.2.1, h3.2.2, n1, n2, pure, Except.pure]
  refine run_step _ _ _ p q _ h.closed hl ?_
  have d : ¬ (c.toNat > 255) := by omega
  simp only [step, stepText, h.expanded, h.colorTable, h.fontTable, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    d, h.fallback, Nat.lt_irrefl, cp1252_ascii c h1 h2, he, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (start_norm q (emit_ready p q c h he))
private theorem char_valid (c : Char) : c.toNat < 55296 ∨ (57343 < c.toNat ∧ c.toNat < 1114112) := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  exact this

private theorem fallback_norm (p : Parser) (h : p.fallback = 0) : ({ p with fallback := 0 } : Parser) = p := by
  cases p; simp only at h; subst h; rfl

private theorem q_norm (q : Parser) (h : Ready q) :
    ({ q with fallback := 0, scope := { q.scope with start := false } } : Parser) = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases q with
  | mk scope =>
    cases scope
    simp only at h2 h6
    subst h2 h6
    rfl

private theorem unicode_bmp (p q : Parser) (c : Char) (v : Int) (h : Ready p) (hc : c.toNat ≤ 65535)
    (hv : v = if c.toNat ≥ 32768 then (c.toNat : Int) - 65536 else (c.toNat : Int))
    (he : emit p c = .ok q) : unicode p v = .ok { q with fallback := 1 } := by
  have hval := char_valid c
  have hu : (if v < 0 then v + 65536 else v).toNat = c.toNat := by
    subst hv; split <;> split <;> omega
  have r1 : (decide (v < -32768) || decide (v > 65535)) = false := by
    subst hv; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; split <;> omega
  have e0 := fallback_norm p h.fallback
  have hq := emit_ready p q c h he
  unfold unicode
  simp only [h.skip, Bool.false_and, Bool.false_eq_true, ↓reduceIte, r1, hu, bind, Except.bind, pure, Except.pure]
  have s1 : ¬ (c.toNat ≥ 55296 ∧ c.toNat ≤ 56319) := by omega
  have s2 : ¬ (c.toNat ≥ 56320 ∧ c.toNat ≤ 57343) := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, s1, s2, ↓reduceIte, Char.ofNat_toNat]
  rw [show ({ p with fallback := 0 } : Parser) = p from e0, he]
  simp only [hq.uc]

private theorem nat_string (k : Nat) : (toString (k : Int)).toList = Nat.toDigits 10 k := by
  show (Nat.repr k).toList = _
  exact Nat.toList_repr

private theorem neg_string (k : Nat) (hk : 0 < k) : (toString (-(k : Int))).toList = '-' :: Nat.toDigits 10 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show ("-" ++ Nat.repr (j + 1)).toList = _
  simp [String.toList_append, Nat.toList_repr]

private theorem consume_fallback (q : Parser) (rest : List Char) (hq : Ready q) :
    runAll ('?' :: rest) { q with fallback := 1 } = runAll rest q := by
  refine run_step '?' rest rest _ q (.text '?') hq.closed (by simp [lexOne, pure, Except.pure]) ?_
  simp only [step, stepText, hq.expanded, hq.colorTable, hq.fontTable, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    bind, Except.bind, pure, Except.pure]
  simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hq
  cases q with
  | mk scope =>
    cases scope
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst_vars
    rfl

private theorem T_uni (p q : Parser) (c : Char) (rest : List Char) (h : Ready p) (hc : c.toNat ≤ 65535)
    (he : emit p c = .ok q) : runAll ((unicodeEscape c.toNat).toList ++ rest) p = runAll rest q := by
  have hq := emit_ready p q c h he
  by_cases hs : c.toNat ≥ 32768
  · have hu := unicode_bmp p q c ((c.toNat : Int) - 65536) h hc (by simp [hs]) he
    have hneg : ((c.toNat : Int) - 65536) = -((65536 - c.toNat : Nat) : Int) := by omega
    have hl : (unicodeEscape c.toNat).toList ++ rest =
        '\\' :: ('u' :: ([] ++ ('-' :: (Nat.toDigits 10 (65536 - c.toNat) ++ '?' :: rest)))) := by
      simp only [unicodeEscape, hs, ↓reduceIte, String.toList_append]
      rw [show (Int.ofNat c.toNat - 65536 : Int) = -((65536 - c.toNat : Nat) : Int) from by omega,
        neg_string _ (by omega)]
      simp
    rw [hl, run_step _ _ ('?' :: rest) p { q with fallback := 1 } (.word "u" (some (-((65536 - c.toNat : Nat) : Int)))) h.closed
      (by rw [lexOne_word _ _ (by decide), lexWord_neg 'u' [] ('?' :: rest) _ (by simp) (by simp) (by omega)
            (by intro x t e; cases e; decide)]; rfl)
      (by simp only [step]; rw [control_u p h, ← hneg]; exact hu)]
    exact consume_fallback q rest hq
  · have hu := unicode_bmp p q c (c.toNat : Int) h hc (by simp [hs]) he
    have hl : (unicodeEscape c.toNat).toList ++ rest =
        '\\' :: ('u' :: ([] ++ (Nat.toDigits 10 c.toNat ++ '?' :: rest))) := by
      simp only [unicodeEscape, hs, ↓reduceIte, String.toList_append]
      rw [show (Int.ofNat c.toNat : Int) = (c.toNat : Int) from rfl, nat_string]
      simp
    rw [hl, run_step _ _ ('?' :: rest) p { q with fallback := 1 } (.word "u" (some (c.toNat : Int))) h.closed
      (by rw [lexOne_word _ _ (by decide), lexWord_nat 'u' [] ('?' :: rest) _ (by simp) (by simp) (by omega)
            (by intro x t e; cases e; decide)]; rfl)
      (by simp only [step]; rw [control_u p h]; exact hu)]
    exact consume_fallback q rest hq
/-! ### When adding a character succeeds -/

private def EmitOK (p : Parser) (c : Char) (font : String) : Prop :=
  (p.scope.defaultTabs == 0 || p.scope.defaultTabs == 12) = true ∧ ¬ (p.doc.size ≥ maxCharacters) ∧
  (decide (c.toNat < 32) && c != '\n' && c != '\t' && c.toNat != 12) = false ∧ fontName p = .ok font ∧
  (decide (p.scope.style.indent ≥ 0) && decide (p.scope.style.indent + p.scope.style.firstIndent ≥ 0)) = true ∧
  (!p.scope.style.underline || p.scope.underlineColor.1 == "auto" ||
    p.scope.underlineColor == (p.scope.style.color, p.scope.style.colorSpace)) = true

private theorem emit_of (p : Parser) (c : Char) (font : String) (h : Ready p) (g : EmitOK p c font) :
    emit p c = .ok (emitted p c { p.scope.style with font := font }) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  unfold emit
  simp only [h.skip, h.fallback, h.high, h.fontTable, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Nat.lt_irrefl, Option.isSome_none, g1, Bool.not_true, g2, g3, g4, g5, g6, pure, Except.pure]

private theorem emit_ok (p q : Parser) (c : Char) (h : Ready p) (he : emit p c = .ok q) :
    ∃ font, EmitOK p c font ∧ q = emitted p c { p.scope.style with font := font } := by
  unfold emit at he
  simp only [h.skip, h.fallback, h.high, h.fontTable, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Nat.lt_irrefl, Option.isSome_none] at he
  by_cases g1 : (p.scope.defaultTabs == 0 || p.scope.defaultTabs == 12) = true
  · simp only [g1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
    by_cases g2 : p.doc.size ≥ maxCharacters
    · simp [g2, throw, throwThe, MonadExceptOf.throw] at he
    · simp only [g2, ↓reduceIte] at he
      cases g3 : (decide (c.toNat < 32) && c != '\n' && c != '\t' && c.toNat != 12)
      · simp only [g3, Bool.false_eq_true, ↓reduceIte] at he
        cases g4 : fontName p with
        | error m => simp [g4] at he
        | ok font =>
          simp only [g4] at he
          cases g5 : (decide (p.scope.style.indent ≥ 0) && decide (p.scope.style.indent + p.scope.style.firstIndent ≥ 0))
          · simp [g5, throw, throwThe, MonadExceptOf.throw] at he
          · simp only [g5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
            cases g6 : (!p.scope.style.underline || p.scope.underlineColor.1 == "auto" ||
                p.scope.underlineColor == (p.scope.style.color, p.scope.style.colorSpace))
            · simp [g6, throw, throwThe, MonadExceptOf.throw] at he
            · simp only [g6, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he
              exact ⟨font, ⟨g1, g2, g3, g4, g5, g6⟩, he.symm⟩
      · simp [g3, throw, throwThe, MonadExceptOf.throw] at he
  · simp [g1, throw, throwThe, MonadExceptOf.throw] at he

private theorem style_beq_refl (s : Style) : (s == s) = true := by
  cases s; simp [BEq.beq, instBEqStyle.beq]

/-! ### Characters written as a pair of codes -/

private theorem unicode_high (p : Parser) (h : Ready p) (hi : Nat) (h1 : 55296 ≤ hi) (h2 : hi ≤ 56319) :
    unicode p (-((65536 - hi : Nat) : Int)) =
      .ok { p with highSurrogate := some (hi, p.scope.style), fallback := 1 } := by
  have hu : (if (-((65536 - hi : Nat) : Int)) < 0 then (-((65536 - hi : Nat) : Int)) + 65536
      else (-((65536 - hi : Nat) : Int))).toNat = hi := by split <;> omega
  have r1 : (decide ((-((65536 - hi : Nat) : Int)) < -32768) || decide ((-((65536 - hi : Nat) : Int)) > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold unicode
  simp only [h.skip, Bool.false_and, Bool.false_eq_true, ↓reduceIte, r1, hu, bind, Except.bind, pure, Except.pure]
  have s1 : (decide (hi ≥ 55296) && decide (hi ≤ 56319)) = true := by simp; omega
  simp only [s1, ↓reduceIte, h.high, Option.isSome_none, Bool.false_eq_true, h.uc]

private theorem unicode_low (p q : Parser) (h : Ready p) (hi lo : Nat) (c : Char)
    (l1 : 56320 ≤ lo) (l2 : lo ≤ 57343)
    (hc : 65536 + (hi - 55296) * 1024 + lo - 56320 = c.toNat)
    (he : emit p c = .ok q) :
    unicode { p with highSurrogate := some (hi, p.scope.style) } (-((65536 - lo : Nat) : Int)) =
      .ok { q with fallback := q.scope.uc } := by
  have hu : (if (-((65536 - lo : Nat) : Int)) < 0 then (-((65536 - lo : Nat) : Int)) + 65536
      else (-((65536 - lo : Nat) : Int))).toNat = lo := by split <;> omega
  have r1 : (decide ((-((65536 - lo : Nat) : Int)) < -32768) || decide ((-((65536 - lo : Nat) : Int)) > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have e0 : ({ p with highSurrogate := none, fallback := 0 } : Parser) = p := by
    have a := h.fallback; have b := h.high
    cases p; simp only at a b; subst a b; rfl
  unfold unicode
  simp only [h.skip, Bool.false_and, Bool.false_eq_true, ↓reduceIte, r1, hu, bind, Except.bind, pure, Except.pure]
  have s1 : (decide (lo ≥ 55296) && decide (lo ≤ 56319)) = false := by simp; omega
  have s2 : (decide (lo ≥ 56320) && decide (lo ≤ 57343)) = true := by simp; omega
  simp only [s1, s2, ↓reduceIte, Bool.false_eq_true, bne, style_beq_refl, Bool.not_true, hc, Char.ofNat_toNat]
  rw [show ({ p with highSurrogate := none, fallback := 0 } : Parser) = p from e0, he]

private theorem eat (q : Parser) (rest : List Char) (h1 : q.closed = false) (h2 : q.scope.expandedColorTable = false)
    (h3 : q.scope.colorTable = false) (h4 : q.scope.fontTable = false) (h5 : q.fallback = 0)
    (h6 : q.scope.start = false) : runAll ('?' :: rest) { q with fallback := 1 } = runAll rest q := by
  refine run_step '?' rest rest _ q (.text '?') h1 (by simp [lexOne, pure, Except.pure]) ?_
  simp only [step, stepText, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    bind, Except.bind, pure, Except.pure]
  simp
  cases q with
  | mk scope =>
    cases scope
    simp only at h1 h2 h3 h4 h5 h6
    subst_vars
    rfl

private theorem control_u' (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = false) (hst : p.scope.starred = false)
    (hstart : p.scope.start = false) (n : Int) : control p "u" (some n) = unicode p n := by
  rw [control_fmt p hf hs hst hstart _ _ (by decide) (by decide)]; rfl

private theorem lex_uni_neg (m : Nat) (tail : List Char) (h1 : 32768 ≤ m) (h2 : m ≤ 65535) :
    ∃ r, (unicodeEscape m).toList ++ tail = '\\' :: r ∧
      lexOne '\\' r = .ok (.word "u" (some (-((65536 - m : Nat) : Int))), '?' :: tail) := by
  refine ⟨'u' :: ([] ++ ('-' :: (Nat.toDigits 10 (65536 - m) ++ '?' :: tail))), ?_, ?_⟩
  · have hs : m ≥ 32768 := h1
    simp only [unicodeEscape, hs, ↓reduceIte, String.toList_append]
    rw [show (Int.ofNat m - 65536 : Int) = -((65536 - m : Nat) : Int) from by
      have : (Int.ofNat m : Int) = (m : Int) := rfl
      omega, neg_string _ (by omega)]
    simp
  · rw [lexOne_word _ _ (by decide), lexWord_neg 'u' [] ('?' :: tail) _ (by simp) (by simp) (by omega)
      (by intro x t e; cases e; decide)]
    rfl

private theorem T_sup (p q : Parser) (c : Char) (rest : List Char) (h : Ready p) (hc : 65535 < c.toNat)
    (he : emit p c = .ok q) :
    runAll ((unicodeEscape (0xd800 + (c.toNat - 65536) / 1024)).toList ++
      ((unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)).toList ++ rest)) p = runAll rest q := by
  have hval := char_valid c
  have hq := emit_ready p q c h he
  have hdiv : (c.toNat - 65536) / 1024 < 1024 := by omega
  have hmod : (c.toNat - 65536) % 1024 < 1024 := Nat.mod_lt _ (by decide)
  obtain ⟨r1, e1, l1⟩ := lex_uni_neg (0xd800 + (c.toNat - 65536) / 1024)
    ((unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)).toList ++ rest) (by omega) (by omega)
  obtain ⟨r2, e2, l2⟩ := lex_uni_neg (0xdc00 + (c.toNat - 65536) % 1024) rest (by omega) (by omega)
  rw [e1, run_step _ _ _ p _ _ h.closed l1
    (by simp only [step]; rw [control_u p h]; exact unicode_high p h _ (by omega) (by omega))]
  refine (eat ({ p with highSurrogate := some (0xd800 + (c.toNat - 65536) / 1024, p.scope.style) } : Parser)
    _ h.closed h.expanded h.colorTable h.fontTable h.fallback h.start).trans ?_
  rw [e2]
  refine (run_step '\\' r2 _
    ({ p with highSurrogate := some (0xd800 + (c.toNat - 65536) / 1024, p.scope.style) } : Parser)
    _ _ h.closed l2 (by
      simp only [step]
      rw [control_u' ({ p with highSurrogate := some (0xd800 + (c.toNat - 65536) / 1024, p.scope.style) } : Parser)
        h.fallback h.skip h.starred h.start]
      exact unicode_low p _ h _ _ c (by omega) (by omega) (by omega) he)).trans ?_
  rw [hq.uc, consume_fallback _ rest hq]

/-- Reading the escape of any character adds exactly that character. -/
private theorem escape_reads_back (p q : Parser) (c : Char) (rest : List Char) (h : Ready p) (he : emit p c = .ok q) :
    runAll ((escape c).toList ++ rest) p = runAll rest q := by
  by_cases c1 : c = '\n'
  · subst c1; exact T_par p q rest h he
  by_cases c2 : c = '\t'
  · subst c2; exact T_tab p q rest h he
  unfold escape
  by_cases c3 : c = '\\' ∨ c = '{' ∨ c = '}'
  · have : (c == '\\' || c == '{' || c == '}') = true := by rcases c3 with rfl | rfl | rfl <;> decide
    simp only [beq_iff_eq, c1, c2, ↓reduceIte, this]
    rw [show ("\\".push c).toList = ['\\', c] from by simp]
    exact T_sym p q c rest h c3 he
  have n3 : (c == '\\' || c == '{' || c == '}') = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨fun e => c3 (Or.inl e), fun e => c3 (Or.inr (Or.inl e))⟩, fun e => c3 (Or.inr (Or.inr e))⟩
  simp only [beq_iff_eq, c1, c2, ↓reduceIte, n3, Bool.false_eq_true]
  by_cases c4 : (decide (c.toNat ≥ 32) && decide (c.toNat < 127)) = true
  · simp only [c4, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
    rw [show (String.singleton c).toList = [c] from by simp]
    exact T_text p q c rest h c4.1 c4.2
      ⟨fun e => c3 (Or.inl e), fun e => c3 (Or.inr (Or.inl e)), fun e => c3 (Or.inr (Or.inr e))⟩ he
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : c.toNat ≤ 65535
  · simp only [c5, ↓reduceIte]
    exact T_uni p q c rest h c5 he
  · simp only [c5, ↓reduceIte, String.toList_append, List.append_assoc]
    exact T_sup p q c rest h (by omega) he

/-! ### Formatting controls -/

private def upd (p : Parser) (st : Style) (fi : Option Nat) (dt : Nat) (sz lm : Bool) (ps : Style) : Parser :=
  { p with scope := { p.scope with style := st, fontIndex := fi, defaultTabs := dt, slZero := sz, lineMode := lm },
           paragraphStyle := ps }

private theorem upd_ready (p : Parser) (h : Ready p) (st fi dt sz lm ps) : Ready (upd p st fi dt sz lm ps) :=
  ⟨h.closed, h.fallback, h.high, h.skip, h.starred, h.start, h.fontTable, h.colorTable, h.expanded, h.uc⟩

private theorem ctl (p : Parser) (h : Ready p) (st fi dt sz lm ps) (w : String) (n : Option Int) (h1 : (w == "bin") = false)
    (h2 : ["fonttbl", "colortbl", "info", "generator"].contains w = false) :
    control (upd p st fi dt sz lm ps) w n = formatting (upd p st fi dt sz lm ps) w n :=
  control_ready _ (upd_ready p h ..) w n h1 h2

private theorem f_pard (p st fi dt sz lm ps) : formatting (upd p st fi dt sz lm ps) "pard" none =
    .ok (upd p (paragraphFrom st {}) fi 0 true false (paragraphFrom st {})) := rfl

private theorem f_q (p st fi dt sz lm ps) (x : Char) (a : String)
    (hx : (x, a) ∈ [('l', "left"), ('c', "center"), ('r', "right"), ('j', "justify")]) :
    formatting (upd p st fi dt sz lm ps) (String.ofList ['q', x]) none =
    .ok (upd p { st with alignment := a } fi dt sz lm { st with alignment := a }) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem f_li (p st fi dt sz lm ps) (v : Int) (h1 : -14400 ≤ v) (h2 : v ≤ 14400) :
    formatting (upd p st fi dt sz lm ps) "li" (some v) =
    .ok (upd p { st with indent := v } fi dt sz lm { st with indent := v }) := by
  simp [formatting, number, h1, h2, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_fi (p st fi dt sz lm ps) (v : Int) (h1 : -14400 ≤ v) (h2 : v ≤ 14400) :
    formatting (upd p st fi dt sz lm ps) "fi" (some v) =
    .ok (upd p { st with firstIndent := v } fi dt sz lm { st with firstIndent := v }) := by
  simp [formatting, number, h1, h2, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_ri (p st fi dt sz lm ps) (n : Nat) (h2 : n ≤ 14400) :
    formatting (upd p st fi dt sz lm ps) "ri" (some (n : Int)) =
    .ok (upd p { st with rightIndent := n } fi dt sz lm { st with rightIndent := n }) := by
  have : (n : Int) ≤ 14400 := by omega
  have h0 : -14400 ≤ (n : Int) := by omega
  have h3 : ¬ ((n : Int) < 0) := by omega
  simp [formatting, number, this, h0, h3, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_sb (p st fi dt sz lm ps) (n : Nat) (h2 : n ≤ 14400) :
    formatting (upd p st fi dt sz lm ps) "sb" (some (n : Int)) =
    .ok (upd p { st with spaceBefore := n } fi dt sz lm { st with spaceBefore := n }) := by
  have : (n : Int) ≤ 14400 := by omega
  have h0 : -14400 ≤ (n : Int) := by omega
  have h3 : ¬ ((n : Int) < 0) := by omega
  simp [formatting, number, this, h0, h3, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_lwlist (p st fi dt sz lm ps) (n : Nat) (h2 : n ≤ 18) :
    formatting (upd p st fi dt sz lm ps) "lwlist" (some (n : Int)) =
    .ok (upd p { st with list := n } fi dt sz lm { st with list := n }) := by
  have : (n : Int) ≤ 18 := by omega
  have h0 : (0 : Int) ≤ (n : Int) := by omega
  simp [formatting, number, this, h0, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_sa (p st fi dt sz lm ps) (n : Nat) (h2 : n ≤ 14400) :
    formatting (upd p st fi dt sz lm ps) "sa" (some (n : Int)) =
    .ok (upd p { st with spaceAfter := n } fi dt sz lm { st with spaceAfter := n }) := by
  have : (n : Int) ≤ 14400 := by omega
  have h0 : -14400 ≤ (n : Int) := by omega
  have h3 : ¬ ((n : Int) < 0) := by omega
  simp [formatting, number, this, h0, h3, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_sl (p st fi dt sz lm ps) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 28800) :
    formatting (upd p st fi dt sz lm ps) "sl" (some (n : Int)) =
    .ok (upd p { st with lineSpacing := n, lineMultiple := lm } fi dt false lm
      { st with lineSpacing := n, lineMultiple := lm }) := by
  have : (n : Int) ≤ 28800 := by omega
  have h4 : ¬ (n = 0) := by omega
  simp [formatting, number, this, h4, bind, Except.bind, pure, Except.pure, paragraph, upd]

private theorem f_slmult (p st fi dt lm ps) (b : Bool) :
    formatting (upd p st fi dt false lm ps) "slmult" (some ((if b then 1 else 0 : Nat) : Int)) =
    .ok (upd p { st with lineMultiple := b } fi dt false b { st with lineMultiple := b }) := by
  cases b <;> simp [formatting, pure, Except.pure, paragraph, upd]

private theorem f_f (p st fi dt sz lm ps) (n : Nat) (h : n ≤ 65535) :
    formatting (upd p st fi dt sz lm ps) "f" (some (n : Int)) = .ok (upd p st (some n) dt sz lm ps) := by
  have : (n : Int) ≤ 65535 := by omega
  simp [formatting, number, this, bind, Except.bind, pure, Except.pure, upd]

private theorem f_fs (p st fi dt sz lm ps) (n : Nat) (h1 : 2 ≤ n) (h2 : n ≤ 400) :
    formatting (upd p st fi dt sz lm ps) "fs" (some (n : Int)) = .ok (upd p { st with size := n } fi dt sz lm ps) := by
  have : (n : Int) ≤ 400 := by omega
  have h3 : (2 : Int) ≤ (n : Int) := by omega
  simp [formatting, number, this, h3, bind, Except.bind, pure, Except.pure, upd]

private theorem f_cf (p st fi dt sz lm ps) (n : Nat) (c cs : String) (h : resolveColor p (n : Int) = .ok (c, cs)) :
    formatting (upd p st fi dt sz lm ps) "cf" (some (n : Int)) =
      .ok (upd p { st with color := c, colorSpace := cs } fi dt sz lm ps) := by
  have h' : resolveColor (upd p st fi dt sz lm ps) (n : Int) = .ok (c, cs) := h
  simp only [upd] at h'
  simp [formatting, number, h', bind, Except.bind, pure, Except.pure, upd]

private theorem f_b (p st fi dt sz lm ps) (b : Bool) :
    formatting (upd p st fi dt sz lm ps) "b" (some ((if b then 1 else 0 : Nat) : Int)) =
      .ok (upd p { st with bold := b } fi dt sz lm ps) := by
  cases b <;> simp [formatting, pure, Except.pure, upd, setStyle]

private theorem f_i (p st fi dt sz lm ps) (b : Bool) :
    formatting (upd p st fi dt sz lm ps) "i" (some ((if b then 1 else 0 : Nat) : Int)) =
      .ok (upd p { st with italic := b } fi dt sz lm ps) := by
  cases b <;> simp [formatting, pure, Except.pure, upd, setStyle]

private theorem f_ul (p st fi dt sz lm ps) (b : Bool) :
    formatting (upd p st fi dt sz lm ps) "ul" (some ((if b then 1 else 0 : Nat) : Int)) =
      .ok (upd p { st with underline := b } fi dt sz lm ps) := by
  cases b <;> simp [formatting, pure, Except.pure, upd, setStyle]

private theorem f_strike (p st fi dt sz lm ps) (b : Bool) :
    formatting (upd p st fi dt sz lm ps) "strike" (some ((if b then 1 else 0 : Nat) : Int)) =
      .ok (upd p { st with strike := b } fi dt sz lm ps) := by
  cases b <;> simp [formatting, pure, Except.pure, upd]

private theorem f_lwhl (p st fi dt sz lm ps) (n : Nat) (h : n ≤ 7) :
    formatting (upd p st fi dt sz lm ps) "lwhl" (some (n : Int)) = .ok (upd p { st with highlight := n } fi dt sz lm ps) := by
  have : (n : Int) ≤ 7 := by omega
  simp [formatting, number, this, bind, Except.bind, pure, Except.pure, upd]

/-- The control word for a position, as its first letter and the rest. -/
private def posWord (n : Nat) : Char × List Char :=
  if n == 1 then ('s', ['u', 'p', 'e', 'r']) else if n == 2 then ('s', ['u', 'b'])
  else ('n', ['o', 's', 'u', 'p', 'e', 'r', 's', 'u', 'b'])

private theorem posWord_cases (n : Nat) (h : n ≤ 2) :
    (n = 0 ∧ posWord n = ('n', ['o', 's', 'u', 'p', 'e', 'r', 's', 'u', 'b'])) ∨
    (n = 1 ∧ posWord n = ('s', ['u', 'p', 'e', 'r'])) ∨ (n = 2 ∧ posWord n = ('s', ['u', 'b'])) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [posWord]

private theorem f_pos (p st fi dt sz lm ps) (n : Nat) (h : n ≤ 2) :
    formatting (upd p st fi dt sz lm ps) (String.ofList ((posWord n).1 :: (posWord n).2)) none =
      .ok (upd p { st with position := n } fi dt sz lm ps) := by
  rcases posWord_cases n h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;>
    simp [formatting, pure, Except.pure, upd]

/-! ### One control word at a time -/

private theorem piece_plain (p p' : Parser) (f : Char) (l tail t : List Char) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63) (ht : tail = '\\' :: t)
    (hctl : control p (String.ofList (f :: l)) none = .ok p') :
    runAll ('\\' :: f :: (l ++ tail)) p = runAll tail p' := by
  subst ht
  exact run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_plain f l _ hl hn (by intro c t e; cases e; decide)]; rfl)
    (by simp only [step]; exact hctl)

private theorem piece_nat (p p' : Parser) (f : Char) (l tail t : List Char) (n : Nat) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63) (hv : n < 10000000000)
    (ht : tail = '\\' :: t) (hctl : control p (String.ofList (f :: l)) (some (n : Int)) = .ok p') :
    runAll ('\\' :: f :: (l ++ (Nat.toDigits 10 n ++ tail))) p = runAll tail p' := by
  subst ht
  exact run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_nat f l _ n hl hn hv (by intro c t e; cases e; decide)]; rfl)
    (by simp only [step]; exact hctl)

private theorem piece_nat_sp (p p' : Parser) (f : Char) (l rest : List Char) (n : Nat) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63) (hv : n < 10000000000)
    (hctl : control p (String.ofList (f :: l)) (some (n : Int)) = .ok p') :
    runAll ('\\' :: f :: (l ++ (Nat.toDigits 10 n ++ ' ' :: rest))) p = runAll rest p' :=
  run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_nat f l _ n hl hn hv (by intro c t e; cases e; decide)]; rfl)
    (by simp only [step]; exact hctl)

private theorem piece_int (p p' : Parser) (f : Char) (l tail t : List Char) (v : Int) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (hv : -10000000000 < v ∧ v < 10000000000)
    (ht : tail = '\\' :: t) (hctl : control p (String.ofList (f :: l)) (some v) = .ok p') :
    runAll ('\\' :: f :: (l ++ ((toString v).toList ++ tail))) p = runAll tail p' := by
  subst ht
  by_cases hneg : v < 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, v = -(k : Int) := ⟨v.natAbs, by omega⟩
    rw [neg_string k (by omega)]
    exact run_step _ _ _ p p' _ hc
      (by rw [lexOne_word _ _ hf, List.cons_append,
            lexWord_neg f l _ k hl hn (by omega) (by intro c t e; cases e; decide)]; rfl)
      (by simp only [step]; exact hctl)
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, v = (k : Int) := ⟨v.toNat, by omega⟩
    rw [nat_string k]
    exact piece_nat p p' f l _ t k hc hf hl hn (by omega) rfl hctl
/-! ### Paragraph controls and character controls read back -/

private structure ParaOK (s : Style) : Prop where
  align : s.alignment = "left" ∨ s.alignment = "center" ∨ s.alignment = "right" ∨ s.alignment = "justify"
  indent : -14400 ≤ s.indent ∧ s.indent ≤ 14400
  first : -14400 ≤ s.firstIndent ∧ s.firstIndent ≤ 14400
  right : s.rightIndent ≤ 14400
  before : s.spaceBefore ≤ 14400
  after : s.spaceAfter ≤ 14400
  list : s.list ≤ 18
  line : 1 ≤ s.lineSpacing ∧ s.lineSpacing ≤ 28800

private theorem nat_toString (n : Nat) : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr

private theorem bit_string (b : Bool) : (if b then "1" else "0").toList = Nat.toDigits 10 (if b then 1 else 0) := by
  cases b <;> rfl

private theorem par_list (s : Style) (rest : List Char) (x : Char) (a : String) (ha : s.alignment = a)
    (hx : (x, a) ∈ [('l', "left"), ('c', "center"), ('r', "right"), ('j', "justify")]) :
    (paragraphControls s).toList ++ rest =
      '\\' :: 'p' :: (['a', 'r', 'd'] ++ ('\\' :: 'q' :: ([x] ++ ('\\' :: 'l' :: (['i'] ++ ((toString s.indent).toList ++
      ('\\' :: 'f' :: (['i'] ++ ((toString s.firstIndent).toList ++
      ('\\' :: 'r' :: (['i'] ++ (Nat.toDigits 10 s.rightIndent ++
      ('\\' :: 's' :: (['b'] ++ (Nat.toDigits 10 s.spaceBefore ++
      ('\\' :: 's' :: (['a'] ++ (Nat.toDigits 10 s.spaceAfter ++
      ('\\' :: 'l' :: (['w', 'l', 'i', 's', 't'] ++ (Nat.toDigits 10 s.list ++
      ('\\' :: 's' :: (['l'] ++ (Nat.toDigits 10 s.lineSpacing ++
      ('\\' :: 's' :: (['l', 'm', 'u', 'l', 't'] ++
        (Nat.toDigits 10 (if s.lineMultiple then 1 else 0) ++ ' ' :: rest))))))))))))))))))))))))))) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  have e0 : (if s.alignment == "center" then "\\qc" else if s.alignment == "right" then "\\qr"
    else if s.alignment == "justify" then "\\qj" else "\\ql") = String.ofList ['\\', 'q', x] := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ha] <;> decide
  have e1 : (paragraphControls s) = "\\pard" ++ (String.ofList ['\\', 'q', x]) ++
      "\\li" ++ toString s.indent ++ "\\fi" ++ toString s.firstIndent ++ "\\ri" ++ toString s.rightIndent ++
      "\\sb" ++ toString s.spaceBefore ++ "\\sa" ++ toString s.spaceAfter ++
      "\\lwlist" ++ toString s.list ++
      "\\sl" ++ toString s.lineSpacing ++ "\\slmult" ++ (if s.lineMultiple then "1" else "0") ++ " " := by
    unfold paragraphControls
    rw [e0]
  rw [e1]
  simp only [String.toList_append, List.append_assoc, bit_string, nat_toString, String.toList_ofList]
  rfl

private def Q1 (st : Style) : Style := paragraphFrom st {}
private def Q2 (st : Style) (a : String) : Style := { Q1 st with alignment := a }
private def Q3 (st : Style) (a : String) (s : Style) : Style := { Q2 st a with indent := s.indent }
private def Q4 (st : Style) (a : String) (s : Style) : Style := { Q3 st a s with firstIndent := s.firstIndent }
private def Q5 (st : Style) (a : String) (s : Style) : Style := { Q4 st a s with rightIndent := s.rightIndent }
private def Q6 (st : Style) (a : String) (s : Style) : Style := { Q5 st a s with spaceBefore := s.spaceBefore }
private def Q7 (st : Style) (a : String) (s : Style) : Style := { Q6 st a s with spaceAfter := s.spaceAfter }
private def Q7b (st : Style) (a : String) (s : Style) : Style := { Q7 st a s with list := s.list }
private def Q8 (st : Style) (a : String) (s : Style) : Style :=
  { Q7b st a s with lineSpacing := s.lineSpacing, lineMultiple := false }
private def Q9 (st : Style) (a : String) (s : Style) : Style := { Q8 st a s with lineMultiple := s.lineMultiple }

private theorem Q9_eq (st s : Style) : Q9 st s.alignment s = paragraphFrom st s := by
  cases st; cases s; rfl

private theorem para_reads (p : Parser) (h : Ready p) (st : Style) (fi : Option Nat) (dt : Nat) (sz lm : Bool) (ps : Style)
    (s : Style) (ok : ParaOK s) (rest : List Char) :
    runAll ((paragraphControls s).toList ++ rest) (upd p st fi dt sz lm ps) =
      runAll rest (upd p (paragraphFrom st s) fi 0 false s.lineMultiple (paragraphFrom st s)) := by
  obtain ⟨x, a, ha, hx⟩ : ∃ (x : Char) (a : String), s.alignment = a ∧
      (x, a) ∈ [('l', "left"), ('c', "center"), ('r', "right"), ('j', "justify")] := by
    rcases ok.align with e | e | e | e
    · exact ⟨'l', _, e, by simp⟩
    · exact ⟨'c', _, e, by simp⟩
    · exact ⟨'r', _, e, by simp⟩
    · exact ⟨'j', _, e, by simp⟩
  have hxl : ∀ c ∈ [x], isLetter c = true := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hxw : ((String.ofList ['q', x]) == "bin") = false ∧
      ["fonttbl", "colortbl", "info", "generator"].contains (String.ofList ['q', x]) = false := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hc := h.closed
  rw [par_list s rest x a ha hx]
  rw [piece_plain (upd p st fi dt sz lm ps) (upd p (Q1 st) fi 0 true false (Q1 st)) 'p' ['a', 'r', 'd'] _ _ hc
    (by decide) (by decide) (by decide) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_pard ..)]
  rw [piece_plain (upd p (Q1 st) fi 0 true false (Q1 st)) (upd p (Q2 st a) fi 0 true false (Q2 st a)) 'q' [x] _ _ hc
    (by decide) hxl (by simp) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ hxw.1 hxw.2]; exact f_q _ _ _ _ _ _ _ x a hx)]
  rw [piece_int (upd p (Q2 st a) fi 0 true false (Q2 st a)) (upd p (Q3 st a s) fi 0 true false (Q3 st a s))
    'l' ['i'] _ _ s.indent hc (by decide) (by decide) (by decide) (by have := ok.indent; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_li _ _ _ _ _ _ _ _ ok.indent.1 ok.indent.2)]
  rw [piece_int (upd p (Q3 st a s) fi 0 true false (Q3 st a s)) (upd p (Q4 st a s) fi 0 true false (Q4 st a s))
    'f' ['i'] _ _ s.firstIndent hc (by decide) (by decide) (by decide) (by have := ok.first; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_fi _ _ _ _ _ _ _ _ ok.first.1 ok.first.2)]
  rw [piece_nat (upd p (Q4 st a s) fi 0 true false (Q4 st a s)) (upd p (Q5 st a s) fi 0 true false (Q5 st a s))
    'r' ['i'] _ _ s.rightIndent hc (by decide) (by decide) (by decide) (by have := ok.right; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_ri _ _ _ _ _ _ _ _ ok.right)]
  rw [piece_nat (upd p (Q5 st a s) fi 0 true false (Q5 st a s)) (upd p (Q6 st a s) fi 0 true false (Q6 st a s))
    's' ['b'] _ _ s.spaceBefore hc (by decide) (by decide) (by decide) (by have := ok.before; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_sb _ _ _ _ _ _ _ _ ok.before)]
  rw [piece_nat (upd p (Q6 st a s) fi 0 true false (Q6 st a s)) (upd p (Q7 st a s) fi 0 true false (Q7 st a s))
    's' ['a'] _ _ s.spaceAfter hc (by decide) (by decide) (by decide) (by have := ok.after; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_sa _ _ _ _ _ _ _ _ ok.after)]
  rw [piece_nat (upd p (Q7 st a s) fi 0 true false (Q7 st a s)) (upd p (Q7b st a s) fi 0 true false (Q7b st a s))
    'l' ['w', 'l', 'i', 's', 't'] _ _ s.list hc (by decide) (by decide) (by decide) (by have := ok.list; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_lwlist _ _ _ _ _ _ _ _ ok.list)]
  rw [piece_nat (upd p (Q7b st a s) fi 0 true false (Q7b st a s)) (upd p (Q8 st a s) fi 0 false false (Q8 st a s))
    's' ['l'] _ _ s.lineSpacing hc (by decide) (by decide) (by decide) (by have := ok.line; omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_sl _ _ _ _ _ _ _ _ ok.line.1 ok.line.2)]
  rw [piece_nat_sp (upd p (Q8 st a s) fi 0 false false (Q8 st a s))
    (upd p (Q9 st a s) fi 0 false s.lineMultiple (Q9 st a s))
    's' ['l', 'm', 'u', 'l', 't'] rest (if s.lineMultiple then 1 else 0) hc (by decide) (by decide) (by decide)
    (by split <;> decide)
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_slmult _ _ _ _ _ _ s.lineMultiple)]
  subst ha
  rw [Q9_eq]

/-- `st` with the character formatting of `s` (all but the font). -/
private def charFrom (st s : Style) : Style :=
  { st with
    size := s.size
    color := s.color
    colorSpace := s.colorSpace
    bold := s.bold
    italic := s.italic
    strike := s.strike
    position := s.position
    highlight := s.highlight
    underline := s.underline }

private def C1 (st s : Style) : Style := { st with size := s.size }
private def C2 (st s : Style) : Style := { C1 st s with color := s.color, colorSpace := s.colorSpace }
private def C3 (st s : Style) : Style := { C2 st s with bold := s.bold }
private def C4 (st s : Style) : Style := { C3 st s with italic := s.italic }
private def C5 (st s : Style) : Style := { C4 st s with strike := s.strike }
private def C6 (st s : Style) : Style := { C5 st s with position := s.position }
private def C7 (st s : Style) : Style := { C6 st s with highlight := s.highlight }
private def C8 (st s : Style) : Style := { C7 st s with underline := s.underline }

private theorem C8_eq (st s : Style) : C8 st s = charFrom st s := by cases st; cases s; rfl

private theorem pos_list (n : Nat) :
    (if n == 1 then "\\super" else if n == 2 then "\\sub" else "\\nosupersub").toList =
      '\\' :: (posWord n).1 :: (posWord n).2 := by
  unfold posWord
  split
  · rfl
  · split <;> rfl

private theorem char_list (fonts : Array String) (colors : Array (String × String)) (s : Style) (rest : List Char) :
    (characterControls fonts colors s).toList ++ rest =
      '\\' :: 'f' :: ([] ++ (Nat.toDigits 10 ((fonts.findIdx? (· == s.font)).getD 0) ++
      ('\\' :: 'f' :: (['s'] ++ (Nat.toDigits 10 s.size ++
      ('\\' :: 'c' :: (['f'] ++ (Nat.toDigits 10 ((colors.findIdx? (· == (s.color, s.colorSpace))).getD 0) ++
      ('\\' :: 'b' :: ([] ++ (Nat.toDigits 10 (if s.bold then 1 else 0) ++
      ('\\' :: 'i' :: ([] ++ (Nat.toDigits 10 (if s.italic then 1 else 0) ++
      ('\\' :: 's' :: (['t', 'r', 'i', 'k', 'e'] ++ (Nat.toDigits 10 (if s.strike then 1 else 0) ++
      ('\\' :: (posWord s.position).1 :: ((posWord s.position).2 ++
      ('\\' :: 'l' :: (['w', 'h', 'l'] ++ (Nat.toDigits 10 s.highlight ++
      ('\\' :: 'u' :: (['l'] ++ (Nat.toDigits 10 (if s.underline then 1 else 0) ++ ' ' :: rest))))))))))))))))))))))))) := by
  have e := pos_list s.position
  simp only [characterControls, String.toList_append, e]
  simp [bit_string]

private theorem char_reads (p : Parser) (h : Ready p) (st : Style) (fi : Option Nat) (dt : Nat) (sz lm : Bool) (ps : Style)
    (fonts : Array String) (colors : Array (String × String)) (s : Style) (rest : List Char)
    (hf : (fonts.findIdx? (· == s.font)).getD 0 ≤ 65535) (hs : 2 ≤ s.size ∧ s.size ≤ 400)
    (hci : (colors.findIdx? (· == (s.color, s.colorSpace))).getD 0 < 10000000000)
    (hcol : resolveColor p (((colors.findIdx? (· == (s.color, s.colorSpace))).getD 0 : Nat) : Int) =
      .ok (s.color, s.colorSpace)) (hpos : s.position ≤ 2) (hhl : s.highlight ≤ 7) :
    runAll ((characterControls fonts colors s).toList ++ rest) (upd p st fi dt sz lm ps) =
      runAll rest (upd p (charFrom st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps) := by
  have hc := h.closed
  rw [char_list]
  rw [piece_nat (upd p st fi dt sz lm ps) (upd p st (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'f' [] _ _ ((fonts.findIdx? (· == s.font)).getD 0) hc (by decide) (by simp) (by decide) (by omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_f _ _ _ _ _ _ _ _ hf)]
  rw [piece_nat (upd p st (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C1 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'f' ['s'] _ _ s.size hc (by decide) (by decide) (by decide) (by omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_fs _ _ _ _ _ _ _ _ hs.1 hs.2)]
  rw [piece_nat (upd p (C1 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C2 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'c' ['f'] _ _ ((colors.findIdx? (· == (s.color, s.colorSpace))).getD 0) hc (by decide) (by decide) (by decide) hci rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_cf _ _ _ _ _ _ _ _ _ _ hcol)]
  rw [piece_nat (upd p (C2 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C3 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'b' [] _ _ (if s.bold then 1 else 0) hc (by decide) (by simp) (by decide) (by split <;> decide) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_b _ _ _ _ _ _ _ s.bold)]
  rw [piece_nat (upd p (C3 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C4 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'i' [] _ _ (if s.italic then 1 else 0) hc (by decide) (by simp) (by decide) (by split <;> decide) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_i _ _ _ _ _ _ _ s.italic)]
  rw [piece_nat (upd p (C4 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C5 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    's' ['t', 'r', 'i', 'k', 'e'] _ _ (if s.strike then 1 else 0) hc (by decide) (by decide) (by decide) (by split <;> decide) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_strike _ _ _ _ _ _ _ s.strike)]
  rw [piece_plain (upd p (C5 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C6 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (posWord s.position).1 (posWord s.position).2 _ _ hc
    (by rcases posWord_cases _ hpos with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide)
    (by rcases posWord_cases _ hpos with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide)
    (by rcases posWord_cases _ hpos with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _
          (by rcases posWord_cases _ hpos with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide)
          (by rcases posWord_cases _ hpos with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> decide)]
        exact f_pos _ _ _ _ _ _ _ s.position hpos)]
  rw [piece_nat (upd p (C6 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C7 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'l' ['w', 'h', 'l'] _ _ s.highlight hc (by decide) (by decide) (by decide) (by omega) rfl
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_lwhl _ _ _ _ _ _ _ _ hhl)]
  rw [piece_nat_sp (upd p (C7 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    (upd p (C8 st s) (some ((fonts.findIdx? (· == s.font)).getD 0)) dt sz lm ps)
    'u' ['l'] rest (if s.underline then 1 else 0) hc (by decide) (by decide) (by decide) (by split <;> decide)
    (by rw [ctl p h _ _ _ _ _ _ _ _ (by decide) (by decide)]; exact f_ul _ _ _ _ _ _ _ s.underline)]
  rw [C8_eq]

/-! ### One character with its formatting -/

private theorem set_self (doc : Document) (i : Nat) (g : Glyph) (hg : ∀ h : i < doc.size, g = doc[i]) :
    doc.set! i g = doc := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i e; subst e; exact hg h2
    · rfl

private theorem restyle_id (style : Style) : ∀ (count i : Nat) (doc : Document),
    (∀ j, i ≤ j → j < i + count → ∀ h : j < doc.size, paragraphFrom doc[j].style style = doc[j].style) →
    restyle style count i doc = doc := by
  intro count
  induction count with
  | zero => intro i doc _; rfl
  | succ n ih =>
    intro i doc h
    have e : doc.set! i { doc[i]! with style := paragraphFrom doc[i]!.style style } = doc := by
      apply set_self
      intro hi
      rw [getElem!_pos doc i hi, h i (Nat.le_refl _) (by omega) hi]
    simp only [restyle, getD_bang]
    rw [e]
    exact ih (i + 1) doc (fun j h1 h2 hj => h j (by omega) (by omega) hj)

private def after (q : Parser) (c : Char) (sty : Style) : Parser :=
  { q with
    doc := q.doc.push ⟨c, sty⟩
    paragraphStyle := sty
    paragraphStart := if c == '\n' then q.doc.size + 1 else q.paragraphStart }

private theorem emitted_spec (q : Parser) (c : Char) (sty : Style)
    (hall : ∀ j, q.paragraphStart ≤ j → ∀ h : j < (q.doc.push ⟨c, sty⟩).size,
      paragraphFrom (q.doc.push ⟨c, sty⟩)[j].style sty = (q.doc.push ⟨c, sty⟩)[j].style) :
    emitted q c sty = after q c sty := by
  unfold after
  unfold emitted
  by_cases hc : (c == '\n') = true
  · simp only [hc, ↓reduceIte, flushParagraph]
    rw [restyle_id sty _ _ _ (fun j h1 _ hj => hall j h1 hj)]
    simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem style_beq (a b : Style) (h : (a == b) = true) : a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqStyle.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp_all

private theorem prev_same (prev : Option Style) (s : Style) (h : (prev != some s) = false) : prev = some s := by
  cases prev with
  | none => simp only [bne, Bool.not_eq_false'] at h; cases h
  | some t =>
    simp only [bne, Bool.not_eq_false'] at h
    have : (t == s) = true := h
    rw [style_beq t s this]

private theorem style_from (a g : Style) (h1 : charFrom a g = a) (h2 : paragraphFrom a g = a) :
    { a with font := g.font } = g := by
  cases a; cases g
  simp only [charFrom, paragraphFrom, Style.mk.injEq] at h1 h2 ⊢
  simp_all

private theorem para_trans (a b c : Style) (h1 : paragraphFrom a b = a) (h2 : paragraphFrom c b = c) :
    paragraphFrom a c = a := by
  cases a; cases b; cases c
  simp only [paragraphFrom, Style.mk.injEq] at h1 h2 ⊢
  simp_all

private theorem para_self (a : Style) : paragraphFrom a a = a := by cases a; rfl
private theorem char_para (a g : Style) : charFrom (paragraphFrom a g) g = paragraphFrom (charFrom a g) g := by
  cases a; cases g; rfl
private theorem para_para (a g : Style) : paragraphFrom (paragraphFrom a g) g = paragraphFrom a g := by
  cases a; cases g; rfl
private theorem char_char (a g : Style) : charFrom (charFrom a g) g = charFrom a g := by
  cases a; cases g; rfl
private theorem para_char (a g : Style) (h : paragraphFrom a g = a) : paragraphFrom (charFrom a g) g = charFrom a g := by
  cases a; cases g
  simp only [charFrom, paragraphFrom, Style.mk.injEq] at h ⊢
  simp_all
private theorem char_para' (a g : Style) (h : charFrom a g = a) : charFrom (paragraphFrom a g) g = paragraphFrom a g := by
  rw [char_para, h]

private theorem char_para2 (a g s : Style) (h : charFrom a s = a) : charFrom (paragraphFrom a g) s = paragraphFrom a g := by
  cases a; cases g; cases s
  simp only [charFrom, paragraphFrom, Style.mk.injEq] at h ⊢
  simp_all

private theorem piece_plain_sp (p p' : Parser) (f : Char) (l rest : List Char) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (hctl : control p (String.ofList (f :: l)) none = .ok p') :
    runAll ('\\' :: f :: (l ++ ' ' :: rest)) p = runAll rest p' :=
  run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_plain f l _ hl hn (by intro c t e; cases e; decide)]; rfl)
    (by simp only [step]; exact hctl)

/-- The character itself, written as `\page ` or as its escape, reads back. -/
private theorem char_text_reads (q q' : Parser) (c : Char) (rest : List Char) (h : Ready q) (he : emit q c = .ok q') :
    runAll ((if c.toNat == 12 then "\\page " else escape c).toList ++ rest) q = runAll rest q' := by
  by_cases h12 : (c.toNat == 12) = true
  · simp only [h12, ↓reduceIte]
    have hc : c = Char.ofNat 12 := by
      have : c.toNat = 12 := by simpa using h12
      rw [← this, Char.ofNat_toNat]
    subst hc
    exact piece_plain_sp q q' 'p' ['a', 'g', 'e'] rest h.closed (by decide) (by decide) (by decide)
      (by rw [control_ready q h _ _ (by decide) (by decide)]; exact he)
  · simp only [h12, Bool.false_eq_true, ↓reduceIte]
    exact escape_reads_back q q' c rest h he
/-! ### The whole body -/

private structure Tab (F : Array (Nat × String)) (C : Array (String × String)) (q : Parser) : Prop where
  fonts : q.fonts = F
  colors : q.colors = C
  deff : q.defaultFont = 0
  stack : q.stack = [({} : Scope)]
  header : q.header = true

private structure Inv (F : Array (Nat × String)) (C : Array (String × String)) (prev : Option Style) (ps : Bool)
    (done : List Glyph) (q : Parser) : Prop where
  ready : Ready q
  tab : Tab F C q
  tabs : q.scope.defaultTabs = 0
  ulc : q.scope.underlineColor.1 = "auto"
  doc : q.doc = done.toArray
  start : q.paragraphStart ≤ done.length
  fresh : ps = true → q.paragraphStart = done.length
  first : prev = none → ps = true
  last : ∀ s, prev = some s → charFrom q.scope.style s = q.scope.style ∧ fontName q = .ok s.font ∧
    paragraphFrom q.scope.style s = q.scope.style ∧
    ∀ j (hj : j < done.length), q.paragraphStart ≤ j → paragraphFrom done[j].style s = done[j].style
  pstyle : ∀ s, prev = some s → q.paragraphStyle = s

private structure GOK (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) (prev : Option Style) (ps : Bool) (g : Glyph) : Prop where
  para : ParaOK g.style
  size : 2 ≤ g.style.size ∧ g.style.size ≤ 400
  indent : 0 ≤ g.style.indent ∧ 0 ≤ g.style.indent + g.style.firstIndent
  char : (decide (g.char.toNat < 32) && g.char != '\n' && g.char != '\t' && g.char.toNat != 12) = false
  fidx : (fonts.findIdx? (· == g.style.font)).getD 0 ≤ 65535
  font : ∀ q, Tab F C q → q.scope.fontIndex = some ((fonts.findIdx? (· == g.style.font)).getD 0) →
    fontName q = .ok g.style.font
  cidx : (colors.findIdx? (· == (g.style.color, g.style.colorSpace))).getD 0 < 10000000000
  color : ∀ q, Tab F C q →
    resolveColor q (((colors.findIdx? (· == (g.style.color, g.style.colorSpace))).getD 0 : Nat) : Int) =
      .ok (g.style.color, g.style.colorSpace)
  extra : g.style.position ≤ 2 ∧ g.style.highlight ≤ 7
  uniform : ps = false → ∀ s, prev = some s → paragraphFrom g.style s = g.style

private theorem glyph_eta (g : Glyph) : (⟨g.char, g.style⟩ : Glyph) = g := by cases g; rfl

private theorem glyph_reads (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) (prev : Option Style) (ps : Bool) (done : List Glyph) (g : Glyph)
    (q : Parser) (rest : List Char) (inv : Inv F C prev ps done q) (ok : GOK F C fonts colors prev ps g)
    (hsize : done.length < maxCharacters) :
    ∃ q', runAll ((glyphText fonts colors prev ps g).toList ++ rest) q = runAll rest q' ∧
      Inv F C (some g.style) (g.char == '\n') (done ++ [g]) q' := by
  -- paragraph controls
  have st1 : ∀ X : List Char, ∃ q1, runAll ((if ps then paragraphControls g.style else "").toList ++ X) q = runAll X q1 ∧
      Ready q1 ∧ Tab F C q1 ∧ q1.scope.defaultTabs = 0 ∧ q1.scope.underlineColor.1 = "auto" ∧ q1.doc = q.doc ∧
      q1.paragraphStart = q.paragraphStart ∧ paragraphFrom q1.scope.style g.style = q1.scope.style ∧
      (∀ s, prev = some s → charFrom q1.scope.style s = q1.scope.style ∧ fontName q1 = .ok s.font) := by
    intro X
    cases hps : ps with
    | true =>
      refine ⟨upd q (paragraphFrom q.scope.style g.style) q.scope.fontIndex 0 false g.style.lineMultiple
        (paragraphFrom q.scope.style g.style), ?_, upd_ready q inv.ready .., ⟨inv.tab.fonts, inv.tab.colors, inv.tab.deff, inv.tab.stack, inv.tab.header⟩,
        rfl, inv.ulc, rfl, rfl, para_para _ _, ?_⟩
      · simp only [↓reduceIte]
        exact para_reads q inv.ready q.scope.style q.scope.fontIndex q.scope.defaultTabs q.scope.slZero
          q.scope.lineMode q.paragraphStyle g.style ok.para X
      · intro s hs
        obtain ⟨a, b, _, _⟩ := inv.last s hs
        exact ⟨char_para2 _ _ _ a, b⟩
    | false =>
      refine ⟨q, by simp, inv.ready, inv.tab, inv.tabs, inv.ulc, rfl, rfl, ?_, ?_⟩
      · cases hp : prev with
        | none => have := inv.first hp; rw [hps] at this; cases this
        | some s =>
          obtain ⟨_, _, c, _⟩ := inv.last s hp
          exact para_trans _ s _ c (ok.uniform hps s hp)
      · intro s hs
        obtain ⟨a, b, _, _⟩ := inv.last s hs
        exact ⟨a, b⟩
  -- character controls
  have st2 : ∀ (X : List Char) (q1 : Parser), Ready q1 → Tab F C q1 → q1.scope.defaultTabs = 0 →
      q1.scope.underlineColor.1 = "auto" → paragraphFrom q1.scope.style g.style = q1.scope.style →
      (∀ s, prev = some s → charFrom q1.scope.style s = q1.scope.style ∧ fontName q1 = .ok s.font) →
      ∃ q2, runAll ((if prev != some g.style then characterControls fonts colors g.style else "").toList ++ X) q1 =
        runAll X q2 ∧
      Ready q2 ∧ Tab F C q2 ∧ q2.scope.defaultTabs = 0 ∧ q2.scope.underlineColor.1 = "auto" ∧ q2.doc = q1.doc ∧
      q2.paragraphStart = q1.paragraphStart ∧ paragraphFrom q2.scope.style g.style = q2.scope.style ∧
      charFrom q2.scope.style g.style = q2.scope.style ∧ fontName q2 = .ok g.style.font := by
    intro X q1 r1 t1 d1 u1 p1 l1
    cases hne : (prev != some g.style) with
    | true =>
      have t2 : Tab F C (upd q1 (charFrom q1.scope.style g.style)
          (some ((fonts.findIdx? (· == g.style.font)).getD 0)) q1.scope.defaultTabs q1.scope.slZero q1.scope.lineMode
          q1.paragraphStyle) := ⟨t1.fonts, t1.colors, t1.deff, t1.stack, t1.header⟩
      refine ⟨_, ?_, upd_ready q1 r1 .., t2, d1, u1, rfl, rfl, para_char _ _ p1, char_char _ _, ok.font _ t2 rfl⟩
      simp only [↓reduceIte]
      exact char_reads q1 r1 q1.scope.style q1.scope.fontIndex q1.scope.defaultTabs q1.scope.slZero q1.scope.lineMode
        q1.paragraphStyle fonts colors g.style X ok.fidx ok.size ok.cidx (ok.color q1 t1) ok.extra.1 ok.extra.2
    | false =>
      obtain ⟨a, b⟩ := l1 g.style (prev_same prev g.style hne)
      exact ⟨q1, by simp, r1, t1, d1, u1, rfl, rfl, p1, a, b⟩
  obtain ⟨q1, e1, r1, t1, d1, u1, doc1, ps1, p1, l1⟩ := st1
    ((if prev != some g.style then characterControls fonts colors g.style else "").toList ++
      ((if g.char.toNat == 12 then "\\page " else escape g.char).toList ++ rest))
  obtain ⟨q2, e2, r2, t2, d2, u2, doc2, ps2, p2, c2, f2⟩ := st2
    ((if g.char.toNat == 12 then "\\page " else escape g.char).toList ++ rest) q1 r1 t1 d1 u1 p1 l1
  -- the character
  have hsty : ({ q2.scope.style with font := g.style.font } : Style) = g.style := style_from _ _ c2 p2
  have hind : q2.scope.style.indent = g.style.indent := (congrArg (·.indent) p2).symm
  have hfirst : q2.scope.style.firstIndent = g.style.firstIndent := (congrArg (·.firstIndent) p2).symm
  have hdoc : q2.doc = done.toArray := by rw [doc2, doc1, inv.doc]
  have eok : EmitOK q2 g.char g.style.font := by
    refine ⟨by simp [d2], ?_, ok.char, f2, ?_, by simp [u2]⟩
    · rw [hdoc]; simp only [List.size_toArray]; unfold maxCharacters at *; omega
    · rw [hind, hfirst]; simp [ok.indent.1, ok.indent.2]
  have he : emit q2 g.char = .ok (emitted q2 g.char g.style) := by
    rw [emit_of q2 g.char g.style.font r2 eok, hsty]
  have hpar : ∀ j (hj : j < (done ++ [g]).length), q.paragraphStart ≤ j →
      paragraphFrom (done ++ [g])[j].style g.style = (done ++ [g])[j].style := by
    intro j hj hge
    by_cases hlt : j < done.length
    · rw [List.getElem_append_left hlt]
      cases hps : ps with
      | true => have := inv.fresh hps; omega
      | false =>
        cases hp : prev with
        | none => have := inv.first hp; rw [hps] at this; cases this
        | some s =>
          obtain ⟨_, _, _, d⟩ := inv.last s hp
          exact para_trans _ s _ (d j hlt hge) (ok.uniform hps s hp)
    · have : j = done.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
      subst this
      simp [para_self]
  have hpush : q2.doc.push ⟨g.char, g.style⟩ = (done ++ [g]).toArray := by
    rw [hdoc, glyph_eta]; simp
  have hspec : emitted q2 g.char g.style = after q2 g.char g.style := by
    apply emitted_spec
    intro j hge hj
    have hj' : j < (done ++ [g]).length := by
      have := hj; rw [hpush] at this; simpa using this
    have key := hpar j hj' (by rw [ps2, ps1] at hge; exact hge)
    simp only [hpush, List.getElem_toArray]
    exact key
  refine ⟨after q2 g.char g.style, ?_, ?_⟩
  · unfold glyphText
    simp only [String.toList_append, List.append_assoc]
    rw [e1, e2, char_text_reads q2 _ g.char rest r2 he, hspec]
  · refine ⟨⟨r2.closed, r2.fallback, r2.high, r2.skip, r2.starred, r2.start, r2.fontTable, r2.colorTable, r2.expanded, r2.uc⟩,
      ⟨t2.fonts, t2.colors, t2.deff, t2.stack, t2.header⟩, d2, u2, hpush, ?_, ?_, (by intro h; cases h), ?_,
      (by intro s hs; cases hs; rfl)⟩
    · show (if g.char == '\n' then q2.doc.size + 1 else q2.paragraphStart) ≤ (done ++ [g]).length
      rw [hdoc, ps2, ps1]
      have := inv.start
      simp only [List.size_toArray, List.length_append, List.length_cons, List.length_nil]
      split <;> omega
    · intro hn
      show (if g.char == '\n' then q2.doc.size + 1 else q2.paragraphStart) = (done ++ [g]).length
      rw [hdoc]
      simp [hn]
    · intro s hs
      cases hs
      refine ⟨c2, f2, p2, ?_⟩
      intro j hj hge
      apply hpar j hj
      have hge' : (if g.char == '\n' then q2.doc.size + 1 else q2.paragraphStart) ≤ j := hge
      rw [hdoc, ps2, ps1] at hge'
      have := inv.start
      simp only [List.size_toArray] at hge'
      split at hge' <;> omega
private def bodyText (fonts : Array String) (colors : Array (String × String)) : Option Style → Bool → List Glyph → String
  | _, _, [] => ""
  | prev, ps, g :: rest =>
    glyphText fonts colors prev ps g ++ bodyText fonts colors (some g.style) (g.char == '\n') rest

private theorem fold_body (fonts : Array String) (colors : Array (String × String)) :
    ∀ (rest : List Glyph) (out : String) (prev : Option Style) (ps : Bool),
    (rest.foldl (bodyStep fonts colors) (out, prev, ps)).1 = out ++ bodyText fonts colors prev ps rest := by
  intro rest
  induction rest with
  | nil => intro out prev ps; simp [bodyText]
  | cons g rest ih =>
    intro out prev ps
    simp only [List.foldl_cons, bodyStep, bodyText]
    rw [ih, String.append_assoc]

private def BodyOK (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) : Option Style → Bool → List Glyph → Prop
  | _, _, [] => True
  | prev, ps, g :: rest => GOK F C fonts colors prev ps g ∧ BodyOK F C fonts colors (some g.style) (g.char == '\n') rest

private theorem body_reads (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) :
    ∀ (rest done : List Glyph) (prev : Option Style) (ps : Bool) (q : Parser) (tail : List Char),
    Inv F C prev ps done q → BodyOK F C fonts colors prev ps rest → done.length + rest.length ≤ maxCharacters →
    ∃ q' prev' ps', runAll ((bodyText fonts colors prev ps rest).toList ++ tail) q = runAll tail q' ∧
      Inv F C prev' ps' (done ++ rest) q' := by
  intro rest
  induction rest with
  | nil =>
    intro done prev ps q tail inv _ _
    exact ⟨q, prev, ps, by simp [bodyText], by simpa using inv⟩
  | cons g rest ih =>
    intro done prev ps q tail inv ok hlen
    simp only [List.length_cons] at hlen
    obtain ⟨q1, e1, inv1⟩ := glyph_reads F C fonts colors prev ps done g q
      ((bodyText fonts colors (some g.style) (g.char == '\n') rest).toList ++ tail) inv ok.1 (by omega)
    obtain ⟨q', prev', ps', e2, inv2⟩ := ih (done ++ [g]) (some g.style) (g.char == '\n') q1 tail inv1 ok.2
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    refine ⟨q', prev', ps', ?_, by simpa using inv2⟩
    simp only [bodyText, String.toList_append, List.append_assoc]
    rw [e1, e2]
/-! ## The header: font names -/

private structure FReady (p : Parser) : Prop where
  closed : p.closed = false
  fallback : p.fallback = 0
  skip : p.scope.skip = true
  fontTable : p.scope.fontTable = true
  colorTable : p.scope.colorTable = false
  expanded : p.scope.expandedColorTable = false
  uc : p.scope.uc = 1
  id : p.fontId.isSome = true

private def nm (p : Parser) (name : String) (b : Bool) : Parser :=
  { p with fontName := name, scope := { p.scope with start := b } }

private theorem nm_ready (p : Parser) (h : FReady p) (name : String) (b : Bool) : FReady (nm p name b) :=
  ⟨h.closed, h.fallback, h.skip, h.fontTable, h.colorTable, h.expanded, h.uc, h.id⟩

private theorem femit (p : Parser) (h : FReady p) (hh : p.highSurrogate = none) (c : Char) (hl : p.fontName.length < 128) :
    emit p c = .ok { p with fontName := p.fontName.push c } := by
  have : ¬ (p.fontName.length ≥ 128) := by omega
  unfold emit
  simp only [h.skip, h.fontTable, h.fallback, hh, h.id, this, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Nat.lt_irrefl, Option.isSome_none, pure, Except.pure]

private theorem fcontrol_u (p : Parser) (h : FReady p) (n : Int) : control p "u" (some n) = unicode p n := by
  unfold LeanWrite.Rtf.control
  simp [h.fallback, h.skip, h.expanded, h.fontTable, number, bind, Except.bind]

private theorem feat (q : Parser) (rest : List Char) (h : FReady q) :
    runAll ('?' :: rest) { q with fallback := 1 } = runAll rest (nm q q.fontName false) := by
  refine run_step '?' rest rest _ _ (.text '?') h.closed (by simp [lexOne, pure, Except.pure]) ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases q with
  | mk scope =>
    cases scope
    simp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6 h7
    rfl

private theorem funicode_bmp (p : Parser) (h : FReady p) (hh : p.highSurrogate = none) (c : Char) (v : Int)
    (hc : c.toNat ≤ 65535) (hv : v = if c.toNat ≥ 32768 then (c.toNat : Int) - 65536 else (c.toNat : Int))
    (hl : p.fontName.length < 128) :
    unicode p v = .ok { p with fontName := p.fontName.push c, fallback := 1 } := by
  have hval := char_valid c
  have hu : (if v < 0 then v + 65536 else v).toNat = c.toNat := by
    subst hv; split <;> split <;> omega
  have r1 : (decide (v < -32768) || decide (v > 65535)) = false := by
    subst hv; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; split <;> omega
  have e0 := fallback_norm p h.fallback
  unfold unicode
  simp only [h.skip, h.fontTable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, r1, hu, bind,
    Except.bind, pure, Except.pure]
  have s1 : ¬ (c.toNat ≥ 55296 ∧ c.toNat ≤ 56319) := by omega
  have s2 : ¬ (c.toNat ≥ 56320 ∧ c.toNat ≤ 57343) := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, s1, s2, ↓reduceIte, Char.ofNat_toNat]
  rw [show ({ p with fallback := 0 } : Parser) = p from e0, femit p h hh c hl]
  simp only [h.uc]

private theorem F_sym (p : Parser) (c : Char) (rest : List Char) (h : FReady p) (hh : p.highSurrogate = none)
    (hl : p.fontName.length < 128) (hc : c = '\\' ∨ c = '{' ∨ c = '}') :
    runAll ('\\' :: c :: rest) p = runAll rest (nm p (p.fontName.push c) p.scope.start) := by
  have hl' : lexOne '\\' (c :: rest) = .ok (.symbol c, rest) := by
    rcases hc with rfl | rfl | rfl <;> simp [lexOne, isLetter, pure, Except.pure] <;> decide
  refine run_step _ _ _ p _ _ h.closed hl' ?_
  have he := femit p h hh c hl
  rcases hc with rfl | rfl | rfl <;> simp only [step, h.fallback, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte] <;>
    exact he

private theorem F_text (p : Parser) (c : Char) (rest : List Char) (h : FReady p) (hh : p.highSurrogate = none)
    (hl : p.fontName.length < 128) (h1 : 32 ≤ c.toNat) (h2 : c.toNat < 127)
    (h3 : c ≠ '\\' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ ';') :
    runAll (c :: rest) p = runAll rest (nm p (p.fontName.push c) false) := by
  have n1 : c ≠ '\r' := by intro e; subst e; simp at h1
  have n2 : c ≠ '\n' := by intro e; subst e; simp at h1
  have hl' : lexOne c rest = .ok (.text c, rest) := by
    simp [lexOne, h3.1, h3.2.1, h3.2.2.1, n1, n2, pure, Except.pure]
  refine run_step _ _ _ p _ _ h.closed hl' ?_
  have d : ¬ (c.toNat > 255) := by omega
  have hsemi : (c == ';') = false := by simp [h3.2.2.2]
  simp only [step, stepText, h.expanded, h.colorTable, h.fontTable, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
    hsemi, Bool.false_and, d, h.fallback, Nat.lt_irrefl, cp1252_ascii c h1 h2, femit p h hh c hl,
    bind, Except.bind, pure, Except.pure]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  cases p with
  | mk scope =>
    cases scope
    simp only at g1 g2 g3 g4 g5 g6 g7
    subst g1 g2 g3 g4 g5 g6 g7
    rfl

private theorem lex_uni_nat (m : Nat) (tail : List Char) (h2 : m < 32768) :
    ∃ r, (unicodeEscape m).toList ++ tail = '\\' :: r ∧
      lexOne '\\' r = .ok (.word "u" (some (m : Int)), '?' :: tail) := by
  refine ⟨'u' :: ([] ++ (Nat.toDigits 10 m ++ '?' :: tail)), ?_, ?_⟩
  · have hs : ¬ (m ≥ 32768) := by omega
    simp only [unicodeEscape, hs, ↓reduceIte, String.toList_append]
    rw [show (Int.ofNat m : Int) = (m : Int) from rfl, nat_string]
    simp
  · rw [lexOne_word _ _ (by decide), lexWord_nat 'u' [] ('?' :: tail) _ (by simp) (by simp) (by omega)
      (by intro x t e; cases e; decide)]
    rfl

private theorem F_uni (p : Parser) (c : Char) (rest : List Char) (h : FReady p) (hh : p.highSurrogate = none)
    (hl : p.fontName.length < 128) (hc : c.toNat ≤ 65535) :
    runAll ((unicodeEscape c.toNat).toList ++ rest) p = runAll rest (nm p (p.fontName.push c) false) := by
  have hq : FReady ({ p with fontName := p.fontName.push c } : Parser) :=
    ⟨h.closed, h.fallback, h.skip, h.fontTable, h.colorTable, h.expanded, h.uc, h.id⟩
  by_cases hs : c.toNat ≥ 32768
  · obtain ⟨r, e, l⟩ := lex_uni_neg c.toNat rest hs hc
    have hneg : ((c.toNat : Int) - 65536) = -((65536 - c.toNat : Nat) : Int) := by omega
    have hst : step p (.word "u" (some (-((65536 - c.toNat : Nat) : Int)))) =
        .ok { p with fontName := p.fontName.push c, fallback := 1 } := by
      simp only [step]
      rw [fcontrol_u p h, ← hneg]
      exact funicode_bmp p h hh c ((c.toNat : Int) - 65536) hc (by simp [hs]) hl
    rw [e, run_step '\\' r ('?' :: rest) p { p with fontName := p.fontName.push c, fallback := 1 } _ h.closed l hst]
    exact feat { p with fontName := p.fontName.push c } rest hq
  · obtain ⟨r, e, l⟩ := lex_uni_nat c.toNat rest (by omega)
    have hst : step p (.word "u" (some (c.toNat : Int))) =
        .ok { p with fontName := p.fontName.push c, fallback := 1 } := by
      simp only [step]
      rw [fcontrol_u p h]
      exact funicode_bmp p h hh c (c.toNat : Int) hc (by simp [hs]) hl
    rw [e, run_step '\\' r ('?' :: rest) p { p with fontName := p.fontName.push c, fallback := 1 } _ h.closed l hst]
    exact feat { p with fontName := p.fontName.push c } rest hq

private theorem funicode_high (p : Parser) (h : FReady p) (hh : p.highSurrogate = none) (hi : Nat) (h1 : 55296 ≤ hi)
    (h2 : hi ≤ 56319) :
    unicode p (-((65536 - hi : Nat) : Int)) =
      .ok { p with highSurrogate := some (hi, p.scope.style), fallback := 1 } := by
  have hu : (if (-((65536 - hi : Nat) : Int)) < 0 then (-((65536 - hi : Nat) : Int)) + 65536
      else (-((65536 - hi : Nat) : Int))).toNat = hi := by split <;> omega
  have r1 : (decide ((-((65536 - hi : Nat) : Int)) < -32768) || decide ((-((65536 - hi : Nat) : Int)) > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  unfold unicode
  simp only [h.skip, h.fontTable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, r1, hu, bind,
    Except.bind, pure, Except.pure]
  have s1 : (decide (hi ≥ 55296) && decide (hi ≤ 56319)) = true := by simp; omega
  simp only [s1, ↓reduceIte, hh, Option.isSome_none, Bool.false_eq_true, h.uc]

private theorem funicode_low (q : Parser) (h : FReady q) (hi lo : Nat) (c : Char) (hh : q.highSurrogate = some (hi, q.scope.style))
    (l1 : 56320 ≤ lo) (l2 : lo ≤ 57343) (hc : 65536 + (hi - 55296) * 1024 + lo - 56320 = c.toNat)
    (hl : q.fontName.length < 128) :
    unicode q (-((65536 - lo : Nat) : Int)) =
      .ok { q with highSurrogate := none, fontName := q.fontName.push c, fallback := 1 } := by
  have hu : (if (-((65536 - lo : Nat) : Int)) < 0 then (-((65536 - lo : Nat) : Int)) + 65536
      else (-((65536 - lo : Nat) : Int))).toNat = lo := by split <;> omega
  have r1 : (decide ((-((65536 - lo : Nat) : Int)) < -32768) || decide ((-((65536 - lo : Nat) : Int)) > 65535)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hq' : FReady ({ q with fallback := 0, highSurrogate := none } : Parser) :=
    ⟨h.closed, rfl, h.skip, h.fontTable, h.colorTable, h.expanded, h.uc, h.id⟩
  have he := femit ({ q with fallback := 0, highSurrogate := none } : Parser) hq' rfl c hl
  unfold unicode
  simp only [h.skip, h.fontTable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, r1, hu, bind,
    Except.bind, pure, Except.pure]
  have s1 : (decide (lo ≥ 55296) && decide (lo ≤ 56319)) = false := by simp; omega
  have s2 : (decide (lo ≥ 56320) && decide (lo ≤ 57343)) = true := by simp; omega
  simp only [s1, s2, ↓reduceIte, Bool.false_eq_true, hh, bne, style_beq_refl, Bool.not_true, hc, Char.ofNat_toNat]
  rw [he]
  simp only [h.uc]

private theorem F_sup (p : Parser) (c : Char) (rest : List Char) (h : FReady p) (hh : p.highSurrogate = none)
    (hl : p.fontName.length < 128) (hc : 65535 < c.toNat) :
    runAll ((unicodeEscape (0xd800 + (c.toNat - 65536) / 1024)).toList ++
      ((unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)).toList ++ rest)) p =
    runAll rest (nm p (p.fontName.push c) false) := by
  have hval := char_valid c
  have hdiv : (c.toNat - 65536) / 1024 < 1024 := by omega
  have hmod : (c.toNat - 65536) % 1024 < 1024 := Nat.mod_lt _ (by decide)
  obtain ⟨r1, e1, l1⟩ := lex_uni_neg (0xd800 + (c.toNat - 65536) / 1024)
    ((unicodeEscape (0xdc00 + (c.toNat - 65536) % 1024)).toList ++ rest) (by omega) (by omega)
  obtain ⟨r2, e2, l2⟩ := lex_uni_neg (0xdc00 + (c.toNat - 65536) % 1024) rest (by omega) (by omega)
  obtain ⟨Q, eQ⟩ : ∃ Q : Parser,
      Q = { p with highSurrogate := some (0xd800 + (c.toNat - 65536) / 1024, p.scope.style) } := ⟨_, rfl⟩
  have hQ : FReady Q := by
    rw [eQ]; exact ⟨h.closed, h.fallback, h.skip, h.fontTable, h.colorTable, h.expanded, h.uc, h.id⟩
  obtain ⟨P2, eP2⟩ : ∃ P2 : Parser, P2 = nm Q Q.fontName false := ⟨_, rfl⟩
  have hP2 : FReady P2 := by rw [eP2]; exact nm_ready Q hQ _ _
  have hh2 : P2.highSurrogate = some (0xd800 + (c.toNat - 65536) / 1024, P2.scope.style) := by rw [eP2, eQ]; rfl
  have hl2 : P2.fontName.length < 128 := by rw [eP2, eQ]; exact hl
  have st1 : step p (.word "u" (some (-((65536 - (0xd800 + (c.toNat - 65536) / 1024) : Nat) : Int)))) =
      .ok { Q with fallback := 1 } := by
    simp only [step]
    rw [fcontrol_u p h, eQ]
    exact funicode_high p h hh _ (by omega) (by omega)
  rw [e1, run_step '\\' r1 _ p { Q with fallback := 1 } _ h.closed l1 st1, feat Q _ hQ, ← eP2]
  have st2 : step P2 (.word "u" (some (-((65536 - (0xdc00 + (c.toNat - 65536) % 1024) : Nat) : Int)))) =
      .ok { P2 with highSurrogate := none, fontName := P2.fontName.push c, fallback := 1 } := by
    simp only [step]
    rw [fcontrol_u P2 hP2]
    exact funicode_low P2 hP2 _ _ c hh2 (by omega) (by omega) (by omega) hl2
  rw [e2, run_step '\\' r2 _ P2 { P2 with highSurrogate := none, fontName := P2.fontName.push c, fallback := 1 } _
    hP2.closed l2 st2]
  have hP3 : FReady ({ P2 with highSurrogate := none, fontName := P2.fontName.push c } : Parser) :=
    ⟨hP2.closed, hP2.fallback, hP2.skip, hP2.fontTable, hP2.colorTable, hP2.expanded, hP2.uc, hP2.id⟩
  refine (feat ({ P2 with highSurrogate := none, fontName := P2.fontName.push c } : Parser) rest hP3).trans ?_
  refine congrArg (runAll rest) ?_
  subst eP2 eQ
  cases p
  simp only at hh
  subst hh
  rfl

private theorem fchar_reads (p : Parser) (c : Char) (rest : List Char) (h : FReady p) (hh : p.highSurrogate = none)
    (hl : p.fontName.length < 128) (h1 : c ≠ '\n') (h2 : c ≠ '\t') :
    ∃ b, runAll ((if c == ';' then unicodeEscape 59 else escape c).toList ++ rest) p =
      runAll rest (nm p (p.fontName.push c) b) := by
  by_cases hs : c = ';'
  · subst hs
    exact ⟨false, F_uni p ';' rest h hh hl (by decide)⟩
  have hs' : (c == ';') = false := by simp [hs]
  simp only [hs', Bool.false_eq_true, ↓reduceIte]
  unfold escape
  by_cases c3 : c = '\\' ∨ c = '{' ∨ c = '}'
  · have : (c == '\\' || c == '{' || c == '}') = true := by rcases c3 with rfl | rfl | rfl <;> decide
    simp only [beq_iff_eq, h1, h2, ↓reduceIte, this]
    rw [show ("\\".push c).toList = ['\\', c] from by simp]
    exact ⟨_, F_sym p c rest h hh hl c3⟩
  have n3 : (c == '\\' || c == '{' || c == '}') = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨fun e => c3 (Or.inl e), fun e => c3 (Or.inr (Or.inl e))⟩, fun e => c3 (Or.inr (Or.inr e))⟩
  simp only [beq_iff_eq, h1, h2, ↓reduceIte, n3, Bool.false_eq_true]
  by_cases c4 : (decide (c.toNat ≥ 32) && decide (c.toNat < 127)) = true
  · simp only [c4, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
    rw [show (String.singleton c).toList = [c] from by simp]
    exact ⟨_, F_text p c rest h hh hl c4.1 c4.2
      ⟨fun e => c3 (Or.inl e), fun e => c3 (Or.inr (Or.inl e)), fun e => c3 (Or.inr (Or.inr e)), hs⟩⟩
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : c.toNat ≤ 65535
  · simp only [c5, ↓reduceIte]
    exact ⟨_, F_uni p c rest h hh hl c5⟩
  · simp only [c5, ↓reduceIte, String.toList_append, List.append_assoc]
    exact ⟨_, F_sup p c rest h hh hl (by omega)⟩

private theorem push_append (s : String) (c : Char) (l : List Char) :
    s.push c ++ String.ofList l = s ++ String.ofList (c :: l) := by
  apply String.toList_injective
  simp [String.toList_append]

private theorem fname_reads : ∀ (l : List Char) (p : Parser) (rest : List Char), FReady p → p.highSurrogate = none →
    p.fontName.length + l.length ≤ 128 → (∀ c ∈ l, c ≠ '\n' ∧ c ≠ '\t') →
    ∃ b, runAll ((String.join (l.map fun c => if c == ';' then unicodeEscape 59 else escape c)).toList ++ rest) p =
      runAll rest (nm p (p.fontName ++ String.ofList l) b) := by
  intro l
  induction l with
  | nil =>
    intro p rest _ _ _ _
    refine ⟨p.scope.start, ?_⟩
    simp only [List.map_nil, String.join_nil, String.toList_empty, List.nil_append]
    congr 1
    simp [nm]
  | cons c l ih =>
    intro p rest h hh hlen hcs
    simp only [List.length_cons] at hlen
    obtain ⟨b1, e1⟩ := fchar_reads p c
      ((String.join (l.map fun c => if c == ';' then unicodeEscape 59 else escape c)).toList ++ rest) h hh (by omega)
      (hcs c (by simp)).1 (hcs c (by simp)).2
    obtain ⟨b2, e2⟩ := ih (nm p (p.fontName.push c) b1) rest (nm_ready p h _ _) hh
      (by show (p.fontName.push c).length + l.length ≤ 128; rw [String.length_push]; omega)
      (fun x hx => hcs x (by simp [hx]))
    refine ⟨b2, ?_⟩
    simp only [List.map_cons, String.join_cons, String.toList_append, List.append_assoc]
    rw [e1, e2]
    congr 1
    show nm p ((p.fontName.push c) ++ String.ofList l) b2 = _
    rw [push_append]
/-! ## The header: the font table -/

private structure FT (p : Parser) : Prop where
  closed : p.closed = false
  fallback : p.fallback = 0
  high : p.highSurrogate = none
  skip : p.scope.skip = true
  fontTable : p.scope.fontTable = true
  colorTable : p.scope.colorTable = false
  expanded : p.scope.expandedColorTable = false
  uc : p.scope.uc = 1
  id : p.fontId = none
  name : p.fontName = ""
  stack : p.stack.isEmpty = false
  depth : p.stack.length < 128

private structure NameOK (name : String) : Prop where
  nonempty : name.isEmpty = false
  short : name.length ≤ 128
  plain : name.toList.any (fun c => decide (c.toNat < 32)) = false
  trimmed : trim name = name

private theorem fc_f (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true) (he : p.scope.expandedColorTable = false)
    (ht : p.scope.fontTable = true) (hid : p.fontId = none) (i : Nat) (hi : i ≤ 65535) :
    control p "f" (some (i : Int)) = .ok { p with fontId := some i, fontName := "" } := by
  have : (i : Int) ≤ 65535 := by omega
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hid, number, this, bind, Except.bind, pure, Except.pure]

private theorem fc_fnil (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true) (he : p.scope.expandedColorTable = false)
    (ht : p.scope.fontTable = true) (hc : p.scope.colorTable = false) :
    control p "fnil" none = .ok p := by
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hc, pure, Except.pure]

private theorem fc_fcharset (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true)
    (he : p.scope.expandedColorTable = false) (ht : p.scope.fontTable = true) (hc : p.scope.colorTable = false) :
    control p "fcharset" (some ((0 : Nat) : Int)) = .ok p := by
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hc, pure, Except.pure]

private theorem finishFont_ok (q : Parser) (i : Nat) (hid : q.fontId = some i) (ok : NameOK q.fontName)
    (hdup : q.fonts.any (fun entry => entry.1 == i) = false) (hsz : q.fonts.size < 256) :
    finishFont q = .ok { q with fonts := q.fonts.push (i, q.fontName), fontId := none, fontName := "" } := by
  have : ¬ (q.fonts.size ≥ 256) := by omega
  unfold finishFont
  simp only [hid, ok.trimmed, ok.nonempty, ok.plain, hdup, this, Bool.false_eq_true, ↓reduceIte, 
    pure, Except.pure]

private theorem entry_list (i : Nat) (name : String) (rest : List Char) :
    (fontEntry i name).toList ++ rest =
      '{' :: '\\' :: 'f' :: ([] ++ (Nat.toDigits 10 i ++ ('\\' :: 'f' :: (['n', 'i', 'l'] ++
      ('\\' :: 'f' :: (['c', 'h', 'a', 'r', 's', 'e', 't'] ++ (Nat.toDigits 10 0 ++ ' ' ::
      ((fontEscape name).toList ++ (';' :: '}' :: rest))))))))) := by
  have z : Nat.toDigits 10 0 = ['0'] := rfl
  simp [fontEntry, String.toList_append, z]

private theorem run_open (p p' : Parser) (r : List Char) (hc : p.closed = false) (hs : step p .openGroup = .ok p') :
    runAll ('{' :: r) p = runAll r p' :=
  run_step '{' r r p p' .openGroup hc (by simp [lexOne, pure, Except.pure]) hs

private theorem run_close (p p' : Parser) (r : List Char) (hc : p.closed = false) (hs : step p .closeGroup = .ok p') :
    runAll ('}' :: r) p = runAll r p' :=
  run_step '}' r r p p' .closeGroup hc (by simp [lexOne, pure, Except.pure]) hs

private theorem run_text (c : Char) (p p' : Parser) (r : List Char) (hc : p.closed = false)
    (hx : (c == '{' || c == '}' || c == '\r' || c == '\n' || c == '\\') = false)
    (hs : step p (.text c) = .ok p') : runAll (c :: r) p = runAll r p' := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  obtain ⟨⟨⟨⟨a, b⟩, c'⟩, d⟩, e⟩ := hx
  exact run_step c r r p p' (.text c) hc (by simp [lexOne, a, b, c', d, e, pure, Except.pure]) hs

/-- The state after an opening brace. -/
private def opened (p : Parser) : Parser :=
  { p with
    stack := p.scope :: p.stack
    scope := { p.scope with start := true, starred := false }
    fallback := 0 }

private theorem font_entry (p : Parser) (h : FT p) (i : Nat) (name : String) (hi : i ≤ 65535) (ok : NameOK name)
    (hdup : p.fonts.any (fun entry => entry.1 == i) = false) (hsz : p.fonts.size < 256) (rest : List Char) :
    runAll ((fontEntry i name).toList ++ rest) p = runAll rest { p with fonts := p.fonts.push (i, name) } := by
  rw [entry_list]
  -- the opening brace
  obtain ⟨P1, e1⟩ : ∃ P1 : Parser, P1 = opened p := ⟨_, rfl⟩
  have s1 : step p .openGroup = .ok P1 := by
    have : ¬ (p.stack.length ≥ 128) := by have := h.depth; omega
    simp [step, this, h.high, e1, opened, pure, Except.pure]
  rw [run_open p P1 _ h.closed s1]
  have c1 : P1.closed = false := by rw [e1]; exact h.closed
  have f1 : P1.fallback = 0 := by rw [e1]; rfl
  have k1 : P1.scope.skip = true := by rw [e1]; exact h.skip
  have x1 : P1.scope.expandedColorTable = false := by rw [e1]; exact h.expanded
  have t1 : P1.scope.fontTable = true := by rw [e1]; exact h.fontTable
  have o1 : P1.scope.colorTable = false := by rw [e1]; exact h.colorTable
  have i1 : P1.fontId = none := by rw [e1]; exact h.id
  -- \fN
  obtain ⟨P2, e2⟩ : ∃ P2 : Parser, P2 = { P1 with fontId := some i, fontName := "" } := ⟨_, rfl⟩
  rw [piece_nat P1 P2 'f' [] _ _ i c1 (by decide) (by simp) (by decide) (by omega) rfl
    (by rw [e2]; exact fc_f P1 f1 k1 x1 t1 i1 i hi)]
  have c2 : P2.closed = false := by rw [e2]; exact c1
  have f2 : P2.fallback = 0 := by rw [e2]; exact f1
  have k2 : P2.scope.skip = true := by rw [e2]; exact k1
  have x2 : P2.scope.expandedColorTable = false := by rw [e2]; exact x1
  have t2 : P2.scope.fontTable = true := by rw [e2]; exact t1
  have o2 : P2.scope.colorTable = false := by rw [e2]; exact o1
  have u2 : P2.scope.uc = 1 := by rw [e2, e1]; exact h.uc
  have h2 : P2.highSurrogate = none := by rw [e2, e1]; exact h.high
  have n2 : P2.fontName = "" := by rw [e2]
  have hF2 : FReady P2 := ⟨c2, f2, k2, t2, o2, x2, u2, by rw [e2]; rfl⟩
  -- \fnil and \fcharset0
  rw [piece_plain P2 P2 'f' ['n', 'i', 'l'] _ _ c2 (by decide) (by decide) (by decide) rfl (fc_fnil P2 f2 k2 x2 t2 o2)]
  rw [piece_nat_sp P2 P2 'f' ['c', 'h', 'a', 'r', 's', 'e', 't'] ((fontEscape name).toList ++ (';' :: '}' :: rest)) 0 c2 (by decide) (by decide) (by decide) (by decide)
    (fc_fcharset P2 f2 k2 x2 t2 o2)]
  -- the name
  have hcs : ∀ c ∈ name.toList, c ≠ '\n' ∧ c ≠ '\t' := by
    intro c hc
    have := ok.plain
    simp only [List.any_eq_false, decide_eq_true_eq] at this
    have hc32 := this c hc
    constructor <;> (intro e; subst e; exact hc32 (by decide))
  obtain ⟨b, e3⟩ := fname_reads name.toList P2 (';' :: '}' :: rest) hF2 h2
    (by rw [n2]; have := ok.short; simp only [String.length_toList] at *; simpa using this) hcs
  have hjoin : (fontEscape name).toList =
      (String.join (name.toList.map fun c => if c == ';' then unicodeEscape 59 else escape c)).toList := rfl
  rw [hjoin, e3]
  obtain ⟨P3, e4⟩ : ∃ P3 : Parser, P3 = nm P2 (P2.fontName ++ String.ofList name.toList) b := ⟨_, rfl⟩
  rw [← e4]
  have n3 : P3.fontName = name := by rw [e4]; show P2.fontName ++ String.ofList name.toList = name; rw [n2]; simp
  have c3 : P3.closed = false := by rw [e4]; exact c2
  -- the semicolon
  obtain ⟨P4, e5⟩ : ∃ P4 : Parser, P4 = { P3 with fonts := P3.fonts.push (i, P3.fontName), fontId := none, fontName := "" } :=
    ⟨_, rfl⟩
  have s4 : step P3 (.text ';') = .ok P4 := by
    have hfin := finishFont_ok P3 i (by rw [e4, e2]; rfl) (by rw [n3]; exact ok)
      (by rw [e4, e2, e1]; exact hdup) (by rw [e4, e2, e1]; exact hsz)
    have a1 : P3.scope.expandedColorTable = false := by rw [e4]; exact x2
    have a2 : P3.scope.colorTable = false := by rw [e4]; exact o2
    have a3 : P3.scope.fontTable = true := by rw [e4]; exact t2
    have a4 : P3.fallback = 0 := by rw [e4]; exact f2
    simp only [step, stepText, a1, a2, a3, a4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.and_self]
    rw [hfin, e5]
  rw [run_text ';' P3 P4 _ c3 (by decide) s4]
  -- the closing brace
  have s5 : step P4 .closeGroup = .ok { p with fonts := p.fonts.push (i, name) } := by
    have a1 : P4.highSurrogate = none := by rw [e5, e4]; exact h2
    have a2 : P4.stack = p.scope :: p.stack := by rw [e5, e4, e2, e1]; rfl
    have a3 : P4.fontId = none := by rw [e5]
    have a5 : P4.scope.expandedColorTable = false := by rw [e5, e4]; exact x2
    have a6 : P4.fonts = p.fonts.push (i, name) := by rw [e5, n3, e4, e2, e1]; rfl
    simp only [step, a1, a2, a3, a5, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Bool.false_and, pure, Except.pure]
    refine congrArg Except.ok ?_
    have b1 : P4.doc = p.doc := by rw [e5, e4, e2, e1]; rfl
    have b2 : P4.header = p.header := by rw [e5, e4, e2, e1]; rfl
    have b3 : P4.colors = p.colors := by rw [e5, e4, e2, e1]; rfl
    have b4 : P4.expandedSeen = p.expandedSeen := by rw [e5, e4, e2, e1]; rfl
    have b5 : P4.expandedIndex = p.expandedIndex := by rw [e5, e4, e2, e1]; rfl
    have b6 : P4.expandedMode = p.expandedMode := by rw [e5, e4, e2, e1]; rfl
    have b7 : P4.expandedComponents = p.expandedComponents := by rw [e5, e4, e2, e1]; rfl
    have b8 : P4.expandedName = p.expandedName := by rw [e5, e4, e2, e1]; rfl
    have b9 : P4.captureColorName = p.captureColorName := by rw [e5, e4, e2, e1]; rfl
    have b10 : P4.red = p.red ∧ P4.green = p.green ∧ P4.blue = p.blue ∧ P4.explicitColor = p.explicitColor := by
      rw [e5, e4, e2, e1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have b11 : P4.defaultFont = p.defaultFont ∧ P4.paragraphStart = p.paragraphStart ∧
        P4.paragraphStyle = p.paragraphStyle ∧ P4.fontName = "" := by
      rw [e5, e4, e2, e1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have b12 : P4.highSurrogate = p.highSurrogate := by rw [a1, h.high]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
    clear e5 e4 e2 e1 s1 s4 a2
    cases P4
    cases p
    simp only at *
    simp_all
  exact run_close P4 _ rest (by rw [e5, e4]; exact c2) s5
private theorem fold_join {α : Type} (f : α → String) : ∀ (l : List α) (out : String),
    l.foldl (fun out x => out ++ f x) out = out ++ String.join (l.map f) := by
  intro l
  induction l with
  | nil => intro out; simp
  | cons x l ih => intro out; simp only [List.foldl_cons, List.map_cons, String.join_cons]; rw [ih, String.append_assoc]

private theorem ft_fonts (p : Parser) (h : FT p) (fs : Array (Nat × String)) : FT { p with fonts := fs } :=
  ⟨h.closed, h.fallback, h.high, h.skip, h.fontTable, h.colorTable, h.expanded, h.uc, h.id, h.name, h.stack, h.depth⟩

private theorem font_table (fonts : Array String) : ∀ (m k : Nat) (p : Parser) (rest : List Char), FT p →
    (∀ e ∈ p.fonts.toList, e.1 < k) → p.fonts.size + m ≤ 256 → k + m ≤ 65536 →
    (∀ i, k ≤ i → i < k + m → NameOK fonts[i]!) →
    runAll ((String.join ((List.range' k m).map fun i => fontEntry i fonts[i]!)).toList ++ rest) p =
      runAll rest { p with fonts := p.fonts ++ ((List.range' k m).map fun i => (i, fonts[i]!)).toArray } := by
  intro m
  induction m with
  | zero =>
    intro k p rest _ _ _ _ _
    simp
  | succ m ih =>
    intro k p rest h hlt hsz hk hok
    have hdup : p.fonts.any (fun entry => entry.1 == k) = false := by
      rw [Array.any_eq_false']
      intro e he
      have := hlt e (by simpa using he)
      simp; omega
    simp only [List.range'_succ, List.map_cons, String.join_cons, String.toList_append, List.append_assoc]
    rw [font_entry p h k fonts[k]! (by omega) (hok k (Nat.le_refl _) (by omega)) hdup (by omega)]
    rw [ih (k + 1) _ rest (ft_fonts p h _)
      (by
        intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hlt e he; omega
        · simp)
      (by simp only [Array.size_push]; omega) (by omega) (fun i h1 h2 => hok i (by omega) (by omega))]
    have ea : p.fonts.push (k, fonts[k]!) ++ ((List.range' (k + 1) m).map fun i => (i, fonts[i]!)).toArray =
        p.fonts ++ ((k :: List.range' (k + 1) m).map fun i => (i, fonts[i]!)).toArray := by
      apply Array.ext'
      simp
    exact congrArg (fun a => runAll rest ({ p with fonts := a } : Parser)) ea
/-! ## The header: colours -/

private theorem hexDigit_digit : ∀ d, d < 16 → hexDigit ("0123456789abcdef".toList.toArray[d]!) = some d := by decide

private def hexColor (r g b : Nat) : String := "#" ++ hexByte r ++ hexByte g ++ hexByte b

private theorem hexColor_list (r g b : Nat) : (hexColor r g b).toList =
    ['#', "0123456789abcdef".toList.toArray[r / 16 % 16]!, "0123456789abcdef".toList.toArray[r % 16]!,
      "0123456789abcdef".toList.toArray[g / 16 % 16]!, "0123456789abcdef".toList.toArray[g % 16]!,
      "0123456789abcdef".toList.toArray[b / 16 % 16]!, "0123456789abcdef".toList.toArray[b % 16]!] := by
  simp [hexColor, hexByte, String.toList_append]

private theorem comp_one (x y : Nat) (hx : x < 16) (hy : y < 16) :
    (hexDigit ("0123456789abcdef".toList.toArray[x]!)).getD 0 * 16 +
      (hexDigit ("0123456789abcdef".toList.toArray[y]!)).getD 0 = x * 16 + y := by
  rw [hexDigit_digit x hx, hexDigit_digit y hy]; rfl

private theorem comp_hex (r g b : Nat) (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255) :
    colorComponent (hexColor r g b) 1 = r ∧ colorComponent (hexColor r g b) 3 = g ∧
      colorComponent (hexColor r g b) 5 = b := by
  have e1 : colorComponent (hexColor r g b) 1 = (hexDigit ("0123456789abcdef".toList.toArray[r / 16 % 16]!)).getD 0 * 16 +
      (hexDigit ("0123456789abcdef".toList.toArray[r % 16]!)).getD 0 := by
    unfold colorComponent; rw [hexColor_list]; rfl
  have e3 : colorComponent (hexColor r g b) 3 = (hexDigit ("0123456789abcdef".toList.toArray[g / 16 % 16]!)).getD 0 * 16 +
      (hexDigit ("0123456789abcdef".toList.toArray[g % 16]!)).getD 0 := by
    unfold colorComponent; rw [hexColor_list]; rfl
  have e5 : colorComponent (hexColor r g b) 5 = (hexDigit ("0123456789abcdef".toList.toArray[b / 16 % 16]!)).getD 0 * 16 +
      (hexDigit ("0123456789abcdef".toList.toArray[b % 16]!)).getD 0 := by
    unfold colorComponent; rw [hexColor_list]; rfl
  rw [e1, e3, e5, comp_one _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    comp_one _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    comp_one _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  omega

private theorem hex_not_auto (r g b : Nat) : (hexColor r g b == "auto") = false := by
  have : hexColor r g b ≠ "auto" := by
    intro e
    have := congrArg String.toList e
    rw [hexColor_list] at this
    simp at this
  simpa using this
private theorem trim_empty : (trim "" == "textColor") = false := by decide

private theorem piece_plain_g (p p' : Parser) (f : Char) (l tail : List Char) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63)
    (h1 : ∀ c t, tail = c :: t → isLetter c = false ∧ c ≠ '-' ∧ c.isDigit = false) (hds : dropSpace tail = tail)
    (hctl : control p (String.ofList (f :: l)) none = .ok p') :
    runAll ('\\' :: f :: (l ++ tail)) p = runAll tail p' :=
  run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_plain f l _ hl hn h1, hds])
    (by simp only [step]; exact hctl)

private theorem piece_nat_g (p p' : Parser) (f : Char) (l tail : List Char) (n : Nat) (hc : p.closed = false)
    (hf : isLetter f = true) (hl : ∀ c ∈ l, isLetter c = true) (hn : l.length ≤ 63) (hv : n < 10000000000)
    (h1 : ∀ c t, tail = c :: t → c.isDigit = false) (hds : dropSpace tail = tail)
    (hctl : control p (String.ofList (f :: l)) (some (n : Int)) = .ok p') :
    runAll ('\\' :: f :: (l ++ (Nat.toDigits 10 n ++ tail))) p = runAll tail p' :=
  run_step _ _ _ p p' _ hc
    (by rw [lexOne_word _ _ hf, lexWord_nat f l _ n hl hn hv h1, hds])
    (by simp only [step]; exact hctl)

private structure CT (p : Parser) : Prop where
  closed : p.closed = false
  fallback : p.fallback = 0
  skip : p.scope.skip = true
  colorTable : p.scope.colorTable = true
  fontTable : p.scope.fontTable = false
  expanded : p.scope.expandedColorTable = false
  red : p.red = 0
  green : p.green = 0
  blue : p.blue = 0
  explicit : p.explicitColor = false

private theorem cc_red (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true) (he : p.scope.expandedColorTable = false)
    (ht : p.scope.fontTable = false) (hc : p.scope.colorTable = true) (n : Nat) (hn : n ≤ 255) :
    control p "red" (some (n : Int)) = .ok { p with red := n, explicitColor := true } := by
  have : (n : Int) ≤ 255 := by omega
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hc, number, this, bind, Except.bind, pure, Except.pure]

private theorem cc_green (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true) (he : p.scope.expandedColorTable = false)
    (ht : p.scope.fontTable = false) (hc : p.scope.colorTable = true) (n : Nat) (hn : n ≤ 255) :
    control p "green" (some (n : Int)) = .ok { p with green := n, explicitColor := true } := by
  have : (n : Int) ≤ 255 := by omega
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hc, number, this, bind, Except.bind, pure, Except.pure]

private theorem cc_blue (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true) (he : p.scope.expandedColorTable = false)
    (ht : p.scope.fontTable = false) (hc : p.scope.colorTable = true) (n : Nat) (hn : n ≤ 255) :
    control p "blue" (some (n : Int)) = .ok { p with blue := n, explicitColor := true } := by
  have : (n : Int) ≤ 255 := by omega
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, ht, hc, number, this, bind, Except.bind, pure, Except.pure]

private theorem rgb_list (r g b : Nat) (rest : List Char) :
    ("\\red" ++ toString r ++ "\\green" ++ toString g ++ "\\blue" ++ toString b ++ ";").toList ++ rest =
      '\\' :: 'r' :: (['e', 'd'] ++ (Nat.toDigits 10 r ++ ('\\' :: 'g' :: (['r', 'e', 'e', 'n'] ++ (Nat.toDigits 10 g ++
      ('\\' :: 'b' :: (['l', 'u', 'e'] ++ (Nat.toDigits 10 b ++ ';' :: rest)))))))) := by
  simp [String.toList_append]

private theorem color_entry (p : Parser) (h : CT p) (r g b : Nat) (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255)
    (hsz : p.colors.size < 256) (rest : List Char) :
    runAll (("\\red" ++ toString r ++ "\\green" ++ toString g ++ "\\blue" ++ toString b ++ ";").toList ++ rest) p =
      runAll rest { p with colors := p.colors.push (hexColor r g b, "generic") } := by
  rw [rgb_list]
  obtain ⟨P1, e1⟩ : ∃ P1 : Parser, P1 = { p with red := r, explicitColor := true } := ⟨_, rfl⟩
  obtain ⟨P2, e2⟩ : ∃ P2 : Parser, P2 = { P1 with green := g, explicitColor := true } := ⟨_, rfl⟩
  obtain ⟨P3, e3⟩ : ∃ P3 : Parser, P3 = { P2 with blue := b, explicitColor := true } := ⟨_, rfl⟩
  rw [piece_nat p P1 'r' ['e', 'd'] _ _ r h.closed (by decide) (by decide) (by decide) (by omega) rfl
    (by rw [e1]; exact cc_red p h.fallback h.skip h.expanded h.fontTable h.colorTable r hr)]
  rw [piece_nat P1 P2 'g' ['r', 'e', 'e', 'n'] _ _ g (by rw [e1]; exact h.closed) (by decide) (by decide) (by decide)
    (by omega) rfl
    (by rw [e2]; exact cc_green P1 (by rw [e1]; exact h.fallback) (by rw [e1]; exact h.skip)
          (by rw [e1]; exact h.expanded) (by rw [e1]; exact h.fontTable) (by rw [e1]; exact h.colorTable) g hg)]
  rw [piece_nat_g P2 P3 'b' ['l', 'u', 'e'] (';' :: rest) b (by rw [e2, e1]; exact h.closed) (by decide) (by decide)
    (by decide) (by omega) (by intro c t e; cases e; decide) rfl
    (by rw [e3]; exact cc_blue P2 (by rw [e2, e1]; exact h.fallback) (by rw [e2, e1]; exact h.skip)
          (by rw [e2, e1]; exact h.expanded) (by rw [e2, e1]; exact h.fontTable) (by rw [e2, e1]; exact h.colorTable) b hb)]
  refine run_text ';' P3 _ rest (by rw [e3, e2, e1]; exact h.closed) (by decide) ?_
  have a1 : P3.scope.expandedColorTable = false := by rw [e3, e2, e1]; exact h.expanded
  have a2 : P3.scope.colorTable = true := by rw [e3, e2, e1]; exact h.colorTable
  have a3 : P3.explicitColor = true := by rw [e3]
  have a4 : ¬ (P3.colors.size ≥ 256) := by rw [e3, e2, e1]; show ¬ (p.colors.size ≥ 256); omega
  have a5 : P3.red = r ∧ P3.green = g ∧ P3.blue = b := by rw [e3, e2, e1]; exact ⟨rfl, rfl, rfl⟩
  have hna : ("#" ++ hexByte r ++ hexByte g ++ hexByte b == "auto") = false := hex_not_auto r g b
  simp only [step, stepText, a1, a2, a3, a4, a5.1, a5.2.1, a5.2.2, hna, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, pure, Except.pure]
  refine congrArg Except.ok ?_
  subst e3 e2 e1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h
  cases p
  simp only at g7 g8 g9 g10
  subst g7 g8 g9 g10
  rfl
private def ColorOK (c : String × String) : Prop :=
  ∃ r g b : Nat, r ≤ 255 ∧ g ≤ 255 ∧ b ≤ 255 ∧ c.1 = hexColor r g b ∧ (c.2 = "srgb" ∨ c.2 = "generic")

private theorem ct_colors (p : Parser) (h : CT p) (cs : Array (String × String)) : CT { p with colors := cs } :=
  ⟨h.closed, h.fallback, h.skip, h.colorTable, h.fontTable, h.expanded, h.red, h.green, h.blue, h.explicit⟩

private theorem color_table : ∀ (cl : List (String × String)) (p : Parser) (rest : List Char), CT p →
    p.colors.size + cl.length ≤ 256 → (∀ c ∈ cl, ColorOK c) →
    runAll ((String.join (cl.map colorEntry)).toList ++ rest) p =
      runAll rest { p with colors := p.colors ++ (cl.map fun c => (c.1, "generic")).toArray } := by
  intro cl
  induction cl with
  | nil => intro p rest _ _ _; simp
  | cons c cl ih =>
    intro p rest h hsz hok
    obtain ⟨r, g, b, hr, hg, hb, hc, _⟩ := hok c (by simp)
    obtain ⟨k1, k3, k5⟩ := comp_hex r g b hr hg hb
    have he : colorEntry c = "\\red" ++ toString r ++ "\\green" ++ toString g ++ "\\blue" ++ toString b ++ ";" := by
      unfold colorEntry; rw [hc, k1, k3, k5]
    simp only [List.length_cons] at hsz
    simp only [List.map_cons, String.join_cons, String.toList_append, List.append_assoc]
    rw [he, color_entry p h r g b hr hg hb (by omega)]
    rw [ih _ rest (ct_colors p h _) (by simp only [Array.size_push]; omega) (fun x hx => hok x (by simp [hx]))]
    have ea : p.colors.push (hexColor r g b, "generic") ++ (cl.map fun c => (c.1, "generic")).toArray =
        p.colors ++ ((c :: cl).map fun c => (c.1, "generic")).toArray := by
      apply Array.ext'
      simp [hc]
    exact congrArg (fun a => runAll rest ({ p with colors := a } : Parser)) ea
/-! ## The header: the expanded colour table -/

private structure ET (p : Parser) : Prop where
  closed : p.closed = false
  fallback : p.fallback = 0
  skip : p.scope.skip = true
  expanded : p.scope.expandedColorTable = true
  mode : p.expandedMode = ""
  comps : p.expandedComponents = #[]
  name : p.expandedName = ""
  capture : p.captureColorName = false

private theorem ec_mode (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true)
    (he : p.scope.expandedColorTable = true) (hm : p.expandedMode = "") (gen : Bool) :
    control p (String.ofList ('c' :: (if gen then ['s', 'g', 'e', 'n', 'e', 'r', 'i', 'c', 'r', 'g', 'b'] else ['s', 's', 'r', 'g', 'b'])))
      none = .ok { p with expandedMode := if gen then "csgenericrgb" else "cssrgb" } := by
  unfold LeanWrite.Rtf.control
  cases gen <;> simp [hf, hs, he, hm, pure, Except.pure] <;> rfl

private theorem ec_c (p : Parser) (hf : p.fallback = 0) (hs : p.scope.skip = true)
    (he : p.scope.expandedColorTable = true) (hm : p.expandedMode.isEmpty = false) (n : Nat) (hn : n ≤ 100000)
    (hsz : p.expandedComponents.size < 3) :
    control p "c" (some (n : Int)) = .ok { p with expandedComponents := p.expandedComponents.push n } := by
  have : (n : Int) ≤ 100000 := by omega
  unfold LeanWrite.Rtf.control
  simp [hf, hs, he, hm, number, this, hsz, bind, Except.bind, pure, Except.pure]

private def scale (r : Nat) : Nat := (r * 100000 + 127) / 255

private theorem exp_list (gen : Bool) (a b c : Nat) (rest : List Char) :
    ((if gen then "\\csgenericrgb" else "\\cssrgb") ++ "\\c" ++ toString a ++ "\\c" ++ toString b ++ "\\c" ++
        toString c ++ ";").toList ++ rest =
      '\\' :: 'c' :: ((if gen then ['s', 'g', 'e', 'n', 'e', 'r', 'i', 'c', 'r', 'g', 'b'] else ['s', 's', 'r', 'g', 'b']) ++
      ('\\' :: 'c' :: ([] ++ (Nat.toDigits 10 a ++ ('\\' :: 'c' :: ([] ++ (Nat.toDigits 10 b ++
      ('\\' :: 'c' :: ([] ++ (Nat.toDigits 10 c ++ ';' :: rest)))))))))) := by
  cases gen <;> simp [String.toList_append]

set_option maxRecDepth 100000 in
private theorem scale_back (r : Nat) (hr : r ≤ 255) : (scale r * 255 + 50000) / 100000 = r := by
  have h := hr
  unfold scale; omega

/-- The state after one entry of the expanded colour table. -/
private def finished (q : Parser) (k : Nat) (entry : String × String) : Parser :=
  { q with
    colors := q.colors.set! k entry
    expandedIndex := k + 1
    expandedMode := ""
    expandedComponents := #[]
    expandedName := ""
    captureColorName := false }

private theorem finish_exp (q : Parser) (k r g b : Nat) (gen : Bool) (hk : q.expandedIndex = k) (hlt : k < q.colors.size)
    (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255)
    (hm : q.expandedMode = if gen then "csgenericrgb" else "cssrgb")
    (hc : q.expandedComponents = #[scale r, scale g, scale b]) (hn : q.expandedName = "") :
    finishExpandedColor q = .ok (finished q k (hexColor r g b, if gen then "generic" else "srgb")) := by
  have b1 := scale_back r hr
  have b2 := scale_back g hg
  have b3 := scale_back b hb
  unfold finishExpandedColor
  cases gen <;>
    simp [hk, hlt, hm, hc, hn, b1, b2, b3, trim_empty, hexColor, finished, pure, Except.pure] <;> rfl

private theorem exp_entry (p : Parser) (h : ET p) (r g b : Nat) (gen : Bool) (k : Nat) (hk : p.expandedIndex = k)
    (hlt : k < p.colors.size) (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255) (rest : List Char) :
    runAll (((if gen then "\\csgenericrgb" else "\\cssrgb") ++ "\\c" ++ toString (scale r) ++ "\\c" ++
        toString (scale g) ++ "\\c" ++ toString (scale b) ++ ";").toList ++ rest) p =
      runAll rest (finished p k (hexColor r g b, if gen then "generic" else "srgb")) := by
  have sr : scale r ≤ 100000 := by unfold scale; omega
  have sg : scale g ≤ 100000 := by unfold scale; omega
  have sb : scale b ≤ 100000 := by unfold scale; omega
  rw [exp_list]
  obtain ⟨P1, e1⟩ : ∃ P1 : Parser, P1 = { p with expandedMode := if gen then "csgenericrgb" else "cssrgb" } := ⟨_, rfl⟩
  obtain ⟨P2, e2⟩ : ∃ P2 : Parser, P2 = { P1 with expandedComponents := P1.expandedComponents.push (scale r) } := ⟨_, rfl⟩
  obtain ⟨P3, e3⟩ : ∃ P3 : Parser, P3 = { P2 with expandedComponents := P2.expandedComponents.push (scale g) } := ⟨_, rfl⟩
  obtain ⟨P4, e4⟩ : ∃ P4 : Parser, P4 = { P3 with expandedComponents := P3.expandedComponents.push (scale b) } := ⟨_, rfl⟩
  have m1 : P1.expandedMode.isEmpty = false := by rw [e1]; cases gen <;> simp
  have z1 : P1.expandedComponents = #[] := by rw [e1]; exact h.comps
  have z2 : P2.expandedComponents = #[scale r] := by rw [e2, z1]; rfl
  have z3 : P3.expandedComponents = #[scale r, scale g] := by rw [e3, z2]; rfl
  have z4 : P4.expandedComponents = #[scale r, scale g, scale b] := by rw [e4, z3]; rfl
  have hl : ∀ c ∈ (if gen then ['s', 'g', 'e', 'n', 'e', 'r', 'i', 'c', 'r', 'g', 'b'] else ['s', 's', 'r', 'g', 'b']),
      isLetter c = true := by cases gen <;> decide
  have hn : (if gen then ['s', 'g', 'e', 'n', 'e', 'r', 'i', 'c', 'r', 'g', 'b'] else ['s', 's', 'r', 'g', 'b']).length ≤ 63 := by
    cases gen <;> decide
  rw [piece_plain p P1 'c' _ _ _ h.closed (by decide) hl hn rfl
    (by rw [e1]; exact ec_mode p h.fallback h.skip h.expanded h.mode gen)]
  rw [piece_nat P1 P2 'c' [] _ _ (scale r) (by rw [e1]; exact h.closed) (by decide) (by simp) (by decide) (by omega) rfl
    (by rw [e2]; exact ec_c P1 (by rw [e1]; exact h.fallback) (by rw [e1]; exact h.skip) (by rw [e1]; exact h.expanded)
          m1 _ sr (by rw [z1]; simp))]
  rw [piece_nat P2 P3 'c' [] _ _ (scale g) (by rw [e2, e1]; exact h.closed) (by decide) (by simp) (by decide) (by omega) rfl
    (by rw [e3]; exact ec_c P2 (by rw [e2, e1]; exact h.fallback) (by rw [e2, e1]; exact h.skip)
          (by rw [e2, e1]; exact h.expanded) (by rw [e2]; exact m1) _ sg (by rw [z2]; simp))]
  rw [piece_nat_g P3 P4 'c' [] (';' :: rest) (scale b) (by rw [e3, e2, e1]; exact h.closed) (by decide) (by simp)
    (by decide) (by omega) (by intro c t e; cases e; decide) rfl
    (by rw [e4]; exact ec_c P3 (by rw [e3, e2, e1]; exact h.fallback) (by rw [e3, e2, e1]; exact h.skip)
          (by rw [e3, e2, e1]; exact h.expanded) (by rw [e3, e2]; exact m1) _ sb (by rw [z3]; simp))]
  refine run_text ';' P4 _ rest (by rw [e4, e3, e2, e1]; exact h.closed) (by decide) ?_
  have a1 : P4.scope.expandedColorTable = true := by rw [e4, e3, e2, e1]; exact h.expanded
  have hfin := finish_exp P4 k r g b gen (by rw [e4, e3, e2, e1]; exact hk) (by rw [e4, e3, e2, e1]; exact hlt)
    hr hg hb (by rw [e4, e3, e2, e1]) z4 (by rw [e4, e3, e2, e1]; exact h.name)
  simp only [step, stepText, a1, ↓reduceIte, beq_self_eq_true]
  rw [hfin]
  refine congrArg Except.ok ?_
  subst e4 e3 e2 e1
  rfl

/-- Overwrite the colours from position `k` on with `cl`, in order. -/
private def setMany : Array (String × String) → Nat → List (String × String) → Array (String × String)
  | cs, _, [] => cs
  | cs, k, c :: cl => setMany (cs.set! k c) (k + 1) cl

private theorem setMany_size : ∀ (cl : List (String × String)) (cs : Array (String × String)) (k : Nat),
    (setMany cs k cl).size = cs.size := by
  intro cl
  induction cl with
  | nil => intro cs k; rfl
  | cons c cl ih => intro cs k; simp [setMany, ih]

private theorem et_finished (p : Parser) (h : ET p) (k : Nat) (e : String × String) : ET (finished p k e) :=
  ⟨h.closed, h.fallback, h.skip, h.expanded, rfl, rfl, rfl, rfl⟩

private theorem finished_norm (p : Parser) (h : ET p) (k : Nat) (c : String × String) (cs : Array (String × String))
    (j : Nat) :
    ({ finished p k c with colors := cs, expandedIndex := j } : Parser) = { p with colors := cs, expandedIndex := j } := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  cases p
  simp only at g5 g6 g7 g8
  subst g5 g6 g7 g8
  rfl

private theorem exp_table : ∀ (cl : List (String × String)) (k : Nat) (p : Parser) (rest : List Char), ET p →
    p.expandedIndex = k → k + cl.length ≤ p.colors.size → (∀ c ∈ cl, ColorOK c) →
    runAll ((String.join (cl.map expandedEntry)).toList ++ rest) p =
      runAll rest { p with colors := setMany p.colors k cl, expandedIndex := k + cl.length } := by
  intro cl
  induction cl with
  | nil =>
    intro k p rest _ hk _ _
    subst hk
    simp [setMany]
  | cons c cl ih =>
    intro k p rest h hk hsz hok
    obtain ⟨r, g, b, hr, hg, hb, hc, hsp⟩ := hok c (by simp)
    obtain ⟨k1, k3, k5⟩ := comp_hex r g b hr hg hb
    have he : expandedEntry c = (if (c.2 == "generic") then "\\csgenericrgb" else "\\cssrgb") ++ "\\c" ++
        toString (scale r) ++ "\\c" ++ toString (scale g) ++ "\\c" ++ toString (scale b) ++ ";" := by
      unfold expandedEntry scale; rw [hc, k1, k3, k5]
    have hentry : (hexColor r g b, if (c.2 == "generic") then "generic" else "srgb") = c := by
      rcases hsp with e | e
      · apply Prod.ext <;> simp [hc, e]
      · apply Prod.ext <;> simp [hc, e]
    simp only [List.length_cons] at hsz
    simp only [List.map_cons, String.join_cons, String.toList_append, List.append_assoc]
    rw [he, exp_entry p h r g b (c.2 == "generic") k hk (by omega) hr hg hb, hentry]
    rw [ih (k + 1) (finished p k c) rest (et_finished p h k c) rfl
      (by show k + 1 + cl.length ≤ (p.colors.set! k c).size; simp; omega) (fun x hx => hok x (by simp [hx]))]
    rw [finished_norm p h]
    have e1 : setMany (finished p k c).colors (k + 1) cl = setMany p.colors k (c :: cl) := rfl
    have e2 : k + 1 + cl.length = k + (c :: cl).length := by simp only [List.length_cons]; omega
    rw [e1, e2]

/-! ## The header as a whole -/

/-- The reader's state after `{\rtf1\ansi\ansicpg1252\deff0\uc1`. -/
private def H1 : Parser := { stack := [{}], scope := { start := false }, header := true }

/-- Inside the font table. -/
private def H2 : Parser :=
  { stack := [{ start := false }, {}], scope := { start := false, skip := true, fontTable := true }, header := true }

/-- After the font table. -/
private def H3 (F : Array (Nat × String)) : Parser := { H1 with fonts := F }

/-- Inside the colour table, after its first semicolon. -/
private def H5 (F : Array (Nat × String)) : Parser :=
  { stack := [{ start := false }, {}], scope := { start := false, skip := true, colorTable := true }, header := true,
    fonts := F, colors := #[("auto", "srgb")] }

/-- After the colour table. -/
private def H6 (F : Array (Nat × String)) (C : Array (String × String)) : Parser := { H1 with fonts := F, colors := C }

/-- Inside the expanded colour table, after its first semicolon. -/
private def H8 (F : Array (Nat × String)) (C : Array (String × String)) : Parser :=
  { stack := [{ start := false }, {}],
    scope := { start := false, starred := true, skip := true, expandedColorTable := true }, header := true,
    fonts := F, colors := C, expandedSeen := true, expandedIndex := 1 }

/-- After the whole header. -/
private def H9 (F : Array (Nat × String)) (C : Array (String × String)) (n : Nat) : Parser :=
  { H1 with fonts := F, colors := C, expandedSeen := true, expandedIndex := n }

private theorem head1 (tail t : List Char) (ht : tail = '{' :: t) :
    runAll ('{' :: '\\' :: 'r' :: (['t', 'f'] ++ (Nat.toDigits 10 1 ++ ('\\' :: 'a' :: (['n', 's', 'i'] ++
      ('\\' :: 'a' :: (['n', 's', 'i', 'c', 'p', 'g'] ++ (Nat.toDigits 10 1252 ++ ('\\' :: 'd' :: (['e', 'f', 'f'] ++
      (Nat.toDigits 10 0 ++ ('\\' :: 'u' :: (['c'] ++ (Nat.toDigits 10 1 ++ tail)))))))))))))) {} = runAll tail H1 := by
  subst ht
  rw [run_open {} (opened {}) _ rfl rfl]
  rw [piece_nat (opened {}) H1 'r' ['t', 'f'] _ _ 1 rfl (by decide) (by decide) (by decide) (by decide) rfl rfl]
  rw [piece_plain H1 H1 'a' ['n', 's', 'i'] _ _ rfl (by decide) (by decide) (by decide) rfl rfl]
  rw [piece_nat H1 H1 'a' ['n', 's', 'i', 'c', 'p', 'g'] _ _ 1252 rfl (by decide) (by decide) (by decide) (by decide) rfl rfl]
  rw [piece_nat H1 H1 'd' ['e', 'f', 'f'] _ _ 0 rfl (by decide) (by decide) (by decide) (by decide) rfl rfl]
  rw [piece_nat_g H1 H1 'u' ['c'] ('{' :: t) 1 rfl (by decide) (by decide) (by decide) (by decide)
    (by intro c t e; cases e; decide) rfl rfl]
private theorem set_self' {α : Type} (xs : Array α) (i : Nat) (a : α) (ha : ∀ h : i < xs.size, a = xs[i]) :
    xs.set! i a = xs := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i e; subst e; exact ha h2
    · rfl

private theorem run_star (p p' : Parser) (r : List Char) (hc : p.closed = false) (hs : step p (.symbol '*') = .ok p') :
    runAll ('\\' :: '*' :: r) p = runAll r p' :=
  run_step '\\' ('*' :: r) r p p' (.symbol '*') hc (by simp [lexOne, isLetter, pure, Except.pure]) hs

private theorem head2 (tail : List Char) (hb : ∃ t, tail = '{' :: t ∨ tail = '}' :: t) :
    runAll ('{' :: '\\' :: 'f' :: (['o', 'n', 't', 't', 'b', 'l'] ++ tail)) H1 = runAll tail H2 := by
  have hk : (∀ c t, tail = c :: t → isLetter c = false ∧ c ≠ '-' ∧ c.isDigit = false) ∧ dropSpace tail = tail := by
    obtain ⟨t, e | e⟩ := hb <;> subst e <;> exact ⟨by intro c t' h; cases h; decide, rfl⟩
  rw [run_open H1 (opened H1) _ rfl rfl]
  exact piece_plain_g (opened H1) H2 'f' ['o', 'n', 't', 't', 'b', 'l'] tail rfl (by decide) (by decide) (by decide)
    hk.1 hk.2 rfl

private theorem close2 (F : Array (Nat × String)) (tail : List Char) :
    runAll ('}' :: tail) { H2 with fonts := F } = runAll tail (H3 F) :=
  run_close _ _ tail rfl rfl

private theorem head3 (F : Array (Nat × String)) (tail : List Char) :
    runAll ('{' :: '\\' :: 'c' :: (['o', 'l', 'o', 'r', 't', 'b', 'l'] ++ (';' :: tail))) (H3 F) = runAll tail (H5 F) := by
  rw [run_open (H3 F) (opened (H3 F)) _ rfl rfl]
  rw [piece_plain_g (opened (H3 F)) { H5 F with colors := #[] } 'c' ['o', 'l', 'o', 'r', 't', 'b', 'l'] (';' :: tail) rfl
    (by decide) (by decide) (by decide) (by intro c t h; cases h; decide) rfl rfl]
  exact run_text ';' _ _ tail rfl (by decide) rfl

private theorem close3 (F : Array (Nat × String)) (C : Array (String × String)) (tail : List Char) :
    runAll ('}' :: tail) { H5 F with colors := C } = runAll tail (H6 F C) :=
  run_close _ _ tail rfl rfl

private theorem head4 (F : Array (Nat × String)) (C : Array (String × String)) (hne : 0 < C.size) (tail : List Char) :
    runAll ('{' :: '\\' :: '*' :: '\\' :: 'e' ::
      (['x', 'p', 'a', 'n', 'd', 'e', 'd', 'c', 'o', 'l', 'o', 'r', 't', 'b', 'l'] ++ (';' :: tail))) (H6 F C) =
      runAll tail (H8 F C) := by
  have hemp : C.isEmpty = false := by
    cases h : C.isEmpty with
    | false => rfl
    | true => have := Array.isEmpty_iff.mp h; subst this; simp at hne
  rw [run_open (H6 F C) (opened (H6 F C)) _ rfl rfl]
  rw [run_star (opened (H6 F C)) { opened (H6 F C) with scope := { (opened (H6 F C)).scope with starred := true } }
    _ rfl rfl]
  rw [piece_plain_g _ { H8 F C with expandedIndex := 0 } 'e'
    ['x', 'p', 'a', 'n', 'd', 'e', 'd', 'c', 'o', 'l', 'o', 'r', 't', 'b', 'l'] (';' :: tail) rfl
    (by decide) (by decide) (by decide) (by intro c t h; cases h; decide) rfl
    (by
      unfold LeanWrite.Rtf.control
      simp [opened, H6, H1, H8, hemp, pure, Except.pure])]
  refine run_text ';' _ _ tail rfl (by decide) ?_
  have hset : C.set! 0 C[0]! = C := set_self' C 0 _ (fun h => by simp [getElem!_pos C 0 h])
  simp [step, stepText, finishExpandedColor, H8, hne, trim_empty, pure, Except.pure]
  rw [getElem!_pos C 0 hne] at hset
  simpa using hset

private theorem close4 (F : Array (Nat × String)) (C : Array (String × String)) (n : Nat) (hn : n = C.size)
    (tail : List Char) :
    runAll ('}' :: tail) { H8 F C with expandedIndex := n } = runAll tail (H9 F C n) := by
  refine run_close _ _ tail rfl ?_
  subst hn
  simp [step, H8, H9, H1, pure, Except.pure]
private theorem setMany_fill : ∀ (cl pre ys : List (String × String)), ys.length = cl.length →
    setMany (pre ++ ys).toArray pre.length cl = (pre ++ cl).toArray := by
  intro cl
  induction cl with
  | nil =>
    intro pre ys h
    have : ys = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this
    simp [setMany]
  | cons c cl ih =>
    intro pre ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have e : (pre ++ y :: ys).toArray.set! pre.length c = ((pre ++ [c]) ++ ys).toArray := by
        simp
      simp only [setMany]
      rw [e]
      have := ih (pre ++ [c]) ys (by simpa using h)
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
        List.nil_append] at this ⊢
      exact this

private theorem header_list (fonts : Array String) (colors : Array (String × String)) (cl : List (String × String))
    (hcol : colors.toList = ("auto", "srgb") :: cl) (rest : List Char) :
    (header fonts colors).toList ++ rest =
      '{' :: '\\' :: 'r' :: (['t', 'f'] ++ (Nat.toDigits 10 1 ++ ('\\' :: 'a' :: (['n', 's', 'i'] ++
      ('\\' :: 'a' :: (['n', 's', 'i', 'c', 'p', 'g'] ++ (Nat.toDigits 10 1252 ++ ('\\' :: 'd' :: (['e', 'f', 'f'] ++
      (Nat.toDigits 10 0 ++ ('\\' :: 'u' :: (['c'] ++ (Nat.toDigits 10 1 ++
      ('{' :: '\\' :: 'f' :: (['o', 'n', 't', 't', 'b', 'l'] ++
      ((String.join ((List.range' 0 fonts.size).map fun i => fontEntry i fonts[i]!)).toList ++
      ('}' :: ('{' :: '\\' :: 'c' :: (['o', 'l', 'o', 'r', 't', 'b', 'l'] ++ (';' ::
      ((String.join (cl.map colorEntry)).toList ++
      ('}' :: ('{' :: '\\' :: '*' :: '\\' :: 'e' ::
      (['x', 'p', 'a', 'n', 'd', 'e', 'd', 'c', 'o', 'l', 'o', 'r', 't', 'b', 'l'] ++ (';' ::
      ((String.join (cl.map expandedEntry)).toList ++ ('}' :: rest))))))))))))))))))))))))))) := by
  have hsize : colors.size = cl.length + 1 := by
    have := congrArg List.length hcol
    simpa using this
  have hx : colors.extract 1 colors.size = cl.toArray := by
    apply Array.ext'
    simp [hcol, hsize]
  have d1 : Nat.toDigits 10 1 = ['1'] := rfl
  have d0 : Nat.toDigits 10 0 = ['0'] := rfl
  have d1252 : Nat.toDigits 10 1252 = ['1', '2', '5', '2'] := by decide
  unfold header
  simp only [hx, List.foldl_toArray, fold_join, List.range_eq_range', getD_bang]
  simp [String.toList_append, d1, d0, d1252]
private theorem join_brace (l : List Nat) (f : Nat → String) (X : List Char) :
    ∃ t, (String.join (l.map fun i => fontEntry i (f i))).toList ++ '}' :: X = '{' :: t ∨
      (String.join (l.map fun i => fontEntry i (f i))).toList ++ '}' :: X = '}' :: t := by
  cases l with
  | nil => exact ⟨X, Or.inr (by simp)⟩
  | cons i l => exact ⟨_, Or.inl (by simp [String.join_cons, fontEntry, String.toList_append]; rfl)⟩

private def fontRows (fonts : Array String) : Array (Nat × String) :=
  ((List.range' 0 fonts.size).map fun i => (i, fonts[i]!)).toArray

private theorem header_reads (fonts : Array String) (colors : Array (String × String)) (cl : List (String × String))
    (hcol : colors.toList = ("auto", "srgb") :: cl) (hf : fonts.size ≤ 256)
    (hn : ∀ i, i < fonts.size → NameOK fonts[i]!) (hc : colors.size ≤ 256) (hok : ∀ c ∈ cl, ColorOK c)
    (rest : List Char) :
    runAll ((header fonts colors).toList ++ rest) {} = runAll rest (H9 (fontRows fonts) colors colors.size) := by
  have hsize : colors.size = cl.length + 1 := by
    have := congrArg List.length hcol
    simpa using this
  rw [header_list fonts colors cl hcol rest, head1 _ _ rfl]
  refine (head2 _ (join_brace _ (fun i => fonts[i]!) _)).trans ?_
  refine (font_table fonts fonts.size 0 H2 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
    (by intro e he; simp [H2] at he) (by show 0 + fonts.size ≤ 256; omega) (by omega)
    (fun i _ h2 => hn i (by omega))).trans ?_
  refine (close2 _ _).trans ?_
  refine (head3 _ _).trans ?_
  refine (color_table cl (H5 _) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by show 1 + cl.length ≤ 256; omega) hok).trans ?_
  refine (close3 _ _ _).trans ?_
  refine (head4 _ _ (by show 0 < (#[("auto", "srgb")] ++ (cl.map fun c => (c.1, "generic")).toArray).size; simp) _).trans ?_
  refine (exp_table cl 1 (H8 _ _) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    (by show 1 + cl.length ≤ (#[("auto", "srgb")] ++ (cl.map fun c => (c.1, "generic")).toArray).size; simp; omega)
    hok).trans ?_
  have hC : setMany (#[("auto", "srgb")] ++ (cl.map fun c => (c.1, "generic")).toArray) 1 cl = colors := by
    have := setMany_fill cl [("auto", "srgb")] (cl.map fun c => (c.1, "generic")) (by simp)
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at this
    rw [show (#[("auto", "srgb")] ++ (cl.map fun c => (c.1, "generic")).toArray) =
      ([("auto", "srgb")] ++ cl.map fun c => (c.1, "generic")).toArray from by simp, this]
    apply Array.ext'
    simp [hcol]
  have hF : (#[] : Array (Nat × String)) ++ ((List.range' 0 fonts.size).map fun i => (i, fonts[i]!)).toArray =
      fontRows fonts := by simp [fontRows]
  have key := close4 (fontRows fonts) colors (1 + cl.length) (by omega) rest
  rw [show H9 (fontRows fonts) colors colors.size = H9 (fontRows fonts) colors (1 + cl.length) from by
    rw [hsize, Nat.add_comm]]
  rw [← key]
  refine congrArg (runAll ('}' :: rest)) ?_
  show ({ H8 (H2.fonts ++ ((List.range' 0 fonts.size).map fun i => (i, fonts[i]!)).toArray)
      (setMany (#[("auto", "srgb")] ++ (cl.map fun c => (c.1, "generic")).toArray) 1 cl) with
      expandedIndex := 1 + cl.length } : Parser) = _
  rw [hC, show H2.fonts = (#[] : Array (Nat × String)) from rfl, hF]
/-! ## Looking fonts and colours up in the tables -/

private theorem H9_inv (fonts : Array String) (colors : Array (String × String)) (n : Nat) :
    Inv (fontRows fonts) colors none true [] (H9 (fontRows fonts) colors n) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, Nat.le_refl _,
    fun _ => rfl, fun _ => rfl, (by intro s hs; cases hs), (by intro s hs; cases hs)⟩

private theorem find_rows (f : Nat → String) : ∀ (n s i : Nat), s ≤ i → i < s + n →
    ((List.range' s n).map fun j => (j, f j)).find? (fun e => e.1 == i) = some (i, f i) := by
  intro n
  induction n with
  | zero => intro s i h1 h2; omega
  | succ n ih =>
    intro s i h1 h2
    simp only [List.range'_succ, List.map_cons, List.find?_cons]
    by_cases e : s = i
    · subst e; simp
    · have : (s == i) = false := by simp [e]
      simp only [this]
      exact ih (s + 1) i (by omega) (by omega)

private theorem font_lookup (fonts : Array String) (q : Parser) (i : Nat) (hF : q.fonts = fontRows fonts)
    (hi : q.scope.fontIndex = some i) (hlt : i < fonts.size) : fontName q = .ok fonts[i]! := by
  have hne : q.fonts.isEmpty = false := by
    rw [hF]; unfold fontRows
    cases hs : fonts.size with
    | zero => omega
    | succ n => simp [List.range'_succ]
  have hfind : q.fonts.find? (fun entry => entry.1 == i) = some (i, fonts[i]!) := by
    rw [hF]; unfold fontRows
    rw [List.find?_toArray]
    exact find_rows (fun j => fonts[j]!) fonts.size 0 i (Nat.zero_le _) (by omega)
  unfold fontName
  simp [hi, hne, hfind, pure, Except.pure]

private theorem list_findIdx {α : Type} [BEq α] [LawfulBEq α] (x : α) : ∀ (l : List α), x ∈ l →
    ∃ i, l.findIdx? (· == x) = some i ∧ ∃ h : i < l.length, l[i] = x := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    by_cases e : a = x
    · subst e; exact ⟨0, by simp [List.findIdx?_cons], by simp, rfl⟩
    · have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨i, h1, h2, h3⟩ := ih hx
      refine ⟨i + 1, ?_, by simp only [List.length_cons]; omega, by simpa using h3⟩
      have : (a == x) = false := by simp [e]
      simp [List.findIdx?_cons, this, h1]

private theorem array_findIdx {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] (x : α) (xs : Array α) (h : x ∈ xs.toList) :
    (xs.findIdx? (· == x)).getD 0 < xs.size ∧ xs[(xs.findIdx? (· == x)).getD 0]! = x := by
  obtain ⟨i, h1, h2, h3⟩ := list_findIdx x xs.toList h
  have e : xs.findIdx? (· == x) = some i := by
    rw [← h1]
    cases xs
    simp only [List.findIdx?_toArray]
  have hlt : i < xs.size := by simpa using h2
  rw [e]
  refine ⟨hlt, ?_⟩
  simp only [Option.getD_some]
  rw [getElem!_pos xs i hlt]
  simpa using h3
/-! ## What the tables contain -/

private def tableStep (t : Array String × Array (String × String)) (g : Glyph) : Array String × Array (String × String) :=
  (if t.1.contains g.style.font then t.1 else t.1.push g.style.font,
   if t.2.contains (g.style.color, g.style.colorSpace) then t.2 else t.2.push (g.style.color, g.style.colorSpace))

private theorem tables_eq (doc : Document) :
    tables doc = doc.toList.foldl tableStep (#["Helvetica"], #[("auto", "srgb")]) := by
  unfold tables
  rw [← Array.foldl_toList]
  rfl

private theorem fold_tables : ∀ (l : List Glyph) (t : Array String × Array (String × String)),
    (∀ x ∈ t.1.toList, x ∈ (l.foldl tableStep t).1.toList) ∧
    (∀ g ∈ l, g.style.font ∈ (l.foldl tableStep t).1.toList ∧
      (g.style.color, g.style.colorSpace) ∈ (l.foldl tableStep t).2.toList) ∧
    (∀ x ∈ (l.foldl tableStep t).1.toList, x ∈ t.1.toList ∨ ∃ g ∈ l, g.style.font = x) ∧
    (∃ ext, (l.foldl tableStep t).2.toList = t.2.toList ++ ext ∧
      ∀ c ∈ ext, c ∉ t.2.toList ∧ ∃ g ∈ l, (g.style.color, g.style.colorSpace) = c) := by
  intro l
  induction l with
  | nil =>
    intro t
    exact ⟨fun x h => h, fun g h => (by cases h), fun x h => Or.inl h, [], (by simp), fun c h => (by cases h)⟩
  | cons g l ih =>
    intro t
    obtain ⟨a1, a2, a3, ext, a4, a5⟩ := ih (tableStep t g)
    have m1 : ∀ x ∈ t.1.toList, x ∈ (tableStep t g).1.toList := by
      intro x hx; unfold tableStep; simp only; split
      · exact hx
      · simp [hx]
    have f1 : g.style.font ∈ (tableStep t g).1.toList := by
      unfold tableStep; simp only; split
      · rename_i h; simpa using h
      · simp
    have s1 : (tableStep t g).2.toList = t.2.toList ∨
        ((tableStep t g).2.toList = t.2.toList ++ [(g.style.color, g.style.colorSpace)] ∧
          (g.style.color, g.style.colorSpace) ∉ t.2.toList) := by
      unfold tableStep; simp only; split
      · exact Or.inl rfl
      · rename_i h; exact Or.inr ⟨by simp, by simpa using h⟩
    have c1 : (g.style.color, g.style.colorSpace) ∈ (tableStep t g).2.toList := by
      unfold tableStep; simp only; split
      · rename_i h; simpa using h
      · simp
    simp only [List.foldl_cons]
    refine ⟨fun x hx => a1 x (m1 x hx), ?_, ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_cons.mp hg' with e | e
      · subst e
        refine ⟨a1 _ f1, ?_⟩
        rw [a4]; exact List.mem_append_left _ c1
      · exact a2 g' e
    · intro x hx
      rcases a3 x hx with h | ⟨g', h1, h2⟩
      · have : x ∈ t.1.toList ∨ x = g.style.font := by
          unfold tableStep at h; simp only at h; split at h
          · exact Or.inl h
          · simpa using h
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ⟨g, by simp, h.symm⟩
      · exact Or.inr ⟨g', by simp [h1], h2⟩
    · rcases s1 with e | ⟨e, hn⟩
      · refine ⟨ext, by rw [a4, e], ?_⟩
        intro c hc
        obtain ⟨b1, g', b2, b3⟩ := a5 c hc
        exact ⟨by rw [e] at b1; exact b1, g', by simp [b2], b3⟩
      · refine ⟨(g.style.color, g.style.colorSpace) :: ext, by rw [a4, e]; simp, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with h | h
        · subst h; exact ⟨hn, g, by simp, rfl⟩
        · obtain ⟨b1, g', b2, b3⟩ := a5 c h
          refine ⟨?_, g', by simp [b2], b3⟩
          intro hin; apply b1; rw [e]; exact List.mem_append_left _ hin
/-! ## The whole file -/

private def Adj (R : Glyph → Glyph → Prop) : List Glyph → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ Adj R (b :: l)

private theorem adj_of_index (R : Glyph → Glyph → Prop) : ∀ (L : List Glyph),
    (∀ i (h : i + 1 < L.length), R L[i] L[i + 1]) → Adj R L := by
  intro L
  induction L with
  | nil => intro _; trivial
  | cons a l ih =>
    intro h
    cases l with
    | nil => trivial
    | cons b l =>
      refine ⟨h 0 (by simp), ih ?_⟩
      intro i hi
      exact h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)

private def ParaRel (a b : Glyph) : Prop := a.char ≠ '\n' → paragraphFrom b.style a.style = b.style

private structure GBase (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) (g : Glyph) : Prop where
  para : ParaOK g.style
  size : 2 ≤ g.style.size ∧ g.style.size ≤ 400
  indent : 0 ≤ g.style.indent ∧ 0 ≤ g.style.indent + g.style.firstIndent
  char : (decide (g.char.toNat < 32) && g.char != '\n' && g.char != '\t' && g.char.toNat != 12) = false
  fidx : (fonts.findIdx? (· == g.style.font)).getD 0 ≤ 65535
  font : ∀ q, Tab F C q → q.scope.fontIndex = some ((fonts.findIdx? (· == g.style.font)).getD 0) →
    fontName q = .ok g.style.font
  cidx : (colors.findIdx? (· == (g.style.color, g.style.colorSpace))).getD 0 < 10000000000
  color : ∀ q, Tab F C q →
    resolveColor q (((colors.findIdx? (· == (g.style.color, g.style.colorSpace))).getD 0 : Nat) : Int) =
      .ok (g.style.color, g.style.colorSpace)
  extra : g.style.position ≤ 2 ∧ g.style.highlight ≤ 7

private theorem body_ok (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) : ∀ (rest : List Glyph) (pl : Option Glyph),
    Adj ParaRel (pl.toList ++ rest) → (∀ g ∈ rest, GBase F C fonts colors g) →
    BodyOK F C fonts colors (pl.map (·.style)) ((pl.map (·.char == '\n')).getD true) rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _; trivial
  | cons g rest ih =>
    intro pl hadj hg
    have b := hg g (by simp)
    refine ⟨⟨b.para, b.size, b.indent, b.char, b.fidx, b.font, b.cidx, b.color, b.extra, ?_⟩, ?_⟩
    · intro hps s hs
      cases pl with
      | none => simp at hs
      | some a =>
        simp only [Option.map_some, Option.some.injEq] at hs
        subst hs
        have hn : a.char ≠ '\n' := by
          intro e; simp [e] at hps
        exact hadj.1 hn
    · have hadj' : Adj ParaRel ((some g : Option Glyph).toList ++ rest) := by
        cases pl with
        | none => cases rest with
          | nil => trivial
          | cons r rest => exact hadj
        | some a => exact hadj.2
      exact ih (some g) hadj' (fun x hx => hg x (by simp [hx]))

private theorem bodyOK_indent (F : Array (Nat × String)) (C : Array (String × String)) (fonts : Array String)
    (colors : Array (String × String)) (l : List Glyph) (h : ∀ g ∈ l, GBase F C fonts colors g) :
    (l.toArray.all fun g => decide (g.style.indent ≥ 0) && decide (g.style.indent + g.style.firstIndent ≥ 0)) = true := by
  simp only [List.all_toArray, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro g hg
  exact (h g hg).indent
private theorem helv_ok : NameOK "Helvetica" := ⟨by decide, by decide, by decide, by decide⟩

private theorem gbase (fonts : Array String) (colors : Array (String × String)) (g : Glyph)
    (hs : Spec.rtfStyle g.style) (hc : Spec.rtfChar g.char) (hf : g.style.font ∈ fonts.toList)
    (hcol : (g.style.color, g.style.colorSpace) ∈ colors.toList) (hfs : fonts.size ≤ 256) (hcs : colors.size ≤ 256) :
    GBase (fontRows fonts) colors fonts colors g := by
  obtain ⟨al, i0, i1, i2, i3, r1, sb, sa, l1, l2, z1, z2, _, _, x1, x2, x3⟩ := hs
  obtain ⟨f1, f2⟩ := array_findIdx g.style.font fonts hf
  obtain ⟨c1, c2⟩ := array_findIdx (g.style.color, g.style.colorSpace) colors hcol
  refine ⟨⟨al, ⟨by omega, i1⟩, ⟨by omega, i3⟩, r1, sb, sa, x3, ⟨l1, l2⟩⟩, ⟨z1, z2⟩, ⟨i0, i2⟩, ?_, by omega, ?_, by omega, ?_, ⟨x1, x2⟩⟩
  · rcases hc with h | h | h | h
    · have : ¬ (g.char.toNat < 32) := by omega
      simp [this]
    · simp [h]
    · simp [h]
    · simp [h]
  · intro q tab hi
    rw [font_lookup fonts q _ tab.fonts hi f1, f2]
  · intro q tab
    have hne : colors ≠ #[] := by
      intro e; rw [e] at c1; simp at c1
    rw [getElem!_pos colors _ c1] at c2
    unfold resolveColor
    simp [tab.colors, c1, hne, c2, pure, Except.pure]

private theorem final : Spec.rtf_export_reads_back := by
  intro doc ⟨hsz, hg, hadj, hF, hC⟩ hbytes
  obtain ⟨t1, t2, t3, cl, t4, t5⟩ := fold_tables doc.toList (#["Helvetica"], #[("auto", "srgb")])
  rw [← tables_eq doc] at t1 t2 t3 t4
  have hcol : (tables doc).2.toList = ("auto", "srgb") :: cl := by simpa using t4
  -- the tables are fit for the header
  have hnames : ∀ i, i < (tables doc).1.size → NameOK (tables doc).1[i]! := by
    intro i hi
    have hm : (tables doc).1[i]! ∈ (tables doc).1.toList := by
      rw [getElem!_pos _ i hi]; simp
    rcases t3 _ hm with h | ⟨g, h1, h2⟩
    · have : (tables doc).1[i]! = "Helvetica" := by simpa using h
      rw [this]; exact helv_ok
    · rw [← h2]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, n, _⟩ := (hg g h1).1
      exact ⟨n.1, n.2.1, n.2.2.1, n.2.2.2⟩
  have hcolors : ∀ c ∈ cl, ColorOK c := by
    intro c hc
    obtain ⟨b1, g, b2, b3⟩ := t5 c hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, k, _, _⟩ := (hg g b2).1
    rw [b3] at k
    rcases k with k | k
    · exact absurd (by simp [k]) b1
    · exact k
  -- every character is fit for the body
  have hbase : ∀ g ∈ doc.toList, GBase (fontRows (tables doc).1) (tables doc).2 (tables doc).1 (tables doc).2 g :=
    fun g h => gbase _ _ g (hg g h).1 (hg g h).2 (t2 g h).1 (t2 g h).2 hF hC
  have hbody : BodyOK (fontRows (tables doc).1) (tables doc).2 (tables doc).1 (tables doc).2 none true doc.toList :=
    body_ok _ _ _ _ doc.toList none
      (adj_of_index ParaRel doc.toList (fun i h => by
        have h' : i + 1 < doc.size := by simpa using h
        intro hn
        have := hadj i h' (by simpa using hn)
        simpa using this))
      hbase
  -- the text of the file
  have htext : (write doc).toList =
      (header (tables doc).1 (tables doc).2).toList ++
        ((bodyText (tables doc).1 (tables doc).2 none true doc.toList).toList ++ ['}']) := by
    unfold write writeWith
    rw [← Array.foldl_toList, fold_body]
    simp [String.toList_append]
  -- reading it
  obtain ⟨q, prev, ps, e2, inv⟩ := body_reads (fontRows (tables doc).1) (tables doc).2 (tables doc).1 (tables doc).2
    doc.toList [] none true (H9 (fontRows (tables doc).1) (tables doc).2 (tables doc).2.size) ['}']
    (H9_inv _ _ _) hbody (by simp only [List.length_nil, Nat.zero_add, Array.length_toList]; unfold maxCharacters; omega)
  simp only [List.nil_append] at inv
  have hrun : runAll (write doc).toList {} =
      .ok { q with scope := {}, stack := [], closed := true, fallback := 0 } := by
    rw [htext, header_reads _ _ cl hcol hF hnames hC hcolors, e2]
    refine (run_close q { q with scope := {}, stack := [], closed := true, fallback := 0 } [] inv.ready.closed ?_).trans rfl
    simp [step, inv.ready.high, inv.tab.stack, inv.ready.fontTable, inv.ready.expanded, pure, Except.pure]
  have hprefix : "{\\rtf1".toList.isPrefixOf (write doc).toList = true := by
    rw [htext, header_list _ _ cl hcol]
    rfl
  have hflush : (flushParagraph { q with scope := {}, stack := [], closed := true, fallback := 0 } q.paragraphStyle).doc =
      doc := by
    show restyle q.paragraphStyle (q.doc.size - q.paragraphStart) q.paragraphStart q.doc = doc
    rw [restyle_id]
    · rw [inv.doc]
    · intro j h1 _ hj
      cases hp : prev with
      | none =>
        have := inv.fresh (inv.first hp)
        have hj' : j < doc.toList.length := by rw [inv.doc] at hj; simpa using hj
        omega
      | some s =>
        obtain ⟨_, _, _, d⟩ := inv.last s hp
        have hj' : j < doc.toList.length := by rw [inv.doc] at hj; simpa using hj
        have := d j hj' h1
        rw [inv.pstyle s hp]
        simp only [inv.doc, List.getElem_toArray]
        exact this
  have hall : ((flushParagraph { q with scope := {}, stack := [], closed := true, fallback := 0 } q.paragraphStyle).doc.all
      fun g => decide (g.style.indent ≥ 0) && decide (g.style.indent + g.style.firstIndent ≥ 0)) = true := by
    rw [hflush]
    have := bodyOK_indent _ _ _ _ doc.toList hbase
    simpa using this
  have hsize : ¬ ((write doc).utf8ByteSize > maxBytes) := by omega
  obtain ⟨qf, eqf⟩ : ∃ qf : Parser, qf = { q with scope := {}, stack := [], closed := true, fallback := 0 } := ⟨_, rfl⟩
  rw [← eqf] at hrun hflush hall
  have k1 : qf.closed = true := by rw [eqf]
  have k2 : qf.stack = [] := by rw [eqf]
  have k3 : qf.header = true := by rw [eqf]; exact inv.tab.header
  have k4 : qf.paragraphStyle = q.paragraphStyle := by rw [eqf]
  rw [← k4] at hflush hall
  have hrun' : run ((write doc).toList.length + 1) (write doc).toList {} = .ok qf := hrun
  unfold LeanWrite.Rtf.read
  rw [hflush] at hall
  simp only [hsize, ↓reduceIte, hprefix, hrun', k1, k2, k3, hflush, Bool.and_self, List.isEmpty_nil,
    bind, Except.bind, pure, Except.pure]
  simp only [hall, ↓reduceIte]

end RtfBack

/-! ## Every kept document fits RTF -/

private theorem fits_sound (doc : Document) (h : Rtf.fits doc = true) (hp : paragraphsUniform doc = true) :
    Spec.fitsRtf doc := by
  unfold Rtf.fits Rtf.fitsWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨h1, h4⟩, h5⟩, hfont⟩, hcol⟩, h2⟩ := h
  have ht := (RtfBack.fold_tables doc.toList (#["Helvetica"], #[("auto", "srgb")])).2.1
  rw [← RtfBack.tables_eq] at ht
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · intro g hg
    have hmem : g ∈ doc := by simpa using hg
    obtain ⟨hs, hc⟩ := h2 g hmem
    obtain ⟨tf, tc⟩ := ht g hg
    have ff := hfont g.style.font (by simpa using tf)
    have cc := hcol (g.style.color, g.style.colorSpace) (by simpa using tc)
    refine ⟨?_, ?_⟩
    · simp only [Rtf.numbersFit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      simp only [Rtf.fontFits, Rtf.colorFits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, Bool.not_eq_true', Prod.mk.injEq] at ff cc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩ := hs
      obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := ff
      refine ⟨?_, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, ⟨f1, f2, f3, f4⟩, ?_, a13, a14, a15⟩
      · rcases a1 with ((a | a) | a) | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr a))
      · rcases cc with c | ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩
        · exact Or.inl (Prod.ext c.1 c.2)
        · exact Or.inr ⟨_, _, _, c1, c2, c3, c4, c5⟩
    · simp only [Rtf.charFits, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ((a | a) | a) | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr a))
  · intro i hi hne
    simp only [paragraphsUniform, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hp
    have := hp i (by omega)
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
      Array.getElem?_eq_getElem hi] at this
    simp only [Option.getD_some] at this
    rcases this with a | a
    · exact absurd a hne
    · simp only [sameParagraphSettings, Bool.and_eq_true, beq_iff_eq] at a
      obtain ⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩ := a
      generalize doc[i + 1].style = y at *
      generalize doc[i].style = x at *
      cases x; cases y
      simp only [Rtf.paragraphFrom] at *
      simp_all

private theorem size_fold (fonts : Array String) (colors : Array (String × String)) :
    ∀ (l : List Glyph) (out : String) (prev : Option Style) (start : Bool),
      ((l.foldl (Rtf.sizeStep fonts colors) (out.utf8ByteSize, prev, start)).1 =
        (l.foldl (Rtf.bodyStep fonts colors) (out, prev, start)).1.utf8ByteSize) := by
  intro l
  induction l with
  | nil => intro out prev start; rfl
  | cons g t ih =>
    intro out prev start
    simp only [List.foldl_cons, Rtf.sizeStep, Rtf.bodyStep]
    rw [← String.utf8ByteSize_append]
    exact ih _ _ _

private theorem writeSize_eq (t : Array String × Array (String × String)) (doc : Document) :
    Rtf.writeSize t doc = (Rtf.writeWith t doc).utf8ByteSize := by
  unfold Rtf.writeSize Rtf.writeWith
  rw [← Array.foldl_toList, ← Array.foldl_toList, size_fold, String.utf8ByteSize_append]
  rfl

private theorem checkLimits_fits (b a : State) (h : checkLimits b a = .ok ()) :
    a.now.doc = b.now.doc ∨ (Rtf.fits a.now.doc = true ∧ (Rtf.write a.now.doc).utf8ByteSize ≤ Rtf.maxBytes) := by
  by_cases c : (a.now.doc != b.now.doc) = true
  · right
    unfold checkLimits at h
    simp only [c, ↓reduceIte, bind, Except.bind] at h
    by_cases c2 : (Rtf.write a.now.doc).utf8ByteSize > Rtf.maxBytes
    · exfalso
      simp only [Rtf.write, ← writeSize_eq] at c2
      repeat' split at h
      all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
    · by_cases c3 : Rtf.fits a.now.doc = true
      · exact ⟨c3, by omega⟩
      · exfalso
        simp only [Rtf.write, ← writeSize_eq] at c2
        simp only [Rtf.fits] at c3
        repeat' split at h
        all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
  · left
    simpa using c

private theorem handle_limits (e next : State) (j reply : Lean.Json) (h : handle e j = .ok (next, reply)) :
    checkLimits e next = .ok () ∧ next.wellFormed = true := by
  unfold handle at h
  cases hr : parseRequest j with
  | error m => simp [hr, bind, Except.bind] at h
  | ok r =>
    cases r with
    | command c =>
      cases ha : e.apply c with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok p =>
        obtain ⟨n, x⟩ := p
        cases hl : checkLimits e n with
        | error m => simp [hr, ha, hl, bind, Except.bind] at h
        | ok u =>
          cases hk : reopenCheck n.now with
          | error m => exfalso; by_cases hw : n.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind] at h
          | ok u2 =>
            by_cases hw : n.wellFormed = true
            · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨rfl, _⟩ := h
              exact ⟨hl, hw⟩
            · simp [hr, ha, hl, hw, bind, Except.bind] at h
    | query q =>
      cases ha : e.answer q with
      | error m => simp [hr, ha, bind, Except.bind] at h
      | ok x =>
        cases hl : checkLimits e e with
        | error m => simp [hr, ha, hl, bind, Except.bind, pure, Except.pure] at h
        | ok u =>
          cases hk : reopenCheck e.now with
          | error m => exfalso; by_cases hw : e.wellFormed = true <;> simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
          | ok u2 =>
            by_cases hw : e.wellFormed = true
            · simp [hr, ha, hl, hw, hk, bind, Except.bind, pure, Except.pure] at h
              obtain ⟨rfl, _⟩ := h
              exact ⟨hl, hw⟩
            · simp [hr, ha, hl, hw, bind, Except.bind, pure, Except.pure] at h

theorem kept_documents_fit_rtf : Spec.kept_documents_fit_rtf := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show Spec.fitsRtf #[]
    refine ⟨by simp, fun g hg => by simp at hg, fun i hi => by simp at hi, ?_, ?_⟩
    · show (Rtf.tables #[]).1.size ≤ 256
      simp [Rtf.tables]
    · show (Rtf.tables #[]).2.size ≤ 256
      simp [Rtf.tables]
  · show (Rtf.write #[]).utf8ByteSize ≤ Rtf.maxBytes
    decide
  intro e next request reply h hf hb
  obtain ⟨hl, hw⟩ := handle_limits e next request reply h
  rcases checkLimits_fits e next hl with heq | ⟨h1, h2⟩
  · rw [heq]; exact ⟨hf, hb⟩
  · simp only [State.wellFormed, Bool.and_eq_true] at hw
    exact ⟨fits_sound _ h1 ((snap_wf_iff _).mp hw.1).2.2.2.2.2.2, h2⟩


theorem rtf_character_reads_back : Spec.rtf_character_reads_back := by
  unfold Spec.rtf_character_reads_back
  intro p q c rest hp he
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
  exact RtfBack.escape_reads_back p q c rest ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ he

theorem rtf_export_reads_back : Spec.rtf_export_reads_back := RtfBack.final

/-! ## Additional contracts from the specification review -/

theorem moveBoundary_empty_edit : Spec.moveBoundary_empty_edit := by
  unfold Spec.moveBoundary_empty_edit
  intro p a
  unfold moveBoundary; split <;> (try split) <;> omega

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

private theorem range_ok_iff (doc : Document) (a b : Nat) :
    checkRange doc a b = .ok () ↔ a ≤ b ∧ b ≤ doc.size := by
  simp [checkRange, Bool.and_eq_true]

theorem checkText_iff : Spec.checkText_iff := by
  unfold Spec.checkText_iff
  intro s
  unfold checkText
  split <;> simp_all [and_assoc]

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
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, except_pure]
  rw [checkText_iff p.header, checkText_iff p.footer]
  cases p.header.isEmpty <;> cases p.footer.isEmpty <;> cases p.numbers <;> simp <;> grind

set_option maxHeartbeats 800000 in
theorem validateAnnotation_iff : Spec.validateAnnotation_iff := by
  intro doc m
  have range := range_ok_iff doc m.first m.last
  have text := checkText_iff m.text
  unfold validateAnnotation
  simp only [except_throw, except_bind_error, except_pure, guarded_ok, guarded_ok_fail,
    checked_ok, range, text, getD_bang]
  simp only [List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  grind

theorem copyParagraph_copies_settings : Spec.copyParagraph_copies_settings := by
  intro target source
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setStyle_updates_only_flag : Spec.setStyle_updates_only_flag := by
  intro s value
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem select_caret_typing : Spec.select_caret_typing := by
  intro e next a h
  unfold State.select checkRange at h
  by_cases inside : a ≤ e.now.doc.size
  · simp only [Nat.le_refl, decide_true, inside, Bool.true_and, ite_true, except_bind_ok,
      except_pure, Except.ok.injEq] at h
    subst next
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_true, getD_bang]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro empty
      have zero : a = 0 := by omega
      simp [zero, empty]
    · intro pos last
      have atEnd : ¬ a < e.now.doc.size := by omega
      simp [pos, atEnd]
    · intro pos preceding
      simp [pos, preceding]
    · intro available start
      rcases start with zero | newline
      · simp [zero, show 0 < e.now.doc.size by omega]
      · simp [newline, available]
  · simp [inside] at h

theorem unchanged_commit_history : Spec.unchanged_commit_history := by
  intro e s unchanged
  simp [State.commit, unchanged]

theorem format_updates_selected_styles : Spec.format_updates_selected_styles := by
  intro e next kind h
  unfold State.format checkRange at h
  peel h
  all_goals cases h
  all_goals simp_all [commit_now]

theorem replaceRich_succeeds : Spec.replaceRich_succeeds := by
  intro e a b added ordered inside cap annotations revisions chars
  have checked := (range_ok_iff e.now.doc a b).mpr ⟨ordered, inside⟩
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
      (r.first < r.last && a < r.last && b > r.first) ||
        (a == b && r.first < a && a < r.last))) = false := by
    rw [Array.any_eq_false']
    intro r hr
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc, or_assoc] using
      revisions r hr
  have allowed := Array.all_eq_true_iff_forall_mem.mpr chars
  simp [State.replaceRich, checked, Nat.not_lt_of_ge cap, marks, changes, allowed]

theorem handle_replace_result : Spec.handle_replace_result := by
  intro e next request a b input op first last text ordinary validText
  dsimp only
  intro rich limits wellFormed reopens
  obtain ⟨ordered, inside, _, _, cursorFirst, cursorLast⟩ := replaceRich_result e next a b _ rich
  have checked := (range_ok_iff e.now.doc a b).mpr ⟨ordered, inside⟩
  have noList : (normalizeNewlines input == "\n" && a == b &&
      (a == e.now.doc.size || (e.now.doc.getD a default).char == '\n')) = false := by
    rcases ordinary with separated | different
    · simp [separated]
    · simp [different]
  have replacement : e.replace a b input = .ok next := by
    simp only [State.replace, checked, except_bind_ok, validText, noList,
      Bool.false_eq_true, ite_false]
    exact rich
  refine ⟨?_, cursorFirst, cursorLast, replaceRich_chars e next a b _ rich⟩

  have parsed : parseRequest request = .ok (.command (.replace a b input)) := by
    simp [parseRequest, op, first, last, text]
  simp [handle, parsed, State.apply, State.applyCommand, Command.isSetPreferences,
    replacement, limits, reopens]
  simpa only [State.wellFormed] using wellFormed

end LeanWrite.Proofs
