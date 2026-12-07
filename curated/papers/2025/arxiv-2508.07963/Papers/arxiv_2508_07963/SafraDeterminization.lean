module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.SafraTree
import Mathlib.Data.Fintype.Card

/-!
# Safra Determinization Correctness and Theorem 1 (LTL to DRA)

This module proves both directions of Safra's determinization theorem (`safraDRA_language_eq`) on
top of `SafraTree`, and composes it with the Vardi–Wolper construction (`LTLToNBA`) to prove
Theorem 1 of Esparza and Fischer (`main.tex:397-399`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2508_07963.LTLState`: finite state type `SafraState (VWState φ)`.
* `Papers.arxiv_2508_07963.ltlToDRA`: effective finite DRA over `2^AP` recognizing `φ`.

## Main results

* `Papers.arxiv_2508_07963.safraDRA_language_eq`:
  `ωAcceptor.language (safraDRA A) = ωAcceptor.language A`.
* `Papers.arxiv_2508_07963.card_ltlState_le`:
  `Fintype.card (LTLState φ) ≤ 2 ^ (2 ^ (10 * φ.length))`.
* `Papers.arxiv_2508_07963.thm_ltl_to_dra`: Theorem 1 (`main.tex:397-399`), doubly-exponential
  DRA construction satisfying `L(A) = L(φ)`.
-/

public section

namespace Papers.arxiv_2508_07963

open Filter Set Cslib Cslib.Automata Cslib.ωSequence

/-! ### Finite NBA Run Segments and König's Lemma -/

section Segments

variable {Q Symbol : Type*}

/-- A finite NBA run segment from `q₀` to `q₁` along `w[a..b)`. -/
private def HasSeg (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (a b : ℕ) (q₀ q₁ : Q) : Prop :=
  ∃ seg : ℕ → Q, seg a = q₀ ∧ seg b = q₁ ∧ ∀ i, a ≤ i → i < b → A.Tr (seg i) (w i) (seg (i + 1))

/-- A finite NBA run segment from `q₀` to `q₁` along `w[a..b)` visiting `A.accept` in `[a, b)`. -/
private def HasAccSeg (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (a b : ℕ) (q₀ q₁ : Q) :
    Prop :=
  ∃ seg : ℕ → Q, seg a = q₀ ∧ seg b = q₁ ∧
    (∀ i, a ≤ i → i < b → A.Tr (seg i) (w i) (seg (i + 1))) ∧
    ∃ s, a ≤ s ∧ s < b ∧ seg s ∈ A.accept

private lemma hasSeg_refl (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (a : ℕ) (q : Q) :
    HasSeg A w a a q q :=
  ⟨fun _ => q, rfl, rfl, fun _ h1 h2 => by omega⟩

/-- Extend a valid NBA run segment on `[a, b]` by one transition `q → q'` at step `b`. -/
private lemma extendSeg {A : NA.Buchi Q Symbol} {w : ωSequence Symbol} {a b : ℕ}
    {q₀ q q' : Q} {seg : ℕ → Q} (hab : a ≤ b) (h0 : seg a = q₀) (hb : seg b = q)
    (hsteps : ∀ i, a ≤ i → i < b → A.Tr (seg i) (w i) (seg (i + 1))) (htr : A.Tr q (w b) q') :
    let seg' : ℕ → Q := fun i => if i = b + 1 then q' else seg i
    seg' a = q₀ ∧ seg' (b + 1) = q' ∧
      (∀ i, a ≤ i → i < b + 1 → A.Tr (seg' i) (w i) (seg' (i + 1))) := by
  refine ⟨?_, by simp, fun i hi1 hi2 => ?_⟩
  · have : a ≠ b + 1 := by omega
    simp [this, h0]
  · by_cases hib : i = b
    · subst hib
      have h1 : i ≠ i + 1 := by omega
      simp only [h1, ↓reduceIte, hb]
      exact htr
    · have h1 : i ≠ b + 1 := by omega
      have h2 : i + 1 ≠ b + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hsteps i hi1 (by omega)

private lemma hasSeg_step {A : NA.Buchi Q Symbol} {w : ωSequence Symbol} {a b : ℕ}
    {q₀ q q' : Q} (hab : a ≤ b) (hseg : HasSeg A w a b q₀ q) (htr : A.Tr q (w b) q') :
    HasSeg A w a (b + 1) q₀ q' := by
  obtain ⟨seg, h0, hb, hsteps⟩ := hseg
  exact ⟨fun i => if i = b + 1 then q' else seg i, extendSeg hab h0 hb hsteps htr⟩

private lemma hasAccSeg_step {A : NA.Buchi Q Symbol} {w : ωSequence Symbol} {a b : ℕ}
    {q₀ q q' : Q} (hab : a ≤ b) (hseg : HasAccSeg A w a b q₀ q) (htr : A.Tr q (w b) q') :
    HasAccSeg A w a (b + 1) q₀ q' := by
  obtain ⟨seg, h0, hb, hsteps, s, hs1, hs2, hsacc⟩ := hseg
  obtain ⟨h0', hb', hsteps'⟩ := extendSeg hab h0 hb hsteps htr
  refine ⟨fun i => if i = b + 1 then q' else seg i, h0', hb', hsteps', s, hs1, by omega, ?_⟩
  have : s ≠ b + 1 := by omega
  simp [this, hsacc]

private lemma hasAccSeg_of_hasSeg_accept {A : NA.Buchi Q Symbol} {w : ωSequence Symbol} {a b : ℕ}
    {q₀ q q' : Q} (hab : a ≤ b) (hseg : HasSeg A w a b q₀ q) (hq : q ∈ A.accept)
    (htr : A.Tr q (w b) q') :
    HasAccSeg A w a (b + 1) q₀ q' := by
  obtain ⟨seg, h0, hb, hsteps⟩ := hseg
  obtain ⟨h0', hb', hsteps'⟩ := extendSeg hab h0 hb hsteps htr
  exact ⟨fun i => if i = b + 1 then q' else seg i, h0', hb', hsteps', b, hab, by omega,
    by simp [hb, hq]⟩

/-- König's lemma for finite nonempty sets `S m` with a backward predecessor relation `R m`. -/
private lemma konig_finset {S : ℕ → Finset Q} (hne : ∀ m, (S m).Nonempty)
    {R : ℕ → Q → Q → Prop} (hback : ∀ m, ∀ q' ∈ S (m + 1), ∃ q ∈ S m, R m q q') :
    ∃ seq : ℕ → Q, (∀ m, seq m ∈ S m) ∧ ∀ m, R m (seq m) (seq (m + 1)) := by
  classical
  let Reach : ℕ → ℕ → Q → Q → Prop := fun m k q q' =>
    ∃ c : ℕ → Q, c m = q ∧ c k = q' ∧ (∀ i, m ≤ i → i ≤ k → c i ∈ S i) ∧
      ∀ i, m ≤ i → i < k → R i (c i) (c (i + 1))
  have hreach_back : ∀ m d, ∀ q' ∈ S (m + d), ∃ q ∈ S m, Reach m (m + d) q q' := by
    intro m d
    induction d with
    | zero =>
      intro q' hq'
      exact ⟨q', hq', fun _ => q', rfl, rfl, fun i h1 h2 => by
        have : i = m := by omega
        simpa [this] using hq', fun _ h1 h2 => by omega⟩
    | succ d ih =>
      intro q'' hq''
      have hq''_eq : q'' ∈ S (m + d + 1) := by simpa [Nat.add_assoc] using hq''
      obtain ⟨q', hq', hr⟩ := hback (m + d) q'' hq''_eq
      obtain ⟨q, hq, c, hc1, hc2, hcs, hcr⟩ := ih q' hq'
      refine ⟨q, hq, fun i => if i = m + d + 1 then q'' else c i, ?_, ?_, fun i hi1 hi2 => ?_,
        fun i hi1 hi2 => ?_⟩
      · have : m ≠ m + d + 1 := by omega
        simp [this, hc1]
      · have heq : m + (d + 1) = m + d + 1 := by omega
        simp [heq]
      · by_cases hi : i = m + d + 1
        · subst hi; simp [hq''_eq]
        · simp [hi, hcs i hi1 (by omega)]
      · by_cases hi : i = m + d
        · subst hi
          have h1 : m + d ≠ m + d + 1 := by omega
          simp only [h1, ↓reduceIte, hc2]
          exact hr
        · have h1 : i ≠ m + d + 1 := by omega
          have h2 : i + 1 ≠ m + d + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          exact hcr i hi1 (by omega)
  let Ext (m : ℕ) (q : Q) : Prop := q ∈ S m ∧ ∀ k ≥ m, ∃ q' ∈ S k, Reach m k q q'
  have hex0 : ∃ q ∈ S 0, Ext 0 q := by
    have hfk : ∀ k : ℕ, ∃ q ∈ S 0, ∃ q' ∈ S k, Reach 0 k q q' := by
      intro k
      obtain ⟨q', hq'⟩ := hne k
      obtain ⟨q, hq, hrc⟩ := hreach_back 0 k q' (by simpa using hq')
      exact ⟨q, hq, q', hq', by simpa using hrc⟩
    let f : ℕ → Q := fun k => (hfk k).choose
    have hf_mem : ∀ k, f k ∈ S 0 := fun k => (hfk k).choose_spec.1
    have hf_reach : ∀ k, ∃ q' ∈ S k, Reach 0 k (f k) q' := fun k => (hfk k).choose_spec.2
    obtain ⟨q, hqinf⟩ :=
      Finite.exists_infinite_fiber (f := fun k : ℕ => (⟨f k, hf_mem k⟩ : S 0))
    refine ⟨q.1, q.2, q.2, fun k _ => ?_⟩
    obtain ⟨n, hn, hnk⟩ := (Set.infinite_coe_iff.mp hqinf).exists_gt k
    have hfn : f n = q.1 := congrArg Subtype.val hn
    obtain ⟨q', _, c, hc0, _, hcs, hcr⟩ := hf_reach n
    refine ⟨c k, hcs k (Nat.zero_le k) (by omega), c, hfn ▸ hc0, rfl,
      fun i hi1 hi2 => hcs i hi1 (by omega), fun i hi1 hi2 => hcr i hi1 (by omega)⟩
  have hstep : ∀ m q, Ext m q → ∃ q₁ ∈ S (m + 1), R m q q₁ ∧ Ext (m + 1) q₁ := by
    intro m q ⟨_, hqext⟩
    have hfk : ∀ k : ℕ, ∃ q₁ ∈ S (m + 1), R m q q₁ ∧
        ∃ q' ∈ S (m + 1 + k), Reach (m + 1) (m + 1 + k) q₁ q' := by
      intro k
      obtain ⟨q', hq', c, hcm, hck, hcs, hcr⟩ := hqext (m + 1 + k) (by omega)
      exact ⟨c (m + 1), hcs (m + 1) (by omega) (by omega), hcm ▸ hcr m (le_refl m) (by omega),
        q', hq', c, rfl, hck, fun i hi1 hi2 => hcs i (by omega) hi2,
        fun i hi1 hi2 => hcr i (by omega) hi2⟩
    let f : ℕ → Q := fun k => (hfk k).choose
    have hf_mem : ∀ k, f k ∈ S (m + 1) := fun k => (hfk k).choose_spec.1
    have hf_R : ∀ k, R m q (f k) := fun k => (hfk k).choose_spec.2.1
    have hf_reach : ∀ k, ∃ q' ∈ S (m + 1 + k), Reach (m + 1) (m + 1 + k) (f k) q' :=
      fun k => (hfk k).choose_spec.2.2
    obtain ⟨q₁, hq₁inf⟩ :=
      Finite.exists_infinite_fiber (f := fun k : ℕ => (⟨f k, hf_mem k⟩ : S (m + 1)))
    obtain ⟨k0, hk0⟩ := (Set.infinite_coe_iff.mp hq₁inf).nonempty
    have hfk0 : f k0 = q₁.1 := congrArg Subtype.val hk0
    refine ⟨q₁.1, q₁.2, hfk0 ▸ hf_R k0, q₁.2, fun k hk => ?_⟩
    obtain ⟨n, hn, hng⟩ := (Set.infinite_coe_iff.mp hq₁inf).exists_gt (k - (m + 1))
    have hfn : f n = q₁.1 := congrArg Subtype.val hn
    obtain ⟨q', _, c, hcm1, _, hcs, hcr⟩ := hf_reach n
    refine ⟨c k, hcs k hk (by omega), c, hfn ▸ hcm1, rfl,
      fun i hi1 hi2 => hcs i hi1 (by omega), fun i hi1 hi2 => hcr i hi1 (by omega)⟩
  let go : (m : ℕ) → { q : Q // Ext m q } :=
    Nat.rec ⟨hex0.choose, hex0.choose_spec.2⟩ fun m prev =>
      ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.2.2⟩
  refine ⟨fun m => (go m).1, fun m => (go m).2.1, fun m => ?_⟩
  exact (hstep m (go m).1 (go m).2).choose_spec.2.1

end Segments

/-! ### Direction 1 and Direction 2 of Safra's Theorem -/

section Correctness

variable {Q Symbol : Type*} [Fintype Q]

/-- Every state in any node label at time `t` is reachable from `A.start` along `w[0..t)`. -/
private lemma reachable_of_mem_label (A : NA.Buchi Q Symbol) (w : ωSequence Symbol) (t : ℕ) :
    ∀ v q, q ∈ ((safraDRA A).run w t).label v → ∃ q₀ ∈ A.start, HasSeg A w 0 t q₀ q := by
  classical
  induction t with
  | zero =>
    intro v q hq
    rw [safraDRA_run_zero, mem_safraInit_label_iff] at hq
    exact ⟨q, hq.2, hasSeg_refl A w 0 q⟩
  | succ t ih =>
    intro v q' hq'
    have ht := isValidSafra_run A w t
    obtain ⟨h1, h2, _, _, _, _, _, _, _, h6, _⟩ := stage1_props (A := A) ht (w t)
    set T := (safraDRA A).run w t
    have hq1 : q' ∈ (safraStage1 A T (w t)).label v := by
      rw [safraDRA_run_succ, safraStep_label] at hq'
      split_ifs at hq' with hs
      · exact (mem_safraLabel2_iff.mp hq').1
      · simp at hq'
    by_cases hv : (T.label v).Nonempty
    · rw [(h1 v hv).1, mem_postSet] at hq1
      obtain ⟨q, hqv, htr⟩ := hq1
      obtain ⟨q₀, hq₀, hseg⟩ := ih v q hqv
      exact ⟨q₀, hq₀, hasSeg_step (Nat.zero_le t) hseg htr⟩
    · by_cases hvr : v = safraRoot Q
      · subst hvr
        rw [safraStage1_root_label_of_empty ht (w t) hv] at hq1
        simp at hq1
      · obtain ⟨p, hp⟩ := h6 v hvr ⟨q', hq1⟩
        rcases (h2 v p hp).2.2 with ⟨hv', _⟩ | ⟨_, _, _, hlab⟩
        · exact absurd hv' hv
        · rw [hlab, mem_postSet] at hq1
          obtain ⟨q, hqF, htr⟩ := hq1
          obtain ⟨q₀, hq₀, hseg⟩ := ih p q (mem_labelAccept.mp hqF).1
          exact ⟨q₀, hq₀, hasSeg_step (Nat.zero_le t) hseg htr⟩

/-- Core green-to-green accepting segment lemma for Safra trees. -/
private lemma green_to_green_accSeg {A : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    {v : SafraNode Q} {a b : ℕ} (hab : a < b)
    (hactive : ∀ t, a ≤ t → t ≤ b → (((safraDRA A).run w t).label v).Nonempty)
    (hga : ((safraDRA A).run w a).green v = true)
    (hgb : ((safraDRA A).run w b).green v = true) :
    ∀ q' ∈ ((safraDRA A).run w b).label v,
      ∃ q₀ ∈ ((safraDRA A).run w a).label v, HasAccSeg A w a b q₀ q' := by
  classical
  set T := (safraDRA A).run w
  have hinv : ∀ d, a + d ≤ b →
      (∀ q ∈ (T (a + d)).label v, ∃ q₀ ∈ (T a).label v, HasSeg A w a (a + d) q₀ q) ∧
      (∀ c, (T (a + d)).parent c = some v → ∀ q ∈ (T (a + d)).label c,
        ∃ q₀ ∈ (T a).label v, HasAccSeg A w a (a + d) q₀ q) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun q hq => ⟨q, hq, hasSeg_refl A w a q⟩, fun c hc => ?_⟩
      exfalso
      cases ha : a with
      | zero =>
        rw [ha] at hga
        rw [show T 0 = safraInit A from safraDRA_run_zero A w, safraInit_green] at hga
        cases hga
      | succ a' =>
        rw [ha] at hga hc
        rw [show T (a' + 1) = safraStep A (T a') (w a') from safraDRA_run_succ A w a',
          safraStep_green, Bool.and_eq_true] at hga
        rw [show T (a' + 1) = safraStep A (T a') (w a') from safraDRA_run_succ A w a',
          safraStep_parent] at hc
        split_ifs at hc with hsc
        · have hmv : v ∈ propAncList (safraStage1 A (T a') (w a')).parent
              (Fintype.card Q + 1) c := by
            rw [propAncList_eq, hc]
            exact mem_ancList_self _ _ _
          have hng := (safraSurvives_eq_true_iff.mp hsc).2 v hmv
          rw [hga.2] at hng
          cases hng
    | succ d ih =>
      intro hle
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set t := a + d
      have ht_valid := isValidSafra_run A w t
      have hv_act : ((T t).label v).Nonempty := hactive t (by omega) (by omega)
      obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _⟩ := stage1_props (A := A) ht_valid (w t)
      have hsucc_eq : a + (d + 1) = t + 1 := by omega
      rw [hsucc_eq]
      have hstep1 : ∀ q' ∈ (safraStage1 A (T t) (w t)).label v,
          ∃ q₀ ∈ (T a).label v, HasSeg A w a (t + 1) q₀ q' := by
        intro q' hq'
        rw [(h1 v hv_act).1, mem_postSet] at hq'
        obtain ⟨q, hqv, htr⟩ := hq'
        obtain ⟨q₀, hq₀, hseg⟩ := ih1 q hqv
        exact ⟨q₀, hq₀, hasSeg_step (by omega) hseg htr⟩
      have hstep2 : ∀ c, (safraStage1 A (T t) (w t)).parent c = some v →
          ∀ q' ∈ (safraStage1 A (T t) (w t)).label c,
            ∃ q₀ ∈ (T a).label v, HasAccSeg A w a (t + 1) q₀ q' := by
        intro c hc q' hq'
        rcases (h2 c v hc).2.2 with ⟨hc_old, hpar_old⟩ | ⟨_, _, _, hlab_new⟩
        · rw [(h1 c hc_old).1, mem_postSet] at hq'
          obtain ⟨q, hqc, htr⟩ := hq'
          obtain ⟨q₀, hq₀, hacc⟩ := ih2 c hpar_old q hqc
          exact ⟨q₀, hq₀, hasAccSeg_step (by omega) hacc htr⟩
        · rw [hlab_new, mem_postSet] at hq'
          obtain ⟨q, hqF, htr⟩ := hq'
          obtain ⟨hqv, hqacc⟩ := mem_labelAccept.mp hqF
          obtain ⟨q₀, hq₀, hseg⟩ := ih1 q hqv
          exact ⟨q₀, hq₀, hasAccSeg_of_hasSeg_accept (by omega) hseg hqacc htr⟩
      refine ⟨fun q' hq' => ?_, fun c hc q' hq' => ?_⟩
      · rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
          safraStep_label] at hq'
        split_ifs at hq' with hs
        · exact hstep1 q' (mem_safraLabel2_iff.mp hq').1
        · simp at hq'
      · rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
          safraStep_parent] at hc
        rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
          safraStep_label] at hq'
        split_ifs at hc with hsc
        · simp only [hsc, ↓reduceIte] at hq'
          exact hstep2 c hc q' (mem_safraLabel2_iff.mp hq').1
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨ih1, ih2⟩ := hinv (b' - a) (by omega)
  have heq : a + (b' - a) = b' := by omega
  rw [heq] at ih1 ih2
  have ht_valid := isValidSafra_run A w b'
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _⟩ := stage1_props (A := A) ht_valid (w b')
  intro q' hq'
  rw [show T (b' + 1) = safraStep A (T b') (w b') from safraDRA_run_succ A w b',
    safraStep_green, Bool.and_eq_true] at hgb
  rw [show T (b' + 1) = safraStep A (T b') (w b') from safraDRA_run_succ A w b',
    safraStep_label, hgb.1] at hq'
  simp only [↓reduceIte] at hq'
  obtain ⟨c, hc_par, hqc⟩ := (safraIsGreen2_eq_true_iff.mp hgb.2).2 q' hq'
  have hqc1 : q' ∈ (safraStage1 A (T b') (w b')).label c := (mem_safraLabel2_iff.mp hqc).1
  rcases (h2 c v hc_par).2.2 with ⟨hc_old, hpar_old⟩ | ⟨_, _, _, hlab_new⟩
  · rw [(h1 c hc_old).1, mem_postSet] at hqc1
    obtain ⟨q, hqc0, htr⟩ := hqc1
    obtain ⟨q₀, hq₀, hacc⟩ := ih2 c hpar_old q hqc0
    exact ⟨q₀, hq₀, hasAccSeg_step (by omega) hacc htr⟩
  · rw [hlab_new, mem_postSet] at hqc1
    obtain ⟨q, hqF, htr⟩ := hqc1
    obtain ⟨hqv, hqacc⟩ := mem_labelAccept.mp hqF
    obtain ⟨q₀, hq₀, hseg⟩ := ih1 q hqv
    exact ⟨q₀, hq₀, hasAccSeg_of_hasSeg_accept (by omega) hseg hqacc htr⟩

private lemma nba_accepts_of_safra_accepts {A : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    (hacc : ωAcceptor.Accepts (safraDRA A) w) : ωAcceptor.Accepts A w := by
  classical
  set T := (safraDRA A).run w
  rw [DRA.accepts_iff, safraDRA_accept] at hacc
  obtain ⟨FG, ⟨v, rfl⟩, hfreq, hev⟩ := hacc
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  have hact_ge : ∀ t ≥ K₀, ((T t).label v).Nonempty := fun t ht =>
    Finset.nonempty_iff_ne_empty.mpr (hK₀ t ht)
  have hnext_green : ∀ k : ℕ, ∃ m > k, (T m).green v = true := fun k => by
    obtain ⟨m, hm, hmg⟩ := Filter.frequently_atTop.mp hfreq (k + 1)
    exact ⟨m, by omega, hmg⟩
  obtain ⟨m0, hm0, hm0g⟩ := Filter.frequently_atTop.mp hfreq K₀
  have hf_ex : ∃ f : ℕ → ℕ, f 0 = m0 ∧ (∀ n, f n < f (n + 1)) ∧
      (∀ n, (T (f n)).green v = true) := by
    let g : ℕ → ℕ := Nat.rec m0 fun _ prev => (hnext_green prev).choose
    refine ⟨g, rfl, fun n => (hnext_green (g n)).choose_spec.1, fun n => ?_⟩
    cases n with
    | zero => exact hm0g
    | succ n => exact (hnext_green (g n)).choose_spec.2
  obtain ⟨f, hf0_eq, hf_lt, hf_green⟩ := hf_ex
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ hf_lt
  have hf_ge : ∀ n, K₀ ≤ f n := fun n =>
    le_trans hm0 (by rw [← hf0_eq]; exact hf_strict.monotone (Nat.zero_le n))
  obtain ⟨seq, hseq_mem, hseq_acc⟩ := konig_finset
    (S := fun n => (T (f n)).label v)
    (hne := fun n => hact_ge (f n) (hf_ge n))
    (R := fun n => HasAccSeg A w (f n) (f (n + 1)))
    (hback := fun n q' hq' =>
      green_to_green_accSeg (hf_lt n) (fun t ht1 _ => hact_ge t (le_trans (hf_ge n) ht1))
        (hf_green n) (hf_green (n + 1)) q' hq')
  obtain ⟨q₀, hq₀, hhead⟩ := reachable_of_mem_label A w (f 0) v (seq 0) (hseq_mem 0)
  let segHead := hhead.choose
  have hsegHead := hhead.choose_spec
  let segBody (n : ℕ) := (hseq_acc n).choose
  have hsegBody (n : ℕ) := (hseq_acc n).choose_spec
  have hloc : ∀ t ≥ f 0, ∃ n, f n ≤ t ∧ t < f (n + 1) := by
    intro t ht
    have hex : ∃ n, t < f (n + 1) := ⟨t, lt_of_le_of_lt (hf_strict.id_le t) (hf_lt t)⟩
    let n := Nat.find hex
    refine ⟨n, ?_, Nat.find_spec hex⟩
    cases hn : n with
    | zero => exact ht
    | succ n' =>
      have hmin := Nat.find_min hex (show n' < n by omega)
      omega
  let runFn : ℕ → Q := fun t =>
    @dite Q (t < f 0) (Nat.decLt t (f 0))
      (fun _ => segHead t)
      (fun h => segBody (hloc t (Nat.le_of_not_lt h)).choose t)
  have hloc_eq : ∀ (n t : ℕ) (ht1 : f n ≤ t), t < f (n + 1) →
      (hloc t (le_trans (hf_strict.monotone (Nat.zero_le n)) ht1)).choose = n := by
    intro n t ht1 ht2
    have hsp := (hloc t (le_trans (hf_strict.monotone (Nat.zero_le n)) ht1)).choose_spec
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hf_strict.monotone (show _ + 1 ≤ n from hlt); omega
    · have := hf_strict.monotone (show n + 1 ≤ _ from hgt); omega
  have hrun_fn_interval : ∀ n t, f n ≤ t → t < f (n + 1) → runFn t = segBody n t := by
    intro n t ht1 ht2
    have hnot : ¬ t < f 0 := by have := hf_strict.monotone (Nat.zero_le n); omega
    simp only [runFn, hnot, ↓reduceDIte]
    rw [hloc_eq n t ht1 ht2]
  have hrun_fn_at_f : ∀ n, runFn (f n) = seq n := fun n => by
    rw [hrun_fn_interval n (f n) (le_refl _) (hf_lt n)]
    exact (hsegBody n).1
  refine ⟨runFn, ⟨?_, ?_⟩, ?_⟩
  · by_cases h0 : 0 < f 0
    · change runFn 0 ∈ A.start
      simp only [runFn, h0, ↓reduceDIte]
      rw [show segHead 0 = q₀ from hsegHead.1]
      exact hq₀
    · have hf0 : f 0 = 0 := by omega
      change runFn 0 ∈ A.start
      rw [← hf0, hrun_fn_at_f 0]
      have hqeq : q₀ = seq 0 :=
        calc q₀ = segHead 0 := hsegHead.1.symm
          _ = segHead (f 0) := congrArg segHead hf0.symm
          _ = seq 0 := hsegHead.2.1
      exact hqeq ▸ hq₀
  · intro t
    change A.Tr (runFn t) (w t) (runFn (t + 1))
    by_cases ht0 : t + 1 < f 0
    · have ht0' : t < f 0 := by omega
      simp only [runFn, ht0', ht0, ↓reduceDIte]
      exact hsegHead.2.2 t (Nat.zero_le t) ht0'
    · by_cases ht0' : t < f 0
      · have heq : t + 1 = f 0 := by omega
        have hrt : runFn t = segHead t := by simp only [runFn, ht0', ↓reduceDIte]
        have hstep := hsegHead.2.2 t (Nat.zero_le t) ht0'
        rw [hrt, heq, hrun_fn_at_f 0]
        rwa [heq, hsegHead.2.1] at hstep
      · obtain ⟨n, hn1, hn2⟩ := hloc t (by omega)
        rw [hrun_fn_interval n t hn1 hn2]
        by_cases hlast : t + 1 < f (n + 1)
        · rw [hrun_fn_interval n (t + 1) (by omega) hlast]
          exact (hsegBody n).2.2.1 t hn1 hn2
        · have heq : t + 1 = f (n + 1) := by omega
          have hstep := (hsegBody n).2.2.1 t hn1 hn2
          rw [heq, hrun_fn_at_f (n + 1)]
          rwa [heq, (hsegBody n).2.1] at hstep
  · rw [Filter.frequently_atTop]
    intro K
    obtain ⟨s, hs1, hs2, hsacc⟩ := (hsegBody K).2.2.2
    refine ⟨s, le_trans (hf_strict.id_le K) hs1, ?_⟩
    change runFn s ∈ A.accept
    rw [hrun_fn_interval K s hs1 hs2]
    exact hsacc

/-- Along any run `ss` of `A` on `w`, `ss t` always belongs to `(T t).label (safraRoot Q)`. -/
private lemma run_mem_root_label {A : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    {ss : ωSequence Q} (hrun : A.Run w ss) (t : ℕ) :
    ss t ∈ ((safraDRA A).run w t).label (safraRoot Q) := by
  classical
  induction t with
  | zero =>
    rw [safraDRA_run_zero, mem_safraInit_label_iff]
    exact ⟨rfl, hrun.start⟩
  | succ t ih =>
    have ht := isValidSafra_run A w t
    obtain ⟨h1, _, hroot_par, hroot_old, _, _, _, _, _, _, _⟩ := stage1_props (A := A) ht (w t)
    set T := (safraDRA A).run w t
    have hlab1 : ss (t + 1) ∈ (safraStage1 A T (w t)).label (safraRoot Q) := by
      rw [(h1 _ ⟨ss t, ih⟩).1, mem_postSet]
      exact ⟨ss t, ih, hrun.trans t⟩
    have hanc_root : ∀ k a, a ∈ ancList (safraStage1 A T (w t)).parent k (safraRoot Q) →
        a = safraRoot Q := by
      intro k
      induction k with
      | zero => intro a ha; rw [ancList_zero] at ha; exact List.mem_singleton.mp ha
      | succ k _ =>
        intro a ha
        rw [mem_ancList_succ_iff] at ha
        rcases ha with rfl | ⟨p, hp, _⟩
        · rfl
        · rw [hroot_par] at hp; cases hp
    have hlab2 : ss (t + 1) ∈ safraLabel2 A T (w t) (safraRoot Q) := by
      rw [mem_safraLabel2_iff]
      refine ⟨hlab1, fun a ha u hu => ?_⟩
      rw [hanc_root _ a ha, hroot_old u] at hu
      cases hu
    have hsurv : safraSurvives A T (w t) (safraRoot Q) = true := by
      rw [safraSurvives_eq_true_iff]
      refine ⟨⟨ss (t + 1), hlab2⟩, fun a ha => ?_⟩
      rw [propAncList_eq, hroot_par] at ha
      simp at ha
    rw [safraDRA_run_succ, safraStep_label, hsurv]
    exact hlab2

/-- Helper for Direction 2: a node containing `ss t` permanently that is never green after `K`
eventually has a fixed child containing `ss t` permanently. -/
private lemma exists_stable_child {A : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    {ss : ωSequence Q} (hrun : A.Run w ss) (hacc : ∃ᶠ k in atTop, ss k ∈ A.accept)
    {v : SafraNode Q} {K : ℕ}
    (hv_mem : ∀ t ≥ K, ss t ∈ ((safraDRA A).run w t).label v)
    (hv_not_green : ∀ t ≥ K, ((safraDRA A).run w t).green v = false) :
    ∃ c K', K ≤ K' ∧ ∀ t ≥ K',
      ((safraDRA A).run w t).parent c = some v ∧ ss t ∈ ((safraDRA A).run w t).label c := by
  classical
  set T := (safraDRA A).run w
  have hchild_step : ∀ t, K ≤ t + 1 →
      ∀ c₀, (safraStage1 A (T t) (w t)).parent c₀ = some v →
        ss (t + 1) ∈ (safraStage1 A (T t) (w t)).label c₀ →
        ∃ c, (T (t + 1)).parent c = some v ∧ ss (t + 1) ∈ (T (t + 1)).label c ∧
          (c = c₀ ∨ (safraStage1 A (T t) (w t)).older c c₀ = true) := by
    intro t ht c₀ hc₀_par hc₀_mem
    have ht_valid := isValidSafra_run A w t
    obtain ⟨_, _, _, _, h4_sib, h4_irrefl, h4_trans, h4_total, ⟨rk, hrk_le, hrk_lt⟩, _, _⟩ :=
      stage1_props (A := A) ht_valid (w t)
    set s1 := safraStage1 A (T t) (w t)
    set B := Fintype.card Q + 1
    have hv_mem' : ss (t + 1) ∈ (safraStep A (T t) (w t)).label v := by
      rw [← safraDRA_run_succ]; exact hv_mem (t + 1) ht
    have hv_ng' : (safraStep A (T t) (w t)).green v = false := by
      rw [← safraDRA_run_succ]; exact hv_not_green (t + 1) ht
    rw [safraStep_label] at hv_mem'
    rw [safraStep_green] at hv_ng'
    have hsurv_v : safraSurvives A (T t) (w t) v = true := by
      cases hs : safraSurvives A (T t) (w t) v <;> simp_all
    have hv_lab2 : ss (t + 1) ∈ safraLabel2 A (T t) (w t) v := by simpa [hsurv_v] using hv_mem'
    have hng_v : safraIsGreen2 A (T t) (w t) v = false := by simpa [hsurv_v] using hv_ng'
    let cand := Finset.univ.filter fun u => s1.parent u = some v ∧ ss (t + 1) ∈ s1.label u
    have hcand_ne : cand.Nonempty :=
      ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_par, hc₀_mem⟩⟩
    obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image cand
      (fun u => (cand.filter fun x => s1.older x u = true).card) hcand_ne
    have hc_spec := (Finset.mem_filter.mp hc_mem).2
    have hc_oldest : ∀ x, s1.older x c = true → ss (t + 1) ∉ s1.label x := by
      intro x hxc hxmem
      obtain ⟨_, p, hpx, hpc⟩ := h4_sib x c hxc
      have hp_eq : p = v := Option.some.inj (hpc.symm.trans hc_spec.1)
      subst hp_eq
      have hx_cand : x ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx, hxmem⟩
      have hssub : (cand.filter fun y => s1.older y x = true) ⊂
          (cand.filter fun y => s1.older y c = true) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, h4_trans y x c hy.2 hxc⟩
        · have hx_in : x ∈ cand.filter fun y => s1.older y c = true :=
            Finset.mem_filter.mpr ⟨hx_cand, hxc⟩
          rw [← heq, Finset.mem_filter] at hx_in
          rw [h4_irrefl x] at hx_in
          cases hx_in.2
      have hlt := Finset.card_lt_card hssub
      have hle := hc_min x hx_cand
      omega
    have hc_lab2 : ss (t + 1) ∈ safraLabel2 A (T t) (w t) c := by
      rw [mem_safraLabel2_iff]
      refine ⟨hc_spec.2, fun a ha x hxa => ?_⟩
      have hst : ancList s1.parent (B + 1) c = ancList s1.parent B c :=
        ancList_stable_of_rank hrk_lt hrk_le B c (Nat.sub_le _ _)
      rw [← hst, mem_ancList_succ_iff] at ha
      rcases ha with rfl | ⟨p, hp, hap⟩
      · exact hc_oldest x hxa
      · have hpv : p = v := Option.some.inj (hp.symm.trans hc_spec.1)
        subst hpv
        exact (mem_safraLabel2_iff.mp hv_lab2).2 a hap x hxa
    have hsurv_c : safraSurvives A (T t) (w t) c = true := by
      rw [safraSurvives_eq_true_iff]
      refine ⟨⟨ss (t + 1), hc_lab2⟩, fun a ha => ?_⟩
      rw [propAncList_eq, hc_spec.1] at ha
      dsimp only at ha
      change a ∈ ancList s1.parent B v at ha
      have hst : ancList s1.parent (B + 1) v = ancList s1.parent B v :=
        ancList_stable_of_rank hrk_lt hrk_le B v (Nat.sub_le _ _)
      rw [← hst, mem_ancList_iff_eq_or_mem_propAncList] at ha
      rcases ha with rfl | ha_prop
      · exact hng_v
      · exact (safraSurvives_eq_true_iff.mp hsurv_v).2 a ha_prop
    have hord_c0 : c = c₀ ∨ s1.older c c₀ = true := by
      by_cases heq : c = c₀
      · exact Or.inl heq
      · rcases h4_total c c₀ v hc_spec.1 hc₀_par heq with h | h
        · exact Or.inr h
        · exact absurd hc₀_mem (hc_oldest c₀ h)
    refine ⟨c, ?_, ?_, hord_c0⟩
    · rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
        safraStep_parent, hsurv_c]
      exact hc_spec.1
    · rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
        safraStep_label, hsurv_c]
      exact hc_lab2
  obtain ⟨s, hsK, hsacc⟩ := Filter.frequently_atTop.mp hacc K
  have hs_child : ∃ c, (T (s + 1)).parent c = some v ∧ ss (s + 1) ∈ (T (s + 1)).label c := by
    have hs_valid := isValidSafra_run A w s
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h7⟩ := stage1_props (A := A) hs_valid (w s)
    have hvs : ss s ∈ (T s).label v := hv_mem s hsK
    have hF : (labelAccept A (T s) v).Nonempty := ⟨ss s, mem_labelAccept.mpr ⟨hvs, hsacc⟩⟩
    obtain ⟨w₀, _, _, hw_par, hw_lab⟩ := h7 v ⟨ss s, hvs⟩ hF
    have hmem : ss (s + 1) ∈ (safraStage1 A (T s) (w s)).label w₀ := by
      rw [hw_lab, mem_postSet]
      exact ⟨ss s, mem_labelAccept.mpr ⟨hvs, hsacc⟩, hrun.trans s⟩
    obtain ⟨c, hcp, hcm, _⟩ := hchild_step s (by omega) w₀ hw_par hmem
    exact ⟨c, hcp, hcm⟩
  have hex_ch : ∀ d : ℕ, ∃ c, (T (s + 1 + d)).parent c = some v ∧
      ss (s + 1 + d) ∈ (T (s + 1 + d)).label c := by
    intro d
    induction d with
    | zero => exact hs_child
    | succ d ih =>
      obtain ⟨c, hcp, hcm⟩ := ih
      set t := s + 1 + d
      have ht_valid := isValidSafra_run A w t
      obtain ⟨h1, _, _, _, _, _, _, _, _, _, _⟩ := stage1_props (A := A) ht_valid (w t)
      have hc_par1 : (safraStage1 A (T t) (w t)).parent c = some v := (h1 c ⟨ss t, hcm⟩).2.trans hcp
      have hc_mem1 : ss (t + 1) ∈ (safraStage1 A (T t) (w t)).label c := by
        rw [(h1 c ⟨ss t, hcm⟩).1, mem_postSet]
        exact ⟨ss t, hcm, hrun.trans t⟩
      obtain ⟨c', hc'p, hc'm, _⟩ := hchild_step t (by omega) c hc_par1 hc_mem1
      exact ⟨c', hc'p, hc'm⟩
  let ch (d : ℕ) : SafraNode Q := (hex_ch d).choose
  have hch_par (d : ℕ) : (T (s + 1 + d)).parent (ch d) = some v := (hex_ch d).choose_spec.1
  have hch_mem (d : ℕ) : ss (s + 1 + d) ∈ (T (s + 1 + d)).label (ch d) := (hex_ch d).choose_spec.2
  have hch_mono : ∀ d : ℕ,
      ch (d + 1) = ch d ∨ (T (s + 1 + d)).older (ch (d + 1)) (ch d) = true := by
    intro d
    set t := s + 1 + d
    have ht_valid := isValidSafra_run A w t
    obtain ⟨h1, _, _, _, _, _, _, _, _, _, _⟩ := stage1_props (A := A) ht_valid (w t)
    have hc_par1 : (safraStage1 A (T t) (w t)).parent (ch d) = some v :=
      (h1 (ch d) ⟨ss t, hch_mem d⟩).2.trans (hch_par d)
    have hc_mem1 : ss (t + 1) ∈ (safraStage1 A (T t) (w t)).label (ch d) := by
      rw [(h1 (ch d) ⟨ss t, hch_mem d⟩).1, mem_postSet]
      exact ⟨ss t, hch_mem d, hrun.trans t⟩
    obtain ⟨c', hc'p, hc'm, hord⟩ := hchild_step t (by omega) (ch d) hc_par1 hc_mem1
    have heq_c' : c' = ch (d + 1) := by
      by_contra hne
      exact Finset.disjoint_left.mp
        ((isValidSafra_run A w (t + 1)).children_disjoint c' (ch (d + 1)) v
          hc'p (hch_par (d + 1)) hne) hc'm (hch_mem (d + 1))
    subst heq_c'
    rcases hord with h | hord1
    · exact Or.inl h
    · exact Or.inr (safraStage1_older_of_old ht_valid (w t) ⟨ss t, hch_mem d⟩ hord1)
  let Φ (d : ℕ) : ℕ := (Finset.univ.filter fun u => (T (s + 1 + d)).older u (ch d) = true).card
  have hΦ_step : ∀ d : ℕ, Φ (d + 1) ≤ Φ d ∧ (ch (d + 1) ≠ ch d → Φ (d + 1) < Φ d) := by
    intro d
    set t := s + 1 + d
    have ht_valid := isValidSafra_run A w t
    have hsub : (Finset.univ.filter fun u => (T (t + 1)).older u (ch (d + 1)) = true) ⊆
        (Finset.univ.filter fun u => (T t).older u (ch d) = true) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hu1 : (safraStage1 A (T t) (w t)).older u (ch (d + 1)) = true := by
        have h' := hu.2
        rw [show T (t + 1) = safraStep A (T t) (w t) from safraDRA_run_succ A w t,
          safraStep_older, Bool.and_eq_true] at h'
        exact h'.2
      have hcd1_old : ((T t).label (ch (d + 1))).Nonempty := by
        rcases hch_mono d with heq | hord
        · exact heq ▸ ⟨ss t, hch_mem d⟩
        · obtain ⟨_, p, hpu, _⟩ := ht_valid.older_siblings _ _ hord
          by_contra h0
          rw [ht_valid.parent_none_of_empty _ h0] at hpu; cases hpu
      have hu_old_ord := safraStage1_older_of_old ht_valid (w t) hcd1_old hu1
      rcases hch_mono d with heq | hord
      · rwa [← heq]
      · exact ht_valid.older_trans u (ch (d + 1)) (ch d) hu_old_ord hord
    refine ⟨Finset.card_le_card hsub, fun hne => ?_⟩
    have hord : (T t).older (ch (d + 1)) (ch d) = true := (hch_mono d).resolve_left hne
    have hssub : (Finset.univ.filter fun u => (T (t + 1)).older u (ch (d + 1)) = true) ⊂
        (Finset.univ.filter fun u => (T t).older u (ch d) = true) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨ch (d + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩, ?_⟩
      rw [Finset.mem_filter]
      rintro ⟨_, hbad⟩
      rw [(isValidSafra_run A w (t + 1)).older_irrefl] at hbad
      cases hbad
    exact Finset.card_lt_card hssub
  have hex_min : ∃ m : ℕ, ∃ d : ℕ, Φ d = m := ⟨Φ 0, 0, rfl⟩
  let m := Nat.find hex_min
  obtain ⟨d₀, hd₀⟩ := Nat.find_spec hex_min
  have hmin : ∀ d, m ≤ Φ d := fun d => Nat.find_min' hex_min ⟨d, rfl⟩
  have hconst : ∀ d ≥ d₀, ch d = ch d₀ := by
    intro d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    induction k with
    | zero => rfl
    | succ k ih =>
      have hΦle : Φ (d₀ + k) ≤ m := by
        have hmono : ∀ r, Φ (d₀ + r) ≤ Φ d₀ := by
          intro r
          induction r with
          | zero => exact le_refl _
          | succ r ihr => exact le_trans (hΦ_step (d₀ + r)).1 ihr
        exact (hmono k).trans hd₀.le
      have heq_step : ch (d₀ + k + 1) = ch (d₀ + k) := by
        by_contra hne
        have hlt := (hΦ_step (d₀ + k)).2 hne
        have hge := hmin (d₀ + k + 1)
        omega
      exact heq_step.trans (ih (Nat.le_add_right d₀ k))
  refine ⟨ch d₀, s + 1 + d₀, by omega, fun t ht => ?_⟩
  have hdt : t = s + 1 + (t - (s + 1)) := by omega
  have hceq := hconst (t - (s + 1)) (by omega)
  rw [hdt, ← hceq]
  exact ⟨hch_par _, hch_mem _⟩

private lemma safra_accepts_of_nba_accepts {A : NA.Buchi Q Symbol} {w : ωSequence Symbol}
    (hacc : ωAcceptor.Accepts A w) : ωAcceptor.Accepts (safraDRA A) w := by
  classical
  obtain ⟨ss, hrun, hinf⟩ := hacc
  set T := (safraDRA A).run w
  by_contra hnot
  have hnot_v : ∀ v : SafraNode Q,
      (∀ᶠ t in atTop, (T t).label v ≠ ∅) → ∀ᶠ t in atTop, (T t).green v = false := by
    intro v hne
    have hnot_pair : ¬ ((∃ᶠ t in atTop, (T t).green v = true) ∧
        (∀ᶠ t in atTop, (T t).label v ≠ ∅)) := fun hpair => by
      apply hnot
      rw [DRA.accepts_iff, safraDRA_accept]
      exact ⟨({ t : SafraState Q | t.green v = true }, { t : SafraState Q | t.label v = ∅ }),
        ⟨v, rfl⟩, hpair.1, hpair.2⟩
    have hnf : ¬ ∃ᶠ t in atTop, (T t).green v = true := fun hf => hnot_pair ⟨hf, hne⟩
    rw [Filter.not_frequently] at hnf
    exact hnf.mono fun t ht => Bool.eq_false_iff.mpr ht
  let Chain (d : ℕ) :=
    { p : (Fin (d + 1) → SafraNode Q) × ℕ //
      (∀ t ≥ p.2, ss t ∈ (T t).label (p.1 (Fin.last d))) ∧
      (∀ t ≥ p.2, ∀ i : Fin d, (T t).parent (p.1 i.succ) = some (p.1 i.castSucc)) }
  let buildChain : (d : ℕ) → Chain d :=
    Nat.rec
      ⟨(fun _ => safraRoot Q, 0),
        ⟨fun t _ => run_mem_root_label hrun t, fun _ _ i => Fin.elim0 i⟩⟩
      fun d prev =>
        let v := prev.1.1 (Fin.last d)
        let K := prev.1.2
        have hv_ne : ∀ᶠ t in atTop, (T t).label v ≠ ∅ :=
          Filter.eventually_atTop.mpr
            ⟨K, fun t ht => Finset.nonempty_iff_ne_empty.mp ⟨ss t, prev.2.1 t ht⟩⟩
        have hv_ng_ev := hnot_v v hv_ne
        let K₁ := max K (Filter.eventually_atTop.mp hv_ng_ev).choose
        have hK₁_mem : ∀ t ≥ K₁, ss t ∈ (T t).label v :=
          fun t ht => prev.2.1 t (le_trans (le_max_left _ _) ht)
        have hK₁_ng : ∀ t ≥ K₁, (T t).green v = false :=
          fun t ht => (Filter.eventually_atTop.mp hv_ng_ev).choose_spec t
            (le_trans (le_max_right _ _) ht)
        have hex := exists_stable_child hrun hinf hK₁_mem hK₁_ng
        let c := hex.choose
        let K' := hex.choose_spec.choose
        have hKK' : K₁ ≤ K' := hex.choose_spec.choose_spec.1
        have hc_spec : ∀ t ≥ K', (T t).parent c = some v ∧ ss t ∈ (T t).label c :=
          hex.choose_spec.choose_spec.2
        let nodes : Fin (d + 2) → SafraNode Q := Fin.snoc prev.1.1 c
        ⟨(nodes, K'),
          ⟨fun t ht => by simpa [nodes, Fin.snoc_last] using (hc_spec t ht).2,
           fun t ht i => by
            have htK : K ≤ t := le_trans (le_max_left _ _) (le_trans hKK' ht)
            by_cases hil : i.val < d
            · let j : Fin d := ⟨i.val, hil⟩
              have h1 : i.castSucc = j.castSucc.castSucc := Fin.ext rfl
              have h2 : i.succ = j.succ.castSucc := Fin.ext rfl
              rw [h1, h2]
              dsimp only [nodes]
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact prev.2.2 t htK j
            · have hi_eq : i = Fin.last d := by
                apply Fin.ext
                simp only [Fin.val_last]
                have := i.isLt
                omega
              subst hi_eq
              have h2 : (Fin.last d).succ = Fin.last (d + 1) := rfl
              rw [h2]
              dsimp only [nodes]
              rw [Fin.snoc_last, Fin.snoc_castSucc]
              exact (hc_spec t ht).1⟩⟩
  set N := Fintype.card Q
  let ch := buildChain N
  let nodes := ch.1.1
  let t := ch.1.2
  have ht_valid := isValidSafra_run A w t
  have hdec : ∀ r, ∀ k (hk : k ≤ N), N - k = r →
      r + 1 ≤ ((T t).label (nodes ⟨k, Nat.lt_succ_of_le hk⟩)).card := by
    intro r
    induction r with
    | zero =>
      intro k hk heq
      have hkN : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = Fin.last N := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [hkN]
      exact Finset.card_pos.mpr ⟨ss t, ch.2.1 t (le_refl t)⟩
    | succ r ih =>
      intro k hk heq
      have hlt : k < N := by omega
      have hprev := ih (k + 1) (Nat.succ_le_of_lt hlt) (by omega)
      have hpar := ch.2.2 t (le_refl t) ⟨k, hlt⟩
      have hcard_lt := Finset.card_lt_card (ht_valid.child_ssubset _ _ hpar)
      change ((T t).label (nodes ⟨k + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)⟩)).card <
        ((T t).label (nodes ⟨k, Nat.lt_succ_of_le hk⟩)).card at hcard_lt
      omega
  have h0 := hdec N 0 (Nat.zero_le N) (Nat.sub_zero N)
  have hle := Finset.card_le_univ ((T t).label (nodes ⟨0, Nat.zero_lt_succ N⟩))
  omega

/-- **Safra's determinization theorem**: `safraDRA A` recognizes the exact same ω-language as the
finite nondeterministic Büchi automaton `A`. -/
theorem safraDRA_language_eq (A : NA.Buchi Q Symbol) :
    ωAcceptor.language (safraDRA A) = ωAcceptor.language A := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωAcceptor.mem_language]
  exact ⟨nba_accepts_of_safra_accepts, safra_accepts_of_nba_accepts⟩

end Correctness

/-! ### Theorem 1: Effective LTL-to-DRA Translation (`main.tex:397-399`) -/

section LTLToDRA

variable {AP S : Type*} [DecidableEq AP]

/-- State space of the DRA constructed for an LTL formula `φ`. -/
abbrev LTLState (φ : LTLFormula AP) := SafraState (VWState φ)

/-- Effective construction of a finite DRA over `2^AP` recognizing `φ.wordLanguage`
(`main.tex:397-399`). -/
noncomputable def ltlToDRA (φ : LTLFormula AP) : DRA (LTLState φ) (Set AP) :=
  safraDRA (vwNBA φ)

/-- The DRA `ltlToDRA φ` recognizes `φ.wordLanguage` over `2^AP`. -/
theorem ltlToDRA_wordLanguage_eq (φ : LTLFormula AP) :
    ωAcceptor.language (ltlToDRA φ) = φ.wordLanguage := by
  rw [ltlToDRA, safraDRA_language_eq, vwNBA_language_eq]

/-- Doubly-exponential upper bound `2 ^ (2 ^ (10 * φ.length))` on the states of `ltlToDRA φ`. -/
theorem card_ltlState_le (φ : LTLFormula AP) :
    Fintype.card (LTLState φ) ≤ 2 ^ (2 ^ (10 * φ.length)) := by
  set n := φ.length
  have hn : 1 ≤ n := φ.length_pos
  have hN : Fintype.card (VWState φ) ≤ (n + 1) * 2 ^ n := card_vwState_le φ
  have h1 : n + 1 ≤ 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hN1 : Fintype.card (VWState φ) + 1 ≤ 2 ^ (2 * n + 1) := by
    calc Fintype.card (VWState φ) + 1
        ≤ (n + 1) * 2 ^ n + 1 := Nat.add_le_add_right hN 1
      _ ≤ 2 ^ n * 2 ^ n + 2 ^ (2 * n) := by
          have hmul : (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
          have hpos : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
          omega
      _ = 2 ^ (2 * n) + 2 ^ (2 * n) := by rw [← pow_add, ← two_mul]
      _ = 2 ^ (2 * n + 1) := by rw [pow_succ, mul_two]
  have hexp : 16 * (Fintype.card (VWState φ) + 1) ^ 2 ≤ 2 ^ (10 * n) := by
    calc 16 * (Fintype.card (VWState φ) + 1) ^ 2
        ≤ 16 * (2 ^ (2 * n + 1)) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hN1 2)
      _ = 2 ^ 4 * 2 ^ (4 * n + 2) := by
          rw [← pow_mul]
          have : (2 * n + 1) * 2 = 4 * n + 2 := by omega
          rw [this]
          norm_num
      _ = 2 ^ (4 * n + 6) := by
          rw [← pow_add]
          congr 1; omega
      _ ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (card_safraState_le (Q := VWState φ)).trans (Nat.pow_le_pow_right (by omega) hexp)

/-- **Theorem 1 (`main.tex:397-399`)**: For every LTL formula `φ` of length `n` over a finite set
`AP` of atomic propositions (with interpretation `interp : AP → Set S`), `ltlToDRA φ` is an
effectively constructed finite DRA over `2^AP` with at most `2 ^ (2 ^ (10 * n))` states such that
`L(A) = L(φ)`. -/
theorem thm_ltl_to_dra (φ : LTLFormula AP) (interp : AP → Set S) :
    Fintype.card (LTLState φ) ≤ 2 ^ (2 ^ (10 * φ.length)) ∧
    (ltlToDRA φ).traceLanguage interp = φ.language interp :=
  ⟨card_ltlState_le φ, DRA.traceLanguage_eq_of_language_eq (ltlToDRA_wordLanguage_eq φ) interp⟩

end LTLToDRA

end Papers.arxiv_2508_07963
