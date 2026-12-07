module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Henzinger, Kaushik Mallik, Pouya
   Sadeghi, Đorđe Žikelić, "Supermartingale Certificates for Quantitative Omega-regular
   Verification and Control", arXiv:2505.18833, https://arxiv.org/abs/2505.18833. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18833.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Product SDS Reduction (Proposition 1)

This module formalizes Proposition 1 (`thm:product`) and the strict-inequality remark following it
in Section 2.2 of Henzinger, Mallik, Sadeghi, and Žikelić (`arXiv:2505.18833`):

- `product_spec_prob_ge_buchi`: Proposition 1 (`thm:product`), showing that for any SDS `S`,
  measurable controller `π`, LDBA `A` accepting specification `φ`, and product controller
  `πProd = (π^𝒮, π^𝒜)` with `π^𝒮 = π`, the probability that `S` under `π` satisfies `φ` is at
  least the probability that the product SDS `S.product A` under `πProd` visits
  `Set.univ ×ˢ A.accept` infinitely often.
- `product_spec_prob_ge_buchi_finiteMemory`: the analogous inequality for general finite-memory
  product controllers `πProd = (π^𝒮, π^𝒜)` where `π^𝒮` may also depend on the LDBA state `q`,
  needed for the control problem in Section 4.
- `fgLDBA_strict_inequality`: the 3-state LDBA example for `F G a` illustrating strict inequality
  when `π^𝒜` resolves nondeterminism suboptimally.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_2505_18833

/-! ## Lifting Paths from `S` to the Product SDS `S.product A` -/

/-- Automaton state sequence induced by a state path `ρ : ℕ → X` and automaton controller
`πAut : X × Q → Q` starting at `q₀` (the second coordinate of `g` in the proof of
Proposition 1). -/
def inducedAutRun {X Q : Type*} (πAut : X × Q → Q) (q₀ : Q) (ρ : ℕ → X) : ℕ → Q
  | 0 => q₀
  | t + 1 => πAut (ρ t, inducedAutRun πAut q₀ ρ t)

@[simp]
theorem inducedAutRun_zero {X Q : Type*} (πAut : X × Q → Q) (q₀ : Q) (ρ : ℕ → X) :
    inducedAutRun πAut q₀ ρ 0 = q₀ := by rfl

@[simp]
theorem inducedAutRun_succ {X Q : Type*} (πAut : X × Q → Q) (q₀ : Q) (ρ : ℕ → X) (t : ℕ) :
    inducedAutRun πAut q₀ ρ (t + 1) = πAut (ρ t, inducedAutRun πAut q₀ ρ t) := by rfl

/-- The path-lifting map `g : (ℕ → X) → (ℕ → X × Q)` from the proof of Proposition 1. -/
def liftPath {X Q : Type*} (πAut : X × Q → Q) (q₀ : Q) (ρ : ℕ → X) : ℕ → X × Q :=
  fun t ↦ (ρ t, inducedAutRun πAut q₀ ρ t)

@[simp]
theorem liftPath_apply {X Q : Type*} (πAut : X × Q → Q) (q₀ : Q) (ρ : ℕ → X) (t : ℕ) :
    liftPath πAut q₀ ρ t = (ρ t, inducedAutRun πAut q₀ ρ t) := by rfl

@[fun_prop]
theorem measurable_inducedAutRun_eval {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    {πAut : X × Q → Q} (hπAut : Measurable πAut) (q₀ : Q) (t : ℕ) :
    Measurable (fun ρ : ℕ → X ↦ inducedAutRun πAut q₀ ρ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact hπAut.comp ((measurable_pi_apply t).prodMk ih)

@[fun_prop]
theorem measurable_liftPath {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    {πAut : X × Q → Q} (hπAut : Measurable πAut) (q₀ : Q) :
    Measurable (liftPath πAut q₀) :=
  measurable_pi_iff.2 fun t ↦
    (measurable_pi_apply t).prodMk (measurable_inducedAutRun_eval hπAut q₀ t)

theorem product_traj_eq_liftPath {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (S : SDS X U W) (A : LDBA Q (Set P)) (L : AtomicLabeling X P)
    (π : X → U) (πProd : ProductController S A L) (hsys : ∀ p, πProd.sysCtrl p = π p.1)
    (x₀ : X) (w : ℕ → W) :
    (S.product A).traj πProd.toFun (x₀, A.qInit) w =
      liftPath πProd.autCtrl A.qInit (S.traj π x₀ w) := by
  funext t
  induction t with
  | zero =>
    simp only [SDS.traj_zero, liftPath_apply, inducedAutRun_zero]
  | succ t ih =>
    simp only [SDS.traj_succ, SDS.product_f, ProductController.toFun_apply, liftPath_apply,
      inducedAutRun_succ] at ih ⊢
    rw [ih, hsys]

theorem product_traj_fst_mem_spec_of_buchi {X U W Q P : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (S : SDS X U W) (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X)
    (hAcc : A.AcceptsSpec L φ) (πProd : ProductController S A L) (x₀ : X) (w : ℕ → W)
    (hb : (S.product A).traj πProd.toFun (x₀, A.qInit) w ∈ buchi (Set.univ ×ˢ A.accept)) :
    (fun t ↦ ((S.product A).traj πProd.toFun (x₀, A.qInit) w t).1) ∈ φ := by
  rw [hAcc.mem_iff]
  refine ⟨⟨fun t ↦ ((S.product A).traj πProd.toFun (x₀, A.qInit) w t).2⟩, ?_, ?_⟩
  · refine ⟨?_, fun t ↦ ?_⟩
    · change ((S.product A).traj πProd.toFun (x₀, A.qInit) w 0).2 ∈ A.start
      rw [SDS.traj_zero, A.start_eq]
      exact Set.mem_singleton A.qInit
    · simp only [AtomicLabeling.word_apply]
      change A.Tr ((S.product A).traj πProd.toFun (x₀, A.qInit) w t).2
        (L.label ((S.product A).traj πProd.toFun (x₀, A.qInit) w t).1)
        ((S.product A).traj πProd.toFun (x₀, A.qInit) w (t + 1)).2
      rw [SDS.traj_succ, SDS.product_f]
      exact πProd.valid_aut
        (((S.product A).traj πProd.toFun (x₀, A.qInit) w t).1)
        (((S.product A).traj πProd.toFun (x₀, A.qInit) w t).2)
  · refine hb.mono fun t ht ↦ ?_
    exact ht.2

theorem preimage_liftPath_buchi_subset_spec {X U W Q P : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Q]
    (S : SDS X U W) (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X)
    (hAcc : A.AcceptsSpec L φ) (πProd : ProductController S A L) :
    liftPath πProd.autCtrl A.qInit ⁻¹' buchi (Set.univ ×ˢ A.accept) ⊆ φ := by
  intro ρ hρ
  rw [hAcc.mem_iff]
  refine ⟨⟨inducedAutRun πProd.autCtrl A.qInit ρ⟩, ?_, ?_⟩
  · refine ⟨?_, fun t ↦ ?_⟩
    · change inducedAutRun πProd.autCtrl A.qInit ρ 0 ∈ A.start
      rw [inducedAutRun_zero, A.start_eq]
      exact Set.mem_singleton A.qInit
    · simp only [AtomicLabeling.word_apply]
      change A.Tr (inducedAutRun πProd.autCtrl A.qInit ρ t) (L.label (ρ t))
        (inducedAutRun πProd.autCtrl A.qInit ρ (t + 1))
      rw [inducedAutRun_succ]
      exact πProd.valid_aut (ρ t) (inducedAutRun πProd.autCtrl A.qInit ρ t)
  · refine hρ.mono fun t ht ↦ ?_
    exact ht.2

/-! ## Proposition 1 (`thm:product`) -/

/-- **Proposition 1 (`thm:product`)**: For an SDS `S`, measurable controller `π`, specification `φ`
accepted by LDBA `A` via atomic labeling `L`, and product controller `πProd = (π^𝒮, π^𝒜)` with
`π^𝒮 = π`, for every initial state `x₀`,
`ℙ^{𝒮, π}_{x₀}[φ] ≥ ℙ^{𝒮^×, π^×}_{(x₀, q_init)}[Büchi(𝒳 × ℱ)]`. -/
theorem product_spec_prob_ge_buchi {X U W Q P : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    (S : SDS X U W) {π : X → U} (hπ : Measurable π)
    (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X) (hAcc : A.AcceptsSpec L φ)
    (πProd : ProductController S A L) (hsys : ∀ p : X × Q, πProd.sysCtrl p = π p.1) (x₀ : X) :
    productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ≤ S.pathMeasure π x₀ φ := by
  have hBuchiMeas : MeasurableSet (buchi (Set.univ ×ˢ A.accept : Set (X × Q))) :=
    measurableSet_buchi (MeasurableSet.univ.prod MeasurableSet.of_discrete)
  have hPreMeas : MeasurableSet
      (liftPath πProd.autCtrl A.qInit ⁻¹' buchi (Set.univ ×ˢ A.accept)) :=
    hBuchiMeas.preimage (measurable_liftPath πProd.measurable_autCtrl A.qInit)
  calc
    productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept))
      = S.disturbanceLaw
          ((S.product A).traj πProd.toFun (x₀, A.qInit) ⁻¹' buchi (Set.univ ×ˢ A.accept)) :=
        productPathMeasure_apply S A L πProd x₀ hBuchiMeas
    _ = S.disturbanceLaw
          (S.traj π x₀ ⁻¹' (liftPath πProd.autCtrl A.qInit ⁻¹' buchi (Set.univ ×ˢ A.accept))) := by
        congr 1
        ext w
        simp only [Set.mem_preimage, product_traj_eq_liftPath S A L π πProd hsys x₀ w]
    _ = S.pathMeasure π x₀ (liftPath πProd.autCtrl A.qInit ⁻¹' buchi (Set.univ ×ˢ A.accept)) :=
        (S.pathMeasure_apply hπ x₀ hPreMeas).symm
    _ ≤ S.pathMeasure π x₀ φ :=
        measure_mono (preimage_liftPath_buchi_subset_spec S A L φ hAcc πProd)

/-- Finite-memory generalization of Proposition 1: for any product controller `πProd = (π^𝒮, π^𝒜)`
(where `π^𝒮` may depend on the automaton state `q`), the marginal path probability of `φ` is at
least the product Büchi probability `ℙ^{𝒮^×, π^×}_{(x₀, q_init)}[Büchi(𝒳 × ℱ)]`. -/
theorem product_spec_prob_ge_buchi_finiteMemory {X U W Q P : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    (S : SDS X U W) (A : LDBA Q (Set P)) (L : AtomicLabeling X P) (φ : Spec X)
    (hAcc : A.AcceptsSpec L φ) (πProd : ProductController S A L) (x₀ : X) :
    productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept)) ≤
      finiteMemoryPathMeasure S A L πProd x₀ φ := by
  have hBuchiMeas : MeasurableSet (buchi (Set.univ ×ˢ A.accept : Set (X × Q))) :=
    measurableSet_buchi (MeasurableSet.univ.prod MeasurableSet.of_discrete)
  have hfst : Measurable (fun ρ : ℕ → X × Q ↦ fun t ↦ (ρ t).1) :=
    measurable_pi_iff.2 fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have htraj := (S.product A).measurable_traj πProd.measurable_toFun (x₀, A.qInit)
  calc
    productPathMeasure S A L πProd x₀ (buchi (Set.univ ×ˢ A.accept))
      = S.disturbanceLaw
          ((S.product A).traj πProd.toFun (x₀, A.qInit) ⁻¹' buchi (Set.univ ×ˢ A.accept)) :=
        productPathMeasure_apply S A L πProd x₀ hBuchiMeas
    _ ≤ S.disturbanceLaw
          (((fun ρ : ℕ → X × Q ↦ fun t ↦ (ρ t).1) ∘
            (S.product A).traj πProd.toFun (x₀, A.qInit)) ⁻¹' φ) := by
        refine measure_mono fun w hw ↦ ?_
        exact product_traj_fst_mem_spec_of_buchi S A L φ hAcc πProd x₀ w hw
    _ ≤ finiteMemoryPathMeasure S A L πProd x₀ φ := by
        rw [finiteMemoryPathMeasure_eq_map]
        exact Measure.le_map_apply (hfst.comp htraj).aemeasurable φ

/-! ## Strictness Example for Proposition 1 (`F G a`, Section 2.2) -/

/-- Three-state LDBA for `F G a` over a single atomic proposition `Unit` (Section 2.2):
`0` is initial (nondeterministic), `1` is accepting (deterministic), `2` is a rejecting sink. -/
def fgLDBA : LDBA (Fin 3) (Set Unit) where
  Tr q σ q' :=
    match q with
    | ⟨0, _⟩ => (() ∈ σ ∧ (q' = 0 ∨ q' = 1)) ∨ (() ∉ σ ∧ q' = 0)
    | ⟨1, _⟩ => (() ∈ σ ∧ q' = 1) ∨ (() ∉ σ ∧ q' = 2)
    | ⟨2, _⟩ => q' = 2
  start := {0}
  accept := {1}
  qInit := 0
  start_eq := rfl
  nondetStates := {0}
  detStates := {1, 2}
  partition_union := by
    ext q
    fin_cases q <;> simp
  partition_disjoint := by
    rw [Set.disjoint_left]
    intro q h0 h12
    fin_cases q <;> simp at h0 h12
  det_existsUnique := by
    intro q hq σ
    fin_cases q
    · simp at hq
    · by_cases hσ : () ∈ σ
      · refine ⟨1, Or.inl ⟨hσ, rfl⟩, fun q' hq' ↦ ?_⟩
        rcases hq' with ⟨_, rfl⟩ | ⟨hn, _⟩
        · rfl
        · exact absurd hσ hn
      · refine ⟨2, Or.inr ⟨hσ, rfl⟩, fun q' hq' ↦ ?_⟩
        rcases hq' with ⟨hp, _⟩ | ⟨_, rfl⟩
        · exact absurd hp hσ
        · rfl
    · exact ⟨2, rfl, fun q' hq' ↦ hq'⟩
  det_closed := by
    intro q hq σ q' htr
    fin_cases q
    · simp at hq
    · rcases htr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · rw [htr]
      simp
  total := by
    intro q σ
    fin_cases q
    · by_cases hσ : () ∈ σ
      · exact ⟨0, Or.inl ⟨hσ, Or.inl rfl⟩⟩
      · exact ⟨0, Or.inr ⟨hσ, rfl⟩⟩
    · by_cases hσ : () ∈ σ
      · exact ⟨1, Or.inl ⟨hσ, rfl⟩⟩
      · exact ⟨2, Or.inr ⟨hσ, rfl⟩⟩
    · exact ⟨2, rfl⟩

/-- Atomic labeling for the predicate `x ≥ 0` on `ℝ`. -/
def nonnegLabeling : AtomicLabeling ℝ Unit :=
  ⟨fun _ x ↦ x, fun _ ↦ measurable_id⟩

/-- Trivial deterministic SDS staying at `0 ∈ ℝ` used to exhibit strict inequality in
Proposition 1. -/
def zeroConstSDS : SDS ℝ Unit Unit :=
  ⟨Measure.dirac (), inferInstance, fun _ _ _ ↦ 0, measurable_const, {0},
    MeasurableSet.singleton 0⟩

/-- Suboptimal automaton controller for `fgLDBA` that always stays at `q₀` (Section 2.2). -/
def fgWaitController : ProductController zeroConstSDS fgLDBA nonnegLabeling where
  sysCtrl _ := ()
  autCtrl p := if p.2 = 0 then 0 else if p.2 = 1 ∧ 0 ≤ p.1 then 1 else 2
  measurable_sysCtrl := measurable_const
  measurable_autCtrl :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
      (Measurable.ite
        ((measurableSet_eq_fun measurable_snd measurable_const).inter
          (measurableSet_le measurable_const measurable_fst))
        measurable_const measurable_const)
  valid_aut x q := by
    fin_cases q
    · by_cases hx : 0 ≤ x
      · left
        exact ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hx, Or.inl rfl⟩
      · right
        exact ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hx, rfl⟩
    · by_cases hx : 0 ≤ x
      · left
        refine ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hx, ?_⟩
        simp [hx]
      · right
        refine ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hx, ?_⟩
        simp [hx]
    · exact rfl

/-- `fgLDBA` accepts the specification `F G (x ≥ 0)` over `ℝ`. -/
theorem fgLDBA_acceptsSpec :
    fgLDBA.AcceptsSpec nonnegLabeling (eventually (always (stateSpec {x : ℝ | 0 ≤ x}))) := by
  rw [LDBA.acceptsSpec_iff]
  intro ρ
  constructor
  · rintro ⟨k, hk⟩
    let ss : Cslib.ωSequence (Fin 3) := ⟨fun t ↦ if t ≤ k then 0 else 1⟩
    refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
    · change ss 0 ∈ ({0} : Set (Fin 3))
      simp [ss]
    · intro t
      simp only [AtomicLabeling.word_apply]
      by_cases ht : t < k
      · have hle1 : t ≤ k := le_of_lt ht
        have hle2 : t + 1 ≤ k := ht
        have hs1 : ss t = 0 := by simp [ss, hle1]
        have hs2 : ss (t + 1) = 0 := by simp [ss, hle2]
        rw [hs1, hs2]
        by_cases hρ : 0 ≤ ρ t
        · exact Or.inl ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hρ,
            Or.inl rfl⟩
        · exact Or.inr ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hρ, rfl⟩
      · by_cases hteq : t = k
        · subst hteq
          have hρ : 0 ≤ ρ t := by
            have := hk 0
            simpa [mem_stateSpec_iff] using this
          have hs1 : ss t = 0 := by simp [ss]
          have hs2 : ss (t + 1) = 1 := by simp [ss]
          rw [hs1, hs2]
          exact Or.inl ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hρ,
            Or.inr rfl⟩
        · have hgt : k < t := lt_of_le_of_ne (not_lt.1 ht) (Ne.symm hteq)
          have hnot1 : ¬ t ≤ k := not_le.2 hgt
          have hnot2 : ¬ t + 1 ≤ k := not_le.2 (lt_trans hgt (Nat.lt_succ_self t))
          have hρ : 0 ≤ ρ t := by
            have := hk (t - k)
            simpa [mem_stateSpec_iff, Nat.sub_add_cancel (le_of_lt hgt)] using this
          have hs1 : ss t = 1 := by simp [ss, hnot1]
          have hs2 : ss (t + 1) = 1 := by simp [ss, hnot2]
          rw [hs1, hs2]
          exact Or.inl ⟨by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hρ, rfl⟩
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (k + 1), le_max_left N (k + 1), ?_⟩
      have hnot : ¬ max N (k + 1) ≤ k := by omega
      change ss (max N (k + 1)) ∈ ({1} : Set (Fin 3))
      simp [ss, hnot]
  · rintro ⟨ss, hrun, hfreq⟩
    obtain ⟨m, _, hm⟩ := Filter.frequently_atTop.1 hfreq 0
    have hm1 : ss m = 1 := by simpa [fgLDBA] using hm
    have hstay2 : ∀ t, ss t = 2 → ∀ j, ss (t + j) = 2 := by
      intro t ht j
      induction j with
      | zero => simpa using ht
      | succ j ih =>
        have htr := hrun.trans (t + j)
        simp only [AtomicLabeling.word_apply] at htr
        rw [ih] at htr
        exact htr
    have hno2 : ∀ t, ss t ≠ 2 := by
      intro t ht2
      obtain ⟨r, hrt, hracc⟩ := Filter.frequently_atTop.1 hfreq t
      have hr2 : ss r = 2 := by
        have := hstay2 t ht2 (r - t)
        rwa [Nat.add_sub_cancel' hrt] at this
      have hr1 : ss r = 1 := by simpa [fgLDBA] using hracc
      rw [hr2] at hr1
      exact absurd hr1 (by decide)
    have hall : ∀ j, ss (m + j) = 1 ∧ 0 ≤ ρ (m + j) := by
      intro j
      induction j with
      | zero =>
        have htr := hrun.trans m
        simp only [AtomicLabeling.word_apply] at htr
        rw [hm1] at htr
        rcases htr with ⟨hmem, _⟩ | ⟨_, h2⟩
        · exact ⟨by simpa using hm1,
            by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hmem⟩
        · exact absurd h2 (hno2 (m + 1))
      | succ j ih =>
        have htr := hrun.trans (m + j)
        simp only [AtomicLabeling.word_apply] at htr
        rw [ih.1] at htr
        have hnext1 : ss (m + (j + 1)) = 1 := by
          rcases htr with ⟨_, h1⟩ | ⟨hnot, _⟩
          · simpa [Nat.add_assoc] using h1
          · exact absurd (by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using ih.2) hnot
        have htr' := hrun.trans (m + (j + 1))
        simp only [AtomicLabeling.word_apply] at htr'
        rw [hnext1] at htr'
        rcases htr' with ⟨hmem, _⟩ | ⟨_, h2⟩
        · exact ⟨hnext1, by simpa [nonnegLabeling, AtomicLabeling.mem_label_iff] using hmem⟩
        · exact absurd h2 (hno2 (m + (j + 1) + 1))
    refine ⟨m, fun k ↦ ?_⟩
    change 0 ≤ ρ (0 + k + m)
    rw [zero_add, Nat.add_comm]
    exact (hall k).2

/-- Strict-inequality witness for Proposition 1 (Section 2.2): on `zeroConstSDS` with
specification `F G (x ≥ 0)` and `fgLDBA`, the controller `fgWaitController` yields product Büchi
probability `0` strictly below the true specification probability `1`. -/
theorem fgLDBA_strict_inequality :
    productPathMeasure zeroConstSDS fgLDBA nonnegLabeling fgWaitController 0
        (buchi (Set.univ ×ˢ fgLDBA.accept)) <
      zeroConstSDS.pathMeasure (fun _ ↦ ()) 0
        (eventually (always (stateSpec {x : ℝ | 0 ≤ x}))) := by
  have hLHS : productPathMeasure zeroConstSDS fgLDBA nonnegLabeling fgWaitController 0
      (buchi (Set.univ ×ˢ fgLDBA.accept)) = 0 := by
    have hBuchiMeas : MeasurableSet (buchi (Set.univ ×ˢ fgLDBA.accept : Set (ℝ × Fin 3))) :=
      measurableSet_buchi (MeasurableSet.univ.prod MeasurableSet.of_discrete)
    rw [productPathMeasure_apply zeroConstSDS fgLDBA nonnegLabeling fgWaitController 0 hBuchiMeas]
    have hempty : ((zeroConstSDS.product fgLDBA).traj fgWaitController.toFun (0, fgLDBA.qInit) ⁻¹'
        buchi (Set.univ ×ˢ fgLDBA.accept)) = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      have hzero : ∀ t,
          ((zeroConstSDS.product fgLDBA).traj fgWaitController.toFun (0, fgLDBA.qInit) w t).2 =
            0 := by
        intro t
        induction t with
        | zero =>
          rw [SDS.traj_zero]
          rfl
        | succ t ih =>
          rw [SDS.traj_succ, SDS.product_f]
          change (if ((zeroConstSDS.product fgLDBA).traj fgWaitController.toFun
              (0, fgLDBA.qInit) w t).2 = 0 then 0 else _) = 0
          rw [ih]
          rfl
      intro hb
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.1 hb 0
      have h1 :
          ((zeroConstSDS.product fgLDBA).traj fgWaitController.toFun (0, fgLDBA.qInit) w t).2 =
            1 := by
        simpa [fgLDBA] using ht.2
      rw [hzero t] at h1
      exact absurd h1 (by decide)
    rw [hempty, measure_empty]
  have hRHS : zeroConstSDS.pathMeasure (fun _ ↦ ()) 0
      (eventually (always (stateSpec {x : ℝ | 0 ≤ x}))) = 1 := by
    have hφMeas : MeasurableSet (eventually (always (stateSpec {x : ℝ | 0 ≤ x}))) := by
      have hsub : eventually (always (stateSpec {x : ℝ | 0 ≤ x})) =
          ⋃ k : ℕ, ⋂ m : ℕ, (fun ρ : ℕ → ℝ ↦ ρ (m + k)) ⁻¹' {x : ℝ | 0 ≤ x} := by
        ext ρ
        simp [mem_eventually_iff, mem_always_iff, mem_stateSpec_iff]
      rw [hsub]
      refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun m ↦ ?_
      exact (measurableSet_le measurable_const measurable_id).preimage (measurable_pi_apply (m + k))
    rw [zeroConstSDS.pathMeasure_apply measurable_const 0 hφMeas]
    have huniv : zeroConstSDS.traj (fun _ ↦ ()) 0 ⁻¹'
        eventually (always (stateSpec {x : ℝ | 0 ≤ x})) = Set.univ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨0, fun k ↦ ?_⟩
      change 0 ≤ zeroConstSDS.traj (fun _ ↦ ()) 0 w (0 + k + 0)
      cases k with
      | zero => simp [zeroConstSDS]
      | succ k => simp [zeroConstSDS]
    rw [huniv, measure_univ]
  rw [hLHS, hRHS]
  exact zero_lt_one

end Papers.arxiv_2505_18833

end
