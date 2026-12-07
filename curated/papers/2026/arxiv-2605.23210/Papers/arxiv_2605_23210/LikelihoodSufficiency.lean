module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2605_23210.Defs

/-!
# Likelihood Factorization, Sufficiency, and Rao–Blackwellization for DED Processes

Formalizes Section 2.3 of Jorgensen and Johnson (`arXiv:2605.23210v1`, L287–340): causal tail
independence (`ded_indep_finiteHorizonObs_Z_tail`, `ded_indep_obsPrefix_Z_tail`,
`ded_indep_obsPrefix_Z`), likelihood factorization (`gatingPathWeight`, `bernoulliPathFactor`,
`ded_finiteHorizon_factorization`, `ded_log_finiteHorizon_eq_phaseLogLik`), sufficiency of
`phaseCounts K T` (`sufficientLikelihoodFactor`, `phaseCounts_sufficient`), `θ`-independent
Rao–Blackwellization (`raoBlackwellPhaseSummary`, `raoBlackwellEstimator`,
`raoBlackwell_phaseCounts`), and the free-running phase-count relation (`freeRunning_deadTime`,
`freeRunning_phaseActiveCount_sub_eq_O1`). All declarations reside inside
`namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Path Factors, Sufficient Factor, and Rao–Blackwell Summary -/

/-- The `θ`-independent gating product `∏_{t=0}^{T-1} π_t(g_t ∣ x_{0:t-1})` along a finite path
`x : Fin T → Bool × Bool` (`eq:factorization`). -/
def gatingPathWeight (T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin T → Bool × Bool) : ℝ :=
  ∏ t : Fin T, gatingKernel Φ t (fun s : Fin t ↦ x ⟨s.1, s.isLt.trans t.isLt⟩) (x t).1

/-- Definitional equality for `gatingPathWeight`. -/
theorem gatingPathWeight_def (T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) :
    gatingPathWeight T Φ = fun x ↦ ∏ t : Fin T,
      gatingKernel Φ t (fun s : Fin t ↦ x ⟨s.1, s.isLt.trans t.isLt⟩) (x t).1 := by rfl

@[simp, grind =]
theorem gatingPathWeight_apply (T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin T → Bool × Bool) : gatingPathWeight T Φ x = ∏ t : Fin T,
      gatingKernel Φ t (fun s : Fin t ↦ x ⟨s.1, s.isLt.trans t.isLt⟩) (x t).1 := by rfl

theorem gatingPathWeight_zero (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin 0 → Bool × Bool) : gatingPathWeight 0 Φ x = 1 := by
  rw [gatingPathWeight_apply, Fin.prod_univ_zero]

theorem gatingPathWeight_succ {T : ℕ} (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin (T + 1) → Bool × Bool) :
    gatingPathWeight (T + 1) Φ x = gatingPathWeight T Φ (fun s : Fin T ↦ x s.castSucc) *
      gatingKernel Φ T (fun s : Fin T ↦ x s.castSucc) (x (Fin.last T)).1 := by
  rw [gatingPathWeight_apply, gatingPathWeight_apply, Fin.prod_univ_castSucc]; rfl

theorem gatingPathWeight_nonneg (T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin T → Bool × Bool) : 0 ≤ gatingPathWeight T Φ x :=
  (gatingPathWeight_apply T Φ x).symm ▸ Finset.prod_nonneg fun t _ ↦ gatingKernel_nonneg Φ t _ _

theorem gatingPathWeight_le_one (T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (x : Fin T → Bool × Bool) : gatingPathWeight T Φ x ≤ 1 :=
  (gatingPathWeight_apply T Φ x).symm ▸ Finset.prod_le_one₀
    (fun t _ ↦ gatingKernel_nonneg Φ t _ _) fun t _ ↦ gatingKernel_le_one Φ t _ _

/-- The `θ`-dependent Bernoulli likelihood product
`∏_{t=0}^{T-1} [p_t(θ)^{y_t} (1 - p_t(θ))^{1 - y_t}]^{g_t}` (`eq:factorization`). -/
def bernoulliPathFactor {Θ' : Type*} (K T : ℕ) (p : Θ' → Fin K → ℝ)
    (x : Fin T → Bool × Bool) (θ : Θ') : ℝ :=
  if hK : 0 < K then ∏ t : Fin T, if (x t).1 then if (x t).2 then p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    else 1 - p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩ else 1 else 1

/-- Definitional equality for `bernoulliPathFactor`. -/
theorem bernoulliPathFactor_def {Θ' : Type*} (K T : ℕ) (p : Θ' → Fin K → ℝ) :
    bernoulliPathFactor K T p = fun x θ ↦ if hK : 0 < K then ∏ t : Fin T, if (x t).1 then
      if (x t).2 then p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      else 1 - p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩ else 1 else 1 := by rfl

theorem bernoulliPathFactor_apply {Θ' : Type*} {K T : ℕ} (hK : 0 < K)
    (p : Θ' → Fin K → ℝ) (x : Fin T → Bool × Bool) (θ : Θ') :
    bernoulliPathFactor K T p x θ = ∏ t : Fin T, if (x t).1 then
      if (x t).2 then p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
      else 1 - p θ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩ else 1 := by simp [bernoulliPathFactor_def, hK]

@[simp]
theorem bernoulliPathFactor_zero_horizon {Θ' : Type*} (K : ℕ) (p : Θ' → Fin K → ℝ)
    (x : Fin 0 → Bool × Bool) (θ : Θ') : bernoulliPathFactor K 0 p x θ = 1 := by
  rw [bernoulliPathFactor_def]; split_ifs <;> simp

theorem bernoulliPathFactor_succ {Θ' : Type*} {K T : ℕ} (hK : 0 < K)
    (p : Θ' → Fin K → ℝ) (x : Fin (T + 1) → Bool × Bool) (θ : Θ') :
    bernoulliPathFactor K (T + 1) p x θ =
      bernoulliPathFactor K T p (fun s : Fin T ↦ x s.castSucc) θ *
        (if (x (Fin.last T)).1 then if (x (Fin.last T)).2 then p θ ⟨T % K, Nat.mod_lt T hK⟩
          else 1 - p θ ⟨T % K, Nat.mod_lt T hK⟩ else 1) := by
  rw [bernoulliPathFactor_apply hK, bernoulliPathFactor_apply hK, Fin.prod_univ_castSucc]; rfl

theorem bernoulliPathFactor_nonneg {Θ' : Type*} {K T : ℕ} {p : Θ' → Fin K → ℝ} {θ : Θ'}
    (hp : ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1) (x : Fin T → Bool × Bool) :
    0 ≤ bernoulliPathFactor K T p x θ := by
  by_cases hK : 0 < K
  · rw [bernoulliPathFactor_apply hK]; refine Finset.prod_nonneg fun t _ ↦ ?_
    split_ifs <;> [exact (hp _).1; exact sub_nonneg.mpr (hp _).2; exact zero_le_one]
  · simp [bernoulliPathFactor_def, hK]

theorem bernoulliPathFactor_pos {Θ' : Type*} {K T : ℕ} {p : Θ' → Fin K → ℝ} {θ : Θ'}
    (hp : ∀ r : Fin K, p θ r ∈ Set.Ioo (0 : ℝ) 1) (x : Fin T → Bool × Bool) :
    0 < bernoulliPathFactor K T p x θ := by
  by_cases hK : 0 < K
  · rw [bernoulliPathFactor_apply hK]; refine Finset.prod_pos fun t _ ↦ ?_
    split_ifs <;> [exact (hp _).1; exact sub_pos.mpr (hp _).2; exact zero_lt_one]
  · simp [bernoulliPathFactor_def, hK]

/-- Grouping the Bernoulli likelihood factor on a feasible path `x` by phase `r : Fin K`
(`eq:phase_counts`, `eq:phase_loglikelihood_intro`). -/
theorem bernoulliPathFactor_eq_prod_phaseCounts {Θ' : Type*} {K T : ℕ}
    {p : Θ' → Fin K → ℝ} {x : Fin T → Bool × Bool} (hx : IsFeasiblePath T x) (θ : Θ') :
    bernoulliPathFactor K T p x θ = ∏ r : Fin K, p θ r ^ phaseDetectCount K T x r *
      (1 - p θ r) ^ (phaseActiveCount K T x r - phaseDetectCount K T x r) := by
  by_cases hK : 0 < K
  · rw [bernoulliPathFactor_apply hK]
    let g : Fin T → Fin K := fun t ↦ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hmod : ∀ t : Fin T, g t = r ↔ t.1 % K = r.1 := fun _ ↦ Fin.ext_iff
    have hsplit : ∏ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
          (if (x t).1 then if (x t).2 then p θ (g t) else 1 - p θ (g t) else 1) =
        (∏ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r), if (x t).2 then p θ r else 1) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin T ↦ g t = r),
          if (x t).1 && !(x t).2 then 1 - p θ r else 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_filter.mp ht).2]; cases hg1 : (x t).1 <;> cases hy2 : (x t).2
      · simp
      · exact absurd hy2 (by rw [(isFeasiblePath_iff T x).mp hx t hg1]; decide)
      · simp
      · simp
    have hcard_det : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).2 = true)).card =
        phaseDetectCount K T x r := by
      rw [phaseDetectCount_apply, Finset.card_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [hmod t]
    have hcard_miss : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧
          ((x t).1 && !(x t).2) = true)).card =
        phaseActiveCount K T x r - phaseDetectCount K T x r := by
      have hsum := Finset.card_filter_add_card_filter_not (fun t : Fin T ↦ (x t).2 = true)
        (s := Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true))
      have h1 : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).filter
          (fun t ↦ (x t).2 = true) = Finset.univ.filter (fun t ↦ g t = r ∧ (x t).2 = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun ⟨hg, hy⟩ ↦ ⟨⟨hg, Bool.eq_true_of_not_eq_false
          fun hf ↦ Bool.false_ne_true (((isFeasiblePath_iff T x).mp hx t hf).symm.trans hy)⟩, hy⟩⟩
      have h2 : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).filter
          (fun t ↦ ¬ (x t).2 = true) = Finset.univ.filter (fun t : Fin T ↦ g t = r ∧
            ((x t).1 && !(x t).2) = true) := by
        ext t; simp [Bool.and_eq_true, Bool.not_eq_true, and_assoc]
      have hact : (Finset.univ.filter (fun t : Fin T ↦ g t = r ∧ (x t).1 = true)).card =
          phaseActiveCount K T x r := by
        rw [phaseActiveCount_apply, Finset.card_filter]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [hmod t]
      rw [h1, h2, hact] at hsum; omega
    rw [hsplit, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_filter, hcard_det, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_filter, hcard_miss]
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK; subst hK0; simp [bernoulliPathFactor_def]

/-- Sufficient-statistic likelihood factor `g_θ(H_T)` in the Neyman–Fisher factorization
`∏_{r=0}^{K-1} p_r(θ)^{S_r} (1 - p_r(θ))^{N_r - S_r}` (`prop:suff_active`). -/
def sufficientLikelihoodFactor {Θ' : Type*} (K : ℕ) (p : Θ' → Fin K → ℝ)
    (h : Fin K → ℕ × ℕ) (θ : Θ') : ℝ :=
  ∏ r : Fin K, p θ r ^ (h r).2 * (1 - p θ r) ^ ((h r).1 - (h r).2)

/-- Definitional equality for `sufficientLikelihoodFactor`. -/
theorem sufficientLikelihoodFactor_def {Θ' : Type*} (K : ℕ) (p : Θ' → Fin K → ℝ) :
    sufficientLikelihoodFactor K p = fun h θ ↦
      ∏ r : Fin K, p θ r ^ (h r).2 * (1 - p θ r) ^ ((h r).1 - (h r).2) := by rfl

@[simp, grind =]
theorem sufficientLikelihoodFactor_apply {Θ' : Type*} (K : ℕ) (p : Θ' → Fin K → ℝ)
    (h : Fin K → ℕ × ℕ) (θ : Θ') : sufficientLikelihoodFactor K p h θ =
      ∏ r : Fin K, p θ r ^ (h r).2 * (1 - p θ r) ^ ((h r).1 - (h r).2) := by rfl

theorem sufficientLikelihoodFactor_nonneg {Θ' : Type*} {K : ℕ} {p : Θ' → Fin K → ℝ} {θ : Θ'}
    (hp : ∀ r : Fin K, p θ r ∈ Set.Icc (0 : ℝ) 1) (h : Fin K → ℕ × ℕ) :
    0 ≤ sufficientLikelihoodFactor K p h θ :=
  (sufficientLikelihoodFactor_apply K p h θ).symm ▸ Finset.prod_nonneg fun r _ ↦
    mul_nonneg (pow_nonneg (hp r).1 _) (pow_nonneg (sub_nonneg.mpr (hp r).2) _)

/-- Neyman–Fisher factorization of `bernoulliPathFactor` through `phaseCounts` on feasible paths
(`prop:suff_active`). -/
theorem bernoulliPathFactor_eq_sufficientLikelihoodFactor {Θ' : Type*} {K T : ℕ}
    {p : Θ' → Fin K → ℝ} {x : Fin T → Bool × Bool} (hx : IsFeasiblePath T x) (θ : Θ') :
    bernoulliPathFactor K T p x θ = sufficientLikelihoodFactor K p (phaseCounts K T x) θ := by
  rw [bernoulliPathFactor_eq_prod_phaseCounts hx θ, sufficientLikelihoodFactor_apply]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [phaseCounts_apply]

/-- `θ`-independent conditional summary of `δ` given `phaseCounts K T x = h_val`, averaging `δ x`
over feasible paths with `phaseCounts K T x = h_val` weighted by `gatingPathWeight T Φ x` when
positive, and `0` otherwise. -/
def raoBlackwellPhaseSummary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (δ : (Fin T → Bool × Bool) → E) (h_val : Fin K → ℕ × ℕ) : E :=
  let W : ℝ := ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x)
    (Classical.propDecidable _) (gatingPathWeight T Φ x) 0
  if 0 < W then W⁻¹ • ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
    IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x • δ x) 0 else 0

/-- Definitional equality for `raoBlackwellPhaseSummary`. -/
theorem raoBlackwellPhaseSummary_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (δ : (Fin T → Bool × Bool) → E) :
    raoBlackwellPhaseSummary K T Φ δ = fun h_val ↦
      let W : ℝ := ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
        IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x) 0
      if 0 < W then W⁻¹ • ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
        IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x • δ x) 0
      else 0 := by rfl

theorem raoBlackwellPhaseSummary_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (δ : (Fin T → Bool × Bool) → E) (h_val : Fin K → ℕ × ℕ) :
    raoBlackwellPhaseSummary K T Φ δ h_val =
      let W : ℝ := ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
        IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x) 0
      if 0 < W then W⁻¹ • ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
        IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x • δ x) 0
      else 0 := by rfl

/-- `θ`-independent Rao–Blackwellized estimator `δ_RB(x) = E[δ(X) ∣ H_T = H_T(x)]` factoring
manifestly through `phaseCounts K T`. -/
def raoBlackwellEstimator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (δ : (Fin T → Bool × Bool) → E) (x : Fin T → Bool × Bool) : E :=
  raoBlackwellPhaseSummary K T Φ δ (phaseCounts K T x)

/-- Definitional equality for `raoBlackwellEstimator`. -/
theorem raoBlackwellEstimator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (δ : (Fin T → Bool × Bool) → E) :
    raoBlackwellEstimator K T Φ δ = fun x ↦
      raoBlackwellPhaseSummary K T Φ δ (phaseCounts K T x) := by rfl

@[simp, grind =]
theorem raoBlackwellEstimator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K T : ℕ) (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool)
    (δ : (Fin T → Bool × Bool) → E) (x : Fin T → Bool × Bool) :
    raoBlackwellEstimator K T Φ δ x = raoBlackwellPhaseSummary K T Φ δ (phaseCounts K T x) := by rfl

theorem stronglyMeasurable_raoBlackwellEstimator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K T : ℕ)
    (Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool) (δ : (Fin T → Bool × Bool) → E) :
    StronglyMeasurable[MeasurableSpace.comap (phaseCounts K T) ⊤]
      (raoBlackwellEstimator K T Φ δ) := by
  classical
  have heq : raoBlackwellEstimator K T Φ δ = ∑ h_val ∈ Finset.univ.image (phaseCounts K T),
      (phaseCounts K T ⁻¹' {h_val}).indicator (fun _ ↦ raoBlackwellPhaseSummary K T Φ δ h_val) := by
    ext x
    rw [raoBlackwellEstimator_apply, Finset.sum_apply, Finset.sum_eq_single (phaseCounts K T x)]
    · simp
    · intro h_val _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun h_val _ ↦ stronglyMeasurable_const.indicator
    (⟨{h_val}, trivial, rfl⟩ :
      MeasurableSet[MeasurableSpace.comap (phaseCounts K T) ⊤] (phaseCounts K T ⁻¹' {h_val}))

/-! ### 2. Tail Independence, Likelihood Factorization, Sufficiency, and Rao–Blackwellization -/

private lemma indepFun_prodMk_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (h1 : IndepFun A (fun ω ↦ (B ω, C ω)) μ) (h2 : IndepFun B C μ) :
    IndepFun (fun ω ↦ (A ω, C ω)) B μ := by
  rw [IndepFun_iff_Indep]
  let f : Ω → α × γ := fun ω ↦ (A ω, C ω)
  let p1 : Set (Set Ω) := (fun u ↦ f ⁻¹' u) ''
    Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set γ | MeasurableSet t}
  let p2 : Set (Set Ω) := (fun v ↦ B ⁻¹' v) '' {v : Set β | MeasurableSet v}
  have hp1m : ∀ s ∈ p1, MeasurableSet s := by
    rintro _ ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩; exact (hA.prodMk hC) (hs.prod ht)
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨_, ⟨s₁, hs₁, t₁, ht₁, rfl⟩, rfl⟩ _ ⟨_, ⟨s₂, hs₂, t₂, ht₂, rfl⟩, rfl⟩ _
    exact ⟨(s₁ ∩ s₂) ×ˢ (t₁ ∩ t₂), ⟨s₁ ∩ s₂, hs₁.inter hs₂, t₁ ∩ t₂, ht₁.inter ht₂, rfl⟩,
      by ext ω; simp [f, and_left_comm, and_assoc]⟩
  rw [show Prod.instMeasurableSpace.comap f = MeasurableSpace.generateFrom p1 from by
      rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom],
    show mβ.comap B = MeasurableSpace.generateFrom p2 from by
      conv_lhs => rw [← @MeasurableSpace.generateFrom_measurableSet β mβ]
      rw [MeasurableSpace.comap_generateFrom]]
  refine IndepSets.indep' hp1m (by rintro _ ⟨v, hv, rfl⟩; exact hB hv) hp1
    (by rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ _; exact ⟨v₁ ∩ v₂, hv₁.inter hv₂, rfl⟩) ?_
  rw [IndepSets_iff]; rintro _ _ ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩ ⟨v, hv, rfl⟩; dsimp only
  have hA_m : MeasurableSet[mα.comap A] (A ⁻¹' s) := ⟨s, hs, rfl⟩
  have hBC_m : MeasurableSet[Prod.instMeasurableSpace.comap (fun ω ↦ (B ω, C ω))]
      ((fun ω ↦ (B ω, C ω)) ⁻¹' (v ×ˢ t)) := ⟨v ×ˢ t, hv.prod ht, rfl⟩
  have hUC_m : MeasurableSet[Prod.instMeasurableSpace.comap (fun ω ↦ (B ω, C ω))]
      ((fun ω ↦ (B ω, C ω)) ⁻¹' (Set.univ ×ˢ t)) := ⟨Set.univ ×ˢ t, MeasurableSet.univ.prod ht, rfl⟩
  rw [show (f ⁻¹' (s ×ˢ t)) ∩ (B ⁻¹' v) = A ⁻¹' s ∩ ((fun ω ↦ (B ω, C ω)) ⁻¹' (v ×ˢ t)) from by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, f]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, c, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩,
    h1.meas_inter hA_m hBC_m, show (fun ω ↦ (B ω, C ω)) ⁻¹' (v ×ˢ t) = B ⁻¹' v ∩ C ⁻¹' t from rfl,
    h2.meas_inter ⟨v, hv, rfl⟩ ⟨t, ht, rfl⟩,
    show f ⁻¹' (s ×ˢ t) = A ⁻¹' s ∩ ((fun ω ↦ (B ω, C ω)) ⁻¹' (Set.univ ×ˢ t)) from by
      ext ω; simp [f], h1.meas_inter hA_m hUC_m,
    show (fun ω ↦ (B ω, C ω)) ⁻¹' (Set.univ ×ˢ t) = C ⁻¹' t from by ext ω; simp]; ring

private lemma measurableSet_of_fin_bool {T : ℕ} (s : Set (Fin T → Bool × Bool)) :
    MeasurableSet s := by
  classical
  rw [show s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set (Fin T → Bool × Bool)) from by
    ext x; simp]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ MeasurableSet.singleton x

section DED

variable {I₀ Ω : Type*} [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}

private lemma ded_indep_finiteHorizonObs_Z_tail_step
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (t : ℕ)
    (ht : IndepFun (finiteHorizonObs t G Y) (fun ω (k : ℕ) ↦ Z (t + k) ω) (P θ)) :
    IndepFun (fun ω ↦ (finiteHorizonObs t G Y ω, G t ω)) (fun ω (k : ℕ) ↦ Z (t + k) ω) (P θ) ∧
    IndepFun (finiteHorizonObs (t + 1) G Y) (fun ω (k : ℕ) ↦ Z (t + 1 + k) ω) (P θ) := by
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  have hm_obs := measurable_finiteHorizonObs t h.measurable_G h.measurable_Y
  have hm_Z : Measurable (fun ω (k : ℕ) ↦ Z (t + k) ω) :=
    measurable_pi_iff.mpr fun k ↦ h.measurable_Z (t + k)
  have hU_ind :
      IndepFun (U t) (fun ω ↦ (fun k : ℕ ↦ Z (t + k) ω, finiteHorizonObs t G Y ω)) (P θ) :=
    ((h.indepFun_U hθ t).comp measurable_id ((measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply (t + k)).comp measurable_fst).prodMk measurable_snd : Measurable
        (fun q : (ℕ → Bool) × (Fin t → Bool × Bool) ↦ (fun k ↦ q.1 (t + k), q.2)))).congr
      EventuallyEq.rfl (ae_of_all _ fun ω ↦ Prod.ext rfl
        (funext fun s ↦ (finiteHorizonObs_apply t G Y ω s).symm))
  have hUG := indepFun_prodMk_of_indepFun (h.measurable_U t) hm_Z hm_obs hU_ind ht.symm
  have hG_ind : IndepFun (fun ω ↦ (finiteHorizonObs t G Y ω, G t ω))
      (fun ω (k : ℕ) ↦ Z (t + k) ω) (P θ) := by
    refine (hUG.comp (measurable_snd.prodMk ((h.measurable_Phi t).comp
      (measurable_snd.prodMk measurable_fst))) measurable_id).congr ?_ EventuallyEq.rfl
    filter_upwards [h.G_ae_eq hθ t] with ω hω
    simp [hω, show (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω)) = finiteHorizonObs t G Y ω from
      funext fun s ↦ (finiteHorizonObs_apply t G Y ω s).symm]
  refine ⟨hG_ind, ?_⟩
  have hG_split : IndepFun (fun ω ↦ (finiteHorizonObs t G Y ω, G t ω))
      (fun ω ↦ (fun k : ℕ ↦ Z (t + 1 + k) ω, Z t ω)) (P θ) :=
    (hG_ind.comp measurable_id ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)).prodMk
      (measurable_pi_apply 0) : Measurable (fun z : ℕ → Bool ↦ (fun k ↦ z (k + 1), z 0)))).congr
      EventuallyEq.rfl (ae_of_all _ fun ω ↦ Prod.ext (funext fun k ↦
        congrArg (fun n ↦ Z n ω) (by omega)) rfl)
  have hZ_ind : IndepFun (fun ω (k : ℕ) ↦ Z (t + 1 + k) ω) (Z t) (P θ) :=
    ((h.iIndepFun_Z hθ).indepFun_set (Set.Ici (t + 1)) {t} (Set.disjoint_singleton_right.mpr
      (by simp)) h.measurable_Z).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _ :
        Measurable (fun (z : Set.Ici (t + 1) → Bool) k ↦ z ⟨t + 1 + k, by simp⟩))
      (measurable_pi_apply _ : Measurable (fun z : ({t} : Set ℕ) → Bool ↦ z ⟨t, rfl⟩))
  have hprod := indepFun_prodMk_of_indepFun (hm_obs.prodMk (h.measurable_G t))
    (measurable_pi_iff.mpr fun k ↦ h.measurable_Z (t + 1 + k)) (h.measurable_Z t) hG_split hZ_ind
  let snocMap : ((Fin t → Bool × Bool) × Bool) × Bool → (Fin (t + 1) → Bool × Bool) :=
    fun q ↦ Fin.snoc q.1.1 (q.1.2, q.1.2 && q.2)
  refine (hprod.comp (measurable_of_finite snocMap) measurable_id).congr ?_ EventuallyEq.rfl
  filter_upwards [h.Y_ae_eq hθ t] with ω hω
  funext s; refine Fin.lastCases ?_ (fun i ↦ ?_) s <;> simp [snocMap, finiteHorizonObs_apply, hω]

/-- For a DED process and `θ ∈ Θ`, the observed prefix `X_{0:t-1}` is independent of the latent
tail `{Z_{t+k}}_{k ≥ 0}` under `P θ`. -/
theorem ded_indep_finiteHorizonObs_Z_tail (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (t : ℕ) :
    IndepFun (finiteHorizonObs t G Y) (fun ω (k : ℕ) ↦ Z (t + k) ω) (P θ) := by
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  induction t with
  | zero => rw [show finiteHorizonObs 0 G Y = fun _ _ ↦ (false, false) from
      funext fun _ ↦ funext fun s ↦ Fin.elim0 s]; exact indepFun_const_left _ _
  | succ t ih => exact (ded_indep_finiteHorizonObs_Z_tail_step h hθ t ih).2

/-- For a DED process and `θ ∈ Θ`, the observed prefix together with the current gate
`((X_0, …, X_{t-1}), G_t)` is independent of `{Z_{t+k}}_{k ≥ 0}` under `P θ`. -/
theorem ded_indep_obsPrefix_Z_tail (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (t : ℕ) :
    IndepFun (fun ω ↦ (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), G t ω))
      (fun ω (k : ℕ) ↦ Z (t + k) ω) (P θ) := by
  rw [show (fun ω ↦ (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), G t ω)) =
      fun ω ↦ (finiteHorizonObs t G Y ω, G t ω) from
    funext fun ω ↦ congrArg (·, G t ω) (funext fun s ↦ (finiteHorizonObs_apply t G Y ω s).symm)]
  exact (ded_indep_finiteHorizonObs_Z_tail_step h hθ t
    (ded_indep_finiteHorizonObs_Z_tail h hθ t)).1

/-- For a DED process and `θ ∈ Θ`, `((X_0, …, X_{t-1}), G_t)` is independent of `Z_t` under
`P θ`. -/
theorem ded_indep_obsPrefix_Z (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (t : ℕ) :
    IndepFun (fun ω ↦ (fun s : Fin t ↦ (G s.1 ω, Y s.1 ω), G t ω)) (Z t) (P θ) := by
  simpa [Function.comp_def] using
    (ded_indep_obsPrefix_Z_tail h hθ t).comp measurable_id (measurable_pi_apply 0)

/-- Exact finite-horizon likelihood factorization for every path `x : Fin T → Bool × Bool`
(`eq:factorization`). -/
theorem ded_finiteHorizon_factorization (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (T : ℕ) (x : Fin T → Bool × Bool) :
    (finiteHorizonLaw T (P θ) G Y).real {x} =
      @ite _ (IsFeasiblePath T x) (Classical.propDecidable _)
        (gatingPathWeight T Φ x * bernoulliPathFactor K T p x θ) 0 := by
  classical
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  have hlaw_eq : ∀ n (y : Fin n → Bool × Bool), (finiteHorizonLaw n (P θ) G Y).real {y} =
      (P θ).real (finiteHorizonObs n G Y ⁻¹' {y}) := fun n y ↦ by
    rw [finiteHorizonLaw_def, MeasureTheory.map_measureReal_apply
      (measurable_finiteHorizonObs n h.measurable_G h.measurable_Y) (MeasurableSet.singleton y)]
  induction T with
  | zero =>
    rw [hlaw_eq 0 x, show finiteHorizonObs 0 G Y ⁻¹' {x} = Set.univ from by
        ext ω; simp [funext_iff], probReal_univ, ite_eq_left ((isFeasiblePath_iff 0 x).mpr
        fun t ↦ Fin.elim0 t), gatingPathWeight_zero, bernoulliPathFactor_zero_horizon, mul_one]
  | succ T ih =>
    let xPref : Fin T → Bool × Bool := fun s ↦ x s.castSucc
    let gLast : Bool := (x (Fin.last T)).1; let yLast : Bool := (x (Fin.last T)).2
    have hsplit_set : finiteHorizonObs (T + 1) G Y ⁻¹' {x} =
        {ω | finiteHorizonObs T G Y ω = xPref} ∩ {ω | G T ω = gLast ∧ Y T ω = yLast} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_succ', finiteHorizonObs_apply,
        Fin.val_castSucc, Fin.val_last, Prod.ext_iff]; rfl
    by_cases hx : IsFeasiblePath (T + 1) x
    · rw [ite_eq_left hx]
      have hxPref : IsFeasiblePath T xPref :=
        (isFeasiblePath_iff T xPref).mpr fun s hs ↦ (isFeasiblePath_iff _ _).mp hx s.castSucc hs
      have hlast_feas : gLast = false → yLast = false := (isFeasiblePath_iff _ _).mp hx (Fin.last T)
      let S₁ : Set Ω := {ω | finiteHorizonObs T G Y ω = xPref}
      let S₂ : Set Ω := {ω | Φ T (xPref, U T ω) = gLast}
      let S₃ : Set Ω := {ω | (gLast && Z T ω) = yLast}
      have hae_set : finiteHorizonObs (T + 1) G Y ⁻¹' {x} =ᵐ[P θ] (S₂ ∩ (S₁ ∩ S₃) : Set Ω) := by
        rw [hsplit_set]; filter_upwards [h.G_ae_eq hθ T, h.Y_ae_eq hθ T] with ω hG hY
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S₁, S₂, S₃]
        rw [show (fun s : Fin T ↦ (G s.1 ω, Y s.1 ω)) = finiteHorizonObs T G Y ω from
          funext fun s ↦ (finiteHorizonObs_apply T G Y ω s).symm] at hG
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by rw [← h1, ← hG, h2], h1, by rw [← h2, ← hY, h3]⟩,
          fun ⟨h2, h1, h3⟩ ↦ have hGT : G T ω = gLast := by rw [hG, h1, h2]
            ⟨h1, hGT, by rw [hY, hGT, h3]⟩⟩
      have hU_ind : IndepFun (U T) (fun ω ↦ (Z T ω, finiteHorizonObs T G Y ω)) (P θ) :=
        ((h.indepFun_U hθ T).comp measurable_id (((measurable_pi_apply T).comp
          measurable_fst).prodMk measurable_snd)).congr EventuallyEq.rfl (ae_of_all _ fun ω ↦
          Prod.ext rfl (funext fun s ↦ (finiteHorizonObs_apply T G Y ω s).symm))
      have hXZ_ind : IndepFun (finiteHorizonObs T G Y) (Z T) (P θ) := by
        simpa [Function.comp_def] using
          (ded_indep_finiteHorizonObs_Z_tail h hθ T).comp measurable_id (measurable_pi_apply 0)
      have hprod_real :
          (P θ).real (S₂ ∩ (S₁ ∩ S₃)) = (P θ).real S₂ * ((P θ).real S₁ * (P θ).real S₃) := by
        have hm2 : MeasurableSet[MeasurableSpace.comap (U T) inferInstance] S₂ :=
          ⟨{u : ℝ | Φ T (xPref, u) = gLast}, (measurableSet_singleton gLast).preimage
            ((h.measurable_Phi T).comp (measurable_const.prodMk measurable_id)), rfl⟩
        have hm13 : MeasurableSet[MeasurableSpace.comap
            (fun ω ↦ (Z T ω, finiteHorizonObs T G Y ω)) inferInstance] (S₁ ∩ S₃) :=
          ⟨{z : Bool | (gLast && z) = yLast} ×ˢ {xPref}, MeasurableSet.of_discrete.prod
            (MeasurableSet.singleton xPref), by ext ω; simp [S₁, S₃, and_comm]⟩
        have h2 := hXZ_ind.meas_inter ⟨{xPref}, MeasurableSet.singleton xPref, rfl⟩
          ⟨{z : Bool | (gLast && z) = yLast}, MeasurableSet.of_discrete, rfl⟩
        rw [measureReal_def, hU_ind.meas_inter hm2 hm13, show S₁ ∩ S₃ = finiteHorizonObs T G Y ⁻¹'
          {xPref} ∩ Z T ⁻¹' {z | (gLast && z) = yLast} from rfl, h2, ENNReal.toReal_mul,
          ENNReal.toReal_mul]; rfl
      have hS₁_val : (P θ).real S₁ =
          gatingPathWeight T Φ xPref * bernoulliPathFactor K T p xPref θ := by
        rw [show S₁ = finiteHorizonObs T G Y ⁻¹' {xPref} from rfl, ← hlaw_eq T xPref, ih xPref,
          ite_eq_left hxPref]
      have hS₂_val : (P θ).real S₂ = gatingKernel Φ T xPref gLast :=
        (gatingKernel_apply Φ T xPref gLast).symm ▸ (h.hasLaw_U hθ T).measureReal_eq
          ((measurableSet_singleton gLast).preimage ((h.measurable_Phi T).comp
            (measurable_const.prodMk measurable_id)))
      have hS₃_val : (P θ).real S₃ = if gLast then if yLast then p θ ⟨T % K, Nat.mod_lt T hK⟩
            else 1 - p θ ⟨T % K, Nat.mod_lt T hK⟩ else 1 := by
        have hprob_Z : (P θ).real (Z T ⁻¹' {true}) = p θ ⟨T % K, Nat.mod_lt T hK⟩ := by
          rw [measureReal_def, show Z T ⁻¹' {true} = {ω | Z T ω = true} from rfl,
            h.prob_Z hθ T, ENNReal.toReal_ofReal (h.p_mem_Icc hθ _).1]
        cases hg : gLast
        · rw [show S₃ = Set.univ from by ext ω; simp [S₃, hg, hlast_feas hg], probReal_univ]; simp
        · cases hy : yLast
          · rw [show S₃ = (Z T ⁻¹' {true})ᶜ from by ext ω; simp [S₃, hg, hy], measureReal_compl
              ((measurableSet_singleton true).preimage (h.measurable_Z T)), probReal_univ, hprob_Z]
            simp
          · rw [show S₃ = Z T ⁻¹' {true} from by ext ω; simp [S₃, hg, hy], hprob_Z]; simp
      rw [hlaw_eq (T + 1) x, measureReal_congr hae_set, hprod_real, hS₁_val, hS₂_val, hS₃_val,
        gatingPathWeight_succ, bernoulliPathFactor_succ hK]; ring
    · rw [ite_eq_right hx]
      by_cases hxPref : IsFeasiblePath T xPref
      · have hfail : gLast = false ∧ yLast = true := by
          rw [isFeasiblePath_iff] at hx; push Not at hx; obtain ⟨t, ht1, ht2⟩ := hx
          revert ht1 ht2; refine Fin.lastCases (fun h1 h2 ↦ ⟨h1, Bool.eq_true_of_not_eq_false h2⟩)
            (fun s hs1 hs2 ↦ False.elim (hs2 ?_)) t
          simpa [xPref] using (isFeasiblePath_iff T xPref).mp hxPref s hs1
        have hzero : (P θ) (finiteHorizonObs (T + 1) G Y ⁻¹' {x}) = 0 := by
          refine measure_mono_null (fun ω hmem ↦ ?_) (ae_iff.mp (h.Y_ae_eq hθ T))
          rw [hsplit_set] at hmem; intro hY
          rw [hmem.2.2.trans hfail.2, hmem.2.1.trans hfail.1] at hY; simp at hY
        rw [hlaw_eq (T + 1) x, measureReal_def, hzero, ENNReal.toReal_zero]
      · have hle := measureReal_mono (μ := P θ) (hsplit_set ▸ Set.inter_subset_left)
        have hpre : {ω | finiteHorizonObs T G Y ω = xPref} =
            finiteHorizonObs T G Y ⁻¹' {xPref} := rfl
        rw [hlaw_eq (T + 1) x]; exact le_antisymm (hle.trans_eq (by
          rw [hpre, ← hlaw_eq T xPref, ih xPref, ite_eq_right hxPref])) measureReal_nonneg

/-- Feasible-path finite-horizon likelihood factorization (`eq:factorization`). -/
theorem ded_finiteHorizon_factorization_of_feasible (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) {T : ℕ} {x : Fin T → Bool × Bool}
    (hx : IsFeasiblePath T x) : (finiteHorizonLaw T (P θ) G Y).real {x} =
      gatingPathWeight T Φ x * bernoulliPathFactor K T p x θ := by
  classical
  rw [ded_finiteHorizon_factorization h hθ T x, ite_eq_left hx]

/-- Any path with positive finite-horizon probability is feasible. -/
theorem isFeasiblePath_of_finiteHorizonLaw_pos (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) {T : ℕ} {x : Fin T → Bool × Bool}
    (hx : 0 < (finiteHorizonLaw T (P θ) G Y).real {x}) : IsFeasiblePath T x := by
  classical
  by_contra hnot
  rw [ded_finiteHorizon_factorization h hθ T x, ite_eq_right hnot] at hx; exact lt_irrefl 0 hx

/-- Phasewise log-likelihood identity on positive-probability feasible paths
(`eq:phase_loglikelihood_intro`). -/
theorem ded_log_finiteHorizon_eq_phaseLogLik (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) {T : ℕ} {x : Fin T → Bool × Bool}
    (hx_pos : 0 < (finiteHorizonLaw T (P θ) G Y).real {x})
    (hp : ∀ r : Fin K, p θ r ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((finiteHorizonLaw T (P θ) G Y).real {x}) =
      phaseLogLik K T p x θ + Real.log (gatingPathWeight T Φ x) := by
  have hx_feas := isFeasiblePath_of_finiteHorizonLaw_pos h hθ hx_pos
  rw [ded_finiteHorizon_factorization_of_feasible h hθ hx_feas] at hx_pos ⊢
  have hgate_pos : 0 < gatingPathWeight T Φ x := lt_of_not_ge fun hle ↦ by
    rw [le_antisymm hle (gatingPathWeight_nonneg T Φ x), zero_mul] at hx_pos
    exact lt_irrefl 0 hx_pos
  rw [Real.log_mul hgate_pos.ne' (bernoulliPathFactor_pos hp x).ne',
    bernoulliPathFactor_eq_prod_phaseCounts hx_feas θ, Real.log_prod fun r _ ↦ mul_ne_zero
      (pow_ne_zero _ (hp r).1.ne') (pow_ne_zero _ (sub_pos.mpr (hp r).2).ne'),
    phaseLogLik_apply, add_comm]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.log_mul (pow_ne_zero _ (hp r).1.ne') (pow_ne_zero _ (sub_pos.mpr (hp r).2).ne'),
    Real.log_pow, Real.log_pow]

private lemma sum_phaseCounts_fiber_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (T : ℕ) (h_val : Fin K → ℕ × ℕ) (f : (Fin T → Bool × Bool) → E) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ phaseCounts K T x = h_val),
      (finiteHorizonLaw T (P θ) G Y).real {x} • f x =
    sufficientLikelihoodFactor K p h_val θ • ∑ x : Fin T → Bool × Bool,
      @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x) (Classical.propDecidable _)
        (gatingPathWeight T Φ x • f x) 0 := by
  classical
  rw [Finset.smul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxh : phaseCounts K T x = h_val
  · rw [ite_eq_left hxh, ded_finiteHorizon_factorization h hθ T x]
    by_cases hfx : IsFeasiblePath T x
    · rw [ite_eq_left hfx, ite_eq_left (⟨hxh, hfx⟩ : _ ∧ _),
        bernoulliPathFactor_eq_sufficientLikelihoodFactor hfx θ, hxh, mul_comm, ← mul_smul]
    · rw [ite_eq_right hfx, ite_eq_right (fun hp ↦ hfx hp.2), zero_smul, smul_zero]
  · rw [ite_eq_right hxh, ite_eq_right (fun hp ↦ hxh hp.1), smul_zero]

private lemma finiteHorizonLaw_real_inter_phaseCounts
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (T : ℕ) (h_val : Fin K → ℕ × ℕ) (E : Set (Fin T → Bool × Bool)) :
    (finiteHorizonLaw T (P θ) G Y).real ({x | phaseCounts K T x = h_val} ∩ E) =
      sufficientLikelihoodFactor K p h_val θ * ∑ x : Fin T → Bool × Bool,
        @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x ∧ x ∈ E)
          (Classical.propDecidable _) (gatingPathWeight T Φ x) 0 := by
  classical
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  let μ := finiteHorizonLaw T (P θ) G Y
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_finiteHorizonLaw T h.measurable_G h.measurable_Y
  let S : Set (Fin T → Bool × Bool) := {x | phaseCounts K T x = h_val}
  have hsum : μ.real (S ∩ E) = ∑ x ∈ Finset.univ.filter (fun x ↦ phaseCounts K T x = h_val),
      μ.real {x} * (if x ∈ E then 1 else 0) := by
    rw [show S ∩ E = ⋃ x ∈ Finset.univ.filter (· ∈ S ∩ E), ({x} : Set (Fin T → Bool × Bool)) from
        by ext x; simp, measureReal_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr
        hxy) (fun _ _ ↦ MeasurableSet.singleton _), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxh : phaseCounts K T x = h_val <;> by_cases hxE : x ∈ E <;> simp [S, hxh, hxE]
  have h1 := sum_phaseCounts_fiber_smul h hθ T h_val (fun x ↦ if x ∈ E then (1 : ℝ) else 0)
  simp only [smul_eq_mul] at h1
  rw [show μ.real ({x | phaseCounts K T x = h_val} ∩ E) = μ.real (S ∩ E) from rfl, hsum, h1]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hp : phaseCounts K T x = h_val ∧ IsFeasiblePath T x
  · by_cases hxE : x ∈ E
    · rw [ite_eq_left hp, ite_eq_left hxE, ite_eq_left ⟨hp.1, hp.2, hxE⟩, mul_one]
    · rw [ite_eq_left hp, ite_eq_right hxE, ite_eq_right (fun h' ↦ hxE h'.2.2), mul_zero]
  · rw [ite_eq_right hp, ite_eq_right (fun h' ↦ hp ⟨h'.1, h'.2.1⟩)]

private lemma cond_finiteHorizonLaw_phaseCounts_eq
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ)
    (T : ℕ) (h_val : Fin K → ℕ × ℕ)
    (hpos : 0 < (finiteHorizonLaw T (P θ) G Y).real {x | phaseCounts K T x = h_val})
    (A : Set (Fin T → Bool × Bool)) :
    ProbabilityTheory.cond (finiteHorizonLaw T (P θ) G Y) {x | phaseCounts K T x = h_val} A =
      ENNReal.ofReal ((∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧
          IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x) 0)⁻¹ *
        ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x ∧ x ∈ A)
          (Classical.propDecidable _) (gatingPathWeight T Φ x) 0) := by
  classical
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  let μ := finiteHorizonLaw T (P θ) G Y
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_finiteHorizonLaw T h.measurable_G h.measurable_Y
  let S : Set (Fin T → Bool × Bool) := {x | phaseCounts K T x = h_val}
  rw [ProbabilityTheory.cond_apply (measurableSet_of_fin_bool S),
    ← ENNReal.ofReal_toReal (measure_ne_top μ S),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (S ∩ A)), ← measureReal_def, ← measureReal_def,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  congr 1
  have hμS : μ.real S = sufficientLikelihoodFactor K p h_val θ *
      ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x)
        (Classical.propDecidable _) (gatingPathWeight T Φ x) 0 := by
    simpa [S] using finiteHorizonLaw_real_inter_phaseCounts h hθ T h_val Set.univ
  have hc_ne : sufficientLikelihoodFactor K p h_val θ ≠ 0 := fun hc0 ↦ by
    rw [hμS, hc0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  rw [hμS, finiteHorizonLaw_real_inter_phaseCounts h hθ T h_val A, mul_inv_rev, mul_assoc,
    ← mul_assoc (sufficientLikelihoodFactor K p h_val θ)⁻¹ _ _, inv_mul_cancel₀ hc_ne, one_mul]

/-- Sufficiency of the phasewise count vector `H_T = phaseCounts K T`: conditional on
`H_T = h_val`, the distribution of `X_{0:T-1}` is independent of `θ` (`prop:suff_active`). -/
theorem phaseCounts_sufficient (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ₁ θ₂ : EuclideanSpace ℝ I₀} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (T : ℕ)
    (h_val : Fin K → ℕ × ℕ)
    (hpos₁ : 0 < (finiteHorizonLaw T (P θ₁) G Y).real {x | phaseCounts K T x = h_val})
    (hpos₂ : 0 < (finiteHorizonLaw T (P θ₂) G Y).real {x | phaseCounts K T x = h_val})
    (A : Set (Fin T → Bool × Bool)) :
    ProbabilityTheory.cond (finiteHorizonLaw T (P θ₁) G Y) {x | phaseCounts K T x = h_val} A =
      ProbabilityTheory.cond (finiteHorizonLaw T (P θ₂) G Y) {x | phaseCounts K T x = h_val} A := by
  rw [cond_finiteHorizonLaw_phaseCounts_eq h hθ₁ T h_val hpos₁ A,
    cond_finiteHorizonLaw_phaseCounts_eq h hθ₂ T h_val hpos₂ A]

/-- `raoBlackwellEstimator` agrees `P_{θ, T}`-almost everywhere with the conditional expectation
`P_{θ, T}[δ ∣ phaseCounts K T]` for every `θ ∈ Θ`. -/
theorem raoBlackwellEstimator_ae_eq_condExp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    {θ : EuclideanSpace ℝ I₀} (hθ : θ ∈ Θ) (T : ℕ) (δ : (Fin T → Bool × Bool) → E) :
    raoBlackwellEstimator K T Φ δ =ᵐ[finiteHorizonLaw T (P θ) G Y]
      (finiteHorizonLaw T (P θ) G Y)[δ | MeasurableSpace.comap (phaseCounts K T) ⊤] := by
  classical
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  let μ := finiteHorizonLaw T (P θ) G Y
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_finiteHorizonLaw T h.measurable_G h.measurable_Y
  have hm : MeasurableSpace.comap (phaseCounts K T) ⊤ ≤ MeasurableSpace.pi :=
    fun s _ ↦ measurableSet_of_fin_bool s
  have hδ_int : Integrable δ μ :=
    memLp_one_iff_integrable.mp (MemLp.of_discrete.mono_exponent one_le_two)
  have hRB_int : Integrable (raoBlackwellEstimator K T Φ δ) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_discrete.mono_exponent one_le_two)
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := μ) hm hδ_int
    (fun s _ _ ↦ hRB_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_raoBlackwellEstimator K T Φ δ).aestronglyMeasurable
  rcases hs with ⟨B, _, rfl⟩
  let sFin : Finset (Fin T → Bool × Bool) := Finset.univ.filter (· ∈ phaseCounts K T ⁻¹' B)
  rw [← show (sFin : Set (Fin T → Bool × Bool)) = phaseCounts K T ⁻¹' B from by ext x; simp [sFin],
    setIntegral_finset sFin hRB_int.integrableOn, setIntegral_finset sFin hδ_int.integrableOn,
    ← Finset.sum_fiberwise_of_maps_to (s := sFin) (t := Finset.univ.image (phaseCounts K T))
      (g := phaseCounts K T) (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)),
    ← Finset.sum_fiberwise_of_maps_to (s := sFin) (t := Finset.univ.image (phaseCounts K T))
      (g := phaseCounts K T) (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun h_val _ ↦ ?_
  by_cases hB : h_val ∈ B
  · rw [show sFin.filter (fun x ↦ phaseCounts K T x = h_val) =
        Finset.univ.filter (fun x ↦ phaseCounts K T x = h_val) from by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, sFin]
      exact ⟨fun h' ↦ h'.2, fun hx ↦ ⟨hx ▸ hB, hx⟩⟩]
    let W : ℝ := ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x)
      (Classical.propDecidable _) (gatingPathWeight T Φ x) 0
    let V : E := ∑ x : Fin T → Bool × Bool, @ite _ (phaseCounts K T x = h_val ∧ IsFeasiblePath T x)
      (Classical.propDecidable _) (gatingPathWeight T Φ x • δ x) 0
    have hLHS : ∑ x ∈ Finset.univ.filter (fun x ↦ phaseCounts K T x = h_val),
          μ.real {x} • raoBlackwellEstimator K T Φ δ x =
        sufficientLikelihoodFactor K p h_val θ • (W • raoBlackwellPhaseSummary K T Φ δ h_val) := by
      rw [sum_phaseCounts_fiber_smul h hθ T h_val (raoBlackwellEstimator K T Φ δ), Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hp <;> simp [hp]
    rw [hLHS, sum_phaseCounts_fiber_smul h hθ T h_val δ, raoBlackwellPhaseSummary_apply]; dsimp only
    change sufficientLikelihoodFactor K p h_val θ • (W • if 0 < W then W⁻¹ • V else 0) =
      sufficientLikelihoodFactor K p h_val θ • V
    by_cases hW : 0 < W
    · rw [ite_eq_left hW, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hW.ne', mul_one]
    · have hW_nn : ∀ x : Fin T → Bool × Bool, 0 ≤ @ite _ (phaseCounts K T x = h_val ∧
          IsFeasiblePath T x) (Classical.propDecidable _) (gatingPathWeight T Φ x) 0 :=
        fun x ↦ by split_ifs <;> [exact gatingPathWeight_nonneg T Φ x; exact le_rfl]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hW_nn x).mp
        (le_antisymm (le_of_not_gt hW) (Finset.sum_nonneg fun x _ ↦ hW_nn x))
      have hV0 : V = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have h0 := hterm0 x hx; split_ifs at h0 ⊢ <;> [rw [h0, zero_smul]; rfl]
      rw [ite_eq_right hW, smul_zero, hV0, smul_zero]
  · rw [show sFin.filter (fun x ↦ phaseCounts K T x = h_val) = ∅ from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
          Finset.notMem_empty, iff_false, not_and, sFin]
        exact fun hxB hxh ↦ hB (hxh ▸ hxB), Finset.sum_empty, Finset.sum_empty]

/-- Rao–Blackwell theorem for `phaseCounts` (`main.tex` L329–330): `raoBlackwellEstimator K T Φ δ`
is a single `θ`-independent estimator factoring through `phaseCounts K T` that agrees
`P_{θ, T}`-a.e. with `E_{θ, T}[δ ∣ H_T]` and never increases MSE at any `θ ∈ Θ`. -/
theorem raoBlackwell_phaseCounts [Fintype I₀]
    (h : IsDEDProcess K D hK Θ p P Z G Y U Φ γ) (T : ℕ)
    (δ : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) :
    ∃ δ_RB : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀,
      (∃ g : (Fin K → ℕ × ℕ) → EuclideanSpace ℝ I₀, δ_RB = g ∘ phaseCounts K T) ∧
      ∀ θ ∈ Θ, δ_RB =ᵐ[finiteHorizonLaw T (P θ) G Y]
          (finiteHorizonLaw T (P θ) G Y)[δ | MeasurableSpace.comap (phaseCounts K T) ⊤] ∧
        ∀ ϑ : EuclideanSpace ℝ I₀,
          ∫ x, ‖δ_RB x - ϑ‖ ^ 2 ∂(finiteHorizonLaw T (P θ) G Y) ≤
            ∫ x, ‖δ x - ϑ‖ ^ 2 ∂(finiteHorizonLaw T (P θ) G Y) := by
  refine ⟨raoBlackwellEstimator K T Φ δ, ⟨raoBlackwellPhaseSummary K T Φ δ, rfl⟩, fun θ hθ ↦ ?_⟩
  have _ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure hθ
  have _ : IsProbabilityMeasure (finiteHorizonLaw T (P θ) G Y) :=
    isProbabilityMeasure_finiteHorizonLaw T h.measurable_G h.measurable_Y
  have hae := raoBlackwellEstimator_ae_eq_condExp h hθ T δ
  refine ⟨hae, fun ϑ ↦ ?_⟩
  rw [integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])]
  exact ProbabilityTheory.integral_norm_condExp_sub_sq_le
    (fun s _ ↦ measurableSet_of_fin_bool s) MemLp.of_discrete ϑ

end DED

/-! ### 3. Free-Running Phase-Count Relation -/

/-- A path satisfying the deterministic free-running gating rule obeys the dead-time constraint:
any detection at `t` forces `g_s = false` for `t + 1 ≤ s ≤ t + D`. -/
theorem freeRunning_deadTime {D T : ℕ} {x : Fin T → Bool × Bool}
    (hx_fr : ∀ t : Fin T,
      (x t).1 = freeRunningGating D t.1 (fun s : Fin t.1 ↦ x ⟨s.1, s.isLt.trans t.isLt⟩, 0))
    {t s : Fin T} (hts1 : t.1 + 1 ≤ s.1) (hts2 : s.1 ≤ t.1 + D)
    (ht : (x t).2 = true) : (x s).1 = false := by
  rw [hx_fr s, freeRunningGating_apply, decide_eq_false_iff_not]
  intro hall; have hfalse := hall ⟨t.1, hts1⟩ (by dsimp; omega); simp only at hfalse
  exact Bool.false_ne_true (hfalse.symm.trans ht)

private lemma nat_sub_mod_eq {K r s t : ℕ} (hK : 0 < K) (hst : s ≤ t)
    (ht : t % K = r) : (t - s) % K = (r + K - s % K) % K := by
  have h2 : s + (K - s % K) = (s / K + 1) * K := by
    have := Nat.div_add_mod s K; have := Nat.mod_lt s hK
    rw [Nat.add_mul, one_mul, mul_comm (s / K) K]; omega
  calc (t - s) % K = (t - s + (s + (K - s % K))) % K := by rw [h2, Nat.add_mul_mod_self_right]
    _ = (r + K - s % K) % K := by rw [← add_assoc, Nat.sub_add_cancel hst, ← Nat.mod_add_mod, ht,
        Nat.add_sub_assoc (Nat.mod_lt s hK).le]

private lemma nat_add_mod_eq {K r s j : ℕ} (hK : 0 < K) (hr : r < K)
    (hj : j % K = (r + K - s % K) % K) : (j + s) % K = r := by
  have h2 : (r + K - s % K) + s = r + (s / K + 1) * K := by
    have := Nat.div_add_mod s K; have := Nat.mod_lt s hK
    rw [Nat.add_mul, one_mul, mul_comm (s / K) K]; omega
  rw [← Nat.mod_add_mod, hj, Nat.mod_add_mod, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private lemma freeRunning_gate_false_iff {D T : ℕ} {x : Fin T → Bool × Bool}
    (hx_fr : ∀ t : Fin T,
      (x t).1 = freeRunningGating D t.1 (fun s : Fin t.1 ↦ x ⟨s.1, s.isLt.trans t.isLt⟩, 0))
    (t : Fin T) : (x t).1 = false ↔ ∃ s ∈ Finset.Icc 1 D, s ≤ t.1 ∧
      (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true := by
  rw [hx_fr t, freeRunningGating_apply, decide_eq_false_iff_not]; push Not; constructor
  · rintro ⟨i, hiD, hit⟩
    refine ⟨t.1 - i.1, Finset.mem_Icc.mpr ⟨by omega, hiD⟩, by omega, ?_⟩
    simpa [Fin.ext_iff, (by omega : t.1 - (t.1 - i.1) = i.1)] using Bool.eq_true_of_not_eq_false hit
  · rintro ⟨s, hs, hst, hdet⟩
    rw [Finset.mem_Icc] at hs; exact ⟨⟨t.1 - s, by omega⟩, by dsimp; omega, by simp [hdet]⟩

private lemma freeRunning_unique_detect {D T : ℕ} {x : Fin T → Bool × Bool}
    (hx_feas : IsFeasiblePath T x)
    (hx_fr : ∀ t : Fin T,
      (x t).1 = freeRunningGating D t.1 (fun s : Fin t.1 ↦ x ⟨s.1, s.isLt.trans t.isLt⟩, 0))
    {t : Fin T} {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ Finset.Icc 1 D) (hs₂ : s₂ ∈ Finset.Icc 1 D)
    (h1 : s₁ ≤ t.1) (h2 : s₂ ≤ t.1)
    (hd1 : (x ⟨t.1 - s₁, (Nat.sub_le t.1 s₁).trans_lt t.isLt⟩).2 = true)
    (hd2 : (x ⟨t.1 - s₂, (Nat.sub_le t.1 s₂).trans_lt t.isLt⟩).2 = true) : s₁ = s₂ := by
  have hlt : ∀ {a b}, a ∈ Finset.Icc 1 D → b ∈ Finset.Icc 1 D → a ≤ t.1 → b ≤ t.1 →
      (x ⟨t.1 - a, (Nat.sub_le t.1 a).trans_lt t.isLt⟩).2 = true →
      (x ⟨t.1 - b, (Nat.sub_le t.1 b).trans_lt t.isLt⟩).2 = true → a < b → False := by
    intro a b ha hb _ _ hda hdb hab; rw [Finset.mem_Icc] at ha hb
    exact Bool.false_ne_true (((isFeasiblePath_iff T x).mp hx_feas _ (freeRunning_deadTime hx_fr
      (t := ⟨t.1 - b, (Nat.sub_le t.1 b).trans_lt t.isLt⟩)
      (s := ⟨t.1 - a, (Nat.sub_le t.1 a).trans_lt t.isLt⟩)
      (by dsimp; omega) (by dsimp; omega) hdb)).symm.trans hda)
  rcases lt_trichotomy s₁ s₂ with h | rfl | h <;> first | rfl |
    exact False.elim (hlt (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) h)

private lemma freeRunning_term_bounds {K D L : ℕ} (hK : 0 < K)
    {x : Fin (L * K) → Bool × Bool} (r : Fin K) {s : ℕ} (hs : s ∈ Finset.Icc 1 D) :
    let r_s : Fin K := ⟨(r.1 + K - s % K) % K, Nat.mod_lt _ hK⟩
    let A_s := Finset.univ.filter (fun t : Fin (L * K) ↦
      t.1 % K = r.1 ∧ s ≤ t.1 ∧ (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true)
    (0 : ℤ) ≤ (phaseDetectCount K (L * K) x r_s : ℤ) - (A_s.card : ℤ) ∧
      (phaseDetectCount K (L * K) x r_s : ℤ) - (A_s.card : ℤ) ≤ (D / K + 1 : ℤ) := by
  dsimp only; rw [Finset.mem_Icc] at hs
  let r_s : Fin K := ⟨(r.1 + K - s % K) % K, Nat.mod_lt _ hK⟩
  let A_s := Finset.univ.filter (fun t : Fin (L * K) ↦
    t.1 % K = r.1 ∧ s ≤ t.1 ∧ (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true)
  let B_s := Finset.univ.filter (fun j : Fin (L * K) ↦ j.1 % K = r_s.1 ∧ (x j).2 = true)
  let img := A_s.image fun t ↦ (⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩ : Fin (L * K))
  have himg_card : img.card = A_s.card := Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq ↦
    Fin.ext <| by
      have := (Finset.mem_filter.mp ht₁).2.2.1; have := (Finset.mem_filter.mp ht₂).2.2.1
      have := congrArg Fin.val heq; dsimp at this; omega
  have himg_sub : img ⊆ B_s := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
    rcases (Finset.mem_filter.mp ht).2 with ⟨hm, hst, hd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nat_sub_mod_eq hK hst hm, hd⟩
  have hle_AB : A_s.card ≤ B_s.card := himg_card ▸ Finset.card_le_card himg_sub
  have hsdiff_bound : (B_s \ img).card ≤ D / K + 1 := by
    have hbound_inj : ∀ j ∈ B_s \ img, L - 1 - j.1 / K < D / K + 1 := fun j hj ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2 with ⟨hmod, hdet⟩
      have hj_large : L * K ≤ j.1 + s := by
        by_contra hlt; let t : Fin (L * K) := ⟨j.1 + s, lt_of_not_ge hlt⟩
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, nat_add_mod_eq hK r.isLt hmod, by simp [t], by
            simpa [show (⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩ : Fin (L * K)) = j from
              by ext; simp [t]] using hdet⟩, by ext; simp [t]⟩)
      have hq_lt := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j.isLt)
      have hrem : j.1 = (j.1 / K) * K + r_s.1 := by
        have := Nat.div_add_mod j.1 K; rw [hmod] at this; linarith
      have h1 : (L - 1 - j.1 / K) * K + K = L * K - (j.1 / K) * K := by
        rw [← Nat.succ_mul, show (L - 1 - j.1 / K).succ = L - j.1 / K by omega, Nat.sub_mul]
      have hle_qK : (j.1 / K) * K ≤ L * K := Nat.mul_le_mul_right K hq_lt.le
      have h4 : r_s.1 + s < K + D := Nat.add_lt_add_of_lt_of_le r_s.isLt hs.2
      have hD_lt : D < (D / K + 1) * K := by
        have := Nat.div_add_mod D K; have := Nat.mod_lt D hK; rw [Nat.add_mul, one_mul]; linarith
      exact Nat.lt_of_mul_lt_mul_right ((by omega : (L - 1 - j.1 / K) * K < D).trans hD_lt)
    refine (Finset.card_le_card_of_injOn (fun j ↦ L - 1 - j.1 / K)
      (fun j hj ↦ Finset.mem_range.mpr (hbound_inj j hj)) fun j₁ hj₁ j₂ hj₂ heq ↦ ?_).trans_eq
      (Finset.card_range _)
    dsimp only at heq
    have hq₁ := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j₁.isLt)
    have hq₂ := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j₂.isLt)
    have hd₁ := Nat.div_add_mod j₁.1 K; have hd₂ := Nat.div_add_mod j₂.1 K
    rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₁).1).2.1] at hd₁
    rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₂).1).2.1] at hd₂
    exact Fin.ext (by rw [← hd₁, ← hd₂, (by omega : j₁.1 / K = j₂.1 / K)])
  rw [show phaseDetectCount K (L * K) x r_s = B_s.card from by
    rw [phaseDetectCount_apply, Finset.card_filter]]
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hle_AB), by
    rw [show (B_s.card : ℤ) - (A_s.card : ℤ) = ((B_s.card - A_s.card : ℕ) : ℤ) from by
        exact_mod_cast (Int.ofNat_sub hle_AB).symm, show B_s.card - A_s.card = (B_s \ img).card by
        rw [← himg_card, Finset.card_sdiff_of_subset himg_sub]]
    exact_mod_cast hsdiff_bound⟩

/-- Free-running phase-count identity up to `O(1)` boundary terms
(`eq:Nr_from_Sr_freerunning`): for a feasible free-running path of horizon `T = L * K`,
`|N_r(T) - (L - ∑_{s=1}^D S_{(r-s) mod K}(T))| ≤ D * (D / K + 2)`. -/
theorem freeRunning_phaseActiveCount_sub_eq_O1 {K D L : ℕ}
    {x : Fin (L * K) → Bool × Bool} (hx_feas : IsFeasiblePath (L * K) x)
    (hx_fr : ∀ t : Fin (L * K),
      (x t).1 = freeRunningGating D t.1 (fun s : Fin t.1 ↦ x ⟨s.1, s.isLt.trans t.isLt⟩, 0))
    (r : Fin K) :
    |(phaseActiveCount K (L * K) x r : ℤ) - ((L : ℤ) - ∑ s ∈ Finset.Icc 1 D,
      (phaseDetectCount K (L * K) x ⟨(r.1 + K - s % K) % K,
        Nat.mod_lt _ (Nat.zero_le r.1 |>.trans_lt r.isLt)⟩ : ℤ))| ≤ (D * (D / K + 2) : ℤ) := by
  have hK : 0 < K := Nat.zero_le r.1 |>.trans_lt r.isLt
  have hphase_total : (Finset.univ.filter (fun t : Fin (L * K) ↦ t.1 % K = r.1)).card = L :=
    (Finset.card_bij (s := Finset.univ) (t := Finset.univ.filter (fun t : Fin (L * K) ↦
        t.1 % K = r.1)) (fun (ℓ : Fin L) _ ↦ (⟨r.1 + ℓ.1 * K, by
          have := Nat.mul_le_mul_right K ℓ.isLt
          have hlt : r.1 + ℓ.1 * K < (ℓ.1 + 1) * K := by
            rw [Nat.add_mul, one_mul, add_comm (ℓ.1 * K) K]; exact Nat.add_lt_add_right r.isLt _
          exact hlt.trans_le this⟩ : Fin (L * K)))
      (fun ℓ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hK
        (Nat.add_left_cancel (congrArg Fin.val heq))))
      (fun t ht ↦ ⟨⟨t.1 / K, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using t.isLt)⟩,
        Finset.mem_univ _, Fin.ext (by
          have hd := Nat.mod_add_div' t.1 K; rw [(Finset.mem_filter.mp ht).2] at hd; exact hd)⟩)
    ).symm.trans (Finset.card_fin L)
  have hact_split : (L : ℤ) - (phaseActiveCount K (L * K) x r : ℤ) =
      ∑ s ∈ Finset.Icc 1 D, ((Finset.univ.filter (fun t : Fin (L * K) ↦ t.1 % K = r.1 ∧ s ≤ t.1 ∧
        (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true)).card : ℤ) := by
    have hpart := (Finset.card_filter_add_card_filter_not (fun t : Fin (L * K) ↦ (x t).1 = true)
      (s := Finset.univ.filter (fun t : Fin (L * K) ↦ t.1 % K = r.1))).trans hphase_total
    simp only [Finset.filter_filter, Bool.not_eq_true] at hpart
    rw [show (Finset.univ.filter (fun t : Fin (L * K) ↦ t.1 % K = r.1 ∧ (x t).1 = true)).card =
        phaseActiveCount K (L * K) x r from by rw [phaseActiveCount_apply, Finset.card_filter]]
      at hpart
    have hinactive : (Finset.univ.filter (fun t : Fin (L * K) ↦
        t.1 % K = r.1 ∧ (x t).1 = false)).card = ∑ s ∈ Finset.Icc 1 D, (Finset.univ.filter
        (fun t : Fin (L * K) ↦ t.1 % K = r.1 ∧ s ≤ t.1 ∧
          (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hmod : t.1 % K = r.1
      · simp only [hmod, true_and]; by_cases hg : (x t).1 = false
        · obtain ⟨s₀, hs₀, hst₀, hd₀⟩ := (freeRunning_gate_false_iff hx_fr t).mp hg
          rw [ite_eq_left hg, Finset.sum_eq_single s₀ (fun s hs hne ↦ by
            split_ifs with hsP
            · exact False.elim (hne (freeRunning_unique_detect hx_feas hx_fr hs hs₀ hsP.1 hst₀
                hsP.2 hd₀))
            · rfl) (fun hnot ↦ False.elim (hnot hs₀))]
          simp [hst₀, hd₀]
        · rw [ite_eq_right hg, Finset.sum_eq_zero]; intro s hs
          split_ifs with hsP <;> [exact False.elim (hg ((freeRunning_gate_false_iff hx_fr t).mpr
            ⟨s, hs, hsP.1, hsP.2⟩)); rfl]
      · simp [hmod]
    have hcast : (phaseActiveCount K (L * K) x r : ℤ) + ∑ s ∈ Finset.Icc 1 D,
        ((Finset.univ.filter (fun t : Fin (L * K) ↦ t.1 % K = r.1 ∧ s ≤ t.1 ∧
          (x ⟨t.1 - s, (Nat.sub_le t.1 s).trans_lt t.isLt⟩).2 = true)).card : ℤ) = (L : ℤ) := by
      exact_mod_cast (hinactive ▸ hpart)
    linarith
  let diff : ℤ := (∑ s ∈ Finset.Icc 1 D, (phaseDetectCount K (L * K) x
      ⟨(r.1 + K - s % K) % K, Nat.mod_lt _ hK⟩ : ℤ)) -
    ((L : ℤ) - (phaseActiveCount K (L * K) x r : ℤ))
  have hdiff_nn : 0 ≤ diff := by
    dsimp [diff]; rw [hact_split, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun s hs ↦ (freeRunning_term_bounds hK r hs).1
  have hdiff_le : diff ≤ (D * (D / K + 2) : ℤ) :=
    ((by dsimp [diff]; rw [hact_split, ← Finset.sum_sub_distrib]
         exact Finset.sum_le_sum fun s hs ↦ (freeRunning_term_bounds hK r hs).2 :
       diff ≤ ∑ _s ∈ Finset.Icc 1 D, (D / K + 1 : ℤ)).trans_eq
      (by rw [Finset.sum_const, show (Finset.Icc 1 D).card = D by simp, nsmul_eq_mul])).trans
      (by nlinarith)
  rw [show (phaseActiveCount K (L * K) x r : ℤ) - ((L : ℤ) - ∑ s ∈ Finset.Icc 1 D,
      (phaseDetectCount K (L * K) x ⟨(r.1 + K - s % K) % K, Nat.mod_lt _ hK⟩ : ℤ)) = diff from by
    dsimp [diff]; ring, abs_of_nonneg hdiff_nn]; exact hdiff_le

end Papers.arxiv_2605_23210

end
