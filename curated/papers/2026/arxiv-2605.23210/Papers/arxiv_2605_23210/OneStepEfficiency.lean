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

public import Papers.arxiv_2605_23210.AsymptoticLAN
public import Papers.arxiv_2605_23210.LowerBounds
public import Papers.arxiv_2605_23210.MLEEfficiency

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.Basic
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamThird
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# One-Step Estimator Consistency, Normality, Regularity, and Efficiency

Formalizes Section 4.2 (`eq:one_step_formula`, `thm:onestep_efficient`) and Appendix C
(`main.tex` L598–644, L1715–1824) of Jorgensen and Johnson (`arXiv:2605.23210v1`):

* Explicit Newton one-step estimator (`oneStepEstimator`, `oneStepEstimator_def`,
  `oneStepEstimator_apply`, `measurable_oneStepEstimator`).
* Consistency of any `√T`-bounded pilot (`tendstoInProb_of_isBoundedInProb_sqrt_smul`), empirical
  Fisher information convergence (`tendstoInProb_fisherInfoRate_emp`), eventual invertibility
  (`tendsto_measureReal_isUnit_fisherInfoRate_emp`), and empirical inverse-Fisher convergence
  (`tendstoInProb_inv_fisherInfoRate_emp`).
* Asymptotic linearization, asymptotic normality, consistency, eventual interior membership
  (footnote L612), Le Cam local regularity, combined efficiency (`thm:onestep_efficient`), and
  attainment of the Hájek risk lower bound (`ded_onestep_linearization`,
  `ded_onestep_asymptotic_normal`, `ded_onestep_consistent`,
  `oneStepEstimator_mem_interior_eventually`, `oneStepEstimator_mem_eventually`,
  `ded_onestep_regular`, `isRegularEstimator_ded_onestep`, `ded_onestep_efficient`,
  `ded_onestep_attains_hajek_lower_bound`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.

## Formalization notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. One-Step Estimator Definition (`eq:one_step_formula`) -/

section OneStepDef

/-- The **one-step Newton estimator** (`eq:one_step_formula`, `main.tex` L604–612, L630):
`θ̂_T^{os} = θ̃_T + [I(θ̃_T; γ̂_T)]⁻¹ (T⁻¹ U_T(θ̃_T))` when `I(θ̃_T; γ̂_T)` is invertible,
and `θ̃_T` otherwise. -/
def oneStepEstimator {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ_tilde : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (x : Fin T → Bool × Bool) : EuclideanSpace ℝ I₀ :=
  let θt := θ_tilde x
  let I_est := fisherInfoRate K p lam (empGatingFreq K T x) θt
  @ite _ (IsUnit I_est.det) (Classical.propDecidable _)
    (θt + I_est⁻¹.toEuclideanLin ((T : ℝ)⁻¹ • phaseLogLikGrad K T hK p lam x θt)) θt

/-- Definitional equality for `oneStepEstimator`. -/
theorem oneStepEstimator_def {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ_tilde : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) :
    oneStepEstimator K T hK p lam θ_tilde = fun x ↦
      let θt := θ_tilde x
      let I_est := fisherInfoRate K p lam (empGatingFreq K T x) θt
      @ite _ (IsUnit I_est.det) (Classical.propDecidable _)
        (θt + I_est⁻¹.toEuclideanLin ((T : ℝ)⁻¹ • phaseLogLikGrad K T hK p lam x θt)) θt := by rfl

/-- Evaluation lemma for `oneStepEstimator`. -/
theorem oneStepEstimator_apply {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (K T : ℕ) (hK : 0 < K)
    (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ_tilde : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀)
    (x : Fin T → Bool × Bool) :
    oneStepEstimator K T hK p lam θ_tilde x =
      let θt := θ_tilde x
      let I_est := fisherInfoRate K p lam (empGatingFreq K T x) θt
      @ite _ (IsUnit I_est.det) (Classical.propDecidable _)
        (θt + I_est⁻¹.toEuclideanLin ((T : ℝ)⁻¹ • phaseLogLikGrad K T hK p lam x θt)) θt := by rfl

@[fun_prop]
theorem measurable_oneStepEstimator {I₀ : Type*} [Fintype I₀] [DecidableEq I₀] (K T : ℕ)
    (hK : 0 < K) (p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ)
    (θ_tilde : (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀) :
    Measurable (oneStepEstimator K T hK p lam θ_tilde) :=
  measurable_of_finite _

end OneStepDef

/-! ### 2. Pilot Consistency, Empirical Fisher Convergence, and Invertibility -/

section EmpiricalFisherConvergence

/-- Any estimator sequence with `√T • (θ_tilde T - θ₀) = O_P(1)` is consistent for `θ₀`. -/
theorem tendstoInProb_of_isBoundedInProb_sqrt_smul {I₀ : Type*} [Fintype I₀]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ℕ) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {θ_tilde : (T : ℕ) → Ω T → EuclideanSpace ℝ I₀} {θ₀ : EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop P (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    TendstoInProb atTop P θ_tilde θ₀ := by
  rw [tendstoInProb_iff]; intro ε hε
  rw [Metric.tendsto_nhds]; intro α hα
  obtain ⟨R, _hR_pos, hR_ev⟩ := (isBoundedInProb_iff.mp hPilot) α hα
  have hsqrt : Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgt_ev : ∀ᶠ T : ℕ in atTop, R / ε < Real.sqrt (T : ℝ) :=
    hsqrt.eventually (eventually_gt_atTop (R / ε))
  filter_upwards [eventually_gt_atTop 0, hR_ev, hgt_ev] with T hT_pos hRT hgt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos)
  have hsub : {x | ε ≤ dist (θ_tilde T x) θ₀} ⊆
      {x | R < ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖} := fun x hx ↦ by
    simp only [mem_ofPred_eq, dist_eq_norm] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    have hRlt : R < Real.sqrt (T : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    exact hRlt.trans_le (mul_le_mul_of_nonneg_left hx hsqrt_pos.le)
  exact (measureReal_mono hsub).trans_lt hRT

private lemma exists_entrywise_ball_of_mem_nhds_matrix {I₀ : Type*} [Finite I₀]
    {M₀ : Matrix I₀ I₀ ℝ} {U : Set (Matrix I₀ I₀ ℝ)} (hU : U ∈ 𝓝 M₀) :
    ∃ η > 0, ∀ M : Matrix I₀ I₀ ℝ, (∀ i j : I₀, |M i j - M₀ i j| < η) → M ∈ U := by
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  have hU' : {A : I₀ → I₀ → ℝ | (Matrix.of A : Matrix I₀ I₀ ℝ) ∈ U} ∈
      𝓝 (fun i j ↦ M₀ i j) := hU
  rw [nhds_pi, Filter.mem_pi'] at hU'
  obtain ⟨I, s, hs_nhds, hs_sub⟩ := hU'
  have hrow : ∀ i : I₀, ∃ (J : Finset I₀) (t : I₀ → Set ℝ),
      (∀ j, t j ∈ 𝓝 (M₀ i j)) ∧ (↑J : Set I₀).pi t ⊆ s i := fun i ↦ by
    have hi := hs_nhds i
    rw [nhds_pi, Filter.mem_pi'] at hi
    exact hi
  choose J t ht_nhds ht_sub using hrow
  have hrad : ∀ p : I₀ × I₀, ∃ δ > 0, Metric.ball (M₀ p.1 p.2) δ ⊆ t p.1 p.2 :=
    fun p ↦ Metric.mem_nhds_iff.mp (ht_nhds p.1 p.2)
  choose δ hδ_pos hδ_sub using hrad
  by_cases hne : (Finset.univ : Finset (I₀ × I₀)).Nonempty
  · refine ⟨Finset.univ.inf' hne δ,
      (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδ_pos p, fun M hM ↦ hs_sub fun i _ ↦ ?_⟩
    exact ht_sub i fun j _ ↦ hδ_sub (i, j) (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (hM i j).trans_le (Finset.inf'_le δ (Finset.mem_univ (i, j))))
  · refine ⟨1, one_pos, fun M _ ↦ hs_sub fun i _ ↦ ?_⟩
    exact absurd ⟨(i, i), Finset.mem_univ _⟩ hne

private lemma tendstoInProb_finiteHorizonLaw_iff_os {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {P : Measure Ω} {G Y : ℕ → Ω → Bool}
    (hG : ∀ t, Measurable (G t)) (hY : ∀ t, Measurable (Y t))
    (X : (t : ℕ) → (Fin t → Bool × Bool) → E) (c : E) :
    TendstoInProb atTop (fun t ↦ finiteHorizonLaw t P G Y) X c ↔
      TendstoInProb atTop (fun _ ↦ P) (fun t ω ↦ X t (finiteHorizonObs t G Y ω)) c := by
  simp only [tendstoInProb_iff]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [finiteHorizonLaw_def, MeasureTheory.map_measureReal_apply
    (measurable_finiteHorizonObs t hG hY) MeasurableSet.of_discrete]
  rfl

variable {I₀ Ω : Type*} [Fintype I₀] [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {θ₀ : EuclideanSpace ℝ I₀}

/-- **Empirical Fisher information convergence (`main.tex` L1716–1741)**: for every `i, j`,
`I(θ̃_T; γ̂_T)_{ij} →_{P_{θ₀, T}} I(θ₀; γ(θ₀))_{ij}`. -/
theorem tendstoInProb_fisherInfoRate_emp (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)))
    (i j : I₀) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x) i j)
      (fisherInfoRate K p lam (γ θ₀) θ₀ i j) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  have hcons := tendstoInProb_of_isBoundedInProb_sqrt_smul hPilot
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcont_at : ∀ r : Fin K, ContinuousAt (fun θ ↦ phaseFisher K p lam r θ i j) θ₀ := fun r ↦
    (continuousOn_phaseFisher hAss r i j).continuousAt
      (mem_interior_iff_mem_nhds.mp hAss.theta0_mem_interior)
  rw [tendstoInProb_iff]; intro ε hε
  have hδ_ex : ∀ r : Fin K, ∃ δ > 0, ∀ θ, dist θ θ₀ < δ →
      |phaseFisher K p lam r θ i j - phaseFisher K p lam r θ₀ i j| < ε / 2 := fun r ↦ by
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp (hcont_at r) (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun θ hθ ↦ by simpa only [Real.dist_eq] using hmap hθ⟩
  choose δ_r hδ_r_pos hδ_r_lt using hδ_ex
  have hfin_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hfin_ne δ_r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hfin_ne).mpr fun r _ ↦ hδ_r_pos r
  let M : Fin K → ℝ := fun r ↦ |phaseFisher K p lam r θ₀ i j| + 1
  have hM_pos : ∀ r : Fin K, 0 < M r := fun r ↦ by dsimp [M]; positivity
  let η : Fin K → ℝ := fun r ↦ ε / (2 * M r)
  have hη_pos : ∀ r : Fin K, 0 < η r := fun r ↦ by dsimp [η]; have := hM_pos r; positivity
  have hsum_lim : Tendsto (fun T : ℕ ↦
      (finiteHorizonLaw T (P θ₀) G Y).real {x | δ ≤ dist (θ_tilde T x) θ₀} +
      ∑ r : Fin K, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η r ≤ dist (empGatingFreq K T x r) (γ θ₀ r)}) atTop (𝓝 0) := by
    have h1 := (tendstoInProb_iff.mp hcons) δ hδ_pos
    have h2 : Tendsto (fun T : ℕ ↦ ∑ r : Fin K, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η r ≤ dist (empGatingFreq K T x r) (γ θ₀ r)}) atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun r _ ↦
        (tendstoInProb_iff.mp (tendstoInProb_empGatingFreq hDED hAss.theta0_mem r)) (η r) (hη_pos r)
      rwa [Finset.sum_const_zero] at h0
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
  refine (measureReal_mono (h₂ := measure_ne_top _ _) fun x hx ↦ ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  simp only [mem_union, mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq]
  by_contra hnot; push Not at hnot
  obtain ⟨hθ_lt, hγ_lt⟩ := hnot
  have hdiff : fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x) i j -
      fisherInfoRate K p lam (γ θ₀) θ₀ i j =
      (K : ℝ)⁻¹ * ∑ r : Fin K,
        (empGatingFreq K T x r *
            (phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j) +
          (empGatingFreq K T x r - γ θ₀ r) * phaseFisher K p lam r θ₀ i j) := by
    rw [fisherInfoRate_apply, fisherInfoRate_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hterm : ∀ r : Fin K,
      |empGatingFreq K T x r *
          (phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j) +
        (empGatingFreq K T x r - γ θ₀ r) * phaseFisher K p lam r θ₀ i j| < ε := fun r ↦ by
    have hlt1 : |empGatingFreq K T x r *
        (phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j)| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg (empGatingFreq_nonneg K T x r)]
      have hpf := hδ_r_lt r (θ_tilde T x) (hθ_lt.trans_le (Finset.inf'_le δ_r (Finset.mem_univ r)))
      calc empGatingFreq K T x r *
            |phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j|
          ≤ 1 * |phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j| :=
            mul_le_mul_of_nonneg_right (empGatingFreq_le_one K T x r) (abs_nonneg _)
        _ < ε / 2 := by simpa only [one_mul] using hpf
    have hlt2 : |(empGatingFreq K T x r - γ θ₀ r) * phaseFisher K p lam r θ₀ i j| < ε / 2 := by
      rw [abs_mul]
      have hg : |empGatingFreq K T x r - γ θ₀ r| < η r := by
        simpa only [Real.dist_eq] using hγ_lt r
      have hMr : |phaseFisher K p lam r θ₀ i j| ≤ M r := by dsimp [M]; linarith
      calc |empGatingFreq K T x r - γ θ₀ r| * |phaseFisher K p lam r θ₀ i j|
          ≤ |empGatingFreq K T x r - γ θ₀ r| * M r :=
            mul_le_mul_of_nonneg_left hMr (abs_nonneg _)
        _ < η r * M r := mul_lt_mul_of_pos_right hg (hM_pos r)
        _ = ε / 2 := by dsimp [η]; field_simp [(hM_pos r).ne']
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hlt_all : |fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x) i j -
      fisherInfoRate K p lam (γ θ₀) θ₀ i j| < ε := by
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
    have hsum_lt : |∑ r : Fin K,
        (empGatingFreq K T x r *
            (phaseFisher K p lam r (θ_tilde T x) i j - phaseFisher K p lam r θ₀ i j) +
          (empGatingFreq K T x r - γ θ₀ r) * phaseFisher K p lam r θ₀ i j)| <
        (K : ℝ) * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      exact (Finset.sum_lt_sum_of_nonempty hfin_ne fun r _ ↦ hterm r).trans_eq (by simp)
    calc (K : ℝ)⁻¹ * |∑ r : Fin K, _|
        < (K : ℝ)⁻¹ * ((K : ℝ) * ε) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hK_pos)
      _ = ε := by field_simp [hK_pos.ne']
  exact not_le_of_gt hlt_all (by simpa only [mem_ofPred_eq, Real.dist_eq] using hx)

variable [DecidableEq I₀]

/-- **Eventual invertibility of the empirical Fisher information matrix (`main.tex` L1742)**:
`P_{θ₀, T}(¬ IsUnit (I(θ̃_T; γ̂_T)).det) → 0`. -/
theorem tendsto_measureReal_isUnit_fisherInfoRate_emp
    (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    Tendsto (fun T : ℕ ↦ (finiteHorizonLaw T (P θ₀) G Y).real
      {x | ¬ IsUnit (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x)).det})
      atTop (𝓝 0) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hU_nhds : {M : Matrix I₀ I₀ ℝ | M.det ≠ 0} ∈ 𝓝 I₀_mat :=
    (Continuous.matrix_det continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hAss.fisherInfoRate_posDef.det_pos.ne')
  obtain ⟨η, hη_pos, hη_sub⟩ := exists_entrywise_ball_of_mem_nhds_matrix hU_nhds
  have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
      {x | η ≤ dist (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x) q.1 q.2)
        (I₀_mat q.1 q.2)}) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun q _ ↦
      (tendstoInProb_iff.mp (tendstoInProb_fisherInfoRate_emp hDED hAss hPilot q.1 q.2)) η hη_pos
    rwa [Finset.sum_const_zero] at h0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
  refine (measureReal_mono (h₂ := measure_ne_top _ _) fun x hx ↦ ?_).trans
    (measureReal_biUnion_finset_le _ _)
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, Real.dist_eq]
  by_contra hnot; push Not at hnot
  have hdet_ne : (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x)).det ≠ 0 :=
    hη_sub _ fun i j ↦ hnot (i, j)
  exact hx (isUnit_iff_ne_zero.mpr hdet_ne)

/-- **Consistency of the inverse empirical Fisher information matrix (`main.tex` L1779–1781)**:
for every `i, j`, `[I(θ̃_T; γ̂_T)]⁻¹_{ij} →_{P_{θ₀, T}} I₀⁻¹_{ij}`. -/
theorem tendstoInProb_inv_fisherInfoRate_emp (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)))
    (i j : I₀) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ i j)
      ((fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹ i j) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hcont_inv : ContinuousAt (Inv.inv : Matrix I₀ I₀ ℝ → Matrix I₀ I₀ ℝ) I₀_mat := by
    apply continuousAt_matrix_inv I₀_mat
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hAss.fisherInfoRate_posDef.det_pos.ne'
  have hcont_proj : Continuous (fun M : Matrix I₀ I₀ ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i : Continuous fun M : I₀ → I₀ → ℝ ↦ M i)
  have hcont_entry : ContinuousAt (fun M : Matrix I₀ I₀ ℝ ↦ M⁻¹ i j) I₀_mat :=
    hcont_proj.continuousAt.comp hcont_inv
  rw [tendstoInProb_iff]; intro ε hε
  have hU_nhds : {M : Matrix I₀ I₀ ℝ | |M⁻¹ i j - I₀_mat⁻¹ i j| < ε} ∈ 𝓝 I₀_mat := by
    have hball : Metric.ball (I₀_mat⁻¹ i j) ε ∈ 𝓝 (I₀_mat⁻¹ i j) := Metric.ball_mem_nhds _ hε
    simpa only [Set.preimage, Metric.mem_ball, Real.dist_eq] using
      hcont_entry.preimage_mem_nhds hball
  obtain ⟨η, hη_pos, hη_sub⟩ := exists_entrywise_ball_of_mem_nhds_matrix hU_nhds
  have hsum_lim : Tendsto (fun T : ℕ ↦ ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
      {x | η ≤ dist (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x) q.1 q.2)
        (I₀_mat q.1 q.2)}) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun q _ ↦
      (tendstoInProb_iff.mp (tendstoInProb_fisherInfoRate_emp hDED hAss hPilot q.1 q.2)) η hη_pos
    rwa [Finset.sum_const_zero] at h0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_lim
  refine (measureReal_mono (h₂ := measure_ne_top _ _) fun x hx ↦ ?_).trans
    (measureReal_biUnion_finset_le _ _)
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, Real.dist_eq] at hx ⊢
  by_contra hnot; push Not at hnot
  exact not_le_of_gt (hη_sub _ fun a b ↦ hnot (a, b)) hx

end EmpiricalFisherConvergence

/-! ### 3. One-Step Linearization, Normality, Consistency, Regularity, and Efficiency -/

section OneStepEfficiency

private lemma norm_toEuclideanLin_le_card_sq_mul_os {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (D : Matrix I₀ I₀ ℝ) (v : EuclideanSpace ℝ I₀) {η : ℝ} (hη : 0 ≤ η)
    (hD : ∀ i j : I₀, |D i j| ≤ η) :
    ‖D.toEuclideanLin v‖ ≤ (Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖ := by
  have hcoord : ∀ i : I₀, |(D.toEuclideanLin v) i| ≤ (Fintype.card I₀ : ℝ) * η * ‖v‖ := fun i ↦ by
    change |∑ j : I₀, D i j * v j| ≤ _
    calc |∑ j : I₀, D i j * v j|
        ≤ ∑ j : I₀, |D i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I₀, η * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hD i j) (PiLp.norm_apply_le v j) (abs_nonneg _) hη
      _ = (Fintype.card I₀ : ℝ) * η * ‖v‖ := by simp [mul_assoc]
  have hcard : (Fintype.card I₀ : ℝ) ≤ (Fintype.card I₀ : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card I₀) with hc | hc
    · simp [hc]
    · have : (1 : ℝ) ≤ (Fintype.card I₀ : ℝ) := by exact_mod_cast hc
      nlinarith
  have hsq : ‖D.toEuclideanLin v‖ ^ 2 ≤ ((Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : I₀, ‖(D.toEuclideanLin v) i‖ ^ 2
        ≤ ∑ _i : I₀, ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Fintype.card I₀ : ℝ) * ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 := by simp
      _ ≤ (Fintype.card I₀ : ℝ) ^ 2 * ((Fintype.card I₀ : ℝ) * η * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (D.toEuclideanLin v),
    show 0 ≤ (Fintype.card I₀ : ℝ) ^ 2 * η * ‖v‖ by positivity]

private lemma inv_toEuclideanLin_cancel_os {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.PosDef) (v : EuclideanSpace ℝ I₀) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hmul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  ext i; change (A⁻¹.mulVec (A.mulVec v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma inv_mul_inv_transpose_eq_os {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A : Matrix I₀ I₀ ℝ} (hA : A.PosDef) : A⁻¹ * A * A⁻¹ᵀ = A⁻¹ := by
  have hmul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hsym : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  rw [hmul, Matrix.one_mul, hsym]

private noncomputable def tailBumpBCF_os {I₀ : Type*} [Fintype I₀] (R : ℝ) :
    EuclideanSpace ℝ I₀ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min 1 (max 0 (‖z‖ - (R - 1))))
    (continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))) 1
    fun z ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left _ _

private lemma isBoundedInProb_of_tendstoInDistribution_gaussian_os {I₀ : Type*} [Fintype I₀]
    [DecidableEq I₀] {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ℕ) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    {X : (T : ℕ) → Ω T → EuclideanSpace ℝ I₀} {S : Matrix I₀ I₀ ℝ} (hS : S.PosSemidef)
    (hX_meas : ∀ T, Measurable (X T))
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) P
      (multivariateGaussian 0 S)) :
    IsBoundedInProb atTop P X := by
  rw [isBoundedInProb_iff]; intro α hα
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ ‖z‖ ^ 2) (multivariateGaussian 0 S) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id _ 2 (by simp))
  have htr_nn : 0 ≤ Matrix.trace S := by
    rw [← integral_sq_norm_multivariateGaussian hS]; exact integral_nonneg fun _ ↦ sq_nonneg _
  let R : ℝ := 1 + Real.sqrt (2 * (Matrix.trace S + 1) / α)
  have hR_gt1 : 1 < R := by
    have hsq_pos : 0 < Real.sqrt (2 * (Matrix.trace S + 1) / α) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hRm1_pos : 0 < R - 1 := sub_pos.mpr hR_gt1
  have hRm1_sq : (R - 1) ^ 2 = 2 * (Matrix.trace S + 1) / α := by
    rw [show R - 1 = Real.sqrt (2 * (Matrix.trace S + 1) / α) by ring]
    exact Real.sq_sqrt (by positivity)
  have hbf_bdd : ∀ z : EuclideanSpace ℝ I₀, ‖tailBumpBCF_os R z‖ ≤ 1 := fun z ↦ by
    change ‖min 1 (max 0 (‖z‖ - (R - 1)))‖ ≤ 1
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 _))]; exact min_le_left _ _
  have hlim_le : ∫ z, tailBumpBCF_os R z ∂(multivariateGaussian 0 S) ≤ α / 2 := by
    have hpt : ∀ z : EuclideanSpace ℝ I₀, tailBumpBCF_os R z ≤ ‖z‖ ^ 2 / (R - 1) ^ 2 := fun z ↦ by
      change min 1 (max 0 (‖z‖ - (R - 1))) ≤ ‖z‖ ^ 2 / (R - 1) ^ 2
      by_cases hz : ‖z‖ ≤ R - 1
      · rw [max_eq_left (by linarith), min_eq_right zero_le_one]; positivity
      · push Not at hz
        exact (min_le_left _ _).trans ((one_le_div (sq_pos_of_pos hRm1_pos)).mpr
          (pow_le_pow_left₀ hRm1_pos.le hz.le 2))
    have hbf_int : Integrable (fun z ↦ tailBumpBCF_os R z) (multivariateGaussian 0 S) :=
      Integrable.of_bound (tailBumpBCF_os R).continuous.aestronglyMeasurable 1 (ae_of_all _ hbf_bdd)
    calc ∫ z, tailBumpBCF_os R z ∂(multivariateGaussian 0 S)
        ≤ (∫ z, ‖z‖ ^ 2 ∂(multivariateGaussian 0 S)) / (R - 1) ^ 2 := by
          rw [← integral_div]; exact integral_mono hbf_int (hint_sq.div_const _) hpt
      _ ≤ (Matrix.trace S + 1) / (R - 1) ^ 2 := by
          rw [integral_sq_norm_multivariateGaussian hS]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = α / 2 := by rw [hRm1_sq]; field_simp [hα.ne', (by linarith : Matrix.trace S + 1 ≠ 0)]
  refine ⟨R, zero_lt_one.trans hR_gt1, ?_⟩
  have hev := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
    aemeasurable_id).mp hX (tailBumpBCF_os R)).eventually (gt_mem_nhds (by linarith :
    ∫ z, tailBumpBCF_os R z ∂(multivariateGaussian 0 S) < α))
  filter_upwards [hev] with T hT
  have hmeas_set : MeasurableSet {ω | R < ‖X T ω‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (hX_meas T))
  have hint_bf : Integrable (fun ω ↦ tailBumpBCF_os R (X T ω)) (P T) :=
    Integrable.of_bound
      ((tailBumpBCF_os R).continuous.measurable.comp (hX_meas T)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hbf_bdd (X T ω))
  have hprob_le : (P T).real {ω | R < ‖X T ω‖} ≤ ∫ ω, tailBumpBCF_os R (X T ω) ∂(P T) := by
    calc (P T).real {ω | R < ‖X T ω‖}
        = ∫ ω, {ω | R < ‖X T ω‖}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P T) := by
          rw [integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, tailBumpBCF_os R (X T ω) ∂(P T) :=
          integral_mono ((integrable_const 1).indicator hmeas_set) hint_bf fun ω ↦ by
            by_cases hω : R < ‖X T ω‖
            · rw [Set.indicator_of_mem hω]
              exact le_min le_rfl (le_max_of_le_right (by linarith))
            · rw [Set.indicator_of_notMem hω]
              exact le_min zero_le_one (le_max_left 0 _)
  exact hprob_le.trans_lt hT

variable {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀] [MeasurableSpace Ω] {K D : ℕ} {hK : 0 < K}
  {Θ : Set (EuclideanSpace ℝ I₀)} {p lam : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {P : EuclideanSpace ℝ I₀ → Measure Ω} {Z G Y : ℕ → Ω → Bool} {U : ℕ → Ω → ℝ}
  {Φ : (t : ℕ) → (Fin t → Bool × Bool) × ℝ → Bool} {γ : EuclideanSpace ℝ I₀ → Fin K → ℝ}
  {θ₀ : EuclideanSpace ℝ I₀}

/-- **Asymptotic Linearization of the One-Step Estimator (`main.tex` L1743–1792)**:
`√T • (θ̂_T^{os} - θ₀) - I₀⁻¹ Δ_T(θ₀) →_{P_{θ₀, T}} 0`. -/
theorem ded_onestep_linearization (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
        (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹.toEuclideanLin
          (dedNormalizedScore K T hK p lam θ₀ x)) 0 := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  obtain ⟨ρ, hρ_pos, C, hC0, _hball, htay⟩ := exists_ball_binScore_taylor hAss
  let M_inv : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹‖ + 1
  let M_I0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat‖ + 1
  have hMinv_pos : 0 < M_inv := by positivity
  have hMI0_pos : 0 < M_I0 := by positivity
  let d2 : ℝ := (Fintype.card I₀ : ℝ) ^ 2
  have hd2_nn : 0 ≤ d2 := sq_nonneg _
  have hdet_lin : ∀ (T : ℕ), 0 < T → ∀ (x : Fin T → Bool × Bool) (η₁ η₂ : ℝ),
      0 ≤ η₁ → 0 ≤ η₂ → d2 * η₁ ≤ 1 →
      IsUnit (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x)).det →
      ‖θ_tilde T x - θ₀‖ < ρ →
      (∀ i j : I₀,
        |((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ - I₀_mat⁻¹) i j| ≤ η₁) →
      (∀ i j : I₀, |(empHessAvg K T hK lam x θ₀ + I₀_mat) i j| ≤ η₂) →
      ‖Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
          I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)‖ ≤
        d2 * η₁ * ‖dedNormalizedScore K T hK p lam θ₀ x‖ +
        d2 * η₁ * (M_I0 * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) +
        (M_inv + 1) * (d2 * η₂ * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) +
        (M_inv + 1) * (C * ‖θ_tilde T x - θ₀‖ *
          ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) := by
    intro T hT_pos x η₁ η₂ hη₁ hη₂ hd2η₁ hunit hlt hE₁ hE₂
    have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_rpos
    let h : EuclideanSpace ℝ I₀ := θ_tilde T x - θ₀
    let v : EuclideanSpace ℝ I₀ := Real.sqrt (T : ℝ) • h
    let Δ : EuclideanSpace ℝ I₀ := dedNormalizedScore K T hK p lam θ₀ x
    let I_est : Matrix I₀ I₀ ℝ := fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x)
    let H_avg : Matrix I₀ I₀ ℝ := empHessAvg K T hK lam x θ₀
    let E₁ : Matrix I₀ I₀ ℝ := I_est⁻¹ - I₀_mat⁻¹
    let E₂ : Matrix I₀ I₀ ℝ := H_avg + I₀_mat
    let R₁ : EuclideanSpace ℝ I₀ :=
      (Real.sqrt (T : ℝ))⁻¹ • phaseLogLikGrad K T hK p lam x (θ_tilde T x) - Δ -
        H_avg.toEuclideanLin v
    have hinv_T : Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ :=
      mul_right_cancel₀ hsqrt_pos.ne' (by
        rw [mul_assoc, mul_comm (T : ℝ)⁻¹, ← mul_assoc, Real.mul_self_sqrt hT_rpos.le,
          mul_inv_cancel₀ hT_rpos.ne', inv_mul_cancel₀ hsqrt_pos.ne'])
    have hinv_T' : (T : ℝ)⁻¹ * Real.sqrt (T : ℝ) = (Real.sqrt (T : ℝ))⁻¹ := by
      rw [mul_comm]; exact hinv_T
    have hsum_eq : phaseLogLikGrad K T hK p lam x (θ_tilde T x) -
        phaseLogLikGrad K T hK p lam x θ₀ -
        (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h =
        ∑ t : Fin T, boolVal (x t).1 •
          (binScore (fun ϑ ↦ p ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩)
              (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 (θ₀ + h) -
            binScore (fun ϑ ↦ p ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩)
              (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ₀ -
            (binHessian (fun ϑ ↦ lam ϑ ⟨t.1 % K, Nat.mod_lt t.1 hK⟩) (x t).2 θ₀).toEuclideanLin
              h) := by
      have hth : θ₀ + h = θ_tilde T x := add_sub_cancel θ₀ (θ_tilde T x)
      rw [← hth, phaseLogLikGrad_apply, phaseLogLikGrad_apply, phaseLogLikHess_apply,
        map_sum Matrix.toEuclideanLin, LinearMap.sum_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_sub]
    have hsum_le : ‖phaseLogLikGrad K T hK p lam x (θ_tilde T x) -
        phaseLogLikGrad K T hK p lam x θ₀ -
        (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h‖ ≤ (T : ℝ) * (C * ‖h‖ ^ 2) := by
      rw [hsum_eq]
      calc ‖∑ t : Fin T, boolVal (x t).1 • _‖
          ≤ ∑ t : Fin T, ‖boolVal (x t).1 • _‖ := norm_sum_le _ _
        _ ≤ ∑ _t : Fin T, (C * ‖h‖ ^ 2) := Finset.sum_le_sum fun t _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (boolVal_nonneg _)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (boolVal_le_one _)).trans
              (htay ⟨t.1 % K, Nat.mod_lt t.1 hK⟩ (x t).2 h hlt)
        _ = (T : ℝ) * (C * ‖h‖ ^ 2) := by simp
    have hR₁_le : ‖R₁‖ ≤ C * ‖h‖ * ‖v‖ := by
      have hscale : R₁ = (Real.sqrt (T : ℝ))⁻¹ •
          (phaseLogLikGrad K T hK p lam x (θ_tilde T x) - phaseLogLikGrad K T hK p lam x θ₀ -
            (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h) := by
        dsimp only [R₁, Δ, H_avg, v]
        rw [dedNormalizedScore_eq_phaseLogLikGrad, empHessAvg_apply,
          map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, LinearMap.map_smul, smul_smul,
          hinv_T', smul_sub, smul_sub]
      rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      calc (Real.sqrt (T : ℝ))⁻¹ * ‖phaseLogLikGrad K T hK p lam x (θ_tilde T x) -
              phaseLogLikGrad K T hK p lam x θ₀ -
              (phaseLogLikHess K T hK lam x θ₀).toEuclideanLin h‖
          ≤ (Real.sqrt (T : ℝ))⁻¹ * ((T : ℝ) * (C * ‖h‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_pos.le)
        _ = C * ‖h‖ * (Real.sqrt (T : ℝ) * ‖h‖) := by
            apply mul_left_cancel₀ hsqrt_pos.ne'
            rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
            calc (T : ℝ) * (C * ‖h‖ ^ 2)
                = (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (C * ‖h‖ ^ 2) := by
                  rw [Real.mul_self_sqrt hT_rpos.le]
              _ = Real.sqrt (T : ℝ) * (C * ‖h‖ * (Real.sqrt (T : ℝ) * ‖h‖)) := by ring
        _ = C * ‖h‖ * ‖v‖ := by dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
    have hIest_op : ∀ w : EuclideanSpace ℝ I₀, ‖I_est⁻¹.toEuclideanLin w‖ ≤ (M_inv + 1) * ‖w‖ := by
      intro w
      have hdecomp : I_est⁻¹.toEuclideanLin w =
          I₀_mat⁻¹.toEuclideanLin w + E₁.toEuclideanLin w := by
        dsimp only [E₁]; rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]; abel
      rw [hdecomp]
      have h1 : ‖I₀_mat⁻¹.toEuclideanLin w‖ ≤ M_inv * ‖w‖ := by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
        exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (by dsimp [M_inv]; linarith) (norm_nonneg w))
      have h2 : ‖E₁.toEuclideanLin w‖ ≤ 1 * ‖w‖ :=
        (norm_toEuclideanLin_le_card_sq_mul_os E₁ w hη₁ hE₁).trans
          (mul_le_mul_of_nonneg_right hd2η₁ (norm_nonneg w))
      linarith [norm_add_le (I₀_mat⁻¹.toEuclideanLin w) (E₁.toEuclideanLin w)]
    have hsplit : Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
        I₀_mat⁻¹.toEuclideanLin Δ =
        E₁.toEuclideanLin Δ - E₁.toEuclideanLin (I₀_mat.toEuclideanLin v) +
          I_est⁻¹.toEuclideanLin (E₂.toEuclideanLin v) + I_est⁻¹.toEuclideanLin R₁ := by
      have hos : oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ =
          h + I_est⁻¹.toEuclideanLin
            ((T : ℝ)⁻¹ • phaseLogLikGrad K T hK p lam x (θ_tilde T x)) := by
        rw [oneStepEstimator_apply, ite_eq_left hunit]; dsimp only [h, I_est]; abel
      have hgrad_split : (Real.sqrt (T : ℝ))⁻¹ • phaseLogLikGrad K T hK p lam x (θ_tilde T x) =
          Δ + H_avg.toEuclideanLin v + R₁ := by dsimp only [R₁]; abel
      rw [hos, smul_add, ← LinearMap.map_smul, smul_smul, hinv_T, hgrad_split]
      have hlin_Iest : I_est⁻¹.toEuclideanLin (Δ + H_avg.toEuclideanLin v + R₁) =
          I_est⁻¹.toEuclideanLin Δ + I_est⁻¹.toEuclideanLin (H_avg.toEuclideanLin v) +
            I_est⁻¹.toEuclideanLin R₁ := by
        rw [map_add, map_add]
      have hE₁_Δ : E₁.toEuclideanLin Δ = I_est⁻¹.toEuclideanLin Δ - I₀_mat⁻¹.toEuclideanLin Δ := by
        dsimp only [E₁]; rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
      have hE₁_v : E₁.toEuclideanLin (I₀_mat.toEuclideanLin v) =
          I_est⁻¹.toEuclideanLin (I₀_mat.toEuclideanLin v) - v := by
        dsimp only [E₁]
        rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inv_toEuclideanLin_cancel_os hI₀ v]
      have hE₂_v : I_est⁻¹.toEuclideanLin (E₂.toEuclideanLin v) =
          I_est⁻¹.toEuclideanLin (H_avg.toEuclideanLin v) +
            I_est⁻¹.toEuclideanLin (I₀_mat.toEuclideanLin v) := by
        dsimp only [E₂]; rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_add]
      rw [hlin_Iest, hE₁_Δ, hE₁_v, hE₂_v]; dsimp only [v]; abel
    have hb1 : ‖E₁.toEuclideanLin Δ‖ ≤ d2 * η₁ * ‖Δ‖ :=
      norm_toEuclideanLin_le_card_sq_mul_os E₁ Δ hη₁ hE₁
    have hb2 : ‖E₁.toEuclideanLin (I₀_mat.toEuclideanLin v)‖ ≤ d2 * η₁ * (M_I0 * ‖v‖) := by
      have hI0v : ‖I₀_mat.toEuclideanLin v‖ ≤ M_I0 * ‖v‖ := by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
        exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (by dsimp [M_I0]; linarith) (norm_nonneg v))
      exact (norm_toEuclideanLin_le_card_sq_mul_os E₁ (I₀_mat.toEuclideanLin v) hη₁ hE₁).trans
        (mul_le_mul_of_nonneg_left hI0v (by positivity))
    have hb3 : ‖I_est⁻¹.toEuclideanLin (E₂.toEuclideanLin v)‖ ≤ (M_inv + 1) * (d2 * η₂ * ‖v‖) :=
      (hIest_op (E₂.toEuclideanLin v)).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_card_sq_mul_os E₂ v hη₂ hE₂)
          (by positivity))
    have hb4 : ‖I_est⁻¹.toEuclideanLin R₁‖ ≤ (M_inv + 1) * (C * ‖h‖ * ‖v‖) :=
      (hIest_op R₁).trans (mul_le_mul_of_nonneg_left hR₁_le (by positivity))
    rw [hsplit]
    have htri1 := norm_add_le
      (E₁.toEuclideanLin Δ - E₁.toEuclideanLin (I₀_mat.toEuclideanLin v) +
        I_est⁻¹.toEuclideanLin (E₂.toEuclideanLin v)) (I_est⁻¹.toEuclideanLin R₁)
    have htri2 := norm_add_le
      (E₁.toEuclideanLin Δ - E₁.toEuclideanLin (I₀_mat.toEuclideanLin v))
      (I_est⁻¹.toEuclideanLin (E₂.toEuclideanLin v))
    have htri3 := norm_sub_le (E₁.toEuclideanLin Δ) (E₁.toEuclideanLin (I₀_mat.toEuclideanLin v))
    linarith
  have hhess_law : ∀ i j : I₀, TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ empHessAvg K T hK lam x θ₀ i j) (-I₀_mat i j) := fun i j ↦
    (tendstoInProb_finiteHorizonLaw_iff_os hDED.measurable_G hDED.measurable_Y _ _).mpr
      (tendstoInProb_empHessAvg hDED hAss i j)
  have hscore_bdd := isBoundedInProb_of_tendstoInDistribution_gaussian_os hI₀.posSemidef
    (fun T ↦ measurable_dedNormalizedScore K T hK p lam θ₀)
    (ded_score_tendstoInDistribution hDED hAss)
  have hcons := tendstoInProb_of_isBoundedInProb_sqrt_smul hPilot
  rw [tendstoInProb_iff]; intro ε hε; rw [Metric.tendsto_nhds]; intro α hα
  obtain ⟨R_Δ, hRΔ_pos, hRΔ_ev⟩ := (isBoundedInProb_iff.mp hscore_bdd) (α / 6) (by positivity)
  obtain ⟨R_v, hRv_pos, hRv_ev⟩ := (isBoundedInProb_iff.mp hPilot) (α / 6) (by positivity)
  let η₁ : ℝ := min (1 / (d2 + 1)) (ε / (4 * (d2 + 1) * (R_Δ + M_I0 * R_v) + 1))
  let η₂ : ℝ := ε / (4 * (M_inv + 1) * (d2 + 1) * R_v + 1)
  let δ' : ℝ := min ρ (ε / (4 * (M_inv + 1) * (C + 1) * R_v + 1))
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hη₂_pos : 0 < η₂ := by positivity
  have hδ'_pos : 0 < δ' := lt_min hρ_pos (by positivity)
  have hunit_ev := (tendsto_measureReal_isUnit_fisherInfoRate_emp hDED hAss hPilot).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < α / 6))
  have hcons_ev := ((tendstoInProb_iff.mp hcons) δ' hδ'_pos).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < α / 6))
  have hinv_ev : ∀ᶠ T : ℕ in atTop,
      ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η₁ ≤ dist ((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ q.1 q.2)
          (I₀_mat⁻¹ q.1 q.2)} < α / 6 := by
    have hsum : Tendsto (fun T : ℕ ↦ ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η₁ ≤ dist ((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ q.1 q.2)
          (I₀_mat⁻¹ q.1 q.2)}) atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun q _ ↦
        (tendstoInProb_iff.mp (tendstoInProb_inv_fisherInfoRate_emp hDED hAss hPilot q.1 q.2))
          η₁ hη₁_pos
      rwa [Finset.sum_const_zero] at h0
    exact hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 6))
  have hhess_ev : ∀ᶠ T : ℕ in atTop,
      ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η₂ ≤ dist (empHessAvg K T hK lam x θ₀ q.1 q.2) (-I₀_mat q.1 q.2)} < α / 6 := by
    have hsum : Tendsto (fun T : ℕ ↦ ∑ q : I₀ × I₀, (finiteHorizonLaw T (P θ₀) G Y).real
        {x | η₂ ≤ dist (empHessAvg K T hK lam x θ₀ q.1 q.2) (-I₀_mat q.1 q.2)}) atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum (Finset.univ : Finset (I₀ × I₀)) fun q _ ↦
        (tendstoInProb_iff.mp (hhess_law q.1 q.2)) η₂ hη₂_pos
      rwa [Finset.sum_const_zero] at h0
    exact hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 6))
  filter_upwards [eventually_gt_atTop 0, hunit_ev, hRΔ_ev, hRv_ev, hcons_ev, hinv_ev, hhess_ev]
    with T hT_pos hunitT hRΔT hRvT hconsT hinvT hhessT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let μ := finiteHorizonLaw T (P θ₀) G Y
  let E_unit : Set (Fin T → Bool × Bool) :=
    {x | ¬ IsUnit (fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x)).det}
  let E_score : Set (Fin T → Bool × Bool) := {x | R_Δ < ‖dedNormalizedScore K T hK p lam θ₀ x‖}
  let E_pilot : Set (Fin T → Bool × Bool) :=
    {x | R_v < ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖}
  let E_cons : Set (Fin T → Bool × Bool) := {x | δ' ≤ dist (θ_tilde T x) θ₀}
  let E_inv : Set (Fin T → Bool × Bool) := ⋃ q ∈ (Finset.univ : Finset (I₀ × I₀)),
    {x | η₁ ≤ dist ((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ q.1 q.2)
      (I₀_mat⁻¹ q.1 q.2)}
  let E_hess : Set (Fin T → Bool × Bool) := ⋃ q ∈ (Finset.univ : Finset (I₀ × I₀)),
    {x | η₂ ≤ dist (empHessAvg K T hK lam x θ₀ q.1 q.2) (-I₀_mat q.1 q.2)}
  have hsub : {x | ε ≤ dist (Real.sqrt (T : ℝ) •
      (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
      I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) 0} ⊆
      ((((E_unit ∪ E_score) ∪ E_pilot) ∪ E_cons) ∪ E_inv) ∪ E_hess := by
    intro x hge
    by_contra hnot
    simp only [mem_union, not_or, E_unit, E_score, E_pilot, E_cons, E_inv, E_hess, mem_iUnion,
      Finset.mem_univ, exists_true_left, mem_ofPred_eq, not_exists, not_le, not_lt, not_not,
      Prod.forall, Real.dist_eq, sub_neg_eq_add] at hnot
    obtain ⟨⟨⟨⟨⟨hunit, hΔ_le⟩, hv_le⟩, hh_lt⟩, hE₁_lt⟩, hE₂_lt⟩ := hnot
    rw [dist_eq_norm] at hh_lt
    have hd2η₁ : d2 * η₁ ≤ 1 := by
      have h1 : η₁ ≤ 1 / (d2 + 1) := min_le_left _ _
      calc d2 * η₁ ≤ (d2 + 1) * (1 / (d2 + 1)) := by gcongr; linarith
        _ = 1 := by field_simp [(by positivity : d2 + 1 ≠ 0)]
    have hlin := hdet_lin T hT_pos x η₁ η₂ hη₁_pos.le hη₂_pos.le hd2η₁ hunit
      (hh_lt.trans_le (min_le_left _ _)) (fun i j ↦ (hE₁_lt i j).le) (fun i j ↦ (hE₂_lt i j).le)
    have hbound12 : d2 * η₁ * ‖dedNormalizedScore K T hK p lam θ₀ x‖ +
        d2 * η₁ * (M_I0 * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) < ε / 4 := by
      have hη₁_le : η₁ ≤ ε / (4 * (d2 + 1) * (R_Δ + M_I0 * R_v) + 1) := min_le_right _ _
      have hden_pos : 0 < 4 * (d2 + 1) * (R_Δ + M_I0 * R_v) + 1 := by positivity
      calc d2 * η₁ * ‖dedNormalizedScore K T hK p lam θ₀ x‖ +
              d2 * η₁ * (M_I0 * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖)
          ≤ (d2 + 1) * η₁ * (R_Δ + M_I0 * R_v) := by
            have ha : d2 * η₁ * ‖dedNormalizedScore K T hK p lam θ₀ x‖ ≤
                (d2 + 1) * η₁ * R_Δ := by gcongr; linarith
            have hb : d2 * η₁ * (M_I0 * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) ≤
                (d2 + 1) * η₁ * (M_I0 * R_v) := by gcongr; linarith
            linarith
        _ ≤ (d2 + 1) * (ε / (4 * (d2 + 1) * (R_Δ + M_I0 * R_v) + 1)) * (R_Δ + M_I0 * R_v) := by
            gcongr
        _ = (4 * (d2 + 1) * (R_Δ + M_I0 * R_v)) /
              (4 * (d2 + 1) * (R_Δ + M_I0 * R_v) + 1) * (ε / 4) := by ring
        _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right ((div_lt_one hden_pos).mpr (by linarith))
            (by positivity)
        _ = ε / 4 := one_mul _
    have hbound3 : (M_inv + 1) * (d2 * η₂ * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) < ε / 4 := by
      have hden_pos : 0 < 4 * (M_inv + 1) * (d2 + 1) * R_v + 1 := by positivity
      calc (M_inv + 1) * (d2 * η₂ * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖)
          ≤ (M_inv + 1) * ((d2 + 1) * η₂ * R_v) := by gcongr; linarith
        _ = (4 * (M_inv + 1) * (d2 + 1) * R_v) /
              (4 * (M_inv + 1) * (d2 + 1) * R_v + 1) * (ε / 4) := by dsimp [η₂]; ring
        _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right ((div_lt_one hden_pos).mpr (by linarith))
            (by positivity)
        _ = ε / 4 := one_mul _
    have hbound4 : (M_inv + 1) * (C * ‖θ_tilde T x - θ₀‖ *
        ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖) < ε / 4 := by
      have hδ'_le : ‖θ_tilde T x - θ₀‖ ≤ ε / (4 * (M_inv + 1) * (C + 1) * R_v + 1) :=
        hh_lt.le.trans (min_le_right _ _)
      have hden_pos : 0 < 4 * (M_inv + 1) * (C + 1) * R_v + 1 := by positivity
      calc (M_inv + 1) * (C * ‖θ_tilde T x - θ₀‖ * ‖Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)‖)
          ≤ (M_inv + 1) * ((C + 1) * (ε / (4 * (M_inv + 1) * (C + 1) * R_v + 1)) * R_v) := by
            gcongr; linarith
        _ = (4 * (M_inv + 1) * (C + 1) * R_v) /
              (4 * (M_inv + 1) * (C + 1) * R_v + 1) * (ε / 4) := by ring
        _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right ((div_lt_one hden_pos).mpr (by linarith))
            (by positivity)
        _ = ε / 4 := one_mul _
    rw [mem_ofPred_eq, dist_zero_right] at hge
    linarith
  have hle_sum : μ.real {x | ε ≤ dist (Real.sqrt (T : ℝ) •
      (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
      I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) 0} ≤
      μ.real E_unit + μ.real E_score + μ.real E_pilot + μ.real E_cons +
      (∑ q : I₀ × I₀, μ.real {x | η₁ ≤
        dist ((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ q.1 q.2)
          (I₀_mat⁻¹ q.1 q.2)}) +
      (∑ q : I₀ × I₀, μ.real
        {x | η₂ ≤ dist (empHessAvg K T hK lam x θ₀ q.1 q.2) (-I₀_mat q.1 q.2)}) := by
    have h1 := measureReal_mono (μ := μ) (h₂ := measure_ne_top μ _) hsub
    have h2 := measureReal_union_le (μ := μ) ((((E_unit ∪ E_score) ∪ E_pilot) ∪ E_cons) ∪ E_inv)
      E_hess
    have h3 := measureReal_union_le (μ := μ) (((E_unit ∪ E_score) ∪ E_pilot) ∪ E_cons) E_inv
    have h4 := measureReal_union_le (μ := μ) ((E_unit ∪ E_score) ∪ E_pilot) E_cons
    have h5 := measureReal_union_le (μ := μ) (E_unit ∪ E_score) E_pilot
    have h6 := measureReal_union_le (μ := μ) E_unit E_score
    have h7 := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (I₀ × I₀))
      (fun q ↦ {x | η₁ ≤ dist
        ((fisherInfoRate K p lam (empGatingFreq K T x) (θ_tilde T x))⁻¹ q.1 q.2)
        (I₀_mat⁻¹ q.1 q.2)})
    have h8 := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (I₀ × I₀))
      (fun q ↦ {x | η₂ ≤ dist (empHessAvg K T hK lam x θ₀ q.1 q.2) (-I₀_mat q.1 q.2)})
    linarith
  linarith

/-- **Asymptotic Normality of the One-Step Estimator (`thm:onestep_efficient`, `main.tex`
L631–635, L1793–1800)**: `√T • (θ̂_T^{os} - θ₀) ⇒ N(0, I₀⁻¹)` under `P_{θ₀, T}`. -/
theorem ded_onestep_asymptotic_normal (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    TendstoInDistribution
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  have hcont_lin : Continuous (fun z : EuclideanSpace ℝ I₀ ↦ I₀_mat⁻¹.toEuclideanLin z) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).continuous.congr fun z ↦
      Matrix.toEuclideanCLM_apply I₀_mat⁻¹ z
  have hlin_dist0 := (ded_score_tendstoInDistribution hDED hAss).continuous_comp hcont_lin
  have hmap_eq : (multivariateGaussian 0 I₀_mat).map (fun z ↦ I₀_mat⁻¹.toEuclideanLin z) =
      (multivariateGaussian 0 I₀_mat⁻¹).map id := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ I₀) hI₀.posSemidef I₀_mat⁻¹ 0
    simp only [add_zero, map_zero, inv_mul_inv_transpose_eq_os hI₀] at haff
    rw [haff, Measure.map_id]
  have hlin_dist : TendstoInDistribution
      (fun (T : ℕ) x ↦ I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y) (multivariateGaussian 0 I₀_mat⁻¹) :=
    ⟨hlin_dist0.forall_aemeasurable, aemeasurable_id,
      (Subtype.ext hmap_eq :
        (⟨(multivariateGaussian 0 I₀_mat).map (fun z ↦ I₀_mat⁻¹.toEuclideanLin z),
          inferInstance⟩ : ProbabilityMeasure _) =
        ⟨(multivariateGaussian 0 I₀_mat⁻¹).map id, inferInstance⟩) ▸ hlin_dist0.tendsto⟩
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_dist
    (fun T ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  refine ((tendstoInProb_iff.mp (ded_onestep_linearization hDED hAss hPilot)) ε hε).congr fun T ↦
    congrArg (finiteHorizonLaw T (P θ₀) G Y).real ?_
  ext x; simp [dist_eq_norm, I₀_mat]

/-- **Consistency of the One-Step Estimator**: `θ̂_T^{os} →_{P_{θ₀, T}} θ₀`. -/
theorem ded_onestep_consistent (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ oneStepEstimator K T hK p lam (θ_tilde T) x) θ₀ := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  exact tendstoInProb_of_isBoundedInProb_sqrt_smul
    (isBoundedInProb_of_tendstoInDistribution_gaussian_os
      hAss.fisherInfoRate_posDef.inv.posSemidef (fun _ ↦ measurable_of_finite _)
      (ded_onestep_asymptotic_normal hDED hAss hPilot))

/-- **Eventual interior membership of the one-step estimator (`main.tex` footnote L612)**:
`P_{θ₀, T}(θ̂_T^{os} ∉ int(Θ)) → 0`. -/
theorem oneStepEstimator_mem_interior_eventually (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    Tendsto (fun T : ℕ ↦ (finiteHorizonLaw T (P θ₀) G Y).real
      {x | oneStepEstimator K T hK p lam (θ_tilde T) x ∉ interior Θ}) atTop (𝓝 0) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hAss.theta0_mem_interior
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
    ((tendstoInProb_iff.mp (ded_onestep_consistent hDED hAss hPilot)) ρ hρ_pos)
  refine measureReal_mono fun x hx ↦ ?_
  by_contra hlt
  exact hx (hball (Metric.mem_ball.mpr (not_le.mp hlt)))

/-- **Eventual parameter-space membership of the one-step estimator (`main.tex` L612)**:
`P_{θ₀, T}(θ̂_T^{os} ∉ Θ) → 0`. -/
theorem oneStepEstimator_mem_eventually (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    Tendsto (fun T : ℕ ↦ (finiteHorizonLaw T (P θ₀) G Y).real
      {x | oneStepEstimator K T hK p lam (θ_tilde T) x ∉ Θ}) atTop (𝓝 0) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
    (oneStepEstimator_mem_interior_eventually hDED hAss hPilot)
  exact measureReal_mono fun _ hx hmem ↦ hx (interior_subset hmem)

/-- **Local Regularity of the One-Step Estimator (`thm:onestep_efficient`, `main.tex` L636–641,
L1801–1824)**: for every local perturbation `h : EuclideanSpace ℝ I₀`,
`√T • (θ̂_T^{os} - θ₀ - (√T)⁻¹ • h) ⇒ N(0, I₀⁻¹)` under `P_{θ₀ + h / √T, T}`. -/
theorem ded_onestep_regular (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀)))
    (h : EuclideanSpace ℝ I₀) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    TendstoInDistribution
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) •
        (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := hDED.isProbabilityMeasure hAss.theta0_mem
  let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
    isProbabilityMeasure_finiteHorizonLaw T hDED.measurable_G hDED.measurable_Y
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  let I₀_mat := fisherInfoRate K p lam (γ θ₀) θ₀
  have hI₀ : I₀_mat.PosDef := hAss.fisherInfoRate_posDef
  let P₀ : (T : ℕ) → Measure (Fin T → Bool × Bool) := fun T ↦ finiteHorizonLaw T (P θ₀) G Y
  let Q : (T : ℕ) → Measure (Fin T → Bool × Bool) :=
    fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h)
  let Δ_seq : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀ :=
    fun T ↦ dedNormalizedScore K T hK p lam θ₀
  let Λ_seq : (T : ℕ) → (Fin T → Bool × Bool) → ℝ :=
    fun T ↦ dedLLR Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h) θ₀
  let R_seq : (T : ℕ) → (Fin T → Bool × Bool) → ℝ := fun T x ↦
    Λ_seq T x - (⟪h, Δ_seq T x⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)
  have hscore_shift : TendstoInDistribution Δ_seq atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) Q
      (multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat) :=
    tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion
      (Δ_seq := Δ_seq) (Λ_seq := Λ_seq) (R_seq := R_seq) (μ := 0) (h := h) (I_mat := I₀_mat)
      hI₀.posSemidef (ded_score_tendstoInDistribution hDED hAss) HasLaw.id HasLaw.id
      (fun T ↦ (measurable_dedNormalizedScore K T hK p lam θ₀).aemeasurable)
      (fun T ↦ (measurable_dedLLR Θ P G Y θ₀ T _ _).aemeasurable)
      (Eventually.of_forall fun T x ↦ by dsimp only [R_seq]; rw [inner_zero_right]; ring)
      (fun ε hε ↦ ((tendstoInProb_iff.mp
          (prop_lan_expansion hDED hAss ⟨‖h‖, fun _ ↦ le_rfl⟩)) ε hε).congr fun T ↦
        congrArg (P₀ T).real (by ext x; simp [R_seq, Λ_seq, Δ_seq, I₀_mat]))
      (Eventually.of_forall fun T ↦ by
        dsimp only [Q, P₀]; rw [← safeLaw_base Θ P G Y hAss.theta0_mem T]
        exact safeLaw_absolutelyContinuous hDED hAss T _ _)
      (Eventually.of_forall fun T ↦ by
        dsimp only [Q, P₀]; rw [← safeLaw_base Θ P G Y hAss.theta0_mem T]
        exact safeLaw_rnDeriv_ae_eq_exp_dedLLR hDED hAss T _ _)
  have hcont_aff : Continuous (fun z : EuclideanSpace ℝ I₀ ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat⁻¹).continuous.congr fun z ↦
      Matrix.toEuclideanCLM_apply I₀_mat⁻¹ z).add continuous_const
  have hlin_Q0 := hscore_shift.continuous_comp hcont_aff
  have hmap_Q : (multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat).map
      (fun z ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)) = (multivariateGaussian 0 I₀_mat⁻¹).map id := by
    rw [zero_add, TauCeti.Probability.map_affine_multivariateGaussian _ hI₀.posSemidef I₀_mat⁻¹
      (-h), inv_toEuclideanLin_cancel_os hI₀ h, add_neg_cancel, inv_mul_inv_transpose_eq_os hI₀,
      Measure.map_id]
  have hlin_Q : TendstoInDistribution
      (fun (T : ℕ) x ↦ I₀_mat⁻¹.toEuclideanLin (Δ_seq T x) + (-h)) atTop
      (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀) Q (multivariateGaussian 0 I₀_mat⁻¹) :=
    ⟨hlin_Q0.forall_aemeasurable, aemeasurable_id,
      (Subtype.ext hmap_Q :
        (⟨(multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat).map
          (fun z ↦ I₀_mat⁻¹.toEuclideanLin z + (-h)), inferInstance⟩ : ProbabilityMeasure _) =
        ⟨(multivariateGaussian 0 I₀_mat⁻¹).map id, inferInstance⟩) ▸ hlin_Q0.tendsto⟩
  have hcont_Q : IsContiguous atTop Q P₀ :=
    (prop_lan_contiguity hDED hAss ⟨‖h‖, fun _ ↦ le_rfl⟩).2
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_Q
    (fun T ↦ (measurable_of_finite _).aemeasurable) fun ε hε ↦ ?_
  have hP0_lim : Tendsto (fun T : ℕ ↦ (P₀ T).real {x | ε ≤
      dist (Real.sqrt (T : ℝ) •
          (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
        (I₀_mat⁻¹.toEuclideanLin (Δ_seq T x) + (-h))}) atTop (𝓝 0) := by
    refine ((tendstoInProb_iff.mp (ded_onestep_linearization hDED hAss hPilot)) ε hε).congr'
      ((eventually_gt_atTop 0).mono fun T hT ↦ congrArg (P₀ T).real ?_)
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
    ext x
    simp only [mem_ofPred_eq, dist_eq_norm, sub_zero, Δ_seq]
    have heq : Real.sqrt (T : ℝ) •
          (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h) -
        (I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x) + (-h)) =
        Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀) -
          I₀_mat⁻¹.toEuclideanLin (dedNormalizedScore K T hK p lam θ₀ x) := by
      rw [smul_sub, smul_inv_smul₀ hsqrt_pos.ne']; abel
    rw [heq]
  exact hcont_Q.tendsto_measureReal (fun _ ↦ MeasurableSet.of_discrete) hP0_lim

/-- The one-step estimator is a regular estimator (`def:regular_estimator`) with optimal Gaussian
limit law `N(0, I₀⁻¹)` (`thm:onestep_efficient`, `main.tex` L641). -/
theorem isRegularEstimator_ded_onestep (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    IsRegularEstimator Θ P G Y θ₀ (fun T ↦ oneStepEstimator K T hK p lam (θ_tilde T))
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) := by
  let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
  rw [isRegularEstimator_iff]
  exact ⟨1, one_pos, fun h _ ↦ ded_onestep_regular hDED hAss hPilot h⟩

/-- **Theorem (`thm:onestep_efficient`, `main.tex` L627–642)**: Under `IsDEDProcess` and
`HasDEDLANAssumptions`, for any `√T`-consistent pilot `θ_tilde`, the one-step estimator
`oneStepEstimator` is consistent, asymptotically normal with efficient covariance `I₀⁻¹`, and
regular under every local perturbation `θ₀ + h / √T`. -/
theorem ded_onestep_efficient (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    let _ := hDED.isProbabilityMeasure hAss.theta0_mem
    let _ : ∀ T, IsProbabilityMeasure (finiteHorizonLaw T (P θ₀) G Y) := fun T ↦
      @isProbabilityMeasure_finiteHorizonLaw _ _ T (P θ₀)
        (hDED.isProbabilityMeasure hAss.theta0_mem) G Y hDED.measurable_G hDED.measurable_Y
    let _ := fun T θ ↦ isProbabilityMeasure_safeLaw hDED hAss.theta0_mem T θ
    TendstoInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ oneStepEstimator K T hK p lam (θ_tilde T) x) θ₀ ∧
    TendstoInDistribution
      (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) • (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀))
      atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) ∧
    (∀ h : EuclideanSpace ℝ I₀,
      TendstoInDistribution
        (fun (T : ℕ) x ↦ Real.sqrt (T : ℝ) •
          (oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀ - (Real.sqrt (T : ℝ))⁻¹ • h))
        atTop (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
        (fun T ↦ safeLaw Θ P G Y θ₀ T (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h))
        (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) ∧
    IsRegularEstimator Θ P G Y θ₀ (fun T ↦ oneStepEstimator K T hK p lam (θ_tilde T))
      (multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹) :=
  ⟨ded_onestep_consistent hDED hAss hPilot,
    ded_onestep_asymptotic_normal hDED hAss hPilot,
    ded_onestep_regular hDED hAss hPilot,
    isRegularEstimator_ded_onestep hDED hAss hPilot⟩

/-- **Hájek Lower-Bound Attainment for the One-Step Estimator (`main.tex` L643)**: the one-step
estimator attains the Hájek truncated risk lower bound `Tr(I₀⁻¹)`. -/
theorem ded_onestep_attains_hajek_lower_bound (hDED : IsDEDProcess K D hK Θ p P Z G Y U Φ γ)
    (hAss : HasDEDLANAssumptions K Θ p lam γ θ₀)
    {θ_tilde : (T : ℕ) → (Fin T → Bool × Bool) → EuclideanSpace ℝ I₀}
    (hPilot : IsBoundedInProb atTop (fun T ↦ finiteHorizonLaw T (P θ₀) G Y)
      (fun T x ↦ Real.sqrt (T : ℝ) • (θ_tilde T x - θ₀))) :
    (∀ b : ℝ, 0 ≤ b →
      Tendsto (fun T : ℕ ↦
          ∫ x, min b ((T : ℝ) * ‖oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀‖ ^ 2)
            ∂(finiteHorizonLaw T (P θ₀) G Y))
        atTop (𝓝 (∫ z, min b (‖z‖ ^ 2)
          ∂(multivariateGaussian 0 (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)))) ∧
    Tendsto (fun b : ℝ ↦ Filter.liminf (fun T : ℕ ↦
        ∫ x, min b ((T : ℝ) * ‖oneStepEstimator K T hK p lam (θ_tilde T) x - θ₀‖ ^ 2)
          ∂(finiteHorizonLaw T (P θ₀) G Y)) atTop)
      atTop (𝓝 (Matrix.trace (fisherInfoRate K p lam (γ θ₀) θ₀)⁻¹)) :=
  ded_hajek_lower_bound_attainment hDED hAss (isRegularEstimator_ded_onestep hDED hAss hPilot)

end OneStepEfficiency

end Papers.arxiv_2605_23210

end
