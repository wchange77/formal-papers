module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.EmpiricalGainStability
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Core Concentration and Density Bounds for Empirical Diffusion Maps

This module establishes measurability helpers, an i.i.d. pairwise centered average `L²`
concentration inequality, an `L²` concentration bound for the empirical Gaussian kernel degree
and uniform observation mean, and measure-valued transition density bounds on compact balls
`B(0, R)`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

/-- Elementary triangle-square inequality `‖u + v‖^2 ≤ 2 ‖u‖^2 + 2 ‖v‖^2`. -/
theorem norm_add_sq_le_two_mul {F : Type*} [NormedAddCommGroup F] (u v : F) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

/-- Elementary three-term triangle-square inequality `‖u + v + w‖^2 ≤ 3 (‖u‖^2 + ‖v‖^2 + ‖w‖^2)`. -/
theorem norm_add_three_sq_le {F : Type*} [NormedAddCommGroup F] (u v w : F) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
    linarith [norm_add_le (u + v) w, norm_add_le u v]
  have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 + (‖v‖ - ‖w‖) ^ 2 + (‖w‖ - ‖u‖) ^ 2 := by positivity
  nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w]

/-- Jensen / Cauchy–Schwarz inequality for the square of an `N`-point average. -/
theorem cauchy_schwarz_avg_sq' [NeZero N] (f : Fin N → ℝ) :
    ((N : ℝ)⁻¹ * ∑ l : Fin N, f l) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, (f l) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set c : ℝ := (N : ℝ)⁻¹ * ∑ l : Fin N, f l
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, (f l - c) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : (N : ℝ)⁻¹ * ∑ l : Fin N, (f l - c) ^ 2 =
      ((N : ℝ)⁻¹ * ∑ l : Fin N, (f l) ^ 2) - c ^ 2 := by
    have h1 : ∀ l : Fin N, (f l - c) ^ 2 = (f l) ^ 2 - 2 * c * f l + c ^ 2 := fun l ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]; field_simp [hN_pos.ne']; ring
  linarith

/-- Lipschitz bound for `x ↦ 1 / √x` on `[m, ∞)` with `m > 0`. -/
theorem abs_inv_sqrt_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ |a - b| / (2 * m * Real.sqrt m) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hm ha
  have hb_pos : 0 < b := lt_of_lt_of_le hm hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h1 : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := add_pos hsa hsb
    have hsq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) = b - a := by
      have : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) =
          Real.sqrt b ^ 2 - Real.sqrt a ^ 2 := by ring
      rw [this, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
    field_simp [hsa.ne', hsb.ne', hsum_pos.ne']
    linarith [hsq]
  rw [h1, abs_div, abs_sub_comm, abs_of_pos (by positivity :
    0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b))]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have hma : Real.sqrt m ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hmb : Real.sqrt m ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hprod : m ≤ Real.sqrt a * Real.sqrt b := by
    calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm.le).symm
      _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul hma hmb hsm.le hsa.le
  calc 2 * m * Real.sqrt m = m * (Real.sqrt m + Real.sqrt m) := by ring
    _ ≤ (Real.sqrt a * Real.sqrt b) * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul hprod (add_le_add hma hmb) (by positivity) (by positivity)

private lemma norm_sum_sq_eq_diag_add_offdiag {ι F : Type*} [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : Finset ι) (v : ι → F) :
    ‖∑ k ∈ s, v k‖ ^ 2 =
      ∑ k ∈ s, ‖v k‖ ^ 2 + ∑ k ∈ s, ∑ l ∈ s.erase k, ⟪v k, v l⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.add_sum_erase s (fun l ↦ ⟪v k, v l⟫) hk, real_inner_self_eq_norm_sq]

/-- Pushforward integrability equivalence for measurable real-valued compositions. -/
theorem integrable_comp_map_iff {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {f : Ω → β} (hf : Measurable f) {g : β → ℝ} (hg : Measurable g) :
    Integrable (g ∘ f) P ↔ Integrable g (P.map f) :=
  (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).symm

/-! ### Measurability Helpers -/

section Measurability

/-- Measurability of the uniform empirical observation mean `empMeanUnif`. -/
theorem measurable_empMeanUnif {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) :
    Measurable (fun ω ↦ empMeanUnif (fun m ↦ X m ω) h) := by
  simp only [empMeanUnif_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦ hh.comp (hX m))

/-- Measurability of the empirical Gaussian kernel degree `empDegree` at particle `j`. -/
theorem measurable_empDegree_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) (j : Fin N) :
    Measurable (fun ω ↦ empDegree ε (fun m ↦ X m ω) j) := by
  simp only [empDegree_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    (continuous_gaussKernel ε).measurable.comp ((hX j).prodMk (hX l))

private lemma measurable_qTilde_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) (i j : Fin N) :
    Measurable (fun ω ↦ qTilde ε (fun m ↦ X m ω) i j) := by
  simp only [qTilde_apply]
  exact ((continuous_gaussKernel ε).measurable.comp ((hX i).prodMk (hX j))).div
    (Real.continuous_sqrt.measurable.comp (measurable_empDegree_apply ε hX j))

private lemma measurable_sEps_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) (i : Fin N) :
    Measurable (fun ω ↦ sEps ε (fun m ↦ X m ω) i) := by
  simp only [sEps_apply]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_qTilde_apply ε hX i l

/-- Measurability of the `(i, j)` entry of the empirical diffusion map matrix `markovMat`. -/
theorem measurable_markovMat_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) (i j : Fin N) :
    Measurable (fun ω ↦ markovMat ε (fun m ↦ X m ω) i j) := by
  simp only [markovMat_apply]
  exact (measurable_qTilde_apply ε hX i j).div (measurable_sEps_apply ε hX i)

private lemma measurable_markovMat_pow_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) :
    ∀ (n : ℕ) (i j : Fin N), Measurable (fun ω ↦ ((markovMat ε (fun m ↦ X m ω)) ^ n) i j)
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    exact measurable_const
  | n + 1, i, j => by
    simp only [pow_succ', Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_markovMat_apply ε hX i k).mul (measurable_markovMat_pow_apply ε hX n k j)

private lemma measurable_statDist_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m)) (i : Fin N) :
    Measurable (fun ω ↦ statDist ε (fun m ↦ X m ω) i) := by
  simp only [statDist_apply]
  refine ((measurable_sEps_apply ε hX i).div
      (Real.continuous_sqrt.measurable.comp (measurable_empDegree_apply ε hX i))).div ?_
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_sEps_apply ε hX j).div
      (Real.continuous_sqrt.measurable.comp (measurable_empDegree_apply ε hX j))

private lemma measurable_centeredHVec_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (i : Fin N) :
    Measurable (fun ω ↦ centeredHVec ε (fun m ↦ X m ω) h i) := by
  simp only [centeredHVec_apply, empMeanPi_apply]
  exact (hh.comp (hX i)).sub (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_statDist_apply ε hX j).mul (hh.comp (hX j)))

private lemma measurable_phiIter_apply {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (L : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ phiIter ε (fun m ↦ X m ω) h L i) := by
  simp only [phiIter_apply, Matrix.mulVec, dotProduct]
  refine measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_markovMat_pow_apply ε hX n i k).mul (measurable_centeredHVec_apply ε hX hh k)

/-- Measurability of the exact discrete Poisson potential `phiInf` at particle `i`. -/
theorem measurable_phiInf_apply [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (i : Fin N) :
    Measurable (fun ω ↦ phiInf ε (fun m ↦ X m ω) h i) :=
  measurable_of_tendsto_metrizable (fun L ↦ measurable_phiIter_apply ε hX hh L i)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_phiIter_phiInf ε (fun m ↦ X m ω) h i)

/-- Measurability of the exact empirical diffusion map gain `empGainInf` at particle `i`. -/
theorem measurable_empGainInf_apply [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ m, Measurable (X m))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (i : Fin N) :
    Measurable (fun ω ↦ empGainInf ε (fun m ↦ X m ω) h i) := by
  have hr : ∀ j : Fin N, Measurable (fun ω ↦ rInf ε (fun m ↦ X m ω) h j) := fun j ↦ by
    simp only [rInf_apply]
    exact (measurable_phiInf_apply ε hX hh j).add (measurable_const.mul (hh.comp (hX j)))
  simp only [empGainInf_apply, empGainOfR_apply, gainWeight_apply]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hwt : Measurable (fun ω ↦ (1 / (2 * ε)) * markovMat ε (fun m ↦ X m ω) i j *
      ∑ k : Fin N, markovMat ε (fun m ↦ X m ω) i k *
        (rInf ε (fun m ↦ X m ω) h j - rInf ε (fun m ↦ X m ω) h k)) :=
    (measurable_const.mul (measurable_markovMat_apply ε hX i j)).mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_markovMat_apply ε hX i k).mul ((hr j).sub (hr k)))
  exact hwt.smul (hX j)

/-- Measurability of the measure-valued Gaussian kernel convolution `gaussConvMeas`. -/
theorem measurable_gaussConvMeas (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] : Measurable (gaussConvMeas ε μ) := by
  have h1 : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ gaussKernel ε p.1 p.2) :=
    (continuous_gaussKernel ε).stronglyMeasurable
  simpa only [gaussConvMeas_def] using h1.integral_prod_right'.measurable

/-- Joint measurability of the measure-valued pre-normalized kernel `qTildeMeas`. -/
theorem measurable_qTildeMeas_uncurry (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] : Measurable (Function.uncurry (qTildeMeas ε μ)) := by
  have h : Function.uncurry (qTildeMeas ε μ) =
      fun p ↦ gaussKernel ε p.1 p.2 / Real.sqrt (gaussConvMeas ε μ p.2) := by
    ext ⟨x, y⟩; exact qTildeMeas_apply ε μ x y
  rw [h]
  exact (continuous_gaussKernel ε).measurable.div
    (Real.continuous_sqrt.measurable.comp ((measurable_gaussConvMeas ε μ).comp measurable_snd))

private lemma measurable_sEpsMeas (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] : Measurable (sEpsMeas ε μ) := by
  have h1 : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ qTildeMeas ε μ p.1 p.2) :=
    (measurable_qTildeMeas_uncurry ε μ).stronglyMeasurable
  simpa only [sEpsMeas_def] using h1.integral_prod_right'.measurable

private lemma measurable_transDensityMeas_uncurry (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] : Measurable (Function.uncurry (transDensityMeas ε μ)) := by
  have h : Function.uncurry (transDensityMeas ε μ) =
      fun p ↦ qTildeMeas ε μ p.1 p.2 / sEpsMeas ε μ p.1 := by
    ext ⟨x, y⟩; exact transDensityMeas_apply ε μ x y
  rw [h]
  exact (measurable_qTildeMeas_uncurry ε μ).div ((measurable_sEpsMeas ε μ).comp measurable_fst)

/-- Measurability of the measure-valued diffusion map transition operator. -/
theorem measurable_transOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Measurable f) :
    Measurable (fun x ↦ ∫ y, transDensityMeas ε μ x y • f y ∂μ) := by
  have h1 : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        transDensityMeas ε μ p.1 p.2 • f p.2) :=
    ((measurable_transDensityMeas_uncurry ε μ).smul (hf.comp measurable_snd)).stronglyMeasurable
  exact h1.integral_prod_right'.measurable

/-- Measurability of the measure-valued mean-field gain `meanFieldGainMeas`. -/
theorem measurable_meanFieldGainMeas (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (hφ : Measurable φ) :
    Measurable (meanFieldGainMeas ε μ h φ) := by
  have hR : Measurable (meanFieldR ε h φ) := by
    rw [meanFieldR_def]; exact hφ.add (measurable_const.mul hh)
  have h1 := measurable_transOp ε μ (f := fun y ↦ meanFieldR ε h φ y • y) (hR.smul measurable_id)
  have h2 := measurable_transOp ε μ (f := meanFieldR ε h φ) hR
  have h3 := measurable_transOp ε μ (f := fun y ↦ y) measurable_id
  have h1' : (fun x ↦ ∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ) =
      fun x ↦ ∫ y, transDensityMeas ε μ x y • (meanFieldR ε h φ y • y) ∂μ := by
    funext x; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_smul, mul_comm]
  have h2' : (fun x ↦ ∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ) =
      fun x ↦ ∫ y, transDensityMeas ε μ x y • meanFieldR ε h φ y ∂μ := by
    funext x; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [meanFieldGainMeas_def]
  exact ((h1'.symm ▸ h1).sub ((h2'.symm ▸ h2).smul h3)).const_smul (1 / (2 * ε))

end Measurability

/-! ### General I.I.D. Pairwise Centered Average `L²` Bound -/

section PairwiseCenteredL2

private lemma integral_sq_avg_centered_pair_set_le [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F}
    (hΨ_meas : Measurable (Function.uncurry Ψ))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {D_bound V_bound : ℝ} (hV_nn : 0 ≤ V_bound)
    (hΨ_int : ∀ x ∈ S, Integrable (fun y ↦ Ψ x y) μ)
    (hΨ_mean : ∀ x ∈ S, ∫ y, Ψ x y ∂μ = 0)
    (hΨ_sq_int : ∀ x ∈ S, Integrable (fun y ↦ ‖Ψ x y‖ ^ 2) μ)
    (hΨ_var : ∀ x ∈ S, ∫ y, ‖Ψ x y‖ ^ 2 ∂μ ≤ V_bound)
    (hΨ_diag : ∀ x ∈ S, ‖Ψ x x‖ ≤ D_bound)
    (i : Fin N) :
    ∫ ω, Set.indicator S
        (fun x ↦ ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ x (Xbar k ω)‖ ^ 2) (Xbar i ω) ∂P ≤
      (2 * D_bound ^ 2 + 2 * V_bound) / (N : ℝ) := by
  classical
  simp only [Set.indicator_apply]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  set s : Finset (Fin N) := Finset.univ.erase i
  set f : Fin N → Ω → F := fun k ω ↦ if Xbar i ω ∈ S then Ψ (Xbar i ω) (Xbar k ω) else 0
  have hf_meas : ∀ k : Fin N, Measurable (f k) := fun k ↦
    Measurable.ite (hXbar_meas i hS) (hΨ_meas.comp ((hXbar_meas i).prodMk (hXbar_meas k)))
      measurable_const
  set g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if p.1 ∈ S then ‖Ψ p.1 p.2‖ ^ 2 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurable_fst hS) ((hΨ_meas.norm).pow_const 2) measurable_const
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ by
    dsimp only [g]; split_ifs <;> positivity
  have hg_int_prod : Integrable g (μ.prod μ) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint : ∫⁻ p, ‖g p‖ₑ ∂(μ.prod μ) =
        ∫⁻ x, (∫⁻ y, ‖g (x, y)‖ₑ ∂μ) ∂μ :=
      lintegral_prod (fun p ↦ ‖g p‖ₑ) hg_meas.eNorm.aemeasurable
    rw [hlint]
    have hrow : ∀ x, ∫⁻ y, ‖g (x, y)‖ₑ ∂μ ≤ ENNReal.ofReal V_bound := fun x ↦ by
      by_cases hx : x ∈ S
      · have hpt : ∀ y, ‖g (x, y)‖ₑ = ENNReal.ofReal (‖Ψ x y‖ ^ 2) := fun y ↦ by
          simp only [g, hx, ↓reduceIte, Real.eNorm_eq_ofReal (sq_nonneg _)]
        simp_rw [hpt]
        rw [← ofReal_integral_eq_lintegral_ofReal (hΨ_sq_int x hx)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hΨ_var x hx)
      · have hpt : ∀ y, ‖g (x, y)‖ₑ = 0 := fun y ↦ by simp [g, hx]
        simp_rw [hpt]; simp
    calc ∫⁻ x, ∫⁻ y, ‖g (x, y)‖ₑ ∂μ ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal V_bound ∂μ := lintegral_mono hrow
      _ = ENNReal.ofReal V_bound := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hmap_pair : ∀ {k : Fin N}, k ≠ i →
      P.map (fun ω ↦ (Xbar i ω, Xbar k ω)) = μ.prod μ := fun {k} hki ↦ by
    have hind : IndepFun (Xbar i) (Xbar k) P := hXbar_indep.indepFun hki.symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hXbar_meas i).aemeasurable
      (hXbar_meas k).aemeasurable).mp hind, hXbar_law i, hXbar_law k]
  have hsq_int : ∀ k ∈ s, Integrable (fun ω ↦ ‖f k ω‖ ^ 2) P := fun k hk ↦ by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hcomp : (fun ω ↦ ‖f k ω‖ ^ 2) = g ∘ fun ω ↦ (Xbar i ω, Xbar k ω) := by
      ext ω; simp only [Function.comp_apply, f, g]; split_ifs <;> simp
    rw [hcomp, integrable_comp_map_iff ((hXbar_meas i).prodMk (hXbar_meas k)) hg_meas,
      hmap_pair hki]
    exact hg_int_prod
  have hsq_le : ∀ k ∈ s, ∫ ω, ‖f k ω‖ ^ 2 ∂P ≤ V_bound := fun k hk ↦ by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hcomp : ∀ ω, ‖f k ω‖ ^ 2 = g (Xbar i ω, Xbar k ω) := fun ω ↦ by
      simp only [f, g]; split_ifs <;> simp
    simp_rw [hcomp]
    rw [← integral_map ((hXbar_meas i).prodMk (hXbar_meas k)).aemeasurable
      hg_meas.aestronglyMeasurable, hmap_pair hki, integral_prod g hg_int_prod]
    calc ∫ x, ∫ y, g (x, y) ∂μ ∂μ
        ≤ ∫ _x, V_bound ∂μ := by
          refine integral_mono (hg_int_prod.integral_prod_left) (integrable_const _) fun x ↦ ?_
          by_cases hx : x ∈ S
          · simpa only [g, hx, ↓reduceIte] using hΨ_var x hx
          · simpa only [g, hx, ↓reduceIte, integral_zero] using hV_nn
      _ = V_bound := by simp
  have hcross_int_zero : ∀ k ∈ s, ∀ l ∈ s.erase k,
      Integrable (fun ω ↦ ⟪f k ω, f l ω⟫) P ∧ ∫ ω, ⟪f k ω, f l ω⟫ ∂P = 0 := by
    intro k hk l hl
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
    set H : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p ↦ if p.1 ∈ S then ⟪Ψ p.1 p.2.1, Ψ p.1 p.2.2⟫ else 0
    have hH_meas : Measurable H := by
      refine Measurable.ite (measurable_fst hS) ?_ measurable_const
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ Ψ p.1 p.2.1) :=
        hΨ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ Ψ p.1 p.2.2) :=
        hΨ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact continuous_inner.measurable.comp (h1.prodMk h2)
    have hmap_triple :
        P.map (fun ω ↦ (Xbar i ω, (Xbar k ω, Xbar l ω))) = μ.prod (μ.prod μ) := by
      have hind1 : IndepFun (Xbar k) (Xbar l) P := hXbar_indep.indepFun hlk.symm
      have hmap_kl : P.map (fun ω ↦ (Xbar k ω, Xbar l ω)) = μ.prod μ := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hXbar_meas k).aemeasurable
          (hXbar_meas l).aemeasurable).mp hind1, hXbar_law k, hXbar_law l]
      have hind2 : IndepFun (Xbar i) (fun ω ↦ (Xbar k ω, Xbar l ω)) P :=
        (hXbar_indep.indepFun_prodMk hXbar_meas k l i hki hli).symm
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hXbar_meas i).aemeasurable
        ((hXbar_meas k).prodMk (hXbar_meas l)).aemeasurable).mp hind2, hXbar_law i, hmap_kl]
    have hH_int : Integrable H (μ.prod (μ.prod μ)) := by
      have hdom1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ g (p.1, p.2.1))
          (μ.prod (μ.prod μ)) := by
        have hproj : (μ.prod (μ.prod μ)).map (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.1)) = μ.prod μ := by
          have : (fun p : EuclideanSpace ℝ (Fin d) ×
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.1)) =
              Prod.map id Prod.fst := rfl
          rw [this, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
            Measure.map_fst_prod, measure_univ, one_smul]
        have hproj_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        rw [show (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ g (p.1, p.2.1)) =
            g ∘ fun p ↦ (p.1, p.2.1) from rfl,
          integrable_comp_map_iff hproj_meas hg_meas, hproj]
        exact hg_int_prod
      have hdom2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ g (p.1, p.2.2))
          (μ.prod (μ.prod μ)) := by
        have hproj : (μ.prod (μ.prod μ)).map (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.2)) = μ.prod μ := by
          have : (fun p : EuclideanSpace ℝ (Fin d) ×
              (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.2)) =
              Prod.map id Prod.snd := rfl
          rw [this, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
            Measure.map_snd_prod, measure_univ, one_smul]
        have hproj_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        rw [show (fun p : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ g (p.1, p.2.2)) =
            g ∘ fun p ↦ (p.1, p.2.2) from rfl,
          integrable_comp_map_iff hproj_meas hg_meas, hproj]
        exact hg_int_prod
      refine ((hdom1.add hdom2).div_const 2).mono' hH_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p.1 ∈ S
      · simp only [H, g, hp, ↓reduceIte, Pi.add_apply, Real.norm_eq_abs]
        have hcs := abs_real_inner_le_norm (Ψ p.1 p.2.1) (Ψ p.1 p.2.2)
        have hsq : 0 ≤ (‖Ψ p.1 p.2.1‖ - ‖Ψ p.1 p.2.2‖) ^ 2 := sq_nonneg _
        nlinarith
      · simp only [H, g, hp, ↓reduceIte, Pi.add_apply, Real.norm_eq_abs]; norm_num
    have hcomp : (fun ω ↦ ⟪f k ω, f l ω⟫) =
        H ∘ fun ω ↦ (Xbar i ω, (Xbar k ω, Xbar l ω)) := by
      ext ω; simp only [Function.comp_apply, f, H]; split_ifs <;> simp
    have hmeas_triple : Measurable (fun ω ↦ (Xbar i ω, (Xbar k ω, Xbar l ω))) :=
      (hXbar_meas i).prodMk ((hXbar_meas k).prodMk (hXbar_meas l))
    refine ⟨?_, ?_⟩
    · rw [hcomp, integrable_comp_map_iff hmeas_triple hH_meas, hmap_triple]
      exact hH_int
    · have hcomp_pt : ∀ ω, ⟪f k ω, f l ω⟫ = H (Xbar i ω, (Xbar k ω, Xbar l ω)) :=
        fun ω ↦ congrFun hcomp ω
      simp_rw [hcomp_pt]
      rw [← integral_map hmeas_triple.aemeasurable hH_meas.aestronglyMeasurable,
        hmap_triple, integral_prod H hH_int]
      have hzero : ∀ x, ∫ q, H (x, q) ∂(μ.prod μ) = 0 := fun x ↦ by
        by_cases hx : x ∈ S
        · have hHx_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d) ↦ ⟪Ψ x q.1, Ψ x q.2⟫) :=
            continuous_inner.measurable.comp
              ((hΨ_meas.comp (measurable_const.prodMk measurable_fst)).prodMk
                (hΨ_meas.comp (measurable_const.prodMk measurable_snd)))
          have hHx_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d) ↦ ⟪Ψ x q.1, Ψ x q.2⟫) (μ.prod μ) := by
            have hd1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ ‖Ψ x q.1‖ ^ 2) (μ.prod μ) :=
              (hΨ_sq_int x hx).comp_fst μ
            have hd2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ ‖Ψ x q.2‖ ^ 2) (μ.prod μ) :=
              (hΨ_sq_int x hx).comp_snd μ
            refine ((hd1.add hd2).div_const 2).mono' hHx_meas.aestronglyMeasurable
              (Filter.Eventually.of_forall fun q ↦ ?_)
            simp only [Pi.add_apply, Real.norm_eq_abs]
            have hcs := abs_real_inner_le_norm (Ψ x q.1) (Ψ x q.2)
            have hsq : 0 ≤ (‖Ψ x q.1‖ - ‖Ψ x q.2‖) ^ 2 := sq_nonneg _
            nlinarith
          have hHeq : (fun q ↦ H (x, q)) = fun q ↦ ⟪Ψ x q.1, Ψ x q.2⟫ := by
            ext q; simp [H, hx]
          rw [hHeq, integral_prod _ hHx_int]
          have hinner0 : ∀ y, ∫ z, ⟪Ψ x y, Ψ x z⟫ ∂μ = 0 := fun y ↦ by
            have := (innerSL ℝ (Ψ x y)).integral_comp_comm (hΨ_int x hx)
            simpa only [innerSL_apply_apply, hΨ_mean x hx, inner_zero_right] using this
          simp [hinner0]
        · have hHeq : (fun q ↦ H (x, q)) = fun _ ↦ 0 := by ext q; simp [H, hx]
          simp [hHeq]
      simp [hzero]
  have hoff_int : Integrable (fun ω ↦ ‖∑ k ∈ s, f k ω‖ ^ 2) P := by
    simp_rw [norm_sum_sq_eq_diag_add_offdiag]
    exact (integrable_finsetSum s fun k hk ↦ hsq_int k hk).add
      (integrable_finsetSum s fun k hk ↦
        integrable_finsetSum (s.erase k) fun l hl ↦ (hcross_int_zero k hk l hl).1)
  have hoff_bound : ∫ ω, ‖∑ k ∈ s, f k ω‖ ^ 2 ∂P ≤ (N : ℝ) * V_bound := by
    simp_rw [norm_sum_sq_eq_diag_add_offdiag]
    rw [integral_add (integrable_finsetSum s fun k hk ↦ hsq_int k hk)
        (integrable_finsetSum s fun k hk ↦
          integrable_finsetSum (s.erase k) fun l hl ↦ (hcross_int_zero k hk l hl).1),
      integral_finsetSum s fun k hk ↦ hsq_int k hk,
      integral_finsetSum s fun k hk ↦
        integrable_finsetSum (s.erase k) fun l hl ↦ (hcross_int_zero k hk l hl).1]
    have hzero_sum : ∑ k ∈ s, ∫ ω, ∑ l ∈ s.erase k, ⟪f k ω, f l ω⟫ ∂P = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_finsetSum (s.erase k) fun l hl ↦ (hcross_int_zero k hk l hl).1]
      exact Finset.sum_eq_zero fun l hl ↦ (hcross_int_zero k hk l hl).2
    rw [hzero_sum, add_zero]
    calc ∑ k ∈ s, ∫ ω, ‖f k ω‖ ^ 2 ∂P
        ≤ ∑ _k ∈ s, V_bound := Finset.sum_le_sum fun k hk ↦ hsq_le k hk
      _ = (s.card : ℝ) * V_bound := by simp
      _ ≤ (N : ℝ) * V_bound := by
          refine mul_le_mul_of_nonneg_right ?_ hV_nn
          have hcard : s.card ≤ N := by
            calc s.card ≤ (Finset.univ : Finset (Fin N)).card :=
                  Finset.card_le_card (Finset.erase_subset i Finset.univ)
              _ = N := by simp
          exact_mod_cast hcard
  have hpt : ∀ ω, (if Xbar i ω ∈ S then
      ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) ≤
      2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 + 2 * (N : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ s, f k ω‖ ^ 2 := fun ω ↦ by
    by_cases hω : Xbar i ω ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hω).elim, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hN_pos), mul_pow]
      have hsplit : ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω) =
          Ψ (Xbar i ω) (Xbar i ω) + ∑ k ∈ s, f k ω := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ Ψ (Xbar i ω) (Xbar k ω)) (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [f, hω]
      rw [hsplit]
      have h2 := norm_add_sq_le_two_mul (Ψ (Xbar i ω) (Xbar i ω)) (∑ k ∈ s, f k ω)
      have hd : ‖Ψ (Xbar i ω) (Xbar i ω)‖ ^ 2 ≤ D_bound ^ 2 := by
        have hle := hΨ_diag (Xbar i ω) hω
        nlinarith [norm_nonneg (Ψ (Xbar i ω) (Xbar i ω))]
      have hinv_nn : 0 ≤ (N : ℝ)⁻¹ ^ 2 := sq_nonneg _
      nlinarith
    · rw [ite_eq_right_iff.mpr fun h ↦ (hω h).elim]; positivity
  have hlhs_meas : Measurable (fun ω ↦ if Xbar i ω ∈ S then
      ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) :=
    Measurable.ite (hXbar_meas i hS)
      (((Finset.measurable_sum Finset.univ fun k _ ↦
        hΨ_meas.comp ((hXbar_meas i).prodMk (hXbar_meas k))).const_smul _).norm.pow_const 2)
      measurable_const
  have hrhs_int : Integrable
      (fun ω ↦ 2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 + 2 * (N : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ s, f k ω‖ ^ 2) P :=
    (integrable_const _).add (hoff_int.const_mul _)
  have hlhs_int : Integrable (fun ω ↦ if Xbar i ω ∈ S then
      ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) P :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      exact hpt ω)
  calc ∫ ω, (if Xbar i ω ∈ S then
        ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) ∂P
      ≤ ∫ ω, (2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 +
          2 * (N : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ s, f k ω‖ ^ 2) ∂P :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 +
          2 * (N : ℝ)⁻¹ ^ 2 * ∫ ω, ‖∑ k ∈ s, f k ω‖ ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hoff_int.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ 2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 + 2 * (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * V_bound) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hoff_bound (by positivity))
    _ ≤ (2 * D_bound ^ 2 + 2 * V_bound) / (N : ℝ) := by
        have hdiag_le : 2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 ≤ 2 * D_bound ^ 2 / (N : ℝ) := by
          rw [show 2 * (N : ℝ)⁻¹ ^ 2 * D_bound ^ 2 = (2 * D_bound ^ 2 / (N : ℝ)) * (N : ℝ)⁻¹ by
            field_simp [hN_pos.ne']]
          exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hN_ge_one)
        have hoff_eq : 2 * (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * V_bound) = 2 * V_bound / (N : ℝ) := by
          field_simp [hN_pos.ne']
        rw [add_div]; linarith

/-- General i.i.d. pairwise centered average `L²` bound on `‖Xbar i ω‖ ≤ R`. -/
theorem integral_sq_avg_centered_pair_le [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F}
    (hΨ_meas : Measurable (Function.uncurry Ψ))
    {R D_bound V_bound : ℝ} (hV_nn : 0 ≤ V_bound)
    (hΨ_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ Ψ x y) μ)
    (hΨ_mean : ∀ x, ‖x‖ ≤ R → ∫ y, Ψ x y ∂μ = 0)
    (hΨ_sq_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ ‖Ψ x y‖ ^ 2) μ)
    (hΨ_var : ∀ x, ‖x‖ ≤ R → ∫ y, ‖Ψ x y‖ ^ 2 ∂μ ≤ V_bound)
    (hΨ_diag : ∀ x, ‖x‖ ≤ R → ‖Ψ x x‖ ≤ D_bound)
    (i : Fin N) :
    ∫ ω, (if ‖Xbar i ω‖ ≤ R then
        ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) ∂P ≤
      (2 * D_bound ^ 2 + 2 * V_bound) / (N : ℝ) := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ↔ ‖x‖ ≤ R := fun x ↦ by
    simp [Metric.mem_closedBall, dist_zero_right]
  have heq : (fun ω ↦ if ‖Xbar i ω‖ ≤ R then
        ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) =
      fun ω ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun x ↦ ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ x (Xbar k ω)‖ ^ 2) (Xbar i ω) := by
    funext ω
    by_cases h : ‖Xbar i ω‖ ≤ R
    · simp [h]
    · simp [h]
  rw [heq]
  exact integral_sq_avg_centered_pair_set_le hXbar_meas hXbar_indep hXbar_law hΨ_meas
    (S := Metric.closedBall 0 R) measurableSet_closedBall hV_nn
    (fun x hx ↦ hΨ_int x ((hmem x).mp hx))
    (fun x hx ↦ hΨ_mean x ((hmem x).mp hx))
    (fun x hx ↦ hΨ_sq_int x ((hmem x).mp hx))
    (fun x hx ↦ hΨ_var x ((hmem x).mp hx))
    (fun x hx ↦ hΨ_diag x ((hmem x).mp hx)) i

end PairwiseCenteredL2

/-! ### Empirical Degree and Uniform Observation Mean `L²` Concentration -/

section DegreeAndMeanSLLN

/-- `L²` concentration of the normalized empirical kernel degree around `gaussConvMeas`. -/
theorem integral_sq_empDegree_div_sub_gaussConvMeas_le [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 ≤ ε)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    (k : Fin N) :
    ∫ ω, ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
        gaussConvMeas ε μ (Xbar k ω)) ^ 2 ∂P ≤ 4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ gaussKernel ε x y - gaussConvMeas ε μ x
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (continuous_gaussKernel ε).measurable.sub ((measurable_gaussConvMeas ε μ).comp measurable_fst)
  have hconv_nn : ∀ x, 0 ≤ gaussConvMeas ε μ x := fun x ↦ by
    rw [gaussConvMeas_apply]
    exact integral_nonneg fun y ↦ gaussKernel_nonneg ε x y
  have hconv_le : ∀ x, gaussConvMeas ε μ x ≤ 1 := fun x ↦ by
    rw [gaussConvMeas_apply]
    calc ∫ y, gaussKernel ε x y ∂μ
        ≤ ∫ _y, (1 : ℝ) ∂μ :=
          integral_mono (integrable_gaussKernel_right hε μ x) (integrable_const _)
            fun y ↦ gaussKernel_le_one hε x y
      _ = 1 := by simp
  have hΨ_abs : ∀ x y, |Ψ x y| ≤ 1 := fun x y ↦ by
    rw [abs_le]
    constructor <;> linarith [gaussKernel_nonneg ε x y, gaussKernel_le_one hε x y,
      hconv_nn x, hconv_le x]
  have hΨ_int : ∀ x, Integrable (fun y ↦ Ψ x y) μ := fun x ↦
    (integrable_gaussKernel_right hε μ x).sub (integrable_const _)
  have hΨ_mean : ∀ x, ∫ y, Ψ x y ∂μ = 0 := fun x ↦ by
    dsimp only [Ψ]
    rw [integral_sub (integrable_gaussKernel_right hε μ x) (integrable_const _),
      integral_const, probReal_univ, one_smul, ← gaussConvMeas_apply, sub_self]
  have hΨ_sq_int : ∀ x, Integrable (fun y ↦ ‖Ψ x y‖ ^ 2) μ := fun x ↦
    Integrable.of_bound
      ((hΨ_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
        have hle := hΨ_abs x y; nlinarith [abs_nonneg (Ψ x y)])
  have hΨ_var : ∀ x, ∫ y, ‖Ψ x y‖ ^ 2 ∂μ ≤ 1 := fun x ↦ by
    calc ∫ y, ‖Ψ x y‖ ^ 2 ∂μ
        ≤ ∫ _y, (1 : ℝ) ∂μ :=
          integral_mono (hΨ_sq_int x) (integrable_const _) fun y ↦ by
            rw [Real.norm_eq_abs]; have hle := hΨ_abs x y; nlinarith [abs_nonneg (Ψ x y)]
      _ = 1 := by simp
  have hmain := integral_sq_avg_centered_pair_set_le hXbar_meas hXbar_indep hXbar_law hΨ_meas
    (S := Set.univ) MeasurableSet.univ (D_bound := 1) (V_bound := 1) zero_le_one
    (fun x _ ↦ hΨ_int x) (fun x _ ↦ hΨ_mean x) (fun x _ ↦ hΨ_sq_int x)
    (fun x _ ↦ hΨ_var x) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hΨ_abs x x) k
  simp only [Set.indicator_univ] at hmain
  have hrew : ∀ ω, ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
        gaussConvMeas ε μ (Xbar k ω)) ^ 2 =
      ‖(N : ℝ)⁻¹ • ∑ l : Fin N, Ψ (Xbar k ω) (Xbar l ω)‖ ^ 2 := fun ω ↦ by
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, empDegree_apply, Ψ,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; field_simp [hN_pos.ne']
  simp_rw [hrew]
  exact hmain.trans_eq (by ring)

/-- `L²` variance bound for the uniform empirical observation mean `empMeanUnif`. -/
theorem lemma_slln_empMeanUnif [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {M_h : ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h) :
    ∫ ω, (empMeanUnif (fun m ↦ Xbar m ω) h - ∫ y, h y ∂μ) ^ 2 ∂P ≤ M_h ^ 2 / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set μh : ℝ := ∫ y, h y ∂μ
  set g : Fin N → Ω → ℝ := fun k ω ↦ h (Xbar k ω) - μh
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable M_h
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hh_bound x)
  have hμh_le : |μh| ≤ M_h := by
    calc |∫ y, h y ∂μ| ≤ ∫ y, |h y| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
      _ ≤ ∫ _y, M_h ∂μ := integral_mono hh_int.norm (integrable_const _) hh_bound
      _ = M_h := by simp
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hh_meas.comp (hXbar_meas k)).sub measurable_const
  have hg_bd : ∀ k ω, |g k ω| ≤ 2 * M_h := fun k ω ↦ by
    have := abs_sub (h (Xbar k ω)) μh
    linarith [hh_bound (Xbar k ω), hμh_le]
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦
    Integrable.of_bound (hg_meas k).aestronglyMeasurable (2 * M_h)
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bd k ω)
  have hg_sq_int : ∀ k, Integrable (fun ω ↦ (g k ω) ^ 2) P := fun k ↦
    Integrable.of_bound ((hg_meas k).pow_const 2).aestronglyMeasurable ((2 * M_h) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd k ω) 2)
  have hg_mul_int : ∀ k l, Integrable (fun ω ↦ g k ω * g l ω) P := fun k l ↦
    Integrable.of_bound ((hg_meas k).mul (hg_meas l)).aestronglyMeasurable ((2 * M_h) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hg_bd k ω) (hg_bd l ω) (abs_nonneg _) (by positivity)).trans_eq
          (sq _).symm)
  have hsub_meas : Measurable (fun y ↦ h y - μh) := hh_meas.sub measurable_const
  have hg_mean : ∀ k, ∫ ω, g k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, (fun y ↦ h y - μh) (Xbar k ω) ∂P = 0
    rw [← integral_map (hXbar_meas k).aemeasurable hsub_meas.aestronglyMeasurable, hXbar_law k,
      integral_sub hh_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hg_var : ∀ k, ∫ ω, (g k ω) ^ 2 ∂P ≤ M_h ^ 2 := fun k ↦ by
    change ∫ ω, (fun y ↦ (h y - μh) ^ 2) (Xbar k ω) ∂P ≤ M_h ^ 2
    rw [← integral_map (hXbar_meas k).aemeasurable
      (hsub_meas.pow_const 2).aestronglyMeasurable, hXbar_law k]
    have hsq_int : Integrable (fun y ↦ h y ^ 2) μ :=
      Integrable.of_bound (hh_meas.pow_const 2).aestronglyMeasurable (M_h ^ 2)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh_bound y) 2)
    have hexp : ∫ y, (h y - μh) ^ 2 ∂μ = (∫ y, h y ^ 2 ∂μ) - μh ^ 2 := by
      have h1 : (fun y ↦ (h y - μh) ^ 2) = fun y ↦ h y ^ 2 - 2 * μh * h y + μh ^ 2 := by
        ext y; ring
      have hlin_int : Integrable (fun y ↦ 2 * μh * h y) μ := hh_int.const_mul (2 * μh)
      have hsub_int : Integrable (fun y ↦ h y ^ 2 - 2 * μh * h y) μ := hsq_int.sub hlin_int
      rw [h1, integral_add hsub_int (integrable_const _),
        integral_sub hsq_int hlin_int, integral_const_mul, integral_const,
        probReal_univ, one_smul]
      dsimp only [μh]; ring
    rw [hexp]
    have hle : ∫ y, h y ^ 2 ∂μ ≤ M_h ^ 2 := by
      calc ∫ y, h y ^ 2 ∂μ ≤ ∫ _y, M_h ^ 2 ∂μ :=
            integral_mono hsq_int (integrable_const _) fun y ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hh_bound y) 2
        _ = M_h ^ 2 := by simp
    nlinarith [sq_nonneg μh]
  have hcross : ∀ k : Fin N, ∀ l ∈ Finset.univ.erase k, ∫ ω, g k ω * g l ω ∂P = 0 := fun k l hl ↦ by
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    have hind : IndepFun (g k) (g l) P :=
      (hXbar_indep.indepFun hlk.symm).comp (hh_meas.sub measurable_const)
        (hh_meas.sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral (hg_meas k).aestronglyMeasurable
      (hg_meas l).aestronglyMeasurable, hg_mean k, zero_mul]
  have hrew : ∀ ω, (empMeanUnif (fun m ↦ Xbar m ω) h - μh) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, (g k ω) ^ 2 +
        ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, g k ω * g l ω) := fun ω ↦ by
    have h1 : empMeanUnif (fun m ↦ Xbar m ω) h - μh = (N : ℝ)⁻¹ * ∑ k : Fin N, g k ω := by
      simp only [empMeanUnif_apply, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    rw [h1, mul_pow]
    congr 1
    simpa only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, mul_comm] using
      norm_sum_sq_eq_diag_add_offdiag Finset.univ (fun k ↦ g k ω)
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_add (integrable_finsetSum _ fun k _ ↦ hg_sq_int k)
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hg_mul_int k l),
    integral_finsetSum _ fun k _ ↦ hg_sq_int k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hg_mul_int k l]
  have hzero : ∑ k : Fin N, ∫ ω, ∑ l ∈ Finset.univ.erase k, g k ω * g l ω ∂P = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hg_mul_int k l]
    exact Finset.sum_eq_zero fun l hl ↦ hcross k l hl
  rw [hzero, add_zero]
  calc (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin N, ∫ ω, (g k ω) ^ 2 ∂P
      ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _k : Fin N, M_h ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hg_var k) (sq_nonneg _)
    _ = M_h ^ 2 / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

end DegreeAndMeanSLLN

/-! ### Measure-Valued Transition Density and Gain Bounds on `B(0, R)` -/

section MeasureDensityBounds

/-- Uniform upper bound on `‖∫ y, transDensityMeas ε μ x y • y ∂μ‖` for `‖x‖ ≤ R`. -/
def transMeanNormBound (ε R c₀ : ℝ) : ℝ :=
  (c₀ * ballMinKernel ε R)⁻¹ *
    Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)))

theorem transMeanNormBound_def :
    transMeanNormBound = fun ε R c₀ ↦ (c₀ * ballMinKernel ε R)⁻¹ *
      Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) := by rfl

@[simp] theorem transMeanNormBound_apply (ε R c₀ : ℝ) :
    transMeanNormBound ε R c₀ = (c₀ * ballMinKernel ε R)⁻¹ *
      Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) := by rfl

theorem transMeanNormBound_nonneg {ε R c₀ : ℝ} (hc₀_pos : 0 < c₀) :
    0 ≤ transMeanNormBound ε R c₀ := by
  rw [transMeanNormBound_apply]
  have := ballMinKernel_pos ε R
  positivity

/-- Lower bound `c₀ * ballMinKernel ε R ≤ sEpsMeas ε μ x` for `‖x‖ ≤ R`. -/
theorem sEpsMeas_ge_on_ball {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    c₀ * ballMinKernel ε R ≤ sEpsMeas ε μ x := by
  rw [sEpsMeas_apply]
  have hconv_le_one : ∀ y, gaussConvMeas ε μ y ≤ 1 := fun y ↦ by
    rw [gaussConvMeas_apply]
    calc ∫ w, gaussKernel ε y w ∂μ
        ≤ ∫ _w, (1 : ℝ) ∂μ :=
          integral_mono (integrable_gaussKernel_right hε.le μ y) (integrable_const _)
            fun w ↦ gaussKernel_le_one hε.le y w
      _ = 1 := by simp
  have hpt : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ballMinKernel ε R ≤ qTildeMeas ε μ x y := fun y hy ↦ by
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hdist : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
    have hsq : ‖x - y‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hg : ballMinKernel ε R ≤ gaussKernel ε x y := by
      rw [ballMinKernel_apply, gaussKernel_apply]; apply Real.exp_le_exp.mpr
      have hdiv : ‖x - y‖ ^ 2 / (4 * ε) ≤ R ^ 2 / ε :=
        (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by field_simp [hε.ne'])
      rw [neg_div, show -(1 / (4 * ε)) * ‖x - y‖ ^ 2 = -(‖x - y‖ ^ 2 / (4 * ε)) by ring]
      linarith
    have hsqrt_le : Real.sqrt (gaussConvMeas ε μ y) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (hconv_le_one y)
    have hsqrt_pos : 0 < Real.sqrt (gaussConvMeas ε μ y) :=
      Real.sqrt_pos.mpr (gaussConvMeas_pos μ hε hR hc₀_pos hc₀ y)
    rw [qTildeMeas_apply]
    exact hg.trans ((le_div_iff₀ hsqrt_pos).mpr
      (mul_le_of_le_one_right (gaussKernel_nonneg _ _ _) hsqrt_le))
  have hq_int : Integrable (fun y ↦ qTildeMeas ε μ x y) μ :=
    integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx
  calc c₀ * ballMinKernel ε R
      ≤ (μ (Metric.closedBall 0 R)).toReal * ballMinKernel ε R :=
        mul_le_mul_of_nonneg_right hc₀ (ballMinKernel_nonneg ε R)
    _ = ∫ _y in Metric.closedBall 0 R, ballMinKernel ε R ∂μ := by
        rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ ∫ y in Metric.closedBall 0 R, qTildeMeas ε μ x y ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn hq_int.integrableOn
          measurableSet_closedBall hpt
    _ ≤ ∫ y, qTildeMeas ε μ x y ∂μ :=
        setIntegral_le_integral hq_int
          (Filter.Eventually.of_forall fun y ↦ qTildeMeas_nonneg ε μ x y)

/-- Strict positivity of `sEpsMeas ε μ x` for `‖x‖ ≤ R`. -/
theorem sEpsMeas_pos_on_ball {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    0 < sEpsMeas ε μ x :=
  lt_of_lt_of_le (mul_pos hc₀_pos (ballMinKernel_pos ε R))
    (sEpsMeas_ge_on_ball μ hε hR hc₀_pos hc₀ hx)

/-- Pointwise nonnegativity of `transDensityMeas ε μ x y` for `‖x‖ ≤ R`. -/
theorem transDensityMeas_nonneg_on_ball {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ transDensityMeas ε μ x y := by
  rw [transDensityMeas_apply]
  exact div_nonneg (qTildeMeas_nonneg ε μ x y) (sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx).le

/-- Normalization `∫ y, transDensityMeas ε μ x y ∂μ = 1` for `‖x‖ ≤ R`. -/
theorem integral_transDensityMeas_eq_one {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ∫ y, transDensityMeas ε μ x y ∂μ = 1 := by
  simp only [transDensityMeas_apply]
  rw [integral_div, ← sEpsMeas_apply, div_self (sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx).ne']

/-- Uniform bound on `‖∫ y, transDensityMeas ε μ x y • y ∂μ‖` for `‖x‖ ≤ R`. -/
theorem norm_integral_transDensityMeas_smul_id_le {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖∫ y, transDensityMeas ε μ x y • y ∂μ‖ ≤ transMeanNormBound ε R c₀ := by
  have hs_lo := sEpsMeas_ge_on_ball μ hε hR hc₀_pos hc₀ hx
  have hs_pos := sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx
  have hrew : (fun y ↦ transDensityMeas ε μ x y • y) =
      fun y ↦ (sEpsMeas ε μ x)⁻¹ • (qTildeMeas ε μ x y • y) := by
    ext y; rw [transDensityMeas_apply, div_eq_inv_mul, mul_smul]
  rw [hrew, integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
    transMeanNormBound_apply]
  have hinv_le : (sEpsMeas ε μ x)⁻¹ ≤ (c₀ * ballMinKernel ε R)⁻¹ :=
    inv_anti₀ (mul_pos hc₀_pos (ballMinKernel_pos ε R)) hs_lo
  have hint_le : ‖∫ y, qTildeMeas ε μ x y • y ∂μ‖ ≤
      Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) := by
    calc ‖∫ y, qTildeMeas ε μ x y • y ∂μ‖
        ≤ ∫ y, ‖qTildeMeas ε μ x y • y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) ∂μ := by
          refine integral_mono (integrable_smul_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).norm
            (integrable_const _) fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (qTildeMeas_nonneg ε μ x y), mul_comm]
          exact norm_mul_qTildeMeas_le μ hε hR hc₀_pos hc₀ hx y
      _ = Real.sqrt ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) := by simp
  exact mul_le_mul hinv_le hint_le (norm_nonneg _)
    (inv_nonneg.mpr (mul_nonneg hc₀_pos.le (ballMinKernel_nonneg ε R)))

/-- Uniform bound on `‖meanFieldGainMeas ε μ h φ x‖` for `‖x‖ ≤ R`. -/
theorem norm_meanFieldGainMeas_le_on_ball {ε R c₀ M_h M_φ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ y, |h y| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : Measurable φ) (hφ_bound : ∀ y, |φ y| ≤ M_φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖meanFieldGainMeas ε μ h φ x‖ ≤
      ((M_φ + ε * M_h) / ε) * transMeanNormBound ε R c₀ := by
  set MR : ℝ := M_φ + ε * M_h
  have hMR_nn : 0 ≤ MR := by positivity
  have hR_meas : Measurable (meanFieldR ε h φ) := by
    rw [meanFieldR_def]; exact hφ_meas.add (measurable_const.mul hh_meas)
  have hR_bd : ∀ y, |meanFieldR ε h φ y| ≤ MR := fun y ↦ by
    rw [meanFieldR_apply]
    calc |φ y + ε * h y| ≤ |φ y| + |ε * h y| := abs_add_le _ _
      _ = |φ y| + ε * |h y| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ M_φ + ε * M_h := add_le_add (hφ_bound y) (mul_le_mul_of_nonneg_left (hh_bound y) hε.le)
  have hs_lo := sEpsMeas_ge_on_ball μ hε hR hc₀_pos hc₀ hx
  have hs_pos := sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx
  have htd_meas : Measurable (fun y ↦ transDensityMeas ε μ x y) := by
    simp_rw [transDensityMeas_apply]
    exact (continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.div_const _
  have h1 : ‖∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ‖ ≤
      MR * transMeanNormBound ε R c₀ := by
    have hpt_bd : ∀ y, ‖(meanFieldR ε h φ y * transDensityMeas ε μ x y) • y‖ ≤
        MR * transMeanNormBound ε R c₀ := fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y),
        transDensityMeas_apply]
      have hrew : |meanFieldR ε h φ y| * (qTildeMeas ε μ x y / sEpsMeas ε μ x) * ‖y‖ =
          |meanFieldR ε h φ y| * ((sEpsMeas ε μ x)⁻¹ * (‖y‖ * qTildeMeas ε μ x y)) := by ring
      rw [hrew]
      have hinv_le : (sEpsMeas ε μ x)⁻¹ ≤ (c₀ * ballMinKernel ε R)⁻¹ :=
        inv_anti₀ (mul_pos hc₀_pos (ballMinKernel_pos ε R)) hs_lo
      have hmul : (sEpsMeas ε μ x)⁻¹ * (‖y‖ * qTildeMeas ε μ x y) ≤
          transMeanNormBound ε R c₀ := by
        rw [transMeanNormBound_apply]
        exact mul_le_mul hinv_le (norm_mul_qTildeMeas_le μ hε hR hc₀_pos hc₀ hx y)
          (mul_nonneg (norm_nonneg y) (qTildeMeas_nonneg ε μ x y))
          (inv_nonneg.mpr (mul_nonneg hc₀_pos.le (ballMinKernel_nonneg ε R)))
      exact mul_le_mul (hR_bd y) hmul
        (mul_nonneg (inv_nonneg.mpr hs_pos.le)
          (mul_nonneg (norm_nonneg y) (qTildeMeas_nonneg ε μ x y))) hMR_nn
    have hint1 : Integrable (fun y ↦ (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y) μ :=
      Integrable.of_bound ((hR_meas.mul htd_meas).smul measurable_id).aestronglyMeasurable
        (MR * transMeanNormBound ε R c₀) (Filter.Eventually.of_forall hpt_bd)
    calc ‖∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ‖
        ≤ ∫ y, ‖(meanFieldR ε h φ y * transDensityMeas ε μ x y) • y‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y, MR * transMeanNormBound ε R c₀ ∂μ :=
          integral_mono hint1.norm (integrable_const _) hpt_bd
      _ = MR * transMeanNormBound ε R c₀ := by simp
  have h2 : |∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ| ≤ MR := by
    have htd_int : Integrable (fun y ↦ transDensityMeas ε μ x y) μ := by
      simp only [transDensityMeas_apply]
      exact (integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).div_const _
    have hint2 : Integrable (fun y ↦ meanFieldR ε h φ y * transDensityMeas ε μ x y) μ :=
      (htd_int.const_mul MR).mono' (hR_meas.mul htd_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y)]
          exact mul_le_mul_of_nonneg_right (hR_bd y)
            (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y))
    calc |∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ|
        ≤ ∫ y, |meanFieldR ε h φ y * transDensityMeas ε μ x y| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ meanFieldR ε h φ y * transDensityMeas ε μ x y)
      _ ≤ ∫ y, MR * transDensityMeas ε μ x y ∂μ :=
          integral_mono hint2.norm (htd_int.const_mul MR) fun y ↦ by
            rw [abs_mul, abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y)]
            exact mul_le_mul_of_nonneg_right (hR_bd y)
              (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y)
      _ = MR := by
          rw [integral_const_mul, integral_transDensityMeas_eq_one μ hε hR hc₀_pos hc₀ hx, mul_one]
  have h3 := norm_integral_transDensityMeas_smul_id_le μ hε hR hc₀_pos hc₀ hx
  rw [meanFieldGainMeas_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
  have hsub : ‖(∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ) -
      (∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ) •
        (∫ y, transDensityMeas ε μ x y • y ∂μ)‖ ≤ 2 * (MR * transMeanNormBound ε R c₀) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hprod : |∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ| *
        ‖∫ y, transDensityMeas ε μ x y • y ∂μ‖ ≤ MR * transMeanNormBound ε R c₀ :=
      mul_le_mul h2 h3 (norm_nonneg _) hMR_nn
    linarith
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by
    dsimp only [MR]; field_simp [hε.ne'])

/-- Uniform bound on `‖empGainInf ε X h i‖` on `B(0, R)` requiring only boundedness of `h`. -/
theorem norm_empGainInf_le_of_bound_on_ball {ε R M_h : ℝ} (hε : 0 < ε)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} (hX : ∀ m : Fin N, ‖X m‖ ≤ R)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hM : 0 ≤ M_h) (hbound : ∀ x, |h x| ≤ M_h) (i : Fin N) :
    ‖empGainInf ε X h i‖ ≤ (R / ε) * cGammaBall ε R M_h := by
  have hR : 0 ≤ R := (norm_nonneg (X i)).trans (hX i)
  have hcg := cGammaBall_nonneg (R := R) hε hM
  rw [empGainInf_apply, empGainOfR_eq_shifted, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
  have hterm : ∀ j k : Fin N,
      ‖(markovMat ε X i j * markovMat ε X i k * (rInf ε X h j - rInf ε X h k)) • (X j - X i)‖ ≤
        markovMat ε X i j * markovMat ε X i k * (2 * R * cGammaBall ε R M_h) := fun j k ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (markovMat_nonneg ε X i j), abs_of_nonneg (markovMat_nonneg ε X i k),
      mul_assoc (markovMat ε X i j * markovMat ε X i k)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k))
    have hdist : ‖X j - X i‖ ≤ 2 * R := by linarith [norm_sub_le (X j) (X i), hX j, hX i]
    exact (mul_le_mul (abs_rInf_sub_le_on_ball hε hX hM hbound j k) hdist (norm_nonneg _)
      hcg).trans_eq (by ring)
  have hsum : ‖∑ j : Fin N, ∑ k : Fin N,
      (markovMat ε X i j * markovMat ε X i k * (rInf ε X h j - rInf ε X h k)) • (X j - X i)‖ ≤
      2 * R * cGammaBall ε R M_h := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)).trans
      ((Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k).trans_eq ?_)
    have hpull : ∀ j : Fin N, ∑ k : Fin N,
        markovMat ε X i j * markovMat ε X i k * (2 * R * cGammaBall ε R M_h) =
        markovMat ε X i j * (2 * R * cGammaBall ε R M_h) := fun j ↦ by
      simp_rw [mul_assoc (markovMat ε X i j), mul_left_comm (markovMat ε X i j),
        ← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
    simp_rw [hpull, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hε.ne'])

end MeasureDensityBounds

end
end
end Papers.arxiv_2109_02761
