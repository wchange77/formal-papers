module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.BrownianSheet
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# `L²`-Closure of Gaussian Processes and Gaussian Conditional Expectation

This module develops the `L²` Gaussian Hilbert-space closure and conditional expectation projection
theorems used in `arXiv:2407.06386`:

1. **Gaussian `L²`-closure (`section GaussianClosure`)**: affine shifts preserve `HasGaussianLaw`,
   `L²` limits of Gaussian random variables and Gaussian processes are Gaussian, elements of
   `closedAffineSpan X P` remain jointly Gaussian with `X`, and elements in `closedAffineSpan`
   and `closedLinearSpanOfLp` of independent centered noises are orthogonal and independent
   (`indepFun_sheetWiener_of_indep`).
2. **Gaussian conditional expectation (`section GaussianCondExp`)**: when `(Y, U)` is jointly
   Gaussian, `Y - starProjection (closedAffineSpan U P) Y` is independent of `σ(U)`, and the
   conditional expectation `P[Y | σ(U)]` coincides almost surely with the orthogonal projection of
   `Y` onto `closedAffineSpan U P` (`condExp_eq_orthogonalProjection_closedAffineSpan`, §2.1).
-/

public section

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### 1. `L²`-closure of Gaussian laws and processes -/

section GaussianClosure

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub]; ring_nf
  rw [hfac, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity)]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos] at hsin
  linarith

private lemma integral_norm_mul_norm_Lp_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (U V : Lp E 2 P) :
    ∫ ω, ‖U ω‖ * ‖V ω‖ ∂P ≤ ‖U‖ * ‖V‖ := by
  have hU : MemLp (fun ω ↦ ‖U ω‖) 2 P := (Lp.memLp U).norm
  have hV : MemLp (fun ω ↦ ‖V ω‖) 2 P := (Lp.memLp V).norm
  have hinner : ∫ ω, ‖U ω‖ * ‖V ω‖ ∂P =
      ⟪hU.toLp (fun ω ↦ ‖U ω‖), hV.toLp (fun ω ↦ ‖V ω‖)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with ω hUω hVω
    rw [hUω, hVω, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcs := real_inner_le_norm (hU.toLp (fun ω ↦ ‖U ω‖)) (hV.toLp (fun ω ↦ ‖V ω‖))
  have hnU : ‖hU.toLp (fun ω ↦ ‖U ω‖)‖ = ‖U‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable U)]
  have hnV : ‖hV.toLp (fun ω ↦ ‖V ω‖)‖ = ‖V‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable V)]
  rw [hinner]
  exact hcs.trans_eq (by rw [hnU, hnV])

private lemma integral_norm_Lp_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] (Z : Lp E 2 P) :
    ∫ ω, ‖Z ω‖ ∂P ≤ ‖Z‖ := by
  have hZ : MemLp (fun ω ↦ ‖Z ω‖) 2 P := (Lp.memLp Z).norm
  have hle := integral_norm_mul_norm_Lp_le (hZ.toLp (fun ω ↦ ‖Z ω‖)) (Lp.const 2 P (1 : ℝ))
  have h_eq : ∫ ω, ‖Z ω‖ ∂P =
      ∫ ω, ‖(hZ.toLp (fun ω ↦ ‖Z ω‖)) ω‖ * ‖(Lp.const 2 P (1 : ℝ)) ω‖ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hZ.coeFn_toLp, Lp.coeFn_const 2 P (1 : ℝ)] with ω hZω h1ω
    rw [hZω, h1ω, Function.const_apply, Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one]
  have hnZ : ‖hZ.toLp (fun ω ↦ ‖Z ω‖)‖ = ‖Z‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable Z)]
  have hn1 : ‖Lp.const 2 P (1 : ℝ)‖ ≤ 1 := by
    simpa using (Lp.norm_const_le (p := 2) (μ := P) (c := (1 : ℝ)))
  rw [h_eq]
  exact hle.trans (by rw [hnZ]; exact mul_le_of_le_one_right (norm_nonneg _) hn1)

private lemma integral_Lp_eq_inner_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Lp ℝ 2 P) :
    ∫ ω, (Z : Ω → ℝ) ω ∂P = ⟪Z, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
  rw [h1]; simp

/-- Adding a constant vector preserves `HasGaussianLaw`. -/
theorem hasGaussianLaw_const_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : E) {X : Ω → E} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω ↦ c + X ω) P where
  aemeasurable := (continuous_const_add c).measurable.comp_aemeasurable hX.aemeasurable
  isGaussian_map := by
    have := hX.isGaussian_map
    have hcomp : P.map (fun ω ↦ c + X ω) = (P.map X).map (fun x ↦ c + x) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (continuous_const_add c).measurable.aemeasurable hX.aemeasurable]
      rfl
    rw [hcomp]
    infer_instance

/-- The `L²` limit of a sequence of Gaussian random variables has a Gaussian law. -/
theorem hasGaussianLaw_of_tendsto_Lp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Lp E 2 P} {Y : Lp E 2 P} (hXY : Tendsto X atTop (𝓝 Y))
    (hX : ∀ n, HasGaussianLaw (X n : Ω → E) P) :
    HasGaussianLaw (Y : Ω → E) P := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  have hY_ae : AEMeasurable (Y : Ω → E) P := (Lp.aestronglyMeasurable Y).aemeasurable
  rw [hasGaussianLaw_iff_charFunDual_map_eq hY_ae]
  intro L
  have hdiff_tend : Tendsto (fun n ↦ ‖X n - Y‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hXY
  have hchar_int (Z : Lp E 2 P) : Integrable (fun ω ↦ Complex.exp ((L (Z ω) : ℂ) * I)) P := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      L.continuous).mul continuous_const)).measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable Z).aemeasurable).aestronglyMeasurable
  have hint_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
      {g : Ω → F} (hg : Integrable g P)
      (hae : (fun ω ↦ ‖g ω‖) ≤ᵐ[P] fun ω ↦ ‖L‖ * ‖(X n - Y) ω‖) :
      ‖∫ ω, g ω ∂P‖ ≤ ‖L‖ * ‖X n - Y‖ :=
    calc ‖∫ ω, g ω ∂P‖ ≤ ∫ ω, ‖g ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖L‖ * ‖(X n - Y) ω‖ ∂P := integral_mono_ae hg.norm
          (((Lp.memLp (X n - Y)).integrable one_le_two).norm.const_mul _) hae
      _ = ‖L‖ * ∫ ω, ‖(X n - Y) ω‖ ∂P := integral_const_mul _ _
      _ ≤ ‖L‖ * ‖X n - Y‖ :=
          mul_le_mul_of_nonneg_left (integral_norm_Lp_le (X n - Y)) (norm_nonneg _)
  have hchar_tend : Tendsto (fun n ↦ charFunDual (P.map (X n : Ω → E)) L) atTop
      (𝓝 (charFunDual (P.map (Y : Ω → E)) L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hdiff_tend.const_mul ‖L‖)
    rw [charFunDual_apply, charFunDual_apply,
      integral_map (hX n).aemeasurable (by fun_prop),
      integral_map hY_ae (by fun_prop), ← integral_sub (hchar_int (X n)) (hchar_int Y)]
    refine hint_bound n ((hchar_int (X n)).sub (hchar_int Y)) ?_
    filter_upwards [Lp.coeFn_sub (X n) Y] with ω hω
    refine (norm_exp_ofReal_mul_I_sub_le (L (X n ω)) (L (Y ω))).trans ?_
    have hsub : (X n : Ω → E) ω - (Y : Ω → E) ω = (X n - Y : Lp E 2 P) ω := hω.symm
    rw [← Real.norm_eq_abs, ← L.map_sub, hsub]; exact L.le_opNorm _
  have hmean_tend :
      Tendsto (fun n ↦ P[L ∘ (X n : Ω → E)]) atTop (𝓝 (P[L ∘ (Y : Ω → E)])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hdiff_tend.const_mul ‖L‖)
    have hLXn : Integrable (L ∘ (X n : Ω → E)) P := (L.comp_memLp (X n)).integrable one_le_two
    have hLY : Integrable (L ∘ (Y : Ω → E)) P := (L.comp_memLp Y).integrable one_le_two
    rw [← integral_sub hLXn hLY]
    refine hint_bound n (hLXn.sub hLY) ?_
    filter_upwards [Lp.coeFn_sub (X n) Y] with ω hω
    have hsub : (X n : Ω → E) ω - (Y : Ω → E) ω = (X n - Y : Lp E 2 P) ω := hω.symm
    simp only [Function.comp_apply, ← L.map_sub, hsub]; exact L.le_opNorm _
  have hsq_tend : Tendsto (fun n ↦ ∫ ω, (L (X n ω)) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (L (Y ω)) ^ 2 ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim_zero : Tendsto (fun n ↦ ‖L‖ ^ 2 * ‖X n - Y‖ * ‖X n + Y‖) atTop (𝓝 0) := by
      simpa using ((hdiff_tend.const_mul (‖L‖ ^ 2)).mul (hXY.add tendsto_const_nhds).norm)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
    have hLXn2 : Integrable (fun ω ↦ (L (X n ω)) ^ 2) P := (L.comp_memLp (X n)).integrable_sq
    have hLY2 : Integrable (fun ω ↦ (L (Y ω)) ^ 2) P := (L.comp_memLp Y).integrable_sq
    rw [← integral_sub hLXn2 hLY2]
    have hae : (fun ω ↦ ‖(L (X n ω)) ^ 2 - (L (Y ω)) ^ 2‖) ≤ᵐ[P]
        fun ω ↦ ‖L‖ ^ 2 * (‖(X n - Y) ω‖ * ‖(X n + Y) ω‖) := by
      filter_upwards [Lp.coeFn_sub (X n) Y, Lp.coeFn_add (X n) Y] with ω hsub hadd
      have h1 : (X n : Ω → E) ω - (Y : Ω → E) ω = (X n - Y : Lp E 2 P) ω := hsub.symm
      have h2 : (X n : Ω → E) ω + (Y : Ω → E) ω = (X n + Y : Lp E 2 P) ω := hadd.symm
      have hfac : (L (X n ω)) ^ 2 - (L (Y ω)) ^ 2 = L ((X n - Y) ω) * L ((X n + Y) ω) := by
        rw [sq_sub_sq, mul_comm, ← L.map_sub, ← L.map_add, h1, h2]
      rw [hfac, norm_mul]
      calc ‖L ((X n - Y) ω)‖ * ‖L ((X n + Y) ω)‖
          ≤ (‖L‖ * ‖(X n - Y) ω‖) * (‖L‖ * ‖(X n + Y) ω‖) :=
            mul_le_mul (L.le_opNorm _) (L.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖L‖ ^ 2 * (‖(X n - Y) ω‖ * ‖(X n + Y) ω‖) := by ring
    have hint_mul : MemLp (fun ω ↦ ‖(X n - Y) ω‖ * ‖(X n + Y) ω‖) 1 P :=
      (Lp.memLp (X n - Y)).norm.fun_mul (Lp.memLp (X n + Y)).norm
    calc ‖∫ ω, ((L (X n ω)) ^ 2 - (L (Y ω)) ^ 2) ∂P‖
        ≤ ∫ ω, ‖(L (X n ω)) ^ 2 - (L (Y ω)) ^ 2‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖L‖ ^ 2 * (‖(X n - Y) ω‖ * ‖(X n + Y) ω‖) ∂P := integral_mono_ae
          (hLXn2.sub hLY2).norm ((memLp_one_iff_integrable.mp hint_mul).const_mul _) hae
      _ = ‖L‖ ^ 2 * ∫ ω, ‖(X n - Y) ω‖ * ‖(X n + Y) ω‖ ∂P := integral_const_mul _ _
      _ ≤ ‖L‖ ^ 2 * (‖X n - Y‖ * ‖X n + Y‖) := mul_le_mul_of_nonneg_left
          (integral_norm_mul_norm_Lp_le (X n - Y) (X n + Y)) (sq_nonneg _)
      _ = ‖L‖ ^ 2 * ‖X n - Y‖ * ‖X n + Y‖ := by ring
  have hvar_tend : Tendsto (fun n ↦ Var[L ∘ (X n : Ω → E); P]) atTop
      (𝓝 (Var[L ∘ (Y : Ω → E); P])) := by
    simp_rw [fun n ↦ variance_eq_sub (L.comp_memLp (X n)), variance_eq_sub (L.comp_memLp Y)]
    exact hsq_tend.sub (hmean_tend.pow 2)
  have hrhs_tend : Tendsto (fun n ↦ Complex.exp (((P[L ∘ (X n : Ω → E)] : ℝ) : ℂ) * I -
      Var[L ∘ (X n : Ω → E); P] / 2)) atTop
      (𝓝 (Complex.exp (((P[L ∘ (Y : Ω → E)] : ℝ) : ℂ) * I -
        Var[L ∘ (Y : Ω → E); P] / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hmean_tend).mul
        tendsto_const_nhds).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_tend).div_const 2))
  have hseq : (fun n ↦ charFunDual (P.map (X n : Ω → E)) L) =
      fun n ↦ Complex.exp (((P[L ∘ (X n : Ω → E)] : ℝ) : ℂ) * I -
        Var[L ∘ (X n : Ω → E); P] / 2) :=
    funext fun n ↦ (hX n).charFunDual_map_eq L
  rw [hseq] at hchar_tend
  exact tendsto_nhds_unique hchar_tend hrhs_tend

private lemma memLp_restrict_finset {Ω E T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (I : Finset T) (Z : T → Lp E 2 P) :
    MemLp (fun ω ↦ I.restrict (fun t ↦ (Z t : Ω → E) ω)) 2 P := by
  have haes : AEStronglyMeasurable (fun ω ↦ I.restrict (fun t ↦ (Z t : Ω → E) ω)) P :=
    (measurable_pi_iff.mpr fun i : I ↦
      (Lp.stronglyMeasurable (Z i.1)).measurable).aestronglyMeasurable
  have hpt (ω : Ω) : ‖I.restrict (fun t ↦ (Z t : Ω → E) ω)‖ ≤ ∑ i : I, ‖(Z i.1 : Ω → E) ω‖ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg ((Z j.1 : Ω → E) ω))
      (Finset.mem_univ i)
  have hsum_fn : (fun ω ↦ ∑ i : I, ‖(Z i.1 : Ω → E) ω‖) =
      ∑ i ∈ (Finset.univ : Finset I), fun ω ↦ ‖(Z i.1 : Ω → E) ω‖ := by ext ω; simp
  have hle : eLpNorm (fun ω ↦ I.restrict (fun t ↦ (Z t : Ω → E) ω)) 2 P ≤
      ∑ i : I, eLpNorm (Z i.1 : Ω → E) 2 P := by
    calc eLpNorm (fun ω ↦ I.restrict (fun t ↦ (Z t : Ω → E) ω)) 2 P
        ≤ eLpNorm (fun ω ↦ ∑ i : I, ‖(Z i.1 : Ω → E) ω‖) 2 P := eLpNorm_mono_real haes hpt
      _ ≤ ∑ i : I, eLpNorm (fun ω ↦ ‖(Z i.1 : Ω → E) ω‖) 2 P := by
          rw [hsum_fn]; exact eLpNorm_sum_le one_le_two
      _ = ∑ i : I, eLpNorm (Z i.1 : Ω → E) 2 P := Finset.sum_congr rfl fun i _ ↦
          eLpNorm_norm _ (Lp.aestronglyMeasurable (Z i.1))
  exact lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun i _ ↦ (Lp.memLp (Z i.1)).eLpNorm_lt_top)

/-- An `L²`-convergent sequence of Gaussian processes has a Gaussian process limit. -/
theorem isGaussianProcess_of_tendsto_Lp {Ω E T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → T → Lp E 2 P} {Y : T → Lp E 2 P}
    (hX : ∀ n, IsGaussianProcess (fun t ω ↦ (X n t : Ω → E) ω) P)
    (hXY : ∀ t, Tendsto (fun n ↦ X n t) atTop (𝓝 (Y t))) :
    IsGaussianProcess (fun t ω ↦ (Y t : Ω → E) ω) P := by
  refine ⟨fun I ↦ ?_⟩
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  have hXn_mem (n : ℕ) := memLp_restrict_finset I (X n)
  have hY_mem := memLp_restrict_finset I Y
  have h_tend : Tendsto (fun n ↦ (hXn_mem n).toLp _) atTop (𝓝 (hY_mem.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hsum_tend : Tendsto (fun n ↦ ∑ i : I, eLpNorm (⇑(X n i.1) - ⇑(Y i.1)) 2 P) atTop
        (𝓝 0) := by
      have h_each (i : I) : Tendsto (fun n ↦ eLpNorm (⇑(X n i.1) - ⇑(Y i.1)) 2 P) atTop (𝓝 0) :=
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hXY i.1)
      simpa using tendsto_finsetSum (Finset.univ : Finset I) fun i _ ↦ h_each i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hpt (ω : Ω) : ‖((fun ω ↦ I.restrict (fun t ↦ (X n t : Ω → E) ω)) -
        (fun ω ↦ I.restrict (fun t ↦ (Y t : Ω → E) ω))) ω‖ ≤
        ∑ i : I, ‖(X n i.1 : Ω → E) ω - (Y i.1 : Ω → E) ω‖ := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact fun i ↦ Finset.single_le_sum
        (fun j _ ↦ norm_nonneg ((X n j.1 : Ω → E) ω - (Y j.1 : Ω → E) ω)) (Finset.mem_univ i)
    have hsum_fn : (fun ω ↦ ∑ i : I, ‖(X n i.1 : Ω → E) ω - (Y i.1 : Ω → E) ω‖) =
        ∑ i ∈ (Finset.univ : Finset I), fun ω ↦ ‖(X n i.1 : Ω → E) ω - (Y i.1 : Ω → E) ω‖ := by
      ext ω; simp
    calc eLpNorm ((fun ω ↦ I.restrict (fun t ↦ (X n t : Ω → E) ω)) -
            (fun ω ↦ I.restrict (fun t ↦ (Y t : Ω → E) ω))) 2 P
        ≤ eLpNorm (fun ω ↦ ∑ i : I, ‖(X n i.1 : Ω → E) ω - (Y i.1 : Ω → E) ω‖) 2 P :=
          eLpNorm_mono_real ((hXn_mem n).aestronglyMeasurable.sub hY_mem.aestronglyMeasurable) hpt
      _ ≤ ∑ i : I, eLpNorm (fun ω ↦ ‖(X n i.1 : Ω → E) ω - (Y i.1 : Ω → E) ω‖) 2 P := by
          rw [hsum_fn]; exact eLpNorm_sum_le one_le_two
      _ = ∑ i : I, eLpNorm (⇑(X n i.1) - ⇑(Y i.1)) 2 P := Finset.sum_congr rfl fun i _ ↦
          eLpNorm_norm _ ((Lp.aestronglyMeasurable (X n i.1)).sub (Lp.aestronglyMeasurable (Y i.1)))
  have hG_n (n : ℕ) : HasGaussianLaw (((hXn_mem n).toLp _) : Ω → I → E) P :=
    ((hX n).hasGaussianLaw I).congr (hXn_mem n).coeFn_toLp.symm
  exact (hasGaussianLaw_of_tendsto_Lp h_tend hG_n).congr hY_mem.coeFn_toLp

/-- Function-valued version of `isGaussianProcess_of_tendsto_Lp`. -/
theorem isGaussianProcess_of_tendsto_memLp {Ω E T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → T → Ω → E} {Y : T → Ω → E}
    (hX : ∀ n, IsGaussianProcess (X n) P)
    (hX_mem : ∀ n t, MemLp (X n t) 2 P) (hY_mem : ∀ t, MemLp (Y t) 2 P)
    (hXY : ∀ t, Tendsto (fun n ↦ (hX_mem n t).toLp (X n t)) atTop (𝓝 ((hY_mem t).toLp (Y t)))) :
    IsGaussianProcess Y P := by
  have hX' (n : ℕ) : IsGaussianProcess (fun t ω ↦ ((hX_mem n t).toLp (X n t) : Ω → E) ω) P :=
    (hX n).congr fun t ↦ (hX_mem n t).coeFn_toLp.symm
  exact (isGaussianProcess_of_tendsto_Lp hX' hXY).congr fun t ↦ (hY_mem t).coeFn_toLp

/-- Closed affine `L²(P)` span of constants and a family of real random variables `X`. -/
def closedAffineSpan {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ ({ f : Lp ℝ 2 P | (f : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) } ∪
    { f : Lp ℝ 2 P | ∃ t, (f : Ω → ℝ) =ᵐ[P] X t })).topologicalClosure

/-- Definitional unfolding of `closedAffineSpan`. -/
theorem closedAffineSpan_def {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ) (P : Measure Ω) :
    closedAffineSpan X P =
      (Submodule.span ℝ ({ f : Lp ℝ 2 P | (f : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) } ∪
        { f : Lp ℝ 2 P | ∃ t, (f : Ω → ℝ) =ᵐ[P] X t })).topologicalClosure := by rfl

/-- `closedAffineSpan X P` is closed in `Lp ℝ 2 P`. -/
theorem isClosed_closedAffineSpan {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ)
    (P : Measure Ω) : IsClosed (closedAffineSpan X P : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- `closedAffineSpan X P` admits an orthogonal projection in `Lp ℝ 2 P`. -/
instance instHasOrthogonalProjectionClosedAffineSpan {Ω T : Type*} [MeasurableSpace Ω]
    (X : T → Ω → ℝ) (P : Measure Ω) : (closedAffineSpan X P).HasOrthogonalProjection :=
  have : CompleteSpace (closedAffineSpan X P) :=
    (isClosed_closedAffineSpan X P).isComplete.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Explicit generator characterization of `closedAffineSpan` when `P` is finite and
`X t ∈ L²(P)`. -/
theorem closedAffineSpan_eq_span {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : T → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) :
    closedAffineSpan X P =
      (Submodule.span ℝ (Set.insert (Lp.const 2 P (1 : ℝ))
        (Set.range fun t ↦ (hX t).toLp (X t)))).topologicalClosure := by
  rw [closedAffineSpan_def]
  congr 2
  ext f
  simp only [mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (hf | ⟨t, ht⟩)
    · exact Or.inl (Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm))
    · exact Or.inr ⟨t, Lp.ext ((hX t).coeFn_toLp.trans ht.symm)⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact Or.inl (Lp.coeFn_const 2 P (1 : ℝ))
    · exact Or.inr ⟨t, (hX t).coeFn_toLp⟩

/-- Constant functions belong to `closedAffineSpan X P` whenever `P` is finite. -/
theorem const_mem_closedAffineSpan {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (X : T → Ω → ℝ) (c : ℝ) :
    Lp.const 2 P c ∈ closedAffineSpan X P := by
  rw [closedAffineSpan_def]
  refine Submodule.le_topologicalClosure _ ?_
  have h1 : Lp.const 2 P (1 : ℝ) ∈ Submodule.span ℝ
      ({ f : Lp ℝ 2 P | (f : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) } ∪
        { f : Lp ℝ 2 P | ∃ t, (f : Ω → ℝ) =ᵐ[P] X t }) :=
    Submodule.subset_span (Or.inl (Lp.coeFn_const 2 P (1 : ℝ)))
  have hsmul : c • Lp.const 2 P (1 : ℝ) = Lp.const 2 P c := by
    ext1
    filter_upwards [Lp.coeFn_smul c (Lp.const 2 P (1 : ℝ)), Lp.coeFn_const 2 P (1 : ℝ),
      Lp.coeFn_const 2 P c] with ω h1' h2' h3'
    rw [h1', Pi.smul_apply, smul_eq_mul, h2', h3', Function.const_apply, Function.const_apply,
      mul_one]
  rw [← hsmul]
  exact Submodule.smul_mem _ c h1

/-- Any `X t ∈ L²(P)` belongs to `closedAffineSpan X P`. -/
theorem toLp_mem_closedAffineSpan {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : T → Ω → ℝ) {t : T} (ht : MemLp (X t) 2 P) :
    ht.toLp (X t) ∈ closedAffineSpan X P := by
  rw [closedAffineSpan_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨t, ht.coeFn_toLp⟩))

/-- Any element of `closedAffineSpan X P` is jointly Gaussian with a Gaussian process `X`. -/
theorem isGaussianProcess_of_mem_closedAffineSpan {Ω T S : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {Z : S → Lp ℝ 2 P}
    (hZ : ∀ s, Z s ∈ closedAffineSpan X P) :
    IsGaussianProcess (Sum.elim X (fun s ω ↦ (Z s : Ω → ℝ) ω)) P := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX_mem (t : T) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  let S₀ : Set (Lp ℝ 2 P) :=
    Set.insert (Lp.const 2 P (1 : ℝ)) (Set.range fun t ↦ (hX_mem t).toLp (X t))
  have hZ' (s : S) : Z s ∈ (Submodule.span ℝ S₀).topologicalClosure := by
    rw [← closedAffineSpan_eq_span hX_mem]; exact hZ s
  choose U hU_mem hU_tend using fun s ↦ mem_closure_iff_seq_limit.mp (hZ' s)
  have h_span_rep : ∀ u ∈ Submodule.span ℝ S₀, ∃ (c₀ : ℝ) (J : Finset T) (c : T → ℝ),
      (u : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + ∑ t ∈ J, c t * X t ω := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨t, rfl⟩
      · refine ⟨1, ∅, 0, ?_⟩
        filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
        rw [hω]; simp
      · refine ⟨0, {t}, fun _ ↦ 1, ?_⟩
        filter_upwards [(hX_mem t).coeFn_toLp] with ω hω
        rw [hω]; simp
    | zero =>
      refine ⟨0, ∅, 0, ?_⟩
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω _
      simp
    | add u v _ _ hu hv =>
      rcases hu with ⟨c₀₁, J₁, c₁, h1⟩
      rcases hv with ⟨c₀₂, J₂, c₂, h2⟩
      refine ⟨c₀₁ + c₀₂, J₁ ∪ J₂,
        fun t ↦ (if t ∈ J₁ then c₁ t else 0) + (if t ∈ J₂ then c₂ t else 0), ?_⟩
      filter_upwards [Lp.coeFn_add u v, h1, h2] with ω hadd huω hvω
      simp only [hadd, Pi.add_apply, huω, hvω]
      have hs1 : ∑ t ∈ J₁ ∪ J₂, (if t ∈ J₁ then c₁ t else 0) * X t ω =
          ∑ t ∈ J₁, c₁ t * X t ω := by
        simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr subset_union_left]
      have hs2 : ∑ t ∈ J₁ ∪ J₂, (if t ∈ J₂ then c₂ t else 0) * X t ω =
          ∑ t ∈ J₂, c₂ t * X t ω := by
        simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr subset_union_right]
      simp_rw [add_mul, Finset.sum_add_distrib, hs1, hs2]; ring
    | smul a u _ hu =>
      rcases hu with ⟨c₀, J, c, h1⟩
      refine ⟨a * c₀, J, fun t ↦ a * c t, ?_⟩
      filter_upwards [Lp.coeFn_smul a u, h1] with ω hsmul huω
      simp only [hsmul, Pi.smul_apply, smul_eq_mul, huω, mul_add, Finset.mul_sum, mul_assoc]
  let Y : ℕ → T ⊕ S → Lp ℝ 2 P :=
    fun n k ↦ Sum.elim (fun t ↦ (hX_mem t).toLp (X t)) (fun s ↦ U s n) k
  have hY_gp (n : ℕ) : IsGaussianProcess (fun k ω ↦ (Y n k : Ω → ℝ) ω) P := by
    refine ⟨fun K ↦ ?_⟩
    have h_each (k : K) : ∃ (c₀ : ℝ) (J : Finset T) (c : T → ℝ),
        (Y n k.1 : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + ∑ t ∈ J, c t * X t ω := by
      rcases k.1 with t | s
      · refine ⟨0, {t}, fun _ ↦ 1, ?_⟩
        filter_upwards [(hX_mem t).coeFn_toLp] with ω hω
        simp [Y, hω]
      · exact h_span_rep (U s n) (hU_mem s n)
    choose c₀ J c hrep using h_each
    let Jall : Finset T := K.attach.biUnion J
    let v : K → ℝ := fun k ↦ c₀ k
    let L_lin : (Jall → ℝ) →ₗ[ℝ] (K → ℝ) :=
      { toFun x k := ∑ t ∈ J k, c k t * (if ht : t ∈ Jall then x ⟨t, ht⟩ else 0)
        map_add' x y := by
          ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp [mul_add]
        map_smul' a x := by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp [mul_left_comm] }
    let L : (Jall → ℝ) →L[ℝ] (K → ℝ) := L_lin.toContinuousLinearMap
    refine (hasGaussianLaw_const_add v ((hX.hasGaussianLaw Jall).map L)).congr ?_
    filter_upwards [ae_all_iff.mpr hrep] with ω hω
    ext k
    simp only [Pi.add_apply, v, L, LinearMap.coe_toContinuousLinearMap', Finset.restrict_def]
    rw [hω k]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    dsimp only [L_lin]
    split_ifs with ht'
    · rfl
    · exact False.elim (ht' (Finset.mem_biUnion.mpr ⟨k, Finset.mem_attach K k, ht⟩))
  have hY_tend (k : T ⊕ S) :
      Tendsto (fun n ↦ Y n k) atTop (𝓝 (Sum.elim (fun t ↦ (hX_mem t).toLp (X t)) Z k)) := by
    rcases k with t | s
    · exact tendsto_const_nhds
    · exact hU_tend s
  refine (isGaussianProcess_of_tendsto_Lp hY_gp hY_tend).congr fun k ↦ ?_
  rcases k with t | s
  · exact (hX_mem t).coeFn_toLp
  · exact EventuallyEq.rfl

/-- Closed linear `L²(P)` span of a family `X : T → Lp ℝ 2 P`. -/
def closedLinearSpanOfLp {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : T → Lp ℝ 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ (Set.range X)).topologicalClosure

/-- Definitional unfolding of `closedLinearSpanOfLp`. -/
theorem closedLinearSpanOfLp_def {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : T → Lp ℝ 2 P) :
    closedLinearSpanOfLp X = (Submodule.span ℝ (Set.range X)).topologicalClosure := by rfl

/-- `closedLinearSpanOfLp X` is closed in `Lp ℝ 2 P`. -/
theorem isClosed_closedLinearSpanOfLp {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : T → Lp ℝ 2 P) : IsClosed (closedLinearSpanOfLp X : Set (Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- `closedLinearSpanOfLp X` admits an orthogonal projection in `Lp ℝ 2 P`. -/
instance instHasOrthogonalProjectionClosedLinearSpanOfLp {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : T → Lp ℝ 2 P) : (closedLinearSpanOfLp X).HasOrthogonalProjection :=
  have : CompleteSpace (closedLinearSpanOfLp X) :=
    (isClosed_closedLinearSpanOfLp X).isComplete.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Orthogonality and vanishing expectation for elements of `closedAffineSpan X₁ P` and
`closedLinearSpanOfLp` generated by centered independent variables `X₂`. -/
theorem inner_eq_zero_of_mem_closedAffineSpan_of_indep {Ω T₁ T₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ : T₁ → Ω → ℝ} {X₂ : T₂ → Ω → ℝ}
    (h1 : ∀ t, MemLp (X₁ t) 2 P) (h2 : ∀ s, MemLp (X₂ s) 2 P)
    (h2_zero : ∀ s, ∫ ω, X₂ s ω ∂P = 0) (hind : ∀ t s, IndepFun (X₁ t) (X₂ s) P)
    {V W : Lp ℝ 2 P} (hV : V ∈ closedAffineSpan X₁ P)
    (hW : W ∈ closedLinearSpanOfLp (fun s ↦ (h2 s).toLp (X₂ s))) :
    ⟪V, W⟫_ℝ = 0 ∧ ∫ ω, (W : Ω → ℝ) ω ∂P = 0 := by
  have h_gen_1 (s : T₂) : ⟪Lp.const 2 P (1 : ℝ), (h2 s).toLp (X₂ s)⟫_ℝ = 0 := by
    rw [real_inner_comm, ← integral_Lp_eq_inner_const_one,
      integral_congr_ae (h2 s).coeFn_toLp, h2_zero s]
  have h_gen_X1 (t : T₁) (s : T₂) : ⟪(h1 t).toLp (X₁ t), (h2 s).toLp (X₂ s)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪((h1 t).toLp (X₁ t)) ω, ((h2 s).toLp (X₂ s)) ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ X₁ t ω * X₂ s ω := by
      filter_upwards [(h1 t).coeFn_toLp, (h2 s).coeFn_toLp] with ω h1ω h2ω
      simp [h1ω, h2ω, mul_comm]
    rw [integral_congr_ae hae, (hind t s).integral_fun_mul_eq_mul_integral
      (h1 t).aestronglyMeasurable (h2 s).aestronglyMeasurable, h2_zero s, mul_zero]
  have hV_gen (U : Lp ℝ 2 P) (hU : U ∈ closedAffineSpan X₁ P) (s : T₂) :
      ⟪U, (h2 s).toLp (X₂ s)⟫_ℝ = 0 := by
    let g := (h2 s).toLp (X₂ s)
    let K : Submodule ℝ (Lp ℝ 2 P) :=
      { carrier := { u | ⟪u, g⟫_ℝ = 0 }
        zero_mem' := inner_zero_left g
        add_mem' ha hb := by change ⟪_ + _, g⟫_ℝ = 0; rw [inner_add_left, ha, hb, add_zero]
        smul_mem' c a ha := by change ⟪c • a, g⟫_ℝ = 0; rw [inner_smul_left, ha, mul_zero] }
    have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) :=
      isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hsub : closedAffineSpan X₁ P ≤ K := by
      rw [closedAffineSpan_eq_span h1]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
      rintro x (rfl | ⟨t, rfl⟩)
      · exact h_gen_1 s
      · exact h_gen_X1 t s
    exact hsub hU
  have h_orth (U : Lp ℝ 2 P) (hU : U ∈ closedAffineSpan X₁ P) : ⟪U, W⟫_ℝ = 0 := by
    let K : Submodule ℝ (Lp ℝ 2 P) :=
      { carrier := { w | ⟪U, w⟫_ℝ = 0 }
        zero_mem' := inner_zero_right U
        add_mem' ha hb := by change ⟪U, _ + _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
        smul_mem' c a ha := by change ⟪U, c • a⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
    have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) :=
      isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id)) continuous_const
    have hsub : closedLinearSpanOfLp (fun s ↦ (h2 s).toLp (X₂ s)) ≤ K := by
      rw [closedLinearSpanOfLp_def]
      exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
        fun x ⟨s, hs⟩ ↦ hs ▸ hV_gen U hU s) hK_closed
    exact hsub hW
  refine ⟨h_orth V hV, ?_⟩
  rw [integral_Lp_eq_inner_const_one W, real_inner_comm]
  exact h_orth (Lp.const 2 P (1 : ℝ)) (const_mem_closedAffineSpan X₁ 1)

/-- Elements in `closedAffineSpan` of `(Y₀, B₁)` and `closedLinearSpanOfLp` of centered `B₂` are
orthogonal and independent under `IsFilteringNoiseSystem`. -/
theorem indepFun_sheetWiener_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    {V W : Lp ℝ 2 P}
    (hV : V ∈ closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P)
    (hW : W ∈ closedLinearSpanOfLp (fun z ↦ hN.sheet₂.toL2 z)) :
    ⟪V, W⟫_ℝ = 0 ∧ ∫ ω, (W : Ω → ℝ) ω ∂P = 0 ∧
      IndepFun (fun ω ↦ (V : Ω → ℝ) ω) (fun ω ↦ (W : Ω → ℝ) ω) P := by
  classical
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hN' := (isFilteringNoiseSystem_def P Y₀ B₁ B₂).mp hN
  let X₁ : Option (ℝ≥0 × ℝ≥0) → Ω → ℝ := fun k ↦ Option.elim k Y₀ B₁
  have h1 : ∀ k, MemLp (X₁ k) 2 P
    | none => hN.hasGaussianLaw_Y₀.memLp_two
    | some z => hN.sheet₁.memLp_two z
  have h2 : ∀ z, MemLp (B₂ z) 2 P := fun z ↦ hN.sheet₂.memLp_two z
  have hfun : (fun z ↦ hN.sheet₂.toL2 z) = fun z ↦ (h2 z).toLp (B₂ z) :=
    funext fun z ↦ Lp.ext ((hN.sheet₂.coeFn_toL2 z).trans (h2 z).coeFn_toLp.symm)
  rw [hfun] at hW
  have hind : ∀ k z, IndepFun (X₁ k) (B₂ z) P
    | none, z => hN.indepFun_Y₀_B₂.comp measurable_id (measurable_pi_apply z)
    | some w, z => hN'.2.2.2.1.comp (measurable_pi_apply w) (measurable_pi_apply z)
  obtain ⟨hinner, hWint⟩ := inner_eq_zero_of_mem_closedAffineSpan_of_indep h1 h2
    hN.sheet₂.integral_eval hind hV hW
  refine ⟨hinner, hWint, ?_⟩
  let Z : Bool → Lp ℝ 2 P := fun b ↦ bif b then V else W
  have hgp_all : IsGaussianProcess
      (Sum.elim (fun k ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω)))
        (fun b ω ↦ (Z b : Ω → ℝ) ω)) P := by
    refine isGaussianProcess_of_mem_closedAffineSpan hN.isGaussianProcess_joint fun b ↦ ?_
    cases b
    · have hW' : W ∈ closedAffineSpan B₂ P := by
        rw [closedAffineSpan_eq_span h2]
        refine (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)) hW
        rintro f ⟨z, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨z, rfl⟩
      rw [closedAffineSpan_def]
      refine (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)) hW'
      rintro f (hf | ⟨z, hz⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨some (Sum.inr z), hz⟩
    · rw [closedAffineSpan_def]
      refine (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)) hV
      rintro f (hf | ⟨k, hk⟩)
      · exact Or.inl hf
      · refine Or.inr ⟨Option.map Sum.inl k, ?_⟩; rcases k with _ | w <;> exact hk
  have hVW_law : HasGaussianLaw (fun ω ↦ ((V : Ω → ℝ) ω, (W : Ω → ℝ) ω)) P := by
    let a : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ⊕ Bool := Sum.inr true
    let b : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ⊕ Bool := Sum.inr false
    let idx : Finset (Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ⊕ Bool) := {a, b}
    let L : (idx → ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (⟨a, by simp [idx]⟩ : idx)).prod
        (ContinuousLinearMap.proj (R := ℝ) (⟨b, by simp [idx]⟩ : idx))
    refine ((hgp_all.hasGaussianLaw idx).map_of_measurable L (by fun_prop)).congr (.of_forall ?_)
    intro ω; simp [L, Z, a, b]
  have hcov : cov[(V : Ω → ℝ), (W : Ω → ℝ); P] = 0 := by
    rw [covariance_eq_sub (Lp.memLp V) (Lp.memLp W), hWint, mul_zero, sub_zero]
    have hVWi : ∫ ω, ((V : Ω → ℝ) * (W : Ω → ℝ)) ω ∂P = ⟪V, W⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hVWi, hinner]
  exact hVW_law.indepFun_of_covariance_eq_zero hcov

end GaussianClosure

/-! ### 2. Orthogonal projection and Gaussian conditional expectation -/

section GaussianCondExp

@[instance_reducible]
private def obsSigmaAlg {Ω T : Type*} (U : T → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ t, MeasurableSpace.comap (U t) inferInstance

/-- Every element of `closedAffineSpan U P` is almost everywhere strongly measurable with respect
to the `σ`-algebra generated by `U`. -/
theorem aestronglyMeasurable_of_mem_closedAffineSpan {Ω T : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : T → Ω → ℝ}
    (hmU : (⨆ t, MeasurableSpace.comap (U t) inferInstance) ≤ mΩ)
    (hU_mem : ∀ t, MemLp (U t) 2 P) {Z : Lp ℝ 2 P} (hZ : Z ∈ closedAffineSpan U P) :
    AEStronglyMeasurable[⨆ t, MeasurableSpace.comap (U t) inferInstance] (Z : Ω → ℝ) P := by
  change AEStronglyMeasurable[obsSigmaAlg U] (Z : Ω → ℝ) P
  have hmU' : obsSigmaAlg U ≤ mΩ := hmU
  have hle : closedAffineSpan U P ≤ lpMeas ℝ ℝ (obsSigmaAlg U) 2 P := by
    rw [closedAffineSpan_eq_span hU_mem]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_aestronglyMeasurable hmU')
    rintro x (rfl | ⟨t, rfl⟩)
    · rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
      exact ⟨fun _ ↦ (1 : ℝ), @stronglyMeasurable_const _ _ (obsSigmaAlg U) _ _,
        Lp.coeFn_const 2 P (1 : ℝ)⟩
    · rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
      have hUt : @Measurable Ω ℝ (obsSigmaAlg U) _ (U t) :=
        (@measurable_iff_comap_le _ _ (obsSigmaAlg U) _ _).mpr
          (le_iSup (fun t ↦ MeasurableSpace.comap (U t) inferInstance) t)
      exact hUt.stronglyMeasurable.aestronglyMeasurable.congr (hU_mem t).coeFn_toLp.symm
  exact mem_lpMeas_iff_aestronglyMeasurable.mp (hle hZ)

/-- If `(Y, U)` is jointly Gaussian, the residual `Y - starProjection (closedAffineSpan U P) Y`
(represented in `L²(P)`) is independent of the `σ`-algebra generated by `U`. -/
theorem indep_toLp_sub_starProjection_closedAffineSpan {Ω T : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 P) {U : T → Ω → ℝ}
    (hGP : IsGaussianProcess (fun k : Option T ↦ Option.elim k Y U) P)
    (hmU : (⨆ t, MeasurableSpace.comap (U t) inferInstance) ≤ mΩ) :
    Indep (⨆ t, MeasurableSpace.comap (U t) inferInstance)
      (MeasurableSpace.comap
        ((hY.toLp Y - (closedAffineSpan U P).starProjection (hY.toLp Y) : Lp ℝ 2 P) : Ω → ℝ)
        inferInstance) P := by
  classical
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  change Indep (obsSigmaAlg U) _ P
  have hmU' : obsSigmaAlg U ≤ mΩ := hmU
  let Yhat : Lp ℝ 2 P := (closedAffineSpan U P).starProjection (hY.toLp Y)
  let Z : Lp ℝ 2 P := hY.toLp Y - Yhat
  have hU_mem (t : T) : MemLp (U t) 2 P := (hGP.hasGaussianLaw_eval (some t)).memLp_two
  have hZ_meas : Measurable (Z : Ω → ℝ) := (Lp.stronglyMeasurable Z).measurable
  have hZ_mem_joint : Z ∈ closedAffineSpan (fun k : Option T ↦ Option.elim k Y U) P := by
    refine Submodule.sub_mem _ (toLp_mem_closedAffineSpan _ (t := none) hY) ?_
    have hsub : closedAffineSpan U P ≤
        closedAffineSpan (fun k : Option T ↦ Option.elim k Y U) P := by
      rw [closedAffineSpan_eq_span hU_mem, closedAffineSpan_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (isClosed_closedAffineSpan _ P)
      rintro x (rfl | ⟨t, rfl⟩)
      · exact const_mem_closedAffineSpan _ 1
      · exact toLp_mem_closedAffineSpan _ (t := some t) (hU_mem t)
    exact hsub (Submodule.starProjection_apply_mem _ _)
  have hGP_all : IsGaussianProcess
      (Sum.elim (fun k : Option T ↦ Option.elim k Y U) (fun _ : Unit ↦ (Z : Ω → ℝ))) P :=
    isGaussianProcess_of_mem_closedAffineSpan hGP fun _ ↦ hZ_mem_joint
  have hZ_int_zero : ∫ ω, (Z : Ω → ℝ) ω ∂P = 0 := by
    rw [integral_Lp_eq_inner_const_one Z]
    exact Submodule.starProjection_inner_eq_zero (hY.toLp Y) (Lp.const 2 P (1 : ℝ))
      (const_mem_closedAffineSpan U 1)
  have hZ_cov_zero (t : T) : cov[(Z : Ω → ℝ), U t; P] = 0 := by
    rw [covariance_eq_sub (Lp.memLp Z) (hU_mem t), hZ_int_zero, zero_mul, sub_zero]
    have h_inner : ∫ ω, ((Z : Ω → ℝ) * U t) ω ∂P = ⟪Z, (hU_mem t).toLp (U t)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hU_mem t).coeFn_toLp] with ω hUt
      rw [Pi.mul_apply, hUt, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h_inner]
    exact Submodule.starProjection_inner_eq_zero (hY.toLp Y) ((hU_mem t).toLp (U t))
      (toLp_mem_closedAffineSpan U (hU_mem t))
  have h_indep_fin (I : Finset T) : IndepFun (Z : Ω → ℝ) (fun ω ↦ I.restrict (U · ω)) P := by
    let idx : Unit ⊕ I → Option T ⊕ Unit :=
      Sum.elim (fun _ ↦ Sum.inr ()) (fun i ↦ Sum.inl (some i.1))
    have hGP_sub :
        IsGaussianProcess (Sum.elim (fun _ : Unit ↦ (Z : Ω → ℝ)) (fun i : I ↦ U i.1)) P :=
      (hGP_all.comp_right idx).congr fun k ↦ by cases k <;> rfl
    let K : Finset (Unit ⊕ I) := Finset.univ
    let e : (K → ℝ) ≃L[ℝ] ((Unit → ℝ) × (I → ℝ)) :=
      { toFun x := (fun u ↦ x ⟨Sum.inl u, Finset.mem_univ _⟩,
          fun i ↦ x ⟨Sum.inr i, Finset.mem_univ _⟩)
        invFun p k := Sum.elim p.1 p.2 k.1
        left_inv x := by ext ⟨k, _⟩; cases k <;> rfl
        right_inv _ := by ext <;> rfl
        map_add' _ _ := by ext <;> rfl
        map_smul' _ _ := by ext <;> rfl
        continuous_toFun := continuous_prodMk.mpr
          ⟨continuous_pi fun _ ↦ continuous_apply _, continuous_pi fun _ ↦ continuous_apply _⟩
        continuous_invFun := continuous_pi fun k ↦ by
          rcases k.1 with u | i
          · exact (continuous_apply u).comp continuous_fst
          · exact (continuous_apply i).comp continuous_snd }
    have hLaw :
        HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ (Z : Ω → ℝ) ω, fun i : I ↦ U i.1 ω)) P :=
      ((hGP_sub.hasGaussianLaw K).map_equiv e).congr (.of_forall fun _ ↦ by ext <;> rfl)
    exact (HasGaussianLaw.indepFun_of_covariance_eval hLaw fun _ i ↦ hZ_cov_zero i.1).comp
      (measurable_pi_apply ()) measurable_id
  let S₀ : Set (Set Ω) :=
    { A : Set Ω | ∃ (I : Finset T) (B : Set (I → ℝ)),
      MeasurableSet B ∧ A = (fun ω ↦ I.restrict (U · ω)) ⁻¹' B }
  have hpi : IsPiSystem S₀ := by
    rintro _ ⟨I₁, B₁, hB₁, rfl⟩ _ ⟨I₂, B₂, hB₂, rfl⟩ _
    let I : Finset T := I₁ ∪ I₂
    let π₁ : (I → ℝ) → (I₁ → ℝ) := fun x i ↦ x ⟨i.1, Finset.mem_union_left _ i.2⟩
    let π₂ : (I → ℝ) → (I₂ → ℝ) := fun x i ↦ x ⟨i.1, Finset.mem_union_right _ i.2⟩
    exact ⟨I, π₁ ⁻¹' B₁ ∩ π₂ ⁻¹' B₂,
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).inter
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂), rfl⟩
  have hgen : obsSigmaAlg U = MeasurableSpace.generateFrom S₀ := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun t s hs ↦ ?_
      rcases hs with ⟨E, hE, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{t}, (fun x : (({t} : Finset T) → ℝ) ↦ x ⟨t, by simp⟩) ⁻¹' E,
          (measurable_pi_apply (⟨t, by simp⟩ : ({t} : Finset T))) hE, rfl⟩
    · rintro _ ⟨I, B, hB, rfl⟩
      have h_meas_I : @Measurable Ω (I → ℝ) (obsSigmaAlg U) _ (fun ω ↦ I.restrict (U · ω)) :=
        (@measurable_pi_iff Ω I (fun _ ↦ ℝ) (obsSigmaAlg U) _).mpr fun i ↦
          (@measurable_iff_comap_le _ _ (obsSigmaAlg U) _ _).mpr
            (le_iSup (fun t ↦ MeasurableSpace.comap (U t) inferInstance) i.1)
      exact h_meas_I hB
  have hindSets : IndepSets S₀
      { s : Set Ω | MeasurableSet[MeasurableSpace.comap (Z : Ω → ℝ) inferInstance] s } P := by
    rintro _ _ ⟨I, B, hB, rfl⟩ ⟨D, hD, rfl⟩
    exact ae_of_all _ fun _ ↦ (h_indep_fin I).symm.measure_inter_preimage_eq_mul B D hB hD
  exact IndepSets.indep hmU' hZ_meas.comap_le hpi
    (@MeasurableSpace.isPiSystem_measurableSet Ω (.comap (Z : Ω → ℝ) inferInstance)) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω (.comap (Z : Ω → ℝ) inferInstance)).symm
    hindSets

/-- **Gaussian conditional expectation as `L²` orthogonal projection**:
when `(Y, U)` is jointly Gaussian and `Y ∈ L²(P)`, the conditional expectation of `Y` given the
`σ`-algebra `⨆ t, σ(U t)` equals almost surely the orthogonal projection
`(closedAffineSpan U P).starProjection (hY.toLp Y)` (`main.tex`, §2.1 Lemma 2). -/
theorem condExp_eq_orthogonalProjection_closedAffineSpan {Ω T : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 P) {U : T → Ω → ℝ}
    (hGP : IsGaussianProcess (fun k : Option T ↦ Option.elim k Y U) P)
    (hmU : (⨆ t, MeasurableSpace.comap (U t) inferInstance) ≤ mΩ) :
    P[Y | ⨆ t, MeasurableSpace.comap (U t) inferInstance] =ᵐ[P]
      ((closedAffineSpan U P).starProjection (hY.toLp Y) : Ω → ℝ) := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  change P[Y | obsSigmaAlg U] =ᵐ[P] _
  have hmU' : obsSigmaAlg U ≤ mΩ := hmU
  let Yhat : Lp ℝ 2 P := (closedAffineSpan U P).starProjection (hY.toLp Y)
  let Z : Lp ℝ 2 P := hY.toLp Y - Yhat
  have hU_mem (t : T) : MemLp (U t) 2 P := (hGP.hasGaussianLaw_eval (some t)).memLp_two
  have hYhat_meas : AEStronglyMeasurable[obsSigmaAlg U] (Yhat : Ω → ℝ) P :=
    aestronglyMeasurable_of_mem_closedAffineSpan hmU hU_mem (Submodule.starProjection_apply_mem _ _)
  have h_ind := indep_toLp_sub_starProjection_closedAffineSpan hY hGP hmU
  have hZ_int_zero : ∫ ω, (Z : Ω → ℝ) ω ∂P = 0 := by
    rw [integral_Lp_eq_inner_const_one Z]
    exact Submodule.starProjection_inner_eq_zero (hY.toLp Y) (Lp.const 2 P (1 : ℝ))
      (const_mem_closedAffineSpan U 1)
  have hZ_ae : (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ Y ω - (Yhat : Ω → ℝ) ω := by
    filter_upwards [Lp.coeFn_sub (hY.toLp Y) Yhat, hY.coeFn_toLp] with ω hsub hYω
    rw [hsub, Pi.sub_apply, hYω]
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hmU' (hY.integrable one_le_two)
    (fun s _ _ ↦ ((Lp.memLp Yhat).integrable one_le_two).integrableOn) ?_ hYhat_meas).symm
  intro s hs _
  have hind_s : IndepFun (s.indicator fun _ ↦ (1 : ℝ)) (Z : Ω → ℝ) P :=
    h_ind.indicator_indepFun (1 : ℝ) hs
  have hset_Z : ∫ ω in s, (Z : Ω → ℝ) ω ∂P = 0 := by
    rw [← integral_indicator (hmU' s hs)]
    have heq : s.indicator (Z : Ω → ℝ) = fun ω ↦ (s.indicator fun _ ↦ (1 : ℝ)) ω * (Z : Ω → ℝ) ω :=
      funext fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
    rw [heq, hind_s.integral_fun_mul_eq_mul_integral
      ((integrable_const (1 : ℝ)).indicator (hmU' s hs)).aestronglyMeasurable
      ((Lp.memLp Z).integrable one_le_two).aestronglyMeasurable, hZ_int_zero, mul_zero]
  have hset_diff : ∫ ω in s, (Z : Ω → ℝ) ω ∂P =
      (∫ ω in s, Y ω ∂P) - ∫ ω in s, (Yhat : Ω → ℝ) ω ∂P := by
    rw [setIntegral_congr_ae (hmU' s hs) (hZ_ae.mono fun ω hω _ ↦ hω),
      integral_sub (hY.integrable one_le_two).integrableOn
        ((Lp.memLp Yhat).integrable one_le_two).integrableOn]
  linarith

end GaussianCondExp

end Papers.arxiv_2407_06386
