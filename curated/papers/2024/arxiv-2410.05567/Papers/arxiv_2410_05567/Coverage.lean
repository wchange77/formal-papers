module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2410_05567.LinearRegression
public import Papers.arxiv_2410_05567.SubgaussianMatrix
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2410_05567.BerryEsseenTools
import Papers.arxiv_2410_05567.QuadraticAsymptotics
import Papers.arxiv_2410_05567.RegressionDecomposition
import Papers.arxiv_2410_05567.SelfNormalized
import Papers.arxiv_2410_05567.SpectralEventBounds
import Papers.arxiv_2410_05567.SubgaussianConcentration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Berry--Esseen Bound for OLS Inference Under Correlated Errors (Theorem 2.1)

Formalizes the main uniform Kolmogorov bound on the OLS $t$-statistic
$T_j = (\widehat{\beta}_j - \beta_j) / L_j$ (**Theorem 2.1**, `coverage_berryEsseen_bound`)
under `RegularityConditions` (`arXiv:2410.05567v1`, Section 2 and Supplementary Materials
Section B).

## Main declarations

- `coverage_berryEsseen_bound`: **Theorem 2.1**.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 676--686 (`\label{Thm: subG coverage prob}`, Theorem 2.1).
- Lines 2302--2480 (Proof of Theorem 2.1).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixCov {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

section Theorem21

private lemma abs_selfNormErrorVec_le_one {n : ℕ} (ε : Fin n → ℝ) (i : Fin n) :
    (|selfNormErrorVec ε i| ≤ 1) := by
  by_cases hε : ε = 0
  · subst hε; simp [selfNormErrorVec_def]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [← norm_selfNormErrorVec hε, EuclideanSpace.real_norm_sq_eq, sq_abs]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma min_kappa_sq_div_eq {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 ≤ α) :
    let κ := α * max (Real.sqrt d) α
    min (κ ^ 2 / (d : ℝ)) κ = α ^ 2 := by
  dsimp only
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases le_or_gt α (Real.sqrt d) with hle | hgt
  · rw [max_eq_left hle]
    have h1 : (α * Real.sqrt d) ^ 2 / (d : ℝ) = α ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    rw [h1]
    exact min_eq_left (by nlinarith [mul_nonneg hα0 (Real.sqrt_nonneg d)])
  · rw [max_eq_right hgt.le, show α * α = α ^ 2 by ring]
    have hsq : (d : ℝ) ≤ α ^ 2 := by
      simpa [Real.sq_sqrt hd_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg d) hgt.le 2
    have hge : α ^ 2 ≤ (α ^ 2) ^ 2 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; nlinarith [sq_nonneg α]
    exact min_eq_right hge

private lemma exp_neg_mul_c_le_inv_sqrt {n : ℕ} (hn_pos : (0 : ℝ) < n) (hlog : 0 ≤ Real.log n)
    {c c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hc_le : min c₁ c₂ ≤ c) :
    Real.exp (-c * ((2 * min c₁ c₂)⁻¹ * Real.log n)) ≤ (Real.sqrt n)⁻¹ := by
  have hexp_sqn : Real.exp (-((1 / 2 : ℝ) * Real.log n)) = (Real.sqrt n)⁻¹ := by
    rw [show -((1 / 2 : ℝ) * Real.log n) = Real.log n * (-(1 / 2 : ℝ)) by ring,
      ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  rw [← hexp_sqn]
  refine Real.exp_le_exp.mpr ?_
  have h2p : (0 : ℝ) < 2 * min c₁ c₂ := by positivity
  have h12 : (1 / 2 : ℝ) ≤ c * (2 * min c₁ c₂)⁻¹ := by
    rw [← mul_inv_cancel₀ h2p.ne']
    have : 0 ≤ (2 * min c₁ c₂)⁻¹ := (inv_pos.mpr h2p).le
    nlinarith
  nlinarith

private lemma coverage_delta_bound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn_n₀ : n₀ ≤ n) (j : Fin (d n)) :
    let c := selfNormTailConst K_w V_lo V_up
    let C_delta := 81 * (Real.sqrt 48 * K_z) ^ 3 * (15 * Real.sqrt 5 * c ^ (-(3 / 2 : ℝ)))
    let u := unitCovariateDir (SigmaX n) j
    let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
    let S := fun ω ↦ u ⬝ᵥ ((Z n ω)ᵀ *ᵥ selfNormErrorVec (ε ω))
    sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | S ω ≤ t} - stdNormalCdf t|) ≤
      C_delta * (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
        (Real.sqrt n)⁻¹ := by
  dsimp only
  have : NeZero (d n) := ⟨(h.d_pos n hn_n₀).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  set c := selfNormTailConst K_w V_lo V_up
  set C_delta := 81 * (Real.sqrt 48 * K_z) ^ 3 * (15 * Real.sqrt 5 * c ^ (-(3 / 2 : ℝ)))
  set u := unitCovariateDir (SigmaX n) j
  set ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
  set v := fun ω ↦ selfNormErrorVec (ε ω)
  set S := fun ω ↦ u ⬝ᵥ ((Z n ω)ᵀ *ᵥ v ω)
  have hKz := h.K_z_pos
  have hc_pos : 0 < c := selfNormTailConst_pos h.K_w_pos h.V_lo_pos h.V_up_pos
  have hlam_pos : 0 < (h.V_posDef n hn_n₀).isHermitian.minEigenvalue :=
    (h.V_posDef n hn_n₀).minEigenvalue_pos
  let vFun : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun w₀ ↦ selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀))
  let errFun : (Fin n → ℝ) → ℝ :=
    fun w₀ ↦ if σ n • (CFC.sqrt (V n) *ᵥ w₀) = 0 then 1 else
      81 * (Real.sqrt 48 * K_z) ^ 3 * ∑ i : Fin n, |vFun w₀ i| ^ 3
  have hvFun_meas : Measurable vFun := by
    refine Measurable.of_eval fun i ↦ ?_
    have hS_m : Measurable (fun w₀ : Fin n → ℝ ↦ σ n • (CFC.sqrt (V n) *ᵥ w₀)) := by
      refine Measurable.of_eval fun k ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (measurable_pi_apply l))
    simp only [vFun, selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact (((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hS_m).mul
      ((measurable_pi_apply i).comp hS_m)
  have herr_meas : Measurable errFun := by
    refine Measurable.ite ?_ measurable_const (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hvFun_meas)).pow_const 3))
    have hS_m : Measurable (fun w₀ : Fin n → ℝ ↦ σ n • (CFC.sqrt (V n) *ᵥ w₀)) := by
      refine Measurable.of_eval fun k ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (measurable_pi_apply l))
    exact hS_m (measurableSet_singleton 0)
  have herr_bd (w₀ : Fin n → ℝ) : errFun w₀ ≤ 1 + 81 * (Real.sqrt 48 * K_z) ^ 3 * (n : ℝ) := by
    dsimp only [errFun]
    split_ifs
    · linarith [show 0 ≤ 81 * (Real.sqrt 48 * K_z) ^ 3 * (n : ℝ) by positivity]
    · refine le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        ∑ i : Fin n, |vFun w₀ i| ^ 3
            ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦
                pow_le_one₀ (abs_nonneg _) (abs_selfNormErrorVec_le_one _ i)
        _ = n := by simp
  have herr_int : Integrable (fun ω' ↦ errFun (w n ω')) (P n) :=
    Integrable.of_bound (herr_meas.comp (h.w_meas n hn_n₀)).aestronglyMeasurable
      (1 + 81 * (Real.sqrt 48 * K_z) ^ 3 * (n : ℝ)) (ae_of_all _ fun ω' ↦ by
        rw [Real.norm_of_nonneg]
        · exact herr_bd (w n ω')
        · dsimp only [errFun]; split_ifs <;> positivity)
  have hpt (t : ℝ) : |(P n).real {ω | S ω ≤ t} - stdNormalCdf t| ≤
      ∫ ω', errFun (w n ω') ∂(P n) := by
    let E_t : Set (Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ)) :=
      {p | u ⬝ᵥ (p.1ᵀ *ᵥ vFun p.2) ≤ t}
    have hE_t : MeasurableSet E_t := by
      have hm : Measurable (fun p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) ↦
          u ⬝ᵥ (p.1ᵀ *ᵥ vFun p.2)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        refine Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_fst.eval_matrix).mul
              ((measurable_pi_apply i).comp (hvFun_meas.comp measurable_snd)))
      exact hm measurableSet_Iic
    have hfub := prob_indep_fubini_eq_integral (h.Z_meas n hn_n₀) (h.w_meas n hn_n₀)
      (h.indep_Z_w n hn_n₀) hE_t
    have hfub_eq : (P n).real {ω | S ω ≤ t} =
        ∫ ω', (P n).real {ω | u ⬝ᵥ ((Z n ω)ᵀ *ᵥ vFun (w n ω')) ≤ t} ∂(P n) := hfub.1
    let g_t : Ω n → ℝ := fun ω' ↦
      (P n).real {ω | u ⬝ᵥ ((Z n ω)ᵀ *ᵥ vFun (w n ω')) ≤ t} - stdNormalCdf t
    have hdiff_eq : (P n).real {ω | S ω ≤ t} - stdNormalCdf t = ∫ ω', g_t ω' ∂(P n) := by
      have hint_p : Integrable (fun ω' ↦ (P n).real {ω | u ⬝ᵥ ((Z n ω)ᵀ *ᵥ vFun (w n ω')) ≤ t})
          (P n) :=
        Integrable.of_bound (hfub.2.comp (h.w_meas n hn_n₀)).aestronglyMeasurable 1
          (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
              (by rw [probReal_univ]))
      rw [hfub_eq, show stdNormalCdf t = ∫ _ω' : Ω n, stdNormalCdf t ∂(P n) by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul],
        ← integral_sub hint_p (integrable_const _)]
    rw [hdiff_eq]
    refine (norm_integral_le_integral_norm g_t).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) herr_int (ae_of_all _ fun ω' ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs]
    by_cases h0 : σ n • (CFC.sqrt (V n) *ᵥ w n ω') = 0
    · dsimp only [errFun]; simp only [h0, ↓reduceIte]
      have h01_a : 0 ≤ (P n).real {ω | u ⬝ᵥ ((Z n ω)ᵀ *ᵥ vFun (w n ω')) ≤ t} ∧
          (P n).real {ω | u ⬝ᵥ ((Z n ω)ᵀ *ᵥ vFun (w n ω')) ≤ t} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
          (by rw [probReal_univ])⟩
      have h01_b : 0 ≤ stdNormalCdf t ∧ stdNormalCdf t ≤ 1 :=
        ⟨by rw [stdNormalCdf_def]; exact cdf_nonneg _ _,
          by rw [stdNormalCdf_def]; exact cdf_le_one _ _⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · dsimp only [errFun]; simp only [h0, ↓reduceIte]
      have hbe := deltaBerryEsseenBound_of_vec h.K_z_pos (h.Z_meas n hn_n₀) (h.Z_indep n hn_n₀)
        (h.Z_mean n hn_n₀) (h.Z_var n hn_n₀) (h.Z_psi2 n hn_n₀)
        (norm_unitCovariateDir (h.SigmaX_posDef n hn_n₀) j) (norm_selfNormErrorVec h0)
      refine (le_csSup ?_ (Set.mem_range_self t)).trans hbe
      refine ⟨2, by
        rintro _ ⟨s, rfl⟩
        refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
        · rw [abs_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
            (by rw [probReal_univ])
        · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _⟩
  have herr_int_le : ∫ ω', errFun (w n ω') ∂(P n) ≤
      C_delta * (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
        (Real.sqrt n)⁻¹ := by
    have hae0 : ∀ᵐ ω' ∂(P n), σ n • (CFC.sqrt (V n) *ᵥ w n ω') ≠ 0 := by
      rw [ae_iff]; simpa only [ne_eq, not_not] using h.ae_eps_ne_zero hn_n₀
    have heq_ae : (fun ω' ↦ errFun (w n ω')) =ᵐ[P n]
        fun ω' ↦ 81 * (Real.sqrt 48 * K_z) ^ 3 * ∑ i : Fin n, |v ω' i| ^ 3 :=
      hae0.mono fun ω' hω' ↦ by
        dsimp only [errFun]
        split_ifs with h0
        · exact absurd h0 hω'
        · rfl
    rw [integral_congr_ae heq_ae, integral_const_mul]
    have hcube_int i : Integrable (fun ω' ↦ |v ω' i| ^ 3) (P n) :=
      Integrable.of_bound
        ((continuous_abs.measurable.comp
          ((measurable_pi_apply i).comp (hvFun_meas.comp (h.w_meas n hn_n₀)))).pow_const
          3).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_one₀ (abs_nonneg _) (abs_selfNormErrorVec_le_one _ i))
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcube_int i]
    have hA1 := integral_sum_abs_cube_selfNormErrorVec_le (h.V_posDef n hn_n₀)
      (h.V_trace n hn_n₀) (h.w_meas n hn_n₀) (h.w_indep n hn_n₀) (h.w_mean n hn_n₀)
      (h.w_var n hn_n₀) h.K_w_pos (h.w_psi2 n hn_n₀) (h.σ_pos n hn_n₀).ne' h.V_lo_pos h.V_up_pos
      (fun i ↦ h.diag_V_le hn_n₀ i) (h.ae_eps_ne_zero hn_n₀)
    dsimp only at hA1
    have hmul_rpow : (c * (h.V_posDef n hn_n₀).isHermitian.minEigenvalue) ^ (-(3 / 2 : ℝ)) =
        c ^ (-(3 / 2 : ℝ)) *
          (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) :=
      Real.mul_rpow hc_pos.le hlam_pos.le
    rw [hmul_rpow] at hA1
    calc
      81 * (Real.sqrt 48 * K_z) ^ 3 * ∑ i : Fin n, ∫ ω', |v ω' i| ^ 3 ∂(P n)
          ≤ 81 * (Real.sqrt 48 * K_z) ^ 3 *
              (15 * Real.sqrt 5 * (c ^ (-(3 / 2 : ℝ)) *
                (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ))) *
                (Real.sqrt n)⁻¹) :=
            mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = C_delta * (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
            (Real.sqrt n)⁻¹ := by
            dsimp only [C_delta]; ring
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact (hpt t).trans herr_int_le)

private lemma coverage_eta_ineq {n d : ℕ} (hn_pos : (0 : ℝ) < n) (hlog_ge : 1 ≤ Real.log n)
    {C_tilde c₃ : ℝ} (hCt_pos : 0 < C_tilde) (hc₃_pos : 0 < c₃)
    (hL_ge : (3 / 4 : ℝ) * Real.sqrt n ≤
      Real.sqrt n - C_tilde * Real.sqrt d - Real.sqrt (c₃ * Real.log n))
    (hdk_le : ((d : ℝ) + Real.sqrt (c₃ * Real.log n) *
      max (Real.sqrt d) (Real.sqrt (c₃ * Real.log n))) / (n : ℝ) ≤ 1 / 16) :
    let α := Real.sqrt (c₃ * Real.log n)
    let κ := α * max (Real.sqrt d) α
    let δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
    let L := Real.sqrt n - C_tilde * Real.sqrt d - α
    let r := ((d : ℝ) + κ) / L ^ 2
    let C₂ := 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) + (8 / 3 : ℝ) * max 1 c₃ + 1
    (6 * δ_low + 3 * r + (d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) <
      C₂ * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
  dsimp only
  set α := Real.sqrt (c₃ * Real.log n)
  set κ := α * max (Real.sqrt d) α
  set δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
  set L := Real.sqrt n - C_tilde * Real.sqrt d - α
  set r := ((d : ℝ) + κ) / L ^ 2
  set C₂ := 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) + (8 / 3 : ℝ) * max 1 c₃ + 1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hmax_ge_one : 1 ≤ max (d : ℝ) (Real.log n) := le_max_of_le_right hlog_ge
  have hmd : (d : ℝ) ≤ max (d : ℝ) (Real.log n) := le_max_left _ _
  have hml : Real.log n ≤ max (d : ℝ) (Real.log n) := le_max_right _ _
  have h_sqrt_le : Real.sqrt d ≤ Real.sqrt (max (d : ℝ) (Real.log n)) := Real.sqrt_le_sqrt hmd
  have hα_le : α ≤ Real.sqrt c₃ * Real.sqrt (max (d : ℝ) (Real.log n)) := by
    dsimp only [α]
    rw [Real.sqrt_mul hc₃_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hml) (Real.sqrt_nonneg _)
  have h_num_le : C_tilde * Real.sqrt d + α ≤
      (C_tilde + Real.sqrt c₃) * Real.sqrt (max (d : ℝ) (Real.log n)) := by
    calc
      C_tilde * Real.sqrt d + α
          ≤ C_tilde * Real.sqrt (max (d : ℝ) (Real.log n)) +
              Real.sqrt c₃ * Real.sqrt (max (d : ℝ) (Real.log n)) :=
            add_le_add (mul_le_mul_of_nonneg_left h_sqrt_le hCt_pos.le) hα_le
      _ = (C_tilde + Real.sqrt c₃) * Real.sqrt (max (d : ℝ) (Real.log n)) := by ring
  have h_kap_le : (d : ℝ) + κ ≤ 2 * max 1 c₃ * max (d : ℝ) (Real.log n) := by
    dsimp only [κ]
    have h_sq_κ : α * max (Real.sqrt d) α ≤ max (Real.sqrt d) α ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hle_b : max (Real.sqrt d) α ≤
        Real.sqrt (max 1 c₃) * Real.sqrt (max (d : ℝ) (Real.log n)) :=
      max_le ((Real.sqrt_le_sqrt hmd).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
        (Real.one_le_sqrt.2 (le_max_left _ _))))
        ((Real.sqrt_mul hc₃_pos.le (Real.log n)).trans_le (mul_le_mul
          (Real.sqrt_le_sqrt (le_max_right 1 c₃)) (Real.sqrt_le_sqrt hml)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsq_m : max (Real.sqrt d) α ^ 2 ≤ max 1 c₃ * max (d : ℝ) (Real.log n) := by
      refine (pow_le_pow_left₀ (by positivity) hle_b 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    calc
      (d : ℝ) + κ ≤ max (d : ℝ) (Real.log n) + max 1 c₃ * max (d : ℝ) (Real.log n) :=
        add_le_add hmd (h_sq_κ.trans hsq_m)
      _ ≤ 2 * max 1 c₃ * max (d : ℝ) (Real.log n) := by
        have := le_max_left 1 c₃
        nlinarith [le_trans zero_le_one hmax_ge_one]
  have hdk_sqrt_le : Real.sqrt ((d : ℝ) + κ) ≤
      Real.sqrt (2 * max 1 c₃) * Real.sqrt (max (d : ℝ) (Real.log n)) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h_kap_le
  have hdk_sqrt_n : Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt n / 4 := by
    have h1 : ((d : ℝ) + κ) ≤ (n : ℝ) / 16 := ((div_le_iff₀ hn_pos).1 hdk_le).trans_eq (by ring)
    calc
      Real.sqrt ((d : ℝ) + κ) ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt n / 4 := by
          rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hsqrt_div_n : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
    field_simp [hsn_pos.ne', hn_pos.ne']; exact Real.sq_sqrt hn_pos.le
  have h6δ : 6 * δ_low * Real.sqrt ((d : ℝ) + κ) ≤
      6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) *
        max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    calc
      6 * δ_low * Real.sqrt ((d : ℝ) + κ)
          = 6 * ((C_tilde * Real.sqrt d + α) * (Real.sqrt n)⁻¹) *
              Real.sqrt ((d : ℝ) + κ) := by rfl
      _ ≤ 6 * ((C_tilde + Real.sqrt c₃) * Real.sqrt (max (d : ℝ) (Real.log n)) *
            (Real.sqrt n)⁻¹) *
            (Real.sqrt (2 * max 1 c₃) * Real.sqrt (max (d : ℝ) (Real.log n))) := by gcongr
      _ = 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) *
            (Real.sqrt (max (d : ℝ) (Real.log n)) ^ 2) * (Real.sqrt n)⁻¹ := by ring
      _ = 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) *
            max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have h3r : 3 * r * Real.sqrt ((d : ℝ) + κ) ≤
      (8 / 3 : ℝ) * max 1 c₃ * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    have hL2 : (9 / 16 : ℝ) * (n : ℝ) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL_ge 2
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at this; linarith
    have hr_le : r ≤ 32 / 9 * max 1 c₃ * max (d : ℝ) (Real.log n) / (n : ℝ) := by
      calc
        r = ((d : ℝ) + κ) / L ^ 2 := rfl
        _ ≤ (2 * max 1 c₃ * max (d : ℝ) (Real.log n)) / ((9 / 16 : ℝ) * (n : ℝ)) :=
            div_le_div₀ (by positivity) h_kap_le (by positivity) hL2
        _ = 32 / 9 * max 1 c₃ * max (d : ℝ) (Real.log n) / (n : ℝ) := by ring
    calc
      3 * r * Real.sqrt ((d : ℝ) + κ)
          ≤ 3 * (32 / 9 * max 1 c₃ * max (d : ℝ) (Real.log n) / (n : ℝ)) *
              (Real.sqrt n / 4) := by gcongr
      _ = (8 / 3 : ℝ) * max 1 c₃ * max (d : ℝ) (Real.log n) * ((Real.sqrt n) / (n : ℝ)) := by ring
      _ = (8 / 3 : ℝ) * max 1 c₃ * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
          rw [hsqrt_div_n]
  have hdn_term : ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) ≤
      (1 / 4 : ℝ) * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    calc
      ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ)
          ≤ (max (d : ℝ) (Real.log n) / n) * (Real.sqrt n / 4) := by gcongr
      _ = (1 / 4 : ℝ) * max (d : ℝ) (Real.log n) * (Real.sqrt n / (n : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by rw [hsqrt_div_n]
  have hgap : 0 < (3 / 4 : ℝ) * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by positivity
  calc
    (6 * δ_low + 3 * r + (d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ)
        = 6 * δ_low * Real.sqrt ((d : ℝ) + κ) + 3 * r * Real.sqrt ((d : ℝ) + κ) +
            ((d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ) := by ring
    _ ≤ (6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) +
            (8 / 3 : ℝ) * max 1 c₃ + 1 / 4) * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
          have hsum := add_le_add (add_le_add h6δ h3r) hdn_term
          linarith
    _ < C₂ * max (d : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by dsimp only [C₂]; linarith

private lemma coverage_goodZ_event_bound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} (hn_n₀ : n₀ ≤ n) (hn3 : 3 ≤ n) (j : Fin (d n)) (β : Fin (d n) → ℝ)
    (hδ_low : (matSingValConst K_z * Real.sqrt (d n) +
      Real.sqrt ((2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z))⁻¹ * Real.log n)) /
      Real.sqrt n ≤ 1 / 4)
    (hdk_le : ((d n : ℝ) + Real.sqrt ((2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z))⁻¹ *
      Real.log n) * max (Real.sqrt (d n))
        (Real.sqrt ((2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z))⁻¹ * Real.log n))) /
      (n : ℝ) ≤ 1 / 16)
    (hdn : (d n : ℝ) / (n : ℝ) ≤ 1 / 4) :
    let c₁ := matSingValExpConst K_z
    let c₂ := vtZZtvExpConst K_z
    let c₃ := (2 * min c₁ c₂)⁻¹
    let C_tilde := matSingValConst K_z
    let C₂ := 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) + (8 / 3 : ℝ) * max 1 c₃ + 1
    let η := C₂ * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹
    let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
    let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
    let y := fun ω ↦ X ω *ᵥ β + ε ω
    let u := unitCovariateDir (SigmaX n) j
    let v := fun ω ↦ selfNormErrorVec (ε ω)
    (P n).real {ω | η ≤ |olsTStat (X ω) (y ω) β j - u ⬝ᵥ ((Z n ω)ᵀ *ᵥ v ω)|} ≤
      5 * (Real.sqrt n)⁻¹ := by
  dsimp only
  have : NeZero (d n) := ⟨(h.d_pos n hn_n₀).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  set c₁ := matSingValExpConst K_z
  set c₂ := vtZZtvExpConst K_z
  set c₃ := (2 * min c₁ c₂)⁻¹
  set C_tilde := matSingValConst K_z
  set C₂ := 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) + (8 / 3 : ℝ) * max 1 c₃ + 1
  set η := C₂ * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹
  set X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
  set ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
  set y := fun ω ↦ X ω *ᵥ β + ε ω
  set u := unitCovariateDir (SigmaX n) j
  set v := fun ω ↦ selfNormErrorVec (ε ω)
  set T := fun ω ↦ olsTStat (X ω) (y ω) β j
  set S := fun ω ↦ u ⬝ᵥ ((Z n ω)ᵀ *ᵥ v ω)
  have hc₁_pos : 0 < c₁ := matSingValExpConst_pos K_z
  have hc₂_pos : 0 < c₂ := vtZZtvExpConst_pos K_z
  have hc₃_pos : 0 < c₃ := inv_pos.mpr (mul_pos two_pos (lt_min hc₁_pos hc₂_pos))
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hd_lt := h.d_lt hn_n₀
  have hlog_ge : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hexp_le : Real.exp 1 ≤ n := le_trans (by linarith [Real.exp_one_lt_d9]) h3
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).2 hexp_le
  set α := Real.sqrt (c₃ * Real.log n)
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hL_pos : 0 < Real.sqrt n - C_tilde * Real.sqrt (d n) - α := by
    have := (div_le_iff₀ hsn_pos).1 hδ_low; linarith
  have hL_ge : (3 / 4 : ℝ) * Real.sqrt n ≤ Real.sqrt n - C_tilde * Real.sqrt (d n) - α := by
    have := (div_le_iff₀ hsn_pos).1 hδ_low; linarith
  set κ := α * max (Real.sqrt (d n)) α
  have hκ0 : 0 ≤ κ := mul_nonneg hα0 (le_max_of_le_right hα0)
  have hr : ((d n : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt (d n) - α) ^ 2 ≤ 1 / 4 := by
    have hL2 : (9 / 16 : ℝ) * (n : ℝ) ≤ (Real.sqrt n - C_tilde * Real.sqrt (d n) - α) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hL_ge 2
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq; linarith
    have h_quot : ((d n : ℝ) + κ) / ((9 / 16 : ℝ) * (n : ℝ)) ≤ 1 / 4 := by
      rw [mul_comm (9 / 16 : ℝ) (n : ℝ), ← div_div]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 9 / 16)).2 (by linarith)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hL2).trans h_quot
  set δ_low := (C_tilde * Real.sqrt (d n) + α) / Real.sqrt n
  set L := Real.sqrt n - C_tilde * Real.sqrt (d n) - α
  set U := Real.sqrt n + C_tilde * Real.sqrt (d n) + α
  set r := ((d n : ℝ) + κ) / L ^ 2
  have hη_ge : (6 * δ_low + 3 * r + (d n : ℝ) / n) * Real.sqrt ((d n : ℝ) + κ) < η :=
    coverage_eta_ineq hn_pos hlog_ge hCt_pos hc₃_pos hL_ge hdk_le
  let E₁ := {ω : Ω n | ε ω = 0}
  let E₂ := {ω : Ω n | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z n ω))}
  let E₃ := {ω : Ω n | (isHermitian_inv_gramMatrix (Z n ω)).minEigenvalue < U ^ (-2 : ℝ)}
  let E₄ := {ω : Ω n | L ^ (-2 : ℝ) < (isHermitian_inv_gramMatrix (Z n ω)).maxEigenvalue}
  let E₅ := {ω : Ω n | (d n : ℝ) + κ < v ω ⬝ᵥ ((Z n ω * (Z n ω)ᵀ) *ᵥ v ω)}
  have hsub : {ω | η ≤ |T ω - S ω|} ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := by
    intro ω hω
    by_contra hnot
    simp only [E₁, E₂, E₃, E₄, E₅, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      not_not] at hω hnot
    rcases hnot with ⟨hε_nz, hZ_unit, hmin_eig, hmax_eig, hvtZZtv⟩
    have hgb := goodZ_approx_bounds hd_lt (h.SigmaX_posDef n hn_n₀) hZ_unit hε_nz j
      hCt_pos.le hα0 hκ0 hL_pos hδ_low hr hdn hmin_eig hmax_eig hvtZZtv
    dsimp only at hgb
    have hres_nz : v ω ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v ω) ≠ 0 := by
      have := hgb.1; linarith
    have hT_eq := olsTStat_eq_decomp hd_lt (h.SigmaX_posDef n hn_n₀) hZ_unit hε_nz hres_nz β j
    dsimp only at hT_eq
    have hTS_le :
        |T ω - S ω| ≤ (6 * δ_low + 3 * r + (d n : ℝ) / n) * Real.sqrt ((d n : ℝ) + κ) := by
      rw [show T ω = u ⬝ᵥ ((ProbabilityTheory.gramMatrix (Z n ω))⁻¹ *ᵥ ((Z n ω)ᵀ *ᵥ v ω)) *
          (Real.sqrt ((n : ℝ) - d n) /
            Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix (Z n ω))⁻¹ *ᵥ u))) /
          Real.sqrt (v ω ⬝ᵥ ((1 - colProjMatrix (Z n ω)) *ᵥ v ω)) from hT_eq]
      exact hgb.2.2.2.2
    linarith
  have hm₁ : (P n).real E₁ = 0 := by rw [Measure.real, h.ae_eps_ne_zero hn_n₀]; simp
  have hm₂ : (P n).real E₂ = 0 := by rw [Measure.real, h.gramZ_nonsing_ae n hn_n₀]; simp
  have hα_lt : α < Real.sqrt n - C_tilde * Real.sqrt (d n) := by linarith
  have hm₃ : (P n).real E₃ ≤ 2 * Real.exp (-c₁ * α ^ 2) :=
    h.prob_minEigenvalue_inv_gramMatrix_lt hn_n₀ hα0
  have hm₄ : (P n).real E₄ ≤ 2 * Real.exp (-c₁ * α ^ 2) :=
    h.prob_maxEigenvalue_inv_gramMatrix_gt hn_n₀ hα0 hα_lt
  have hv_meas : Measurable v := by
    refine Measurable.of_eval fun i ↦ ?_
    have hS_m : Measurable (fun ω : Ω n ↦ ε ω) := by
      refine Measurable.of_eval fun k ↦ ?_
      simp only [ε, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp (h.w_meas n hn_n₀)))
    simp only [v, selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact (((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hS_m).mul
      ((measurable_pi_apply i).comp hS_m)
  have hae_norm : ∀ᵐ ω ∂(P n), ‖WithLp.toLp 2 (v ω)‖ = 1 := by
    have hae0 : ∀ᵐ ω ∂(P n), ε ω ≠ 0 := by
      rw [ae_iff]; dsimp only [ε]; simpa only [ne_eq, not_not] using h.ae_eps_ne_zero hn_n₀
    exact hae0.mono fun ω hω ↦ norm_selfNormErrorVec hω
  have hZv : IndepFun (Z n) v (P n) := by
    have hS_m : Measurable (fun w₀ : Fin n → ℝ ↦
        selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀))) := by
      refine Measurable.of_eval fun i ↦ ?_
      have hSw : Measurable (fun w₀ : Fin n → ℝ ↦ σ n • (CFC.sqrt (V n) *ᵥ w₀)) := by
        refine Measurable.of_eval fun k ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul (measurable_pi_apply l))
      simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
      exact (((continuous_norm.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hSw).mul
        ((measurable_pi_apply i).comp hSw)
    exact (h.indep_Z_w n hn_n₀).comp measurable_id hS_m
  have hm₅ : (P n).real E₅ ≤ Real.exp (-c₂ * min (κ ^ 2 / (d n : ℝ)) κ) :=
    h.prob_quadForm_Z_mul_transpose_gt hn_n₀ hv_meas.aemeasurable hae_norm hZv hκ0
  have hmin_κ : min (κ ^ 2 / (d n : ℝ)) κ = α ^ 2 := min_kappa_sq_div_eq (h.d_pos n hn_n₀) hα0
  have hα_sq : α ^ 2 = c₃ * Real.log n := Real.sq_sqrt (by positivity)
  have hexp₁ : Real.exp (-c₁ * α ^ 2) ≤ (Real.sqrt n)⁻¹ := by
    rw [hα_sq]
    exact exp_neg_mul_c_le_inv_sqrt hn_pos (by linarith) hc₁_pos hc₂_pos (min_le_left _ _)
  have hexp₂ : Real.exp (-c₂ * min (κ ^ 2 / (d n : ℝ)) κ) ≤ (Real.sqrt n)⁻¹ := by
    rw [hmin_κ, hα_sq]
    exact exp_neg_mul_c_le_inv_sqrt hn_pos (by linarith) hc₁_pos hc₂_pos (min_le_right _ _)
  have hm_u4 := measureReal_union_le E₄ E₅ (μ := P n)
  have hm_u3 := measureReal_union_le E₃ (E₄ ∪ E₅) (μ := P n)
  have hm_u2 := measureReal_union_le E₂ (E₃ ∪ (E₄ ∪ E₅)) (μ := P n)
  have hm_u1 := measureReal_union_le E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) (μ := P n)
  have hm_tot := (measureReal_mono hsub (measure_ne_top (P n) _)).trans hm_u1
  linarith

/-- **Theorem 2.1** (`\label{Thm: subG coverage prob}`, `arXiv:2410.05567v1` lines 676--686):
under Assumption 1 (`RegularityConditions`), there exist constants $C > 0$ (depending only on
$K_w, K_z, V_{\mathrm{lo}}, V_{\mathrm{up}}$) and $N \ge n_0$ such that for every $n \ge N$,
every coordinate $j \in \{0, \dots, d_n - 1\}$, and every regression vector
$\beta \in \mathbb{R}^{d_n}$,
$$
\sup_{t \in \mathbb{R}} \big| \mathbb{P}(T_{n,j} \le t) - \Phi(t) \big|
\le C \, \lambda_{\min}^{-3/2}(V_n) \, \max(d_n, \log n) \, n^{-1/2}.
$$ -/
theorem coverage_berryEsseen_bound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) :
    ∃ C > 0, ∃ N : ℕ, ∃ hN : n₀ ≤ N, ∀ (n : ℕ) [NeZero n] (hn : N ≤ n)
        (j : Fin (d n)) (β : Fin (d n) → ℝ),
      let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
      let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
      let y := fun ω ↦ X ω *ᵥ β + ε ω
      sSup (Set.range fun t : ℝ ↦
          |(P n).real {ω | olsTStat (X ω) (y ω) β j ≤ t} - stdNormalCdf t|) ≤
        C * (h.V_posDef n (hN.trans hn)).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
  let c := selfNormTailConst K_w V_lo V_up
  let c₁ := matSingValExpConst K_z
  let c₂ := vtZZtvExpConst K_z
  let c₃ := (2 * min c₁ c₂)⁻¹
  let C_tilde := matSingValConst K_z
  have hKz := h.K_z_pos
  have hc_pos : 0 < c := selfNormTailConst_pos h.K_w_pos h.V_lo_pos h.V_up_pos
  have hc₁_pos : 0 < c₁ := matSingValExpConst_pos K_z
  have hc₂_pos : 0 < c₂ := vtZZtvExpConst_pos K_z
  have hc₃_pos : 0 < c₃ := inv_pos.mpr (mul_pos two_pos (lt_min hc₁_pos hc₂_pos))
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  let C₂ : ℝ := 6 * (C_tilde + Real.sqrt c₃) * Real.sqrt (2 * max 1 c₃) +
    (8 / 3 : ℝ) * max 1 c₃ + 1
  let C_delta : ℝ := 81 * (Real.sqrt 48 * K_z) ^ 3 * (15 * Real.sqrt 5 * c ^ (-(3 / 2 : ℝ)))
  let C : ℝ := 5 + C_delta + C₂ / Real.sqrt (2 * π)
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  have hCdelta_pos : 0 < C_delta := by dsimp only [C_delta]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have ht_d : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt n) atTop (𝓝 0) := h.d_o_sqrt
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr
      (f₂ := fun x : ℝ ↦ Real.log x / x) fun x ↦ by simp).comp tendsto_natCast_atTop_atTop
  have ht_sum : Tendsto (fun n : ℕ ↦
      C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n) +
        Real.sqrt (c₃ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht_d))
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (c₃ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht_log)
    simpa using h1.add h2
  have ht_dn : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hm : Tendsto (fun n : ℕ ↦ (d n : ℝ) / Real.sqrt n * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa using ht_d.mul h_inv
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hn_pos.le, ← div_eq_mul_inv]
  have ht_dk : Tendsto (fun n : ℕ ↦
      ((d n : ℝ) / (n : ℝ) + Real.sqrt (c₃ * (Real.log n / (n : ℝ))) *
        max (Real.sqrt ((d n : ℝ) / (n : ℝ))) (Real.sqrt (c₃ * (Real.log n / (n : ℝ))))))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((d n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht_dn
    have hlg : Tendsto (fun n : ℕ ↦ Real.sqrt (c₃ * (Real.log n / (n : ℝ)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul ht_log)
    simpa [max_self] using ht_dn.add (hlg.mul (hsq.max hlg))
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (ht_sum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.1 (ht_dk.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  obtain ⟨N₄, hN₄⟩ :=
    eventually_atTop.1 (ht_dn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let N := max (max n₀ 3) (max N₁ (max N₃ N₄))
  refine ⟨C, hC_pos, N, le_trans (le_max_left n₀ 3) (le_max_left _ _), fun n _ hn j β ↦ ?_⟩
  have hn_n₀ : n₀ ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have : NeZero (d n) := ⟨(h.d_pos n hn_n₀).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hexp_le : Real.exp 1 ≤ n := le_trans (by linarith [Real.exp_one_lt_d9]) h3
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).2 hexp_le
  have hmax_ge_one : 1 ≤ max (d n : ℝ) (Real.log n) := le_max_of_le_right hlog_ge
  have hlam_pos : 0 < (h.V_posDef n hn_n₀).isHermitian.minEigenvalue :=
    (h.V_posDef n hn_n₀).minEigenvalue_pos
  have hlam_le_one : (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ≤ 1 :=
    h.minEigenvalue_V_le_one hn_n₀
  have hlam_rpow_ge_one : 1 ≤ (h.V_posDef n hn_n₀).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.one_rpow (-(3 / 2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos hlam_pos hlam_le_one (by norm_num)
  let α := Real.sqrt (c₃ * Real.log n)
  have h1_step := hN₁ n (by omega)
  have hδ_low : (C_tilde * Real.sqrt (d n) + α) / Real.sqrt n ≤ 1 / 4 := by
    have hrew : (C_tilde * Real.sqrt (d n) + α) / Real.sqrt n =
        C_tilde * Real.sqrt ((d n : ℝ) / n) + Real.sqrt (c₃ * (Real.log n / (n : ℝ))) := by
      rw [add_div, mul_div_assoc, ← Real.sqrt_div (Nat.cast_nonneg (d n)) n,
        show α = Real.sqrt (c₃ * Real.log n) from rfl,
        ← Real.sqrt_div (mul_nonneg hc₃_pos.le (by linarith)) n, mul_div_assoc]
    have hdn_le : (d n : ℝ) / n ≤ (d n : ℝ) / Real.sqrt n := by
      have : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith⟩
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsn_pos this
    calc
      (C_tilde * Real.sqrt (d n) + α) / Real.sqrt n
          = C_tilde * Real.sqrt ((d n : ℝ) / n) + Real.sqrt (c₃ * (Real.log n / (n : ℝ))) := hrew
      _ ≤ C_tilde * Real.sqrt ((d n : ℝ) / Real.sqrt n) +
            Real.sqrt (c₃ * (Real.log n / (n : ℝ))) := by gcongr
      _ ≤ 1 / 4 := h1_step.le
  have hdk_le : ((d n : ℝ) + α * max (Real.sqrt (d n)) α) / (n : ℝ) ≤ 1 / 16 := by
    have h3_step := hN₃ n (by omega)
    have hrew : ((d n : ℝ) + α * max (Real.sqrt (d n)) α) / (n : ℝ) =
        (d n : ℝ) / (n : ℝ) + Real.sqrt (c₃ * (Real.log n / (n : ℝ))) *
          max (Real.sqrt ((d n : ℝ) / (n : ℝ))) (Real.sqrt (c₃ * (Real.log n / (n : ℝ)))) := by
      have hα_eq : α / Real.sqrt n = Real.sqrt (c₃ * (Real.log n / (n : ℝ))) := by
        dsimp only [α]
        rw [← Real.sqrt_div (mul_nonneg hc₃_pos.le (by linarith)) n, mul_div_assoc]
      have hd_eq : Real.sqrt (d n) / Real.sqrt n = Real.sqrt ((d n : ℝ) / (n : ℝ)) :=
        (Real.sqrt_div (Nat.cast_nonneg (d n)) n).symm
      have hmax_div : max (Real.sqrt (d n)) α / Real.sqrt n =
          max (Real.sqrt (d n) / Real.sqrt n) (α / Real.sqrt n) := by
        rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hsn_pos.le),
          ← div_eq_mul_inv, ← div_eq_mul_inv]
      rw [add_div, show α * max (Real.sqrt (d n)) α / (n : ℝ) =
          (α / Real.sqrt n) * (max (Real.sqrt (d n)) α / Real.sqrt n) by
        rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le], hmax_div, hα_eq, hd_eq]
    rw [hrew]; exact h3_step.le
  have hdn : (d n : ℝ) / (n : ℝ) ≤ 1 / 4 := (hN₄ n (by omega)).le
  let η : ℝ := C₂ * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹
  have hη0 : 0 ≤ η := by positivity
  let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
  let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
  let y := fun ω ↦ X ω *ᵥ β + ε ω
  let u := unitCovariateDir (SigmaX n) j
  let v := fun ω ↦ selfNormErrorVec (ε ω)
  let T := fun ω ↦ olsTStat (X ω) (y ω) β j
  let S := fun ω ↦ u ⬝ᵥ ((Z n ω)ᵀ *ᵥ v ω)
  have hbeb : sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | T ω ≤ t} - stdNormalCdf t|) ≤
      (P n).real {ω | η ≤ |T ω - S ω|} +
        sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | S ω ≤ t} - stdNormalCdf t|) +
        η / Real.sqrt (2 * π) :=
    berryEsseenDecomp (P := P n) (SigmaX := SigmaX n) (V := V n) (Z n) (w n) (σ n) β j hη0
  have hΔ := coverage_delta_bound h hn_n₀ j
  have hEη := coverage_goodZ_event_bound h hn_n₀ hn3 j β hδ_low hdk_le hdn
  dsimp only at hΔ hEη
  set lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
  have h1 : (P n).real {ω | η ≤ |T ω - S ω|} ≤
      5 * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    have hfac : 5 * (Real.sqrt n)⁻¹ ≤
        5 * (lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n)) * (Real.sqrt n)⁻¹ := by
      have h1m : 1 ≤ lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) :=
        one_le_mul_of_one_le_of_one_le hlam_rpow_ge_one hmax_ge_one
      have h5 : (5 : ℝ) ≤ 5 * (lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n)) := by
        simpa using mul_le_mul_of_nonneg_left h1m (by norm_num : (0 : ℝ) ≤ 5)
      exact mul_le_mul_of_nonneg_right h5 (inv_nonneg.mpr hsn_pos.le)
    exact hEη.trans (hfac.trans_eq (by ring))
  have h2 : sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | S ω ≤ t} - stdNormalCdf t|) ≤
      C_delta * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
    have hfac : C_delta * lamMin ^ (-(3 / 2 : ℝ)) * (Real.sqrt n)⁻¹ ≤
        C_delta * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
      have hnn : 0 ≤ C_delta * lamMin ^ (-(3 / 2 : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hmax_ge_one hnn
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hsn_pos.le)
    exact hΔ.trans hfac
  have h3 : η / Real.sqrt (2 * π) ≤
      (C₂ / Real.sqrt (2 * π)) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
        (Real.sqrt n)⁻¹ := by
    dsimp only [η]
    rw [show C₂ * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ / Real.sqrt (2 * π) =
        (C₂ / Real.sqrt (2 * π)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ by ring]
    have hnn : 0 ≤ (C₂ / Real.sqrt (2 * π)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlam_rpow_ge_one hnn
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmul (by linarith [hmax_ge_one])) (inv_nonneg.mpr hsn_pos.le)
  calc
    sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | T ω ≤ t} - stdNormalCdf t|)
        ≤ (P n).real {ω | η ≤ |T ω - S ω|} +
            sSup (Set.range fun t : ℝ ↦ |(P n).real {ω | S ω ≤ t} - stdNormalCdf t|) +
            η / Real.sqrt (2 * π) := hbeb
    _ ≤ 5 * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ +
          C_delta * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ +
          (C₂ / Real.sqrt (2 * π)) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
            (Real.sqrt n)⁻¹ := add_le_add (add_le_add h1 h2) h3
    _ = C * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
          dsimp only [C]; ring

private lemma measurable_olsTStat_of_mats {n d : ℕ} (S_X : Matrix (Fin d) (Fin d) ℝ)
    (S_V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsTStat (p.1 * S_X) ((p.1 * S_X) *ᵥ β + σ • (S_V *ᵥ p.2)) β j) := by
  let Xf : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ :=
    fun p ↦ p.1 * S_X
  let yf : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p ↦ Xf p *ᵥ β + σ • (S_V *ᵥ p.2)
  have hX : Measurable Xf := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
    simp only [Xf, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_fst.eval_matrix.mul measurable_const
  have hy : Measurable yf := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [yf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ hX.eval_matrix.mul measurable_const).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp measurable_snd)))
  have hG : Measurable (fun p ↦ ProbabilityTheory.gramMatrix (Xf p)) := by
    refine Measurable.of_eval fun k ↦ Measurable.of_eval fun l ↦ ?_
    simp only [ProbabilityTheory.gramMatrix_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ hX.eval_matrix.mul hX.eval_matrix
  have hGinv : Measurable (fun p ↦ (ProbabilityTheory.gramMatrix (Xf p))⁻¹) :=
    measurable_matrix_inv.comp hG
  have hnum : Measurable (fun p ↦ ProbabilityTheory.multipleOlsEstimate (Xf p) (yf p) j - β j) := by
    refine (?_ : Measurable fun p ↦ ProbabilityTheory.multipleOlsEstimate (Xf p) (yf p) j).sub
      measurable_const
    simp only [ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ hGinv.eval_matrix.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        hX.eval_matrix.mul ((measurable_pi_apply i).comp hy))
  have hden : Measurable (fun p ↦ olsStdErr (Xf p) (yf p) j) := by
    simp only [olsStdErr_def]
    exact ((measurable_olsSigmaHatSq.comp (hX.prodMk hy)).mul hGinv.eval_matrix).sqrt
  exact hnum.div hden

/-- Joint measurability of the oracle $t$-statistic `olsTrueTStat` in $(Z, w)$. -/
lemma measurable_olsTrueTStat_Zw {n d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d) :
    Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsTrueTStat σ (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) β j) := by
  let Xf : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin d) ℝ :=
    fun p ↦ p.1 * CFC.sqrt SigmaX
  let yf : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p ↦ Xf p *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)
  have hX : Measurable Xf := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ ?_
    simp only [Xf, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_fst.eval_matrix.mul measurable_const
  have hy : Measurable yf := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [yf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ hX.eval_matrix.mul measurable_const).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp measurable_snd)))
  have hG : Measurable (fun p ↦ ProbabilityTheory.gramMatrix (Xf p)) := by
    refine Measurable.of_eval fun k ↦ Measurable.of_eval fun l ↦ ?_
    simp only [ProbabilityTheory.gramMatrix_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ hX.eval_matrix.mul hX.eval_matrix
  have hGinv : Measurable (fun p ↦ (ProbabilityTheory.gramMatrix (Xf p))⁻¹) :=
    measurable_matrix_inv.comp hG
  have hnum : Measurable (fun p ↦ ProbabilityTheory.multipleOlsEstimate (Xf p) (yf p) j - β j) := by
    refine (?_ : Measurable fun p ↦ ProbabilityTheory.multipleOlsEstimate (Xf p) (yf p) j).sub
      measurable_const
    simp only [ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ hGinv.eval_matrix.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        hX.eval_matrix.mul ((measurable_pi_apply i).comp hy))
  have hden : Measurable (fun p ↦
      Real.sqrt (σ ^ 2 * (ProbabilityTheory.gramMatrix (Xf p))⁻¹ j j)) :=
    (measurable_const.mul hGinv.eval_matrix).sqrt
  exact hnum.div hden

/-- Asymptotic standard normality corollary of **Theorem 2.1**
(`\label{Thm: subG coverage prob}`, `ArxivVersionFinal.tex:L690-692`, and Remark 2.2
`\label{remark::condition-V}`, `ArxivVersionFinal.tex:L760-766`): whenever
$\lambda_{\min}(V_n) \ge \underline{\lambda}_n > 0$ with
$\underline{\lambda}_n^{-3/2} \max(d_n, \log n) n^{-1/2} \to 0$, the studentized OLS $t$-statistic
$T_{n, j_n}$ converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_olsTStat_of_rate {n₀ : ℕ} {d : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    (hZ_all : ∀ n, AEMeasurable (Z n) (P n)) (hw_all : ∀ n, AEMeasurable (w n) (P n))
    (j : ∀ n, Fin (d n)) (β : ∀ n, Fin (d n) → ℝ)
    (lamMin : ℕ → ℝ) (hlam_pos : ∀ n, n₀ ≤ n → 0 < lamMin n)
    (hlam_le : ∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n),
      lamMin n ≤ (h.V_posDef n hn).isHermitian.minEigenvalue)
    (hrate : Tendsto (fun n : ℕ ↦
      (lamMin n) ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ olsTStat (Z n ω * CFC.sqrt (SigmaX n))
        ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β n + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) (β n) (j n))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let T : ∀ n, Ω n → ℝ := fun n ω ↦
    olsTStat (Z n ω * CFC.sqrt (SigmaX n))
      ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β n + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) (β n) (j n)
  have hT_aem (n : ℕ) : AEMeasurable (T n) (P n) := by
    have hp : AEMeasurable (fun ω ↦ (Z n ω, w n ω)) (P n) :=
      AEMeasurable.prodMk (hZ_all n) (hw_all n)
    exact ((measurable_olsTStat_of_mats (CFC.sqrt (SigmaX n)) (CFC.sqrt (V n)) (σ n)
      (β n) (j n)).aemeasurable (μ := (P n).map (fun ω ↦ (Z n ω, w n ω)))).comp_aemeasurable' hp
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  change TendstoInDistribution T atTop (id : ℝ → ℝ) P (gaussianReal 0 1)
  refine (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (one_ne_zero : (1 : ℝ≥0) ≠ 0) hT_aem hlaw_id).mpr ?_
  obtain ⟨C, hC_pos, N, hN, hBE⟩ := coverage_berryEsseen_bound h
  have hlim_rhs : Tendsto (fun n : ℕ ↦ C * ((lamMin n) ^ (-(3 / 2 : ℝ)) *
      max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hrate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun n ↦ Real.sSup_nonneg <| by
      rintro _ ⟨x, rfl⟩; exact abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn0 : n₀ ≤ n := hN.trans hnN
  have : NeZero n := ⟨by omega⟩
  have hstep := hBE n hnN (j n) (β n)
  dsimp only at hstep
  simp_rw [← stdNormalCdf_def]
  refine hstep.trans ?_
  have hrpow : (h.V_posDef n hn0).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) ≤
      (lamMin n) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (hlam_pos n hn0) (hlam_le n hn0) (by norm_num)
  have hmax_nn : 0 ≤ max (d n : ℝ) (Real.log n) :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  calc
    C * (h.V_posDef n hn0).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
        max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹
        ≤ C * (lamMin n) ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ := by
          gcongr
    _ = C * ((lamMin n) ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) := by
          ring

/-- Asymptotic standard normality under uniform minimum-eigenvalue lower bound
$\lambda_{\min}(V_n) \ge c_{\min} > 0$ (`\label{Thm: subG coverage prob}`, Remark 2.2). -/
theorem tendstoInDistribution_olsTStat_of_minEigenvalue_ge {n₀ : ℕ} {d : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up c_min : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    (hZ_all : ∀ n, AEMeasurable (Z n) (P n)) (hw_all : ∀ n, AEMeasurable (w n) (P n))
    (hc_min : 0 < c_min)
    (hlam : ∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n),
      c_min ≤ (h.V_posDef n hn).isHermitian.minEigenvalue)
    (j : ∀ n, Fin (d n)) (β : ∀ n, Fin (d n) → ℝ) :
    TendstoInDistribution
      (fun n ω ↦ olsTStat (Z n ω * CFC.sqrt (SigmaX n))
        ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β n + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) (β n) (j n))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  have ht_log_sqrt : Tendsto (fun n : ℕ ↦ Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt n) / Real.sqrt n) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr
        (f₂ := fun x : ℝ ↦ Real.log x / x) fun x ↦ by simp).comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun n : ℕ ↦ 2 * (Real.log (Real.sqrt n) / Real.sqrt n)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hbase
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  have ht_max : Tendsto (fun n : ℕ ↦ max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹)
      atTop (𝓝 0) := by
    have hm := h.d_o_sqrt.max ht_log_sqrt
    simp only [max_self] at hm
    refine hm.congr fun n ↦ ?_
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr (Real.sqrt_nonneg n)),
      div_eq_mul_inv, div_eq_mul_inv]
  refine tendstoInDistribution_olsTStat_of_rate h hZ_all hw_all j β (fun _ ↦ c_min)
    (fun _ _ ↦ hc_min) (fun n _ hn ↦ hlam n hn) ?_
  simpa [mul_assoc] using tendsto_const_nhds.mul ht_max

end Theorem21

/-! ### Section 2 & Remark 2.1: Breakdown of Oracle $T_j'$ and Correlated Nonvacuity Witness -/

section OracleContrastAndWitness

private lemma integral_cos_gaussian_linear {n : ℕ} (u : Fin n → ℝ) :
    ∫ w : Fin n → ℝ, Real.cos (u ⬝ᵥ w) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      Real.exp (-((∑ i : Fin n, u i ^ 2) / 2)) := by
  let μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hf_int : Integrable (fun w : Fin n → ℝ ↦ Complex.exp (↑(u ⬝ᵥ w) * Complex.I)) μ := by
    have hm : Measurable (fun w : Fin n → ℝ ↦ Complex.exp (↑(u ⬝ᵥ w) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (measurable_pi_apply i))).mul measurable_const)
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ w : Fin n → ℝ, Complex.exp (↑(u ⬝ᵥ w) * Complex.I) ∂μ).re =
      ∫ w : Fin n → ℝ, Real.cos (u ⬝ᵥ w) ∂μ := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hf_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp
  have hprod : ∫ w : Fin n → ℝ, Complex.exp (↑(u ⬝ᵥ w) * Complex.I) ∂μ =
      ∏ i : Fin n, ∫ x : ℝ, Complex.exp (↑(u i * x) * Complex.I) ∂gaussianReal 0 1 := by
    have hexp (w : Fin n → ℝ) : Complex.exp (↑(u ⬝ᵥ w) * Complex.I) =
        ∏ i : Fin n, Complex.exp (↑(u i * w i) * Complex.I) := by
      simp only [dotProduct, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        Complex.ofReal_mul]
    simp_rw [hexp]
    exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (f := fun i x ↦ Complex.exp (↑(u i * x) * Complex.I))
  have hterm (i : Fin n) : ∫ x : ℝ, Complex.exp (↑(u i * x) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-((u i : ℂ) ^ 2 / 2)) := by
    have hc := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) (u i)
    rw [MeasureTheory.charFun_apply_real] at hc
    simpa [Complex.ofReal_mul] using hc
  rw [← hre, hprod]
  simp_rw [hterm, ← Complex.exp_sum]
  have hsum : (∑ i : Fin n, -((u i : ℂ) ^ 2 / 2)) =
      ((-((∑ i : Fin n, u i ^ 2) / 2) : ℝ) : ℂ) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    push_cast
    rfl
  rw [hsum, Complex.exp_ofReal_re]

private lemma rademacher_sum_clt_succ :
    TendstoInDistribution
      (fun (m : ℕ) (z : Fin (m + 1) → ℝ) ↦ (Real.sqrt (m + 1 : ℕ))⁻¹ * ∑ i : Fin (m + 1), z i)
      atTop (id : ℝ → ℝ)
      (fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure)
      (gaussianReal 0 1) := by
  let P_rad := fun m : ℕ ↦ Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure
  let ξ : (m : ℕ) → ℕ → (Fin (m + 1) → ℝ) → ℝ := fun m i z ↦
    if h : i < m + 1 then z ⟨i, h⟩ else 0
  have hmp (m : ℕ) (i : Fin (m + 1)) :
      MeasurePreserving (fun z : Fin (m + 1) → ℝ ↦ z i) (P_rad m)
        TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin (m + 1) ↦ TauCeti.Probability.rademacherMeasure) i
  have hξ_eq (m i : ℕ) (hi : i < m + 1) (z : Fin (m + 1) → ℝ) :
      ξ m i z = z ⟨i, hi⟩ := dite_eq_left_of_eq_true (eq_true hi)
  have hmeas (m i : ℕ) (hi : i < m + 1) : AEStronglyMeasurable (ξ m i) (P_rad m) := by
    let idx : Fin (m + 1) := ⟨i, hi⟩
    have heq : ξ m i = fun z : Fin (m + 1) → ℝ ↦ z idx := funext (hξ_eq m i hi)
    rw [heq]
    exact (measurable_pi_apply idx).aestronglyMeasurable
  have habs_ae (m i : ℕ) (hi : i < m + 1) :
      ∀ᵐ z ∂(P_rad m), |ξ m i z| ^ (2 + (1 : ℝ)) = 1 := by
    let idx : Fin (m + 1) := ⟨i, hi⟩
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp m idx).map_eq] with z hz
    rw [hξ_eq m i hi z]
    rcases hz with h1 | h1 <;> simp [idx, h1]
  have hint (m i : ℕ) (hi : i < m + 1) :
      Integrable (fun z ↦ |ξ m i z| ^ (2 + (1 : ℝ))) (P_rad m) :=
    (integrable_const (1 : ℝ)).congr (Filter.EventuallyEq.symm (habs_ae m i hi))
  have hindep (m : ℕ) : iIndepFun ((Finset.range (m + 1)).restrict (ξ m)) (P_rad m) := by
    have hpi : iIndepFun (fun (j : Fin (m + 1)) (z : Fin (m + 1) → ℝ) ↦ z j) (P_rad m) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have heq : (Finset.range (m + 1)).restrict (ξ m) =
        fun (a : Finset.range (m + 1)) (z : Fin (m + 1) → ℝ) ↦
          z ⟨a.1, Finset.mem_range.mp a.2⟩ :=
      funext₂ fun a z ↦ hξ_eq m a.1 (Finset.mem_range.mp a.2) z
    rw [heq]
    exact hpi.precomp fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)
  have hmean (m i : ℕ) (hi : i < m + 1) : ∫ z, ξ m i z ∂(P_rad m) = 0 := by
    let idx : Fin (m + 1) := ⟨i, hi⟩
    have heq : ξ m i = fun z : Fin (m + 1) → ℝ ↦ z idx := funext (hξ_eq m i hi)
    have hlaw : HasLaw (fun z : Fin (m + 1) → ℝ ↦ z idx)
        TauCeti.Probability.rademacherMeasure (P_rad m) :=
      ⟨(measurable_pi_apply idx).aemeasurable, (hmp m idx).map_eq⟩
    rw [heq, hlaw.integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hsq_int (m i : ℕ) (hi : i < m + 1) : ∫ z, ξ m i z ^ 2 ∂(P_rad m) = 1 := by
    let idx : Fin (m + 1) := ⟨i, hi⟩
    have hae2 : ∀ᵐ z ∂(P_rad m), ξ m i z ^ 2 = 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hmp m idx).map_eq] with z hz
      rw [hξ_eq m i hi z]
      rcases hz with h1 | h1 <;> simp [idx, h1]
    rw [integral_congr_ae hae2, integral_const, probReal_univ, one_smul]
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h_succ : TendstoInDistribution
      (fun (m : ℕ) (z : Fin (m + 1) → ℝ) ↦
        (Real.sqrt (m + 1 : ℕ))⁻¹ * ∑ i ∈ Finset.range (m + 1), ξ m i z)
      atTop (id : ℝ → ℝ) P_rad (gaussianReal 0 1) := by
    refine lyapunov_triangular_clt (P := P_rad) (P' := gaussianReal 0 1)
      (r := fun m ↦ m + 1) (ξ := ξ) (s := fun m ↦ Real.sqrt (m + 1 : ℕ)) (Z := id) (η := 1)
      zero_lt_one
      (fun m ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))
      hmeas hint hindep hmean
      (fun m ↦ by
        simp_rw [Finset.sum_congr rfl fun i hi ↦ hsq_int m i (Finset.mem_range.mp hi),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          Real.sq_sqrt (Nat.cast_nonneg (m + 1))])
      ?_ hlaw_id
    have h3 (m : ℕ) : (Real.sqrt (m + 1 : ℕ)) ^ (-(2 + (1 : ℝ))) *
        ∑ i ∈ Finset.range (m + 1), ∫ z, |ξ m i z| ^ (2 + (1 : ℝ)) ∂(P_rad m) =
        (Real.sqrt (m + 1 : ℕ))⁻¹ := by
      have hsum1 : ∑ i ∈ Finset.range (m + 1),
          ∫ z, |ξ m i z| ^ (2 + (1 : ℝ)) ∂(P_rad m) = (m + 1 : ℕ) := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
          rw [integral_congr_ae (habs_ae m i (Finset.mem_range.mp hi)),
            integral_const, probReal_univ, one_smul]]
        simp
      rw [hsum1]
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hsm_pos : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr hm_pos
      rw [show -(2 + (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsm_pos.le,
        Real.rpow_natCast, show Real.sqrt (m + 1 : ℕ) ^ 3 =
          (m + 1 : ℕ) * Real.sqrt (m + 1 : ℕ) by rw [pow_succ, Real.sq_sqrt hm_pos.le]]
      field_simp [hm_pos.ne', hsm_pos.ne']
    simp_rw [h3]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine h_succ.congr (fun m ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ξ m i z) (m + 1)]
  exact Finset.sum_congr rfl fun i _ ↦ hξ_eq m i i.isLt z

/-- **Section 2 & Remark 2.1 Breakdown of Oracle $t$-Statistic $T_j'$**
(`ArxivVersionFinal.tex:L698-706`):
under i.i.d. Rademacher regressors $Z_{n, i0} \in \{\pm 1\}$ and independent equicorrelated
Gaussian errors $\varepsilon_n = V_{1, \rho_0}^{1/2} w_n$ with $\rho_0 \in (0, 1)$, the oracle
$t$-statistic $T_{n,0}'$ (`olsTrueTStat` standardized by the **true** error variance $\sigma^2 = 1$)
fails to converge in distribution to $\mathcal{N}(0, 1)$ (converging instead to a scale mixture
with characteristic function $e^{-(1-\rho_0)t^2/2}(1 + \rho_0 t^2)^{-1/2}$). -/
theorem not_tendstoInDistribution_olsTrueTStat_of_rademacher_exchangeable
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin 1) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_lt : ρ₀ < 1)
    (hZ_law : ∀ n, HasLaw (fun ω i ↦ Z n ω i 0)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) (P n))
    (hw_law : ∀ n, HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n))
    (hind : ∀ n, IndepFun (fun ω i ↦ Z n ω i 0) (w n) (P n))
    (hV : ∀ n, V n = exchangeableCorrMatrix n ρ₀)
    (β : ℕ → Fin 1 → ℝ) :
    ¬ TendstoInDistribution
      (fun n ω ↦ olsTrueTStat 1 (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) (β n) 0)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  intro hT
  let T' : ∀ n, Ω n → ℝ := fun n ω ↦
    olsTrueTStat 1 (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) (β n) 0
  let f_cos : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨Real.cos, Real.continuous_cos⟩ 2
      (fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub (Real.cos x) (Real.cos y)).trans
          ((add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one y)).trans_eq (by norm_num)))
  have hlim_cos : Tendsto (fun n ↦ ∫ ω, Real.cos (T' n ω) ∂(P n)) atTop
      (𝓝 (∫ x, Real.cos x ∂gaussianReal 0 1)) := by
    simpa [f_cos] using (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ hT.forall_aemeasurable n) aemeasurable_id).mp hT f_cos
  have hval_lim : ∫ x, Real.cos x ∂gaussianReal 0 1 = Real.exp (-(1 / 2 : ℝ)) := by
    have hf_int : Integrable (fun x : ℝ ↦ Complex.exp (↑x * Complex.I)) (gaussianReal 0 1) :=
      Integrable.of_bound
        (Complex.continuous_exp.measurable.comp
          (Complex.continuous_ofReal.measurable.mul measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hc := congrArg Complex.re (ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) 1)
    rw [MeasureTheory.charFun_apply_real] at hc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      NNReal.coe_one, one_pow] at hc
    rw [← RCLike.re_eq_complex_re, ← integral_re hf_int] at hc
    rw [RCLike.re_eq_complex_re,
      show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_re] at hc
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hc
    simp
  let P_rad := fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let P_gauss := fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let g_exp : ℝ → ℝ := fun s ↦ Real.exp (-((1 - ρ₀) + ρ₀ * s ^ 2) / 2)
  have hg_cont : Continuous g_exp := by
    dsimp only [g_exp]; fun_prop
  have hg_bound (s : ℝ) : 0 ≤ g_exp s ∧ g_exp s ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hnn : 0 ≤ (1 - ρ₀) + ρ₀ * s ^ 2 :=
      add_nonneg (sub_nonneg.mpr hρ₀_lt.le) (mul_nonneg hρ₀_pos.le (sq_nonneg s))
    linarith
  let f_g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨g_exp, hg_cont⟩ 2
      (fun x y ↦ by
        rw [Real.dist_eq]
        refine (abs_sub (g_exp x) (g_exp y)).trans ?_
        rw [abs_of_nonneg (hg_bound x).1, abs_of_nonneg (hg_bound y).1]
        linarith [(hg_bound x).2, (hg_bound y).2])
  have h_eval (n : ℕ) (hn : 1 ≤ n) :
      ∫ ω, Real.cos (T' n ω) ∂(P n) =
        ∫ z : Fin n → ℝ, g_exp ((Real.sqrt n)⁻¹ * ∑ i : Fin n, z i) ∂(P_rad n) := by
    have hV_pd : (V n).PosDef := by
      rw [hV n]; exact exchangeableCorrMatrix_posDef hρ₀_pos.le hρ₀_lt
    let S := CFC.sqrt (V n)
    have hS_sym : Sᵀ = S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hV_pd.posDef_cfc_sqrt.isHermitian.eq]
    have hS_sq : S * S = V n := CFC.sqrt_mul_sqrt_self (V n) hV_pd.posSemidef.nonneg
    have hrad_ae_pi : ∀ᵐ z ∂(P_rad n), ∀ i : Fin n, z i = 1 ∨ z i = -1 :=
      ae_all_iff.mpr fun i ↦
        TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    let zfn : Ω n → Fin n → ℝ := fun ω i ↦ Z n ω i 0
    have hrad_ae_P : ∀ᵐ ω ∂(P n), ∀ i : Fin n, Z n ω i 0 = 1 ∨ Z n ω i 0 = -1 := by
      have hm_set : MeasurableSet {z : Fin n → ℝ | ∀ i : Fin n, z i = 1 ∨ z i = -1} := by
        rw [show {z : Fin n → ℝ | ∀ i : Fin n, z i = 1 ∨ z i = -1} =
            ⋂ i : Fin n, {z : Fin n → ℝ | z i = 1} ∪ {z : Fin n → ℝ | z i = -1} by
          ext z; simp]
        exact MeasurableSet.iInter fun i ↦
          ((measurableSet_singleton 1).preimage (measurable_pi_apply i)).union
            ((measurableSet_singleton (-1)).preimage (measurable_pi_apply i))
      rw [ae_iff, show {ω | ¬ ∀ i : Fin n, Z n ω i 0 = 1 ∨ Z n ω i 0 = -1} =
          zfn ⁻¹' {z : Fin n → ℝ | ∀ i : Fin n, z i = 1 ∨ z i = -1}ᶜ from rfl,
        ← Measure.map_apply_of_aemeasurable (hZ_law n).aemeasurable hm_set.compl,
        (hZ_law n).map_eq]
      exact ae_iff.mp hrad_ae_pi
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hT_ae : ∀ᵐ ω ∂(P n),
        T' n ω = ((Real.sqrt n)⁻¹ • (S *ᵥ fun i ↦ Z n ω i 0)) ⬝ᵥ w n ω := by
      filter_upwards [hrad_ae_P] with ω hrad
      have hsq1 : ∀ i : Fin n, Z n ω i 0 * Z n ω i 0 = 1 := fun i ↦ by
        rcases hrad i with hi | hi <;> simp [hi]
      have hG : ProbabilityTheory.gramMatrix (Z n ω) =
          (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext j k
        rw [Fin.eq_zero j, Fin.eq_zero k, ProbabilityTheory.gramMatrix_apply]
        simp [hsq1]
      have hG_det : IsUnit (ProbabilityTheory.gramMatrix (Z n ω)).det := by
        rw [hG]; simp [hn_pos.ne']
      have hG_inv : (ProbabilityTheory.gramMatrix (Z n ω))⁻¹ =
          (n : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hG, smul_mul_smul_comm, mul_inv_cancel₀ hn_pos.ne', one_smul, Matrix.mul_one]
      let ε := S *ᵥ w n ω
      have hnum : ProbabilityTheory.multipleOlsEstimate (Z n ω) (Z n ω *ᵥ β n + ε) 0 - β n 0 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Z n ω i 0 * ε i := by
        rw [ProbabilityTheory.multipleOlsEstimate_mulVec_add hG_det (β n) ε, Pi.add_apply,
          add_sub_cancel_left, ProbabilityTheory.multipleOlsEstimate_def, hG_inv]
        simp [Matrix.mulVec, dotProduct]
      have hden : Real.sqrt ((1 : ℝ) ^ 2 * (ProbabilityTheory.gramMatrix (Z n ω))⁻¹ 0 0) =
          (Real.sqrt n)⁻¹ := by
        rw [hG_inv]
        simp [Real.sqrt_inv]
      have hdiv_sq : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
        nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
        field_simp [hsn_pos.ne']
      dsimp only [T']
      rw [olsTrueTStat_def, hnum, hden, div_inv_eq_mul,
        show (n : ℝ)⁻¹ * (∑ i : Fin n, Z n ω i 0 * ε i) * Real.sqrt n =
          (Real.sqrt n)⁻¹ * ((fun i ↦ Z n ω i 0) ⬝ᵥ (S *ᵥ w n ω)) by
        rw [dotProduct, show (n : ℝ)⁻¹ * (∑ i : Fin n, Z n ω i 0 * ε i) * Real.sqrt n =
          (Real.sqrt n / n) * ∑ i : Fin n, Z n ω i 0 * ε i by ring, hdiv_sq]]
      rw [Matrix.dotProduct_mulVec]
      conv_lhs => rhs; lhs; arg 2; rw [← hS_sym]
      rw [Matrix.vecMul_transpose, smul_dotProduct, smul_eq_mul]
    have hcos_ae : (fun ω ↦ Real.cos (T' n ω)) =ᵐ[P n]
        fun ω ↦ Real.cos (((Real.sqrt n)⁻¹ • (S *ᵥ fun i ↦ Z n ω i 0)) ⬝ᵥ w n ω) :=
      hT_ae.mono fun ω hω ↦ congrArg Real.cos hω
    rw [integral_congr_ae hcos_ae]
    let Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun p ↦ Real.cos (((Real.sqrt n)⁻¹ • (S *ᵥ p.1)) ⬝ᵥ p.2)
    have hΦ_meas : Measurable Φ := by
      refine Real.continuous_cos.measurable.comp ?_
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul ((measurable_pi_apply k).comp measurable_fst))).mul
          ((measurable_pi_apply i).comp measurable_snd)
    have hmap_prod : (P n).map (fun ω ↦ (fun i ↦ Z n ω i 0, w n ω)) =
        (P_rad n).prod (P_gauss n) := by
      rw [(hind n).map_prod_eq_prod_map_map (hZ_law n).aemeasurable (hw_law n).aemeasurable,
        (hZ_law n).map_eq, (hw_law n).map_eq]
    have hint_Φ : Integrable Φ ((P_rad n).prod (P_gauss n)) :=
      Integrable.of_bound hΦ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ Real.abs_cos_le_one _)
    have hpush : ∫ ω, Φ (fun i ↦ Z n ω i 0, w n ω) ∂(P n) =
        ∫ p, Φ p ∂((P_rad n).prod (P_gauss n)) := by
      rw [← hmap_prod, integral_map ((hZ_law n).aemeasurable.prodMk (hw_law n).aemeasurable)
        hΦ_meas.aestronglyMeasurable]
    change ∫ ω, Φ (fun i ↦ Z n ω i 0, w n ω) ∂(P n) = _
    rw [hpush, integral_prod _ hint_Φ]
    refine integral_congr_ae (hrad_ae_pi.mono fun z hz ↦ ?_)
    dsimp only [Φ]
    rw [integral_cos_gaussian_linear ((Real.sqrt n)⁻¹ • (S *ᵥ z))]
    have hnorm_u : (∑ i : Fin n, ((Real.sqrt n)⁻¹ • (S *ᵥ z)) i ^ 2) =
        (1 - ρ₀) + ρ₀ * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, z i) ^ 2 := by
      have hdot : (∑ i : Fin n, ((Real.sqrt n)⁻¹ • (S *ᵥ z)) i ^ 2) =
          (n : ℝ)⁻¹ * (z ⬝ᵥ (V n *ᵥ z)) := by
        calc
          (∑ i : Fin n, ((Real.sqrt n)⁻¹ • (S *ᵥ z)) i ^ 2)
              = (Real.sqrt n)⁻¹ ^ 2 * ((S *ᵥ z) ⬝ᵥ (S *ᵥ z)) := by
                have h_term : ∀ i : Fin n, ((Real.sqrt n)⁻¹ • (S *ᵥ z)) i ^ 2 =
                    (Real.sqrt n)⁻¹ ^ 2 * ((S *ᵥ z) i * (S *ᵥ z) i) := fun i ↦ by
                  simp only [Pi.smul_apply, smul_eq_mul]; ring
                simp_rw [h_term, ← Finset.mul_sum]; rfl
          _ = (n : ℝ)⁻¹ * (z ⬝ᵥ ((S * S) *ᵥ z)) := by
                rw [inv_pow, Real.sq_sqrt hn_pos.le, Matrix.dotProduct_mulVec]
                conv_lhs => rhs; lhs; arg 2; rw [← hS_sym]
                rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
          _ = (n : ℝ)⁻¹ * (z ⬝ᵥ (V n *ᵥ z)) := by rw [hS_sq]
      rw [hdot, hV n, exchangeableCorrMatrix_def]
      have hz2 : z ⬝ᵥ z = (n : ℝ) := by
        have h1 : ∀ i : Fin n, z i * z i = 1 := fun i ↦ by rcases hz i with h | h <;> simp [h]
        simp [dotProduct, h1]
      have hz1 : z ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ z) =
          (∑ i : Fin n, z i) ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, ← Finset.sum_mul, ← sq]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hz2, hz1,
        mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [hnorm_u]
    dsimp only [g_exp]
    ring_nf
  have hlim_g_succ : Tendsto (fun m : ℕ ↦ ∫ z : Fin (m + 1) → ℝ,
      g_exp ((Real.sqrt (m + 1 : ℕ))⁻¹ * ∑ i : Fin (m + 1), z i) ∂(P_rad (m + 1))) atTop
      (𝓝 (∫ s : ℝ, g_exp s ∂gaussianReal 0 1)) := by
    simpa [f_g] using (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun m ↦ rademacher_sum_clt_succ.forall_aemeasurable m) aemeasurable_id).mp
      rademacher_sum_clt_succ f_g
  have hlim_cos_succ : Tendsto (fun m : ℕ ↦ ∫ ω, Real.cos (T' (m + 1) ω) ∂(P (m + 1))) atTop
      (𝓝 (∫ x, Real.cos x ∂gaussianReal 0 1)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim_cos
  have hlim_eq : Tendsto (fun m : ℕ ↦ ∫ ω, Real.cos (T' (m + 1) ω) ∂(P (m + 1))) atTop
      (𝓝 (∫ s : ℝ, g_exp s ∂gaussianReal 0 1)) :=
    hlim_g_succ.congr fun m ↦ (h_eval (m + 1) (Nat.succ_pos m)).symm
  have heq_lim : ∫ s : ℝ, g_exp s ∂gaussianReal 0 1 = Real.exp (-(1 / 2 : ℝ)) :=
    (tendsto_nhds_unique hlim_eq hlim_cos_succ).trans hval_lim
  have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := -(ρ₀ / 2)) (t := 1)
    (by linarith : 2 * (1 : ℝ) * -(ρ₀ / 2) < 1)
  simp only [mgf, one_mul] at hmgf
  have hg_val : ∫ s : ℝ, g_exp s ∂gaussianReal 0 1 =
      Real.exp (-(1 - ρ₀) / 2) * (1 + ρ₀) ^ (-1 / 2 : ℝ) := by
    have hsplit : (fun s : ℝ ↦ g_exp s) =
        fun s : ℝ ↦ Real.exp (-(1 - ρ₀) / 2) * Real.exp (-(ρ₀ / 2) * s ^ 2) := by
      ext s; dsimp only [g_exp]; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_const_mul, hmgf]
    congr 2; ring
  rw [hg_val] at heq_lim
  have h1ρ_pos : 0 < 1 + ρ₀ := by linarith
  have h_gt : Real.exp (-(1 / 2 : ℝ)) < Real.exp (-(1 - ρ₀) / 2) * (1 + ρ₀) ^ (-1 / 2 : ℝ) := by
    have hexp_lt : 1 + ρ₀ < Real.exp ρ₀ := by
      simpa [add_comm] using Real.add_one_lt_exp hρ₀_pos.ne'
    have hsq_lt : Real.sqrt (1 + ρ₀) < Real.exp (ρ₀ / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (ρ₀ / 2)).le,
        show Real.exp (ρ₀ / 2) ^ 2 = Real.exp ρ₀ by rw [sq, ← Real.exp_add]; ring_nf]
      exact Real.sqrt_lt_sqrt h1ρ_pos.le hexp_lt
    have hrpow_eq : (1 + ρ₀) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + ρ₀))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1ρ_pos.le,
        ← Real.sqrt_eq_rpow]
    rw [hrpow_eq, show -(1 - ρ₀) / 2 = -(1 / 2 : ℝ) + ρ₀ / 2 by ring, Real.exp_add, mul_assoc]
    have hmul_gt : 1 < Real.exp (ρ₀ / 2) * (Real.sqrt (1 + ρ₀))⁻¹ :=
      (lt_mul_inv_iff₀ (Real.sqrt_pos.mpr h1ρ_pos)).mpr (by simpa using hsq_lt)
    simpa using mul_lt_mul_of_pos_left hmul_gt (Real.exp_pos (-(1 / 2 : ℝ)))
  linarith

/-- End-to-end correlated nonvacuity witness (`nonvacuity_*`) for **Theorem 2.1**, Section 2
(`ArxivVersionFinal.tex:L698-706`), and
**Remark 2.1** (`\label{remark::single-cluster}`, `ArxivVersionFinal.tex:L755-758`):
on a concrete random-regressor model with equicorrelated Gaussian errors
$V_n = V_{1, \rho_0} \neq I_n$ ($\rho_0 \in (0, 1 - c_{\min}]$):
1. `RegularityConditions` holds;
2. `olsTStat` satisfies Theorem 2.1's non-asymptotic Berry--Esseen bound and converges in
   distribution to $\mathcal{N}(0, 1)$;
3. the oracle $t$-statistic `olsTrueTStat` (standardized by true $\sigma^2 = 1$) **fails** to
   converge in distribution to $\mathcal{N}(0, 1)$;
4. the single-cluster Liang--Zeger covariance estimator `singleClusterLiangZegerCov` vanishes a.s.
   for every $n \ge 2$. -/
theorem nonvacuity_coverage_berryEsseen_correlated
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioc 0 (1 - c_min))
    (β : ℕ → Fin 1 → ℝ) :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin 1) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ),
      (∀ n, 1 ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions 2 (fun _ ↦ 1) P V (fun _ ↦ 1) Z w (fun _ ↦ 1) 2 2 1 1 ∧
      (∀ n, V n = exchangeableCorrMatrix n ρ₀) ∧
      (∀ n, 2 ≤ n → V n ≠ 1) ∧
      (∃ C > 0, ∃ N ≥ 2, ∀ (n : ℕ) [NeZero n], N ≤ n →
        sSup (Set.range fun t : ℝ ↦
          |(P n).real {ω | olsTStat (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) (β n) 0 ≤ t} -
            stdNormalCdf t|) ≤
          C * c_min ^ (-(3 / 2 : ℝ)) * max (1 : ℝ) (Real.log n) * (Real.sqrt n)⁻¹) ∧
      TendstoInDistribution
        (fun n ω ↦ olsTStat (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) (β n) 0)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
      ¬ TendstoInDistribution
        (fun n ω ↦ olsTrueTStat 1 (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) (β n) 0)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
      (∀ n, 2 ≤ n → ∀ᵐ ω ∂(P n),
        singleClusterLiangZegerCov (Z n ω) (Z n ω *ᵥ β n + CFC.sqrt (V n) *ᵥ w n ω) = 0) := by
  have hρ₀_lt : ρ₀ < 1 := by linarith [hc_min.1, hρ₀.2]
  let V : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ exchangeableCorrMatrix n ρ₀
  have hV_pd (n : ℕ) (_ : 2 ≤ n) : (V n).PosDef :=
    exchangeableCorrMatrix_posDef hρ₀.1.le hρ₀_lt
  have hV_tr (n : ℕ) (_ : 2 ≤ n) : (V n).trace = (n : ℝ) :=
    exchangeableCorrMatrix_trace n ρ₀
  have hV_diag (n : ℕ) (_ : 2 ≤ n) (i : Fin n) : V n i i = 1 := by
    simp [V, exchangeableCorrMatrix_def]
  obtain ⟨Ω, mΩ, P, hP, Z, w, hnt, hreg, hw_law, hZ_law, hind⟩ :=
    exists_unitDiag_regularityConditions_witness V hV_pd hV_tr hV_diag
  have hZ_aem (n : ℕ) : AEMeasurable (Z n) (P n) := by
    have hm : Measurable (fun v : Fin n → ℝ ↦ Matrix.of (fun i (_ : Fin 1) ↦ v i)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply i
    refine (hm.comp_aemeasurable (hZ_law n).aemeasurable).congr (ae_of_all _ fun ω ↦ ?_)
    ext i j; rw [Fin.eq_zero j]; rfl
  have hlam (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
      c_min ≤ (hreg.V_posDef n hn).isHermitian.minEigenvalue := by
    refine minEigenvalue_ge_of_forall_dotProduct (hreg.V_posDef n hn).isHermitian fun x ↦ ?_
    have hdot_one : 0 ≤ x ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x) := by
      rw [show x ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x) = (∑ i : Fin n, x i) ^ 2 by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, ← Finset.sum_mul, ← sq]]
      exact sq_nonneg _
    have h1 : (1 - ρ₀) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (V n *ᵥ x) := by
      dsimp only [V]
      rw [exchangeableCorrMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      nlinarith [hρ₀.1]
    have h2 : c_min * (x ⬝ᵥ x) ≤ (1 - ρ₀) * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right (by linarith [hρ₀.2])
        (by simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          sq_nonneg (x i))
    exact h2.trans h1
  refine ⟨Ω, mΩ, P, hP, V, Z, w, hnt, hreg, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn h1
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i₀ i₁) h1
    simp only [V, exchangeableCorrMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, hi₀₁, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, mul_one,
      zero_add] at hentry
    exact hρ₀.1.ne' hentry
  · obtain ⟨C, hC_pos, N, hN, hBE⟩ := coverage_berryEsseen_bound hreg
    refine ⟨C, hC_pos, N, hN, fun n _ hn ↦ ?_⟩
    have hn2 : 2 ≤ n := hN.trans hn
    have hstep := hBE n hn 0 (β n)
    dsimp only at hstep
    simp only [CFC.sqrt_one, Matrix.mul_one, one_smul, Nat.cast_one] at hstep
    refine hstep.trans ?_
    have hrpow : (hreg.V_posDef n hn2).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) ≤
        c_min ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hc_min.1 (hlam n hn2) (by norm_num)
    have hmax_nn : 0 ≤ max (1 : ℝ) (Real.log n) := le_max_of_le_left zero_le_one
    gcongr
  · have hclt := tendstoInDistribution_olsTStat_of_minEigenvalue_ge hreg hZ_aem
      (fun n ↦ (hw_law n).aemeasurable) hc_min.1 (fun n _ hn ↦ hlam n hn) (fun _ ↦ 0) β
    simpa only [CFC.sqrt_one, Matrix.mul_one, one_smul] using hclt
  · exact not_tendstoInDistribution_olsTrueTStat_of_rademacher_exchangeable hρ₀.1 hρ₀_lt
      hZ_law hw_law hind (fun _ ↦ rfl) β
  · intro n hn
    have hae_unit : ∀ᵐ ω ∂(P n), IsUnit (ProbabilityTheory.gramMatrix (Z n ω)) :=
      ae_iff.mpr (hreg.gramZ_nonsing_ae n hn)
    exact hae_unit.mono fun ω hunit ↦ singleClusterLiangZegerCov_eq_zero hunit _

end OracleContrastAndWitness

end Papers.arxiv_2410_05567
