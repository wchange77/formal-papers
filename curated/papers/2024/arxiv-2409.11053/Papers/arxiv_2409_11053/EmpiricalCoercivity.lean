module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Peng, Xiaohui Liu, Heng Lian,
   "Functional Adaptive Huber Linear Regression", arXiv:2409.11053,
   https://arxiv.org/abs/2409.11053, DOI: https://doi.org/10.1137/24m171125x. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11053.Assumptions
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.EmpiricalProcess.Bousquet

import TauCeti.Probability.Moments.SampleMean

/-!
# Functional Adaptive Huber Linear Regression: Contraction, Truncation, and Coercivity

Formalizes the contraction localization and Step 1 variational inequality
(`manuscript.tex:219-254`), Assumption (B) saturation and Step 3 residual/bias upper bounds
(`manuscript.tex:303-366`), and the doubly-truncated quadratic lower function `flrSymmTrunc` and
conditional-Markov / Paley–Zygmund population lower bounds (`manuscript.tex:255-274`).

## Main declarations

* `Papers.arxiv_2409_11053.flrContractCoeff`,
  `Papers.arxiv_2409_11053.flrContractPt`,
  `Papers.arxiv_2409_11053.flr_step1_contraction`: contraction scaling onto the
  $(\Gamma + \lambda I)^{1/2}$-ball of radius $R$ and the Step 1 variational inequality.
* `Papers.arxiv_2409_11053.isFLRAssumpB_saturate`,
  `Papers.arxiv_2409_11053.isHilbertSchmidt_flrSampleCov`,
  `Papers.arxiv_2409_11053.opNorm_invSqrt_sampleCov_invSqrt_le`,
  `Papers.arxiv_2409_11053.flr_step3_upper_pointwise`,
  `Papers.arxiv_2409_11053.flr_step3_upper`: Assumption (B) saturation at
  $\check r = \min(r, 1/2)$, whitened sample-covariance norm bound, and Step 3 upper bounds.
* `Papers.arxiv_2409_11053.flrSymmTrunc`,
  `Papers.arxiv_2409_11053.abs_flrSymmTrunc_sub_le`,
  `Papers.arxiv_2409_11053.indicator_mul_flrSymmTrunc_le_huberDeriv_sub_mul`,
  `Papers.arxiv_2409_11053.integral_flrSymmTrunc_indicator_ge_of_le_half`,
  `Papers.arxiv_2409_11053.integral_flrSymmTrunc_indicator_ge`: doubly-truncated quadratic lower
  function and population expectation coercivity lower bounds.

## Source correspondence

From `manuscript.tex` (`arXiv:2409.11053`):
* Lines 219–254 (, , Step 1): `flrContractCoeff`,
  `flrContractPt`, `flr_step1_contraction`.
* Lines 255–274 (Step 2 population expectation lower bound): `flrSymmTrunc`,
  `integral_flrSymmTrunc_indicator_ge_of_le_half`, `integral_flrSymmTrunc_indicator_ge`.
* Lines 303–366 (Step 3 and ): `isFLRAssumpB_saturate`,
  `opNorm_invSqrt_sampleCov_invSqrt_le`, `flr_step3_upper_pointwise`, `flr_step3_upper`.

## Formalization Notes

In `manuscript.tex:308`, differentiating the penalized objective `\lambda \|f\|^2` produces
`2 \lambda \hat f` (matching `flrHuberEstimator_normal_eq`) rather than `\lambda \hat f`, and
`manuscript.tex:250`/`323` flips the sign of `-\langle \nabla H_\gamma(f_0), f - f_0 \rangle`;
`flr_step1_contraction` and `flr_step3_upper` record the exact factor `2 * lam` and exact `+`
score sign.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.AdaptiveHuber Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_11053

section SharedHelpers

private lemma isStrictlyPositive_cov_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsStrictlyPositive (Γ + lam • (1 : H →L[ℝ] H)) := by
  have hsa_lam : IsSelfAdjoint (lam • (1 : H →L[ℝ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  have hsa : IsSelfAdjoint (Γ + lam • (1 : H →L[ℝ] H)) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hΓ).isSelfAdjoint.add hsa_lam
  refine ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hsa hlam ?_
  simpa only [zero_add] using add_le_add hΓ (le_rfl : lam • (1 : H →L[ℝ] H) ≤ _)

private lemma isHilbertSchmidt_of_traceClass_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    Γ.IsHilbertSchmidt := by
  obtain ⟨ι, e, s, _, hs_nn, hs_sum, heig, _, _⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top Γ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    (hs_sum.mul_left (∑' k, s k))
  rw [heig j, norm_smul, Real.norm_of_nonneg (hs_nn j), e.orthonormal.1 j, mul_one, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs_sum.le_tsum j fun k _ ↦ hs_nn k) (hs_nn j)

private lemma map_fst_eq_of_prod_eq {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P₀ : Measure Ω₀} {P : Measure Ω} {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ}
    {X : Ω → H} {ε : Ω → ℝ} (hX₀ε₀ : AEMeasurable (fun ω ↦ (X₀ ω, ε₀ ω)) P₀)
    (hXε : AEMeasurable (fun ω ↦ (X ω, ε ω)) P)
    (hmap : P.map (fun ω ↦ (X ω, ε ω)) = P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    P.map X = P₀.map X₀ := by
  have hL : (P.map (fun ω ↦ (X ω, ε ω))).map Prod.fst = P.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXε]; rfl
  have hR : (P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))).map Prod.fst = P₀.map X₀ := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX₀ε₀]; rfl
  rw [← hL, hmap, hR]

end SharedHelpers

/-! ### 1. Contraction localization and Step 1 variational inequality (`manuscript.tex:219-254`)
-/

section ContractionStep1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contraction scalar $v := R / \max(\|(\Gamma + \lambda I)^{1/2}(\hat f - f_0)\|, R)$
projecting $\hat f - f_0$ onto the closed $(\Gamma + \lambda I)^{1/2}$-ball of radius $R$. -/
noncomputable def flrContractCoeff (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) : ℝ :=
  R / max ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat - f₀)‖ R

/-- Definitional formula for `flrContractCoeff`. -/
theorem flrContractCoeff_def (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) :
    flrContractCoeff Γ lam fhat f₀ R =
      R / max ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat - f₀)‖ R := rfl

/-- Contracted estimator point $f := v \hat f + (1 - v) f_0$ along the segment from $f_0$ to
$\hat f$. -/
noncomputable def flrContractPt (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) : H :=
  let v := flrContractCoeff Γ lam fhat f₀ R
  v • fhat + (1 - v) • f₀

/-- Definitional formula for `flrContractPt`. -/
theorem flrContractPt_def (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) :
    flrContractPt Γ lam fhat f₀ R =
      flrContractCoeff Γ lam fhat f₀ R • fhat +
        (1 - flrContractCoeff Γ lam fhat f₀ R) • f₀ := rfl

/-- Strict positivity of `flrContractCoeff` for `0 < R`. -/
theorem flrContractCoeff_pos (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) {R : ℝ} (hR : 0 < R) :
    0 < flrContractCoeff Γ lam fhat f₀ R := by
  rw [flrContractCoeff_def]
  exact div_pos hR (lt_max_of_lt_right hR)

/-- Upper bound `flrContractCoeff ≤ 1` for `0 ≤ R`. -/
theorem flrContractCoeff_le_one (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) {R : ℝ} (hR : 0 ≤ R) :
    flrContractCoeff Γ lam fhat f₀ R ≤ 1 := by
  rw [flrContractCoeff_def]
  exact div_le_one_of_le₀ (le_max_right _ _) (le_trans hR (le_max_right _ _))

/-- Displacement formula $f - f_0 = v(\hat f - f_0)$. -/
theorem flrContractPt_sub (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) :
    flrContractPt Γ lam fhat f₀ R - f₀ = flrContractCoeff Γ lam fhat f₀ R • (fhat - f₀) := by
  rw [flrContractPt_def]
  module

/-- Residual displacement formula $\hat f - f = (1 - v)(\hat f - f_0)$. -/
theorem sub_flrContractPt (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) (R : ℝ) :
    fhat - flrContractPt Γ lam fhat f₀ R =
      (1 - flrContractCoeff Γ lam fhat f₀ R) • (fhat - f₀) := by
  rw [flrContractPt_def]
  module

/-- The contracted displacement $f - f_0$ lies in the closed $(\Gamma + \lambda I)^{1/2}$-ball
of radius $R$ for $R \ge 0$. -/
theorem norm_cfcSqrt_flrContractPt_sub_le (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) {R : ℝ}
    (hR : 0 ≤ R) :
    ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrContractPt Γ lam fhat f₀ R - f₀)‖ ≤ R := by
  let S := Γ + lam • (1 : H →L[ℝ] H)
  let d := ‖CFC.sqrt S (fhat - f₀)‖
  rw [flrContractPt_sub, map_smul, norm_smul, flrContractCoeff_def]
  have hv_nn : 0 ≤ R / max d R := div_nonneg hR (le_trans hR (le_max_right d R))
  rw [Real.norm_of_nonneg hv_nn, div_mul_eq_mul_div]
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  · have hm : 0 < max d R := lt_max_of_lt_right hR_pos
    change R * ‖CFC.sqrt S (fhat - f₀)‖ / max d R ≤ R
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hR ((div_le_one hm).mpr (le_max_left d R))

/-- Whenever $R \le \|(\Gamma + \lambda I)^{1/2}(\hat f - f_0)\|$ with $0 < R$, the contracted
point satisfies exact boundary equality $\|(\Gamma + \lambda I)^{1/2}(f - f_0)\| = R$. -/
theorem norm_cfcSqrt_flrContractPt_sub_eq (Γ : H →L[ℝ] H) (lam : ℝ) (fhat f₀ : H) {R : ℝ}
    (hR : 0 < R)
    (hge : R ≤ ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (fhat - f₀)‖) :
    ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) (flrContractPt Γ lam fhat f₀ R - f₀)‖ = R := by
  let S := Γ + lam • (1 : H →L[ℝ] H)
  let d := ‖CFC.sqrt S (fhat - f₀)‖
  have hd_pos : 0 < d := hR.trans_le hge
  rw [flrContractPt_sub, map_smul, norm_smul, flrContractCoeff_def,
    max_eq_left hge, Real.norm_of_nonneg (div_nonneg hR.le hd_pos.le)]
  exact div_mul_cancel₀ R hd_pos.ne'

/-- **Step 1 contraction variational inequality (`manuscript.tex:219-254`)**: for the contracted
point $f = v \hat f + (1 - v) f_0$ and $u = f - f_0$ with $\gamma \ge 0$, $\lambda > 0$, $R > 0$,
and $y_i = \langle f_0, X_i \rangle + \varepsilon_i$, monotonicity of `huberDeriv` and the normal
equation for `flrHuberEstimator` yield
$n^{-1} \sum_i (\psi_\gamma(\varepsilon_i) - \psi_\gamma(\varepsilon_i - \langle X_i, u \rangle))
\langle X_i, u \rangle + \frac{2\lambda}{v} \|u\|^2 \le -2\lambda \langle f_0, u \rangle +
n^{-1} \sum_i \psi_\gamma(\varepsilon_i) \langle X_i, u \rangle$. -/
theorem flr_step1_contraction {Ω : Type*} {n : ℕ} (Γ : H →L[ℝ] H) {γ lam R : ℝ}
    (hγ : 0 ≤ γ) (hlam : 0 < lam) (hR : 0 < R)
    (X : Fin n → Ω → H) (ε y : Fin n → Ω → ℝ) (f₀ : H) (ω : Ω)
    (hy : ∀ i : Fin n, y i ω = ⟪f₀, X i ω⟫_ℝ + ε i ω) :
    let fhat := flrHuberEstimator γ lam X y ω
    let v := flrContractCoeff Γ lam fhat f₀ R
    let u := flrContractPt Γ lam fhat f₀ R - f₀
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ +
      (2 * lam / v) * ‖u‖ ^ 2 ≤
      -(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ := by
  intro fhat v u
  have hv_pos : 0 < v := flrContractCoeff_pos Γ lam fhat f₀ hR
  have hv_le : v ≤ 1 := flrContractCoeff_le_one Γ lam fhat f₀ hR.le
  let f := flrContractPt Γ lam fhat f₀ R
  have hf_eq : f = flrContractPt Γ lam fhat f₀ R := rfl
  have hu_def : u = v • (fhat - f₀) := flrContractPt_sub Γ lam fhat f₀ R
  have hfhat_eq : fhat = f₀ + v⁻¹ • u := by
    rw [hu_def, smul_smul, inv_mul_cancel₀ hv_pos.ne', one_smul, add_sub_cancel]
  have hnorm_eq := flrHuberEstimator_normal_eq hγ hlam X y ω
  have hinner0 :
      ⟪(n : ℝ)⁻¹ • ∑ i : Fin n,
          (-huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ)) • X i ω + (2 * lam) • fhat, u⟫_ℝ = 0 := by
    rw [hnorm_eq, inner_zero_left]
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    sum_inner] at hinner0
  have hsum_fhat :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (-huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ)) * ⟪X i ω, u⟫_ℝ =
        -(2 * lam) * ⟪fhat, u⟫_ℝ := by
    have hterm : ∑ i : Fin n,
        ⟪(-huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ)) • X i ω, u⟫_ℝ =
        ∑ i : Fin n, (-huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ)) * ⟪X i ω, u⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hterm] at hinner0
    linarith
  have hres (i : Fin n) : ε i ω - ⟪X i ω, u⟫_ℝ = y i ω - ⟪X i ω, f⟫_ℝ := by
    rw [hy i, real_inner_comm (X i ω) f₀]
    have huf : ⟪X i ω, u⟫_ℝ = ⟪X i ω, f⟫_ℝ - ⟪X i ω, f₀⟫_ℝ := by
      change ⟪X i ω, f - f₀⟫_ℝ = _
      rw [inner_sub_right]
    linarith
  have hmono (i : Fin n) :
      (huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ) - huberDeriv γ (y i ω - ⟪X i ω, f⟫_ℝ)) *
        ⟪X i ω, u⟫_ℝ ≤ 0 := by
    rcases hv_le.eq_or_lt with hv1 | hv_lt
    · dsimp only [v] at hv1
      have hf_fhat : f = fhat := by
        rw [hf_eq, flrContractPt_def, hv1, sub_self, zero_smul, add_zero, one_smul]
      rw [hf_fhat, sub_self, zero_mul]
    · have h1mv : 0 < 1 - v := sub_pos.mpr hv_lt
      have hdiff_res : (y i ω - ⟪X i ω, fhat⟫_ℝ) - (y i ω - ⟪X i ω, f⟫_ℝ) =
          -(1 - v) * ⟪X i ω, fhat - f₀⟫_ℝ := by
        have hsub : fhat - f = (1 - v) • (fhat - f₀) := sub_flrContractPt Γ lam fhat f₀ R
        have hip : ⟪X i ω, fhat⟫_ℝ - ⟪X i ω, f⟫_ℝ = (1 - v) * ⟪X i ω, fhat - f₀⟫_ℝ := by
          rw [← inner_sub_right, hsub, inner_smul_right]
        linarith
      have hmon := huberDeriv_sub_mul_nonneg γ (y i ω - ⟪X i ω, fhat⟫_ℝ) (y i ω - ⟪X i ω, f⟫_ℝ)
      rw [hdiff_res] at hmon
      have hu_ip : ⟪X i ω, u⟫_ℝ = v * ⟪X i ω, fhat - f₀⟫_ℝ := by
        rw [hu_def, inner_smul_right]
      have hscale :
          (huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ) - huberDeriv γ (y i ω - ⟪X i ω, f⟫_ℝ)) *
            ⟪X i ω, u⟫_ℝ =
          -(v / (1 - v)) *
            ((huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ) - huberDeriv γ (y i ω - ⟪X i ω, f⟫_ℝ)) *
              (-(1 - v) * ⟪X i ω, fhat - f₀⟫_ℝ)) := by
        rw [hu_ip]
        field_simp [h1mv.ne']
      rw [hscale]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hv_pos.le h1mv.le)) hmon
  have hsum_le :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (-huberDeriv γ (y i ω - ⟪X i ω, f⟫_ℝ)) * ⟪X i ω, u⟫_ℝ ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (-huberDeriv γ (y i ω - ⟪X i ω, fhat⟫_ℝ)) * ⟪X i ω, u⟫_ℝ := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    linarith [hmono i]
  have hlhs_decomp :
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (huberDeriv γ (ε i ω) - huberDeriv γ (ε i ω - ⟪X i ω, u⟫_ℝ)) * ⟪X i ω, u⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ i : Fin n, (-huberDeriv γ (y i ω - ⟪X i ω, f⟫_ℝ)) * ⟪X i ω, u⟫_ℝ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hres i]
    ring
  have hfhat_inner :
      -(2 * lam) * ⟪fhat, u⟫_ℝ = -(2 * lam) * ⟪f₀, u⟫_ℝ - (2 * lam / v) * ‖u‖ ^ 2 := by
    nth_rw 1 [hfhat_eq]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  rw [hlhs_decomp]
  linarith [hsum_le, hsum_fhat, hfhat_inner]

end ContractionStep1

/-! ### 2. Assumption (B) saturation, sample covariance, and Step 3 (`manuscript.tex:303-366`) -/

section Step3Upper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Saturation transfer for Assumption (B)**: if $f_0 = \Gamma^r g_0$ with $r \ge 0$ and
$\|g_0\| \le C_B$, then $f_0 = \Gamma^{\check r} g_0'$ with $\check r = \min(r, 1/2)$ and
$\|g_0'\| \le C_B \max(1, \|\Gamma\|^{r - 1/2})$. -/
theorem isFLRAssumpB_saturate {Γ : H →L[ℝ] H} {f₀ : H} {r C_B : ℝ}
    (hB : IsFLRAssumpB Γ f₀ r C_B) (hΓ : 0 ≤ Γ) :
    IsFLRAssumpB Γ f₀ (flrCheckR r) (C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))) := by
  rcases (isFLRAssumpB_def Γ f₀ r C_B).mp hB with ⟨hr, hCB, g₀, hg₀, rfl⟩
  have hmax_ge : (1 : ℝ) ≤ max 1 (‖Γ‖ ^ (r - 1 / 2)) := le_max_left _ _
  have hC_pos : 0 < C_B * max 1 (‖Γ‖ ^ (r - 1 / 2)) := mul_pos hCB (by linarith)
  refine (isFLRAssumpB_def Γ _ _ _).mpr ⟨flrCheckR_nonneg hr, hC_pos, ?_⟩
  rcases le_or_gt r (1 / 2) with hr_le | hr_gt
  · rw [flrCheckR_of_le hr_le]
    refine ⟨g₀, hg₀.trans (le_mul_of_one_le_right hCB.le hmax_ge), rfl⟩
  · rw [flrCheckR_of_ge hr_gt.le]
    refine ⟨Γ.posRpow (r - 1 / 2) g₀, ?_, ?_⟩
    · have hnorm : ‖Γ.posRpow (r - 1 / 2) g₀‖ ≤ ‖Γ.posRpow (r - 1 / 2)‖ * ‖g₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hop : ‖Γ.posRpow (r - 1 / 2)‖ ≤ ‖Γ‖ ^ (r - 1 / 2) :=
        ContinuousLinearMap.opNorm_posRpow_le hΓ (by linarith)
      calc ‖Γ.posRpow (r - 1 / 2) g₀‖
          ≤ ‖Γ‖ ^ (r - 1 / 2) * C_B :=
            hnorm.trans (mul_le_mul hop hg₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C_B * ‖Γ‖ ^ (r - 1 / 2) := mul_comm _ _
        _ ≤ C_B * max 1 (‖Γ‖ ^ (r - 1 / 2)) := mul_le_mul_of_nonneg_left (le_max_right _ _) hCB.le
    · rw [← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.posRpow_add hΓ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)]
      congr 2
      ring

private lemma isHilbertSchmidt_smulRight_inner (x y : H) :
    ((innerSL ℝ x).smulRight y).IsHilbertSchmidt := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  refine ((b.summable_inner_mul_inner x x).mul_right (‖y‖ ^ 2)).congr fun i ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
    real_inner_comm (b i) x, Real.norm_eq_abs, mul_pow, sq_abs, ← sq]

/-- Every finite-rank empirical covariance operator `flrSampleCov X ω` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_flrSampleCov {Ω : Type*} {n : ℕ} (X : Fin n → Ω → H) (ω : Ω) :
    (flrSampleCov X ω).IsHilbertSchmidt := by
  rw [flrSampleCov_def]
  refine (ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun i _ ↦ ?_).smul (n : ℝ)⁻¹
  simpa only [InnerProductSpace.rankOne_def] using
    isHilbertSchmidt_smulRight_inner (X i ω) (X i ω)

/-- Operator-norm bound (, `manuscript.tex:361-365`) for the whitened empirical
covariance operator:
$\|(\Gamma + \lambda I)^{-1/2} \Gamma_n (\Gamma + \lambda I)^{-1/2}\| \le
1 + \|(\Gamma + \lambda I)^{-1/2}(\Gamma_n - \Gamma)\|_{\mathrm{HS}} / \sqrt{\lambda}$. -/
theorem opNorm_invSqrt_sampleCov_invSqrt_le {Ω : Type*} {n : ℕ} {Γ : H →L[ℝ] H}
    (hΓ : 0 ≤ Γ) (hΓ_hs : Γ.IsHilbertSchmidt) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Ω → H) (ω : Ω) :
    ‖(ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        ((flrSampleCov X ω).comp (ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))))‖ ≤
      1 + ((ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
        (flrSampleCov X ω - Γ)).hilbertSchmidtNorm / Real.sqrt lam := by
  let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
  have hdecomp :
      T.comp ((flrSampleCov X ω).comp T) =
        T ∘L Γ ∘L T + T ∘L (flrSampleCov X ω - Γ) ∘L T := by
    rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp, add_sub_cancel]
  rw [hdecomp]
  have h1 := ContinuousLinearMap.opNorm_invSqrt_add_smul_comp_self_invSqrt_le hΓ hlam
  have h2 := ContinuousLinearMap.opNorm_invSqrt_comp_comp_invSqrt_le hΓ hlam
    ((isHilbertSchmidt_flrSampleCov X ω).sub hΓ_hs)
  rw [inv_mul_eq_div] at h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Deterministic pointwise Step 3 upper bound (`manuscript.tex:303-366`): given `0 ≤ Γ`,
`0 < lam`, `IsFLRAssumpB Γ f₀ r C_B`, and a vector `b : Fin n → ℝ` with `∀ i, |b i| ≤ B`
(representing the conditional Huber score biases), the right-hand side of Step 1 is bounded in
magnitude by the regularization bias, empirical bias, and centered noise terms times
$\|(\Gamma + \lambda I)^{1/2} u\|$. -/
theorem flr_step3_upper_pointwise {Ω : Type*} {n : ℕ} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    {lam r C_B B : ℝ} (hlam : 0 < lam) (hB_nn : 0 ≤ B)
    (X : Fin n → Ω → H) (ε : Fin n → Ω → ℝ) (f₀ u : H) (ω : Ω)
    (hAssumpB : IsFLRAssumpB Γ f₀ r C_B) (b : Fin n → ℝ) (hb : ∀ i : Fin n, |b i| ≤ B)
    (γ : ℝ) :
    let C_B_eff := C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let η (i : Fin n) : ℝ := huberDeriv γ (ε i ω) - b i
    |-(2 * lam) * ⟪f₀, u⟫_ℝ +
        (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ| ≤
      (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
        B * Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ +
        ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i • X i ω)‖) *
        ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ := by
  intro C_B_eff T η
  let S := Γ + lam • (1 : H →L[ℝ] H)
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_cov_add_smul hΓ hlam
  have hS_nn : 0 ≤ S := hSsp.nonneg
  let g : H := CFC.sqrt S u
  have hu_eq : T g = u := ContinuousLinearMap.invSqrt_apply_cfcSqrt hSsp u
  rcases (isFLRAssumpB_def Γ f₀ (flrCheckR r) C_B_eff).mp (isFLRAssumpB_saturate hAssumpB hΓ) with
    ⟨hr0, _, g₀, hg₀, hf₀_eq⟩
  have hreg : |-(2 * lam) * ⟪f₀, u⟫_ℝ| ≤
      (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2)) * ‖g‖ := by
    have hsa : (Γ.posRpow (flrCheckR r) : H →ₗ[ℝ] H).IsSymmetric :=
      (ContinuousLinearMap.isSelfAdjoint_posRpow Γ (flrCheckR r)).isSymmetric
    have hip : ⟪f₀, u⟫_ℝ = ⟪g₀, Γ.posRpow (flrCheckR r) u⟫_ℝ := by
      rw [hf₀_eq]
      exact hsa g₀ u
    have hcs : |⟪g₀, Γ.posRpow (flrCheckR r) u⟫_ℝ| ≤ C_B_eff * ‖Γ.posRpow (flrCheckR r) u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg₀ (norm_nonneg _))
    have hpow : lam * ‖Γ.posRpow (flrCheckR r) u‖ =
        lam ^ (flrCheckR r + 1 / 2) *
          ‖(lam ^ (1 / 2 - flrCheckR r)) • Γ.posRpow (flrCheckR r) u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _), ← mul_assoc,
        ← Real.rpow_add hlam, show (flrCheckR r + 1 / 2) + (1 / 2 - flrCheckR r) = 1 by ring,
        Real.rpow_one]
    have hyoung := ContinuousLinearMap.norm_smul_posRpow_le_cfcSqrt_add_smul hΓ hlam hr0
      (flrCheckR_le_half r) u
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * lam), hip]
    calc 2 * lam * |⟪g₀, Γ.posRpow (flrCheckR r) u⟫_ℝ|
        ≤ 2 * (C_B_eff * (lam * ‖Γ.posRpow (flrCheckR r) u‖)) := by nlinarith
      _ = 2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) *
            ‖(lam ^ (1 / 2 - flrCheckR r)) • Γ.posRpow (flrCheckR r) u‖ := by rw [hpow]; ring
      _ ≤ (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2)) * ‖g‖ :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
  have hdecomp :
      (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ i : Fin n, η i * ⟪X i ω, u⟫_ℝ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [η]
    ring
  have hbias_term : |(n : ℝ)⁻¹ * ∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ| ≤
      (B * Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖) * ‖g‖ := by
    have hcs_fin : ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X i ω, u⟫_ℝ|) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsum_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ |⟪X i ω, u⟫_ℝ|)
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, one_mul, sq_abs] at hsum_sq
        rw [mul_pow, inv_pow]
        calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, |⟪X i ω, u⟫_ℝ|) ^ 2
            ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ ^ 2 := by field_simp [hn_pos.ne']
    have hcov_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ ^ 2 =
        ⟪T.comp ((flrSampleCov X ω).comp T) g, g⟫_ℝ := by
      have hsa_T : (T : H →ₗ[ℝ] H).IsSymmetric :=
        (ContinuousLinearMap.isSelfAdjoint_invSqrt S).isSymmetric
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ ^ 2
          = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i ω, u⟫_ℝ * ⟪X i ω, u⟫_ℝ := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq _
        _ = ⟪flrSampleCov X ω u, u⟫_ℝ := (inner_flrSampleCov X ω u u).symm
        _ = ⟪flrSampleCov X ω (T g), T g⟫_ℝ := by rw [hu_eq]
        _ = ⟪T (flrSampleCov X ω (T g)), g⟫_ℝ :=
            (hsa_T.apply_clm (flrSampleCov X ω (T g)) g).symm
        _ = ⟪T.comp ((flrSampleCov X ω).comp T) g, g⟫_ℝ := rfl
    have hcov_le : ⟪T.comp ((flrSampleCov X ω).comp T) g, g⟫_ℝ ≤
        ‖T.comp ((flrSampleCov X ω).comp T)‖ * ‖g‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (T.comp ((flrSampleCov X ω).comp T) g) g
      have h2 := ContinuousLinearMap.le_opNorm (T.comp ((flrSampleCov X ω).comp T)) g
      exact (le_abs_self _).trans
        (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg g) |>.trans_eq (by ring)))
    have hsqrt_le : (n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X i ω, u⟫_ℝ| ≤
        Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ * ‖g‖ := by
      refine (Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).symm.trans_le ?_
      rw [← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_mul (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs_fin.trans (hcov_eq ▸ hcov_le))
    calc |(n : ℝ)⁻¹ * ∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ|
        = (n : ℝ)⁻¹ * |∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |b i| * |⟪X i ω, u⟫_ℝ| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact Finset.sum_le_sum fun i _ ↦ (abs_mul (b i) ⟪X i ω, u⟫_ℝ).le
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, B * |⟪X i ω, u⟫_ℝ| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
      _ = B * ((n : ℝ)⁻¹ * ∑ i : Fin n, |⟪X i ω, u⟫_ℝ|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (B * Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖) * ‖g‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_le hB_nn
  have hnoise_term : |(n : ℝ)⁻¹ * ∑ i : Fin n, η i * ⟪X i ω, u⟫_ℝ| ≤
      ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i • X i ω)‖ * ‖g‖ := by
    have hsa_T : (T : H →ₗ[ℝ] H).IsSymmetric :=
      (ContinuousLinearMap.isSelfAdjoint_invSqrt S).isSymmetric
    have hsum_ip :
        (n : ℝ)⁻¹ * ∑ i : Fin n, η i * ⟪X i ω, u⟫_ℝ =
          ⟪T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i • X i ω), g⟫_ℝ := by
      rw [← ContinuousLinearMap.coe_coe, hsa_T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i • X i ω) g,
        ContinuousLinearMap.coe_coe, hu_eq, inner_smul_left, RCLike.conj_to_real, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hsum_ip]
    exact abs_real_inner_le_norm _ _
  rw [hdecomp]
  calc |-(2 * lam) * ⟪f₀, u⟫_ℝ +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ i : Fin n, η i * ⟪X i ω, u⟫_ℝ)|
      ≤ |-(2 * lam) * ⟪f₀, u⟫_ℝ| +
          (|(n : ℝ)⁻¹ * ∑ i : Fin n, b i * ⟪X i ω, u⟫_ℝ| +
            |(n : ℝ)⁻¹ * ∑ i : Fin n, η i * ⟪X i ω, u⟫_ℝ|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2)) * ‖g‖ +
          ((B * Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖) * ‖g‖ +
            ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i • X i ω)‖ * ‖g‖) :=
        add_le_add hreg (add_le_add hbias_term hnoise_term)
    _ = _ := by ring

private lemma isFLRAssumpD_of_map_eq' {Ω₀ Ω H : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {X : Ω → H} {ε : Ω → ℝ} {κ v_κ : ℝ}
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ) (hX : Measurable X) (hε : AEMeasurable ε P)
    (hmap : P.map (fun ω ↦ (X ω, ε ω)) = P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    IsFLRAssumpD P X ε κ v_κ := by
  rcases (isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD with
    ⟨hκ, hv, hX₀, hint₀, hint_rpow₀, hce0₀, hce_rpow₀⟩
  let f₀ : Ω₀ → H × ℝ := fun ω ↦ (X₀ ω, ε₀ ω)
  let f : Ω → H × ℝ := fun ω ↦ (X ω, ε ω)
  have hf₀ : AEMeasurable f₀ P₀ := hX₀.aemeasurable.prodMk hint₀.aestronglyMeasurable.aemeasurable
  have hf : AEMeasurable f P := hX.aemeasurable.prodMk hε
  have hint : Integrable ε P :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hf).mp
      (hmap.symm ▸ (integrable_map_measure measurable_snd.aestronglyMeasurable hf₀).mpr hint₀)
  have h_rpow_meas : Measurable (fun p : H × ℝ ↦ |p.2| ^ (1 + κ)) :=
    (continuous_abs.measurable.comp measurable_snd).pow_const (1 + κ)
  have hint_rpow : Integrable (fun ω ↦ |ε ω| ^ (1 + κ)) P :=
    (integrable_map_measure h_rpow_meas.aestronglyMeasurable hf).mp
      (hmap.symm ▸ (integrable_map_measure h_rpow_meas.aestronglyMeasurable hf₀).mpr hint_rpow₀)
  have hce0 : P[ε | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hint
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
    rcases hs with ⟨B, hB, rfl⟩
    let S : Set (H × ℝ) := B ×ˢ Set.univ
    have hS : MeasurableSet S := hB.prod MeasurableSet.univ
    have hpre : f ⁻¹' S = X ⁻¹' B := by ext ω; simp [f, S]
    have hpre₀ : f₀ ⁻¹' S = X₀ ⁻¹' B := by ext ω; simp [f₀, S]
    have hs₀ : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] (X₀ ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [show (∫ _ in X ⁻¹' B, (0 : ℝ) ∂P) = 0 by simp, ← hpre,
      ← setIntegral_map hS measurable_snd.aestronglyMeasurable hf, hmap,
      setIntegral_map hS measurable_snd.aestronglyMeasurable hf₀, hpre₀,
      ← setIntegral_condExp hX₀.comap_le hint₀ hs₀]
    exact ((setIntegral_congr_ae (hX₀.comap_le _ hs₀) (hce0₀.mono fun _ hω _ ↦ hω)).trans
      (by simp)).symm
  have hce_rpow :
      P[fun ω ↦ |ε ω| ^ (1 + κ) | MeasurableSpace.comap X inferInstance] ≤ᵐ[P] fun _ ↦ v_κ := by
    by_contra hnot
    let g : Ω → ℝ := fun ω ↦ |ε ω| ^ (1 + κ)
    let g₀ : Ω₀ → ℝ := fun ω ↦ |ε₀ ω| ^ (1 + κ)
    let A : Set Ω := {ω | v_κ < P[g | MeasurableSpace.comap X inferInstance] ω}
    have hA_ne : P A ≠ 0 := fun h0 ↦ hnot (ae_iff.mpr (by simpa [A, not_le] using h0))
    have hA_m : MeasurableSet[MeasurableSpace.comap X inferInstance] A :=
      measurableSet_Ioi.preimage (stronglyMeasurable_condExp
        (m := MeasurableSpace.comap X inferInstance) (μ := P) (f := g)).measurable
    rcases hA_m with ⟨B, hB, hBA⟩
    let S : Set (H × ℝ) := B ×ˢ Set.univ
    have hS : MeasurableSet S := hB.prod MeasurableSet.univ
    have hpre : f ⁻¹' S = A := by rw [← hBA]; ext ω; simp [f, S]
    have hpre₀ : f₀ ⁻¹' S = X₀ ⁻¹' B := by ext ω; simp [f₀, S]
    have hA_gt : P.real A * v_κ <
        ∫ ω in A, P[g | MeasurableSpace.comap X inferInstance] ω ∂P :=
      setIntegral_gt_gt hv.le integrable_condExp.integrableOn hA_ne
    have hA_eq :
        ∫ ω in A, P[g | MeasurableSpace.comap X inferInstance] ω ∂P =
          ∫ ω in X₀ ⁻¹' B, P₀[g₀ | MeasurableSpace.comap X₀ inferInstance] ω ∂P₀ := by
      have hs₀ : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] (X₀ ⁻¹' B) := ⟨B, hB, rfl⟩
      rw [setIntegral_condExp hX.comap_le hint_rpow ⟨B, hB, hBA⟩, ← hpre,
        ← setIntegral_map hS h_rpow_meas.aestronglyMeasurable hf, hmap,
        setIntegral_map hS h_rpow_meas.aestronglyMeasurable hf₀, hpre₀,
        ← setIntegral_condExp hX₀.comap_le hint_rpow₀ hs₀]
    have hP_le :
        ∫ ω in X₀ ⁻¹' B, P₀[g₀ | MeasurableSpace.comap X₀ inferInstance] ω ∂P₀ ≤
          P₀.real (X₀ ⁻¹' B) * v_κ := by
      refine (setIntegral_mono_ae integrable_condExp.integrableOn integrableOn_const
        hce_rpow₀).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
    have hmeas_eq : P₀.real (X₀ ⁻¹' B) = P.real A := by
      simp only [measureReal_def]
      congr 1
      rw [← hpre₀, ← Measure.map_apply_of_aemeasurable hf₀ hS, ← hmap,
        Measure.map_apply_of_aemeasurable hf hS, hpre]
    rw [hmeas_eq] at hP_le
    linarith
  exact (isFLRAssumpD_def P X ε κ v_κ).mpr ⟨hκ, hv, hX, hint, hint_rpow, hce0, hce_rpow⟩

/-- **Step 3 upper bound (`manuscript.tex:303-366`)**: almost everywhere on `P`, uniformly for
all `u : H`, the right-hand side of `flr_step1_contraction` is bounded in magnitude by the
saturated regularization bias, the Huber truncation bias times the whitened sample covariance
norm, and the centered Huber score residual norm, all multiplied by
$\|(\Gamma + \lambda I)^{1/2} u\|$. -/
theorem flr_step3_upper {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [MeasurableSpace H] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {lam γ r C_B κ v_κ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ)
    {X₀ : Ω₀ → H} {ε₀ : Ω₀ → ℝ} {X : Fin n → Ω → H} {ε y : Fin n → Ω → ℝ} {f₀ : H}
    (hS : IsFLRSample P X ε y f₀) (hAssumpB : IsFLRAssumpB Γ f₀ r C_B)
    (hD : IsFLRAssumpD P₀ X₀ ε₀ κ v_κ)
    (hmap : ∀ i : Fin n, P.map (fun ω ↦ (X i ω, ε i ω)) = P₀.map (fun ω ↦ (X₀ ω, ε₀ ω))) :
    let C_B_eff := C_B * max 1 (‖Γ‖ ^ (r - 1 / 2))
    let T := ContinuousLinearMap.invSqrt (Γ + lam • (1 : H →L[ℝ] H))
    let η (i : Fin n) (ω : Ω) : ℝ :=
      huberDeriv γ (ε i ω) -
        P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω
    ∀ᵐ ω ∂P, ∀ u : H,
      |-(2 * lam) * ⟪f₀, u⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ i : Fin n, huberDeriv γ (ε i ω) * ⟪X i ω, u⟫_ℝ| ≤
        (2 * C_B_eff * lam ^ (flrCheckR r + 1 / 2) +
          flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) *
            Real.sqrt ‖T.comp ((flrSampleCov X ω).comp T)‖ +
          ‖T ((n : ℝ)⁻¹ • ∑ i : Fin n, η i ω • X i ω)‖) *
          ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) u‖ := by
  have hX_meas := hS.2.2.1
  have hε_meas := hS.2.2.2.1
  have hbias_ae : ∀ᵐ ω ∂P, ∀ i : Fin n,
      |P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω| ≤
        flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) := by
    rw [ae_all_iff]
    intro i
    have hDi := (isFLRAssumpD_of_map_eq' hD (hX_meas i) (hε_meas i).aemeasurable
      (hmap i)).saturate
    rcases (isFLRAssumpD_def P (X i) (ε i) _ _).mp hDi with
      ⟨hκs, _, _, hintεi, hint_rpowi, hce0i, hce_rpowi⟩
    exact abs_condExp_huberDeriv_ae_le hγ hκs.le hintεi hint_rpowi hce0i hce_rpowi
  have hv_nn : 0 ≤ flrMomentBound κ v_κ * γ ^ (-flrCheckKappa κ) :=
    mul_nonneg (flrMomentBound_nonneg ((isFLRAssumpD_def P₀ X₀ ε₀ κ v_κ).mp hD).2.1.le)
      (Real.rpow_nonneg hγ.le _)
  filter_upwards [hbias_ae] with ω hω u
  exact flr_step3_upper_pointwise hΓ hlam hv_nn X ε f₀ u ω hAssumpB
    (fun i ↦ P[fun ω' ↦ huberDeriv γ (ε i ω') | MeasurableSpace.comap (X i) inferInstance] ω)
    hω γ

end Step3Upper

/-! ### 3. Doubly-truncated lower function `flrSymmTrunc` and population lower bound -/

section TruncatedLower

/-- Smooth doubly-truncated quadratic lower function
$\phi_{\gamma, M}(t) := \min(|t|, \min(\gamma/2, M)) \cdot \min(|t|, M)$, which agrees with
$\min(|t|, M)^2$ when $M \le \gamma/2$ and with $\min(|t|, \gamma/2) \min(|t|, M)$ when
$\gamma/2 \le M$. -/
noncomputable def flrSymmTrunc (γ M t : ℝ) : ℝ :=
  min |t| (min (γ / 2) M) * min |t| M

/-- Definitional formula for `flrSymmTrunc`. -/
theorem flrSymmTrunc_def (γ M t : ℝ) :
    flrSymmTrunc γ M t = min |t| (min (γ / 2) M) * min |t| M := rfl

/-- Nonnegativity of `flrSymmTrunc` for `γ ≥ 0` and `M ≥ 0`. -/
theorem flrSymmTrunc_nonneg {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (t : ℝ) :
    0 ≤ flrSymmTrunc γ M t := by
  rw [flrSymmTrunc_def]
  exact mul_nonneg (le_min (abs_nonneg t) (le_min (by linarith) hM)) (le_min (abs_nonneg t) hM)

/-- Domination by the Huber lower quadratic: `flrSymmTrunc γ M t ≤ min |t| (γ / 2) * |t|`. -/
theorem flrSymmTrunc_le_min_abs_half {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (t : ℝ) :
    flrSymmTrunc γ M t ≤ min |t| (γ / 2) * |t| := by
  rw [flrSymmTrunc_def]
  have h1 : 0 ≤ min |t| (min (γ / 2) M) := le_min (abs_nonneg t) (le_min (by linarith) hM)
  have h2 : min |t| (min (γ / 2) M) ≤ min |t| (γ / 2) :=
    min_le_min_left |t| (min_le_left _ _)
  have h3 : 0 ≤ min |t| M := le_min (abs_nonneg t) hM
  exact mul_le_mul h2 (min_le_left |t| M) h3 (le_min (abs_nonneg t) (by linarith))

/-- Uniform envelope bound `flrSymmTrunc γ M t ≤ min (γ / 2) M * M`. -/
theorem flrSymmTrunc_le_bound {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (t : ℝ) :
    flrSymmTrunc γ M t ≤ min (γ / 2) M * M := by
  rw [flrSymmTrunc_def]
  have h1 : 0 ≤ min |t| (min (γ / 2) M) := le_min (abs_nonneg t) (le_min (by linarith) hM)
  have h3 : 0 ≤ min |t| M := le_min (abs_nonneg t) hM
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _) h3 (le_min (by linarith) hM)

/-- Vanishing at zero: `flrSymmTrunc γ M 0 = 0` for `γ ≥ 0` and `M ≥ 0`. -/
@[simp]
theorem flrSymmTrunc_zero {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) :
    flrSymmTrunc γ M 0 = 0 := by
  rw [flrSymmTrunc_def, abs_zero, min_eq_left (le_min (by linarith) hM), zero_mul]

/-- Evenness of `flrSymmTrunc`. -/
@[simp]
theorem flrSymmTrunc_neg (γ M t : ℝ) : flrSymmTrunc γ M (-t) = flrSymmTrunc γ M t := by
  simp only [flrSymmTrunc_def, abs_neg]

private lemma flrSymmTrunc_aux_mono_lip {c d x y : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ min y c * min y d - min x c * min x d ∧
      min y c * min y d - min x c * min x d ≤ 2 * c * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  have h_le_c : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ c →
      0 ≤ min v c * min v d - min u c * min u d ∧
        min v c * min v d - min u c * min u d ≤ 2 * c * (v - u) := by
    intro u v hu huv hvc
    have hvd : v ≤ d := hvc.trans hcd
    have hud : u ≤ d := (huv.trans hvc).trans hcd
    have huc : u ≤ c := huv.trans hvc
    rw [min_eq_left hvc, min_eq_left hvd, min_eq_left huc, min_eq_left hud]
    refine ⟨by nlinarith, ?_⟩
    have hsum : v + u ≤ 2 * c := by linarith
    have hdiff : 0 ≤ v - u := sub_nonneg.mpr huv
    nlinarith
  have h_ge_c : ∀ u v : ℝ, c ≤ u → u ≤ v →
      0 ≤ min v c * min v d - min u c * min u d ∧
        min v c * min v d - min u c * min u d ≤ 2 * c * (v - u) := by
    intro u v hcu huv
    have hcv : c ≤ v := hcu.trans huv
    rw [min_eq_right hcv, min_eq_right hcu, ← mul_sub]
    have hmd : 0 ≤ min v d - min u d := sub_nonneg.mpr (min_le_min_right d huv)
    have hmd_le : min v d - min u d ≤ v - u := by
      rcases le_total v d with hvd | hdv <;> rcases le_total u d with hud | hdu
      · rw [min_eq_left hvd, min_eq_left hud]
      · rw [min_eq_left hvd, min_eq_right hdu]; linarith
      · rw [min_eq_right hdv, min_eq_left hud]; linarith
      · rw [min_eq_right hdv, min_eq_right hdu, sub_self]; linarith
    exact ⟨mul_nonneg hc hmd, by nlinarith⟩
  rcases le_total y c with hyc | hcy
  · exact h_le_c x y hx hxy hyc
  · rcases le_total c x with hcx | hxc
    · exact h_ge_c x y hcx hxy
    · have h1 := h_le_c x c hx hxc le_rfl
      have h2 := h_ge_c c y le_rfl hcy
      exact ⟨by linarith, by linarith⟩

/-- Global Lipschitz bound for `flrSymmTrunc`:
$|\phi_{\gamma, M}(a) - \phi_{\gamma, M}(b)| \le 2 \min(\gamma/2, M) |a - b|$. -/
theorem abs_flrSymmTrunc_sub_le {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (a b : ℝ) :
    |flrSymmTrunc γ M a - flrSymmTrunc γ M b| ≤ 2 * min (γ / 2) M * |a - b| := by
  let c := min (γ / 2) M
  have hc : 0 ≤ c := le_min (by linarith) hM
  have hcd : c ≤ M := min_le_right _ _
  have hab_diff : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
  rcases le_total |a| |b| with hab | hba
  · have h := flrSymmTrunc_aux_mono_lip hc hcd (abs_nonneg a) hab
    rw [flrSymmTrunc_def, flrSymmTrunc_def, abs_sub_comm, abs_of_nonneg h.1]
    refine h.2.trans ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hab_diff (by positivity)
  · have h := flrSymmTrunc_aux_mono_lip hc hcd (abs_nonneg b) hba
    rw [flrSymmTrunc_def, flrSymmTrunc_def, abs_of_nonneg h.1]
    refine h.2.trans ?_
    rw [← abs_of_nonneg (sub_nonneg.mpr hba)]
    exact mul_le_mul_of_nonneg_left hab_diff (by positivity)

/-- Continuity of `flrSymmTrunc γ M`. -/
theorem continuous_flrSymmTrunc {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) :
    Continuous (flrSymmTrunc γ M) :=
  continuous_iff_continuousAt.2 fun x ↦
    Metric.continuousAt_iff.2 fun ε hε ↦ by
      let L := 2 * min (γ / 2) M + 1
      have hL : 0 < L := by
        have : 0 ≤ min (γ / 2) M := le_min (by linarith) hM
        linarith
      refine ⟨ε / L, div_pos hε hL, fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc |flrSymmTrunc γ M y - flrSymmTrunc γ M x|
          ≤ 2 * min (γ / 2) M * |y - x| := abs_flrSymmTrunc_sub_le hγ hM y x
        _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
        _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Pointwise coercivity bridge from the indicator-truncated function to the Huber score
difference:
$\mathbf{1}_{|e| \le \gamma/2} \phi_{\gamma, M}(t) \le
  (\psi_\gamma(e) - \psi_\gamma(e - t)) t$. -/
theorem indicator_mul_flrSymmTrunc_le_huberDeriv_sub_mul {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (e t : ℝ) :
    (if |e| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M t ≤
      (huberDeriv γ e - huberDeriv γ (e - t)) * t := by
  by_cases he : |e| ≤ γ / 2
  · simp only [he, ↓reduceIte, one_mul]
    exact (flrSymmTrunc_le_min_abs_half hγ hM t).trans
      (min_abs_half_mul_abs_le_huberDeriv_sub_mul hγ he)
  · simp only [he, ↓reduceIte, zero_mul]
    have hmon := huberDeriv_sub_mul_nonneg γ e (e - t)
    simpa only [sub_sub_cancel] using hmon

section ProbTruncated

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrable_inner_pow_four {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [BorelSpace H] {P : Measure Ω} {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A) (u : H) :
    Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4) P := by
  refine ((hA.2.1.inner_const (𝕜 := ℝ) u).integrable_norm_pow (by norm_num)).congr
    (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integrable_inner_pow_two {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [BorelSpace H] {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → H} {C_A : ℝ}
    (hA : IsFLRAssumpA P X₀ C_A) (u : H) :
    Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 2) P := by
  refine ((hA.memLp_two.inner_const (𝕜 := ℝ) u).integrable_norm_pow (by norm_num)).congr
    (ae_of_all P fun ω ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

/-- Under Assumption (A), if $\mathbb{E}[\langle X_0, u \rangle^2] > 0$ for some $u \in H$, then
necessarily $1 \le C_A$. -/
theorem one_le_assumpA_const_of_inner_sq_pos {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → H} {C_A : ℝ} (hA : IsFLRAssumpA P X₀ C_A) {u : H}
    (hpos : 0 < ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P) :
    1 ≤ C_A := by
  have h4_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4) P := integrable_inner_pow_four hA u
  have h2_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 2) P := integrable_inner_pow_two hA u
  let m := ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P
  have hvar_nn : 0 ≤ ∫ ω, (⟪X₀ ω, u⟫_ℝ ^ 2 - m) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (⟪X₀ ω, u⟫_ℝ ^ 2 - m) ^ 2) =
      fun ω ↦ (⟪X₀ ω, u⟫_ℝ ^ 4 - (2 * m) * ⟪X₀ ω, u⟫_ℝ ^ 2) + m ^ 2 := by
    ext ω; ring
  have hsub_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4 - (2 * m) * ⟪X₀ ω, u⟫_ℝ ^ 2) P :=
    h4_int.sub (h2_int.const_mul _)
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub h4_int (h2_int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hvar_nn
  have hm2_le : m ^ 2 ≤ ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P := by dsimp [m] at *; linarith
  have hA4 := hm2_le.trans (hA.integral_inner_pow_four_le u)
  have hCA4 : 1 ≤ C_A ^ 4 := by
    nlinarith [sq_pos_of_pos hpos]
  by_contra hlt
  push Not at hlt
  have : C_A ^ 4 < 1 := pow_lt_one₀ hA.1.le hlt (by norm_num)
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma condExp_indicator_abs_le_ge_three_fourths {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → H} {ε₀ : Ω → ℝ}
    {κ v_κ γ : ℝ} (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hγ_ge : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ) :
    (0 < γ) ∧
      (∀ᵐ ω ∂P, (3 / 4 : ℝ) ≤
        P[fun ω' ↦ if |ε₀ ω'| ≤ γ / 2 then (1 : ℝ) else 0 |
          MeasurableSpace.comap X₀ inferInstance] ω) := by
  have hDs := hD.saturate
  rcases (isFLRAssumpD_def P X₀ ε₀ _ _).mp hDs with
    ⟨hκ, hv, hX₀, hintε, hint_rpow, _, hce_rpow⟩
  set κ' := flrCheckKappa κ
  set v' := flrMomentBound κ v_κ
  have h1κ : 0 < 1 + κ' := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  refine ⟨hγ_pos, ?_⟩
  have hhalf_ge : (4 * v') ^ ((1 + κ')⁻¹) ≤ γ / 2 := by linarith
  have hpow_ge : 4 * v' ≤ (γ / 2) ^ (1 + κ') := by
    have h1 := Real.rpow_le_rpow (by positivity) hhalf_ge h1κ.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1κ.ne', Real.rpow_one] at h1
  have hratio_le : v' * (2 / γ) ^ (1 + κ') ≤ 1 / 4 := by
    have h2 : (2 / γ) ^ (1 + κ') = ((γ / 2) ^ (1 + κ'))⁻¹ := by
      rw [← inv_div γ 2, Real.inv_rpow (by positivity)]
    rw [h2, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    linarith
  let ε₀m := hintε.aestronglyMeasurable.mk ε₀
  have hεm : Measurable ε₀m := hintε.aestronglyMeasurable.measurable_mk
  have hε_ae : ε₀ =ᵐ[P] ε₀m := hintε.aestronglyMeasurable.ae_eq_mk
  let J : Ω → ℝ := fun ω ↦ if γ / 2 < |ε₀ ω| then (1 : ℝ) else 0
  let Jm : Ω → ℝ := fun ω ↦ if γ / 2 < |ε₀m ω| then (1 : ℝ) else 0
  let I : Ω → ℝ := fun ω ↦ if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0
  have hJm_meas : Measurable Jm :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hεm))
      measurable_const measurable_const
  have hJm_int : Integrable Jm P :=
    (integrable_const (1 : ℝ)).mono' hJm_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by dsimp [Jm]; split_ifs <;> norm_num)
  have hJ_int : Integrable J P :=
    hJm_int.congr (hε_ae.symm.mono fun ω hω ↦ by simp [J, Jm, hω])
  have hJ_le : ∀ ω, J ω ≤ (2 / γ) ^ (1 + κ') * |ε₀ ω| ^ (1 + κ') := fun ω ↦ by
    dsimp [J]
    by_cases h : γ / 2 < |ε₀ ω|
    · simp only [h, ↓reduceIte]
      have hpow : (γ / 2) ^ (1 + κ') ≤ |ε₀ ω| ^ (1 + κ') :=
        Real.rpow_le_rpow (by positivity) h.le h1κ.le
      calc (1 : ℝ) = ((2 / γ) * (γ / 2)) ^ (1 + κ') := by
            rw [show (2 / γ) * (γ / 2) = 1 by field_simp [hγ_pos.ne'], Real.one_rpow]
        _ = (2 / γ) ^ (1 + κ') * (γ / 2) ^ (1 + κ') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (2 / γ) ^ (1 + κ') * |ε₀ ω| ^ (1 + κ') :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    · simp only [h, ↓reduceIte]; positivity
  have hJ_ce : P[J | MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ (1 / 4 : ℝ) := by
    have hmono := condExp_mono (m := MeasurableSpace.comap X₀ inferInstance) hJ_int
      (hint_rpow.const_mul ((2 / γ) ^ (1 + κ'))) (ae_of_all P hJ_le)
    have hsmul : P[fun ω ↦ (2 / γ) ^ (1 + κ') * |ε₀ ω| ^ (1 + κ') |
        MeasurableSpace.comap X₀ inferInstance] =ᵐ[P]
        fun ω ↦ (2 / γ) ^ (1 + κ') * P[fun ω' ↦ |ε₀ ω'| ^ (1 + κ') |
          MeasurableSpace.comap X₀ inferInstance] ω := by
      rw [show (fun ω ↦ (2 / γ) ^ (1 + κ') * |ε₀ ω| ^ (1 + κ')) =
        ((2 / γ) ^ (1 + κ')) • fun ω ↦ |ε₀ ω| ^ (1 + κ') from rfl]
      exact condExp_smul _ _ _
    filter_upwards [hmono, hsmul, hce_rpow] with ω hm hs hc
    calc P[J | MeasurableSpace.comap X₀ inferInstance] ω
        ≤ (2 / γ) ^ (1 + κ') * P[fun ω' ↦ |ε₀ ω'| ^ (1 + κ') |
            MeasurableSpace.comap X₀ inferInstance] ω := hm.trans_eq hs
      _ ≤ (2 / γ) ^ (1 + κ') * v' := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ 1 / 4 := by linarith
  have hI_eq : I = fun ω ↦ 1 - J ω := by
    ext ω; dsimp [I, J]
    by_cases h : |ε₀ ω| ≤ γ / 2
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hI_ce : P[I | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P]
      fun ω ↦ 1 - P[J | MeasurableSpace.comap X₀ inferInstance] ω := by
    rw [hI_eq]
    have hsub := condExp_sub (integrable_const (1 : ℝ)) hJ_int
      (MeasurableSpace.comap X₀ inferInstance)
    have h1 := condExp_const (μ := P) (m := MeasurableSpace.comap X₀ inferInstance)
      hX₀.comap_le (1 : ℝ)
    filter_upwards [hsub] with ω hω
    change P[fun ω' ↦ 1 - J ω' | _] ω = _ at hω
    rw [hω, Pi.sub_apply, h1]
  filter_upwards [hI_ce, hJ_ce] with ω hi hj
  change (3 / 4 : ℝ) ≤ P[I | MeasurableSpace.comap X₀ inferInstance] ω
  linarith

omit [CompleteSpace H] in
private lemma integral_indicator_mul_flrSymmTrunc_ge_three_fourths {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → H}
    {ε₀ : Ω → ℝ} {κ v_κ γ M : ℝ} (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hγ_ge : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hM : 0 ≤ M) (u : H) :
    (3 / 4 : ℝ) * ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P ≤
      ∫ ω, (if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by
  obtain ⟨hγ_pos, hce⟩ := condExp_indicator_abs_le_ge_three_fourths hD hγ_ge
  rcases (isFLRAssumpD_def P X₀ ε₀ κ v_κ).mp hD with ⟨_, _, hX₀, hintε, _, _, _⟩
  let I : Ω → ℝ := fun ω ↦ if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0
  let Φ : Ω → ℝ := fun ω ↦ flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ
  have hΦ_m : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] Φ :=
    ((continuous_flrSymmTrunc hγ_pos.le hM).comp
      (continuous_id.inner continuous_const)).measurable.stronglyMeasurable.comp_measurable
      (comap_measurable X₀)
  have hΦ_bdd (ω : Ω) : 0 ≤ Φ ω ∧ Φ ω ≤ min (γ / 2) M * M :=
    ⟨flrSymmTrunc_nonneg hγ_pos.le hM _, flrSymmTrunc_le_bound hγ_pos.le hM _⟩
  have hΦ_int : Integrable Φ P :=
    (integrable_const (min (γ / 2) M * M)).mono' (hΦ_m.mono hX₀.comap_le).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (hΦ_bdd ω).1]; exact (hΦ_bdd ω).2)
  let ε₀m := hintε.aestronglyMeasurable.mk ε₀
  let Im : Ω → ℝ := fun ω ↦ if |ε₀m ω| ≤ γ / 2 then (1 : ℝ) else 0
  have hIm_meas : Measurable Im :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      hintε.aestronglyMeasurable.measurable_mk) measurable_const) measurable_const measurable_const
  have hI_ae : I =ᵐ[P] Im :=
    hintε.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ by dsimp [I, Im]; rw [hω]
  have hI_int : Integrable I P :=
    ((integrable_const (1 : ℝ)).mono' hIm_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by dsimp [Im]; split_ifs <;> norm_num)).congr hI_ae.symm
  have hΦI_int : Integrable (fun ω ↦ Φ ω * I ω) P :=
    (hΦ_int.mono' (hΦ_int.aestronglyMeasurable.mul hI_int.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hΦ_bdd ω).1]
        have hI1 : ‖I ω‖ ≤ 1 := by simp only [Real.norm_eq_abs, I]; split_ifs <;> norm_num
        exact mul_le_of_le_one_right (hΦ_bdd ω).1 hI1))
  have hpull := condExp_mul_of_stronglyMeasurable_left hΦ_m hΦI_int hI_int
  have hint_eq : ∫ ω, I ω * Φ ω ∂P = ∫ ω, Φ ω * I ω ∂P :=
    integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)
  calc (3 / 4 : ℝ) * ∫ ω, Φ ω ∂P
      = ∫ ω, Φ ω * (3 / 4 : ℝ) ∂P := by rw [integral_mul_const, mul_comm]
    _ ≤ ∫ ω, P[fun ω' ↦ Φ ω' * I ω' | MeasurableSpace.comap X₀ inferInstance] ω ∂P := by
        refine integral_mono_ae (hΦ_int.mul_const _) integrable_condExp ?_
        filter_upwards [hpull, hce] with ω hp hc
        change Φ ω * (3 / 4 : ℝ) ≤ P[fun ω' ↦ Φ ω' * I ω' | _] ω
        rw [show (fun ω' ↦ Φ ω' * I ω') = Φ * I from rfl, hp]
        exact mul_le_mul_of_nonneg_left hc (hΦ_bdd ω).1
    _ = ∫ ω, I ω * Φ ω ∂P := by
        rw [integral_condExp hX₀.comap_le, hint_eq]

/-- **Regime I population coercivity lower bound (`M ≤ γ / 2`)**: under Assumptions (A) and (D)
with $\gamma \ge 2 (4 v_{\check\kappa})^{1/(1+\check\kappa)}$ and
$M := 4 C_A^2 R \le \gamma / 2$, any $u \in H$ with $R / \sqrt{2} \le \|\Gamma^{1/2} u\| \le R$
satisfies $\frac{9}{32} R^2 \le \mathbb{E}[\mathbf{1}_{|\varepsilon_0| \le \gamma/2}
\phi_{\gamma, M}(\langle X_0, u \rangle)]$. -/
theorem integral_flrSymmTrunc_indicator_ge_of_le_half {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → H} {ε₀ : Ω → ℝ} {C_A κ v_κ γ R : ℝ}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hγ_ge : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hR : 0 < R) (hM_le : 4 * C_A ^ 2 * R ≤ γ / 2) {u : H}
    (hlo : R / Real.sqrt 2 ≤ ‖CFC.sqrt (centeredCovarianceOperator (P.map X₀)) u‖)
    (hhi : ‖CFC.sqrt (centeredCovarianceOperator (P.map X₀)) u‖ ≤ R) :
    let M := 4 * C_A ^ 2 * R
    (9 / 32 : ℝ) * R ^ 2 ≤
      ∫ ω, (if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by
  intro M
  have hX2 := hA.memLp_two
  have hmean := ((isFLRAssumpA_def P X₀ C_A).mp hA).2.2.1
  have hM_pos : 0 < M := by dsimp [M]; have := hA.1; positivity
  have hm2_eq : ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P =
      ‖CFC.sqrt (centeredCovarianceOperator (P.map X₀)) u‖ ^ 2 :=
    integral_inner_sq_eq_norm_sq_cfcSqrt hX2 hmean u
  have hm2_lo : R ^ 2 / 2 ≤ ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P := by
    rw [hm2_eq]
    have hsq := pow_le_pow_left₀ (by positivity) hlo 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hm2_hi : ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P ≤ R ^ 2 := by
    rw [hm2_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hhi 2
  have hZ4_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4) P := integrable_inner_pow_four hA u
  have hZ2_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 2) P := integrable_inner_pow_two hA u
  have hφ_int : Integrable (fun ω ↦ flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ) P := by
    have hγp : 0 < γ := (condExp_indicator_abs_le_ge_three_fourths hD hγ_ge).1
    exact (integrable_const (min (γ / 2) M * M)).mono'
      (((continuous_flrSymmTrunc hγp.le hM_pos.le).comp
        (continuous_id.inner continuous_const)).comp_aestronglyMeasurable
        hX2.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (flrSymmTrunc_nonneg hγp.le hM_pos.le _)]
        exact flrSymmTrunc_le_bound hγp.le hM_pos.le _)
  have hpt (ω : Ω) :
      ⟪X₀ ω, u⟫_ℝ ^ 2 ≤ flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ + ⟪X₀ ω, u⟫_ℝ ^ 4 / M ^ 2 := by
    rw [flrSymmTrunc_def, min_eq_right hM_le, ← sq]
    by_cases h : |⟪X₀ ω, u⟫_ℝ| ≤ M
    · rw [min_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (div_nonneg (by positivity) (sq_nonneg M))
    · have hgt : M < |⟪X₀ ω, u⟫_ℝ| := lt_of_not_ge h
      have h1 : 1 ≤ ⟪X₀ ω, u⟫_ℝ ^ 2 / M ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hM_pos), ← sq_abs ⟪X₀ ω, u⟫_ℝ]
        exact pow_le_pow_left₀ hM_pos.le hgt.le 2
      have hsq : ⟪X₀ ω, u⟫_ℝ ^ 2 ≤ ⟪X₀ ω, u⟫_ℝ ^ 4 / M ^ 2 := by
        calc ⟪X₀ ω, u⟫_ℝ ^ 2 = ⟪X₀ ω, u⟫_ℝ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ⟪X₀ ω, u⟫_ℝ ^ 2 * (⟪X₀ ω, u⟫_ℝ ^ 2 / M ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ⟪X₀ ω, u⟫_ℝ ^ 4 / M ^ 2 := by ring
      exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hint_le : ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P ≤
      ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P + (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P) / M ^ 2 := by
    rw [← integral_div]
    exact (integral_mono hZ2_int (hφ_int.add (hZ4_int.div_const _)) hpt).trans_eq
      (integral_add hφ_int (hZ4_int.div_const _))
  have htail_le : (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P) / M ^ 2 ≤
      (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P) / 16 := by
    have h4 := hA.integral_inner_pow_four_le u
    have hm2_nn : 0 ≤ ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hC4 : C_A ^ 4 * (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P) ^ 2 ≤
        C_A ^ 4 * (R ^ 2 * ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P) := by
      gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hm2_hi hm2_nn
    rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (by norm_num)]
    calc (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P) * 16
        ≤ (C_A ^ 4 * (R ^ 2 * ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P)) * 16 := by gcongr; exact h4.trans hC4
      _ = (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P) * M ^ 2 := by dsimp [M]; ring
  have hlow : (15 / 32 : ℝ) * R ^ 2 ≤ ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by linarith
  have h34 := integral_indicator_mul_flrSymmTrunc_ge_three_fourths hD hγ_ge hM_pos.le u
  linarith

/-- **General population coercivity lower bound**: under Assumptions (A) and (D) with
$\gamma \ge 2 (4 v_{\check\kappa})^{1/(1+\check\kappa)}$ and $M := 4 C_A^2 R$, any $u \in H$ with
$R / \sqrt{2} \le \|\Gamma^{1/2} u\| \le R$ satisfies
$\frac{27}{4096 C_A^6} \min(R, \gamma) R \le \mathbb{E}[\mathbf{1}_{|\varepsilon_0| \le \gamma/2}
\phi_{\gamma, M}(\langle X_0, u \rangle)]$. -/
theorem integral_flrSymmTrunc_indicator_ge {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → H} {ε₀ : Ω → ℝ} {C_A κ v_κ γ R : ℝ}
    (hA : IsFLRAssumpA P X₀ C_A) (hD : IsFLRAssumpD P X₀ ε₀ κ v_κ)
    (hγ_ge : 2 * (4 * flrMomentBound κ v_κ) ^ ((1 + flrCheckKappa κ)⁻¹) ≤ γ)
    (hR : 0 < R) {u : H}
    (hlo : R / Real.sqrt 2 ≤ ‖CFC.sqrt (centeredCovarianceOperator (P.map X₀)) u‖) :
    let M := 4 * C_A ^ 2 * R
    (27 / 4096 : ℝ) / C_A ^ 6 * min R γ * R ≤
      ∫ ω, (if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by
  intro M
  have hX2 := hA.memLp_two
  have hmean := ((isFLRAssumpA_def P X₀ C_A).mp hA).2.2.1
  have hX₀_meas : Measurable X₀ := ((isFLRAssumpD_def P X₀ ε₀ κ v_κ).mp hD).2.2.1
  have hγ_pos : 0 < γ := (condExp_indicator_abs_le_ge_three_fourths hD hγ_ge).1
  have hM_pos : 0 < M := by dsimp [M]; have := hA.1; positivity
  let m₂ := ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 2 ∂P
  have hm2_eq : m₂ = ‖CFC.sqrt (centeredCovarianceOperator (P.map X₀)) u‖ ^ 2 :=
    integral_inner_sq_eq_norm_sq_cfcSqrt hX2 hmean u
  have hm2_lo : R ^ 2 / 2 ≤ m₂ := by
    rw [hm2_eq]
    have hsq := pow_le_pow_left₀ (by positivity) hlo 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hm2_pos : 0 < m₂ := lt_of_lt_of_le (by positivity) hm2_lo
  have hCA1 : 1 ≤ C_A := one_le_assumpA_const_of_inner_sq_pos hA hm2_pos
  have hZ4_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4) P := integrable_inner_pow_four hA u
  have hZ2_int : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 2) P := integrable_inner_pow_two hA u
  let J_Z : Ω → ℝ := fun ω ↦ if R / 2 ≤ |⟪X₀ ω, u⟫_ℝ| then (1 : ℝ) else 0
  have hJ_meas : Measurable J_Z :=
    Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((continuous_id.inner continuous_const).measurable.comp hX₀_meas)))
      measurable_const measurable_const
  have hJ_int : Integrable J_Z P :=
    (integrable_const (1 : ℝ)).mono' hJ_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by dsimp [J_Z]; split_ifs <;> norm_num)
  let t : ℝ := Real.sqrt (2 * C_A ^ 4 * m₂)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (pow_pos hA.1 4)) hm2_pos)
  have hPZ_pt (ω : Ω) :
      ⟪X₀ ω, u⟫_ℝ ^ 2 ≤ (R / 2) ^ 2 +
        (⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω) := by
    have ham : ⟪X₀ ω, u⟫_ℝ ^ 2 * J_Z ω ≤
        ⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω := by
      have hsq2 := two_mul_le_add_sq (⟪X₀ ω, u⟫_ℝ ^ 2 / t) (t * J_Z ω)
      have hJsq : J_Z ω ^ 2 = J_Z ω := by dsimp [J_Z]; split_ifs <;> norm_num
      have htsq : t ^ 2 = 2 * C_A ^ 4 * m₂ :=
        Real.sq_sqrt (mul_pos (mul_pos two_pos (pow_pos hA.1 4)) hm2_pos).le
      have hl : 2 * (⟪X₀ ω, u⟫_ℝ ^ 2 / t * (t * J_Z ω)) = 2 * (⟪X₀ ω, u⟫_ℝ ^ 2 * J_Z ω) := by
        field_simp [ht_pos.ne']
      have hr : (⟪X₀ ω, u⟫_ℝ ^ 2 / t) ^ 2 + (t * J_Z ω) ^ 2 =
          2 * (⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω) := by
        rw [div_pow, mul_pow, htsq, hJsq]; ring
      linarith
    have hsplit : ⟪X₀ ω, u⟫_ℝ ^ 2 ≤ (R / 2) ^ 2 + ⟪X₀ ω, u⟫_ℝ ^ 2 * J_Z ω := by
      dsimp [J_Z]
      by_cases h : R / 2 ≤ |⟪X₀ ω, u⟫_ℝ|
      · simp only [h, ↓reduceIte, mul_one]; exact le_add_of_nonneg_left (sq_nonneg _)
      · simp only [h, ↓reduceIte, mul_zero, add_zero, ← sq_abs ⟪X₀ ω, u⟫_ℝ]
        exact pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge h).le 2
    linarith
  have hPZ_int : m₂ ≤ (R / 2) ^ 2 +
      ((∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P) / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * ∫ ω, J_Z ω ∂P) := by
    have hrhs2 : Integrable (fun ω ↦ ⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) +
        C_A ^ 4 * m₂ * J_Z ω) P :=
      (hZ4_int.div_const (4 * C_A ^ 4 * m₂)).add (hJ_int.const_mul (C_A ^ 4 * m₂))
    have hrhs : Integrable (fun ω ↦ (R / 2) ^ 2 +
        (⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω)) P :=
      (integrable_const ((R / 2) ^ 2)).add hrhs2
    have hadd1 : ∫ ω, (R / 2) ^ 2 +
          (⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω) ∂P =
        (∫ _ : Ω, (R / 2) ^ 2 ∂P) +
          ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω ∂P :=
      integral_add (integrable_const ((R / 2) ^ 2)) hrhs2
    have hadd2 : ∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) + C_A ^ 4 * m₂ * J_Z ω ∂P =
        (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 / (4 * C_A ^ 4 * m₂) ∂P) + ∫ ω, C_A ^ 4 * m₂ * J_Z ω ∂P :=
      integral_add (hZ4_int.div_const (4 * C_A ^ 4 * m₂)) (hJ_int.const_mul (C_A ^ 4 * m₂))
    have hle := (integral_mono hZ2_int hrhs hPZ_pt).trans_eq hadd1
    rw [hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div,
      integral_const_mul] at hle
    exact hle
  have htail : (∫ ω, ⟪X₀ ω, u⟫_ℝ ^ 4 ∂P) / (4 * C_A ^ 4 * m₂) ≤ m₂ / 4 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hA.1 4)) hm2_pos)]
    have h4 := hA.integral_inner_pow_four_le u
    linarith [h4]
  have hprob : 1 / (4 * C_A ^ 4) ≤ ∫ ω, J_Z ω ∂P := by
    have hr2 : (R / 2) ^ 2 ≤ m₂ / 2 := by linarith [hm2_lo]
    have hm_le : m₂ / 4 ≤ C_A ^ 4 * m₂ * ∫ ω, J_Z ω ∂P := by linarith
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hA.1 4))]
    have hcancel : m₂ * (1 / 4) ≤ m₂ * (C_A ^ 4 * ∫ ω, J_Z ω ∂P) := by linarith
    have := le_of_mul_le_mul_left hcancel hm2_pos
    linarith
  have hM_ge : R / 2 ≤ M := by
    dsimp [M]
    have : 1 ≤ C_A ^ 2 := by nlinarith
    nlinarith
  have htrunc_pt (ω : Ω) :
      (min R γ * R / 4) * J_Z ω ≤ flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ := by
    dsimp [J_Z]
    by_cases h : R / 2 ≤ |⟪X₀ ω, u⟫_ℝ|
    · simp only [h, ↓reduceIte, mul_one]
      rw [flrSymmTrunc_def]
      have h1 : min R γ / 2 ≤ min |⟪X₀ ω, u⟫_ℝ| (min (γ / 2) M) := by
        refine le_min ((div_le_div_of_nonneg_right (min_le_left R γ) (by norm_num)).trans h)
          (le_min ?_ ?_)
        · exact div_le_div_of_nonneg_right (min_le_right R γ) (by norm_num)
        · exact (div_le_div_of_nonneg_right (min_le_left R γ) (by norm_num)).trans hM_ge
      have h2 : R / 2 ≤ min |⟪X₀ ω, u⟫_ℝ| M := le_min h hM_ge
      calc min R γ * R / 4 = (min R γ / 2) * (R / 2) := by ring
        _ ≤ min |⟪X₀ ω, u⟫_ℝ| (min (γ / 2) M) * min |⟪X₀ ω, u⟫_ℝ| M :=
            mul_le_mul h1 h2 (by positivity)
              (le_min (abs_nonneg _) (le_min (by positivity) hM_pos.le))
    · simp only [h, ↓reduceIte, mul_zero]
      exact flrSymmTrunc_nonneg hγ_pos.le hM_pos.le _
  have hφ_int : Integrable (fun ω ↦ flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ) P :=
    (integrable_const (min (γ / 2) M * M)).mono'
      (((continuous_flrSymmTrunc hγ_pos.le hM_pos.le).comp
        (continuous_id.inner continuous_const)).comp_aestronglyMeasurable
        hX2.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (flrSymmTrunc_nonneg hγ_pos.le hM_pos.le _)]
        exact flrSymmTrunc_le_bound hγ_pos.le hM_pos.le _)
  have htrunc_int : (min R γ * R / 4) * (1 / (4 * C_A ^ 4)) ≤
      ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by
    have h1 := mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ min R γ * R / 4)
    have h2 : (min R γ * R / 4) * ∫ ω, J_Z ω ∂P ≤ ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := by
      rw [← integral_const_mul]
      exact integral_mono (hJ_int.const_mul _) hφ_int htrunc_pt
    exact h1.trans h2
  have h34 := integral_indicator_mul_flrSymmTrunc_ge_three_fourths hD hγ_ge hM_pos.le u
  have hCA6 : C_A ^ 4 ≤ C_A ^ 6 := by
    have hC2 : 1 ≤ C_A ^ 2 := by nlinarith
    calc C_A ^ 4 = C_A ^ 4 * 1 := (mul_one _).symm
      _ ≤ C_A ^ 4 * C_A ^ 2 := mul_le_mul_of_nonneg_left hC2 (by positivity)
      _ = C_A ^ 6 := by ring
  have hconst_le : (27 / 4096 : ℝ) / C_A ^ 6 ≤ (3 / 64 : ℝ) / C_A ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmin_nn : 0 ≤ min R γ * R := mul_nonneg (le_min hR.le hγ_pos.le) hR.le
  calc (27 / 4096 : ℝ) / C_A ^ 6 * min R γ * R
      = ((27 / 4096 : ℝ) / C_A ^ 6) * (min R γ * R) := by ring
    _ ≤ ((3 / 64 : ℝ) / C_A ^ 4) * (min R γ * R) :=
        mul_le_mul_of_nonneg_right hconst_le hmin_nn
    _ = (3 / 4 : ℝ) * ((min R γ * R / 4) * (1 / (4 * C_A ^ 4))) := by ring
    _ ≤ (3 / 4 : ℝ) * ∫ ω, flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P :=
        mul_le_mul_of_nonneg_left htrunc_int (by norm_num)
    _ ≤ ∫ ω, (if |ε₀ ω| ≤ γ / 2 then (1 : ℝ) else 0) * flrSymmTrunc γ M ⟪X₀ ω, u⟫_ℝ ∂P := h34

end ProbTruncated

end TruncatedLower

end Papers.arxiv_2409_11053
