module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.RiskModel

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Delage–Ye Moment Ambiguity Set, Optimal Decisions, and `δ`-Correctness

Formalization of the centered-moment Delage–Ye ambiguity set, exact worst-case risk equivalence,
optimal decision sets, and `δ`-correctness criterion in Section 3 of Ahadi
and Paynabar, *Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Centered-moment Delage–Ye ambiguity set**:
   `centeredSecondMoment` and `delageYeSet`, equivalence between the directional second-moment
   bound and the Loewner matrix inequality `centeredSecondMoment_posSemidef_iff`, membership of the
   reference Gaussian `multivariateGaussian_mem_delageYeSet` and shifted point masses
   `dirac_mem_delageYeSet`, and the Mahalanobis characterization `posDef_mean_shift_iff`.
2. **Worst-case expectation reduction**:
   `exists_attains_droRisk` and `sup_expectation_delageYeSet_eq_droRisk`.
3. **Optimal decisions and `δ`-correctness**:
   `optimalDecisions`, `nonempty_optimalDecisions`, `isUniqueOptimalDecision_iff`,
   `IsDeltaCorrect`, `isDeltaCorrect_mono`, `isDeltaCorrect_of_goodEvent`, and the concrete
   `EuclideanSpace ℝ (Fin 2)` joint consistency witness `riskModel_fin_two_witness`.

## Main declarations

- `Papers.arxiv_2610_34493.centeredSecondMoment`, `Papers.arxiv_2610_34493.delageYeSet`,
  `Papers.arxiv_2610_34493.centeredSecondMoment_posSemidef_iff`,
  `Papers.arxiv_2610_34493.multivariateGaussian_mem_delageYeSet`,
  `Papers.arxiv_2610_34493.dirac_mem_delageYeSet`,
  `Papers.arxiv_2610_34493.posDef_mean_shift_iff`.
- `Papers.arxiv_2610_34493.exists_attains_droRisk`,
  `Papers.arxiv_2610_34493.sup_expectation_delageYeSet_eq_droRisk`.
- `Papers.arxiv_2610_34493.optimalDecisions`,
  `Papers.arxiv_2610_34493.nonempty_optimalDecisions`,
  `Papers.arxiv_2610_34493.isUniqueOptimalDecision_iff`,
  `Papers.arxiv_2610_34493.IsDeltaCorrect`, `Papers.arxiv_2610_34493.isDeltaCorrect_mono`,
  `Papers.arxiv_2610_34493.isDeltaCorrect_of_goodEvent`,
  `Papers.arxiv_2610_34493.riskModel_fin_two_witness`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`, Section 3 `\label{sec:model}`):

- `\label{eq:dro-set}` (lines 119–134): `centeredSecondMoment`,
  `centeredSecondMoment_posSemidef_iff`, `delageYeSet`, `mem_delageYeSet_iff`,
  `multivariateGaussian_mem_delageYeSet`, `dirac_mem_delageYeSet`, `posDef_mean_shift_iff`.
- `\label{eq:risk}` (lines 136–152): `exists_attains_droRisk`,
  `sup_expectation_delageYeSet_eq_droRisk`.
- `\label{eq:correctness}` (lines 155–162): `optimalDecisions`, `nonempty_optimalDecisions`,
  `isUniqueOptimalDecision_iff`, `IsDeltaCorrect`, `isDeltaCorrect_mono`,
  `isDeltaCorrect_of_goodEvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2610_34493

/-! ### 1. Centered-Moment Delage–Ye Ambiguity Set -/

section DelageYeSet

/-- Centered second-moment matrix `E_Q[(ξ - μ)(ξ - μ)ᵀ]` of a measure `Q` about `μ`. -/
def centeredSecondMoment {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (Q : Measure (EuclideanSpace ℝ (Fin M))) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ ∫ ξ, (ξ i - μ i) * (ξ j - μ j) ∂Q

theorem centeredSecondMoment_def {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (Q : Measure (EuclideanSpace ℝ (Fin M))) :
    centeredSecondMoment μ Q = Matrix.of fun i j ↦ ∫ ξ, (ξ i - μ i) * (ξ j - μ j) ∂Q := by
  rfl

@[simp, grind =]
theorem centeredSecondMoment_apply {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (Q : Measure (EuclideanSpace ℝ (Fin M))) (i j : Fin M) :
    centeredSecondMoment μ Q i j = ∫ ξ, (ξ i - μ i) * (ξ j - μ j) ∂Q := by
  rfl

private lemma isSelfAdjoint_toEuclideanCLM_sqrt {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := by
  simpa using (CFC.sqrt_nonneg S).isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))

theorem isHermitian_centeredSecondMoment {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (Q : Measure (EuclideanSpace ℝ (Fin M))) :
    (centeredSecondMoment μ Q).IsHermitian := by
  ext i j
  simp [mul_comm]

private lemma memLp_coord_sub {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {Q : Measure (EuclideanSpace ℝ (Fin M))} [IsFiniteMeasure Q] (hQ : MemLp id 2 Q)
    (i : Fin M) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ξ i - μ i) 2 Q := by
  have hi : MemLp (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ξ i) 2 Q :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hQ
  exact hi.sub (memLp_const (μ i))

private lemma dotProduct_centeredSecondMoment_mulVec {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {Q : Measure (EuclideanSpace ℝ (Fin M))} [IsFiniteMeasure Q] (hQ : MemLp id 2 Q)
    (v : EuclideanSpace ℝ (Fin M)) :
    v ⬝ᵥ centeredSecondMoment μ Q *ᵥ v = ∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q := by
  have hint : ∀ i j : Fin M,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin M) ↦
        v i * v j * ((ξ i - μ i) * (ξ j - μ j))) Q :=
    fun i j ↦ ((memLp_coord_sub μ hQ i).integrable_mul (memLp_coord_sub μ hQ j)).const_mul _
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin M),
      ⟪v, ξ - μ⟫_ℝ ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, v i * v j * ((ξ i - μ i) * (ξ j - μ j)) := by
    intro ξ
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, centeredSecondMoment_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- Equivalence between the Loewner matrix inequality `E_Q[(ξ - μ)(ξ - μ)ᵀ] ≼ γ₂ S` and the
directional second-moment bound `E_Q[⟪v, ξ - μ⟫²] ≤ γ₂ (vᵀ S v)` for all `v`. -/
theorem centeredSecondMoment_posSemidef_iff {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    {Q : Measure (EuclideanSpace ℝ (Fin M))} [IsFiniteMeasure Q] (hQ : MemLp id 2 Q)
    (γ₂ : ℝ) :
    (γ₂ • S - centeredSecondMoment μ Q).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin M), (∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q) ≤ γ₂ * (v ⬝ᵥ S *ᵥ v) := by
  have hquad : ∀ v : EuclideanSpace ℝ (Fin M),
      star v.ofLp ⬝ᵥ (γ₂ • S - centeredSecondMoment μ Q) *ᵥ v.ofLp =
        γ₂ * (v ⬝ᵥ S *ᵥ v) - ∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q := by
    intro v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_centeredSecondMoment_mulVec μ hQ v]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ v
    have hv := hpos v.ofLp
    rw [hquad v] at hv
    linarith
  · intro hbound
    refine ⟨(hS.smul (star_trivial γ₂)).sub (isHermitian_centeredSecondMoment μ Q), fun x ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 x
    change 0 ≤ star v.ofLp ⬝ᵥ (γ₂ • S - centeredSecondMoment μ Q) *ᵥ v.ofLp
    rw [hquad v]
    exact sub_nonneg.mpr (hbound v)

/-- Centered-moment Delage–Ye ambiguity set `P_θ^{DY}`: probability measures
`Q` on `ℝ^M` with finite second moments whose mean lies in `{μ + S^{1/2} u : ‖u‖² ≤ γ₁}` and
whose centered second moment about `μ` satisfies `E_Q[(ξ - μ)(ξ - μ)ᵀ] ≼ γ₂ S`. -/
def delageYeSet {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (γ₁ γ₂ : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin M))) :=
  {Q | IsProbabilityMeasure Q ∧
    MemLp id 2 Q ∧
    (∃ u : EuclideanSpace ℝ (Fin M),
      ‖u‖ ^ 2 ≤ γ₁ ∧ (∫ ξ, ξ ∂Q) = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ∧
    (∀ v : EuclideanSpace ℝ (Fin M),
      (∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q) ≤ γ₂ * (v ⬝ᵥ S *ᵥ v))}

theorem delageYeSet_def {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (γ₁ γ₂ : ℝ) :
    delageYeSet μ S γ₁ γ₂ =
      {Q | IsProbabilityMeasure Q ∧
        MemLp id 2 Q ∧
        (∃ u : EuclideanSpace ℝ (Fin M),
          ‖u‖ ^ 2 ≤ γ₁ ∧ (∫ ξ, ξ ∂Q) = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ∧
        (∀ v : EuclideanSpace ℝ (Fin M),
          (∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q) ≤ γ₂ * (v ⬝ᵥ S *ᵥ v))} := by
  rfl

@[simp, grind =]
theorem mem_delageYeSet_iff {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    (S : Matrix (Fin M) (Fin M) ℝ) (γ₁ γ₂ : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin M))) :
    Q ∈ delageYeSet μ S γ₁ γ₂ ↔
      IsProbabilityMeasure Q ∧
      MemLp id 2 Q ∧
      (∃ u : EuclideanSpace ℝ (Fin M),
        ‖u‖ ^ 2 ≤ γ₁ ∧ (∫ ξ, ξ ∂Q) = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ∧
      (∀ v : EuclideanSpace ℝ (Fin M),
        (∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂Q) ≤ γ₂ * (v ⬝ᵥ S *ᵥ v)) := by
  rfl

/-- Matrix Loewner form of membership in `delageYeSet` when `S` is Hermitian. -/
theorem mem_delageYeSet_iff_posSemidef {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian) (γ₁ γ₂ : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin M))) :
    Q ∈ delageYeSet μ S γ₁ γ₂ ↔
      IsProbabilityMeasure Q ∧
      MemLp id 2 Q ∧
      (∃ u : EuclideanSpace ℝ (Fin M),
        ‖u‖ ^ 2 ≤ γ₁ ∧ (∫ ξ, ξ ∂Q) = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ∧
      (γ₂ • S - centeredSecondMoment μ Q).PosSemidef := by
  rw [mem_delageYeSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hQ ↦ and_congr_right fun _ ↦ ?_
  exact (centeredSecondMoment_posSemidef_iff μ hS hQ γ₂).symm

/-- For `S ≽ 0`, `γ₁ > 0`, and `γ₂ ≥ 1`, the nominal Gaussian `N(μ, S)` lies in `delageYeSet`. -/
theorem multivariateGaussian_mem_delageYeSet {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 1 ≤ γ₂) :
    multivariateGaussian μ S ∈ delageYeSet μ S γ₁ γ₂ := by
  refine ⟨inferInstance, IsGaussian.memLp_two_id, ⟨0, by simp [hγ₁.le], by simp⟩, fun v ↦ ?_⟩
  have hmean : (∫ ξ, ⟪v, ξ⟫_ℝ ∂multivariateGaussian μ S) = ⟪v, μ⟫_ℝ := by
    simpa using
      (innerSL ℝ v).integral_comp_id_comm (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
  have hvar : (∫ ξ, ⟪v, ξ - μ⟫_ℝ ^ 2 ∂multivariateGaussian μ S) = v ⬝ᵥ S *ᵥ v := by
    have hsub : (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ⟪v, ξ - μ⟫_ℝ ^ 2) =
        fun ξ ↦ (⟪v, ξ⟫_ℝ - ∫ ξ', ⟪v, ξ'⟫_ℝ ∂multivariateGaussian μ S) ^ 2 := by
      ext ξ
      rw [hmean, inner_sub_right]
    rw [hsub, ← variance_eq_integral (by fun_prop), ← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS v v]
  rw [hvar]
  exact le_mul_of_one_le_left (by simpa [star_trivial] using hS.dotProduct_mulVec_nonneg v.ofLp) hγ₂

/-- For `S ≽ 0`, `‖u‖² ≤ γ₁`, and `γ₁ ≤ γ₂`, the shifted point mass `δ_{μ + S^{1/2} u}` lies in
`delageYeSet`. -/
theorem dirac_mem_delageYeSet {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) {γ₁ γ₂ : ℝ}
    (hγ₂ : γ₁ ≤ γ₂) {u : EuclideanSpace ℝ (Fin M)} (hu : ‖u‖ ^ 2 ≤ γ₁) :
    Measure.dirac (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ∈
      delageYeSet μ S γ₁ γ₂ := by
  let m := μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u
  refine ⟨inferInstance, memLp_dirac (by simp), ⟨u, hu, ?_⟩, fun v ↦ ?_⟩
  · simp
  · rw [integral_dirac (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ⟪v, ξ - μ⟫_ℝ ^ 2) m]
    simp only [m, add_sub_cancel_left]
    set R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hsa : IsSelfAdjoint R := isSelfAdjoint_toEuclideanCLM_sqrt S
    have hadj : ⟪v, R u⟫_ℝ = ⟪R v, u⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
    rw [hadj]
    calc ⟪R v, u⟫_ℝ ^ 2
        ≤ (‖R v‖ * ‖u‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (R v) u) 2
      _ = ‖R v‖ ^ 2 * ‖u‖ ^ 2 := by ring
      _ = projVar S v * ‖u‖ ^ 2 := by rw [projVar_eq_norm_sq_sqrt hS v]
      _ ≤ projVar S v * γ₂ :=
          mul_le_mul_of_nonneg_left (hu.trans hγ₂) (projVar_nonneg hS v)
      _ = γ₂ * (v ⬝ᵥ S *ᵥ v) := by rw [mul_comm, projVar_apply]

/-- Mahalanobis ellipsoid equivalence for positive-definite `S`:
`∃ u, ‖u‖² ≤ γ₁ ∧ m = μ + S^{1/2} u` iff `(m - μ)ᵀ S⁻¹ (m - μ) ≤ γ₁`. -/
theorem posDef_mean_shift_iff {M : ℕ} (μ m : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosDef) (γ₁ : ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin M),
      ‖u‖ ^ 2 ≤ γ₁ ∧ m = μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u) ↔
      (m - μ) ⬝ᵥ (S⁻¹ *ᵥ (m - μ)) ≤ γ₁ := by
  set R : Matrix (Fin M) (Fin M) ℝ := CFC.sqrt S
  have hsq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hR_tr : Rᵀ = R := by
    simpa [Matrix.IsHermitian] using hR_herm
  have hdet : R.det ≠ 0 := by
    intro h0
    have hpos := hS.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (Ne.isUnit hdet)
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (Ne.isUnit hdet)
  have hR_inv_tr : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR_tr]
  have hR_inv_sq : R⁻¹ * R⁻¹ = S⁻¹ := by
    rw [← Matrix.mul_inv_rev, hsq]
  have hnorm_inv : ∀ x : EuclideanSpace ℝ (Fin M),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ x‖ ^ 2 = x ⬝ᵥ (S⁻¹ *ᵥ x) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hmulVec : ((Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ x : EuclideanSpace ℝ (Fin M)) :
        Fin M → ℝ) = R⁻¹ *ᵥ (x : Fin M → ℝ) := by
      simp
    rw [hmulVec]
    nth_rewrite 1 [← Matrix.vecMul_transpose]
    rw [hR_inv_tr, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hR_inv_sq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hsub : ((μ + Matrix.toEuclideanCLM (𝕜 := ℝ) R u : EuclideanSpace ℝ (Fin M)) :
        Fin M → ℝ) - (μ : Fin M → ℝ) =
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) R u : EuclideanSpace ℝ (Fin M)) : Fin M → ℝ) := by
      rw [WithLp.ofLp_add, add_sub_cancel_left]
    have hu_eq : u = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R u) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        hR_inv_mul, map_one, one_apply_eq_self]
    have hnorm_u : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R u)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← hu_eq]
    rw [WithLp.ofLp_sub, hsub]
    rwa [← hnorm_inv, hnorm_u]
  · intro hm
    refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ (m - μ), ?_, ?_⟩
    · rwa [hnorm_inv]
    · rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        hR_mul_inv, map_one, one_apply_eq_self, add_sub_cancel]

end DelageYeSet

/-! ### 2. Worst-Case Expectation Equivalence -/

section WorstCaseEquivalence

private lemma integral_inner_le_droRisk {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) {γ₁ γ₂ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin M))} (hQ : Q ∈ delageYeSet μ S γ₁ γ₂)
    (w : EuclideanSpace ℝ (Fin M)) :
    (∫ ξ, ⟪w, ξ⟫_ℝ ∂Q) ≤ droRisk (Real.sqrt γ₁) μ S w := by
  rcases (mem_delageYeSet_iff μ S γ₁ γ₂ Q).mp hQ with
    ⟨hprob, hmem, ⟨u, hu, hmean⟩, _⟩
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ξ) Q :=
    hmem.integrable one_le_two
  have hexp : (∫ ξ, ⟪w, ξ⟫_ℝ ∂Q) =
      ⟪w, μ⟫_ℝ + ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) u⟫_ℝ := by
    have hcomp := (innerSL ℝ w).integral_comp_id_comm hint
    simp only [coe_innerSL_apply] at hcomp
    rw [hcomp, hmean, inner_add_right]
  set R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hsa : IsSelfAdjoint R := isSelfAdjoint_toEuclideanCLM_sqrt S
  have hadj : ⟪w, R u⟫_ℝ = ⟪R w, u⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
  have hcs : ⟪R w, u⟫_ℝ ≤ Real.sqrt γ₁ * Real.sqrt (projVar S w) := by
    calc ⟪R w, u⟫_ℝ
        ≤ ‖R w‖ * ‖u‖ := real_inner_le_norm (R w) u
      _ = Real.sqrt (‖R w‖ ^ 2) * Real.sqrt (‖u‖ ^ 2) := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (projVar S w) * Real.sqrt γ₁ := by
          rw [projVar_eq_norm_sq_sqrt hS w]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _)
      _ = Real.sqrt γ₁ * Real.sqrt (projVar S w) := mul_comm _ _
  rw [hexp, hadj, droRisk_def, projMean_apply]
  linarith

/-- Attainment of the worst-case linear expectation over `delageYeSet` by a Dirac mass. -/
theorem exists_attains_droRisk {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : max 1 γ₁ ≤ γ₂) (w : EuclideanSpace ℝ (Fin M)) :
    ∃ Q ∈ delageYeSet μ S γ₁ γ₂,
      (∫ ξ, ⟪w, ξ⟫_ℝ ∂Q) = droRisk (Real.sqrt γ₁) μ S w := by
  have hγ₁₂ : γ₁ ≤ γ₂ := le_of_max_le_right hγ₂
  set R := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hsa : IsSelfAdjoint R := isSelfAdjoint_toEuclideanCLM_sqrt S
  rcases eq_or_lt_of_le (projVar_nonneg hS w) with hzero | hpos
  · refine ⟨Measure.dirac (μ + R 0), dirac_mem_delageYeSet μ hS hγ₁₂ (by simp [hγ₁.le]), ?_⟩
    rw [integral_dirac (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ⟪w, ξ⟫_ℝ) _,
      map_zero, add_zero, droRisk_def, projMean_apply, ← hzero, Real.sqrt_zero,
      mul_zero, add_zero]
  · have hnorm_sq : ‖R w‖ ^ 2 = projVar S w := (projVar_eq_norm_sq_sqrt hS w).symm
    have hnorm_pos : 0 < ‖R w‖ := by
      by_contra hle
      have h0 : ‖R w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, sq, mul_zero] at hnorm_sq
      linarith
    let u : EuclideanSpace ℝ (Fin M) := (Real.sqrt γ₁ / ‖R w‖) • R w
    have hu_sq : ‖u‖ ^ 2 ≤ γ₁ := by
      have hcoeff : 0 ≤ Real.sqrt γ₁ / ‖R w‖ := div_nonneg (Real.sqrt_nonneg γ₁) hnorm_pos.le
      rw [norm_smul, Real.norm_of_nonneg hcoeff, div_mul_cancel₀ _ hnorm_pos.ne',
        Real.sq_sqrt hγ₁.le]
    refine ⟨Measure.dirac (μ + R u), dirac_mem_delageYeSet μ hS hγ₁₂ hu_sq, ?_⟩
    rw [integral_dirac (fun ξ : EuclideanSpace ℝ (Fin M) ↦ ⟪w, ξ⟫_ℝ) _, inner_add_right]
    have hadj : ⟪w, R u⟫_ℝ = ⟪R w, u⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
    have hinner : ⟪R w, u⟫_ℝ = Real.sqrt γ₁ * Real.sqrt (projVar S w) := by
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      have hsqrt : Real.sqrt (projVar S w) = ‖R w‖ := by
        rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hsqrt, sq]
      field_simp [hnorm_pos.ne']
    rw [hadj, hinner, droRisk_def, projMean_apply]

/-- Worst-case linear expectation over `delageYeSet μ S γ₁ γ₂` equals `droRisk (√γ₁) μ S w`. -/
theorem sup_expectation_delageYeSet_eq_droRisk {M : ℕ} (μ : EuclideanSpace ℝ (Fin M))
    {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosSemidef) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : max 1 γ₁ ≤ γ₂) (w : EuclideanSpace ℝ (Fin M)) :
    sSup {r | ∃ Q ∈ delageYeSet μ S γ₁ γ₂, r = ∫ ξ, ⟪w, ξ⟫_ℝ ∂Q} =
      droRisk (Real.sqrt γ₁) μ S w := by
  let E : Set ℝ := {r | ∃ Q ∈ delageYeSet μ S γ₁ γ₂, r = ∫ ξ, ⟪w, ξ⟫_ℝ ∂Q}
  obtain ⟨Q₀, hQ₀_mem, hQ₀_eq⟩ := exists_attains_droRisk μ hS hγ₁ hγ₂ w
  have hmem : droRisk (Real.sqrt γ₁) μ S w ∈ E := ⟨Q₀, hQ₀_mem, hQ₀_eq.symm⟩
  have hbdd : BddAbove E := by
    refine ⟨droRisk (Real.sqrt γ₁) μ S w, ?_⟩
    rintro r ⟨Q, hQ, rfl⟩
    exact integral_inner_le_droRisk μ hS hQ w
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun r ⟨Q, hQ, hr⟩ ↦
    hr ▸ integral_inner_le_droRisk μ hS hQ w) (le_csSup hbdd hmem)

end WorstCaseEquivalence

/-! ### 3. Optimal Decisions and `δ`-Correctness -/

section OptimalDecisionsAndCorrectness

/-- Set of risk-minimizing decisions `arg min_{x ∈ X} R_θ(x)` under parameter `θ = (μ, S)`. -/
def optimalDecisions {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) : Set X :=
  {x | ∀ z, droRisk c θ.1 θ.2 (φX x) ≤ droRisk c θ.1 θ.2 (φX z)}

theorem optimalDecisions_def {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    optimalDecisions c φX θ =
      {x | ∀ z, droRisk c θ.1 θ.2 (φX x) ≤ droRisk c θ.1 θ.2 (φX z)} := by
  rfl

@[simp, grind =]
theorem mem_optimalDecisions_iff {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x : X) :
    x ∈ optimalDecisions c φX θ ↔
      ∀ z, droRisk c θ.1 θ.2 (φX x) ≤ droRisk c θ.1 θ.2 (φX z) := by
  rfl

/-- Every finite nonempty decision set admits at least one risk-minimizing decision. -/
theorem nonempty_optimalDecisions {M : ℕ} {X : Type*} [Finite X] [Nonempty X] (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) :
    (optimalDecisions c φX θ).Nonempty := by
  have := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ :=
    Finset.univ.exists_min_image (fun x ↦ droRisk c θ.1 θ.2 (φX x)) Finset.univ_nonempty
  exact ⟨x, fun z ↦ hx z (Finset.mem_univ z)⟩

/-- Unique optimality characterization: `optimalDecisions c φX θ = {x₀}` iff `x₀` has strictly
smaller risk than every distinct decision `z ≠ x₀`. -/
theorem isUniqueOptimalDecision_iff {M : ℕ} {X : Type*} (c : ℝ)
    (φX : X → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) (x₀ : X) :
    optimalDecisions c φX θ = {x₀} ↔
      ∀ z, z ≠ x₀ → droRisk c θ.1 θ.2 (φX x₀) < droRisk c θ.1 θ.2 (φX z) := by
  constructor
  · intro h z hz
    have hx₀ : x₀ ∈ optimalDecisions c φX θ := by
      rw [h]
      exact Set.mem_singleton x₀
    by_contra hle
    have hze : droRisk c θ.1 θ.2 (φX z) ≤ droRisk c θ.1 θ.2 (φX x₀) := not_lt.mp hle
    have hz_opt : z ∈ optimalDecisions c φX θ :=
      fun w ↦ hze.trans (hx₀ w)
    rw [h, Set.mem_singleton_iff] at hz_opt
    exact hz hz_opt
  · intro h
    ext y
    rw [Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hy_ne
      have hlt := h y hy_ne
      have hle := hy x₀
      exact absurd hlt (not_lt.mpr hle)
    · intro hy
      rw [hy]
      intro z
      rcases eq_or_ne z x₀ with rfl | hz
      · exact le_rfl
      · exact (h z hz).le

/-- A decision rule `rule : Ω → Option X` (with `none` denoting unresolved `⊥`) is `δ`-correct
over parameter class `Θ` if for every `θ ∈ Θ`, the probability of returning a non-optimal
decision is at most `δ`. -/
def IsDeltaCorrect {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    (P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (c : ℝ) (φX : X → EuclideanSpace ℝ (Fin M))
    (rule : Ω → Option X) (δ : ℝ) : Prop :=
  ∀ θ ∈ Θ, (P θ).real {ω | ∃ x, rule ω = some x ∧ x ∉ optimalDecisions c φX θ} ≤ δ

theorem isDeltaCorrect_def {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    (P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (c : ℝ) (φX : X → EuclideanSpace ℝ (Fin M))
    (rule : Ω → Option X) (δ : ℝ) :
    IsDeltaCorrect P Θ c φX rule δ =
      ∀ θ ∈ Θ, (P θ).real {ω | ∃ x, rule ω = some x ∧ x ∉ optimalDecisions c φX θ} ≤ δ := by
  rfl

@[simp, grind =]
theorem isDeltaCorrect_iff {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    (P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (c : ℝ) (φX : X → EuclideanSpace ℝ (Fin M))
    (rule : Ω → Option X) (δ : ℝ) :
    IsDeltaCorrect P Θ c φX rule δ ↔
      ∀ θ ∈ Θ, (P θ).real {ω | ∃ x, rule ω = some x ∧ x ∉ optimalDecisions c φX θ} ≤ δ := by
  rfl

/-- Monotonicity of `IsDeltaCorrect` in the error tolerance `δ`. -/
theorem isDeltaCorrect_mono {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω → Option X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : IsDeltaCorrect P Θ c φX rule δ₁) :
    IsDeltaCorrect P Θ c φX rule δ₂ :=
  fun θ hθ ↦ (h θ hθ).trans hδ

/-- Antitonicity of `IsDeltaCorrect` under shrinking the parameter class `Θ`. -/
theorem isDeltaCorrect_of_subset {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    {Θ₁ Θ₂ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hΘ : Θ₁ ⊆ Θ₂) {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω → Option X} {δ : ℝ}
    (h : IsDeltaCorrect P Θ₂ c φX rule δ) :
    IsDeltaCorrect P Θ₁ c φX rule δ :=
  fun θ hθ ↦ h θ (hΘ hθ)

/-- A rule that always abstains (`none`) is `δ`-correct for every `δ ≥ 0`. -/
theorem isDeltaCorrect_const_none {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    (P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω)
    (Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ))
    (c : ℝ) (φX : X → EuclideanSpace ℝ (Fin M)) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaCorrect P Θ c φX (fun _ ↦ none) δ := by
  intro θ _
  simpa using hδ

/-- Soundness reduction for `IsDeltaCorrect`: if on a high-probability good event `G θ`
(with `(P θ).real (G θ)ᶜ ≤ δ`) any resolved output of `rule` belongs to `optimalDecisions`,
then `rule` is `δ`-correct. -/
theorem isDeltaCorrect_of_goodEvent {M : ℕ} {Ω X : Type*} [MeasurableSpace Ω]
    {P : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Measure Ω}
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hfin : ∀ θ ∈ Θ, IsFiniteMeasure (P θ))
    {c : ℝ} {φX : X → EuclideanSpace ℝ (Fin M)}
    {rule : Ω → Option X} {δ : ℝ}
    (G : (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ) → Set Ω)
    (hcov : ∀ θ ∈ Θ, (P θ).real (G θ)ᶜ ≤ δ)
    (hsound : ∀ θ ∈ Θ, ∀ ω ∈ G θ, ∀ x, rule ω = some x → x ∈ optimalDecisions c φX θ) :
    IsDeltaCorrect P Θ c φX rule δ := by
  intro θ hθ
  have : IsFiniteMeasure (P θ) := hfin θ hθ
  have hsub : {ω | ∃ x, rule ω = some x ∧ x ∉ optimalDecisions c φX θ} ⊆ (G θ)ᶜ := by
    rintro ω ⟨x, hrule, hx⟩ hG
    exact hx (hsound θ hθ ω hG x hrule)
  exact (measureReal_mono hsub (measure_ne_top (P θ) (G θ)ᶜ)).trans (hcov θ hθ)

end OptimalDecisionsAndCorrectness

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying joint consistency of `projMean`,
`projVar`, `queryLaw`, `centeredSecondMoment`, `delageYeSet`, `droRisk`, `optimalDecisions`,
and `IsDeltaCorrect` on a positive-definite Gaussian model. -/
theorem riskModel_fin_two_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    S.PosDef ∧
      queryMean φ μ 0 = 0 ∧
      queryVar φ S 0 = 1 ∧
      multivariateGaussian μ S ∈ delageYeSet μ S 1 1 ∧
      ((1 : ℝ) • S - centeredSecondMoment μ (multivariateGaussian μ S)).PosSemidef ∧
      optimalDecisions 1 φ (μ, S) = {0} ∧
      IsDeltaCorrect (fun θ ↦ multivariateGaussian θ.1 θ.2) {(μ, S)} 1 φ
        (fun _ ↦ some 0) 0 := by
  intro μ S φ
  have hS_pd : S.PosDef := Matrix.PosDef.one
  have hS_psd : S.PosSemidef := hS_pd.posSemidef
  have hmean0 : queryMean φ μ 0 = 0 := by
    simp only [queryMean_apply, φ, μ]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hvar0 : queryVar φ S 0 = 1 := by
    simp [queryVar_apply, φ, S]
  have hrisk0 : droRisk 1 μ S (φ 0) = 1 := by
    rw [droRisk_def, ← queryMean_def, ← queryVar_def, hmean0, hvar0]
    norm_num
  have hrisk1 : droRisk 1 μ S (φ 1) = 2 := by
    have hm1 : projMean μ (φ 1) = 1 := by
      simp only [projMean_apply, φ, μ]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hv1 : projVar S (φ 1) = 1 := by
      simp [projVar_apply, φ, S]
    rw [droRisk_def, hm1, hv1]
    norm_num
  have hopt : optimalDecisions 1 φ (μ, S) = {0} := by
    rw [isUniqueOptimalDecision_iff]
    intro z hz
    fin_cases z
    · exact absurd rfl hz
    · change droRisk 1 μ S (φ 0) < droRisk 1 μ S (φ 1)
      rw [hrisk0, hrisk1]
      norm_num
  have hgauss_mem : multivariateGaussian μ S ∈ delageYeSet μ S 1 1 :=
    multivariateGaussian_mem_delageYeSet μ hS_psd zero_lt_one le_rfl
  refine ⟨hS_pd, hmean0, hvar0, hgauss_mem, ?_, hopt, ?_⟩
  · have hcov := (mem_delageYeSet_iff_posSemidef μ hS_psd.isHermitian 1 1
      (multivariateGaussian μ S)).mp hgauss_mem
    simpa using hcov.2.2.2
  · intro θ hθ
    rw [Set.mem_singleton_iff] at hθ
    subst hθ
    have hempty : {ω : EuclideanSpace ℝ (Fin 2) |
        ∃ x : Fin 2, (some (0 : Fin 2)) = some x ∧ x ∉ optimalDecisions 1 φ (μ, S)} = ∅ := by
      ext ω
      simp [hopt]
    rw [hempty, measureReal_empty]

end NonVacuityWitness

end Papers.arxiv_2610_34493
