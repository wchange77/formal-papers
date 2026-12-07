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

public import Papers.arxiv_2410_05567.LinearRegression

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Algebraic Decompositions (S.22)--(S.23) and Joint Non-Vacuity of Assumption 1

Exact finite-sample algebraic decompositions for the OLS $t$-statistic (`olsTStat_eq_decomp`,
`(S.22)`) and the local-alternative shift (`beta_div_olsStdErr_eq_decomp`, `(S.23)`), together with
active `[Nontrivial]` joint-nonvacuity witnesses (`exists_nontrivial_regularityConditions_witness`,
`exists_correlated_regularityConditions_witness`) verifying that every hypothesis of
`RegularityConditions` (Assumption 1) holds simultaneously for both i.i.d. and genuinely correlated
($V_n = V_{1, \rho_0} \neq I_n$) Gaussian error structures.

## Main declarations

- `inv_gramMatrix_mul_cfcSqrt`, `colProjMatrix_mul_cfcSqrt`, `olsSigmaHatSq_mulVec_add`,
  `olsObjective_multipleOlsEstimate_eq_dotProduct`: whitening invariance of projections and
  residuals.
- `olsTStat_eq_decomp`: equation `(S.22)` decomposing $T_j$ in terms of $(Z, u_j, v)$.
- `beta_div_olsStdErr_eq_decomp`: equation `(S.23)` decomposing $\beta_j / L_j$ in terms of
  $(h, Z, u_j, v, \delta)$.
- `exists_nontrivial_regularityConditions_witness`: active `[Nontrivial]` Rademacher--Gaussian
  witness inhabiting every field of `RegularityConditions`.
- `exists_correlated_regularityConditions_witness`: active `[Nontrivial]` Rademacher--Gaussian
  witness inhabiting every field of `RegularityConditions` jointly with Gaussian error law and
  non-identity exchangeable correlation $V_n = V_{1, \rho_0} \neq I_n$.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Theorem 2.1 proof & `(S.22)`
- Theorem 3.1 proof & `(S.23)`

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixDecomp {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

section AlgebraicDecompositions

/-- When $X = Z \Sigma^{1/2}$ with $\Sigma \succ 0$ and $Z^\top Z$ invertible,
`gramMatrix X` is invertible with `(Xᵀ X)⁻¹ = Σ⁻¹/² (Zᵀ Z)⁻¹ Σ⁻¹/²`. -/
lemma inv_gramMatrix_mul_cfcSqrt {n d : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ}
    {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) :
    (ProbabilityTheory.gramMatrix (Z * CFC.sqrt SigmaX))⁻¹ =
      (CFC.sqrt SigmaX)⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * (CFC.sqrt SigmaX)⁻¹ := by
  set S := CFC.sqrt SigmaX
  have hS_posDef : S.PosDef := hSigma.posDef_cfc_sqrt
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_posDef.isHermitian.eq]
  have hS_unit : IsUnit S := hS_posDef.isUnit
  have hG_eq :
      ProbabilityTheory.gramMatrix (Z * S) = S * ProbabilityTheory.gramMatrix Z * S := by
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.transpose_mul, hS_sym, Matrix.mul_assoc]
  have hG_unit : IsUnit (S * ProbabilityTheory.gramMatrix Z * S) := (hS_unit.mul hZ).mul hS_unit
  rw [hG_eq]
  refine Matrix.inv_eq_right_inv ?_
  have hmul_Z : ProbabilityTheory.gramMatrix Z * (ProbabilityTheory.gramMatrix Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ)
  calc
    (S * ProbabilityTheory.gramMatrix Z * S) *
        (S⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * S⁻¹)
        = S * (ProbabilityTheory.gramMatrix Z * ((S * S⁻¹) *
            (ProbabilityTheory.gramMatrix Z)⁻¹)) * S⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = S * (ProbabilityTheory.gramMatrix Z * (ProbabilityTheory.gramMatrix Z)⁻¹) * S⁻¹ := by
          rw [hSigma.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.one_mul]
    _ = S * S⁻¹ := by rw [hmul_Z, Matrix.mul_one]
    _ = 1 := hSigma.cfc_sqrt_mul_inv_cfc_sqrt

/-- Under $X = Z \Sigma^{1/2}$ ($\Sigma \succ 0$) and invertible $Z^\top Z$, the column-space
projection satisfies $P_X = P_Z$. -/
lemma colProjMatrix_mul_cfcSqrt {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) :
    colProjMatrix (Z * CFC.sqrt SigmaX) = colProjMatrix Z := by
  set S := CFC.sqrt SigmaX
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hSigma.posDef_cfc_sqrt.isHermitian.eq]
  rw [colProjMatrix_def, inv_gramMatrix_mul_cfcSqrt hSigma hZ, Matrix.transpose_mul, hS_sym,
    colProjMatrix_def]
  calc
    (Z * S) * (S⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * S⁻¹) * (S * Zᵀ)
        = Z * ((S * S⁻¹) * (ProbabilityTheory.gramMatrix Z)⁻¹ * (S⁻¹ * S)) * Zᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ := by
          rw [hSigma.cfc_sqrt_mul_inv_cfc_sqrt, hSigma.inv_cfc_sqrt_mul_cfc_sqrt,
            Matrix.one_mul, Matrix.mul_one]

/-- When $X^\top X$ is invertible, adding $X \beta$ to $y$ shifts $\widehat{\beta}$ by $\beta$
and leaves $\widehat{\sigma}^2$ unchanged. -/
lemma olsSigmaHatSq_mulVec_add {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X)) (β : Fin d → ℝ) (ε : Fin n → ℝ) :
    olsSigmaHatSq X (X *ᵥ β + ε) = olsSigmaHatSq X ε := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hres : ∀ i : Fin n,
      ProbabilityTheory.multipleOlsResidual X (X *ᵥ β + ε) i =
        ProbabilityTheory.multipleOlsResidual X ε i := fun i ↦ by
    rw [ProbabilityTheory.multipleOlsResidual_apply, ProbabilityTheory.multipleOlsResidual_apply,
      ProbabilityTheory.multipleOlsEstimate_mulVec_add hdet β ε, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    ring
  simp only [olsSigmaHatSq_def, ProbabilityTheory.olsObjective_multipleOlsEstimate, hres]

/-- Orthogonal residual quadratic form identity: when $X^\top X$ is invertible,
`olsObjective X ε (multipleOlsEstimate X ε) = ε ⬝ᵥ ((1 - colProjMatrix X) *ᵥ ε)`. -/
lemma olsObjective_multipleOlsEstimate_eq_dotProduct {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X)) (ε : Fin n → ℝ) :
    ProbabilityTheory.olsObjective X ε (ProbabilityTheory.multipleOlsEstimate X ε) =
      ε ⬝ᵥ ((1 - colProjMatrix X) *ᵥ ε) := by
  have hdet : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hfull : Function.Injective X.mulVec :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mp hdet
  have horth : Xᵀ *ᵥ ProbabilityTheory.multipleOlsResidual X ε = 0 :=
    ProbabilityTheory.transpose_mulVec_multipleOlsResidual hdet ε
  have hfit : X *ᵥ ProbabilityTheory.multipleOlsEstimate X ε = colProjMatrix X *ᵥ ε := by
    rw [ProbabilityTheory.multipleOlsEstimate_def, colProjMatrix_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hres : ProbabilityTheory.multipleOlsResidual X ε = (1 - colProjMatrix X) *ᵥ ε := by
    ext i
    rw [ProbabilityTheory.multipleOlsResidual_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, hfit]
  rw [ProbabilityTheory.olsObjective_multipleOlsEstimate]
  have h0 : (X *ᵥ ProbabilityTheory.multipleOlsEstimate X ε) ⬝ᵥ
      ProbabilityTheory.multipleOlsResidual X ε = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, horth, dotProduct_zero]
  calc
    ∑ i : Fin n, ProbabilityTheory.multipleOlsResidual X ε i ^ 2
        = ProbabilityTheory.multipleOlsResidual X ε ⬝ᵥ
            ProbabilityTheory.multipleOlsResidual X ε := by simp [dotProduct, sq]
    _ = (ε - X *ᵥ ProbabilityTheory.multipleOlsEstimate X ε) ⬝ᵥ
            ProbabilityTheory.multipleOlsResidual X ε := rfl
    _ = ε ⬝ᵥ ProbabilityTheory.multipleOlsResidual X ε -
          (X *ᵥ ProbabilityTheory.multipleOlsEstimate X ε) ⬝ᵥ
            ProbabilityTheory.multipleOlsResidual X ε := sub_dotProduct _ _ _
    _ = ε ⬝ᵥ ProbabilityTheory.multipleOlsResidual X ε := by rw [h0, sub_zero]
    _ = ε ⬝ᵥ ((1 - colProjMatrix X) *ᵥ ε) := by rw [hres]

private lemma whitened_ols_core {n d : ℕ}
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) {ε : Fin n → ℝ} (hε : ε ≠ 0)
    (β : Fin d → ℝ) (j : Fin d)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : Fin n → ℝ} {u : Fin d → ℝ} {v : Fin n → ℝ}
    (hX : X = Z * CFC.sqrt SigmaX) (hy : y = X *ᵥ β + ε)
    (hu : u = unitCovariateDir SigmaX j) (hv : v = selfNormErrorVec ε) :
    IsUnit (ProbabilityTheory.gramMatrix X) ∧
      0 < SigmaX⁻¹ j j ∧
      0 < ‖WithLp.toLp 2 ε‖ ∧
      0 < u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u) ∧
      ProbabilityTheory.multipleOlsEstimate X y j - β j =
        Real.sqrt (SigmaX⁻¹ j j) * ‖WithLp.toLp 2 ε‖ *
          (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ v))) ∧
      (ProbabilityTheory.gramMatrix X)⁻¹ j j =
        SigmaX⁻¹ j j * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) ∧
      olsSigmaHatSq X y =
        ‖WithLp.toLp 2 ε‖ ^ 2 / ((n : ℝ) - d) * (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) := by
  subst hy
  subst hX
  subst hu
  subst hv
  set X := Z * CFC.sqrt SigmaX
  set y := X *ᵥ β + ε
  set u := unitCovariateDir SigmaX j
  set v := selfNormErrorVec ε
  set S := CFC.sqrt SigmaX
  have hS_posDef : S.PosDef := hSigma.posDef_cfc_sqrt
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_posDef.isHermitian.eq]
  have hX_gram : ProbabilityTheory.gramMatrix X = S * ProbabilityTheory.gramMatrix Z * S := by
    simp only [X, S, ProbabilityTheory.gramMatrix_def, Matrix.transpose_mul, hS_sym,
      Matrix.mul_assoc]
  have hX_unit : IsUnit (ProbabilityTheory.gramMatrix X) := by
    rw [hX_gram]; exact (hS_posDef.isUnit.mul hZ).mul hS_posDef.isUnit
  have hX_det : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX_unit
  have hβ_diff : ProbabilityTheory.multipleOlsEstimate X y j - β j =
      (S⁻¹ *ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ ε))) j := by
    rw [ProbabilityTheory.multipleOlsEstimate_mulVec_add hX_det β ε, Pi.add_apply,
      add_sub_cancel_left, ProbabilityTheory.multipleOlsEstimate_def,
      inv_gramMatrix_mul_cfcSqrt hSigma hZ]
    have hXt : Xᵀ = S * Zᵀ := by rw [Matrix.transpose_mul, hS_sym]
    rw [hXt]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [show S⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * S⁻¹ * S =
        S⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * (S⁻¹ * S) by simp only [Matrix.mul_assoc],
      hSigma.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.mul_one]
  have h_eSigma : 0 < SigmaX⁻¹ j j := by
    simpa only [star_trivial, basisVec_dotProduct_matrix_mulVec_basisVec] using
      hSigma.inv.dotProduct_mulVec_pos (basisVec_ne_zero j)
  have hc_pos : 0 < Real.sqrt (SigmaX⁻¹ j j) := Real.sqrt_pos.mpr h_eSigma
  have hn_eps_pos : 0 < ‖WithLp.toLp 2 ε‖ := by
    rw [norm_pos_iff]
    intro h0; apply hε; ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h0
  have hε_eq : ε = ‖WithLp.toLp 2 ε‖ • v := by
    rw [show v = selfNormErrorVec ε from rfl, selfNormErrorVec_def, smul_smul,
      mul_inv_cancel₀ hn_eps_pos.ne', one_smul]
  have hSinv_sym : S⁻¹ᵀ = S⁻¹ := hSigma.inv_cfc_sqrt_transpose
  have hu_eq : S⁻¹ *ᵥ basisVec d j = Real.sqrt (SigmaX⁻¹ j j) • u := by
    rw [show u = unitCovariateDir SigmaX j from rfl, unitCovariateDir_def, smul_smul,
      mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hnum_eq : ProbabilityTheory.multipleOlsEstimate X y j - β j =
      Real.sqrt (SigmaX⁻¹ j j) * ‖WithLp.toLp 2 ε‖ *
        (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ v))) := by
    have hrow : (S⁻¹ *ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ ε))) j =
        basisVec d j ⬝ᵥ (S⁻¹ *ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ ε))) :=
      (dotProduct_basisVec_left j _).symm
    rw [hβ_diff, hrow, Matrix.dotProduct_mulVec]
    conv_lhs => lhs; arg 2; rw [← hSinv_sym]
    rw [Matrix.vecMul_transpose]
    conv_lhs => rw [hu_eq, hε_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hdiag_eq : (ProbabilityTheory.gramMatrix X)⁻¹ j j =
      SigmaX⁻¹ j j * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) := by
    rw [← basisVec_dotProduct_matrix_mulVec_basisVec (ProbabilityTheory.gramMatrix X)⁻¹ j,
      inv_gramMatrix_mul_cfcSqrt hSigma hZ]
    calc
      basisVec d j ⬝ᵥ ((S⁻¹ * (ProbabilityTheory.gramMatrix Z)⁻¹ * S⁻¹) *ᵥ basisVec d j)
          = (S⁻¹ *ᵥ basisVec d j) ⬝ᵥ
              ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (S⁻¹ *ᵥ basisVec d j)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            conv_lhs => lhs; arg 2; rw [← hSinv_sym]
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = (Real.sqrt (SigmaX⁻¹ j j) • u) ⬝ᵥ
              ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Real.sqrt (SigmaX⁻¹ j j) • u)) := by
            rw [hu_eq]
      _ = SigmaX⁻¹ j j * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
              ← mul_assoc, Real.mul_self_sqrt h_eSigma.le]
  have hsig_eq : olsSigmaHatSq X y =
      ‖WithLp.toLp 2 ε‖ ^ 2 / ((n : ℝ) - d) * (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) := by
    rw [olsSigmaHatSq_mulVec_add hX_unit β ε, olsSigmaHatSq_def,
      olsObjective_multipleOlsEstimate_eq_dotProduct hX_unit ε,
      colProjMatrix_mul_cfcSqrt Z hSigma hZ]
    conv_lhs => rw [hε_eq]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hZ_posDef : (ProbabilityTheory.gramMatrix Z).PosDef :=
    (ProbabilityTheory.posDef_gramMatrix_iff_injective Z).mpr
      ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Z).mp
        ((Matrix.isUnit_iff_isUnit_det _).mp hZ))
  have hu_nz : u ≠ 0 := by
    intro h0
    have hn1 := norm_unitCovariateDir hSigma j
    change ‖WithLp.toLp 2 u‖ = 1 at hn1
    rw [h0] at hn1; simp at hn1
  have huZu_pos : 0 < u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hZ_posDef.inv.dotProduct_mulVec_pos hu_nz
  exact ⟨hX_unit, h_eSigma, hn_eps_pos, huZu_pos, hnum_eq, hdiag_eq, hsig_eq⟩

private lemma whitened_olsStdErr_core {n d : ℕ} (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) {ε : Fin n → ℝ} (hε : ε ≠ 0)
    (β : Fin d → ℝ) (j : Fin d)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : Fin n → ℝ} {u : Fin d → ℝ} {v : Fin n → ℝ}
    (hX : X = Z * CFC.sqrt SigmaX) (hy : y = X *ᵥ β + ε)
    (hu : u = unitCovariateDir SigmaX j) (hv : v = selfNormErrorVec ε) :
    0 ≤ v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) ∧
      olsStdErr X y j =
        Real.sqrt (SigmaX⁻¹ j j) * ‖WithLp.toLp 2 ε‖ *
          Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) *
          Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) /
          Real.sqrt ((n : ℝ) - d) := by
  obtain ⟨_, h_eSigma, hn_eps_pos, _, _, hdiag_eq, hsig_eq⟩ :=
    whitened_ols_core hSigma hZ hε β j hX hy hu hv
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := sub_pos.mpr (Nat.cast_lt.mpr hd)
  have hres_nn : 0 ≤ v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) := by
    have hnn : 0 ≤ olsSigmaHatSq X y := olsSigmaHatSq_nonneg hd X y
    rw [hsig_eq] at hnn
    exact nonneg_of_mul_nonneg_right hnn (div_pos (sq_pos_of_pos hn_eps_pos) hnd_pos)
  refine ⟨hres_nn, ?_⟩
  rw [olsStdErr_def, hsig_eq, hdiag_eq]
  rw [show ‖WithLp.toLp 2 ε‖ ^ 2 / ((n : ℝ) - d) * (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) *
      (SigmaX⁻¹ j j * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) =
      (SigmaX⁻¹ j j * ‖WithLp.toLp 2 ε‖ ^ 2) *
        ((v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) *
          (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) / ((n : ℝ) - d) by ring]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul h_eSigma.le, Real.sqrt_sq hn_eps_pos.le, Real.sqrt_mul hres_nn]
  ring

/-- Exact algebraic decomposition (S.22) of $T_j = (\widehat{\beta}_j - \beta_j) / L_j$
in terms of $Z, u_j, v = \varepsilon / \|\varepsilon\|_2$ when $Z^\top Z$ is invertible,
$\varepsilon \neq 0$, $n > d$, and $v^\top (I_n - P_Z) v \neq 0$. -/
theorem olsTStat_eq_decomp {n d : ℕ} (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z))
    {ε : Fin n → ℝ} (hε : ε ≠ 0)
    (hres : selfNormErrorVec ε ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ selfNormErrorVec ε) ≠ 0)
    (β : Fin d → ℝ) (j : Fin d) :
    let X := Z * CFC.sqrt SigmaX
    let y := X *ᵥ β + ε
    let u := unitCovariateDir SigmaX j
    let v := selfNormErrorVec ε
    olsTStat X y β j =
      (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ v))) *
        (Real.sqrt ((n : ℝ) - d) /
          Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) /
        Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) := by
  intro X y u v
  obtain ⟨_, h_eSigma, hn_eps_pos, huZu_pos, hnum_eq, _, _⟩ :=
    whitened_ols_core hSigma hZ hε β j (X := X) (y := y) (u := u) (v := v) rfl rfl rfl rfl
  obtain ⟨hres_nn, hstd_eq⟩ :=
    whitened_olsStdErr_core hd hSigma hZ hε β j
      (X := X) (y := y) (u := u) (v := v) rfl rfl rfl rfl
  have hc_pos : 0 < Real.sqrt (SigmaX⁻¹ j j) := Real.sqrt_pos.mpr h_eSigma
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := sub_pos.mpr (Nat.cast_lt.mpr hd)
  rw [olsTStat_def, hnum_eq, hstd_eq]
  have hres_sq_pos : 0 < Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne hres_nn (Ne.symm hres))
  have huZu_sq_pos : 0 < Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) :=
    Real.sqrt_pos.mpr huZu_pos
  have hnd_sq_pos : 0 < Real.sqrt ((n : ℝ) - d) := Real.sqrt_pos.mpr hnd_pos
  field_simp [hc_pos.ne', hn_eps_pos.ne', hres_sq_pos.ne', huZu_sq_pos.ne', hnd_sq_pos.ne']

/-- Exact ratio relating the oracle $t$-statistic $T_j'$ (`olsTrueTStat`, `ArxivVersionFinal.tex`
line 698) and the studentized OLS $t$-statistic $T_j$ (`olsTStat`):
$T_j' = (\widehat{\sigma} / \sigma) T_j$ whenever $\sigma > 0$, $\widehat{\sigma}^2 > 0$, and
$(X^\top X)^{-1}_{jj} > 0$. -/
theorem olsTrueTStat_eq_sqrt_olsSigmaHatSq_div_mul_olsTStat {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : Fin n → ℝ} {σ : ℝ} {j : Fin d} (hσ : 0 < σ)
    (hsig : 0 < olsSigmaHatSq X y) (hg : 0 < (ProbabilityTheory.gramMatrix X)⁻¹ j j)
    (β : Fin d → ℝ) :
    olsTrueTStat σ X y β j = (Real.sqrt (olsSigmaHatSq X y) / σ) * olsTStat X y β j := by
  have hsq_sig : 0 < Real.sqrt (olsSigmaHatSq X y) := Real.sqrt_pos.mpr hsig
  have hsq_g : 0 < Real.sqrt ((ProbabilityTheory.gramMatrix X)⁻¹ j j) := Real.sqrt_pos.mpr hg
  rw [olsTrueTStat_def, olsTStat_def, olsStdErr_def, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq hσ.le, Real.sqrt_mul hsig.le]
  field_simp [hσ.ne', hsq_sig.ne', hsq_g.ne']

/-- Exact algebraic decomposition of the oracle $t$-statistic $T_j'$ (`olsTrueTStat`,
`ArxivVersionFinal.tex:L698-706`) under $\varepsilon = \sigma V^{1/2} w$: unlike `olsTStat`,
$T_j'$ retains the uncancelled random correlation scale $\sqrt{\delta} = \sqrt{w^\top V w / n}$. -/
theorem olsTrueTStat_eq_decomp {n d : ℕ} (hn : 1 ≤ n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z))
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) {σ : ℝ} (hσ : 0 < σ) {w : Fin n → ℝ}
    (hε : σ • (CFC.sqrt V *ᵥ w) ≠ 0) (β : Fin d → ℝ) (j : Fin d) :
    let X := Z * CFC.sqrt SigmaX
    let ε := σ • (CFC.sqrt V *ᵥ w)
    let y := X *ᵥ β + ε
    let u := unitCovariateDir SigmaX j
    let v := selfNormErrorVec ε
    olsTrueTStat σ X y β j =
      Real.sqrt (errorQuadStat V w) *
        (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ v))) *
        (Real.sqrt n / Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) := by
  intro X ε y u v
  obtain ⟨_, h_eSigma, hn_eps_pos, huZu_pos, hnum_eq, hdiag_eq, _⟩ :=
    whitened_ols_core hSigma hZ (ε := ε) hε β j
      (X := X) (y := y) (u := u) (v := v) rfl rfl rfl rfl
  have hc_pos : 0 < Real.sqrt (SigmaX⁻¹ j j) := Real.sqrt_pos.mpr h_eSigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_sqrt : Real.sqrt (errorQuadStat V w) = ‖WithLp.toLp 2 ε‖ / (Real.sqrt n * σ) := by
    rw [errorQuadStat_eq_div_norm_sq hV hσ.ne' w, show σ • (CFC.sqrt V *ᵥ w) = ε from rfl,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn_eps_pos.le, Real.sqrt_mul hn_pos.le,
      Real.sqrt_sq hσ.le]
  rw [olsTrueTStat_def, hnum_eq, hdiag_eq, hδ_sqrt,
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_mul h_eSigma.le]
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have huZu_sq_pos : 0 < Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u)) :=
    Real.sqrt_pos.mpr huZu_pos
  field_simp [hσ.ne', hc_pos.ne', hsn_pos.ne', huZu_sq_pos.ne']

/-- Exact algebraic decomposition (S.23) of $\beta_j / L_j$ under the local alternative
$H_1 : \beta_j = h \sqrt{\sigma^2 \Sigma^{-1}_{jj} / (n - d)}$. -/
theorem beta_div_olsStdErr_eq_decomp {n d : ℕ} (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z))
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {w : Fin n → ℝ}
    (hε : σ • (CFC.sqrt V *ᵥ w) ≠ 0)
    (hres : selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w)) ⬝ᵥ
      ((1 - colProjMatrix Z) *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w))) ≠ 0)
    (β : Fin d → ℝ) (j : Fin d) (h : ℝ)
    (hβj : β j = h * Real.sqrt (σ ^ 2 * SigmaX⁻¹ j j / ((n : ℝ) - d))) :
    let X := Z * CFC.sqrt SigmaX
    let ε := σ • (CFC.sqrt V *ᵥ w)
    let y := X *ᵥ β + ε
    let u := unitCovariateDir SigmaX j
    let v := selfNormErrorVec ε
    β j / olsStdErr X y j =
      h / (Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) *
        Real.sqrt ((n : ℝ) * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) *
        Real.sqrt (errorQuadStat V w)) := by
  intro X ε y u v
  obtain ⟨_, h_eSigma, hnorm_ε_pos, huZu_pos, _, _, _⟩ :=
    whitened_ols_core hSigma hZ (ε := ε) hε β j
      (X := X) (y := y) (u := u) (v := v) rfl rfl rfl rfl
  obtain ⟨hres_nn, hstd0⟩ :=
    whitened_olsStdErr_core hd hSigma hZ (ε := ε) hε β j
      (X := X) (y := y) (u := u) (v := v) rfl rfl rfl rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hd)
  have hnd_pos : (0 : ℝ) < (n : ℝ) - d := sub_pos.mpr (Nat.cast_lt.mpr hd)
  have hc_pos : 0 < Real.sqrt (SigmaX⁻¹ j j) := Real.sqrt_pos.mpr h_eSigma
  have hδ_eq : errorQuadStat V w = ‖WithLp.toLp 2 ε‖ ^ 2 / ((n : ℝ) * σ ^ 2) :=
    errorQuadStat_eq_div_norm_sq hV hσ.ne' w
  have hδ_pos : 0 < errorQuadStat V w := by
    rw [hδ_eq]; exact div_pos (sq_pos_of_pos hnorm_ε_pos) (mul_pos hn_pos (sq_pos_of_pos hσ))
  have hnorm_ε_eq : ‖WithLp.toLp 2 ε‖ = σ * Real.sqrt n * Real.sqrt (errorQuadStat V w) := by
    rw [hδ_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_ε_pos.le,
      Real.sqrt_mul hn_pos.le, Real.sqrt_sq hσ.le]
    have hs1 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    field_simp [hσ.ne', hs1.ne']
  have hβ_simp : β j = h * σ * Real.sqrt (SigmaX⁻¹ j j) / Real.sqrt ((n : ℝ) - d) := by
    rw [hβj, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le]
    ring
  have hstd_eq : olsStdErr X y j =
      σ * Real.sqrt (SigmaX⁻¹ j j) *
        Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) *
        Real.sqrt ((n : ℝ) * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) *
        Real.sqrt (errorQuadStat V w) / Real.sqrt ((n : ℝ) - d) := by
    rw [hstd0, hnorm_ε_eq, Real.sqrt_mul hn_pos.le]
    ring
  rw [hβ_simp, hstd_eq]
  have hres_sq_pos : 0 < Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne hres_nn (Ne.symm hres))
  have huZu_sq_pos :
      0 < Real.sqrt ((n : ℝ) * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos huZu_pos)
  have hδ_sq_pos : 0 < Real.sqrt (errorQuadStat V w) := Real.sqrt_pos.mpr hδ_pos
  have hnd_sq_pos : 0 < Real.sqrt ((n : ℝ) - d) := Real.sqrt_pos.mpr hnd_pos
  field_simp [hσ.ne', hc_pos.ne', hres_sq_pos.ne', huZu_sq_pos.ne', hδ_sq_pos.ne', hnd_sq_pos.ne']

end AlgebraicDecompositions

/-! ### Joint-Nonvacuity `[Nontrivial]` Witness for `RegularityConditions` -/

section NonVacuity

private abbrev witnessΩ (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

private noncomputable def witnessRad (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure

private noncomputable def witnessGauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

private noncomputable def witnessP (n : ℕ) : Measure (witnessΩ n) :=
  (witnessRad n).prod (witnessGauss n)

private instance instIsProbWitnessRad (n : ℕ) : IsProbabilityMeasure (witnessRad n) := by
  dsimp only [witnessRad]; infer_instance

private instance instIsProbWitnessGauss (n : ℕ) : IsProbabilityMeasure (witnessGauss n) := by
  dsimp only [witnessGauss]; infer_instance

private instance instIsProbWitnessP (n : ℕ) : IsProbabilityMeasure (witnessP n) :=
  Measure.prod.instIsProbabilityMeasure (witnessRad n) (witnessGauss n)

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h4 : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4

private lemma measurePreserving_witnessP_fst_eval (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : witnessΩ n ↦ ω.1 i)
      (witnessP n) TauCeti.Probability.rademacherMeasure :=
  (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).comp
    (measurePreserving_fst (μ := witnessRad n) (ν := witnessGauss n))

private lemma measurePreserving_witnessP_snd_eval (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : witnessΩ n ↦ ω.2 i)
      (witnessP n) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).comp
    (measurePreserving_snd (μ := witnessRad n) (ν := witnessGauss n))

private lemma eLuxemburgNorm_two_le_two_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) μ) :
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) X μ ≤ ENNReal.ofReal 2 := by
  have hY2 := ProbabilityTheory.isYoungFunction_expPowerYoung (p := 2) one_le_two
  nth_rw 2 [show (2 : ℝ) = ((2 : ℝ≥0) : ℝ) from rfl]
  rw [ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hX.aemeasurable.aestronglyMeasurable
      (by norm_num : (0 : ℝ≥0) < 2)]
  have hmap : ∫⁻ ω, ProbabilityTheory.expPowerYoung 2 (‖X ω‖₊ / (2 : ℝ≥0)) ∂μ =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((|x| / 2) ^ 2) - 1) ∂gaussianReal 0 1 := by
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((|x| / 2) ^ 2) - 1)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (((continuous_abs.div_const 2).pow 2).measurable)).sub
          measurable_const)
    have hrew : (fun ω ↦ ProbabilityTheory.expPowerYoung 2 (‖X ω‖₊ / (2 : ℝ≥0))) =
        fun ω ↦ ENNReal.ofReal (Real.exp ((|X ω| / 2) ^ 2) - 1) := by
      ext ω
      simp [ProbabilityTheory.expPowerYoung_apply, Real.norm_eq_abs]
    rw [hrew]
    simpa only [Function.comp_def, hX.map_eq] using
      (lintegral_map' hm.aemeasurable hX.aemeasurable).symm
  rw [hmap]
  have hint_exp :
      Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    have hmem : (1 : ℝ) ∈ integrableExpSet (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2)
        (gaussianReal 0 1) :=
      (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff
        (1 / 4 : ℝ) 1).mpr (by norm_num)
    simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using hmem
  have hval_exp : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂gaussianReal 0 1 ≤ 2 := by
    have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (1 / 4 : ℝ)) (t := 1)
      (by norm_num)
    simp only [mgf, one_mul] at hmgf
    rw [hmgf]
    have hhalf : (1 - 2 * 1 * (1 / 4 : ℝ)) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [show (1 - 2 * 1 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv]
    rw [hhalf]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hint_sub :
      Integrable (fun x : ℝ ↦ Real.exp ((|x| / 2) ^ 2) - 1) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ Real.exp ((|x| / 2) ^ 2) - 1) =
        fun x ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2) - 1 := by
      ext x; rw [div_pow, sq_abs]; ring_nf
    rw [heq]
    exact hint_exp.sub (integrable_const 1)
  have hnn : 0 ≤ᵐ[gaussianReal 0 1] fun x : ℝ ↦ Real.exp ((|x| / 2) ^ 2) - 1 :=
    ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn]
  refine ENNReal.ofReal_le_one.mpr ?_
  have heq_int : ∫ x : ℝ, (Real.exp ((|x| / 2) ^ 2) - 1) ∂gaussianReal 0 1 =
      (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂gaussianReal 0 1) - 1 := by
    have heq : (fun x : ℝ ↦ Real.exp ((|x| / 2) ^ 2) - 1) =
        fun x ↦ Real.exp ((1 / 4 : ℝ) * x ^ 2) - 1 := by
      ext x; rw [div_pow, sq_abs]; ring_nf
    rw [heq, integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
      one_smul]
  rw [heq_int]
  linarith

private lemma eLuxemburgNorm_two_le_two_of_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure μ) :
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) X μ ≤ ENNReal.ofReal 2 := by
  have hY2 := ProbabilityTheory.isYoungFunction_expPowerYoung (p := 2) one_le_two
  nth_rw 2 [show (2 : ℝ) = ((2 : ℝ≥0) : ℝ) from rfl]
  rw [ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hX.aemeasurable.aestronglyMeasurable
      (by norm_num : (0 : ℝ≥0) < 2)]
  have hae : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq
  have hle_one : ∀ᵐ ω ∂μ,
      ProbabilityTheory.expPowerYoung 2 (‖X ω‖₊ / (2 : ℝ≥0)) ≤ 1 := by
    filter_upwards [hae] with ω hω
    have hax : |X ω| = 1 := by rcases hω with h | h <;> simp [h]
    simp only [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm,
      Real.norm_eq_abs, hax]
    refine ENNReal.ofReal_le_one.mpr ?_
    have hpow : ((1 : ℝ) / ((2 : ℝ≥0) : ℝ)) ^ (2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [hpow]
    linarith [exp_quarter_le_two]
  calc
    ∫⁻ ω, ProbabilityTheory.expPowerYoung 2 (‖X ω‖₊ / (2 : ℝ≥0)) ∂μ
        ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae hle_one
    _ = 1 := by simp

private lemma iIndepFun_witnessP_snd (n : ℕ) :
    iIndepFun (fun i (ω : witnessΩ n) ↦ ω.2 i) (witnessP n) := by
  have hm_w : ∀ i : Fin n, AEMeasurable (fun ω : witnessΩ n ↦ ω.2 i) (witnessP n) := fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_w]
  have h_lhs : (witnessP n).map (fun ω : witnessΩ n ↦ fun i ↦ ω.2 i) = witnessGauss n :=
    (measurePreserving_snd (μ := witnessRad n) (ν := witnessGauss n)).map_eq
  have h_rhs :
      (Measure.pi fun i : Fin n ↦ (witnessP n).map (fun ω : witnessΩ n ↦ ω.2 i)) =
        witnessGauss n := by
    have hmarg : (fun i : Fin n ↦ (witnessP n).map (fun ω : witnessΩ n ↦ ω.2 i)) =
        fun _ : Fin n ↦ gaussianReal 0 1 := by
      funext i; exact (measurePreserving_witnessP_snd_eval n i).map_eq
    rw [hmarg]; rfl
  exact h_lhs.trans h_rhs.symm

private lemma variance_witnessP_snd_eval (n : ℕ) (i : Fin n) :
    Var[fun ω : witnessΩ n ↦ ω.2 i; witnessP n] = 1 := by
  have hid : IdentDistrib (fun ω : witnessΩ n ↦ ω.2 i) id (witnessP n) (gaussianReal 0 1) :=
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable, aemeasurable_id,
      (measurePreserving_witnessP_snd_eval n i).map_eq.trans Measure.map_id.symm⟩
  rw [hid.variance_eq]
  exact variance_id_gaussianReal

private lemma variance_cfcSqrt_mulVec_witnessP_snd {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (i : Fin n) :
    Var[fun ω : witnessΩ n ↦ (CFC.sqrt V *ᵥ ω.2) i; witnessP n] = V i i := by
  let S := CFC.sqrt V
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hV.posDef_cfc_sqrt.isHermitian.eq]
  have hS_sq : S * S = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have hw_mem2 : ∀ k : Fin n, MemLp (fun ω : witnessΩ n ↦ ω.2 k) 2 (witnessP n) := fun k ↦
    ProbabilityTheory.memLp_two_of_variance_ne_zero
      (((measurable_pi_apply k).comp measurable_snd).aestronglyMeasurable)
      (by rw [variance_witnessP_snd_eval n k]; exact one_ne_zero)
  have heq_fn : (fun ω : witnessΩ n ↦ (S *ᵥ ω.2) i) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)), fun ω : witnessΩ n ↦ S i k * ω.2 k := by
    ext ω
    simp [Matrix.mulVec, dotProduct]
  rw [heq_fn, ProbabilityTheory.IndepFun.variance_sum
    (fun k _ ↦ (hw_mem2 k).const_mul (S i k))
    (fun k _ l _ hkl ↦ ((iIndepFun_witnessP_snd n).indepFun hkl).comp
      (measurable_const_mul (S i k)) (measurable_const_mul (S i l)))]
  have hterm : ∀ k : Fin n,
      Var[fun ω : witnessΩ n ↦ S i k * ω.2 k; witnessP n] = S i k ^ 2 := fun k ↦ by
    rw [ProbabilityTheory.variance_const_mul, variance_witnessP_snd_eval n k, mul_one]
  simp_rw [hterm]
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hS_sq
  rw [Matrix.mul_apply] at hmul
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hmul
  have hki : S k i = S i k := by
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i k) hS_sym
  rw [hki, sq]

private lemma hasLaw_const_mul_witnessP_snd (n : ℕ) (i : Fin n) (a : ℝ) :
    HasLaw (fun ω : witnessΩ n ↦ a * ω.2 i)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a))) (witnessP n) := by
  have hm : Measurable (fun ω : witnessΩ n ↦ ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨((measurable_const_mul a).comp hm).aemeasurable, ?_⟩
  change (witnessP n).map ((fun x : ℝ ↦ a * x) ∘ fun ω : witnessΩ n ↦ ω.2 i) =
    gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a))
  rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
    hm.aemeasurable, (measurePreserving_witnessP_snd_eval n i).map_eq,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]

private lemma witnessP_exists_smul_eq_null {n : ℕ} (hn : 2 ≤ n) {u : Fin n → ℝ} (hu : u ≠ 0) :
    witnessP n {ω : witnessΩ n | ∃ c : ℝ, ω.2 = c • u} = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  let i₁ : Fin n := if i₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    by_cases h0 : i₀ = ⟨0, by omega⟩ <;> simp [i₁, h0, Fin.ext_iff]
  have hsub : {ω : witnessΩ n | ∃ c : ℝ, ω.2 = c • u} ⊆
      {ω : witnessΩ n | u i₁ * ω.2 i₀ + (-u i₀) * ω.2 i₁ = 0} := by
    rintro ω ⟨c, hc⟩
    simp only [Set.mem_ofPred_eq, hc, Pi.smul_apply, smul_eq_mul]
    ring
  refine measure_mono_null hsub ?_
  let f : witnessΩ n → ℝ :=
    (fun ω ↦ u i₁ * ω.2 i₀) + (fun ω ↦ (-u i₀) * ω.2 i₁)
  have hf_meas : Measurable f :=
    ((measurable_const_mul _).comp ((measurable_pi_apply i₀).comp measurable_snd)).add
      ((measurable_const_mul _).comp ((measurable_pi_apply i₁).comp measurable_snd))
  let v : ℝ≥0 := NNReal.mk (u i₁ ^ 2) (sq_nonneg _) + NNReal.mk ((-u i₀) ^ 2) (sq_nonneg _)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hreal : ((v : ℝ≥0) : ℝ) = 0 := by exact_mod_cast hv0
    have hval : ((v : ℝ≥0) : ℝ) = u i₁ ^ 2 + (-u i₀) ^ 2 := by simp [v]
    have hpos : 0 < u i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    nlinarith
  have hmap : (witnessP n).map f = gaussianReal 0 v := by
    simpa only [f, v, zero_add, Function.comp_def] using
      ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
        (((iIndepFun_witnessP_snd n).indepFun hi₀₁).comp
          (measurable_const_mul _) (measurable_const_mul _))
        (hasLaw_const_mul_witnessP_snd n i₀ (u i₁))
        (hasLaw_const_mul_witnessP_snd n i₁ (-u i₀))
  have _ : NullSingletonClass (gaussianReal 0 v) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := v) hv_ne
  have hmeas : witnessP n {ω : witnessΩ n | u i₁ * ω.2 i₀ + (-u i₀) * ω.2 i₁ = 0} =
      (witnessP n).map f {0} := by
    rw [Measure.map_apply hf_meas (measurableSet_singleton 0)]
    rfl
  rw [hmeas, hmap]
  exact measure_singleton 0

private lemma witnessP_olsSigmaHatSq_eq_zero_null {n : ℕ} (hn : 2 ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) :
    witnessP n {ω : witnessΩ n |
      olsSigmaHatSq (Matrix.of fun i (_ : Fin 1) ↦ ω.1 i) (CFC.sqrt V *ᵥ ω.2) = 0} = 0 := by
  let S := CFC.sqrt V
  let zVec : (Fin n → Bool) → Fin n → ℝ := fun s i ↦ if s i then 1 else -1
  let uVec : (Fin n → Bool) → Fin n → ℝ := fun s ↦ S⁻¹ *ᵥ zVec s
  have hu_ne : ∀ s : Fin n → Bool, uVec s ≠ 0 := fun s hu0 ↦ by
    have hz_eq : zVec s = 0 := by
      calc
        zVec s = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ zVec s := (Matrix.one_mulVec _).symm
        _ = (S * S⁻¹) *ᵥ zVec s := by rw [hV.cfc_sqrt_mul_inv_cfc_sqrt]
        _ = S *ᵥ uVec s := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hu0, Matrix.mulVec_zero]
    have h0 := congrFun hz_eq ⟨0, by omega⟩
    by_cases hs : s ⟨0, by omega⟩ <;> simp [zVec, hs] at h0
  have hae_rad : ∀ᵐ ω ∂(witnessP n), ∀ i : Fin n, ω.1 i = 1 ∨ ω.1 i = -1 := by
    rw [ae_all_iff]
    intro i
    exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_witnessP_fst_eval n i).map_eq
  have hnull_rad : witnessP n {ω : witnessΩ n | ¬ ∀ i : Fin n, ω.1 i = 1 ∨ ω.1 i = -1} = 0 :=
    ae_iff.mp hae_rad
  have hnull_u :
      witnessP n (⋃ s : Fin n → Bool, {ω : witnessΩ n | ∃ c : ℝ, ω.2 = c • uVec s}) = 0 :=
    measure_iUnion_null fun s ↦ witnessP_exists_smul_eq_null hn (hu_ne s)
  refine measure_mono_null (fun ω h0 ↦ ?_) (measure_union_null hnull_rad hnull_u)
  by_contra hnot_in
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_not] at hnot_in
  obtain ⟨hrad, hno_smul⟩ := hnot_in
  simp only [Set.mem_ofPred_eq] at h0
  have hnd_ne : (n : ℝ) - (1 : ℕ) ≠ 0 := by
    have hlt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    norm_num
    linarith
  rw [olsSigmaHatSq_def, div_eq_zero_iff] at h0
  rcases h0 with hobj | hnd0
  · rw [ProbabilityTheory.olsObjective_multipleOlsEstimate] at hobj
    let Zω : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ ω.1 i
    let c : ℝ := ProbabilityTheory.multipleOlsEstimate Zω (S *ᵥ ω.2) 0
    let s : Fin n → Bool := fun i ↦ decide (ω.1 i = 1)
    have hz_eq : ω.1 = zVec s := by
      ext i
      rcases hrad i with hi | hi <;> simp [zVec, s, hi]
    have hSw : S *ᵥ ω.2 = c • zVec s := by
      ext i
      have hterm0 : ProbabilityTheory.multipleOlsResidual Zω (S *ᵥ ω.2) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hobj i (Finset.mem_univ i)
      have hres := sq_eq_zero_iff.mp hterm0
      rw [ProbabilityTheory.multipleOlsResidual_apply] at hres
      dsimp only [Matrix.mulVec, dotProduct] at hres
      rw [Fin.sum_univ_one] at hres
      have hZi : Zω i 0 = zVec s i := by
        change ω.1 i = zVec s i
        exact congrFun hz_eq i
      change (S *ᵥ ω.2) i - Zω i 0 * c = 0 at hres
      rw [hZi] at hres
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have hw_smul : ω.2 = c • uVec s := by
      calc
        ω.2 = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ω.2 := (Matrix.one_mulVec _).symm
        _ = (S⁻¹ * S) *ᵥ ω.2 := by rw [hV.inv_cfc_sqrt_mul_cfc_sqrt]
        _ = S⁻¹ *ᵥ (S *ᵥ ω.2) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = S⁻¹ *ᵥ (c • zVec s) := by rw [hSw]
        _ = c • uVec s := Matrix.mulVec_smul _ _ _
    exact hno_smul s c hw_smul
  · exact hnd_ne hnd0

/-- General constructive Rademacher--Gaussian `[Nontrivial]` witness for `RegularityConditions`
for any sequence of positive-definite unit-diagonal trace-$n$ error correlation matrices $V_n$
(covering both equicorrelated and multi-block-exchangeable models). -/
theorem exists_unitDiag_regularityConditions_witness
    (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (hV_pd : ∀ n, 2 ≤ n → (V n).PosDef)
    (hV_tr : ∀ n, 2 ≤ n → (V n).trace = (n : ℝ))
    (hV_diag : ∀ n, 2 ≤ n → ∀ i : Fin n, V n i i = 1) :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin 1) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ),
      (∀ n, 1 ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions 2 (fun _ ↦ 1) P V (fun _ ↦ 1) Z w (fun _ ↦ 1) 2 2 1 1 ∧
      (∀ n, HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n)) ∧
      (∀ n, HasLaw (fun ω i ↦ Z n ω i 0)
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) (P n)) ∧
      (∀ n, IndepFun (fun ω i ↦ Z n ω i 0) (w n) (P n)) := by
  let Z : ∀ (n : ℕ), witnessΩ n → Matrix (Fin n) (Fin 1) ℝ :=
    fun _ ω ↦ Matrix.of fun i _ ↦ ω.1 i
  have hlaw_w : ∀ (n : ℕ) (i : Fin n),
      HasLaw (fun ω : witnessΩ n ↦ ω.2 i) (gaussianReal 0 1) (witnessP n) := fun n i ↦
    ⟨((measurable_pi_apply i).comp measurable_snd).aemeasurable,
      (measurePreserving_witnessP_snd_eval n i).map_eq⟩
  have hlaw_Z : ∀ (n : ℕ) (i : Fin n) (j : Fin 1),
      HasLaw (fun ω : witnessΩ n ↦ Z n ω i j) TauCeti.Probability.rademacherMeasure (witnessP n) :=
    fun n i _ ↦
      ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable,
        (measurePreserving_witnessP_fst_eval n i).map_eq⟩
  refine ⟨witnessΩ, fun _ ↦ inferInstance, witnessP, fun _ ↦ inferInstance, Z, fun _ ω ↦ ω.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    exact inferInstanceAs (Nontrivial ((Fin n → ℝ) × (Fin n → ℝ)))
  · refine ⟨by norm_num, fun _ _ ↦ inferInstance, fun _ _ ↦ by norm_num, ?_,
      by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num,
      hV_pd, hV_tr, fun _ _ ↦ Matrix.PosDef.one,
      fun _ _ ↦ measurable_snd, fun n _ ↦ iIndepFun_witnessP_snd n,
      fun n _ i ↦ by rw [(hlaw_w n i).integral_eq, integral_id_gaussianReal],
      fun n _ i ↦ variance_witnessP_snd_eval n i,
      fun n _ i ↦ eLuxemburgNorm_two_le_two_of_gaussianReal (hlaw_w n i),
      ?_, ?_,
      fun n _ i j ↦ by
        rw [(hlaw_Z n i j).integral_eq]; exact TauCeti.Probability.integral_id_rademacherMeasure,
      ?_, fun n _ i j ↦ eLuxemburgNorm_two_le_two_of_rademacher (hlaw_Z n i j),
      ?_, ?_, ?_, ?_⟩
    · have hsq : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine (hsq.comp tendsto_natCast_atTop_atTop).congr'
        (Eventually.of_forall fun n ↦ ?_)
      simp only [Function.comp_def, Nat.cast_one, Real.sqrt_eq_rpow,
        Real.rpow_neg (Nat.cast_nonneg n), one_div]
    · intro n _
      exact Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦
        (measurable_pi_apply i).comp measurable_fst
    · intro n _
      have hZ_col : iIndepFun (fun (i : Fin n) (ω : witnessΩ n) ↦ ω.1 i) (witnessP n) := by
        have hm_z : ∀ i : Fin n, AEMeasurable (fun ω : witnessΩ n ↦ ω.1 i) (witnessP n) := fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).aemeasurable
        rw [iIndepFun_iff_map_fun_eq_pi_map hm_z]
        have h_lhs : (witnessP n).map (fun ω : witnessΩ n ↦ fun i ↦ ω.1 i) = witnessRad n :=
          (measurePreserving_fst (μ := witnessRad n) (ν := witnessGauss n)).map_eq
        have h_rhs :
            (Measure.pi fun i : Fin n ↦ (witnessP n).map (fun ω : witnessΩ n ↦ ω.1 i)) =
              witnessRad n := by
          have hmarg : (fun i : Fin n ↦ (witnessP n).map (fun ω : witnessΩ n ↦ ω.1 i)) =
              fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure := by
            funext i; exact (measurePreserving_witnessP_fst_eval n i).map_eq
          rw [hmarg]; rfl
        exact h_lhs.trans h_rhs.symm
      exact hZ_col.precomp fun a b hab ↦ Prod.ext hab (by rw [Fin.eq_zero a.2, Fin.eq_zero b.2])
    · intro n _ i j
      have hid : IdentDistrib (fun ω : witnessΩ n ↦ Z n ω i j) id
          (witnessP n) TauCeti.Probability.rademacherMeasure :=
        ⟨(hlaw_Z n i j).aemeasurable, aemeasurable_id,
          (hlaw_Z n i j).map_eq.trans Measure.map_id.symm⟩
      rw [hid.variance_eq]
      exact TauCeti.Probability.variance_id_rademacherMeasure
    · intro n _
      exact ProbabilityTheory.indepFun_prod (μ := witnessRad n) (ν := witnessGauss n)
        (Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply i)
        measurable_id
    · intro n hn
      have hae : ∀ᵐ ω ∂(witnessP n), ∀ i : Fin n, ω.1 i = 1 ∨ ω.1 i = -1 :=
        ae_all_iff.mpr fun i ↦
          TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
            (measurePreserving_witnessP_fst_eval n i).map_eq
      refine measure_mono_null (fun ω hnot ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq] at hnot ⊢
      intro hrad
      apply hnot
      have hG :
          ProbabilityTheory.gramMatrix (Z n ω) = (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext j k
        rw [Fin.eq_zero j, Fin.eq_zero k, ProbabilityTheory.gramMatrix_apply]
        simp only [Z, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
        have h1 : ∀ i : Fin n, ω.1 i * ω.1 i = 1 := fun i ↦ by
          rcases hrad i with hi | hi <;> simp [hi]
        simp [h1]
      rw [hG, Matrix.isUnit_iff_isUnit_det]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp [hn_pos.ne']
    · intro n hn i
      dsimp only
      simp only [one_smul]
      rw [variance_cfcSqrt_mulVec_witnessP_snd (hV_pd n hn) i, hV_diag n hn i]
      exact ⟨le_rfl, le_rfl⟩
    · intro n hn
      dsimp only
      simp only [CFC.sqrt_one, Matrix.mul_one, one_smul]
      exact witnessP_olsSigmaHatSq_eq_zero_null hn (hV_pd n hn)
  · intro n
    exact ⟨measurable_snd.aemeasurable,
      (measurePreserving_snd (μ := witnessRad n) (ν := witnessGauss n)).map_eq⟩
  · intro n
    have hm : Measurable (fun ω : witnessΩ n ↦ fun i : Fin n ↦ Z n ω i 0) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).comp measurable_fst
    exact ⟨hm.aemeasurable,
      (measurePreserving_fst (μ := witnessRad n) (ν := witnessGauss n)).map_eq⟩
  · intro n
    exact ProbabilityTheory.indepFun_prod (μ := witnessRad n) (ν := witnessGauss n)
      measurable_id measurable_id

/-- Active `[Nontrivial]` joint-nonvacuity witness for `RegularityConditions`:
with $d_n = 1$, $n_0 = 2$, $V_n = I_n$, $\Sigma_n = I_1$, $\sigma_n = 1$, i.i.d. Rademacher
regressors $Z_{n, i0} \in \{\pm 1\}$ and independent i.i.d. standard normal errors
$w_{n,i} \sim \mathcal{N}(0, 1)$, every single hypothesis of `RegularityConditions` holds
jointly. -/
theorem exists_nontrivial_regularityConditions_witness :
    ∃ (n₀ : ℕ) (d : ℕ → ℕ) (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ)
      (σ : ℕ → ℝ) (K_w K_z V_lo V_up : ℝ),
      (∀ n, n₀ ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up := by
  obtain ⟨Ω, mΩ, P, _, Z, w, hnt, hRC, _, _, _⟩ :=
    exists_unitDiag_regularityConditions_witness (fun _ ↦ 1)
      (fun _ _ ↦ Matrix.PosDef.one)
      (fun n _ ↦ by simp [Matrix.trace])
      (fun _ _ i ↦ Matrix.one_apply_eq i)
  exact ⟨2, fun _ ↦ 1, Ω, mΩ, P, fun _ ↦ 1, fun _ ↦ 1, Z, w, fun _ ↦ 1, 2, 2, 1, 1,
    fun n hn ↦ hnt n (by omega), hRC⟩

/-- Active `[Nontrivial]` correlated-error joint-nonvacuity witness for `RegularityConditions`:
for every $c_{\min} \in (0, 1)$ and $\rho_0 \in (0, 1 - c_{\min}]$, with $d_n = 1$, $n_0 = 2$,
$V_n = V_{1, \rho_0} \neq I_n$, $\Sigma_n = I_1$, $\sigma_n = 1$, i.i.d. Rademacher regressors
$Z_{n, i0} \in \{\pm 1\}$, and independent standard Gaussian errors $w_n \sim \mathcal{N}(0, I_n)$,
every hypothesis of `RegularityConditions` holds jointly with Gaussian error law and genuinely
correlated $V_n = V_{1, \rho_0} \neq I_n$. -/
theorem exists_correlated_regularityConditions_witness
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioc 0 (1 - c_min)) :
    ∃ (n₀ : ℕ) (d : ℕ → ℕ) (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ)
      (σ : ℕ → ℝ) (K_w K_z V_lo V_up : ℝ),
      (∀ n, n₀ ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up ∧
      (∀ n, n₀ ≤ n → HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n)) ∧
      (∀ n, V n = exchangeableCorrMatrix n ρ₀) ∧
      (∀ n, n₀ ≤ n → V n ≠ 1) := by
  have hρ₀_lt_one : ρ₀ < 1 := by linarith [hc_min.1, hρ₀.2]
  obtain ⟨Ω, mΩ, P, _, Z, w, hnt, hRC, hw_law, _, _⟩ :=
    exists_unitDiag_regularityConditions_witness (fun n ↦ exchangeableCorrMatrix n ρ₀)
      (fun _ _ ↦ exchangeableCorrMatrix_posDef hρ₀.1.le hρ₀_lt_one)
      (fun n _ ↦ exchangeableCorrMatrix_trace n ρ₀)
      (fun _ _ i ↦ by simp [exchangeableCorrMatrix_def])
  refine ⟨2, fun _ ↦ 1, Ω, mΩ, P, fun n ↦ exchangeableCorrMatrix n ρ₀, fun _ ↦ 1,
    Z, w, fun _ ↦ 1, 2, 2, 1, 1, fun n hn ↦ hnt n (by omega), hRC,
    fun n _ ↦ hw_law n, fun _ ↦ rfl, ?_⟩
  intro n hn h1
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i₀ i₁) h1
  simp only [exchangeableCorrMatrix_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, hi₀₁, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, mul_one,
    zero_add] at hentry
  exact hρ₀.1.ne' hentry

/-- Concrete correlated nonvacuity witness (`nonvacuity_*`) for Assumption 1
(`\label{assumption::regularity-conditions}`, `ArxivVersionFinal.tex:L626-648`): instantiates
`RegularityConditions` with genuinely correlated Gaussian errors $V_n = V_{1, \rho_0} \neq I_n$
($\rho_0 \in (0, 1 - c_{\min}]$) and Rademacher random regressors. -/
theorem nonvacuity_regularityConditions_correlated
    (c_min : ℝ) (hc_min : c_min ∈ Set.Ioo 0 1)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioc 0 (1 - c_min)) :
    ∃ (n₀ : ℕ) (d : ℕ → ℕ) (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n))
      (V : ∀ n, Matrix (Fin n) (Fin n) ℝ)
      (SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
      (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ)
      (w : ∀ n, Ω n → Fin n → ℝ)
      (σ : ℕ → ℝ) (K_w K_z V_lo V_up : ℝ),
      (∀ n, n₀ ≤ n → Nontrivial (Ω n)) ∧
      RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up ∧
      (∀ n, n₀ ≤ n → HasLaw (w n) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (P n)) ∧
      (∀ n, V n = exchangeableCorrMatrix n ρ₀) ∧
      (∀ n, n₀ ≤ n → V n ≠ 1) :=
  exists_correlated_regularityConditions_witness c_min hc_min ρ₀ hρ₀

end NonVacuity

end Papers.arxiv_2410_05567
