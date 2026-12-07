module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import Papers.arxiv_2505_08022.Regularizer

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Condition Number Bound and Orthonormal Factor Invariance

This module formalizes Proposition 2 (`\label{prop:regularizer_bnd}`,
`\label{eqn:regularizer_bnd:0}`) in Section 4 and Appendix C and the orthonormal-factor
conditioning invariance in Section 2 of Schotthöfer, Yang, and Schnake (`arXiv:2505.08022v1`):

1. **Von Szőkefalvi-Nagy inequality and Proposition 2 (`\label{prop:regularizer_bnd}`)**: for
   `r ≥ 2` and any finite sequence $\{x_k\}_{k=0}^{r-1}$,
   $$\sum_{k=0}^{r-1} x_k^2 - \frac{1}{r}\Big(\sum_{k=0}^{r-1} x_k\Big)^2
     \ge \frac{(x_i - x_j)^2}{2}.$$
   Applied to $x_k = \varsigma_k(S)^2$, this gives $\varsigma_0(S)^2 - \varsigma_{r-1}(S)^2 \le
   \sqrt{2}\,\mathcal{R}(S)$, and hence for every nonsingular $S \in \mathbb{R}^{r \times r}$
   (`IsUnit S`, equivalently $\varsigma_{r-1}(S) > 0$),
   $$\kappa(S) \le \exp\bigg(\frac{\mathcal{R}(S)}{\sqrt{2}\,\varsigma_{r-1}(S)^2}\bigg).$$
2. **Orthonormal factor invariance (`output.tex:193`)**: when $U \in \mathbb{R}^{m \times r_1}$
   and $V \in \mathbb{R}^{n \times r_2}$ have orthonormal columns ($U^\top U = I$, $V^\top V = I$),
   $U S V^\top$ has the same singular values as $S$, $(U S V^\top)^\dag = V S^\dag U^\top$, and
   on the canonical pseudoinverse condition number `Matrix.pinvL2CondNumber`
   ($\kappa(W) = \|W\|_2 \|W^\dag\|_2$),
   $$\kappa(U S V^\top) = \|U S V^\top\|_2 \|(U S V^\top)^\dag\|_2 = \kappa(S)$$
   (which equals `S.l2CondNumber` when $S$ is square and nonsingular).

## Main declarations

- `Papers.«arxiv-2505.08022».von_szokefalvi_nagy_variance_ge`
- `Papers.«arxiv-2505.08022».singularValue_sq_diff_le_sqrt_two_mul_regularizer`
- `Papers.«arxiv-2505.08022».isUnit_iff_singularValues_pred_pos`
- `Papers.«arxiv-2505.08022».log_l2CondNumber_le_regularizer`
- `Papers.«arxiv-2505.08022».l2CondNumber_le_exp_regularizer`
- `Papers.«arxiv-2505.08022».l2CondNumber_le_exp_regularizer_of_singularValues_pos`
- `Papers.«arxiv-2505.08022».orthonormalColsLinearIsometry`
- `Papers.«arxiv-2505.08022».singularValues_isometric_embed`
- `Papers.«arxiv-2505.08022».l2_opNorm_isometric_embed`
- `Papers.«arxiv-2505.08022».pinv_isometric_embed`
- `Papers.«arxiv-2505.08022».l2_opNorm_pinv_isometric_embed`
- `Papers.«arxiv-2505.08022».pinvL2CondNumber_isometric_embed`
- `Papers.«arxiv-2505.08022».pinvL2CondNumber_isometric_embed_of_isUnit`

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 2, orthonormal invariance $\kappa(U S V^\top) = \kappa(S)$ (lines 187, 193):
    `singularValues_isometric_embed`, `l2_opNorm_isometric_embed`, `pinv_isometric_embed`,
    `l2_opNorm_pinv_isometric_embed`, `pinvL2CondNumber_isometric_embed`,
    `pinvL2CondNumber_isometric_embed_of_isUnit`.
  - Section 4, Proposition 2 / Equation (4) (`\label{prop:regularizer_bnd}`, lines 292–297) and
    Appendix C (`\label{eqn:regularizer_bnd:2}`–`\label{eqn:regularizer_bnd:6}`, lines 985–1009):
    `von_szokefalvi_nagy_variance_ge`, `singularValue_sq_diff_le_sqrt_two_mul_regularizer`,
    `isUnit_iff_singularValues_pred_pos`, `log_l2CondNumber_le_regularizer`,
    `l2CondNumber_le_exp_regularizer`, `l2CondNumber_le_exp_regularizer_of_singularValues_pos`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### 1. Von Szőkefalvi-Nagy Inequality and Condition Number Bound -/

section ConditionNumberBound

/-- **Von Szőkefalvi-Nagy inequality**: for `r ≥ 2` and any `x : Fin r → ℝ`, `r` times the
empirical variance of `x` is at least half the squared difference `(x i - x j) ^ 2 / 2` for
`i ≠ j`. -/
theorem von_szokefalvi_nagy_variance_ge {r : ℕ} (x : Fin r → ℝ) {i j : Fin r} (hij : i ≠ j) :
    (x i - x j) ^ 2 / 2 ≤
      ∑ k : Fin r, x k ^ 2 - (1 / (r : ℝ)) * (∑ k : Fin r, x k) ^ 2 := by
  have hr2 : 2 ≤ r := by
    have hcard : 2 ≤ Fintype.card (Fin r) :=
      Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
    simpa [Fintype.card_fin] using hcard
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  let μ : ℝ := (∑ k : Fin r, x k) / (r : ℝ)
  have hvar : ∑ k : Fin r, (x k - μ) ^ 2 =
      ∑ k : Fin r, x k ^ 2 - (1 / (r : ℝ)) * (∑ k : Fin r, x k) ^ 2 := by
    have h1 : ∀ k : Fin r, (x k - μ) ^ 2 = x k ^ 2 - 2 * μ * x k + μ ^ 2 := fun k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : ∑ k : Fin r, x k = (r : ℝ) * μ := by
      dsimp [μ]
      field_simp [hr0]
    rw [hsum]
    field_simp [hr0]
    ring
  rw [← hvar]
  have hsub : (x i - μ) ^ 2 + (x j - μ) ^ 2 ≤ ∑ k : Fin r, (x k - μ) ^ 2 := by
    have hpair : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun k _ _ ↦ sq_nonneg (x k - μ))
    rwa [Finset.sum_pair hij] at hle
  have hpair_sq : (x i - x j) ^ 2 / 2 ≤ (x i - μ) ^ 2 + (x j - μ) ^ 2 := by
    nlinarith [sq_nonneg ((x i - μ) + (x j - μ))]
  exact hpair_sq.trans hsub

/-- Squared singular-value spread bound: for any `[NeZero r]` and `S : Matrix (Fin r) (Fin r) ℝ`,
`σ_0(S)^2 - σ_{r-1}(S)^2 ≤ √2 * robustnessRegularizer S`. -/
theorem singularValue_sq_diff_le_sqrt_two_mul_regularizer {r : ℕ} [NeZero r]
    (S : Matrix (Fin r) (Fin r) ℝ) :
    (Matrix.toEuclideanLin S).singularValues 0 ^ 2 -
        (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2 ≤
      Real.sqrt 2 * robustnessRegularizer S := by
  let x : Fin r → ℝ := fun k ↦ (Matrix.toEuclideanLin S).singularValues k ^ 2
  have hr_pos : 0 < r := NeZero.pos r
  rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr2
  · subst hr1
    simp only [Nat.sub_self, sub_self]
    exact mul_nonneg (Real.sqrt_nonneg 2) (robustnessRegularizer_nonneg S)
  · have hne : (⟨0, hr_pos⟩ : Fin r) ≠ ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := by
      intro h
      have hv : (0 : ℕ) = r - 1 := congrArg Fin.val h
      omega
    have hv := von_szokefalvi_nagy_variance_ge x hne
    rw [← robustnessRegularizerSq_eq_sum_sq_singularValues hr_pos S] at hv
    have hanti : (Matrix.toEuclideanLin S).singularValues (r - 1) ≤
        (Matrix.toEuclideanLin S).singularValues 0 :=
      (Matrix.toEuclideanLin S).singularValues_antitone (Nat.zero_le (r - 1))
    have hnonneg0 : 0 ≤ (Matrix.toEuclideanLin S).singularValues 0 :=
      LinearMap.singularValues_nonneg (Matrix.toEuclideanLin S) 0
    have hnonneg1 : 0 ≤ (Matrix.toEuclideanLin S).singularValues (r - 1) :=
      LinearMap.singularValues_nonneg (Matrix.toEuclideanLin S) (r - 1)
    have hx_diff : 0 ≤ x ⟨0, hr_pos⟩ - x ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := by
      dsimp [x]
      have : (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2 ≤
          (Matrix.toEuclideanLin S).singularValues 0 ^ 2 := by nlinarith
      linarith
    have hsq : (x ⟨0, hr_pos⟩ - x ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) ^ 2 ≤
        (Real.sqrt 2 * robustnessRegularizer S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hle := (sq_le_sq₀ hx_diff
      (mul_nonneg (Real.sqrt_nonneg 2) (robustnessRegularizer_nonneg S))).mp hsq
    simpa [x] using hle

/-- A real square matrix `S : Matrix (Fin r) (Fin r) ℝ` (`[NeZero r]`) is invertible (`IsUnit S`)
if and only if its smallest singular value `σ_{r-1}(S)` is strictly positive. -/
theorem isUnit_iff_singularValues_pred_pos {r : ℕ} [NeZero r] (S : Matrix (Fin r) (Fin r) ℝ) :
    IsUnit S ↔ 0 < (Matrix.toEuclideanLin S).singularValues (r - 1) := by
  refine ⟨Matrix.singularValues_pred_pos_of_isUnit, fun hpos ↦ ?_⟩
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary S
  set σ : Fin r → ℝ := fun i ↦ (Matrix.toEuclideanLin S).singularValues i
  have hpos_all : ∀ i : Fin r, 0 < σ i := fun i ↦ by
    have hle : (Matrix.toEuclideanLin S).singularValues (r - 1) ≤ σ i :=
      (Matrix.toEuclideanLin S).singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)
    exact lt_of_lt_of_le hpos hle
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal σ
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i ↦ (σ i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin r ↦ σ i * (σ i)⁻¹) = 1 := funext fun i ↦
      mul_inv_cancel₀ (hpos_all i).ne'
    rw [h1]
    exact Matrix.diagonal_one
  let B : Matrix (Fin r) (Fin r) ℝ :=
    (star V : Matrix.unitaryGroup (Fin r) ℝ) * Dinv * (star U : Matrix.unitaryGroup (Fin r) ℝ)
  have hSB : S * B = 1 := by
    have hSVD' : S = (U : Matrix (Fin r) (Fin r) ℝ) * D * (V : Matrix (Fin r) (Fin r) ℝ) := by
      simpa [D, σ] using hSVD
    calc
      S * B
        = (U : Matrix (Fin r) (Fin r) ℝ) * D *
            ((V : Matrix (Fin r) (Fin r) ℝ) * (star V : Matrix (Fin r) (Fin r) ℝ)) *
            Dinv * (star U : Matrix (Fin r) (Fin r) ℝ) := by
          dsimp [B]
          rw [hSVD']
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one, Matrix.mul_assoc _ D Dinv, hDDinv,
            Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
  have hdet : S.det * B.det = 1 := by rw [← Matrix.det_mul, hSB, Matrix.det_one]
  have hdet_ne : S.det ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

/-- Logarithmic Euclidean condition-number bound: for any nonsingular
`S : Matrix (Fin r) (Fin r) ℝ` with `[NeZero r]`,
`Real.log S.l2CondNumber ≤ robustnessRegularizer S / (Real.sqrt 2 * σ_{r-1}(S) ^ 2)`. -/
theorem log_l2CondNumber_le_regularizer {r : ℕ} [NeZero r]
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S) :
    Real.log S.l2CondNumber ≤
      robustnessRegularizer S /
        (Real.sqrt 2 * (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2) := by
  set σ₀ : ℝ := (Matrix.toEuclideanLin S).singularValues 0
  set σr : ℝ := (Matrix.toEuclideanLin S).singularValues (r - 1)
  have hσr_pos : 0 < σr := Matrix.singularValues_pred_pos_of_isUnit hS
  have hσr_le_σ₀ : σr ≤ σ₀ :=
    (Matrix.toEuclideanLin S).singularValues_antitone (Nat.zero_le (r - 1))
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσr_pos hσr_le_σ₀
  have hcond : S.l2CondNumber = σ₀ / σr := Matrix.l2CondNumber_eq_div_singularValues hS
  have hsq_pos : 0 < σr ^ 2 := sq_pos_of_pos hσr_pos
  have hlog_sq : Real.log (σ₀ / σr) = (1 / 2 : ℝ) * Real.log (σ₀ ^ 2 / σr ^ 2) := by
    have hdiv : σ₀ ^ 2 / σr ^ 2 = (σ₀ / σr) ^ 2 := by ring
    rw [hdiv, Real.log_pow]
    ring
  have hlog_sub : Real.log (σ₀ ^ 2 / σr ^ 2) ≤ (σ₀ ^ 2 - σr ^ 2) / σr ^ 2 := by
    have hmvt := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hσ₀_pos) hsq_pos)
    have hsub : σ₀ ^ 2 / σr ^ 2 - 1 = (σ₀ ^ 2 - σr ^ 2) / σr ^ 2 := by
      field_simp [hsq_pos.ne']
    linarith
  have hdiff := singularValue_sq_diff_le_sqrt_two_mul_regularizer S
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hcond, hlog_sq]
  calc
    (1 / 2 : ℝ) * Real.log (σ₀ ^ 2 / σr ^ 2)
      ≤ (1 / 2 : ℝ) * ((σ₀ ^ 2 - σr ^ 2) / σr ^ 2) := by linarith
    _ ≤ (1 / 2 : ℝ) * ((Real.sqrt 2 * robustnessRegularizer S) / σr ^ 2) := by
        gcongr
    _ = robustnessRegularizer S / (Real.sqrt 2 * σr ^ 2) := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hsqrt2.ne', hsq_pos.ne']
        nlinarith [h2]

/-- Exponential Euclidean condition-number bound: for any nonsingular square matrix
`S : Matrix (Fin r) (Fin r) ℝ` with `[NeZero r]`,
`S.l2CondNumber ≤ Real.exp (robustnessRegularizer S / (Real.sqrt 2 * σ_{r-1}(S) ^ 2))`. -/
theorem l2CondNumber_le_exp_regularizer {r : ℕ} [NeZero r]
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : IsUnit S) :
    S.l2CondNumber ≤
      Real.exp (robustnessRegularizer S /
        (Real.sqrt 2 * (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2)) := by
  have hcond_pos : 0 < S.l2CondNumber := by
    rw [Matrix.l2CondNumber_eq_div_singularValues hS]
    have hσr := Matrix.singularValues_pred_pos_of_isUnit hS
    have hle := (Matrix.toEuclideanLin S).singularValues_antitone (Nat.zero_le (r - 1))
    exact div_pos (lt_of_lt_of_le hσr hle) hσr
  have hlog := log_l2CondNumber_le_regularizer hS
  calc
    S.l2CondNumber = Real.exp (Real.log S.l2CondNumber) := (Real.exp_log hcond_pos).symm
    _ ≤ Real.exp (robustnessRegularizer S /
          (Real.sqrt 2 * (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2)) :=
        Real.exp_le_exp.mpr hlog

/-- Exponential Euclidean condition-number bound stated directly under positivity of the smallest
singular value `0 < (Matrix.toEuclideanLin S).singularValues (r - 1)`: both `S.l2CondNumber` and
`S.pinvL2CondNumber` are bounded above by
`Real.exp (robustnessRegularizer S / (Real.sqrt 2 * σ_{r-1}(S) ^ 2))`. -/
theorem l2CondNumber_le_exp_regularizer_of_singularValues_pos {r : ℕ} [NeZero r]
    {S : Matrix (Fin r) (Fin r) ℝ}
    (hσ : 0 < (Matrix.toEuclideanLin S).singularValues (r - 1)) :
    S.l2CondNumber ≤
        Real.exp (robustnessRegularizer S /
          (Real.sqrt 2 * (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2)) ∧
      S.pinvL2CondNumber ≤
        Real.exp (robustnessRegularizer S /
          (Real.sqrt 2 * (Matrix.toEuclideanLin S).singularValues (r - 1) ^ 2)) := by
  have hS : IsUnit S := (isUnit_iff_singularValues_pred_pos S).mpr hσ
  have hbound := l2CondNumber_le_exp_regularizer hS
  refine ⟨hbound, ?_⟩
  rwa [Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit hS]

end ConditionNumberBound

/-! ### 2. Orthonormal Factorization Conditioning -/

section OrthonormalConditioning

/-- A real matrix `U : Matrix m r ℝ` with orthonormal columns (`Uᵀ * U = 1`) induces a
`LinearIsometry` from `EuclideanSpace ℝ r` into `EuclideanSpace ℝ m`. -/
noncomputable def orthonormalColsLinearIsometry {m r : Type*} [Fintype m]
    [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) :
    EuclideanSpace ℝ r →ₗᵢ[ℝ] EuclideanSpace ℝ m where
  toLinearMap := U.toEuclideanLin
  norm_map' x := by
    classical
    have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have h1 : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℝ =
          ⟪x, (Uᵀ * (1 : Matrix m m ℝ) * U).toEuclideanLin x⟫_ℝ := by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix m m ℝ) x
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply] using h
      rw [h1, Matrix.mul_one, hU, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two-sided isometric embedding by matrices with orthonormal columns (`Uᵀ * U = 1`, `Vᵀ * V = 1`)
preserves all singular values:
`(Matrix.toEuclideanLin (U * S * Vᵀ)).singularValues = (Matrix.toEuclideanLin S).singularValues`. -/
theorem singularValues_isometric_embed {m n r₁ r₂ : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {V : Matrix n r₂ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix r₁ r₂ ℝ) :
    (Matrix.toEuclideanLin (U * S * Vᵀ)).singularValues =
      (Matrix.toEuclideanLin S).singularValues := by
  classical
  let U_iso := orthonormalColsLinearIsometry hU
  let V_iso := orthonormalColsLinearIsometry hV
  have hcomp : Matrix.toEuclideanLin (U * S * Vᵀ) =
      U_iso.toLinearMap ∘ₗ (Matrix.toEuclideanLin S ∘ₗ LinearMap.adjoint V_iso.toLinearMap) := by
    have hU_lin : U_iso.toLinearMap = U.toEuclideanLin := rfl
    have hV_adj : LinearMap.adjoint V_iso.toLinearMap = Vᵀ.toEuclideanLin := by
      change LinearMap.adjoint V.toEuclideanLin = Vᵀ.toEuclideanLin
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp
    rw [hU_lin, hV_adj]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]
  rw [hcomp, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]

/-- Left and right isometric embedding by matrices with orthonormal columns preserves the Euclidean
operator norm: `‖U * S * Vᵀ‖ = ‖S‖`. -/
theorem l2_opNorm_isometric_embed {m n r₁ r₂ : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {V : Matrix n r₂ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix r₁ r₂ ℝ) :
    ‖U * S * Vᵀ‖ = ‖S‖ := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_eq_singularValues_zero,
    singularValues_isometric_embed hU hV S]

/-- Under orthonormal columns (`Uᵀ * U = 1`, `Vᵀ * V = 1`), the Moore–Penrose pseudoinverse of
`U * S * Vᵀ` equals `V * S.pinv * Uᵀ`. -/
theorem pinv_isometric_embed {m n r₁ r₂ : Type*}
    [Fintype m] [Fintype n]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {V : Matrix n r₂ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix r₁ r₂ ℝ) :
    (U * S * Vᵀ).pinv = V * S.pinv * Uᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hAG : (U * S * Vᵀ) * (V * S.pinv * Uᵀ) = U * (S * S.pinv) * Uᵀ := by
    calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
        = U * S * (Vᵀ * V) * S.pinv * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * S * S.pinv * Uᵀ := by rw [hV, Matrix.mul_one]
      _ = U * (S * S.pinv) * Uᵀ := by simp only [Matrix.mul_assoc]
  have hGA : (V * S.pinv * Uᵀ) * (U * S * Vᵀ) = V * (S.pinv * S) * Vᵀ := by
    calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
        = V * S.pinv * (Uᵀ * U) * S * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * S.pinv * S * Vᵀ := by rw [hU, Matrix.mul_one]
      _ = V * (S.pinv * S) * Vᵀ := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * S * Vᵀ) * (V * S.pinv * Uᵀ) * (U * S * Vᵀ)
        = U * (S * S.pinv) * (Uᵀ * U) * S * Vᵀ := by
          rw [hAG]; simp only [Matrix.mul_assoc]
      _ = U * (S * S.pinv * S) * Vᵀ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * S * Vᵀ := by rw [Matrix.mul_pinv_mul_self]
  · calc (V * S.pinv * Uᵀ) * (U * S * Vᵀ) * (V * S.pinv * Uᵀ)
        = V * (S.pinv * S) * (Vᵀ * V) * S.pinv * Uᵀ := by
          rw [hGA]; simp only [Matrix.mul_assoc]
      _ = V * (S.pinv * S * S.pinv) * Uᵀ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * S.pinv * Uᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hAG]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose U (Matrix.isHermitian_mul_pinv S)
  · rw [hGA]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_pinv_mul S)

/-- Isometric embedding by orthonormal columns preserves the Euclidean operator norm of the
Moore–Penrose pseudoinverse: `‖(U * S * Vᵀ).pinv‖ = ‖S.pinv‖`. -/
theorem l2_opNorm_pinv_isometric_embed {m n r₁ r₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {V : Matrix n r₂ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix r₁ r₂ ℝ) :
    ‖(U * S * Vᵀ).pinv‖ = ‖S.pinv‖ := by
  rw [pinv_isometric_embed hU hV S]
  exact l2_opNorm_isometric_embed hV hU S.pinv

/-- Orthonormal column factorization preserves the Moore–Penrose Euclidean condition number
`Matrix.pinvL2CondNumber`: `(U * S * Vᵀ).pinvL2CondNumber = S.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_isometric_embed {m n r₁ r₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {V : Matrix n r₂ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix r₁ r₂ ℝ) :
    (U * S * Vᵀ).pinvL2CondNumber = S.pinvL2CondNumber := by
  rw [Matrix.pinvL2CondNumber_def, Matrix.pinvL2CondNumber_def,
    l2_opNorm_isometric_embed hU hV S, l2_opNorm_pinv_isometric_embed hU hV S]

/-- For orthonormal-column `U, V` and nonsingular `S`,
`(U * S * Vᵀ).pinvL2CondNumber = S.l2CondNumber`. -/
theorem pinvL2CondNumber_isometric_embed_of_isUnit {m n r : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {S : Matrix r r ℝ} (hS : IsUnit S) :
    (U * S * Vᵀ).pinvL2CondNumber = S.l2CondNumber := by
  rw [pinvL2CondNumber_isometric_embed hU hV S,
    Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit hS]

end OrthonormalConditioning

end Papers.arxiv_2505_08022
