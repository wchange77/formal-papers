module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurbek Tastan, Stefanos Laskaridis, Martin
   Takac, Karthik Nandakumar, Samuel Horvath, "LoFT: Low-Rank Adaptation That Behaves Like Full
   Fine-Tuning", arXiv:2505.21289 (v1), https://arxiv.org/abs/2505.21289. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2505_21289.LoFTAdamW
public import Papers.arxiv_2505_21289.ProjectionAndGradient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Theoretical Properties of LoFT for Matrix Factorization (Appendix B)

Formalizes Appendix B (*Theoretical Properties of LoFT for Matrix Factorization*) of *"LoFT:
Low-Rank Adaptation That Behaves Like Full Fine-Tuning"* (`arXiv:2505.21289v1`,
`iclr2026_conference.tex:557-629`) under standard Lean axioms:

1. **Matrix factorization objective and Frobenius gradients** (`eq:matrix_factorization`, lines
   `563-580`): defines `mfFullObj` and `mfObj`, proves nonnegativity and zero characterizations,
   and derives the exact Frobenius gradients `∇_W f(W) = W - A`, `∇_U f(U, V) = (U Vᵀ - A) V`,
   and `∇_V f(U, V) = (U Vᵀ - A)ᵀ U`.
2. **Smoothness of unscaled vs. scaled LoRA gradients** (lines `593-604`): proves the unscaled
   gradient difference `(U₁ - U₂) * (Vᵀ * V)` and unbounded Lipschitz constant, then proves that
   the scaled LoFT gradient is `1`-smooth under full column rank (`= 1 * ‖U₁ - U₂‖_F`) and
   unconditionally (`≤ 1 * ‖U₁ - U₂‖_F`, even when `V` or `U` is rank-deficient).
3. **Subspace invariance and exact recovery of GD with momentum** (repaired Lemma 1, lines
   `572-593`): defines `FullGDMomState` / `fullGDMomRollout` (matching eqs. `(228)` & `(589)`) and
   `LoFTGDMomState` / `loftGDMomRollout`, proves exact trajectory recovery whenever `A = Usvd * S *
   Vsvdᵀ` has orthonormal factor subspaces and the trajectory preserves full column rank,
   specializes to `Matrix.CompactSVD`, and deduces single-step exact optimality for `η = 1, β₁ = 0`.
4. **Alternating least squares equivalence** (Lemma 2, lines `607-628`): defines `alsUpdateU` and
   `alsUpdateV` (identifying `η = 1, β₁ = 0` LoFT-GD steps), proves the orthogonal residual
   projection identities, unconditional global block optimality, and objective monotonicity along
   `η = 1, β₁ = 0` LoFT-GD rollouts.
5. **Concrete `Fin 2 × Fin 2` witnesses**: exhibits explicit rank-`1` `CompactSVD` recovery and
   1-step convergence witnesses (`lemma1_fin_two_rank_one_witness`) and a rank-`2` strict-decrease
   and block-optimality witness (`lemma2_als_fin_two_witness`).

## Main declarations

- `Papers.«arxiv-2505.21289».mfFullObj`, `Papers.«arxiv-2505.21289».mfObj`,
  `Papers.«arxiv-2505.21289».hasGradientAt_mfFullObj`,
  `Papers.«arxiv-2505.21289».gradient_mfFullObj`,
  `Papers.«arxiv-2505.21289».hasGradientAt_mfObj_left`,
  `Papers.«arxiv-2505.21289».hasGradientAt_mfObj_right`,
  `Papers.«arxiv-2505.21289».gradient_mfObj_left`,
  `Papers.«arxiv-2505.21289».gradient_mfObj_right`.
- `Papers.«arxiv-2505.21289».gradient_mfObj_left_sub`,
  `Papers.«arxiv-2505.21289».gradient_mfObj_right_sub`,
  `Papers.«arxiv-2505.21289».unscaledGrad_mfObj_left_lip_unbounded`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_left_sub_eq_of_mulVec_injective`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_left_smooth_eq_of_mulVec_injective`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_left_smooth_le`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_right_sub_eq_of_mulVec_injective`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_right_smooth_eq_of_mulVec_injective`,
  `Papers.«arxiv-2505.21289».scaledGrad_mfObj_right_smooth_le`.
- `Papers.«arxiv-2505.21289».FullGDMomState`, `Papers.«arxiv-2505.21289».fullGDMomStep`,
  `Papers.«arxiv-2505.21289».fullGDMomRollout`, `Papers.«arxiv-2505.21289».LoFTGDMomState`,
  `Papers.«arxiv-2505.21289».loftGDMomStep`, `Papers.«arxiv-2505.21289».loftGDMomRollout`,
  `Papers.«arxiv-2505.21289».mulVec_injective_mul_iff_isUnit`,
  `Papers.«arxiv-2505.21289».lemma1_subspace_recovery`,
  `Papers.«arxiv-2505.21289».lemma1_compactSVD_recovery`,
  `Papers.«arxiv-2505.21289».loft_gd_one_step_optimal_of_mul_eq_one`,
  `Papers.«arxiv-2505.21289».loft_gd_one_step_optimal`.
- `Papers.«arxiv-2505.21289».alsUpdateU`, `Papers.«arxiv-2505.21289».alsUpdateV`,
  `Papers.«arxiv-2505.21289».alsUpdateU_residual`,
  `Papers.«arxiv-2505.21289».alsUpdateV_residual`,
  `Papers.«arxiv-2505.21289».lemma2_als_U_optimal`,
  `Papers.«arxiv-2505.21289».lemma2_als_V_optimal`,
  `Papers.«arxiv-2505.21289».lemma2_loft_gd_eta_one_monotone`.
- `Papers.«arxiv-2505.21289».lemma1_fin_two_rank_one_witness`,
  `Papers.«arxiv-2505.21289».lemma2_als_fin_two_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix

/-! ### 1. Matrix Factorization Objective and Frobenius Gradients -/

section ObjectiveAndGradient

/-- Full-space matrix factorization objective `W ↦ (1 / 2) * ‖W - A‖_F^2`. -/
noncomputable def mfFullObj {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.matrixFrobNorm (W - A) ^ 2

/-- Definitional expansion of `mfFullObj`. -/
theorem mfFullObj_def {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) :
    mfFullObj A W = (1 / 2 : ℝ) * Matrix.matrixFrobNorm (W - A) ^ 2 := rfl

/-- Nonnegativity of `mfFullObj`. -/
theorem mfFullObj_nonneg {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) :
    0 ≤ mfFullObj A W :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- Exact vanishing of `mfFullObj` at `W = A`. -/
@[simp] theorem mfFullObj_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    mfFullObj A A = 0 := by
  simp [mfFullObj_def]

/-- Characterization of global zeros of `mfFullObj`: `mfFullObj A W = 0 ↔ W = A`. -/
@[simp] theorem mfFullObj_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A W : Matrix m n ℝ) :
    mfFullObj A W = 0 ↔ W = A := by
  rw [mfFullObj_def, mul_eq_zero]
  simp [sub_eq_zero]

/-- Factorized matrix factorization objective `(U, V) ↦ (1 / 2) * ‖U * Vᵀ - A‖_F^2`. -/
noncomputable def mfObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : ℝ :=
  mfFullObj A (U * Vᵀ)

/-- Definitional expansion of `mfObj`. -/
theorem mfObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    mfObj A U V = mfFullObj A (U * Vᵀ) := rfl

/-- Nonnegativity of `mfObj`. -/
theorem mfObj_nonneg {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    0 ≤ mfObj A U V :=
  mfFullObj_nonneg A (U * Vᵀ)

/-- Characterization of global zeros of `mfObj`: `mfObj A U V = 0 ↔ U * Vᵀ = A`. -/
@[simp] theorem mfObj_eq_zero_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    mfObj A U V = 0 ↔ U * Vᵀ = A :=
  mfFullObj_eq_zero_iff A (U * Vᵀ)

/-- Transposing the target and swapping factors preserves `mfObj`. -/
theorem mfObj_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    mfObj Aᵀ V U = mfObj A U V := by
  have htr : V * Uᵀ - Aᵀ = (U * Vᵀ - A)ᴴ := by
    change V * Uᵀ - Aᵀ = (U * Vᵀ - A)ᵀ
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [mfObj_def, mfFullObj_def, mfObj_def, mfFullObj_def, htr,
    Matrix.matrixFrobNorm_conjTranspose]

section FrobeniusGradients

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Exact Frobenius gradient of the full-space matrix factorization objective `mfFullObj A`:
`HasGradientAt (mfFullObj A) (W - A) W`. -/
theorem hasGradientAt_mfFullObj {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) :
    HasGradientAt (mfFullObj A) (W - A) W := by
  rw [hasGradientAt_iff_isLittleO]
  have hdiff : ∀ y : Matrix m n ℝ,
      mfFullObj A y - mfFullObj A W - ⟪W - A, y - W⟫_ℝ =
        (1 / 2 : ℝ) * Matrix.matrixFrobNorm (y - W) ^ 2 := by
    intro y
    rw [mfFullObj_def, mfFullObj_def, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
      Matrix.matrixFrobNorm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hdiff, Matrix.matrixFrobNorm_eq_frobenius_norm]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds W (by positivity : 0 < 2 * c)] with y hy
  have hnorm : ‖y - W‖ < 2 * c := by simpa [dist_eq_norm] using hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Explicit Frobenius gradient of `mfFullObj A`: `gradient (mfFullObj A) W = W - A`. -/
theorem gradient_mfFullObj {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) :
    gradient (mfFullObj A) W = W - A :=
  (hasGradientAt_mfFullObj A W).gradient

/-- Exact Frobenius gradient of `mfObj` with respect to the left factor `U`:
`HasGradientAt (fun U' ↦ mfObj A U' V) ((U * Vᵀ - A) * V) U`. -/
theorem hasGradientAt_mfObj_left {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    HasGradientAt (fun U' ↦ mfObj A U' V) ((U * Vᵀ - A) * V) U := by
  have hfull : HasGradientAt (mfFullObj A) (U * Vᵀ - A) (0 + U * Vᵀ) := by
    rw [zero_add]
    exact hasGradientAt_mfFullObj A (U * Vᵀ)
  have h := hasGradientAt_loraLeft (W₀ := (0 : Matrix m n ℝ)) hfull
  have hfun : (fun U' : Matrix m r ℝ ↦ mfFullObj A (0 + U' * Vᵀ)) = fun U' ↦ mfObj A U' V := by
    funext U'
    rw [zero_add]
    rfl
  rwa [hfun] at h

/-- Exact Frobenius gradient of `mfObj` with respect to the right factor `V`:
`HasGradientAt (fun V' ↦ mfObj A U V') ((U * Vᵀ - A)ᵀ * U) V`. -/
theorem hasGradientAt_mfObj_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    HasGradientAt (fun V' ↦ mfObj A U V') ((U * Vᵀ - A)ᵀ * U) V := by
  have hfull : HasGradientAt (mfFullObj A) (U * Vᵀ - A) (0 + U * Vᵀ) := by
    rw [zero_add]
    exact hasGradientAt_mfFullObj A (U * Vᵀ)
  have h := hasGradientAt_loraRight (W₀ := (0 : Matrix m n ℝ)) hfull
  have hfun : (fun V' : Matrix n r ℝ ↦ mfFullObj A (0 + U * V'ᵀ)) = fun V' ↦ mfObj A U V' := by
    funext V'
    rw [zero_add]
    rfl
  rwa [hfun] at h

/-- Explicit Frobenius gradient of `mfObj` with respect to `U`. -/
theorem gradient_mfObj_left {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradient (fun U' ↦ mfObj A U' V) U = (U * Vᵀ - A) * V :=
  (hasGradientAt_mfObj_left A U V).gradient

/-- Explicit Frobenius gradient of `mfObj` with respect to `V`. -/
theorem gradient_mfObj_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradient (fun V' ↦ mfObj A U V') V = (U * Vᵀ - A)ᵀ * U :=
  (hasGradientAt_mfObj_right A U V).gradient

end FrobeniusGradients

end ObjectiveAndGradient

/-! ### 2. Smoothness of Unscaled vs. Scaled LoRA Gradients -/

section Smoothness

section UnscaledSmoothness

open scoped Matrix.Norms.Frobenius

/-- Unscaled gradient difference with respect to `U`:
`∇_U f(U₁, V) - ∇_U f(U₂, V) = (U₁ - U₂) * (Vᵀ * V)`. -/
theorem gradient_mfObj_left_sub {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ) :
    gradient (fun U' ↦ mfObj A U' V) U₁ - gradient (fun U' ↦ mfObj A U' V) U₂ =
      (U₁ - U₂) * (Vᵀ * V) := by
  rw [gradient_mfObj_left, gradient_mfObj_left, ← Matrix.sub_mul, sub_sub_sub_cancel_right,
    ← Matrix.sub_mul, Matrix.mul_assoc]

/-- Symmetric unscaled gradient difference with respect to `V`:
`∇_V f(U, V₁) - ∇_V f(U, V₂) = (V₁ - V₂) * (Uᵀ * U)`. -/
theorem gradient_mfObj_right_sub {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ) :
    gradient (fun V' ↦ mfObj A U V') V₁ - gradient (fun V' ↦ mfObj A U V') V₂ =
      (V₁ - V₂) * (Uᵀ * U) := by
  rw [gradient_mfObj_right, gradient_mfObj_right, ← Matrix.sub_mul, ← Matrix.transpose_sub,
    sub_sub_sub_cancel_right, ← Matrix.mul_sub, ← Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Unbounded smoothness constant of the unscaled gradient**: for nonempty dimensions and any
target constant `L : ℝ`, there exist `U₁ ≠ U₂` and `V` whose unscaled gradient difference exceeds
`L * ‖U₁ - U₂‖_F`. -/
theorem unscaledGrad_mfObj_left_lip_unbounded {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Nonempty m] [Nonempty n] [Nonempty r] (A : Matrix m n ℝ) (L : ℝ) :
    ∃ (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ),
      U₁ ≠ U₂ ∧
      L * Matrix.matrixFrobNorm (U₁ - U₂) <
        Matrix.matrixFrobNorm
          (gradient (fun U' ↦ mfObj A U' V) U₁ - gradient (fun U' ↦ mfObj A U' V) U₂) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨k₀⟩ := ‹Nonempty r›
  let c : ℝ := Real.sqrt (max L 0 + 1)
  let U₁ : Matrix m r ℝ := Matrix.single i₀ k₀ 1
  let U₂ : Matrix m r ℝ := 0
  let V : Matrix n r ℝ := Matrix.single j₀ k₀ c
  have hne : U₁ ≠ U₂ := by
    intro h
    have h0 := congrArg (fun M : Matrix m r ℝ ↦ M i₀ k₀) h
    simp [U₁, U₂] at h0
  have hnorm_U : Matrix.matrixFrobNorm (U₁ - U₂) = 1 := by
    rw [sub_zero, Matrix.matrixFrobNorm_def]
    have hsum : (∑ i : m, ∑ k : r, ‖U₁ i k‖ ^ 2) = 1 := by
      simp [U₁, Matrix.single_apply, ite_and]
    rw [hsum, Real.sqrt_one]
  have hgrad : gradient (fun U' ↦ mfObj A U' V) U₁ - gradient (fun U' ↦ mfObj A U' V) U₂ =
      Matrix.single i₀ k₀ (c ^ 2) := by
    rw [gradient_mfObj_left_sub, sub_zero]
    ext i k
    simp only [U₁, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply]
    by_cases hk : k₀ = k <;> by_cases hi : i₀ = i <;> simp [hi, hk, sq]
  have hc2 : c ^ 2 = max L 0 + 1 := Real.sq_sqrt (by positivity)
  have hnorm_G : Matrix.matrixFrobNorm
      (gradient (fun U' ↦ mfObj A U' V) U₁ - gradient (fun U' ↦ mfObj A U' V) U₂) =
      max L 0 + 1 := by
    rw [hgrad, Matrix.matrixFrobNorm_def]
    have hsum : (∑ i : m, ∑ k : r, ‖Matrix.single i₀ k₀ (c ^ 2) i k‖ ^ 2) = (c ^ 2) ^ 2 := by
      simp [Matrix.single_apply, ite_and]
    rw [hsum, Real.sqrt_sq (by positivity), hc2]
  refine ⟨U₁, U₂, V, hne, ?_⟩
  rw [hnorm_U, hnorm_G, mul_one]
  exact lt_of_le_of_lt (le_max_left L 0) (lt_add_one _)

end UnscaledSmoothness

/-- Under full column rank (`Function.Injective V.mulVec`), the scaled LoFT gradient difference
with respect to `U` simplifies identically to `U₁ - U₂`. -/
theorem scaledGrad_mfObj_left_sub_eq_of_mulVec_injective {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) {V : Matrix n r ℝ}
    (hV : Function.Injective V.mulVec) :
    scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V = U₁ - U₂ := by
  classical
  have hunit : IsUnit (Vᵀ * V) := isUnit_transpose_mul_self_of_mulVec_injective hV
  have hdet : IsUnit (Vᵀ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V
      = ((U₁ * Vᵀ - A) * V - (U₂ * Vᵀ - A) * V) * (Vᵀ * V).pinv := by
          simp only [scaledGradU_def, Matrix.sub_mul]
    _ = ((U₁ - U₂) * (Vᵀ * V)) * (Vᵀ * V)⁻¹ := by
          rw [← Matrix.sub_mul, sub_sub_sub_cancel_right, ← Matrix.sub_mul,
            Matrix.IsUnit.pinv_eq_inv hunit]
          simp only [Matrix.mul_assoc]
    _ = (U₁ - U₂) * ((Vᵀ * V) * (Vᵀ * V)⁻¹) := Matrix.mul_assoc _ _ _
    _ = U₁ - U₂ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Under full column rank (`Function.Injective V.mulVec`), the scaled LoFT gradient with respect
to `U` has exact Frobenius Lipschitz constant `1`. -/
theorem scaledGrad_mfObj_left_smooth_eq_of_mulVec_injective {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (A : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    Matrix.matrixFrobNorm (scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V) =
      1 * Matrix.matrixFrobNorm (U₁ - U₂) := by
  rw [scaledGrad_mfObj_left_sub_eq_of_mulVec_injective A U₁ U₂ hV, one_mul]

/-- **Unconditional `1`-smoothness of the scaled LoFT gradient (`U`-side)**: even without full
column rank on `V`, `‖scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V‖_F ≤
1 * ‖U₁ - U₂‖_F`. -/
theorem scaledGrad_mfObj_left_smooth_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U₁ U₂ : Matrix m r ℝ) (V : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V) ≤
      1 * Matrix.matrixFrobNorm (U₁ - U₂) := by
  let B : Matrix r r ℝ := Vᵀ * V
  have hsub : scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V =
      scaledGradU (U₁ - U₂) B * Bᵀ := by
    calc scaledGradU (U₁ * Vᵀ - A) V - scaledGradU (U₂ * Vᵀ - A) V
        = ((U₁ * Vᵀ - A) * V - (U₂ * Vᵀ - A) * V) * B.pinv := by
            simp only [scaledGradU_def, B, Matrix.sub_mul]
      _ = (U₁ - U₂) * (B * B.pinv) := by
            rw [← Matrix.sub_mul, sub_sub_sub_cancel_right, ← Matrix.sub_mul]
            simp only [B, Matrix.mul_assoc]
      _ = (U₁ - U₂) * projCol B := by rw [projCol_eq_mul_pinv]
      _ = scaledGradU (U₁ - U₂) B * Bᵀ := (scaledGradU_mul_transpose (U₁ - U₂) B).symm
  rw [hsub, one_mul]
  exact matrixFrobNorm_scaledGradU_mul_transpose_le (U₁ - U₂) B

private lemma scaledGradV_mfObj_eq {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    scaledGradV (U * Vᵀ - A) U = scaledGradU (V * Uᵀ - Aᵀ) U := by
  rw [scaledGradV_def, scaledGradU_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Under full column rank (`Function.Injective U.mulVec`), the scaled LoFT gradient difference
with respect to `V` simplifies identically to `V₁ - V₂`. -/
theorem scaledGrad_mfObj_right_sub_eq_of_mulVec_injective {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) {U : Matrix m r ℝ} (V₁ V₂ : Matrix n r ℝ)
    (hU : Function.Injective U.mulVec) :
    scaledGradV (U * V₁ᵀ - A) U - scaledGradV (U * V₂ᵀ - A) U = V₁ - V₂ := by
  rw [scaledGradV_mfObj_eq, scaledGradV_mfObj_eq]
  exact scaledGrad_mfObj_left_sub_eq_of_mulVec_injective Aᵀ V₁ V₂ hU

/-- Under full column rank (`Function.Injective U.mulVec`), the scaled LoFT gradient with respect
to `V` has exact Frobenius Lipschitz constant `1`. -/
theorem scaledGrad_mfObj_right_smooth_eq_of_mulVec_injective {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] (A : Matrix m n ℝ) {U : Matrix m r ℝ}
    (V₁ V₂ : Matrix n r ℝ) (hU : Function.Injective U.mulVec) :
    Matrix.matrixFrobNorm (scaledGradV (U * V₁ᵀ - A) U - scaledGradV (U * V₂ᵀ - A) U) =
      1 * Matrix.matrixFrobNorm (V₁ - V₂) := by
  rw [scaledGrad_mfObj_right_sub_eq_of_mulVec_injective A V₁ V₂ hU, one_mul]

/-- **Unconditional `1`-smoothness of the scaled LoFT gradient (`V`-side)**: even without full
column rank on `U`, `‖scaledGradV (U * V₁ᵀ - A) U - scaledGradV (U * V₂ᵀ - A) U‖_F ≤
1 * ‖V₁ - V₂‖_F`. -/
theorem scaledGrad_mfObj_right_smooth_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V₁ V₂ : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (scaledGradV (U * V₁ᵀ - A) U - scaledGradV (U * V₂ᵀ - A) U) ≤
      1 * Matrix.matrixFrobNorm (V₁ - V₂) := by
  rw [scaledGradV_mfObj_eq, scaledGradV_mfObj_eq]
  exact scaledGrad_mfObj_left_smooth_le Aᵀ V₁ V₂ U

end Smoothness

/-! ### 3. Repaired Lemma 1: Subspace Invariance and Exact Recovery of GD with Momentum -/

section SubspaceRecovery

/-- State of full-space gradient descent with momentum on `mfFullObj A`. -/
@[ext]
structure FullGDMomState (m₀ n₀ : Type*) where
  /-- Number of completed update steps `k ≥ 0`. -/
  step : ℕ
  /-- Current full matrix iterate `W_k`. -/
  W : Matrix m₀ n₀ ℝ
  /-- First-order momentum accumulator `m_k`. -/
  m : Matrix m₀ n₀ ℝ

/-- Initial full-space GD-with-momentum state at `W₀` with zero initial momentum. -/
def FullGDMomState.init {m n : Type*} (W₀ : Matrix m n ℝ) : FullGDMomState m n :=
  ⟨0, W₀, 0⟩

/-- Definitional expansion of `FullGDMomState.init`. -/
theorem FullGDMomState.init_def {m n : Type*} (W₀ : Matrix m n ℝ) :
    FullGDMomState.init W₀ = { step := 0, W := W₀, m := 0 } := rfl

/-- Single full-space GD-with-momentum step on `mfFullObj A` (gradient `W - A`) with momentum
coefficient `β₁` and step size `η`. -/
noncomputable def fullGDMomStep {m n : Type*} (β₁ η : ℝ) (A : Matrix m n ℝ)
    (st : FullGDMomState m n) : FullGDMomState m n :=
  let m' := β₁ • st.m + (1 - β₁) • (st.W - A)
  { step := st.step + 1
    W := st.W - η • m'
    m := m' }

/-- Definitional expansion of `fullGDMomStep`. -/
theorem fullGDMomStep_def {m n : Type*} (β₁ η : ℝ) (A : Matrix m n ℝ)
    (st : FullGDMomState m n) :
    fullGDMomStep β₁ η A st =
      { step := st.step + 1
        W := st.W - η • (β₁ • st.m + (1 - β₁) • (st.W - A))
        m := β₁ • st.m + (1 - β₁) • (st.W - A) } := rfl

/-- `k`-step rollout of full-space GD with momentum on `mfFullObj A`. -/
noncomputable def fullGDMomRollout {m n : Type*} (β₁ η : ℝ) (A W₀ : Matrix m n ℝ) :
    ℕ → FullGDMomState m n
  | 0 => FullGDMomState.init W₀
  | k + 1 => fullGDMomStep β₁ η A (fullGDMomRollout β₁ η A W₀ k)

@[simp] theorem fullGDMomRollout_zero {m n : Type*} (β₁ η : ℝ) (A W₀ : Matrix m n ℝ) :
    fullGDMomRollout β₁ η A W₀ 0 = FullGDMomState.init W₀ := rfl

@[simp] theorem fullGDMomRollout_succ {m n : Type*} (β₁ η : ℝ) (A W₀ : Matrix m n ℝ) (k : ℕ) :
    fullGDMomRollout β₁ η A W₀ (k + 1) =
      fullGDMomStep β₁ η A (fullGDMomRollout β₁ η A W₀ k) := rfl

/-- Closed-form exponential moving average expansion of `(fullGDMomRollout β₁ η A W₀ k).m`. -/
theorem fullGDMomRollout_m_eq_sum {m n : Type*} (β₁ η : ℝ) (A W₀ : Matrix m n ℝ) (k : ℕ) :
    (fullGDMomRollout β₁ η A W₀ k).m =
      (1 - β₁) • ∑ i ∈ Finset.range k,
        β₁ ^ (k - 1 - i) • ((fullGDMomRollout β₁ η A W₀ i).W - A) := by
  induction k with
  | zero => simp [FullGDMomState.init]
  | succ k ih =>
    rw [fullGDMomRollout_succ, fullGDMomStep]
    dsimp only
    rw [ih, smul_comm, Finset.smul_sum]
    have hhead : (1 - β₁) • ∑ i ∈ Finset.range k,
          β₁ • (β₁ ^ (k - 1 - i) • ((fullGDMomRollout β₁ η A W₀ i).W - A)) =
        (1 - β₁) • ∑ i ∈ Finset.range k,
          β₁ ^ (k - i) • ((fullGDMomRollout β₁ η A W₀ i).W - A) := by
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [smul_smul, show k - i = (k - 1 - i) + 1 by omega, pow_succ']
    rw [hhead, Finset.sum_range_succ, smul_add]
    simp

/-- State of alternating LoFT-GD with momentum on `mfObj A`. -/
@[ext]
structure LoFTGDMomState (m₀ n₀ r₀ : Type*) where
  /-- Number of completed update steps `k ≥ 0`. -/
  step : ℕ
  /-- Current left factor `U_k`. -/
  U : Matrix m₀ r₀ ℝ
  /-- Current right factor `V_k`. -/
  V : Matrix n₀ r₀ ℝ
  /-- Previous left factor `U_{k-1}` to which `mV` is calibrated. -/
  Uprev : Matrix m₀ r₀ ℝ
  /-- Previous right factor `V_{k-1}` to which `mU` is calibrated. -/
  Vprev : Matrix n₀ r₀ ℝ
  /-- Calibrated first moment `m^U` for `U`-updates. -/
  mU : Matrix m₀ r₀ ℝ
  /-- Calibrated first moment `m^V` for `V`-updates. -/
  mV : Matrix n₀ r₀ ℝ
  /-- Alternating update flag (`true` updates `U`, `false` updates `V`). -/
  updateU : Bool

/-- Initial LoFT-GD-with-momentum state with zero calibrated moments and `Uprev = U₀`,
`Vprev = V₀`. -/
def LoFTGDMomState.init {m n r : Type*} (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ)
    (updateU : Bool := false) : LoFTGDMomState m n r :=
  { step := 0, U := U₀, V := V₀, Uprev := U₀, Vprev := V₀,
    mU := 0, mV := 0, updateU := updateU }

/-- Definitional expansion of `LoFTGDMomState.init`. -/
theorem LoFTGDMomState.init_def {m n r : Type*} (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ)
    (updateU : Bool) :
    LoFTGDMomState.init U₀ V₀ updateU =
      { step := 0, U := U₀, V := V₀, Uprev := U₀, Vprev := V₀,
        mU := 0, mV := 0, updateU := updateU } := rfl

/-- Single alternating LoFT-GD-with-momentum step on `mfObj A` using `loftFirstMomStep`. -/
noncomputable def loftGDMomStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (β₁ η : ℝ) (A : Matrix m n ℝ) (st : LoFTGDMomState m n r) : LoFTGDMomState m n r :=
  let g := st.U * st.Vᵀ - A
  let mU' := loftFirstMomStep β₁ st.mU st.Vprev st.V g
  let mV' := loftFirstMomStep β₁ st.mV st.Uprev st.U gᵀ
  if st.updateU then
    { step := st.step + 1
      U := st.U - η • mU'
      V := st.V
      Uprev := st.U
      Vprev := st.V
      mU := mU'
      mV := mV'
      updateU := !st.updateU }
  else
    { step := st.step + 1
      U := st.U
      V := st.V - η • mV'
      Uprev := st.U
      Vprev := st.V
      mU := mU'
      mV := mV'
      updateU := !st.updateU }

/-- `k`-step rollout of alternating LoFT-GD with momentum on `mfObj A`. -/
noncomputable def loftGDMomRollout {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (β₁ η : ℝ) (A : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ)
    (updateU₀ : Bool := false) : ℕ → LoFTGDMomState m n r
  | 0 => LoFTGDMomState.init U₀ V₀ updateU₀
  | k + 1 => loftGDMomStep β₁ η A (loftGDMomRollout β₁ η A U₀ V₀ updateU₀ k)

@[simp] theorem loftGDMomRollout_zero {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (β₁ η : ℝ) (A : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU₀ : Bool) :
    loftGDMomRollout β₁ η A U₀ V₀ updateU₀ 0 = LoFTGDMomState.init U₀ V₀ updateU₀ := rfl

@[simp] theorem loftGDMomRollout_succ {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (β₁ η : ℝ) (A : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU₀ : Bool)
    (k : ℕ) :
    loftGDMomRollout β₁ η A U₀ V₀ updateU₀ (k + 1) =
      loftGDMomStep β₁ η A (loftGDMomRollout β₁ η A U₀ V₀ updateU₀ k) := rfl

/-- When `Q` has orthonormal columns (`Qᵀ * Q = 1`) and `X : Matrix r r ℝ`, `Q * X` has full
column rank if and only if `X` is invertible. -/
theorem mulVec_injective_mul_iff_isUnit {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1) (X : Matrix r r ℝ) :
    Function.Injective (Q * X).mulVec ↔ IsUnit X := by
  constructor
  · intro hQX
    have hX : Function.Injective X.mulVec := by
      intro x y hxy
      apply hQX
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    have hgram : IsUnit (Xᵀ * X) := isUnit_transpose_mul_self_of_mulVec_injective hX
    have hdet2 : (Xᵀ * X).det ≠ 0 :=
      IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hgram)
    have hdet : X.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose] at hdet2
      exact mul_self_ne_zero.mp hdet2
    exact (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hdet)
  · intro hX
    have hQinj : Function.Injective Q.mulVec :=
      (Matrix.isOrthonormalCols_iff.mpr hQ).mulVec_injective
    have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    have hXxy := hQinj hxy
    have hmul := congrArg (fun v ↦ X⁻¹ *ᵥ v) hXxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul X hdet, Matrix.one_mulVec] using hmul

private lemma projCol_mul_eq_mul_transpose_of_isOrthonormal {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Q : Matrix n r ℝ} (hQ : Qᵀ * Q = 1) {Y : Matrix r r ℝ} (hY : IsUnit Y) :
    projCol (Q * Y) = Q * Qᵀ := by
  rw [projCol_mul_eq_self_of_isUnit_right Q hY, projCol_def, hQ, Matrix.IsUnit.pinv_eq_inv
    isUnit_one, inv_one, Matrix.mul_one]

/-- Single-step invariant preservation for `loftGDMomStep` within the target subspaces spanned by
orthonormal `Usvd` and `Vsvd`. -/
theorem loftGDMomStep_subspace_recovery {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (β₁ η : ℝ) (Usvd : Matrix m r ℝ) (Vsvd : Matrix n r ℝ)
    (hUsvd : Usvdᵀ * Usvd = 1) (hVsvd : Vsvdᵀ * Vsvd = 1) (S : Matrix r r ℝ)
    (A : Matrix m n ℝ) (hA : A = Usvd * S * Vsvdᵀ)
    (st : LoFTGDMomState m n r) (fst : FullGDMomState m n)
    (hstep : st.step = fst.step)
    (hUV : ∃ X Y : Matrix r r ℝ, st.U = Usvd * X ∧ st.V = Vsvd * Y)
    (hprev : ∃ Xprev Yprev : Matrix r r ℝ, st.Uprev = Usvd * Xprev ∧ st.Vprev = Vsvd * Yprev)
    (hmUV : ∃ MU MV : Matrix r r ℝ, st.mU = Usvd * MU ∧ st.mV = Vsvd * MV)
    (hmU : st.mU * st.Vprevᵀ = fst.m) (hmV : st.Uprev * st.mVᵀ = fst.m)
    (hW : st.U * st.Vᵀ = fst.W)
    (hUinj : Function.Injective st.U.mulVec) (hVinj : Function.Injective st.V.mulVec) :
    let st' := loftGDMomStep β₁ η A st
    let fst' := fullGDMomStep β₁ η A fst
    st'.step = fst'.step ∧
      (∃ X' Y' : Matrix r r ℝ, st'.U = Usvd * X' ∧ st'.V = Vsvd * Y') ∧
      (∃ Xprev' Yprev' : Matrix r r ℝ, st'.Uprev = Usvd * Xprev' ∧ st'.Vprev = Vsvd * Yprev') ∧
      (∃ MU' MV' : Matrix r r ℝ, st'.mU = Usvd * MU' ∧ st'.mV = Vsvd * MV') ∧
      st'.mU * st'.Vprevᵀ = fst'.m ∧ st'.Uprev * st'.mVᵀ = fst'.m ∧
      st'.U * st'.Vᵀ = fst'.W := by
  obtain ⟨X, Y, hU_eq, hV_eq⟩ := hUV
  obtain ⟨Xprev, Yprev, hUp_eq, hVp_eq⟩ := hprev
  obtain ⟨MU, MV, hmU_eq, hmV_eq⟩ := hmUV
  have hXunit : IsUnit X := (mulVec_injective_mul_iff_isUnit hUsvd X).mp (hU_eq ▸ hUinj)
  have hYunit : IsUnit Y := (mulVec_injective_mul_iff_isUnit hVsvd Y).mp (hV_eq ▸ hVinj)
  have hprojU : projCol st.U = Usvd * Usvdᵀ := by
    rw [hU_eq]
    exact projCol_mul_eq_mul_transpose_of_isOrthonormal hUsvd hXunit
  have hprojV : projCol st.V = Vsvd * Vsvdᵀ := by
    rw [hV_eq]
    exact projCol_mul_eq_mul_transpose_of_isOrthonormal hVsvd hYunit
  let g := st.U * st.Vᵀ - A
  have hg_core : g = Usvd * (X * Yᵀ - S) * Vsvdᵀ := by
    dsimp only [g]
    rw [hU_eq, hV_eq, hA, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hm_core : fst.m = Usvd * (MU * Yprevᵀ) * Vsvdᵀ := by
    rw [← hmU, hmU_eq, hVp_eq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hm'_eq_core : (fullGDMomStep β₁ η A fst).m =
      Usvd * (β₁ • (MU * Yprevᵀ) + (1 - β₁) • (X * Yᵀ - S)) * Vsvdᵀ := by
    dsimp only [fullGDMomStep]
    rw [← hW]
    change β₁ • fst.m + (1 - β₁) • g = _
    rw [hm_core, hg_core]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hm'_eq_core_left : (fullGDMomStep β₁ η A fst).mᵀ =
      Vsvd * (β₁ • (MU * Yprevᵀ) + (1 - β₁) • (X * Yᵀ - S))ᵀ * Usvdᵀ := by
    rw [hm'_eq_core, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  let mU' := loftFirstMomStep β₁ st.mU st.Vprev st.V g
  let mV' := loftFirstMomStep β₁ st.mV st.Uprev st.U gᵀ
  have hmU'_factor : ∃ MU', mU' = Usvd * MU' := by
    refine ⟨β₁ • (MU * calibMat st.Vprev st.V) +
      (1 - β₁) • ((X * Yᵀ - S) * Vsvdᵀ * st.V * (st.Vᵀ * st.V).pinv), ?_⟩
    dsimp only [mU']
    rw [loftFirstMomStep_def, scaledGradU_def, hmU_eq, hg_core, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hmV'_factor : ∃ MV', mV' = Vsvd * MV' := by
    refine ⟨β₁ • (MV * calibMat st.Uprev st.U) +
      (1 - β₁) • ((X * Yᵀ - S)ᵀ * Usvdᵀ * st.U * (st.Uᵀ * st.U).pinv), ?_⟩
    dsimp only [mV']
    rw [loftFirstMomStep_def, scaledGradU_def, hmV_eq, hg_core, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hgW : g = fst.W - A := by dsimp only [g]; rw [hW]
  have hmU'_rec : mU' * st.Vᵀ = (fullGDMomStep β₁ η A fst).m := by
    dsimp only [mU']
    rw [loftFirstMomStep_mul_transpose, hmU, hgW, hprojV]
    change (fullGDMomStep β₁ η A fst).m * (Vsvd * Vsvdᵀ) = (fullGDMomStep β₁ η A fst).m
    rw [hm'_eq_core, Matrix.mul_assoc _ Vsvdᵀ, ← Matrix.mul_assoc Vsvdᵀ Vsvd, hVsvd,
      Matrix.one_mul]
  have hmV'_rec : st.U * mV'ᵀ = (fullGDMomStep β₁ η A fst).m := by
    have htr : mV' * st.Uᵀ = (fullGDMomStep β₁ η A fst).mᵀ := by
      dsimp only [mV']
      rw [loftFirstMomStep_mul_transpose]
      have hV_tr : st.mV * st.Uprevᵀ = fst.mᵀ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
          congrArg Matrix.transpose hmV
      rw [hV_tr, hgW, hprojU]
      change (β₁ • fst.m + (1 - β₁) • (fst.W - A))ᵀ * (Usvd * Usvdᵀ) = _
      change (fullGDMomStep β₁ η A fst).mᵀ * (Usvd * Usvdᵀ) = (fullGDMomStep β₁ η A fst).mᵀ
      rw [hm'_eq_core_left, Matrix.mul_assoc _ Usvdᵀ, ← Matrix.mul_assoc Usvdᵀ Usvd, hUsvd,
        Matrix.one_mul]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose htr
  obtain ⟨MU', hMU'⟩ := hmU'_factor
  obtain ⟨MV', hMV'⟩ := hmV'_factor
  cases hb : st.updateU
  · simp only [loftGDMomStep, hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [fullGDMomStep, hstep],
      ⟨X, Y - η • MV', hU_eq, ?_⟩,
      ⟨X, Y, hU_eq, hV_eq⟩, ⟨MU', MV', hMU', hMV'⟩, hmU'_rec, hmV'_rec, ?_⟩
    · change st.V - η • mV' = Vsvd * (Y - η • MV')
      rw [hV_eq, hMV', Matrix.mul_sub, Matrix.mul_smul]
    · dsimp only [fullGDMomStep]
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_smul]
      change st.U * st.Vᵀ - η • (st.U * mV'ᵀ) = _
      rw [hW, hmV'_rec]
      rfl
  · simp only [loftGDMomStep, hb, ↓reduceIte]
    refine ⟨by simp [fullGDMomStep, hstep],
      ⟨X - η • MU', Y, ?_, hV_eq⟩,
      ⟨X, Y, hU_eq, hV_eq⟩, ⟨MU', MV', hMU', hMV'⟩, hmU'_rec, hmV'_rec, ?_⟩
    · change st.U - η • mU' = Usvd * (X - η • MU')
      rw [hU_eq, hMU', Matrix.mul_sub, Matrix.mul_smul]
    · dsimp only [fullGDMomStep]
      rw [Matrix.sub_mul, Matrix.smul_mul]
      change st.U * st.Vᵀ - η • (mU' * st.Vᵀ) = _
      rw [hW, hmU'_rec]
      rfl

/-- **General orthonormal-subspace recovery**: if `A = Usvd * S * Vsvdᵀ` with orthonormal columns
`Usvd`, `Vsvd`, initialization lies in those subspaces (`U₀ = Usvd * X₀`, `V₀ = Vsvd * Y₀`), and
every iterate `j < k` preserves full column rank, then `k` steps of `loftGDMomRollout` remain in
the subspaces and exactly recover `fullGDMomRollout`. -/
theorem lemma1_subspace_recovery {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (β₁ η : ℝ) (Usvd : Matrix m r ℝ) (Vsvd : Matrix n r ℝ)
    (hUsvd : Usvdᵀ * Usvd = 1) (hVsvd : Vsvdᵀ * Vsvd = 1) (S : Matrix r r ℝ)
    (A : Matrix m n ℝ) (hA : A = Usvd * S * Vsvdᵀ) (X₀ Y₀ : Matrix r r ℝ)
    (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (hU₀ : U₀ = Usvd * X₀) (hV₀ : V₀ = Vsvd * Y₀)
    (updateU₀ : Bool) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ j
      Function.Injective sj.U.mulVec ∧ Function.Injective sj.V.mulVec) :
    let st := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ k
    let fst := fullGDMomRollout β₁ η A (U₀ * V₀ᵀ) k
    st.step = fst.step ∧
      (∃ Xk Yk : Matrix r r ℝ, st.U = Usvd * Xk ∧ st.V = Vsvd * Yk) ∧
      (∃ Xprev Yprev : Matrix r r ℝ, st.Uprev = Usvd * Xprev ∧ st.Vprev = Vsvd * Yprev) ∧
      (∃ MU MV : Matrix r r ℝ, st.mU = Usvd * MU ∧ st.mV = Vsvd * MV) ∧
      st.mU * st.Vprevᵀ = fst.m ∧ st.Uprev * st.mVᵀ = fst.m ∧
      st.U * st.Vᵀ = fst.W := by
  induction k with
  | zero =>
    simp only [loftGDMomRollout_zero, fullGDMomRollout_zero, LoFTGDMomState.init,
      FullGDMomState.init, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero,
      and_true, true_and]
    refine ⟨⟨X₀, Y₀, hU₀, hV₀⟩, ⟨X₀, Y₀, hU₀, hV₀⟩, ⟨0, 0, by simp, by simp⟩⟩
  | succ k ih =>
    have hprev := ih fun j hj ↦ hFullRank j (Nat.lt_succ_of_lt hj)
    have hrank := hFullRank k (Nat.lt_succ_self k)
    obtain ⟨hstep, hUV, hp, hmUV, hmU, hmV, hW⟩ := hprev
    rw [loftGDMomRollout_succ, fullGDMomRollout_succ]
    exact loftGDMomStep_subspace_recovery β₁ η Usvd Vsvd hUsvd hVsvd S A hA _ _
      hstep hUV hp hmUV hmU hmV hW hrank.1 hrank.2

/-- When `k ≥ 1`, full column rank along `j < k` forces the initial coordinate factors `X₀` and
`Y₀` to be invertible. -/
theorem isUnit_init_of_fullRank {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (β₁ η : ℝ) {Usvd : Matrix m r ℝ} {Vsvd : Matrix n r ℝ}
    (hUsvd : Usvdᵀ * Usvd = 1) (hVsvd : Vsvdᵀ * Vsvd = 1) (A : Matrix m n ℝ)
    {X₀ Y₀ : Matrix r r ℝ} {U₀ : Matrix m r ℝ} {V₀ : Matrix n r ℝ}
    (hU₀ : U₀ = Usvd * X₀) (hV₀ : V₀ = Vsvd * Y₀) (updateU₀ : Bool) {k : ℕ} (hk : 1 ≤ k)
    (hFullRank : ∀ j < k,
      let sj := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ j
      Function.Injective sj.U.mulVec ∧ Function.Injective sj.V.mulVec) :
    IsUnit X₀ ∧ IsUnit Y₀ := by
  obtain ⟨hU, hV⟩ := hFullRank 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [loftGDMomRollout_zero, LoFTGDMomState.init] at hU hV
  exact ⟨(mulVec_injective_mul_iff_isUnit hUsvd X₀).mp (hU₀ ▸ hU),
    (mulVec_injective_mul_iff_isUnit hVsvd Y₀).mp (hV₀ ▸ hV)⟩

/-- **Compact-SVD subspace recovery**: given a compact SVD `D` of `A`, subspace initialization
`U₀ = D.U * X₀`, `V₀ = D.V * Y₀`, and full column rank along `j < k`, `loftGDMomRollout` stays
within the singular subspaces and recovers `fullGDMomRollout` identically. -/
theorem lemma1_compactSVD_recovery {m n r : ℕ} (β₁ η : ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.CompactSVD m n r) (hD : D.IsCompactSVD A) (X₀ Y₀ : Matrix (Fin r) (Fin r) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (hU₀ : U₀ = D.U * X₀) (hV₀ : V₀ = D.V * Y₀) (updateU₀ : Bool) (k : ℕ)
    (hFullRank : ∀ j < k,
      let sj := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ j
      Function.Injective sj.U.mulVec ∧ Function.Injective sj.V.mulVec) :
    let st := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ k
    let fst := fullGDMomRollout β₁ η A (U₀ * V₀ᵀ) k
    st.step = fst.step ∧
      (∃ Xk Yk : Matrix (Fin r) (Fin r) ℝ, st.U = D.U * Xk ∧ st.V = D.V * Yk) ∧
      st.mU * st.Vprevᵀ = fst.m ∧ st.Uprev * st.mVᵀ = fst.m ∧
      st.U * st.Vᵀ = fst.W := by
  obtain ⟨hUsvd, hVsvd, _, hA⟩ := (Matrix.CompactSVD.isCompactSVD_iff D A).mp hD
  rw [Matrix.CompactSVD.eval_def] at hA
  have hrec := lemma1_subspace_recovery β₁ η D.U D.V hUsvd hVsvd (Matrix.diagonal D.s) A hA
    X₀ Y₀ U₀ V₀ hU₀ hV₀ updateU₀ k hFullRank
  obtain ⟨hstep, hUV, _, _, hmU, hmV, hW⟩ := hrec
  exact ⟨hstep, hUV, hmU, hmV, hW⟩

/-- **Single-step optimality corollary (`(1 - β₁) * η = 1`)**: starting in the singular
subspaces of a compact SVD `D` of `A` with invertible `X₀, Y₀`, a single step of LoFT-GD with
momentum reaches an exact factorization `(st 1).U * (st 1).Vᵀ = A` with zero matrix
factorization loss whenever `(1 - β₁) * η = 1` (e.g. `η = (1 - β₁)⁻¹` for `β₁ ≠ 1`, or
`β₁ = 0, η = 1`). Without `(1 - β₁) * η = 1`, one-step optimality at `η = 1` fails when
`β₁ ≠ 0` under Eq. (5) / line `589` (`erratum_lemma1_one_step_nonzero_momentum`). -/
theorem loft_gd_one_step_optimal_of_mul_eq_one {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (β₁ η : ℝ) (hstep : (1 - β₁) * η = 1) (D : Matrix.CompactSVD m n r) (hD : D.IsCompactSVD A)
    (X₀ Y₀ : Matrix (Fin r) (Fin r) ℝ) (hX₀ : IsUnit X₀) (hY₀ : IsUnit Y₀)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (hU₀ : U₀ = D.U * X₀) (hV₀ : V₀ = D.V * Y₀) (updateU₀ : Bool) :
    let st := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ 1
    st.U * st.Vᵀ = A ∧ mfObj A st.U st.V = 0 := by
  obtain ⟨hUsvd, hVsvd, _, _⟩ := (Matrix.CompactSVD.isCompactSVD_iff D A).mp hD
  have h0 : ∀ j < 1,
      let sj := loftGDMomRollout β₁ η A U₀ V₀ updateU₀ j
      Function.Injective sj.U.mulVec ∧ Function.Injective sj.V.mulVec := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine ⟨?_, ?_⟩
    · rw [loftGDMomRollout_zero, LoFTGDMomState.init, hU₀]
      exact (mulVec_injective_mul_iff_isUnit hUsvd X₀).mpr hX₀
    · rw [loftGDMomRollout_zero, LoFTGDMomState.init, hV₀]
      exact (mulVec_injective_mul_iff_isUnit hVsvd Y₀).mpr hY₀
  have hrec := lemma1_compactSVD_recovery β₁ η D hD X₀ Y₀ U₀ V₀ hU₀ hV₀ updateU₀ 1 h0
  obtain ⟨_, _, _, _, hW⟩ := hrec
  have hW1 : (fullGDMomRollout β₁ η A (U₀ * V₀ᵀ) 1).W = A := by
    simp only [fullGDMomRollout_succ, fullGDMomRollout_zero, fullGDMomStep, FullGDMomState.init,
      smul_zero, zero_add, smul_smul]
    rw [mul_comm η (1 - β₁), hstep, one_smul]
    abel
  have hUV : (loftGDMomRollout β₁ η A U₀ V₀ updateU₀ 1).U *
      (loftGDMomRollout β₁ η A U₀ V₀ updateU₀ 1).Vᵀ = A :=
    hW.trans hW1
  exact ⟨hUV, (mfObj_eq_zero_iff A _ _).mpr hUV⟩

/-- **Single-step optimality corollary (`η = 1`, `β₁ = 0`)**: starting in the singular subspaces
of a compact SVD `D` of `A` with invertible `X₀, Y₀`, a single step of momentum-free LoFT-GD
(`β₁ = 0`, `η = 1`) reaches an exact factorization `(st 1).U * (st 1).Vᵀ = A` with zero matrix
factorization loss. For `β₁ ≠ 0`, see `loft_gd_one_step_optimal_of_mul_eq_one` and
`erratum_lemma1_one_step_nonzero_momentum`. -/
theorem loft_gd_one_step_optimal {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.CompactSVD m n r) (hD : D.IsCompactSVD A) (X₀ Y₀ : Matrix (Fin r) (Fin r) ℝ)
    (hX₀ : IsUnit X₀) (hY₀ : IsUnit Y₀) (U₀ : Matrix (Fin m) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (hU₀ : U₀ = D.U * X₀) (hV₀ : V₀ = D.V * Y₀)
    (updateU₀ : Bool) :
    let st := loftGDMomRollout 0 1 A U₀ V₀ updateU₀ 1
    st.U * st.Vᵀ = A ∧ mfObj A st.U st.V = 0 :=
  loft_gd_one_step_optimal_of_mul_eq_one 0 1 (by norm_num) D hD X₀ Y₀ hX₀ hY₀ U₀ V₀ hU₀ hV₀
    updateU₀

end SubspaceRecovery

/-! ### 4. Lemma 2: LoFT-GD with `η = 1` Corresponds to Alternating Least Squares -/

section AlternatingLeastSquares

/-- Alternating least squares `U`-block update `U - scaledGradU (U * Vᵀ - A) V`. -/
noncomputable def alsUpdateU {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : Matrix m r ℝ :=
  U - scaledGradU (U * Vᵀ - A) V

/-- Definitional expansion of `alsUpdateU`. -/
theorem alsUpdateU_def {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    alsUpdateU A U V = U - scaledGradU (U * Vᵀ - A) V := rfl

/-- Alternating least squares `V`-block update `V - scaledGradV (U * Vᵀ - A) U`. -/
noncomputable def alsUpdateV {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) : Matrix n r ℝ :=
  V - scaledGradV (U * Vᵀ - A) U

/-- Definitional expansion of `alsUpdateV`. -/
theorem alsUpdateV_def {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    alsUpdateV A U V = V - scaledGradV (U * Vᵀ - A) U := rfl

/-- Relates `alsUpdateV A U V` to `alsUpdateU Aᵀ V U`. -/
theorem alsUpdateV_eq_alsUpdateU_transpose {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    alsUpdateV A U V = alsUpdateU Aᵀ V U := by
  rw [alsUpdateV_def, alsUpdateU_def, scaledGradV_mfObj_eq]

/-- When `st.updateU = true`, one `η = 1, β₁ = 0` LoFT-GD step applies `alsUpdateU`. -/
theorem loftGDMomStep_eta_one_true {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (st : LoFTGDMomState m n r) (h : st.updateU = true) :
    (loftGDMomStep 0 1 A st).U = alsUpdateU A st.U st.V ∧
      (loftGDMomStep 0 1 A st).V = st.V := by
  simp [loftGDMomStep, h, loftFirstMomStep_def, alsUpdateU_def]

/-- When `st.updateU = false`, one `η = 1, β₁ = 0` LoFT-GD step applies `alsUpdateV`. -/
theorem loftGDMomStep_eta_one_false {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (st : LoFTGDMomState m n r) (h : st.updateU = false) :
    (loftGDMomStep 0 1 A st).U = st.U ∧
      (loftGDMomStep 0 1 A st).V = alsUpdateV A st.U st.V := by
  simp [loftGDMomStep, h, loftFirstMomStep_def, alsUpdateV_def, scaledGradV_def, scaledGradU_def]

/-- Orthogonal residual projection for `alsUpdateU`:
`(alsUpdateU A U V) * Vᵀ - A = (U * Vᵀ - A) * (1 - projCol V)`. -/
theorem alsUpdateU_residual {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    alsUpdateU A U V * Vᵀ - A = (U * Vᵀ - A) * (1 - projCol V) := by
  rw [alsUpdateU_def, Matrix.sub_mul, scaledGradU_mul_transpose, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- Symmetric orthogonal residual projection for `alsUpdateV`:
`U * (alsUpdateV A U V)ᵀ - A = (1 - projCol U) * (U * Vᵀ - A)`. -/
theorem alsUpdateV_residual {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    U * (alsUpdateV A U V)ᵀ - A = (1 - projCol U) * (U * Vᵀ - A) := by
  rw [alsUpdateV_def, Matrix.transpose_sub, Matrix.mul_sub, mul_scaledGradV_transpose,
    Matrix.sub_mul, Matrix.one_mul]
  abel

/-- Projection form of the `alsUpdateU` residual independent of `U`:
`(alsUpdateU A U V) * Vᵀ - A = -(A - scaledGradU A V * Vᵀ)`. -/
theorem alsUpdateU_residual_eq_neg {m n r : Type*} [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    alsUpdateU A U V * Vᵀ - A = -(A - scaledGradU A V * Vᵀ) := by
  have hUV : U * Vᵀ * projCol V = U * Vᵀ := by
    rw [Matrix.mul_assoc, mul_projCol_self]
  calc alsUpdateU A U V * Vᵀ - A
      = (U * Vᵀ - A) - (U * Vᵀ - A) * projCol V := by
          rw [alsUpdateU_def, Matrix.sub_mul, scaledGradU_mul_transpose]
          abel
    _ = (U * Vᵀ - A) - (U * Vᵀ * projCol V - A * projCol V) := by rw [Matrix.sub_mul]
    _ = -(A - scaledGradU A V * Vᵀ) := by
          rw [hUV, scaledGradU_mul_transpose]
          abel

/-- Projection form of the `alsUpdateV` residual independent of `V`:
`U * (alsUpdateV A U V)ᵀ - A = -(A - U * (scaledGradV A U)ᵀ)`. -/
theorem alsUpdateV_residual_eq_neg {m n r : Type*} [Fintype m] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) :
    U * (alsUpdateV A U V)ᵀ - A = -(A - U * (scaledGradV A U)ᵀ) := by
  have hUV : projCol U * (U * Vᵀ) = U * Vᵀ := by
    rw [← Matrix.mul_assoc, projCol_mul_self_right]
  calc U * (alsUpdateV A U V)ᵀ - A
      = (U * Vᵀ - A) - projCol U * (U * Vᵀ - A) := by
          rw [alsUpdateV_def, Matrix.transpose_sub, Matrix.mul_sub, mul_scaledGradV_transpose]
          abel
    _ = (U * Vᵀ - A) - (projCol U * (U * Vᵀ) - projCol U * A) := by rw [Matrix.mul_sub]
    _ = -(A - U * (scaledGradV A U)ᵀ) := by
          rw [hUV, mul_scaledGradV_transpose]
          abel

/-- **`U`-block global ALS optimality**: `alsUpdateU A U V` minimizes `U' ↦ mfObj A U' V`
globally over all `U' : Matrix m r ℝ`. -/
theorem lemma2_als_U_optimal {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U U' : Matrix m r ℝ) (V : Matrix n r ℝ) :
    mfObj A (alsUpdateU A U V) V ≤ mfObj A U' V := by
  rw [mfObj_def, mfFullObj_def, mfObj_def, mfFullObj_def, alsUpdateU_residual_eq_neg,
    Matrix.matrixFrobNorm_neg]
  have hneg : U' * Vᵀ - A = -(A - U' * Vᵀ) := by abel
  rw [hneg, Matrix.matrixFrobNorm_neg]
  have hle := scaledGradU_minimizes_frobenius A V U'
  have hsq := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hle 2
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- **`V`-block global ALS optimality**: `alsUpdateV A U V` minimizes `V' ↦ mfObj A U V'`
globally over all `V' : Matrix n r ℝ`. -/
theorem lemma2_als_V_optimal {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U : Matrix m r ℝ) (V V' : Matrix n r ℝ) :
    mfObj A U (alsUpdateV A U V) ≤ mfObj A U V' := by
  rw [← mfObj_transpose A U (alsUpdateV A U V), ← mfObj_transpose A U V',
    alsUpdateV_eq_alsUpdateU_transpose]
  exact lemma2_als_U_optimal Aᵀ V V' U

/-- **Trajectory monotonicity of `η = 1, β₁ = 0` LoFT-GD**: every step of `loftGDMomRollout 0 1`
nonincreases the matrix factorization objective `mfObj A`. -/
theorem lemma2_loft_gd_eta_one_monotone {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℝ) (U₀ : Matrix m r ℝ) (V₀ : Matrix n r ℝ) (updateU₀ : Bool) (k : ℕ) :
    let st := loftGDMomRollout 0 1 A U₀ V₀ updateU₀
    mfObj A (st (k + 1)).U (st (k + 1)).V ≤ mfObj A (st k).U (st k).V := by
  dsimp only
  rw [loftGDMomRollout_succ]
  cases hb : (loftGDMomRollout 0 1 A U₀ V₀ updateU₀ k).updateU
  · obtain ⟨hU, hV⟩ := loftGDMomStep_eta_one_false A _ hb
    rw [hU, hV]
    exact lemma2_als_V_optimal A _ _ _
  · obtain ⟨hU, hV⟩ := loftGDMomStep_eta_one_true A _ hb
    rw [hU, hV]
    exact lemma2_als_U_optimal A _ _ _

end AlternatingLeastSquares

/-! ### 5. Concrete `Fin 2 × Fin 2` Witnesses -/

section Witnesses

private lemma unit_fin_one_of_ne_zero {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 ≠ 0) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr h

private lemma pinv_fin_one_eq_inv {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).pinv = Matrix.of ![![c⁻¹]] := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![c]]
  have hM : IsUnit M := unit_fin_one_of_ne_zero hc
  rw [Matrix.IsUnit.pinv_eq_inv hM]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp [M, hc]

/-- **Concrete `Fin 2 × Fin 2` subspace-recovery and single-step optimality witness**: for the
rank-one target `A = !![3, 0; 0, 0]` (`CompactSVD 2 2 1`) and initial subspace factors `X₀ =
!![2]`, `Y₀ = !![1]`:
1. With `β₁ = 1 / 2` and `η = 1 / 2`, LoFT-GD preserves full column rank along `j < 2` and
   recovers full-space GD with momentum exactly at both `k = 1` and `k = 2`.
2. With `β₁ = 0` and `η = 1`, LoFT-GD starts at positive loss and attains exact recovery
   `(st 1).U * (st 1).Vᵀ = A` (`mfObj = 0`) in a single step. -/
theorem lemma1_fin_two_rank_one_witness :
    let D : Matrix.CompactSVD 2 2 1 :=
      { U := Matrix.of ![![1], ![0]]
        s := fun _ ↦ 3
        V := Matrix.of ![![1], ![0]] }
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 0]]
    let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let U₀ := D.U * X₀
    let V₀ := D.V * Y₀
    let stMom := loftGDMomRollout (1 / 2) (1 / 2) A U₀ V₀ true
    let fstMom := fullGDMomRollout (1 / 2) (1 / 2) A (U₀ * V₀ᵀ)
    let stOpt := loftGDMomRollout 0 1 A U₀ V₀ true 1
    D.IsCompactSVD A ∧
      (stMom 1).U * (stMom 1).Vᵀ = (fstMom 1).W ∧
      (stMom 2).U * (stMom 2).Vᵀ = (fstMom 2).W ∧
      (stMom 2).mU * (stMom 2).Vprevᵀ = (fstMom 2).m ∧
      mfObj A U₀ V₀ ≠ 0 ∧
      stOpt.U * stOpt.Vᵀ = A ∧
      mfObj A stOpt.U stOpt.V = 0 := by
  intro D A X₀ Y₀ U₀ V₀ stMom fstMom stOpt
  have hUsvd : D.Uᵀ * D.U = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
  have hVsvd : D.Vᵀ * D.V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply]
  have hDeval : A = D.eval := by
    rw [Matrix.CompactSVD.eval_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, D, Matrix.mul_apply]
  have hD : D.IsCompactSVD A :=
    (Matrix.CompactSVD.isCompactSVD_iff D A).mpr ⟨hUsvd, hVsvd, fun _ ↦ by norm_num, hDeval⟩
  have hX₀ : IsUnit X₀ := unit_fin_one_of_ne_zero (by simp [X₀])
  have hY₀ : IsUnit Y₀ := unit_fin_one_of_ne_zero (by simp [Y₀])
  have h0_rank : ∀ j < 1,
      Function.Injective (stMom j).U.mulVec ∧ Function.Injective (stMom j).V.mulVec := by
    intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact ⟨(mulVec_injective_mul_iff_isUnit hUsvd X₀).mpr hX₀,
      (mulVec_injective_mul_iff_isUnit hVsvd Y₀).mpr hY₀⟩
  have hrec1 := lemma1_compactSVD_recovery (1 / 2) (1 / 2) D hD X₀ Y₀ U₀ V₀ rfl rfl true 1
    h0_rank
  obtain ⟨_, ⟨X₁, Y₁, hU₁_eq, hV₁_eq⟩, _, _, hW₁⟩ := hrec1
  have hU₀_val : U₀ = Matrix.of ![![2], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, D, X₀]
  have hV₀_val : V₀ = Matrix.of ![![1], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V₀, D, Y₀]
  have hV₀T_V₀ : V₀ᵀ * V₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [hV₀_val, Matrix.mul_apply]
  have hU₀V₀_val : U₀ * V₀ᵀ = Matrix.of ![![2, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_one] <;> simp [hU₀_val, hV₀_val]
  have hU₁_00 : (stMom 1).U 0 0 = 9 / 4 := by
    change ((loftGDMomStep (1 / 2) (1 / 2) A (LoFTGDMomState.init U₀ V₀ true)).U) 0 0 = 9 / 4
    simp only [loftGDMomStep, LoFTGDMomState.init, ↓reduceIte, loftFirstMomStep_def,
      scaledGradU_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_mul,
      smul_zero, zero_add, hV₀T_V₀, Matrix.IsUnit.pinv_eq_inv isUnit_one, inv_one,
      Matrix.mul_one]
    rw [hU₀V₀_val, Matrix.mul_apply, Fin.sum_univ_two, hU₀_val, hV₀_val]
    simp [A]
    norm_num
  have hV₁_val : (stMom 1).V = V₀ := by
    change (loftGDMomStep (1 / 2) (1 / 2) A (LoFTGDMomState.init U₀ V₀ true)).V = V₀
    rfl
  have hX₁_00 : X₁ 0 0 = 9 / 4 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) hU₁_eq
    simpa [D, Matrix.mul_apply] using h.symm.trans hU₁_00
  have hX₁_unit : IsUnit X₁ := unit_fin_one_of_ne_zero (by rw [hX₁_00]; norm_num)
  have h2_rank : ∀ j < 2,
      Function.Injective (stMom j).U.mulVec ∧ Function.Injective (stMom j).V.mulVec := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj1 | rfl
    · exact h0_rank j hj1
    · refine ⟨?_, ?_⟩
      · rw [hU₁_eq]
        exact (mulVec_injective_mul_iff_isUnit hUsvd X₁).mpr hX₁_unit
      · rw [hV₁_val]
        exact (mulVec_injective_mul_iff_isUnit hVsvd Y₀).mpr hY₀
  have hrec2 := lemma1_compactSVD_recovery (1 / 2) (1 / 2) D hD X₀ Y₀ U₀ V₀ rfl rfl true 2
    h2_rank
  obtain ⟨_, _, hm₂, _, hW₂⟩ := hrec2
  have hmf0 : mfObj A U₀ V₀ ≠ 0 := by
    intro hzero
    have hUV := (mfObj_eq_zero_iff A U₀ V₀).mp hzero
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hUV
    simp [hU₀_val, hV₀_val, A, Matrix.mul_apply] at h00
  obtain ⟨hoptW, hoptLoss⟩ := loft_gd_one_step_optimal D hD X₀ Y₀ hX₀ hY₀ U₀ V₀ rfl rfl true
  exact ⟨hD, hW₁, hW₂, hm₂, hmf0, hoptW, hoptLoss⟩

/-- **Concrete `Fin 2 × Fin 2` ALS strict-decrease and block-optimality witness**: for the
rank-two target `A = !![3, 0; 0, 2]` with rank `r = 1`, `U = !![1; 0]`, `V = !![1; 0]`, the
ALS step `alsUpdateU A U V` evaluates to `!![3; 0]`, strictly decreases `mfObj A` from `4` to
`2`, and beats every competitor `U'` (including the nontrivial competitor `U' = !![2; 1]`). -/
theorem lemma2_als_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 2]]
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let U' : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![1]]
    alsUpdateU A U V = Matrix.of ![![3], ![0]] ∧
      mfObj A U V = 4 ∧
      mfObj A (alsUpdateU A U V) V = 2 ∧
      mfObj A (alsUpdateU A U V) V < mfObj A U V ∧
      mfObj A (alsUpdateU A U V) V < mfObj A U' V ∧
      ∀ W : Matrix (Fin 2) (Fin 1) ℝ, mfObj A (alsUpdateU A U V) V ≤ mfObj A W V := by
  intro A U V U'
  have hVT_V : Vᵀ * V = Matrix.of ![![1]] := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hpinv : (Vᵀ * V).pinv = Matrix.of ![![1]] := by
    rw [hVT_V, pinv_fin_one_eq_inv one_ne_zero, inv_one]
  have hals : alsUpdateU A U V = Matrix.of ![![3], ![0]] := by
    rw [alsUpdateU_def, scaledGradU_def, hpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one] <;>
      simp [U, V, A]
  have hUV_val : U * Vᵀ = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_one] <;> simp [U, V]
  have halsV_val : alsUpdateU A U V * Vᵀ = Matrix.of ![![3, 0], ![0, 0]] := by
    rw [hals]
    ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_one] <;> simp [V]
  have hU'V_val : U' * Vᵀ = Matrix.of ![![2, 0], ![1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_one] <;> simp [U', V]
  have hnorm_init : Matrix.matrixFrobNorm (U * Vᵀ - A) ^ 2 = 8 := by
    rw [hUV_val, Matrix.matrixFrobNorm_sq]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hnorm_als : Matrix.matrixFrobNorm (alsUpdateU A U V * Vᵀ - A) ^ 2 = 4 := by
    rw [halsV_val, Matrix.matrixFrobNorm_sq]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hnorm_comp : Matrix.matrixFrobNorm (U' * Vᵀ - A) ^ 2 = 6 := by
    rw [hU'V_val, Matrix.matrixFrobNorm_sq]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hobj_init : mfObj A U V = 4 := by
    rw [mfObj_def, mfFullObj_def, hnorm_init]; norm_num
  have hobj_als : mfObj A (alsUpdateU A U V) V = 2 := by
    rw [mfObj_def, mfFullObj_def, hnorm_als]; norm_num
  have hobj_comp : mfObj A U' V = 3 := by
    rw [mfObj_def, mfFullObj_def, hnorm_comp]; norm_num
  refine ⟨hals, hobj_init, hobj_als, ?_, ?_, fun W ↦ lemma2_als_U_optimal A U W V⟩
  · linarith
  · linarith

end Witnesses

end Papers.arxiv_2505_21289
