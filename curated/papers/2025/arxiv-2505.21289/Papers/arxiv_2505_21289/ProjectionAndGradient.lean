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

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.KroneckerGradient
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# LoRA Projection Matrix, Chain Rule, and Scaled Gradient Dynamics

Formalizes Section 2 and Section 2.1 of *"LoFT: Low-Rank Adaptation That Behaves Like Full
Fine-Tuning"* (`arXiv:2505.21289v1`, `iclr2026_conference.tex:135-216`)
under standard Lean axioms:

1. **Orthogonal column-space projector & pseudoinverse bridge (`projCol`)**: defines
   `projCol V = V * (Vᵀ * V).pinv * Vᵀ`, bridges `projCol V` to `V * V.pinv` (via
   `Matrix.pinv_transpose_mul_self_mul_transpose`) and `Matrix.colProj V`, recovers
   `V * (Vᵀ * V)⁻¹ * Vᵀ` under full column rank and `1` under full row rank, and proves
   idempotence, symmetry, absorption, right-unit basis invariance, and nonzero scaling invariance.
2. **LoRA chain rule and simultaneous vs. alternating gradient descent**: derives Frobenius
   gradients with respect to `U` and `V` (`∇_U f(W) = ∇_W f(W) V` and `∇_V f(W) = (∇_W f(W))ᵀ U`),
   expands simultaneous LoRA gradient descent (`eq:gd_lora_2`), and derives the alternating
   unscaled update (`eq:gd_lora_3`).
3. **Scaled gradients, scale invariance, and Frobenius subspace optimality**: defines `scaledGradU`
   and `scaledGradV` (via the Moore–Penrose pseudoinverse), establishes the projected alternating
   LoRA updates (`eq:gd_lora_4`), proves exact invariance under nonzero rescaling `(c U, c⁻¹ V)` and
   invertible right reparameterizations `V * Q`, proves the Pythagorean decomposition and global
   Frobenius least-squares optimality (with uniqueness under full column rank and row-wise bridging
   to `Matrix.IsLeastSquaresSol`), and exhibits a concrete `Fin 2 × Fin 2` witness contrasting
   scale-dependent unscaled updates with scale-invariant scaled updates.

## Main declarations

- `Papers.«arxiv-2505.21289».projCol`,
  `Papers.«arxiv-2505.21289».projCol_eq_mul_pinv`, `Papers.«arxiv-2505.21289».projCol_eq_colProj`,
  `Papers.«arxiv-2505.21289».projCol_eq_inv_of_mulVec_injective`,
  `Papers.«arxiv-2505.21289».projCol_eq_one_of_vecMul_injective`,
  `Papers.«arxiv-2505.21289».projCol_mul_eq_self_of_isUnit_right`,
  `Papers.«arxiv-2505.21289».projCol_smul`.
- `Papers.«arxiv-2505.21289».hasGradientAt_loraLeft`,
  `Papers.«arxiv-2505.21289».hasGradientAt_loraRight`,
  `Papers.«arxiv-2505.21289».gradient_loraLeft`, `Papers.«arxiv-2505.21289».gradient_loraRight`,
  `Papers.«arxiv-2505.21289».simultaneous_lora_gd_expand`,
  `Papers.«arxiv-2505.21289».alternating_unscaled_lora_gd`.
- `Papers.«arxiv-2505.21289».scaledGradU`, `Papers.«arxiv-2505.21289».scaledGradV`,
  `Papers.«arxiv-2505.21289».alternating_scaled_lora_gd`,
  `Papers.«arxiv-2505.21289».alternating_scaled_lora_gd_right`,
  `Papers.«arxiv-2505.21289».scaledGradU_mul_transpose_smul`,
  `Papers.«arxiv-2505.21289».scaledGradU_mul_transpose_of_isUnit`,
  `Papers.«arxiv-2505.21289».frobenius_norm_sq_sub_mul_transpose_scaledGradU`,
  `Papers.«arxiv-2505.21289».scaledGradU_minimizes_frobenius`,
  `Papers.«arxiv-2505.21289».scale_invariance_fin_two_witness`.

## Source correspondence

Corresponds to `iclr2026_conference.tex`, Section 2 and
Subsection 2.1 (`\label{sec: method}`, `\label{sec:gd_vs_lora}`, lines `135-216`):
- Lines `153-166` (`\label{eq:gd_lora_1}`, `\label{eq:gd_lora_2}`): `hasGradientAt_loraLeft`,
  `hasGradientAt_loraRight`, `gradient_loraLeft`, `gradient_loraRight`,
  `simultaneous_lora_gd_expand`.
- Lines `191-199` (Remark 1, `\label{eq:gd_lora_3}`): `alternating_unscaled_lora_gd`.
- Lines `201-214` (Remark 2, `\label{eq:gd_lora_4}`, Footnote 1): `projCol`,
  `projCol_eq_colProj`, `projCol_eq_inv_of_mulVec_injective`, `projCol_eq_one_of_vecMul_injective`,
  `scaledGradU`, `scaledGradV`, `alternating_scaled_lora_gd`, `alternating_scaled_lora_gd_right`,
  `scaledGradU_mul_transpose_smul`, `scaledGradU_mul_transpose_of_isUnit`,
  `frobenius_norm_sq_sub_mul_transpose_scaledGradU`, `scaledGradU_minimizes_frobenius`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix

/-! ### 1. Orthogonal column-space projector and pseudoinverse bridge -/

section ProjCol

open scoped InnerProductSpace

private lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j; rfl

/-- Orthogonal projector `V * (Vᵀ * V).pinv * Vᵀ` onto the column space of `V : Matrix n r ℝ`,
extending `V (Vᵀ V)⁻¹ Vᵀ` unconditionally via the Moore–Penrose pseudoinverse. -/
noncomputable def projCol {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    Matrix n n ℝ :=
  V * (Vᵀ * V).pinv * Vᵀ

/-- Definitional expansion of `projCol`. -/
theorem projCol_def {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    projCol V = V * (Vᵀ * V).pinv * Vᵀ := rfl

/-- Expresses `projCol V` as `V * V.pinv`. -/
theorem projCol_eq_mul_pinv {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    projCol V = V * V.pinv := by
  rw [projCol_def, Matrix.mul_assoc, Matrix.pinv_transpose_mul_self_mul_transpose]

/-- Bridges `projCol V` to the canonical orthogonal column-space projector `Matrix.colProj V`. -/
theorem projCol_eq_colProj {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] (V : Matrix n r ℝ) :
    projCol V = Matrix.colProj V := by
  rw [projCol_eq_mul_pinv]
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun b ↦ ?_
  rw [Matrix.toEuclideanLin_colProj]
  have hmem : (V * V.pinv).toEuclideanLin b ∈ LinearMap.range V.toEuclideanLin := by
    refine ⟨V.pinv.toEuclideanLin b, ?_⟩
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_).symm
  rintro _ ⟨z, rfl⟩
  simp_rw [inner_sub_left, ← LinearMap.adjoint_inner_left V.toEuclideanLin,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hzero : Vᴴ * (V * V.pinv) = Vᴴ := by
    rw [← Matrix.mul_assoc, Matrix.conjTranspose_mul_self_mul_pinv]
  have hinner : ⟪Vᴴ.toEuclideanLin ((V * V.pinv).toEuclideanLin b), z⟫_ℝ =
      ⟪Vᴴ.toEuclideanLin b, z⟫_ℝ := by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hzero]
  rw [hinner, sub_self]

/-- Full column rank (`Function.Injective V.mulVec`) implies invertibility of `Vᵀ * V`. -/
theorem isUnit_transpose_mul_self_of_mulVec_injective {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    IsUnit (Vᵀ * V) := by
  rw [← conjTranspose_eq_transpose_real]
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hV

/-- When `V` has full column rank, `projCol V` equals `V * (Vᵀ * V)⁻¹ * Vᵀ`. -/
theorem projCol_eq_inv_of_mulVec_injective {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    projCol V = V * (Vᵀ * V)⁻¹ * Vᵀ := by
  rw [projCol_def, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_mulVec_injective hV)]

/-- When `V` has full row rank (`Function.Injective V.vecMul`), `projCol V` equals `1`. -/
theorem projCol_eq_one_of_vecMul_injective {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] {V : Matrix n r ℝ} (hV : Function.Injective V.vecMul) :
    projCol V = 1 := by
  have hunit : IsUnit (V * Vᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective V).mpr hV
  have hdet : IsUnit (V * Vᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [projCol_eq_mul_pinv, Matrix.pinv_eq_of_vecMul_injective hV, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet]

@[simp] theorem projCol_zero {n r : Type*} [Fintype n] [Fintype r] :
    projCol (0 : Matrix n r ℝ) = 0 := by
  simp [projCol_def]

@[simp] theorem projCol_transpose {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    (projCol V)ᵀ = projCol V := by
  rw [projCol_eq_mul_pinv, ← conjTranspose_eq_transpose_real, (Matrix.isHermitian_mul_pinv V).eq]

@[simp] theorem projCol_mul_self {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    projCol V * projCol V = projCol V := by
  rw [projCol_eq_mul_pinv, ← Matrix.mul_assoc, Matrix.mul_assoc V V.pinv V,
    ← Matrix.mul_assoc V V.pinv V, Matrix.mul_pinv_mul_self]

@[simp] theorem projCol_mul_self_right {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) :
    projCol V * V = V := by
  rw [projCol_eq_mul_pinv, Matrix.mul_pinv_mul_self]

@[simp] theorem mul_projCol_self {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) :
    Vᵀ * projCol V = Vᵀ := by
  have h := congrArg Matrix.transpose (projCol_mul_self_right V)
  simpa only [Matrix.transpose_mul, projCol_transpose] using h

private lemma projCol_eq_of_mul_eq {n r₁ r₂ : Type*} [Fintype n] [Fintype r₁] [Fintype r₂]
    {A : Matrix n r₁ ℝ} {B : Matrix n r₂ ℝ} (hAB : projCol A * B = B)
    (hBA : projCol B * A = A) :
    projCol A = projCol B := by
  have h1 : projCol A * projCol B = projCol B := by
    rw [projCol_eq_mul_pinv B, ← Matrix.mul_assoc, hAB]
  have h2 : projCol B * projCol A = projCol A := by
    rw [projCol_eq_mul_pinv A, ← Matrix.mul_assoc, hBA]
  have h3 : projCol B * projCol A = projCol B := by
    have ht := congrArg Matrix.transpose h1
    simpa only [Matrix.transpose_mul, projCol_transpose] using ht
  exact h2.symm.trans h3

/-- Right multiplication by an invertible matrix `Q` preserves the column-space projector
`projCol (V * Q) = projCol V`. -/
theorem projCol_mul_eq_self_of_isUnit_right {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (V : Matrix n r ℝ) {Q : Matrix r r ℝ} (hQ : IsUnit Q) :
    projCol (V * Q) = projCol V := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  refine (projCol_eq_of_mul_eq ?_ ?_).symm
  · rw [← Matrix.mul_assoc, projCol_mul_self_right]
  · calc projCol (V * Q) * V
        = projCol (V * Q) * (V * (Q * Q⁻¹)) := by rw [Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
      _ = (projCol (V * Q) * (V * Q)) * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V * Q) * Q⁻¹ := by rw [projCol_mul_self_right]
      _ = V := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]

/-- Nonzero scalar multiplication preserves the column-space projector
`projCol (c • V) = projCol V`. -/
theorem projCol_smul {n r : Type*} [Fintype n] [Fintype r] (c : ℝ) (hc : c ≠ 0)
    (V : Matrix n r ℝ) :
    projCol (c • V) = projCol V := by
  refine (projCol_eq_of_mul_eq ?_ ?_).symm
  · rw [Matrix.mul_smul, projCol_mul_self_right]
  · calc projCol (c • V) * V
        = c⁻¹ • (projCol (c • V) * (c • V)) := by
            rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (c • V) := by rw [projCol_mul_self_right]
      _ = V := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end ProjCol

/-! ### 2. LoRA gradient chain rules and simultaneous vs. alternating GD expansions -/

section LoRAGradient

open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_norm_mul_transpose_le {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (A : Matrix m r ℝ) (B : Matrix n r ℝ) :
    ‖A * Bᵀ‖ ≤ ‖B‖ * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hsq : ∀ (X : Matrix m n ℝ), ‖X‖ ^ 2 = ∑ i : m, ∑ j : n, X i j ^ 2 := fun X ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [sq, RCLike.re_to_real]
  have hA : ‖A‖ ^ 2 = ∑ i : m, ∑ k : r, A i k ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [sq, RCLike.re_to_real]
  have hB : ‖B‖ ^ 2 = ∑ j : n, ∑ k : r, B j k ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [sq, RCLike.re_to_real]
  rw [mul_pow, hsq, hA, hB]
  calc ∑ i : m, ∑ j : n, (A * Bᵀ) i j ^ 2
      = ∑ i : m, ∑ j : n, (∑ k : r, A i k * B j k) ^ 2 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ ≤ ∑ i : m, ∑ j : n, (∑ k : r, A i k ^ 2) * (∑ k : r, B j k ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (B j)
    _ = (∑ j : n, ∑ k : r, B j k ^ 2) * (∑ i : m, ∑ k : r, A i k ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          exact mul_comm _ _

private lemma frobenius_norm_mul_transpose_right_le {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (A : Matrix m r ℝ) (B : Matrix n r ℝ) :
    ‖A * Bᵀ‖ ≤ ‖A‖ * ‖B‖ := by
  simpa only [mul_comm] using frobenius_norm_mul_transpose_le A B

private noncomputable def mulTransposeRightCLM {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (V : Matrix n r ℝ) : Matrix m r ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔU ↦ ΔU * Vᵀ
      map_add' := fun A B ↦ Matrix.add_mul A B Vᵀ
      map_smul' := fun c A ↦ Matrix.smul_mul c A Vᵀ }
    ‖V‖ (fun ΔU ↦ frobenius_norm_mul_transpose_le ΔU V)

private lemma mulTransposeRightCLM_apply {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) (ΔU : Matrix m r ℝ) :
    mulTransposeRightCLM V ΔU = ΔU * Vᵀ := rfl

private noncomputable def leftMulTransposeCLM {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (U : Matrix m r ℝ) : Matrix n r ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔV ↦ U * ΔVᵀ
      map_add' := fun A B ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c A ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul]; rfl }
    ‖U‖ (fun ΔV ↦ frobenius_norm_mul_transpose_right_le U ΔV)

private lemma leftMulTransposeCLM_apply {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (U : Matrix m r ℝ) (ΔV : Matrix n r ℝ) :
    leftMulTransposeCLM U ΔV = U * ΔVᵀ := rfl

private lemma frobenius_inner_mul_transpose_right {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (G : Matrix m n ℝ) (ΔU : Matrix m r ℝ) (V : Matrix n r ℝ) :
    ⟪G, ΔU * Vᵀ⟫_ℝ = ⟪G * V, ΔU⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_real,
    conjTranspose_eq_transpose_real]
  calc (Gᵀ * (ΔU * Vᵀ)).trace
      = ((Gᵀ * ΔU) * Vᵀ).trace := by rw [Matrix.mul_assoc]
    _ = (Vᵀ * (Gᵀ * ΔU)).trace := Matrix.trace_mul_comm _ _
    _ = ((G * V)ᵀ * ΔU).trace := by rw [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frobenius_inner_left_mul_transpose {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (G : Matrix m n ℝ) (U : Matrix m r ℝ) (ΔV : Matrix n r ℝ) :
    ⟪G, U * ΔVᵀ⟫_ℝ = ⟪Gᵀ * U, ΔV⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_real,
    conjTranspose_eq_transpose_real]
  calc (Gᵀ * (U * ΔVᵀ)).trace
      = (Gᵀ * U * ΔVᵀ).trace := by rw [Matrix.mul_assoc]
    _ = ((Gᵀ * U * ΔVᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (ΔV * (Uᵀ * G)).trace := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((Uᵀ * G) * ΔV).trace := Matrix.trace_mul_comm _ _
    _ = ((Gᵀ * U)ᵀ * ΔV).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **LoRA chain rule with respect to the left factor `U`**: if `f` has Frobenius gradient `G` at
`W₀ + U * Vᵀ`, then `U' ↦ f (W₀ + U' * Vᵀ)` has Frobenius gradient `G * V` at `U`. -/
theorem hasGradientAt_loraLeft {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {f : Matrix m n ℝ → ℝ} {G W₀ : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hf : HasGradientAt f G (W₀ + U * Vᵀ)) :
    HasGradientAt (fun U' : Matrix m r ℝ ↦ f (W₀ + U' * Vᵀ)) (G * V) U := by
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hf ⊢
  have haff : HasFDerivAt (fun U' : Matrix m r ℝ ↦ W₀ + U' * Vᵀ)
      (mulTransposeRightCLM V) U :=
    (mulTransposeRightCLM V).hasFDerivAt.const_add W₀
  refine (hf.comp U haff).congr_fderiv ?_
  ext ΔU
  change Matrix.frobeniusInnerCLM G (mulTransposeRightCLM V ΔU) =
    Matrix.frobeniusInnerCLM (G * V) ΔU
  rw [mulTransposeRightCLM_apply, Matrix.frobeniusInnerCLM_apply, Matrix.frobeniusInnerCLM_apply]
  exact frobenius_inner_mul_transpose_right G ΔU V

/-- **LoRA chain rule with respect to the right factor `V`**: if `f` has Frobenius gradient `G` at
`W₀ + U * Vᵀ`, then `V' ↦ f (W₀ + U * V'ᵀ)` has Frobenius gradient `Gᵀ * U` at `V`. -/
theorem hasGradientAt_loraRight {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {f : Matrix m n ℝ → ℝ} {G W₀ : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hf : HasGradientAt f G (W₀ + U * Vᵀ)) :
    HasGradientAt (fun V' : Matrix n r ℝ ↦ f (W₀ + U * V'ᵀ)) (Gᵀ * U) V := by
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM] at hf ⊢
  have haff : HasFDerivAt (fun V' : Matrix n r ℝ ↦ W₀ + U * V'ᵀ)
      (leftMulTransposeCLM U) V :=
    (leftMulTransposeCLM U).hasFDerivAt.const_add W₀
  refine (hf.comp V haff).congr_fderiv ?_
  ext ΔV
  change Matrix.frobeniusInnerCLM G (leftMulTransposeCLM U ΔV) =
    Matrix.frobeniusInnerCLM (Gᵀ * U) ΔV
  rw [leftMulTransposeCLM_apply, Matrix.frobeniusInnerCLM_apply, Matrix.frobeniusInnerCLM_apply]
  exact frobenius_inner_left_mul_transpose G U ΔV

/-- Explicit `gradient` formula for the LoRA factor `U`:
`∇_U f(W₀ + U Vᵀ) = ∇_W f(W₀ + U Vᵀ) * V`. -/
theorem gradient_loraLeft {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {f : Matrix m n ℝ → ℝ} {W₀ : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hf : DifferentiableAt ℝ f (W₀ + U * Vᵀ)) :
    gradient (fun U' : Matrix m r ℝ ↦ f (W₀ + U' * Vᵀ)) U =
      gradient f (W₀ + U * Vᵀ) * V :=
  (hasGradientAt_loraLeft (Matrix.hasGradientAt_of_differentiableAt hf)).gradient

/-- Explicit `gradient` formula for the LoRA factor `V`:
`∇_V f(W₀ + U Vᵀ) = (∇_W f(W₀ + U Vᵀ))ᵀ * U`. -/
theorem gradient_loraRight {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {f : Matrix m n ℝ → ℝ} {W₀ : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hf : DifferentiableAt ℝ f (W₀ + U * Vᵀ)) :
    gradient (fun V' : Matrix n r ℝ ↦ f (W₀ + U * V'ᵀ)) V =
      (gradient f (W₀ + U * Vᵀ))ᵀ * U :=
  (hasGradientAt_loraRight (Matrix.hasGradientAt_of_differentiableAt hf)).gradient

/-- **Simultaneous LoRA gradient descent expansion**: updating `U` and `V` together produces both
first-order subspace terms `G * (V * Vᵀ) + (U * Uᵀ) * G` and the quadratic cross term
`η ^ 2 • (G * V * Uᵀ * G)`. -/
theorem simultaneous_lora_gd_expand {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) :
    W₀ + (U - η • (G * V)) * (V - η • (Gᵀ * U))ᵀ =
      (W₀ + U * Vᵀ) - η • (G * (V * Vᵀ) + (U * Uᵀ) * G) + (η ^ 2) • (G * V * Uᵀ * G) := by
  have hcross : (U - η • (G * V)) * (V - η • (Gᵀ * U))ᵀ =
      U * Vᵀ - η • (G * (V * Vᵀ) + (U * Uᵀ) * G) + (η ^ 2) • (G * V * Uᵀ * G) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      smul_add]
    simp only [Matrix.mul_assoc]
    abel
  rw [hcross]
  abel

/-- Gradient-evaluated form of `simultaneous_lora_gd_expand` when `f` is differentiable at
`W₀ + U * Vᵀ`. -/
theorem simultaneous_lora_gd_expand_gradient {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    {f : Matrix m n ℝ → ℝ} (W₀ : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ)
    (hf : DifferentiableAt ℝ f (W₀ + U * Vᵀ)) :
    let gU := gradient (fun U' : Matrix m r ℝ ↦ f (W₀ + U' * Vᵀ)) U
    let gV := gradient (fun V' : Matrix n r ℝ ↦ f (W₀ + U * V'ᵀ)) V
    let G := gradient f (W₀ + U * Vᵀ)
    W₀ + (U - η • gU) * (V - η • gV)ᵀ =
      (W₀ + U * Vᵀ) - η • (G * (V * Vᵀ) + (U * Uᵀ) * G) + (η ^ 2) • (G * V * Uᵀ * G) := by
  intro gU gV G
  have hgU : gU = G * V := gradient_loraLeft hf
  have hgV : gV = Gᵀ * U := gradient_loraRight hf
  rw [hgU, hgV]
  exact simultaneous_lora_gd_expand W₀ G U V η

/-- **Alternating unscaled LoRA gradient descent** (`U`-update with `V` fixed): eliminates the
quadratic cross term and yields `W - η • (G * (V * Vᵀ))`. -/
theorem alternating_unscaled_lora_gd {m n r : Type*} [Fintype n] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) :
    W₀ + (U - η • (G * V)) * Vᵀ = (W₀ + U * Vᵀ) - η • (G * (V * Vᵀ)) := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
  abel

/-- Symmetric **alternating unscaled LoRA gradient descent** (`V`-update with `U` fixed): yields
`W - η • ((U * Uᵀ) * G)`. -/
theorem alternating_unscaled_lora_gd_right {m n r : Type*} [Fintype m] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) :
    W₀ + U * (V - η • (Gᵀ * U))ᵀ = (W₀ + U * Vᵀ) - η • ((U * Uᵀ) * G) := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
  abel

end LoRAGradient

/-! ### 3. Scaled gradients, scale invariance, and Frobenius subspace optimality -/

section ScaledGradients

/-- Scaled LoRA gradient with respect to `U`: `G * V * (Vᵀ * V).pinv`. -/
noncomputable def scaledGradU {m n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) : Matrix m r ℝ :=
  G * V * (Vᵀ * V).pinv

/-- Definitional expansion of `scaledGradU`. -/
theorem scaledGradU_def {m n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) :
    scaledGradU G V = G * V * (Vᵀ * V).pinv := rfl

/-- Scaled LoRA gradient with respect to `V`: `Gᵀ * U * (Uᵀ * U).pinv`. -/
noncomputable def scaledGradV {m n r : Type*} [Fintype m] [Fintype r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) : Matrix n r ℝ :=
  Gᵀ * U * (Uᵀ * U).pinv

/-- Definitional expansion of `scaledGradV`. -/
theorem scaledGradV_def {m n r : Type*} [Fintype m] [Fintype r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) :
    scaledGradV G U = Gᵀ * U * (Uᵀ * U).pinv := rfl

/-- When `V` has full column rank, `scaledGradU G V = G * V * (Vᵀ * V)⁻¹`. -/
theorem scaledGradU_eq_inv_of_mulVec_injective {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (G : Matrix m n ℝ) {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    scaledGradU G V = G * V * (Vᵀ * V)⁻¹ := by
  rw [scaledGradU_def, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_mulVec_injective hV)]

/-- When `U` has full column rank, `scaledGradV G U = Gᵀ * U * (Uᵀ * U)⁻¹`. -/
theorem scaledGradV_eq_inv_of_mulVec_injective {m n r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] (G : Matrix m n ℝ) {U : Matrix m r ℝ} (hU : Function.Injective U.mulVec) :
    scaledGradV G U = Gᵀ * U * (Uᵀ * U)⁻¹ := by
  rw [scaledGradV_def, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_mulVec_injective hU)]

/-- Transpose identity `(scaledGradU G V)ᵀ = V.pinv * Gᵀ`. -/
theorem transpose_scaledGradU {m n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) :
    (scaledGradU G V)ᵀ = V.pinv * Gᵀ := by
  have hBH : (Vᵀ * V).IsHermitian := by
    change (Vᵀ * V)ᴴ = Vᵀ * V
    rw [conjTranspose_eq_transpose_real, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hBpinvT : (Vᵀ * V).pinvᵀ = (Vᵀ * V).pinv := by
    rw [← conjTranspose_eq_transpose_real, ← Matrix.pinv_conjTranspose, hBH.eq]
  rw [scaledGradU_def, Matrix.transpose_mul, Matrix.transpose_mul, hBpinvT, ← Matrix.mul_assoc,
    Matrix.pinv_transpose_mul_self_mul_transpose]

/-- Reconstructing `scaledGradU G V` into `ℝ^{m × n}` gives the right-projected gradient
`G * projCol V`. -/
theorem scaledGradU_mul_transpose {m n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) :
    scaledGradU G V * Vᵀ = G * projCol V := by
  rw [scaledGradU_def, projCol_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Reconstructing `scaledGradV G U` into `ℝ^{m × n}` gives the left-projected gradient
`projCol U * G`. -/
theorem mul_scaledGradV_transpose {m n r : Type*} [Fintype m] [Fintype r]
    (G : Matrix m n ℝ) (U : Matrix m r ℝ) :
    U * (scaledGradV G U)ᵀ = projCol U * G := by
  have h := congrArg Matrix.transpose (scaledGradU_mul_transpose Gᵀ U)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, projCol_transpose] at h
  exact h

/-- **Alternating scaled LoRA gradient descent** (`U`-update):
`W₀ + (U - η • scaledGradU G V) * Vᵀ = (W₀ + U * Vᵀ) - η • (G * projCol V)`. -/
theorem alternating_scaled_lora_gd {m n r : Type*} [Fintype n] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) :
    W₀ + (U - η • scaledGradU G V) * Vᵀ = (W₀ + U * Vᵀ) - η • (G * projCol V) := by
  rw [Matrix.sub_mul, Matrix.smul_mul, scaledGradU_mul_transpose]
  abel

/-- Symmetric **alternating scaled LoRA gradient descent** (`V`-update):
`W₀ + U * (V - η • scaledGradV G U)ᵀ = (W₀ + U * Vᵀ) - η • (projCol U * G)`. -/
theorem alternating_scaled_lora_gd_right {m n r : Type*} [Fintype m] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) :
    W₀ + U * (V - η • scaledGradV G U)ᵀ = (W₀ + U * Vᵀ) - η • (projCol U * G) := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_smul,
    mul_scaledGradV_transpose]
  abel

/-- **Scale invariance** of the reconstructed scaled gradient under `V ↦ c⁻¹ • V` (`c ≠ 0`). -/
theorem scaledGradU_mul_transpose_smul {m n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) {c : ℝ} (hc : c ≠ 0) :
    scaledGradU G (c⁻¹ • V) * (c⁻¹ • V)ᵀ = scaledGradU G V * Vᵀ := by
  rw [scaledGradU_mul_transpose, scaledGradU_mul_transpose, projCol_smul c⁻¹ (inv_ne_zero hc) V]

/-- **Basis invariance** of the reconstructed scaled gradient under any invertible right
reparameterization `V ↦ V * Q`. -/
theorem scaledGradU_mul_transpose_of_isUnit {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (G : Matrix m n ℝ) (V : Matrix n r ℝ) {Q : Matrix r r ℝ} (hQ : IsUnit Q) :
    scaledGradU G (V * Q) * (V * Q)ᵀ = scaledGradU G V * Vᵀ := by
  rw [scaledGradU_mul_transpose, scaledGradU_mul_transpose,
    projCol_mul_eq_self_of_isUnit_right V hQ]

/-- **Full-step scale invariance** under the LoRA ambiguity `(U, V) ↦ (c • U, c⁻¹ • V)` for
`c ≠ 0`. -/
theorem alternating_scaled_lora_gd_smul_invariant {m n r : Type*} [Fintype n] [Fintype r]
    (W₀ G : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix n r ℝ) (η : ℝ) {c : ℝ} (hc : c ≠ 0) :
    W₀ + (c • U - η • scaledGradU G (c⁻¹ • V)) * (c⁻¹ • V)ᵀ =
      W₀ + (U - η • scaledGradU G V) * Vᵀ := by
  rw [alternating_scaled_lora_gd, alternating_scaled_lora_gd, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    projCol_smul c⁻¹ (inv_ne_zero hc) V]

/-- **Pythagorean Frobenius identity** for approximating `G` in the subspace `{D * Vᵀ}`:
`‖G - D * Vᵀ‖_F^2 = ‖G - scaledGradU G V * Vᵀ‖_F^2 + ‖(scaledGradU G V - D) * Vᵀ‖_F^2`. -/
theorem frobenius_norm_sq_sub_mul_transpose_scaledGradU {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (G : Matrix m n ℝ) (V : Matrix n r ℝ) (D : Matrix m r ℝ) :
    Matrix.matrixFrobNorm (G - D * Vᵀ) ^ 2 =
      Matrix.matrixFrobNorm (G - scaledGradU G V * Vᵀ) ^ 2 +
        Matrix.matrixFrobNorm ((scaledGradU G V - D) * Vᵀ) ^ 2 := by
  let A : Matrix m n ℝ := G - scaledGradU G V * Vᵀ
  let B : Matrix m n ℝ := (scaledGradU G V - D) * Vᵀ
  have hsplit : G - D * Vᵀ = A + B := by
    dsimp only [A, B]
    rw [Matrix.sub_mul]
    abel
  have hAV : A * V = 0 := by
    dsimp only [A]
    rw [scaledGradU_mul_transpose, Matrix.sub_mul, Matrix.mul_assoc, projCol_mul_self_right,
      sub_self]
  have hAB : (Aᵀ * B).trace = 0 := by
    calc (Aᵀ * B).trace
        = (B * Aᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((scaledGradU G V - D) * (Vᵀ * Aᵀ)).trace := by dsimp only [B]; rw [Matrix.mul_assoc]
      _ = ((scaledGradU G V - D) * (A * V)ᵀ).trace := by rw [Matrix.transpose_mul]
      _ = 0 := by rw [hAV, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
  have hBA : (Bᵀ * A).trace = 0 := by
    calc (Bᵀ * A).trace
        = ((Bᵀ * A)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Aᵀ * B).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := hAB
  rw [hsplit, Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  simp only [RCLike.re_to_real, conjTranspose_eq_transpose_real, Matrix.transpose_add,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hAB, hBA, add_zero, zero_add]
  rfl

/-- **Global Frobenius subspace optimality** of `scaledGradU G V`:
`scaledGradU G V` minimizes `D ↦ matrixFrobNorm (G - D * Vᵀ)` over all `D : Matrix m r ℝ`. -/
theorem scaledGradU_minimizes_frobenius {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (G : Matrix m n ℝ) (V : Matrix n r ℝ) (D : Matrix m r ℝ) :
    Matrix.matrixFrobNorm (G - scaledGradU G V * Vᵀ) ≤ Matrix.matrixFrobNorm (G - D * Vᵀ) := by
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_mul_transpose_scaledGradU G V D]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Uniqueness of the Frobenius minimizer under full column rank**: if `V.mulVec` is
injective, then `D₁` minimizes `D ↦ matrixFrobNorm (G - D * Vᵀ)` iff `D₁ = scaledGradU G V`. -/
theorem scaledGradU_isMin_iff_of_mulVec_injective {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (G : Matrix m n ℝ) {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec)
    (D₁ : Matrix m r ℝ) :
    (∀ D : Matrix m r ℝ,
      Matrix.matrixFrobNorm (G - D₁ * Vᵀ) ≤ Matrix.matrixFrobNorm (G - D * Vᵀ)) ↔
      D₁ = scaledGradU G V := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ scaledGradU_minimizes_frobenius G V⟩
  have hle := pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hmin (scaledGradU G V)) 2
  rw [frobenius_norm_sq_sub_mul_transpose_scaledGradU G V D₁] at hle
  have h0 : Matrix.matrixFrobNorm ((scaledGradU G V - D₁) * Vᵀ) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hmul0 : (scaledGradU G V - D₁) * Vᵀ = 0 := Matrix.matrixFrobNorm_eq_zero_iff.mp h0
  ext i k
  have hvec : V.mulVec (fun j ↦ (scaledGradU G V - D₁) i j) = 0 := by
    ext a
    have ha := congrArg (fun M : Matrix m n ℝ ↦ M i a) hmul0
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Pi.zero_apply, mul_comm (V a _)] using ha
  have hrow : (fun j ↦ (scaledGradU G V - D₁) i j) = 0 :=
    hV (hvec.trans (Matrix.mulVec_zero V).symm)
  have hk := congrFun hrow k
  exact (sub_eq_zero.mp hk).symm

/-- **Row-wise least-squares optimality**: every row of `scaledGradU G V` is the canonical
Euclidean least-squares minimizer `V.IsLeastSquaresSol (G i) (scaledGradU G V i)`. -/
theorem isLeastSquaresSol_scaledGradU_row {m n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (G : Matrix m n ℝ) (V : Matrix n r ℝ) (i : m) :
    V.IsLeastSquaresSol (WithLp.toLp 2 (G i)) (WithLp.toLp 2 (scaledGradU G V i)) := by
  classical
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq]
  ext j
  have hmat : V * (scaledGradU G V)ᵀ = (V * V.pinv) * Gᵀ := by
    rw [transpose_scaledGradU, Matrix.mul_assoc]
  have hij := congrArg (fun M : Matrix n m ℝ ↦ M j i) hmat
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply] using hij

/-- **Frobenius contraction of the projected update**: `‖scaledGradU G V * Vᵀ‖_F ≤ ‖G‖_F`. -/
theorem matrixFrobNorm_scaledGradU_mul_transpose_le {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (G : Matrix m n ℝ) (V : Matrix n r ℝ) :
    Matrix.matrixFrobNorm (scaledGradU G V * Vᵀ) ≤ Matrix.matrixFrobNorm G := by
  have hpy := frobenius_norm_sq_sub_mul_transpose_scaledGradU G V 0
  rw [Matrix.zero_mul, sub_zero, sub_zero] at hpy
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [hpy]
  exact le_add_of_nonneg_left (sq_nonneg _)

end ScaledGradients

/-! ### 4. Concrete `Fin 2 × Fin 2` witness -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` witness contrasting scale dependence of the unscaled LoRA update
`G * (c • V) * (c • V)ᵀ` with exact invariance of the scaled LoRA update
`scaledGradU G (c • V) * (c • V)ᵀ` (on the rank-`1` projector `V = diag(1, 0)` with `G = 1` and
`c = 2`). -/
theorem scale_invariance_fin_two_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let c : ℝ := 2
    projCol V = V ∧
      G * (c • V) * (c • V)ᵀ ≠ G * V * Vᵀ ∧
      scaledGradU G (c • V) * (c • V)ᵀ = scaledGradU G V * Vᵀ ∧
      scaledGradU G (c⁻¹ • V) * (c⁻¹ • V)ᵀ = scaledGradU G V * Vᵀ := by
  intro G V c
  have hVT : Vᵀ = V := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hVV : V * V = V := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hVH : V.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_real, hVT]
  have hVpinv : V.pinv = V := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [Matrix.isMoorePenroseInverse_iff, hVV, hVV]
    exact ⟨rfl, rfl, hVH, hVH⟩
  have hproj : projCol V = V := by
    rw [projCol_eq_mul_pinv, hVpinv, hVV]
  have hne : G * (c • V) * (c • V)ᵀ ≠ G * V * Vᵀ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [G, Matrix.one_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      hVT, hVV, Matrix.smul_apply, smul_eq_mul, V, Matrix.of_apply, and_self, ↓reduceIte,
      c] at h00
    norm_num at h00
  have hc : c ≠ 0 := by norm_num [c]
  refine ⟨hproj, hne, ?_, scaledGradU_mul_transpose_smul G V hc⟩
  rw [scaledGradU_mul_transpose, scaledGradU_mul_transpose, projCol_smul c hc V]

end Witnesses

end Papers.arxiv_2505_21289
