/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2508_09738.SegmentationModel

/-!
# Reference PDE-Based Multiclass Segmentation Schemes and Sorting Simplex Projection

Formalization of the reference PDE-based multiclass graph segmentation methods and the sorting-based
Euclidean simplex projection algorithm under standard Lean axioms: convexity splitting (CS) energy
decomposition and convexity shifts, explicit `L¹` multi-well force matrix `T(U)`, full-space and
spectral Galerkin CS updates, full-space and spectral Merriman–Bence–Osher (MBO) diffusion
half-steps with closest-vertex simplex thresholding, row-wise simplex projection `projSimplexRows`,
and complete verification of the sorting-based water-filling algorithm (`projsplx`).

## Main declarations

* **Convexity splitting decomposition**: `Papers.arxiv_2508_09738.csConvexPart`,
  `Papers.arxiv_2508_09738.csConcavePart`,
  `Papers.arxiv_2508_09738.ginzburgLandauEnergy_eq_csConvexPart_sub_csConcavePart`,
  `Papers.arxiv_2508_09738.convexOn_univ_csConvexPart`,
  `Papers.arxiv_2508_09738.convexOn_univ_neg_fidelityTerm_add_quad`,
  `Papers.arxiv_2508_09738.convexOn_univ_csShift_of_ge_omegaMax_add_inv`.
* **Multi-well force matrix & CS updates**: `Papers.arxiv_2508_09738.multiWellSubgradMatrix`,
  `Papers.arxiv_2508_09738.csFullOperator`, `Papers.arxiv_2508_09738.posDef_csFullOperator`,
  `Papers.arxiv_2508_09738.IsCsFullStep`, `Papers.arxiv_2508_09738.existsUnique_csFullStep`,
  `Papers.arxiv_2508_09738.csReducedDiagMatrix`, `Papers.arxiv_2508_09738.csSpectralStep`,
  `Papers.arxiv_2508_09738.csReducedDiagMatrix_mul_csSpectralStep`,
  `Papers.arxiv_2508_09738.csFullStep_galerkin_eq_csSpectralStep`.
* **MBO diffusion & thresholding**: `Papers.arxiv_2508_09738.mboFullOperator`,
  `Papers.arxiv_2508_09738.posDef_mboFullOperator`,
  `Papers.arxiv_2508_09738.IsMboDiffusionStep`,
  `Papers.arxiv_2508_09738.existsUnique_mboDiffusionStep`,
  `Papers.arxiv_2508_09738.mboReducedDiagMatrix`, `Papers.arxiv_2508_09738.mboSpectralHalfStep`,
  `Papers.arxiv_2508_09738.mboReducedDiagMatrix_mul_mboSpectralHalfStep`,
  `Papers.arxiv_2508_09738.mboDiffusionStep_galerkin_eq_mboSpectralHalfStep`,
  `Papers.arxiv_2508_09738.IsClosestSimplexVertex`,
  `Papers.arxiv_2508_09738.isClosestSimplexVertex_iff_ge`.
* **Row-wise & sorting simplex projection**: `Papers.arxiv_2508_09738.projSimplexRows`,
  `Papers.arxiv_2508_09738.projSimplexRows_mem_feasibleSet`,
  `Papers.arxiv_2508_09738.projSimplexRows_eq_self`,
  `Papers.arxiv_2508_09738.exists_projSimplexRows_eq_max`,
  `Papers.arxiv_2508_09738.mboProjectedSpectralStep`,
  `Papers.arxiv_2508_09738.projsplxSorted`, `Papers.arxiv_2508_09738.projsplxCandidate`,
  `Papers.arxiv_2508_09738.projsplxCutoff`, `Papers.arxiv_2508_09738.projsplxThreshold`,
  `Papers.arxiv_2508_09738.projsplxVec`,
  `Papers.arxiv_2508_09738.toLp_projsplxVec_mem_stdSimplex`,
  `Papers.arxiv_2508_09738.toLp_projsplxVec_eq_projSimplex`,
  `Papers.arxiv_2508_09738.projSimplexRows_apply_eq_projsplxVec`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`), `\label{sec:pdeschemes}`
  (`\label{CS_vv}`,
  lines 292–386): `csConvexPart`, `csConcavePart`, `multiWellSubgradMatrix`, `IsCsFullStep`,
  `csSpectralStep`, `IsMboDiffusionStep`, `mboSpectralHalfStep`, `IsClosestSimplexVertex`,
  `projSimplexRows`, `projsplxVec`, `toLp_projsplxVec_eq_projSimplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Matrix PaperLib
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Convexity Splitting Energy Decomposition and Quadratic Convexity Shift -/

private lemma frobenius_inner_symm_mul {V κ : Type*} [Fintype V] [Fintype κ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (X Y : Matrix V κ ℝ) : ⟪X, A * Y⟫_ℝ = ⟪A * X, Y⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
private lemma frobenius_real_inner_smul_left {V κ : Type*} [Fintype V] [Fintype κ]
    (r : ℝ) (X Y : Matrix V κ ℝ) : ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frobenius_real_inner_smul_right {V κ : Type*} [Fintype V] [Fintype κ]
    (r : ℝ) (X Y : Matrix V κ ℝ) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private lemma convexOn_univ_of_quad_expansion {V κ : Type*}
    {f : Matrix V κ ℝ → ℝ} {L : Matrix V κ ℝ → Matrix V κ ℝ → ℝ} {Q : Matrix V κ ℝ → ℝ}
    (hexp : ∀ X D : Matrix V κ ℝ, ∀ t : ℝ, f (X + t • D) = f X + t * L X D + t ^ 2 * Q D)
    (hQ : ∀ D : Matrix V κ ℝ, 0 ≤ Q D) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ a b ha hb hab ↦ ?_⟩
  let M : Matrix V κ ℝ := a • U₁ + b • U₂
  let D : Matrix V κ ℝ := U₁ - U₂
  have h₁ : U₁ = M + b • D := by
    ext i j; simp only [M, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (· * U₁ i j) hab]
  have h₂ : U₂ = M + (-a) • D := by
    ext i j; simp only [M, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congrArg (· * U₂ i j) hab]
  have hexp₁ := h₁ ▸ hexp M D b
  have hexp₂ := h₂ ▸ hexp M D (-a)
  have hcomb : a • f U₁ + b • f U₂ = f M + a * b * Q D := by
    have hb_eq : b = 1 - a := by linarith
    simp only [smul_eq_mul]; rw [hexp₁, hexp₂, hb_eq]; ring
  change f M ≤ a • f U₁ + b • f U₂
  linarith [mul_nonneg (mul_nonneg ha hb) (hQ D)]

section ConvexitySplitting
variable {V κ : Type*} [Fintype V] [Fintype κ]

/-- Convex quadratic part `E₁(U) = μ graphCutTerm W U + (c / 2) ⟪U, U⟫_F` of convexity splitting. -/
noncomputable def csConvexPart [DecidableEq V] (W : Matrix V V ℝ) (μ c : ℝ)
    (U : Matrix V κ ℝ) : ℝ := μ * graphCutTerm W U + (c / 2) * ⟪U, U⟫_ℝ
theorem csConvexPart_def [DecidableEq V] (W : Matrix V V ℝ) (μ c : ℝ) (U : Matrix V κ ℝ) :
    csConvexPart W μ c U = μ * graphCutTerm W U + (c / 2) * ⟪U, U⟫_ℝ := by rfl

/-- Shifted part `E₂(U) = -μ⁻¹ ψ(U) - F_ω(UHat, U) + (c / 2) ⟪U, U⟫_F` of convexity splitting. -/
noncomputable def csConcavePart [DecidableEq κ] (μ c : ℝ) (ω : V → ℝ)
    (UHat U : Matrix V κ ℝ) : ℝ :=
  -μ⁻¹ * multiWellPotential U - fidelityTerm ω UHat U + (c / 2) * ⟪U, U⟫_ℝ
theorem csConcavePart_def [DecidableEq κ] (μ c : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    csConcavePart μ c ω UHat U =
      -μ⁻¹ * multiWellPotential U - fidelityTerm ω UHat U + (c / 2) * ⟪U, U⟫_ℝ := by rfl

/-- Exact convexity splitting identity `E_{GL}(U) = E₁(U) - E₂(U)`. -/
theorem ginzburgLandauEnergy_eq_csConvexPart_sub_csConcavePart [DecidableEq V] [DecidableEq κ]
    (W : Matrix V V ℝ) (μ c : ℝ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    ginzburgLandauEnergy W μ ω UHat U = csConvexPart W μ c U - csConcavePart μ c ω UHat U := by
  rw [ginzburgLandauEnergy_def, csConvexPart_def, csConcavePart_def]; ring

/-- Under symmetric nonnegative weights, positive degrees, `0 ≤ μ`, and `0 ≤ c`, `csConvexPart`
is convex on `Set.univ`. -/
theorem convexOn_univ_csConvexPart [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {μ c : ℝ} (hμ : 0 ≤ μ)
    (hc : 0 ≤ c) : ConvexOn ℝ Set.univ (csConvexPart W μ c (κ := κ)) := by
  refine convexOn_univ_of_quad_expansion
    (L := fun X D ↦ μ * ⟪symNormLaplacian W * X, D⟫_ℝ + c * ⟪X, D⟫_ℝ)
    (Q := csConvexPart W μ c) (fun X D t ↦ ?_) (fun D ↦ ?_)
  · rw [csConvexPart_def, csConvexPart_def, csConvexPart_def, graphCutTerm_def, graphCutTerm_def,
      graphCutTerm_def, Matrix.mul_add, Matrix.mul_smul]
    simp only [inner_add_left, inner_add_right, frobenius_real_inner_smul_left,
      frobenius_real_inner_smul_right]
    rw [frobenius_inner_symm_mul (isSymm_symNormLaplacian hW) X D,
      real_inner_comm D (symNormLaplacian W * X), real_inner_comm D X]; ring
  · exact add_nonneg (mul_nonneg hμ (graphCutTerm_nonneg hW hW_nonneg hd D))
      (mul_nonneg (div_nonneg hc (by norm_num)) real_inner_self_nonneg)

/-- When `omegaMax ω ≤ c`, the quadratic-shifted negative fidelity term
`U ↦ -fidelityTerm ω UHat U + (c / 2) ⟪U, U⟫_F` is convex on `Set.univ`. -/
theorem convexOn_univ_neg_fidelityTerm_add_quad [Nonempty V] {ω : V → ℝ} {c : ℝ}
    (hc : omegaMax ω ≤ c) (UHat : Matrix V κ ℝ) :
    ConvexOn ℝ Set.univ (fun U : Matrix V κ ℝ ↦ -fidelityTerm ω UHat U + (c / 2) * ⟪U, U⟫_ℝ) := by
  refine convexOn_univ_of_quad_expansion
    (L := fun X D ↦ ∑ i : V, ∑ j : κ, (ω i * (UHat i j - X i j) + c * X i j) * D i j)
    (Q := fun D ↦ ∑ i : V, ∑ j : κ, ((c - ω i) / 2) * (D i j) ^ 2) (fun X D t ↦ ?_) (fun D ↦ ?_)
  · simp only [fidelityTerm_def, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (sub_nonneg.mpr ((le_omegaMax ω i).trans hc)) (by norm_num))
        (sq_nonneg _)

/-- Under the convexity-splitting shift `omegaMax ω + 1 / μ ≤ c` with `0 ≤ ω` and `0 < μ`, both
`csConvexPart W μ c` and `U ↦ -fidelityTerm ω UHat U + (c / 2) ⟪U, U⟫_F` are convex
on `Set.univ`. -/
theorem convexOn_univ_csShift_of_ge_omegaMax_add_inv [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {μ c : ℝ} (hμ : 0 < μ)
    (hc : omegaMax ω + 1 / μ ≤ c) (UHat : Matrix V κ ℝ) :
    ConvexOn ℝ Set.univ (csConvexPart W μ c (κ := κ)) ∧
      ConvexOn ℝ Set.univ
        (fun U : Matrix V κ ℝ ↦ -fidelityTerm ω UHat U + (c / 2) * ⟪U, U⟫_ℝ) := by
  have h1μ : 0 < 1 / μ := div_pos one_pos hμ
  exact ⟨convexOn_univ_csConvexPart hW hW_nonneg hd hμ.le (by linarith [omegaMax_nonneg hω]),
    convexOn_univ_neg_fidelityTerm_add_quad (by linarith) UHat⟩
end ConvexitySplitting

/-! ### 2. Multi-Well Force Matrix and Full-Space / Spectral Convexity Splitting -/

/-- Explicit force matrix `T(U)` of the smooth `L¹` multi-well potential in convexity splitting. -/
noncomputable def multiWellSubgradMatrix {V κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix V κ ℝ) : Matrix V κ ℝ := Matrix.of fun i j ↦
  ∑ l : κ, (1 / 2) * (1 - 2 * (if j = l then (1 : ℝ) else 0)) *
    (∑ m : κ, |U i m - (Pi.single l 1 : κ → ℝ) m|) *
    ∏ m ∈ Finset.univ.erase l, (1 / 4) * (∑ r : κ, |U i r - (Pi.single m 1 : κ → ℝ) r|) ^ 2
theorem multiWellSubgradMatrix_def {V κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix V κ ℝ) :
    multiWellSubgradMatrix U = Matrix.of fun i j ↦
      ∑ l : κ, (1 / 2) * (1 - 2 * (if j = l then (1 : ℝ) else 0)) *
        (∑ m : κ, |U i m - (Pi.single l 1 : κ → ℝ) m|) *
        ∏ m ∈ Finset.univ.erase l,
          (1 / 4) * (∑ r : κ, |U i r - (Pi.single m 1 : κ → ℝ) r|) ^ 2 := by
  rfl
@[simp, grind =] theorem multiWellSubgradMatrix_apply {V κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix V κ ℝ) (i : V) (j : κ) : multiWellSubgradMatrix U i j =
      ∑ l : κ, (1 / 2) * (1 - 2 * (if j = l then (1 : ℝ) else 0)) *
        (∑ m : κ, |U i m - (Pi.single l 1 : κ → ℝ) m|) *
        ∏ m ∈ Finset.univ.erase l,
          (1 / 4) * (∑ r : κ, |U i r - (Pi.single m 1 : κ → ℝ) r|) ^ 2 := by
  rfl

private lemma posDef_smul_one_add_smul_psd {V : Type*} [Finite V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • (1 : Matrix V V ℝ) + β • A).PosDef := by
  have := Fintype.ofFinite V
  have hH : (α • (1 : Matrix V V ℝ) + β • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, star_trivial,
      hA.isHermitian.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hx_pos : 0 < dotProduct (star x) x := by
    have hne : ∃ i : V, x i ≠ 0 := by by_contra! hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ ↦ by rw [star_trivial]; exact mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, by rw [star_trivial]; exact mul_self_pos.mpr hi⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hα hx_pos)
    (mul_nonneg hβ (hA.dotProduct_mulVec_nonneg x))
private lemma existsUnique_linear_step {V κ : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.PosDef) (rhs : Matrix V κ ℝ) : ∃! X : Matrix V κ ℝ, A * X = rhs := by
  classical
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  refine ⟨A⁻¹ * rhs, ?_, fun X hX ↦ ?_⟩
  · dsimp only; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  · have hleft := congrArg (A⁻¹ * ·) hX
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hleft
private lemma galerkin_project_linear_op {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {W : Matrix V V ℝ} {Phi : Matrix V ι ℝ} {Λ : ι → ℝ}
    (heig : symNormLaplacian W * Phi = Phi * Matrix.diagonal Λ) (horth : Phiᵀ * Phi = 1)
    (α β : ℝ) (UCal : Matrix ι κ ℝ) :
    Phiᵀ * ((α • (1 : Matrix V V ℝ) + β • symNormLaplacian W) * (Phi * UCal)) =
      (α • (1 : Matrix ι ι ℝ) + β • Matrix.diagonal Λ) * UCal := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, ← Matrix.mul_assoc, horth, Matrix.one_mul]
  congr 2
  calc Phiᵀ * (symNormLaplacian W * (Phi * UCal))
      = Phiᵀ * ((symNormLaplacian W * Phi) * UCal) := by rw [Matrix.mul_assoc]
    _ = (Phiᵀ * Phi) * (Matrix.diagonal Λ * UCal) := by rw [heig]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal Λ * UCal := by rw [horth, Matrix.one_mul]
private lemma diag_det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hpos : ∀ r, 0 < d r) : IsUnit (Matrix.diagonal d).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hpos r).ne'
private lemma inv_mul_eq_of_diag_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {d : ι → ℝ} (hD : D = Matrix.diagonal d) (hpos : ∀ r, 0 < d r)
    {X Y : Matrix ι κ ℝ} (heq : D * X = Y) : X = D⁻¹ * Y := by
  have hdet : IsUnit D.det := hD ▸ diag_det_isUnit hpos
  have hinv := congrArg (D⁻¹ * ·) heq
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hinv

/-- Reduced spectral diagonal matrix `B_k = (1 + c τ) I + μ τ \mathrm{diag}(Λ)` in CS. -/
def csReducedDiagMatrix {ι : Type*} [DecidableEq ι] (c τ μ : ℝ) (Λ : ι → ℝ) : Matrix ι ι ℝ :=
  (1 + c * τ) • (1 : Matrix ι ι ℝ) + (μ * τ) • Matrix.diagonal Λ
theorem csReducedDiagMatrix_def {ι : Type*} [DecidableEq ι] (c τ μ : ℝ) (Λ : ι → ℝ) :
    csReducedDiagMatrix c τ μ Λ =
      (1 + c * τ) • (1 : Matrix ι ι ℝ) + (μ * τ) • Matrix.diagonal Λ := by rfl
@[simp, grind =] theorem csReducedDiagMatrix_apply_self {ι : Type*} [DecidableEq ι]
    (c τ μ : ℝ) (Λ : ι → ℝ) (r : ι) :
    csReducedDiagMatrix c τ μ Λ r r = 1 + c * τ + μ * τ * Λ r := by simp [csReducedDiagMatrix_def]
@[simp, grind =] theorem csReducedDiagMatrix_apply_of_ne {ι : Type*} [DecidableEq ι]
    (c τ μ : ℝ) (Λ : ι → ℝ) {r s : ι} (h : r ≠ s) :
    csReducedDiagMatrix c τ μ Λ r s = 0 := by simp [csReducedDiagMatrix_def, h]

/-- Reduced spectral diffusion matrix `I + τ \mathrm{diag}(Λ)` in the MBO scheme. -/
def mboReducedDiagMatrix {ι : Type*} [DecidableEq ι] (τ : ℝ) (Λ : ι → ℝ) : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) + τ • Matrix.diagonal Λ
theorem mboReducedDiagMatrix_def {ι : Type*} [DecidableEq ι] (τ : ℝ) (Λ : ι → ℝ) :
    mboReducedDiagMatrix τ Λ = (1 : Matrix ι ι ℝ) + τ • Matrix.diagonal Λ := by rfl
@[simp, grind =] theorem mboReducedDiagMatrix_apply_self {ι : Type*} [DecidableEq ι]
    (τ : ℝ) (Λ : ι → ℝ) (r : ι) : mboReducedDiagMatrix τ Λ r r = 1 + τ * Λ r := by
  simp [mboReducedDiagMatrix_def]
@[simp, grind =] theorem mboReducedDiagMatrix_apply_of_ne {ι : Type*} [DecidableEq ι]
    (τ : ℝ) (Λ : ι → ℝ) {r s : ι} (h : r ≠ s) : mboReducedDiagMatrix τ Λ r s = 0 := by
  simp [mboReducedDiagMatrix_def, h]

section ReducedSteps
variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Reduced spectral convexity splitting step `\mathcal{U}^{\ell + 1} = B_k⁻¹ [...]`. -/
noncomputable def csSpectralStep [Fintype κ] [DecidableEq κ] (c τ μ : ℝ) (ω : V → ℝ)
    (Phi : Matrix V ι ℝ) (Λ : ι → ℝ) (UHat U : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  (csReducedDiagMatrix c τ μ Λ)⁻¹ *
    ((1 + c * τ) • UCal - (τ / (2 * μ)) • (Phiᵀ * multiWellSubgradMatrix U) +
      τ • (Phiᵀ * fidelityMatrix ω * (UHat - U)))
theorem csSpectralStep_def [Fintype κ] [DecidableEq κ] (c τ μ : ℝ) (ω : V → ℝ)
    (Phi : Matrix V ι ℝ) (Λ : ι → ℝ) (UHat U : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) :
    csSpectralStep c τ μ ω Phi Λ UHat U UCal = (csReducedDiagMatrix c τ μ Λ)⁻¹ *
      ((1 + c * τ) • UCal - (τ / (2 * μ)) • (Phiᵀ * multiWellSubgradMatrix U) +
        τ • (Phiᵀ * fidelityMatrix ω * (UHat - U))) := by rfl
/-- Under positive diagonal entries `1 + c τ + μ τ Λ_r`, `csSpectralStep` solves `B_k X = ...`. -/
theorem csReducedDiagMatrix_mul_csSpectralStep [Fintype κ] [DecidableEq κ] {c τ μ : ℝ} (ω : V → ℝ)
    (Phi : Matrix V ι ℝ) {Λ : ι → ℝ} (hpos : ∀ r, 0 < 1 + c * τ + μ * τ * Λ r)
    (UHat U : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) :
    csReducedDiagMatrix c τ μ Λ * csSpectralStep c τ μ ω Phi Λ UHat U UCal =
      (1 + c * τ) • UCal - (τ / (2 * μ)) • (Phiᵀ * multiWellSubgradMatrix U) +
        τ • (Phiᵀ * fidelityMatrix ω * (UHat - U)) := by
  have hdiag : csReducedDiagMatrix c τ μ Λ = Matrix.diagonal fun r ↦ 1 + c * τ + μ * τ * Λ r := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [csSpectralStep_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (hdiag ▸ diag_det_isUnit hpos), Matrix.one_mul]

/-- Reduced spectral MBO diffusion half-step `\mathcal{U}^{\ell + 1/2} = (I + τ Λ_k)⁻¹ [...]`. -/
noncomputable def mboSpectralHalfStep (τ : ℝ) (ω : V → ℝ) (Phi : Matrix V ι ℝ) (Λ : ι → ℝ)
    (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  (mboReducedDiagMatrix τ Λ)⁻¹ * (UCal - τ • (Phiᵀ * fidelityMatrix ω * (UHat - Phi * UCal)))
theorem mboSpectralHalfStep_def (τ : ℝ) (ω : V → ℝ) (Phi : Matrix V ι ℝ) (Λ : ι → ℝ)
    (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) : mboSpectralHalfStep τ ω Phi Λ UHat UCal =
      (mboReducedDiagMatrix τ Λ)⁻¹ *
        (UCal - τ • (Phiᵀ * fidelityMatrix ω * (UHat - Phi * UCal))) := by rfl
/-- When `∀ r, 0 < 1 + τ Λ_r`, `mboSpectralHalfStep` solves `(I + τ Λ_k) X = ...`. -/
theorem mboReducedDiagMatrix_mul_mboSpectralHalfStep {τ : ℝ} (ω : V → ℝ) (Phi : Matrix V ι ℝ)
    {Λ : ι → ℝ} (hpos : ∀ r, 0 < 1 + τ * Λ r) (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) :
    mboReducedDiagMatrix τ Λ * mboSpectralHalfStep τ ω Phi Λ UHat UCal =
      UCal - τ • (Phiᵀ * fidelityMatrix ω * (UHat - Phi * UCal)) := by
  have hdiag : mboReducedDiagMatrix τ Λ = Matrix.diagonal fun r ↦ 1 + τ * Λ r := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [mboSpectralHalfStep_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (hdiag ▸ diag_det_isUnit hpos), Matrix.one_mul]
end ReducedSteps

section FullSpaceCS
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-space convexity splitting linear operator `(1 + c τ) I + (μ τ) L_s`. -/
noncomputable def csFullOperator (W : Matrix V V ℝ) (c τ μ : ℝ) : Matrix V V ℝ :=
  (1 + c * τ) • (1 : Matrix V V ℝ) + (μ * τ) • symNormLaplacian W
theorem csFullOperator_def (W : Matrix V V ℝ) (c τ μ : ℝ) :
    csFullOperator W c τ μ =
      (1 + c * τ) • (1 : Matrix V V ℝ) + (μ * τ) • symNormLaplacian W := by rfl
/-- Positive definiteness of `csFullOperator W c τ μ` under symmetric nonnegative weights, positive
degrees, `0 < 1 + c τ`, and `0 ≤ μ τ`. -/
theorem posDef_csFullOperator {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i)
    {c τ μ : ℝ} (h1c : 0 < 1 + c * τ) (hμτ : 0 ≤ μ * τ) : (csFullOperator W c τ μ).PosDef := by
  rw [csFullOperator_def]
  exact posDef_smul_one_add_smul_psd (posSemidef_symNormLaplacian hW hW_nonneg hd) h1c hμτ

/-- Full-space convexity splitting implicit update equation:
`τ⁻¹ (U' - U) + μ L_s U' + c U' = -(1 / (2 μ)) T(U) + c U + D_ω (UHat - U)`. -/
def IsCsFullStep {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix V V ℝ) (c τ μ : ℝ)
    (ω : V → ℝ) (UHat U U' : Matrix V κ ℝ) : Prop :=
  τ⁻¹ • (U' - U) + μ • (symNormLaplacian W * U') + c • U' =
    -(1 / (2 * μ)) • multiWellSubgradMatrix U + c • U + fidelityMatrix ω * (UHat - U)
theorem isCsFullStep_def {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix V V ℝ) (c τ μ : ℝ)
    (ω : V → ℝ) (UHat U U' : Matrix V κ ℝ) :
    IsCsFullStep W c τ μ ω UHat U U' =
      (τ⁻¹ • (U' - U) + μ • (symNormLaplacian W * U') + c • U' =
        -(1 / (2 * μ)) • multiWellSubgradMatrix U + c • U + fidelityMatrix ω * (UHat - U)) := by
  rfl
@[simp, grind =] theorem isCsFullStep_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix V V ℝ) (c τ μ : ℝ) (ω : V → ℝ) (UHat U U' : Matrix V κ ℝ) :
    IsCsFullStep W c τ μ ω UHat U U' ↔
      τ⁻¹ • (U' - U) + μ • (symNormLaplacian W * U') + c • U' =
        -(1 / (2 * μ)) • multiWellSubgradMatrix U + c • U + fidelityMatrix ω * (UHat - U) := by
  rfl

/-- Reformulation of `IsCsFullStep` as `csFullOperator W c τ μ * U' = ...` when `0 < τ`. -/
theorem isCsFullStep_iff_mul_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix V V ℝ) {c τ μ : ℝ} (hτ : 0 < τ) (ω : V → ℝ) (UHat U U' : Matrix V κ ℝ) :
    IsCsFullStep W c τ μ ω UHat U U' ↔
      csFullOperator W c τ μ * U' =
        (1 + c * τ) • U - (τ / (2 * μ)) • multiWellSubgradMatrix U +
          τ • (fidelityMatrix ω * (UHat - U)) := by
  rw [isCsFullStep_iff]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hlhs : τ • (τ⁻¹ • (U' - U) + μ • (symNormLaplacian W * U') + c • U') =
      csFullOperator W c τ μ * U' - U := by
    rw [csFullOperator_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hτ_ne]; ring
  have hrhs : τ • (-(1 / (2 * μ)) • multiWellSubgradMatrix U + c • U +
        fidelityMatrix ω * (UHat - U)) =
      (c * τ) • U - (τ / (2 * μ)) • multiWellSubgradMatrix U +
        τ • (fidelityMatrix ω * (UHat - U)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h; have hmul := congrArg (τ • ·) h; rw [hlhs, hrhs] at hmul; ext i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  · intro h; refine smul_right_injective (Matrix V κ ℝ) hτ_ne ?_
    dsimp only; rw [hlhs, hrhs, h]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Existence and uniqueness of the full-space convexity splitting update `U'` when `0 < τ`,
`0 < μ`, and `0 < 1 + c τ`. -/
theorem existsUnique_csFullStep {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, 0 < vertexDegree W i) {c τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ)
    (h1c : 0 < 1 + c * τ) (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    ∃! U' : Matrix V κ ℝ, IsCsFullStep W c τ μ ω UHat U U' := by
  simp_rw [isCsFullStep_iff_mul_eq W hτ]
  exact existsUnique_linear_step (posDef_csFullOperator hW hW_nonneg hd h1c (mul_pos hμ hτ).le) _

/-- Galerkin reduction of the full-space convexity splitting step onto an orthonormal eigenbasis
`Phi` of `symNormLaplacian W`: projected coefficients satisfy `UCal' = csSpectralStep ...`. -/
theorem csFullStep_galerkin_eq_csSpectralStep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix V V ℝ} {c τ μ : ℝ} (hτ : 0 < τ) (ω : V → ℝ)
    {Phi : Matrix V ι ℝ} {Λ : ι → ℝ}
    (heig : symNormLaplacian W * Phi = Phi * Matrix.diagonal Λ) (horth : Phiᵀ * Phi = 1)
    (hpos : ∀ r, 0 < 1 + c * τ + μ * τ * Λ r) {UHat U U' : Matrix V κ ℝ}
    {UCal UCal' : Matrix ι κ ℝ} (hU : U = Phi * UCal) (hU' : U' = Phi * UCal')
    (hstep : IsCsFullStep W c τ μ ω UHat U U') :
    UCal' = csSpectralStep c τ μ ω Phi Λ UHat U UCal := by
  rw [isCsFullStep_iff_mul_eq W hτ] at hstep
  have hproj := congrArg (Phiᵀ * ·) hstep
  have hlhs : Phiᵀ * (csFullOperator W c τ μ * U') = csReducedDiagMatrix c τ μ Λ * UCal' := by
    rw [hU', csFullOperator_def, csReducedDiagMatrix_def]
    exact galerkin_project_linear_op heig horth (1 + c * τ) (μ * τ) UCal'
  have hrhs : Phiᵀ * ((1 + c * τ) • U - (τ / (2 * μ)) • multiWellSubgradMatrix U +
        τ • (fidelityMatrix ω * (UHat - U))) =
      (1 + c * τ) • UCal - (τ / (2 * μ)) • (Phiᵀ * multiWellSubgradMatrix U) +
        τ • (Phiᵀ * fidelityMatrix ω * (UHat - U)) := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      hU, ← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.mul_assoc]
  rw [hlhs, hrhs] at hproj
  have hdiag : csReducedDiagMatrix c τ μ Λ = Matrix.diagonal fun r ↦ 1 + c * τ + μ * τ * Λ r := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [csSpectralStep_def]; exact inv_mul_eq_of_diag_pos hdiag hpos hproj
end FullSpaceCS

/-! ### 3. Full-Space MBO Diffusion and Simplex Vertex Thresholding -/

section FullSpaceMBO
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-space MBO implicit diffusion operator `I + τ L_s`. -/
noncomputable def mboFullOperator (W : Matrix V V ℝ) (τ : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + τ • symNormLaplacian W
theorem mboFullOperator_def (W : Matrix V V ℝ) (τ : ℝ) :
    mboFullOperator W τ = (1 : Matrix V V ℝ) + τ • symNormLaplacian W := by rfl
/-- Positive definiteness of `mboFullOperator W τ` under symmetric nonnegative weights, positive
degrees, and `0 ≤ τ`. -/
theorem posDef_mboFullOperator {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {τ : ℝ} (hτ : 0 ≤ τ) :
    (mboFullOperator W τ).PosDef := by
  rw [mboFullOperator_def]
  have h := posDef_smul_one_add_smul_psd (posSemidef_symNormLaplacian hW hW_nonneg hd)
    zero_lt_one hτ
  rwa [one_smul] at h

/-- Full-space MBO diffusion half-step equation:
`τ⁻¹ (UHalf - U) = -(L_s UHalf) - D_ω (UHat - U)`. -/
def IsMboDiffusionStep {κ : Type*} (W : Matrix V V ℝ) (τ : ℝ) (ω : V → ℝ)
    (UHat U UHalf : Matrix V κ ℝ) : Prop :=
  τ⁻¹ • (UHalf - U) = -(symNormLaplacian W * UHalf) - fidelityMatrix ω * (UHat - U)
theorem isMboDiffusionStep_def {κ : Type*} (W : Matrix V V ℝ) (τ : ℝ) (ω : V → ℝ)
    (UHat U UHalf : Matrix V κ ℝ) :
    IsMboDiffusionStep W τ ω UHat U UHalf =
      (τ⁻¹ • (UHalf - U) = -(symNormLaplacian W * UHalf) - fidelityMatrix ω * (UHat - U)) := by rfl
@[simp, grind =] theorem isMboDiffusionStep_iff {κ : Type*} (W : Matrix V V ℝ) (τ : ℝ) (ω : V → ℝ)
    (UHat U UHalf : Matrix V κ ℝ) :
    IsMboDiffusionStep W τ ω UHat U UHalf ↔
      τ⁻¹ • (UHalf - U) = -(symNormLaplacian W * UHalf) - fidelityMatrix ω * (UHat - U) := by rfl

/-- Reformulation of `IsMboDiffusionStep` as `(I + τ L_s) UHalf = U - τ D_ω (UHat - U)` for
`0 < τ`. -/
theorem isMboDiffusionStep_iff_mul_eq {κ : Type*} (W : Matrix V V ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ω : V → ℝ) (UHat U UHalf : Matrix V κ ℝ) :
    IsMboDiffusionStep W τ ω UHat U UHalf ↔
      mboFullOperator W τ * UHalf = U - τ • (fidelityMatrix ω * (UHat - U)) := by
  rw [isMboDiffusionStep_iff]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  constructor
  · intro h; have hmul := congrArg (τ • ·) h
    rw [mboFullOperator_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; ext i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    have hinv : τ * (τ⁻¹ * (UHalf i j - U i j)) = UHalf i j - U i j := by field_simp [hτ_ne]
    linarith
  · intro h; rw [mboFullOperator_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
    ext i j; have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    have heq : UHalf i j - U i j =
        τ * (-(symNormLaplacian W * UHalf) i j - (fidelityMatrix ω * (UHat - U)) i j) := by
      linarith
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]

/-- Existence and uniqueness of the full-space MBO diffusion half-step `UHalf` when `0 < τ`. -/
theorem existsUnique_mboDiffusionStep {κ : Type*} {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {τ : ℝ} (hτ : 0 < τ)
    (ω : V → ℝ) (UHat U : Matrix V κ ℝ) :
    ∃! UHalf : Matrix V κ ℝ, IsMboDiffusionStep W τ ω UHat U UHalf := by
  simp_rw [isMboDiffusionStep_iff_mul_eq W hτ]
  exact existsUnique_linear_step (posDef_mboFullOperator hW hW_nonneg hd hτ.le) _

/-- Galerkin reduction of the full-space MBO diffusion half-step onto an orthonormal eigenbasis
`Phi` of `symNormLaplacian W`: projected coefficients satisfy
`UCalHalf = mboSpectralHalfStep ...`. -/
theorem mboDiffusionStep_galerkin_eq_mboSpectralHalfStep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix V V ℝ} {τ : ℝ} (hτ : 0 < τ) (ω : V → ℝ) {Phi : Matrix V ι ℝ} {Λ : ι → ℝ}
    (heig : symNormLaplacian W * Phi = Phi * Matrix.diagonal Λ) (horth : Phiᵀ * Phi = 1)
    (hpos : ∀ r, 0 < 1 + τ * Λ r) {UHat U UHalf : Matrix V κ ℝ} {UCal UCalHalf : Matrix ι κ ℝ}
    (hU : U = Phi * UCal) (hUHalf : UHalf = Phi * UCalHalf)
    (hstep : IsMboDiffusionStep W τ ω UHat U UHalf) :
    UCalHalf = mboSpectralHalfStep τ ω Phi Λ UHat UCal := by
  rw [isMboDiffusionStep_iff_mul_eq W hτ] at hstep
  have hproj := congrArg (Phiᵀ * ·) hstep
  have hlhs : Phiᵀ * (mboFullOperator W τ * UHalf) = mboReducedDiagMatrix τ Λ * UCalHalf := by
    rw [hUHalf, mboFullOperator_def, mboReducedDiagMatrix_def]
    simpa [one_smul] using galerkin_project_linear_op heig horth 1 τ UCalHalf
  have hrhs : Phiᵀ * (U - τ • (fidelityMatrix ω * (UHat - U))) =
      UCal - τ • (Phiᵀ * fidelityMatrix ω * (UHat - Phi * UCal)) := by
    rw [hU, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, horth, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [hlhs, hrhs] at hproj
  have hdiag : mboReducedDiagMatrix τ Λ = Matrix.diagonal fun r ↦ 1 + τ * Λ r := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [mboSpectralHalfStep_def]; exact inv_mul_eq_of_diag_pos hdiag hpos hproj
end FullSpaceMBO

section SimplexThresholding
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `k` indexes a closest simplex vertex `e_k` to `p : κ → ℝ` in squared Euclidean distance. -/
def IsClosestSimplexVertex (p : κ → ℝ) (k : κ) : Prop :=
  ∀ j : κ, ∑ m : κ, (p m - (Pi.single k 1 : κ → ℝ) m) ^ 2 ≤
    ∑ m : κ, (p m - (Pi.single j 1 : κ → ℝ) m) ^ 2
theorem isClosestSimplexVertex_def (p : κ → ℝ) (k : κ) :
    IsClosestSimplexVertex p k =
      (∀ j : κ, ∑ m : κ, (p m - (Pi.single k 1 : κ → ℝ) m) ^ 2 ≤
        ∑ m : κ, (p m - (Pi.single j 1 : κ → ℝ) m) ^ 2) := by rfl

private lemma sum_sub_single_sq_eq (p : κ → ℝ) (k : κ) :
    ∑ m : κ, (p m - (Pi.single k 1 : κ → ℝ) m) ^ 2 = (∑ m : κ, (p m) ^ 2) - 2 * p k + 1 := by
  have hexp : ∑ m : κ, (p m - (Pi.single k 1 : κ → ℝ) m) ^ 2 =
      (∑ m : κ, (p m) ^ 2) - 2 * (∑ m : κ, p m * (Pi.single k 1 : κ → ℝ) m) +
        ∑ m : κ, ((Pi.single k 1 : κ → ℝ) m) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcross : ∑ m : κ, p m * (Pi.single k 1 : κ → ℝ) m = p k := by
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp
  have hsq : ∑ m : κ, ((Pi.single k 1 : κ → ℝ) m) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp
  rw [hexp, hcross, hsq]

/-- MBO simplex thresholding characterization: `e_k` is a closest simplex vertex to `p` iff `p_k`
is maximal among the entries of `p`. -/
@[simp, grind =] theorem isClosestSimplexVertex_iff_ge (p : κ → ℝ) (k : κ) :
    IsClosestSimplexVertex p k ↔ ∀ j : κ, p j ≤ p k := by
  rw [isClosestSimplexVertex_def]; refine forall_congr' fun j ↦ ?_
  rw [sum_sub_single_sq_eq p k, sum_sub_single_sq_eq p j]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Over a nonempty finite class type `κ`, every vector `p : κ → ℝ` admits at least one closest
simplex vertex `e_k`. -/
theorem exists_isClosestSimplexVertex [Nonempty κ] (p : κ → ℝ) :
    ∃ k : κ, IsClosestSimplexVertex p k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  exact ⟨k, (isClosestSimplexVertex_iff_ge p k).mpr fun j ↦ hk j (Finset.mem_univ j)⟩
end SimplexThresholding

/-! ### 4. Row-Wise Simplex Projection and Sorting-Based `projsplx` Algorithm -/

section SimplexProjection
variable {V κ : Type*} [Fintype κ]

/-- Row-wise Euclidean metric projection `\mathrm{projspx}(U)` onto `Optimization.stdSimplex κ`. -/
noncomputable def projSimplexRows (U : Matrix V κ ℝ) : Matrix V κ ℝ :=
  Matrix.of fun i j ↦ Optimization.projSimplex (Matrix.rowVec U i) j
theorem projSimplexRows_def (U : Matrix V κ ℝ) :
    projSimplexRows U =
      Matrix.of fun i j ↦ Optimization.projSimplex (Matrix.rowVec U i) j := by rfl
@[simp, grind =] theorem projSimplexRows_apply (U : Matrix V κ ℝ) (i : V) (j : κ) :
    projSimplexRows U i j = Optimization.projSimplex (Matrix.rowVec U i) j := by rfl
/-- For a nonempty class index type `κ`, `projSimplexRows U` belongs to `feasibleSet V κ`. -/
theorem projSimplexRows_mem_feasibleSet [Nonempty κ] (U : Matrix V κ ℝ) :
    projSimplexRows U ∈ feasibleSet V κ := by
  rw [mem_feasibleSet]; intro i
  have hrow :
      WithLp.toLp 2 (projSimplexRows U i) = Optimization.projSimplex (Matrix.rowVec U i) := by
    ext j; simp
  rw [hrow]; exact Optimization.projSimplex_mem (Matrix.rowVec U i)
/-- Row-wise simplex projection fixes every matrix already belonging to `feasibleSet V κ`. -/
@[simp] theorem projSimplexRows_eq_self {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ) :
    projSimplexRows U = U := by
  ext i j
  have hrow : Matrix.rowVec U i = WithLp.toLp 2 (U i) := by ext k; simp
  rw [projSimplexRows_apply, hrow, Optimization.projSimplex_eq_self (mem_feasibleSet.mp hU i)]
/-- Row-wise water-filling threshold characterization
`(projSimplexRows U)_{ij} = \max(0, U_{ij} - t̂)` with row sum `1` for every vertex `i : V`. -/
theorem exists_projSimplexRows_eq_max [Nonempty κ] (U : Matrix V κ ℝ) (i : V) :
    ∃ tHat : ℝ, (∀ j : κ, projSimplexRows U i j = max 0 (U i j - tHat)) ∧
      ∑ j : κ, projSimplexRows U i j = 1 := by
  simpa only [projSimplexRows_apply, Matrix.rowVec_apply] using
    Optimization.exists_projSimplex_eq_max (Matrix.rowVec U i)
/-- Projected spectral MBO update `\mathcal{U}^{\ell + 1} = \mathrm{projspx}(\mathcal{U}^{\ell})`
combining `mboSpectralHalfStep` with row-wise simplex projection. -/
noncomputable def mboProjectedSpectralStep {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (τ : ℝ) (ω : V → ℝ) (Phi : Matrix V ι ℝ) (Λ : ι → ℝ)
    (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  projSimplexRows (mboSpectralHalfStep τ ω Phi Λ UHat UCal)
theorem mboProjectedSpectralStep_def {ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (τ : ℝ) (ω : V → ℝ) (Phi : Matrix V ι ℝ) (Λ : ι → ℝ)
    (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) :
    mboProjectedSpectralStep τ ω Phi Λ UHat UCal =
      projSimplexRows (mboSpectralHalfStep τ ω Phi Λ UHat UCal) := by rfl
/-- Over a nonempty class type `κ`, `mboProjectedSpectralStep` maps into `feasibleSet ι κ`. -/
theorem mboProjectedSpectralStep_mem_feasibleSet {ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Nonempty κ] (τ : ℝ) (ω : V → ℝ) (Phi : Matrix V ι ℝ)
    (Λ : ι → ℝ) (UHat : Matrix V κ ℝ) (UCal : Matrix ι κ ℝ) :
    mboProjectedSpectralStep τ ω Phi Λ UHat UCal ∈ feasibleSet ι κ := by
  rw [mboProjectedSpectralStep_def]; exact projSimplexRows_mem_feasibleSet _
end SimplexProjection

section SortingSimplexProj
variable {K : ℕ}

/-- Ascendingly sorted tuple `ŷ = y ∘ Tuple.sort y` of `y : Fin K → ℝ`. -/
noncomputable def projsplxSorted (y : Fin K → ℝ) : Fin K → ℝ := y ∘ Tuple.sort y
theorem projsplxSorted_def (y : Fin K → ℝ) : projsplxSorted y = y ∘ Tuple.sort y := by rfl
@[simp, grind =] theorem projsplxSorted_apply (y : Fin K → ℝ) (j : Fin K) :
    projsplxSorted y j = y (Tuple.sort y j) := by rfl
/-- Ascending monotonicity `ŷ_a ≤ ŷ_b` for `a ≤ b` in `Fin K`. -/
theorem monotone_projsplxSorted (y : Fin K → ℝ) : Monotone (projsplxSorted y) := by
  rw [projsplxSorted_def]; exact Tuple.monotone_sort y

/-- Candidate water-filling threshold `t_m = ((∑_{j : m ≤ j} ŷ_j) - 1) / (K - m)` at index `m`. -/
noncomputable def projsplxCandidate (y : Fin K → ℝ) (m : ℕ) : ℝ :=
  ((∑ j : Fin K with m ≤ j.val, projsplxSorted y j) - 1) / ((K - m : ℕ) : ℝ)
theorem projsplxCandidate_def (y : Fin K → ℝ) (m : ℕ) :
    projsplxCandidate y m =
      ((∑ j : Fin K with m ≤ j.val, projsplxSorted y j) - 1) / ((K - m : ℕ) : ℝ) := by rfl

/-- Active cutoff index `î ∈ {0, …, K - 1}` of the sorting-based simplex projection: largest
`m ∈ [1, K)` satisfying `ŷ_{m - 1} ≤ t_m`, or `0` if none exists. -/
noncomputable def projsplxCutoff (y : Fin K → ℝ) : ℕ := by
  classical
  exact ((Finset.Ico 1 K).filter fun m ↦
    ∃ hm : m - 1 < K, projsplxSorted y ⟨m - 1, hm⟩ ≤ projsplxCandidate y m).sup id
theorem projsplxCutoff_def (y : Fin K → ℝ) : projsplxCutoff y = by
    classical
    exact ((Finset.Ico 1 K).filter fun m ↦
      ∃ hm : m - 1 < K, projsplxSorted y ⟨m - 1, hm⟩ ≤ projsplxCandidate y m).sup id := by rfl

/-- Selected threshold `t̂ = t_{î}` of the sorting-based simplex projection. -/
noncomputable def projsplxThreshold (y : Fin K → ℝ) : ℝ :=
  projsplxCandidate y (projsplxCutoff y)
theorem projsplxThreshold_def (y : Fin K → ℝ) :
    projsplxThreshold y = projsplxCandidate y (projsplxCutoff y) := by rfl

/-- Sorting-based simplex projection vector `x = (y - t̂)_+` on `Fin K → ℝ`. -/
noncomputable def projsplxVec (y : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ max 0 (y j - projsplxThreshold y)
theorem projsplxVec_def (y : Fin K → ℝ) :
    projsplxVec y = fun j ↦ max 0 (y j - projsplxThreshold y) := by rfl
@[simp, grind =] theorem projsplxVec_apply (y : Fin K → ℝ) (j : Fin K) :
    projsplxVec y j = max 0 (y j - projsplxThreshold y) := by rfl

private lemma filter_ge_eq_Ici {m : ℕ} (hm : m < K) :
    ({j : Fin K | m ≤ j.val} : Finset (Fin K)) = Finset.Ici ⟨m, hm⟩ := by
  ext j; simp [Fin.le_def]

private lemma sorted_le_projsplxThreshold_of_lt {y : Fin K → ℝ} {j : Fin K}
    (hj : j.val < projsplxCutoff y) : projsplxSorted y j ≤ projsplxThreshold y := by
  classical
  set S := (Finset.Ico 1 K).filter fun m ↦
    ∃ hm : m - 1 < K, projsplxSorted y ⟨m - 1, hm⟩ ≤ projsplxCandidate y m
  have hc_eq : projsplxCutoff y = S.sup id := projsplxCutoff_def y
  have hc_pos : 0 < projsplxCutoff y := Nat.zero_le j.val |>.trans_lt hj
  have hS : S.Nonempty := by
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hzero : projsplxCutoff y = 0 := by rw [hc_eq, hEmpty]; simp
    omega
  obtain ⟨m, hmS, hm_eq⟩ := Finset.exists_mem_eq_sup S hS id
  have hcS : projsplxCutoff y ∈ S := by rw [hc_eq, hm_eq]; exact hmS
  obtain ⟨_, hm, hle⟩ := Finset.mem_filter.mp hcS
  have hj_le : j ≤ ⟨projsplxCutoff y - 1, hm⟩ := by rw [Fin.le_def]; dsimp only; omega
  exact (monotone_projsplxSorted y hj_le).trans (by rwa [projsplxThreshold_def])

section NeZeroK
variable [NeZero K]

/-- For `K > 0`, the sorting-based cutoff index satisfies `projsplxCutoff y < K`. -/
theorem projsplxCutoff_lt (y : Fin K → ℝ) : projsplxCutoff y < K := by
  classical
  rw [projsplxCutoff_def, Finset.sup_lt_iff (Nat.pos_of_ne_zero (NeZero.ne K))]
  exact fun m hm ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2

private lemma projsplxThreshold_lt_sorted_cutoff (y : Fin K → ℝ) :
    projsplxThreshold y < projsplxSorted y ⟨projsplxCutoff y, projsplxCutoff_lt y⟩ := by
  classical
  set c := projsplxCutoff y
  have hc : c < K := projsplxCutoff_lt y
  rw [projsplxThreshold_def]
  by_cases hc1 : c + 1 < K
  · have hnotmem : c + 1 ∉ (Finset.Ico 1 K).filter fun m ↦
        ∃ hm : m - 1 < K, projsplxSorted y ⟨m - 1, hm⟩ ≤ projsplxCandidate y m := by
      intro hmem
      have hle : c + 1 ≤ c := by
        dsimp only [c]; rw [projsplxCutoff_def]; exact Finset.le_sup (f := id) hmem
      omega
    have hlt_next : projsplxCandidate y (c + 1) < projsplxSorted y ⟨c, hc⟩ := by
      have hIco : c + 1 ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨by omega, hc1⟩
      have hnot : ¬∃ hm : c < K, projsplxSorted y ⟨c, hm⟩ ≤ projsplxCandidate y (c + 1) := by
        simpa [Finset.mem_filter, hIco] using hnotmem
      push Not at hnot; exact hnot hc
    have hsplit : ({j : Fin K | c ≤ j.val} : Finset (Fin K)) =
        insert ⟨c, hc⟩ ({j : Fin K | c + 1 ≤ j.val} : Finset (Fin K)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotin : (⟨c, hc⟩ : Fin K) ∉ ({j : Fin K | c + 1 ≤ j.val} : Finset (Fin K)) := by simp
    have hden1 : (0 : ℝ) < ((K - (c + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - (c + 1))
    have hden0 : (0 : ℝ) < ((K - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - c)
    have hsum1 : (∑ j : Fin K with c + 1 ≤ j.val, projsplxSorted y j) - 1 =
        ((K - (c + 1) : ℕ) : ℝ) * projsplxCandidate y (c + 1) := by
      rw [projsplxCandidate_def, mul_div_cancel₀ _ hden1.ne']
    have hsum0 : (∑ j : Fin K with c ≤ j.val, projsplxSorted y j) - 1 =
        projsplxSorted y ⟨c, hc⟩ + ((K - (c + 1) : ℕ) : ℝ) * projsplxCandidate y (c + 1) := by
      rw [hsplit, Finset.sum_insert hnotin, add_sub_assoc, hsum1]
    have hnum_lt : (∑ j : Fin K with c ≤ j.val, projsplxSorted y j) - 1 <
        ((K - c : ℕ) : ℝ) * projsplxSorted y ⟨c, hc⟩ := by
      have hnat : ((K - c : ℕ) : ℝ) = 1 + ((K - (c + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K - c = 1 + (K - (c + 1)))
      rw [hsum0, hnat, add_mul, one_mul]; nlinarith
    rw [projsplxCandidate_def, div_lt_iff₀ hden0]; linarith
  · have hsingle : ({j : Fin K | c ≤ j.val} : Finset (Fin K)) = {⟨c, hc⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hden : ((K - c : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : K - c = 1)
    rw [projsplxCandidate_def, hsingle, Finset.sum_singleton, hden, div_one]; linarith

/-- Exact unit-sum identity `∑_j projsplxVec y j = 1` for the sorting-based simplex projection. -/
theorem sum_projsplxVec (y : Fin K → ℝ) : ∑ j : Fin K, projsplxVec y j = 1 := by
  set c := projsplxCutoff y
  have hc : c < K := projsplxCutoff_lt y
  have hperm : ∑ j : Fin K, projsplxVec y j =
      ∑ j : Fin K, max 0 (projsplxSorted y j - projsplxThreshold y) := by
    simp only [projsplxVec_apply, projsplxSorted_apply]
    exact (Equiv.sum_comp (Tuple.sort y) fun j ↦ max 0 (y j - projsplxThreshold y)).symm
  rw [hperm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin K ↦ c ≤ j.val)]
  have hinact : (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ ¬c ≤ j.val),
      max 0 (projsplxSorted y j - projsplxThreshold y)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ max_eq_left (sub_nonpos.mpr ?_)
    exact sorted_le_projsplxThreshold_of_lt (not_le.mp (Finset.mem_filter.mp hj).2)
  have hact : (∑ j : Fin K with c ≤ j.val, max 0 (projsplxSorted y j - projsplxThreshold y)) =
      ∑ j : Fin K with c ≤ j.val, (projsplxSorted y j - projsplxThreshold y) := by
    refine Finset.sum_congr rfl fun j hj ↦ max_eq_right (sub_nonneg.mpr ?_)
    have hj_ge : (⟨c, hc⟩ : Fin K) ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
    exact (projsplxThreshold_lt_sorted_cutoff y).le.trans (monotone_projsplxSorted y hj_ge)
  have hcard : ({j : Fin K | c ≤ j.val} : Finset (Fin K)).card = K - c := by
    rw [filter_ge_eq_Ici hc, Fin.card_Ici]
  have hden : ((K - c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : K - c ≠ 0)
  rw [hinact, add_zero, hact, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    projsplxThreshold_def, projsplxCandidate_def, mul_div_cancel₀ _ hden]
  ring

/-- The sorting-based projection `projsplxVec y` belongs to `Optimization.stdSimplex (Fin K)`. -/
theorem toLp_projsplxVec_mem_stdSimplex (y : Fin K → ℝ) :
    WithLp.toLp 2 (projsplxVec y) ∈ Optimization.stdSimplex (Fin K) := by
  rw [Optimization.mem_stdSimplex_iff]
  exact ⟨fun j ↦ le_max_left 0 _, sum_projsplxVec y⟩

/-- Equivalence of the sorting-based `projsplxVec` algorithm with the Euclidean metric projection
`Optimization.projSimplex` onto `Optimization.stdSimplex (Fin K)`. -/
theorem toLp_projsplxVec_eq_projSimplex (y : Fin K → ℝ) :
    WithLp.toLp 2 (projsplxVec y) = Optimization.projSimplex (WithLp.toLp 2 y) := by
  exact Optimization.eq_projSimplex_of_eq_max
    (lam := projsplxThreshold y) (fun j ↦ by simp) (sum_projsplxVec y)

/-- On `Matrix V (Fin K) ℝ` (`K > 0`), `projSimplexRows` coincides entrywise with applying the
sorting-based `projsplxVec` procedure to each row `U i`. -/
theorem projSimplexRows_apply_eq_projsplxVec {V : Type*} (U : Matrix V (Fin K) ℝ)
    (i : V) (j : Fin K) :
    projSimplexRows U i j = projsplxVec (U i) j := by
  have hrow : Matrix.rowVec U i = WithLp.toLp 2 (U i) := by ext k; simp
  rw [projSimplexRows_apply, hrow, ← toLp_projsplxVec_eq_projSimplex (U i)]
end NeZeroK
end SortingSimplexProj

end Papers.arxiv_2508_09738
