module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import Papers.arxiv_2401_02300.StokesFormulation
public import Papers.arxiv_2401_02300.StokesBlocks
public import Papers.arxiv_2401_02300.StokesInfSup

import Papers.arxiv_2401_02300.StokesKernelStability
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Robust Loss and Two-Sided Error Estimate for the Discrete Stokes Problem

This module formalizes Section 3.6.3 (`main.tex:1486–1543`, eqs. (80)–(83)) of
*Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`) under standard Lean axioms:

1. **7-component discrete Stokes residual** (`stokesResidual7`, eqs. (80) & (82)):
   `RES_{6a}`–`RES_{6g}` and its inner-product pairing with test functions in `StokesTilde N`.
2. **Full 3×3 block Stokes Riesz representative and robust loss** (`stokesResVec`, `stokesResRep`,
   `stokesRobustLoss`, eq. (81)): `LOSS(u) = ‖r(u)‖_{graph}^2 = RES(u)^T G⁻¹ RES(u)` using the
   full 3×3 block graph Gram matrix `G = stokesGraphGram N` on `StokesTilde N` (`fromBlocks3` form
   `stokesRobustLoss_eq_dotProduct_inv_fromBlocks3`), whose Riesz representative `r(u)`
   automatically lies in `V_G = stokesGraphOrthKer N` (`stokesResRep_mem_stokesGraphOrthKer`).
3. **Two-sided Stokes robustness error bound** (`stokes_robustness_estimate`, eq. (83)):
   `1 · √LOSS(u) ≤ ‖u - u_exact‖_U ≤ (1 / α_{V_G}) √LOSS(u)` combining `μ = 1`
   (`stokesBilin_bounded`) and `α_{V_G} = stokesInfSupVG N hN = √λ₁`
   (`exists_vg_mul_le_stokesBilin_of_mem_U`, `sInf_stokesGenEigSet_eq_sq`).
4. **Reduced `U`-subspace formulation and comparison** (`stokesRobustLossU`,
   `stokes_robustness_estimateU`, `stokesRobustLossU_le_stokesRobustLoss`,
   `exists_stokesRobustLossU_lt_stokesRobustLoss`): the restricted quadratic form
   `RES_U(u)^T G_U⁻¹ RES_U(u)` on `U = stokesUSubmodule N` (consistent with `U = V` at
   `main.tex:1089`) satisfies `LOSS_U(u) ≤ LOSS(u)` and is strictly smaller at some `u ∈ U` for
   every `N ≥ 2` since `U ≠ V_G`.
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators Matrix

public section

private lemma l2Inner_neg_right' (N : ℕ) (u v : Dh N) :
    l2Inner N u (-v) = -l2Inner N u v := by
  simp [l2Inner_def, Finset.mul_sum]

private lemma l2Inner_zero_right' (N : ℕ) (u : Dh N) :
    l2Inner N u 0 = 0 := by
  rw [l2Inner_comm, l2Inner_zero_left]

private lemma stokesBilin_sub_left' (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesBilin N (u₁ - u₂) v = stokesBilin N u₁ v - stokesBilin N u₂ v := by
  have h1 := stokesBilin_eq_dotProduct N u₁ v
  have h2 := stokesBilin_eq_dotProduct N u₂ v
  have h12 := stokesBilin_eq_dotProduct N (u₁ - u₂) v
  rw [← h1, ← h2, ← h12, map_sub, Matrix.mulVec_sub, dotProduct_sub]

private lemma stokesBilin_sum_right' {ι : Type*} (N : ℕ) (u : StokesTilde N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesBilin N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesBilin N u (g j) := by
  rw [stokesBilin_def, map_sum, stokesRawL2Inner_sum_right]
  simp only [stokesBilin_def]

private lemma stokesBilin_add_right' (N : ℕ) (u v₁ v₂ : StokesTilde N) :
    stokesBilin N u (v₁ + v₂) = stokesBilin N u v₁ + stokesBilin N u v₂ := by
  rw [stokesBilin_def, map_add, stokesRawL2Inner_add_right, stokesBilin_def, stokesBilin_def]

private lemma stokesBilin_smul_right' (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N u (c • v) = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, stokesRawL2Inner_smul_right, stokesBilin_def]

private lemma stokesGraphInner_add_left' (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesGraphInner N (u₁ + u₂) v = stokesGraphInner N u₁ v + stokesGraphInner N u₂ v := by
  simp only [stokesGraphInner_def, stokesL2Inner_def, map_add, stokesRawL2Inner_add_left]
  ring

private lemma stokesGraphInner_add_right' (N : ℕ) (u v₁ v₂ : StokesTilde N) :
    stokesGraphInner N u (v₁ + v₂) = stokesGraphInner N u v₁ + stokesGraphInner N u v₂ := by
  rw [stokesGraphInner_comm, stokesGraphInner_add_left', stokesGraphInner_comm N v₁ u,
    stokesGraphInner_comm N v₂ u]

private lemma stokesGraphInner_smul_left' (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N (c • u) v = c * stokesGraphInner N u v := by
  simp only [stokesGraphInner_def, stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_left]
  ring

private lemma stokesGraphInner_smul_right' (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N u (c • v) = c * stokesGraphInner N u v := by
  rw [stokesGraphInner_comm, stokesGraphInner_smul_left', stokesGraphInner_comm]

private lemma stokesGraphInner_sub_left' (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesGraphInner N (u₁ - u₂) v = stokesGraphInner N u₁ v - stokesGraphInner N u₂ v := by
  rw [sub_eq_add_neg, stokesGraphInner_add_left', ← neg_one_smul ℝ u₂,
    stokesGraphInner_smul_left']
  ring

private lemma stokesGraphInner_self_nonneg' (N : ℕ) (v : StokesTilde N) :
    0 ≤ stokesGraphInner N v v := by
  rw [← inner_graphToEuclidean N v v]
  exact real_inner_self_nonneg

private lemma abs_stokesGraphInner_le' (N : ℕ) (u v : StokesTilde N) :
    |stokesGraphInner N u v| ≤ stokesGraphNorm N u * stokesGraphNorm N v := by
  rw [stokesGraphNorm_def, stokesGraphNorm_def, ← inner_graphToEuclidean N u v,
    ← inner_graphToEuclidean N u u, ← inner_graphToEuclidean N v v,
    ← Real.norm_eq_abs, real_inner_self_eq_norm_sq (graphToEuclidean N u),
    real_inner_self_eq_norm_sq (graphToEuclidean N v),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

private lemma stokesGraphNorm_pos_of_ne_zero'' (N : ℕ) (hN : 1 ≤ N) {v : StokesTilde N}
    (hv : v ≠ 0) : 0 < stokesGraphNorm N v := by
  rw [stokesGraphNorm_def]
  refine Real.sqrt_pos.mpr ?_
  have hpos := (stokesGraphGram_posDef N hN).dotProduct_mulVec_pos (x := stokesCoords N v) (by
    intro hx
    apply hv
    exact (stokesTildeBasis N).equivFun.injective (by
      rw [map_zero, ← stokesCoords_def]
      exact hx))
  rw [star_trivial, stokesGraphInner_eq_dotProduct] at hpos
  exact hpos

/-! ### 1. 7-Component Residual and Weak Right-Hand Side -/

/-- Discrete 7-component Stokes residual `(RES_{6a}, ..., RES_{6g})` (`main.tex:1503–1512`,
eq. (80)). -/
noncomputable def stokesResidual7 (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) : StokesRaw N where
  s11 := nablaXNeg N u.u1.toDh - u.s11
  s12 := nablaYNeg N u.u1.toDh - u.s12
  s21 := nablaXNeg N u.u2.toDh - u.s21
  s22 := nablaYNeg N u.u2.toDh - u.s22
  u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p - f₁
  u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p - f₂
  p := nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh

theorem stokesResidual7_def (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResidual7 N f₁ f₂ u =
      { s11 := nablaXNeg N u.u1.toDh - u.s11
        s12 := nablaYNeg N u.u1.toDh - u.s12
        s21 := nablaXNeg N u.u2.toDh - u.s21
        s22 := nablaYNeg N u.u2.toDh - u.s22
        u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p - f₁
        u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p - f₂
        p := nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh } := by
  rfl

/-- Weak residual pairing of `stokesResidual7` against a test function `v = (τ, v, q)` with
sign-flipped `τ` gives `(A u, v)_h - (f, v)_h`. -/
theorem stokesRawL2Inner_stokesResidual7_eq (N : ℕ) (f₁ f₂ : Dh N) (u v : StokesTilde N) :
    stokesRawL2Inner N (stokesResidual7 N f₁ f₂ u)
        { s11 := -v.s11, s12 := -v.s12, s21 := -v.s21, s22 := -v.s22
          u1 := v.u1.toDh, u2 := v.u2.toDh, p := v.p } =
      stokesBilin N u v - (l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh) := by
  rw [stokesResidual7_def, stokesRawL2Inner_def, stokesBilin_eq_expanded]
  simp only [l2Inner_neg_right', l2Inner_sub_left]
  ring

/-- Stokes weak right-hand side functional `(f₁, v₁)_h + (f₂, v₂)_h` (`main.tex:1083`). -/
noncomputable def stokesRhs (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) : ℝ :=
  l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh

theorem stokesRhs_def (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ v = l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh := by rfl

private lemma stokesRhs_eq_raw (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ v =
      stokesRawL2Inner N ⟨0, 0, 0, 0, f₁, f₂, 0⟩ v.toRaw := by
  rw [stokesRhs_def, stokesRawL2Inner_def]
  simp [StokesTilde.toRaw_def]

private lemma stokesRhs_sum_right {ι : Type*} (N : ℕ) (f₁ f₂ : Dh N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesRhs N f₁ f₂ (∑ j ∈ s, g j) = ∑ j ∈ s, stokesRhs N f₁ f₂ (g j) := by
  simp only [stokesRhs_eq_raw, map_sum, stokesRawL2Inner_sum_right]

private lemma stokesRhs_smul_right (N : ℕ) (f₁ f₂ : Dh N) (c : ℝ) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ (c • v) = c * stokesRhs N f₁ f₂ v := by
  simp only [stokesRhs_eq_raw, map_smul, stokesRawL2Inner_smul_right]

theorem stokesRhs_stokesKernelVec (N : ℕ) (f₁ f₂ : Dh N) :
    stokesRhs N f₁ f₂ (stokesKernelVec N) = 0 := by
  rw [stokesRhs_def, stokesKernelVec_u1, stokesKernelVec_u2, D0h.toDh_zero,
    l2Inner_zero_right', l2Inner_zero_right', add_zero]

/-! ### 2. Full 3×3 Block Stokes Robust Loss (`main.tex:1515–1542`) -/

/-- Discrete Stokes weak residual vector `RES(u)` tested against the Kronecker delta basis
`stokesTildeBasis N` of `StokesTilde N` (`main.tex:1524–1532`). -/
noncomputable def stokesResVec (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    StokesTildeIdx N → ℝ :=
  fun i ↦ stokesBilin N u (stokesTildeBasis N i) - stokesRhs N f₁ f₂ (stokesTildeBasis N i)

theorem stokesResVec_apply (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) (i : StokesTildeIdx N) :
    stokesResVec N f₁ f₂ u i =
      stokesBilin N u (stokesTildeBasis N i) - stokesRhs N f₁ f₂ (stokesTildeBasis N i) := by rfl

theorem stokesResVec_eq_stokesRawL2Inner_stokesResidual7 (N : ℕ) (f₁ f₂ : Dh N)
    (u : StokesTilde N) (i : StokesTildeIdx N) :
    let b := stokesTildeBasis N i
    stokesResVec N f₁ f₂ u i =
      stokesRawL2Inner N (stokesResidual7 N f₁ f₂ u)
        { s11 := -b.s11, s12 := -b.s12, s21 := -b.s21, s22 := -b.s22
          u1 := b.u1.toDh, u2 := b.u2.toDh, p := b.p } := by
  dsimp only
  rw [stokesResVec_apply, stokesRawL2Inner_stokesResidual7_eq, stokesRhs_def]

theorem stokesResVec_dotProduct_stokesCoords (N : ℕ) (f₁ f₂ : Dh N) (u v : StokesTilde N) :
    dotProduct (stokesResVec N f₁ f₂ u) (stokesCoords N v) =
      stokesBilin N u v - stokesRhs N f₁ f₂ v := by
  have hv : (∑ i : StokesTildeIdx N, stokesCoords N v i • stokesTildeBasis N i) = v :=
    sum_stokesCoords_smul_basis N v
  conv_rhs => rw [← hv]
  rw [stokesBilin_sum_right', stokesRhs_sum_right]
  simp only [dotProduct, stokesResVec_apply, stokesBilin_smul_right', stokesRhs_smul_right,
    Finset.sum_sub_distrib, sub_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

theorem stokesResVec_dotProduct_kernel (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    dotProduct (stokesResVec N f₁ f₂ u) (stokesCoords N (stokesKernelVec N)) = 0 := by
  rw [stokesResVec_dotProduct_stokesCoords N f₁ f₂ u, stokesBilin_stokesKernelVec_right,
    stokesRhs_stokesKernelVec, sub_zero]

/-- Basis coordinates of the Stokes Riesz residual representative in `Ũ`:
`r(u) = G⁻¹ RES(u)` (`main.tex:1516–1522`). -/
noncomputable def stokesResRepCoords (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) : StokesTildeIdx N → ℝ :=
  (stokesGraphGram N)⁻¹ *ᵥ stokesResVec N f₁ f₂ u

theorem stokesResRepCoords_def (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRepCoords N f₁ f₂ u = (stokesGraphGram N)⁻¹ *ᵥ stokesResVec N f₁ f₂ u := by rfl

/-- Riesz residual representative `r(u) ∈ Ũ` with respect to the discrete graph inner product
`(·, ·)_{graph}`. -/
noncomputable def stokesResRep (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) : StokesTilde N :=
  (stokesCoords N).symm (stokesResRepCoords N f₁ f₂ u)

theorem stokesResRep_def (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRep N f₁ f₂ u = (stokesCoords N).symm (stokesResRepCoords N f₁ f₂ u) := by rfl

theorem stokesCoords_stokesResRep (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesCoords N (stokesResRep N f₁ f₂ u) = stokesResRepCoords N f₁ f₂ u := by
  simp [stokesResRep]

/-- `G r(u) = RES(u)`. -/
theorem stokesGraphGram_mulVec_resRepCoords (N : ℕ) (hN : 1 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesGraphGram N *ᵥ stokesResRepCoords N f₁ f₂ u = stokesResVec N f₁ f₂ u := by
  rw [stokesResRepCoords_def, Matrix.mulVec_mulVec]
  have hunit : IsUnit (stokesGraphGram N) := (stokesGraphGram_posDef N hN).isUnit
  have hdet : IsUnit (stokesGraphGram N).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Riesz representation identity `(r(u), v)_{graph} = (A u, v)_h - (f, v)_h` for all
`v ∈ Ũ`. -/
theorem stokesGraphInner_stokesResRep_eq (N : ℕ) (hN : 1 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u v : StokesTilde N) :
    stokesGraphInner N (stokesResRep N f₁ f₂ u) v =
      stokesBilin N u v - stokesRhs N f₁ f₂ v := by
  rw [← stokesGraphInner_eq_dotProduct N (stokesResRep N f₁ f₂ u) v,
    stokesCoords_stokesResRep, stokesGraphGram_mulVec_resRepCoords N hN,
    dotProduct_comm, stokesResVec_dotProduct_stokesCoords]

/-- The Riesz residual representative `r(u)` automatically lies in
`V_G = (ker B)^⊥_G = stokesGraphOrthKer N` since `(A u, k₀)_h = 0` and `(f, k₀)_h = 0`. -/
theorem stokesResRep_mem_stokesGraphOrthKer (N : ℕ) (hN : 1 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRep N f₁ f₂ u ∈ stokesGraphOrthKer N := by
  rw [mem_stokesGraphOrthKer_iff, stokesGraphInner_stokesResRep_eq N hN,
    stokesBilin_stokesKernelVec_right, stokesRhs_stokesKernelVec, sub_zero]

/-- CRVPINN robust loss `LOSS(u) = ‖r(u)‖_{graph}^2` for the discrete Stokes problem on `Ũ`
(`main.tex:1515–1522`, eq. (81)). -/
noncomputable def stokesRobustLoss (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) : ℝ :=
  stokesGraphInner N (stokesResRep N f₁ f₂ u) (stokesResRep N f₁ f₂ u)

theorem stokesRobustLoss_def (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLoss N f₁ f₂ u =
      stokesGraphInner N (stokesResRep N f₁ f₂ u) (stokesResRep N f₁ f₂ u) := by rfl

theorem stokesRobustLoss_nonneg (N : ℕ) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) (u : StokesTilde N) :
    0 ≤ stokesRobustLoss N f₁ f₂ u := by
  rw [stokesRobustLoss_def]
  exact stokesGraphInner_self_nonneg' N _

/-- Gram-matrix formula `LOSS(u) = RES(u)^T G⁻¹ RES(u)` (`main.tex:1516–1521`, eq. (81)). -/
theorem stokesRobustLoss_eq_dotProduct_inv_gram (N : ℕ) (hN : 1 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLoss N f₁ f₂ u =
      dotProduct (stokesResVec N f₁ f₂ u)
        ((stokesGraphGram N)⁻¹ *ᵥ stokesResVec N f₁ f₂ u) := by
  rw [stokesRobustLoss_def,
    ← stokesGraphInner_eq_dotProduct N (stokesResRep N f₁ f₂ u) (stokesResRep N f₁ f₂ u),
    stokesCoords_stokesResRep, stokesGraphGram_mulVec_resRepCoords N hN,
    dotProduct_comm, stokesResRepCoords_def]

/-- Explicit 3×3 block matrix formula for `stokesRobustLoss` matching `main.tex:1516–1522`
(eq. (81)). -/
theorem stokesRobustLoss_eq_dotProduct_inv_fromBlocks3 (N : ℕ) (hN : 1 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLoss N f₁ f₂ u =
      dotProduct (stokesResVec N f₁ f₂ u)
        ((Matrix.fromBlocks3
          (stokesGSigma N) (stokesGSigmaVel N) (stokesGSigmaPress N)
          (stokesGSigmaVel N)ᵀ (stokesGVel N) 0
          (stokesGSigmaPress N)ᵀ 0 (stokesGPress N))⁻¹ *ᵥ stokesResVec N f₁ f₂ u) := by
  rw [stokesRobustLoss_eq_dotProduct_inv_gram N hN, stokesGraphGram_eq_fromBlocks3]

private lemma stokesBilin_eq_stokesRhs_of_mem_U (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    {uExact : StokesTilde N}
    (hsol : ∀ v ∈ stokesUSubmodule N, stokesBilin N uExact v = stokesRhs N f₁ f₂ v)
    (v : StokesTilde N) :
    stokesBilin N uExact v = stokesRhs N f₁ f₂ v := by
  conv_lhs => rw [stokes_eq_stokesUProj_add_smul_kernel N v]
  conv_rhs => rw [stokes_eq_stokesUProj_add_smul_kernel N v]
  rw [stokesBilin_add_right', stokesBilin_smul_right', stokesBilin_stokesKernelVec_right,
    mul_zero, add_zero, stokesRhs_eq_raw, map_add, map_smul, stokesRawL2Inner_add_right,
    stokesRawL2Inner_smul_right, ← stokesRhs_eq_raw, ← stokesRhs_eq_raw,
    stokesRhs_stokesKernelVec, mul_zero, add_zero]
  exact hsol (stokesUProj N v) (stokesUProj_mem_stokesUSubmodule N hN v)

/-- Two-sided Stokes robustness error bound (`main.tex:1538–1542`, eq. (83)): for any
`u, uExact ∈ U` with `(A uExact, v)_h = (f, v)_h` for all `v ∈ U`,
`1 · √LOSS(u) ≤ ‖u - uExact‖_U ≤ (1 / α_{V_G}) √LOSS(u)`,
where `α_{V_G} = stokesInfSupVG N hN = √λ₁`. -/
theorem stokes_robustness_estimate (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)]
    (f₁ f₂ : Dh N) {u uExact : StokesTilde N} (hu : u ∈ stokesUSubmodule N)
    (huExact : uExact ∈ stokesUSubmodule N)
    (hsol : ∀ v ∈ stokesUSubmodule N, stokesBilin N uExact v = stokesRhs N f₁ f₂ v) :
    Real.sqrt (stokesRobustLoss N f₁ f₂ u) ≤ stokesL2Norm N (u - uExact) ∧
      stokesL2Norm N (u - uExact) ≤
        (1 / stokesInfSupVG N hN) * Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
  have hN1 : 1 ≤ N := by omega
  have herr_U : u - uExact ∈ stokesUSubmodule N := (stokesUSubmodule N).sub_mem hu huExact
  have hsol_all := stokesBilin_eq_stokesRhs_of_mem_U N hN f₁ f₂ hsol
  have hres_id : ∀ v : StokesTilde N,
      stokesGraphInner N (stokesResRep N f₁ f₂ u) v = stokesBilin N (u - uExact) v := by
    intro v
    rw [stokesGraphInner_stokesResRep_eq N hN1, ← hsol_all v, stokesBilin_sub_left']
  have hloss_sq : Real.sqrt (stokesRobustLoss N f₁ f₂ u) ^ 2 = stokesRobustLoss N f₁ f₂ u :=
    Real.sq_sqrt (stokesRobustLoss_nonneg N f₁ f₂ u)
  have hr_gn : stokesGraphNorm N (stokesResRep N f₁ f₂ u) =
      Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
    rw [stokesGraphNorm_def, stokesRobustLoss_def]
  constructor
  · by_cases hr0 : Real.sqrt (stokesRobustLoss N f₁ f₂ u) = 0
    · rw [hr0, stokesL2Norm_def]
      exact Real.sqrt_nonneg _
    · have hr_pos : 0 < Real.sqrt (stokesRobustLoss N f₁ f₂ u) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hstep : stokesRobustLoss N f₁ f₂ u =
          stokesBilin N (u - uExact) (stokesResRep N f₁ f₂ u) := by
        rw [stokesRobustLoss_def]
        exact hres_id (stokesResRep N f₁ f₂ u)
      have hsq : Real.sqrt (stokesRobustLoss N f₁ f₂ u) ^ 2 ≤
          stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
        conv_lhs => rw [hloss_sq, hstep]
        calc
          stokesBilin N (u - uExact) (stokesResRep N f₁ f₂ u)
              ≤ |stokesBilin N (u - uExact) (stokesResRep N f₁ f₂ u)| := le_abs_self _
          _ ≤ 1 * stokesL2Norm N (u - uExact) *
                stokesGraphNorm N (stokesResRep N f₁ f₂ u) :=
              stokesBilin_bounded N (u - uExact) (stokesResRep N f₁ f₂ u)
          _ = stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
              rw [one_mul, hr_gn]
      nlinarith
  · obtain ⟨v, _, hv_ne, hinf⟩ := exists_vg_mul_le_stokesBilin_of_mem_U N hN herr_U
    have hv_gn_pos : 0 < stokesGraphNorm N v := stokesGraphNorm_pos_of_ne_zero'' N hN1 hv_ne
    have hα_pos : 0 < stokesInfSupVG N hN := stokesInfSupVG_pos N hN
    have hbilin_le : stokesBilin N (u - uExact) v ≤
        Real.sqrt (stokesRobustLoss N f₁ f₂ u) * stokesGraphNorm N v := by
      rw [← hres_id v]
      calc
        stokesGraphInner N (stokesResRep N f₁ f₂ u) v
            ≤ |stokesGraphInner N (stokesResRep N f₁ f₂ u) v| := le_abs_self _
        _ ≤ stokesGraphNorm N (stokesResRep N f₁ f₂ u) * stokesGraphNorm N v :=
            abs_stokesGraphInner_le' N _ v
        _ = Real.sqrt (stokesRobustLoss N f₁ f₂ u) * stokesGraphNorm N v := by
            rw [hr_gn]
    have hmul_le : stokesInfSupVG N hN * stokesL2Norm N (u - uExact) ≤
        Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
    linarith

/-- Spectral eigenvalue form of `stokes_robustness_estimate` using
`α_{V_G} = √(sInf (stokesGenEigSet N)) = √λ₁` (`main.tex:1473, 1538–1542`). -/
theorem stokes_robustness_estimate_genEig (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) {u uExact : StokesTilde N}
    (hu : u ∈ stokesUSubmodule N) (huExact : uExact ∈ stokesUSubmodule N)
    (hsol : ∀ v ∈ stokesUSubmodule N, stokesBilin N uExact v = stokesRhs N f₁ f₂ v) :
    Real.sqrt (stokesRobustLoss N f₁ f₂ u) ≤ stokesL2Norm N (u - uExact) ∧
      stokesL2Norm N (u - uExact) ≤
        (1 / Real.sqrt (sInf (stokesGenEigSet N))) * Real.sqrt (stokesRobustLoss N f₁ f₂ u) := by
  have hα : Real.sqrt (sInf (stokesGenEigSet N)) = stokesInfSupVG N hN := by
    rw [sInf_stokesGenEigSet_eq_sq N hN, Real.sqrt_sq (stokesInfSupVG_pos N hN).le]
  rw [hα]
  exact stokes_robustness_estimate N hN f₁ f₂ hu huExact hsol

/-! ### 3. Reduced `U`-Subspace Robust Loss and Comparison with Full `G` -/

/-- Discrete Stokes residual vector `RES_U(u)` tested against the reduced basis of
`U = stokesUSubmodule N`. -/
noncomputable def stokesResVecU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    StokesUIdx N hN → ℝ :=
  fun i ↦ stokesBilin N u (stokesUBasis N hN i).1 - stokesRhs N f₁ f₂ (stokesUBasis N hN i).1

theorem stokesResVecU_apply (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N)
    (i : StokesUIdx N hN) :
    stokesResVecU N hN f₁ f₂ u i =
      stokesBilin N u (stokesUBasis N hN i).1 -
        stokesRhs N f₁ f₂ (stokesUBasis N hN i).1 := by rfl

/-- Basis coordinates of the Stokes Riesz residual representative in `U`:
`r_U(u) = G_U⁻¹ RES_U(u)`. -/
noncomputable def stokesResRepCoordsU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    StokesUIdx N hN → ℝ :=
  (stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u

theorem stokesResRepCoordsU_def (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRepCoordsU N hN f₁ f₂ u =
      (stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u := by rfl

/-- Riesz residual representative `r_U(u) ∈ U` with respect to the discrete graph inner product
`(·, ·)_{graph}` restricted to `U = stokesUSubmodule N`. -/
noncomputable def stokesResRepU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesUSubmodule N :=
  (stokesUBasis N hN).repr.symm
    (Finsupp.equivFunOnFinite.symm (stokesResRepCoordsU N hN f₁ f₂ u))

theorem stokesResRepU_def (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRepU N hN f₁ f₂ u =
      (stokesUBasis N hN).repr.symm
        (Finsupp.equivFunOnFinite.symm (stokesResRepCoordsU N hN f₁ f₂ u)) := by rfl

theorem stokesUBasis_equivFun_stokesResRepU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    (stokesUBasis N hN).equivFun (stokesResRepU N hN f₁ f₂ u) =
      stokesResRepCoordsU N hN f₁ f₂ u := by
  ext i
  simp [stokesResRepU, Module.Basis.equivFun_apply]

/-- `G_U r_U(u) = RES_U(u)`. -/
theorem stokesGraphGramU_mulVec_resRepCoords (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    stokesGraphGramU N hN *ᵥ stokesResRepCoordsU N hN f₁ f₂ u = stokesResVecU N hN f₁ f₂ u := by
  rw [stokesResRepCoordsU_def, Matrix.mulVec_mulVec]
  have hunit : IsUnit (stokesGraphGramU N hN) := stokesGraphGramU_posDef N hN |>.isUnit
  have hdet : IsUnit (stokesGraphGramU N hN).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Riesz representation identity `(r_U(u), v)_{graph} = (A u, v)_h - (f, v)_h` for all
`v ∈ U`. -/
theorem stokesGraphInner_stokesResRepU_eq (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N)
    (v : stokesUSubmodule N) :
    stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v.1 =
      stokesBilin N u v.1 - stokesRhs N f₁ f₂ v.1 := by
  rw [← stokesGraphGramU_dotProduct N hN (stokesResRepU N hN f₁ f₂ u) v,
    stokesUBasis_equivFun_stokesResRepU, stokesGraphGramU_mulVec_resRepCoords]
  have hv_sum : (∑ i : StokesUIdx N hN,
      (stokesUBasis N hN).equivFun v i • (stokesUBasis N hN i).1) = v.1 := by
    have h := congrArg Subtype.val ((stokesUBasis N hN).sum_equivFun v)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  rw [← hv_sum, stokesBilin_sum_right', stokesRhs_sum_right]
  simp only [dotProduct, stokesResVecU_apply, stokesBilin_smul_right', stokesRhs_smul_right,
    Finset.sum_sub_distrib, mul_sub]

/-- Reduced `U`-subspace Stokes robust loss `LOSS_U(u) = ‖r_U(u)‖_{graph}^2`. -/
noncomputable def stokesRobustLossU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) : ℝ :=
  stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 (stokesResRepU N hN f₁ f₂ u).1

theorem stokesRobustLossU_def (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLossU N hN f₁ f₂ u =
      stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 (stokesResRepU N hN f₁ f₂ u).1 := by rfl

theorem stokesRobustLossU_nonneg (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    0 ≤ stokesRobustLossU N hN f₁ f₂ u := by
  rw [stokesRobustLossU_def]
  exact stokesGraphInner_self_nonneg' N _

/-- Reduced Gram-matrix formula `LOSS_U(u) = RES_U(u)^T G_U⁻¹ RES_U(u)`. -/
theorem stokesRobustLossU_eq_dotProduct_inv_gram (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    stokesRobustLossU N hN f₁ f₂ u =
      dotProduct (stokesResVecU N hN f₁ f₂ u)
        ((stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u) := by
  rw [stokesRobustLossU_def, ← stokesGraphGramU_dotProduct N hN (stokesResRepU N hN f₁ f₂ u)
    (stokesResRepU N hN f₁ f₂ u), stokesUBasis_equivFun_stokesResRepU,
    stokesGraphGramU_mulVec_resRepCoords, dotProduct_comm, stokesResRepCoordsU_def]

/-- Two-sided robustness estimate on `U × U` using `stokesRobustLossU` and `α_U = stokesInfSupU`. -/
theorem stokes_robustness_estimateU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    {u uExact : StokesTilde N} (hu : u ∈ stokesUSubmodule N) (huExact : uExact ∈ stokesUSubmodule N)
    (hsol : ∀ v ∈ stokesUSubmodule N, stokesBilin N uExact v = stokesRhs N f₁ f₂ v) :
    Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) ≤ stokesL2Norm N (u - uExact) ∧
      stokesL2Norm N (u - uExact) ≤
        (1 / stokesInfSupU N hN) * Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) := by
  have herr_U : u - uExact ∈ stokesUSubmodule N := (stokesUSubmodule N).sub_mem hu huExact
  have hres_id : ∀ v : stokesUSubmodule N,
      stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v.1 =
        stokesBilin N (u - uExact) v.1 := by
    intro v
    rw [stokesGraphInner_stokesResRepU_eq, ← hsol v.1 v.2, stokesBilin_sub_left']
  have hloss_sq : Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) ^ 2 =
      stokesRobustLossU N hN f₁ f₂ u :=
    Real.sq_sqrt (stokesRobustLossU_nonneg N hN f₁ f₂ u)
  have hr_gn : stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 =
      Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) := by
    rw [stokesGraphNorm_def, stokesRobustLossU_def]
  constructor
  · by_cases hr0 : Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) = 0
    · rw [hr0, stokesL2Norm_def]
      exact Real.sqrt_nonneg _
    · have hr_pos : 0 < Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hstep : stokesRobustLossU N hN f₁ f₂ u =
          stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1 := by
        rw [stokesRobustLossU_def]
        exact hres_id (stokesResRepU N hN f₁ f₂ u)
      have hsq : Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) ^ 2 ≤
          stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) := by
        conv_lhs => rw [hloss_sq, hstep]
        calc
          stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1
              ≤ |stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1| := le_abs_self _
          _ ≤ 1 * stokesL2Norm N (u - uExact) *
                stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 :=
              stokesBilin_bounded N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1
          _ = stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) := by
              rw [one_mul, hr_gn]
      nlinarith
  · obtain ⟨v, hv_U, hv_ne, hinf⟩ := exists_u_mul_le_stokesBilin_of_mem_U N hN herr_U
    have hv_gn_pos : 0 < stokesGraphNorm N v :=
      stokesGraphNorm_pos_of_ne_zero'' N (by omega) hv_ne
    have hα_pos : 0 < stokesInfSupU N hN := stokesInfSupU_pos N hN
    have hbilin_le : stokesBilin N (u - uExact) v ≤
        Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) * stokesGraphNorm N v := by
      have h1 := hres_id ⟨v, hv_U⟩
      dsimp only at h1
      rw [← h1]
      calc
        stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v
            ≤ |stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v| := le_abs_self _
        _ ≤ stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 * stokesGraphNorm N v :=
            abs_stokesGraphInner_le' N _ v
        _ = Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) * stokesGraphNorm N v := by
            rw [hr_gn]
    have hmul_le : stokesInfSupU N hN * stokesL2Norm N (u - uExact) ≤
        Real.sqrt (stokesRobustLossU N hN f₁ f₂ u) := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
    linarith

/-- Inequality `LOSS_U(u) ≤ LOSS(u)` comparing the `U`-restricted and full-`Ũ` quadratic
forms. -/
theorem stokesRobustLossU_le_stokesRobustLoss (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLossU N hN f₁ f₂ u ≤ stokesRobustLoss N f₁ f₂ u := by
  have hN1 : 1 ≤ N := by omega
  let rU := stokesResRepU N hN f₁ f₂ u
  let r := stokesResRep N f₁ f₂ u
  have heq : stokesRobustLossU N hN f₁ f₂ u = stokesGraphInner N r rU.1 := by
    rw [stokesRobustLossU_def, stokesGraphInner_stokesResRepU_eq,
      ← stokesGraphInner_stokesResRep_eq N hN1 f₁ f₂ u rU.1]
  by_cases h0 : stokesRobustLossU N hN f₁ f₂ u = 0
  · rw [h0]
    exact stokesRobustLoss_nonneg N f₁ f₂ u
  · have hpos : 0 < stokesRobustLossU N hN f₁ f₂ u :=
      lt_of_le_of_ne (stokesRobustLossU_nonneg N hN f₁ f₂ u) (Ne.symm h0)
    have hgnU_pos : 0 < stokesGraphNorm N rU.1 := by
      rw [stokesGraphNorm_def, ← stokesRobustLossU_def]
      exact Real.sqrt_pos.mpr hpos
    have hle : stokesGraphNorm N rU.1 ^ 2 ≤ stokesGraphNorm N r * stokesGraphNorm N rU.1 := by
      conv_lhs =>
        rw [stokesGraphNorm_def, Real.sq_sqrt (stokesGraphInner_self_nonneg' N _),
          ← stokesRobustLossU_def, heq]
      exact le_trans (le_abs_self _) (abs_stokesGraphInner_le' N r rU.1)
    have hgn_le : stokesGraphNorm N rU.1 ≤ stokesGraphNorm N r := by nlinarith
    have hsq : stokesGraphInner N rU.1 rU.1 ≤ stokesGraphInner N r r := by
      have h1 := mul_self_le_mul_self
        (by rw [stokesGraphNorm_def]; exact Real.sqrt_nonneg _) hgn_le
      simpa only [stokesGraphNorm_def, Real.mul_self_sqrt (stokesGraphInner_self_nonneg' N _)]
        using h1
    exact hsq

/-- For every `N ≥ 2`, `LOSS_U(u)` and `LOSS(u)` are genuinely distinct quadratic forms: there
exists `u ∈ U` with `LOSS_U(u) < LOSS(u)` (for `f = 0`), reflecting `U ≠ V_G`. -/
theorem exists_stokesRobustLossU_lt_stokesRobustLoss (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] :
    ∃ u ∈ stokesUSubmodule N,
      stokesRobustLossU N hN 0 0 u < stokesRobustLoss N 0 0 u := by
  have hN1 : 1 ≤ N := by omega
  have hnotle : ¬ (stokesGraphOrthKer N ≤ stokesUSubmodule N) := by
    intro hle
    have hfr : Module.finrank ℝ (stokesGraphOrthKer N) =
        Module.finrank ℝ (stokesUSubmodule N) := by
      rw [finrank_stokesGraphOrthKer N hN, card_stokesUIdx N hN, finrank_stokesTilde N,
        finrank_stokesUSubmodule N hN]
    exact stokesUSubmodule_ne_stokesGraphOrthKer N hN
      (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  obtain ⟨r₀, hr₀_VG, hr₀_notU⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  let y : StokesUIdx N hN → ℝ := fun i ↦ stokesGraphInner N r₀ (stokesVGBasis N hN i).1
  obtain ⟨x, hx⟩ :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mp (stokesBilinUVG_hasFullRowRank N hN) y
  let uSub : stokesUSubmodule N := (stokesUBasis N hN).equivFun.symm x
  have hux : (stokesUBasis N hN).equivFun uSub = x :=
    (stokesUBasis N hN).equivFun.apply_symm_apply x
  have hbilin_VG : ∀ v : stokesGraphOrthKer N,
      stokesBilin N uSub.1 v.1 = stokesGraphInner N r₀ v.1 := fun v ↦ by
    rw [← stokesBilinUVG_dotProduct N hN uSub v, hux, hx]
    have hv_sum : (∑ i : StokesUIdx N hN,
        (stokesVGBasis N hN).equivFun v i • (stokesVGBasis N hN i).1) = v.1 := by
      have h := congrArg Subtype.val ((stokesVGBasis N hN).sum_equivFun v)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    conv_rhs => rw [← hv_sum, stokesGraphInner_sum_right]
    simp only [dotProduct, y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stokesGraphInner_smul_right', stokesGraphInner_comm N r₀]
  have hbilin_all : ∀ v : StokesTilde N,
      stokesBilin N uSub.1 v = stokesGraphInner N r₀ v := fun v ↦ by
    let vVG : stokesGraphOrthKer N :=
      ⟨stokesVGProj N v, stokesVGProj_mem_stokesGraphOrthKer N hN v⟩
    conv_lhs => rw [stokes_eq_stokesVGProj_add_smul_kernel N v]
    conv_rhs => rw [stokes_eq_stokesVGProj_add_smul_kernel N v]
    rw [stokesBilin_add_right', stokesBilin_smul_right', stokesBilin_stokesKernelVec_right,
      mul_zero, add_zero, stokesGraphInner_add_right', stokesGraphInner_smul_right',
      (mem_stokesGraphOrthKer_iff N).mp hr₀_VG, mul_zero, add_zero]
    exact hbilin_VG vVG
  have hr_eq : stokesResRep N 0 0 uSub.1 = r₀ := by
    by_contra hne
    have hdiff_ne : stokesResRep N 0 0 uSub.1 - r₀ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := stokesGraphNorm_pos_of_ne_zero'' N hN1 hdiff_ne
    have h0 : stokesGraphInner N (stokesResRep N 0 0 uSub.1 - r₀)
        (stokesResRep N 0 0 uSub.1 - r₀) = 0 := by
      have hsub : ∀ v : StokesTilde N,
          stokesGraphInner N (stokesResRep N 0 0 uSub.1 - r₀) v = 0 := fun v ↦ by
        rw [stokesGraphInner_sub_left', stokesGraphInner_stokesResRep_eq N hN1,
          stokesRhs_def, l2Inner_zero_left, l2Inner_zero_left, add_zero, sub_zero,
          hbilin_all v, sub_self]
      exact hsub _
    rw [stokesGraphNorm_def, h0, Real.sqrt_zero] at hpos
    exact lt_irrefl 0 hpos
  let rU := stokesResRepU N hN 0 0 uSub.1
  have hdiff_ne : r₀ - rU.1 ≠ 0 := by
    intro h0
    apply hr₀_notU
    have heq : r₀ = rU.1 := sub_eq_zero.mp h0
    rw [heq]
    exact rU.2
  have hdiff_pos : 0 < stokesGraphInner N (r₀ - rU.1) (r₀ - rU.1) := by
    have hpos := stokesGraphNorm_pos_of_ne_zero'' N hN1 hdiff_ne
    rw [stokesGraphNorm_def, Real.sqrt_pos] at hpos
    exact hpos
  have horth : stokesGraphInner N (r₀ - rU.1) rU.1 = 0 := by
    rw [stokesGraphInner_sub_left', ← hbilin_all rU.1,
      stokesGraphInner_stokesResRepU_eq N hN 0 0 uSub.1 rU]
    simp [stokesRhs_def, l2Inner_zero_left]
  have hpyth : stokesGraphInner N r₀ r₀ =
      stokesGraphInner N rU.1 rU.1 + stokesGraphInner N (r₀ - rU.1) (r₀ - rU.1) := by
    have hsplit : r₀ = rU.1 + (r₀ - rU.1) := (add_sub_cancel rU.1 r₀).symm
    conv_lhs => rw [hsplit]
    rw [stokesGraphInner_add_left', stokesGraphInner_add_right', stokesGraphInner_add_right',
      stokesGraphInner_comm N rU.1 (r₀ - rU.1), horth]
    ring
  refine ⟨uSub.1, uSub.2, ?_⟩
  rw [stokesRobustLossU_def, stokesRobustLoss_def, hr_eq, hpyth]
  linarith

end

end Papers.arxiv_2401_02300
