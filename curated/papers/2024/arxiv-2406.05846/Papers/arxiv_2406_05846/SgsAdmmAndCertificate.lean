module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling
   Liang, Heng Yang, "Fast and Certifiable Trajectory Optimization", arXiv:2406.05846,
   https://arxiv.org/abs/2406.05846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05846.MultiBlockSDP
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# sGS-ADMM Algorithm, GPU Solver Linear Algebra, and Refined Suboptimality Certificate

This module formalizes Sections 2.3 and 3 of Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling Liang,
and Heng Yang, *Fast and Certifiable Trajectory Optimization* (`arXiv:2406.05846`):

1. **Algorithm 1 (`alg:strom:sgsadmm:sgsadmm`, `sections/alg-sgsadmm.tex:4-46`,
   `sections/sgs-admm.tex:9-34`)**: explicit four-step sGS-ADMM update (`sgsAdmmStepYHalf`,
   `sgsAdmmStepS`, `sgsAdmmStepY`, `sgsAdmmStepX`, `sgsAdmmAlgoStep`, `sgsAdmmAlgoIter`),
   PSD cone membership of `S^{k+1}`, exact equivalence between fixed points of Algorithm 1 and
   primal–dual KKT optimal triples, global convergence of the Algorithm 1 iterates
   `sgsAdmmAlgoIter` for all `σ > 0` and `τ ∈ (0, 2)`, and KKT residuals
   (`eq:strom:sgsadmm:kkt-residual`).
2. **Section 3 Linear Algebra (`sections/gpu-solver.tex:28-53`)**: strict positive definiteness and
   bijectivity of the regularized Gram operator `ε • I + 𝒜 ∘ 𝒜^*` (`eq:strom:gpu:cholesky`) and
   permutation-conjugate `LDLᵀ` solve identity (`gpu-solver.tex:37-38`).
3. **Refined Certificate of Suboptimality (`eq:inexact-lower-bound`,
   `eq:strom:sgsadmm:valid-lowerbound`, `eq:strom:sgsadmm:suboptimality-gap`,
   `sections/sgs-admm.tex:36-79`)**: minimum eigenvalue lower bound `symmMinEigenvalue`,
   trace-bounded inner-product bound, valid inexact dual lower bound `inexactLowerBound` for any
   dual iterate `y` (even without dual feasibility), valid lower bound for `P.optVal`, and
   nonnegativity and optimality guarantee of `refinedSuboptGap`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_05846

open Filter Matrix Optimization Topology
open scoped Matrix BigOperators RealInnerProductSpace

/-! ### 1. Algorithm 1 (sGS-ADMM), Fixed Points, Convergence, and KKT Residuals -/

section SgsAdmmAlgorithm

variable {Block : Type*} [Fintype Block] {dim : Block → Type*} [∀ β, Fintype (dim β)]
  {m : Type*} [Fintype m]

/-- Step 1 of Algorithm 1 (`eq:strom:sgsadmm:solve-y1`):
`y^{k+1/2} = (𝒜 𝒜^*)⁻¹ (σ⁻¹ b - 𝒜 (σ⁻¹ X^k + S^k - C))`. -/
noncomputable def sgsAdmmStepYHalf (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (σ : ℝ) (X Z : BlockSymmSpace dim) : EuclideanSpace ℝ m :=
  gramInv (σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • X + Z - S.cost))

/-- Definitional unfolding of `sgsAdmmStepYHalf`. -/
theorem sgsAdmmStepYHalf_def (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (σ : ℝ) (X Z : BlockSymmSpace dim) :
    sgsAdmmStepYHalf S gramInv σ X Z =
      gramInv (σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • X + Z - S.cost)) := by
  rfl

/-- Step 2 of Algorithm 1 (`eq:strom:sgsadmm:solve-S`):
`X_b^{k+1} = X^k + σ (𝒜^* y^{k+1/2} - C)`, `S^{k+1} = σ⁻¹ (Π_{Ω_+}(X_b^{k+1}) - X_b^{k+1})`. -/
noncomputable def sgsAdmmStepS (S : MultiBlockSDP dim m) (σ : ℝ)
    (X : BlockSymmSpace dim) (yHalf : EuclideanSpace ℝ m) : BlockSymmSpace dim :=
  let Xb := X + σ • (S.linMap.adjoint yHalf - S.cost)
  σ⁻¹ • (blockPsdProj dim Xb - Xb)

/-- Definitional unfolding of `sgsAdmmStepS`. -/
theorem sgsAdmmStepS_def (S : MultiBlockSDP dim m) (σ : ℝ)
    (X : BlockSymmSpace dim) (yHalf : EuclideanSpace ℝ m) :
    sgsAdmmStepS S σ X yHalf =
      let Xb := X + σ • (S.linMap.adjoint yHalf - S.cost)
      σ⁻¹ • (blockPsdProj dim Xb - Xb) := by
  rfl

/-- Step 3 of Algorithm 1 (`eq:strom:sgsadmm:solve-y2`):
`y^{k+1} = (𝒜 𝒜^*)⁻¹ (σ⁻¹ b - 𝒜 (σ⁻¹ X^k + S^{k+1} - C))`. -/
noncomputable def sgsAdmmStepY (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (σ : ℝ) (X ZNext : BlockSymmSpace dim) : EuclideanSpace ℝ m :=
  gramInv (σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • X + ZNext - S.cost))

/-- Definitional unfolding of `sgsAdmmStepY`. -/
theorem sgsAdmmStepY_def (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (σ : ℝ) (X ZNext : BlockSymmSpace dim) :
    sgsAdmmStepY S gramInv σ X ZNext =
      gramInv (σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • X + ZNext - S.cost)) := by
  rfl

/-- Step 4 of Algorithm 1 (`eq:strom:sgsadmm:solve-X`):
`X^{k+1} = X^k + τ σ (S^{k+1} + 𝒜^* y^{k+1} - C)`. -/
noncomputable def sgsAdmmStepX (S : MultiBlockSDP dim m) (σ τ : ℝ)
    (X ZNext : BlockSymmSpace dim) (yNext : EuclideanSpace ℝ m) : BlockSymmSpace dim :=
  X + (τ * σ) • (ZNext + S.linMap.adjoint yNext - S.cost)

/-- Definitional unfolding of `sgsAdmmStepX`. -/
theorem sgsAdmmStepX_def (S : MultiBlockSDP dim m) (σ τ : ℝ)
    (X ZNext : BlockSymmSpace dim) (yNext : EuclideanSpace ℝ m) :
    sgsAdmmStepX S σ τ X ZNext yNext =
      X + (τ * σ) • (ZNext + S.linMap.adjoint yNext - S.cost) := by
  rfl

/-- One complete iteration of Algorithm 1 (`alg:strom:sgsadmm:sgsadmm`) on `(X, y, Z)`. -/
noncomputable def sgsAdmmAlgoStep (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (σ τ : ℝ)
    (st : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) :
    BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim :=
  let yHalf := sgsAdmmStepYHalf S gramInv σ st.1 st.2.2
  let ZNext := sgsAdmmStepS S σ st.1 yHalf
  let yNext := sgsAdmmStepY S gramInv σ st.1 ZNext
  let XNext := sgsAdmmStepX S σ τ st.1 ZNext yNext
  (XNext, yNext, ZNext)

/-- Definitional unfolding of `sgsAdmmAlgoStep`. -/
theorem sgsAdmmAlgoStep_def (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (σ τ : ℝ)
    (st : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) :
    sgsAdmmAlgoStep S gramInv σ τ st =
      let yHalf := sgsAdmmStepYHalf S gramInv σ st.1 st.2.2
      let ZNext := sgsAdmmStepS S σ st.1 yHalf
      let yNext := sgsAdmmStepY S gramInv σ st.1 ZNext
      let XNext := sgsAdmmStepX S σ τ st.1 ZNext yNext
      (XNext, yNext, ZNext) := by
  rfl

/-- Sequence of iterates generated by Algorithm 1 (`alg:strom:sgsadmm:sgsadmm`). -/
noncomputable def sgsAdmmAlgoIter (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (σ τ : ℝ)
    (st₀ : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) (k : ℕ) :
    BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim :=
  (sgsAdmmAlgoStep S gramInv σ τ)^[k] st₀

/-- Definitional unfolding of `sgsAdmmAlgoIter`. -/
theorem sgsAdmmAlgoIter_def (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (σ τ : ℝ)
    (st₀ : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) (k : ℕ) :
    sgsAdmmAlgoIter S gramInv σ τ st₀ k = (sgsAdmmAlgoStep S gramInv σ τ)^[k] st₀ := by
  rfl

omit [Fintype Block] in
private lemma smul_mem_blockPsdCone {c : ℝ} (hc : 0 ≤ c) {X : BlockSymmSpace dim}
    (hX : X ∈ blockPsdCone dim) : c • X ∈ blockPsdCone dim := by
  rw [mem_blockPsdCone_iff] at hX ⊢
  intro β
  rw [PiLp.smul_apply, ProperCone.mem_psdCone_iff, map_smul]
  exact (ProperCone.mem_psdCone_iff.1 (hX β)).smul hc

/-- Step 2 of Algorithm 1 always produces a dual slack `S^{k+1} ∈ Ω_+` when `σ > 0`. -/
theorem sgsAdmmStepS_mem_blockPsdCone (S : MultiBlockSDP dim m) {σ : ℝ} (hσ : 0 < σ)
    (X : BlockSymmSpace dim) (yHalf : EuclideanSpace ℝ m) :
    sgsAdmmStepS S σ X yHalf ∈ blockPsdCone dim := by
  rw [sgsAdmmStepS_def]
  exact smul_mem_blockPsdCone (inv_nonneg.2 hσ.le) (blockPsdProj_sub_mem _)

/-- Fixed points of Algorithm 1 (`sgsAdmmAlgoStep`) coincide exactly with primal–dual KKT
optimal triples `(X, y, Z)` satisfying primal feasibility, dual feasibility, and zero
complementarity gap (`sections/alg-sgsadmm.tex:4-46`). -/
theorem sgsAdmmAlgoStep_fixedPoint_iff_kkt (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _)
    (hInvL : gramInv.comp (S.linMap.comp S.linMap.adjoint) = ContinuousLinearMap.id ℝ _)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (X Z : BlockSymmSpace dim) (y : EuclideanSpace ℝ m) :
    sgsAdmmAlgoStep S gramInv σ τ (X, y, Z) = (X, y, Z) ↔
      S.IsPrimalFeasible X ∧ S.IsDualFeasible y Z ∧ ⟪X, Z⟫ = 0 := by
  have hInvR_apply : ∀ v, S.linMap (S.linMap.adjoint (gramInv v)) = v := fun v ↦
    congr_arg (fun f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ f v) hInvR
  have hInvL_apply : ∀ u, gramInv (S.linMap (S.linMap.adjoint u)) = u := fun u ↦
    congr_arg (fun f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ f u) hInvL
  constructor
  · intro hfix
    rw [sgsAdmmAlgoStep_def] at hfix
    dsimp only at hfix
    have hXfix : sgsAdmmStepX S σ τ X (sgsAdmmStepS S σ X (sgsAdmmStepYHalf S gramInv σ X Z))
        (sgsAdmmStepY S gramInv σ X (sgsAdmmStepS S σ X (sgsAdmmStepYHalf S gramInv σ X Z))) = X :=
      congr_arg Prod.fst hfix
    have hyfix : sgsAdmmStepY S gramInv σ X
        (sgsAdmmStepS S σ X (sgsAdmmStepYHalf S gramInv σ X Z)) = y :=
      congr_arg (fun t ↦ t.2.1) hfix
    have hZfix : sgsAdmmStepS S σ X (sgsAdmmStepYHalf S gramInv σ X Z) = Z :=
      congr_arg (fun t ↦ t.2.2) hfix
    rw [hZfix] at hyfix
    rw [hZfix, hyfix] at hXfix
    have hDualEq : S.linMap.adjoint y + Z = S.cost := by
      rw [sgsAdmmStepX_def, add_eq_left] at hXfix
      have h0 : Z + S.linMap.adjoint y - S.cost = 0 :=
        (smul_eq_zero.1 hXfix).resolve_left (mul_ne_zero hτ.ne' hσ.ne')
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    have hZmem : Z ∈ blockPsdCone dim := by
      rw [← hZfix]
      exact sgsAdmmStepS_mem_blockPsdCone S hσ X _
    have hPrimalEq : S.linMap X = S.rhs := by
      have hA := congr_arg (fun u ↦ S.linMap (S.linMap.adjoint u)) hyfix
      rw [sgsAdmmStepY_def, hInvR_apply] at hA
      have hZsub : Z - S.cost = -S.linMap.adjoint y :=
        sub_eq_of_eq_add' (by rw [← hDualEq]; abel)
      have hmap : S.linMap (σ⁻¹ • X + Z - S.cost) =
          σ⁻¹ • S.linMap X - S.linMap (S.linMap.adjoint y) := by
        rw [add_sub_assoc, map_add, map_smul, hZsub, map_neg, sub_eq_add_neg]
      rw [hmap] at hA
      have hsmul : σ⁻¹ • S.linMap X = σ⁻¹ • S.rhs := by
        have h2 : (σ⁻¹ • S.rhs - σ⁻¹ • S.linMap X) + S.linMap (S.linMap.adjoint y) =
            S.linMap (S.linMap.adjoint y) := by
          calc (σ⁻¹ • S.rhs - σ⁻¹ • S.linMap X) + S.linMap (S.linMap.adjoint y)
              = σ⁻¹ • S.rhs - (σ⁻¹ • S.linMap X - S.linMap (S.linMap.adjoint y)) := by abel
            _ = S.linMap (S.linMap.adjoint y) := hA
        exact (sub_eq_zero.1 (add_eq_right.1 h2)).symm
      exact smul_right_injective _ (inv_ne_zero hσ.ne') hsmul
    have hyHalf : sgsAdmmStepYHalf S gramInv σ X Z = y := hyfix
    rw [hyHalf, sgsAdmmStepS_def] at hZfix
    set Xb := X + σ • (S.linMap.adjoint y - S.cost)
    have hXb : Xb = X - σ • Z := by
      have hsub : S.linMap.adjoint y - S.cost = -Z :=
        sub_eq_of_eq_add' (by rw [← hDualEq]; abel)
      change X + σ • (S.linMap.adjoint y - S.cost) = X - σ • Z
      rw [hsub, smul_neg, sub_eq_add_neg]
    have hProj : blockPsdProj dim Xb = X := by
      have hmul : blockPsdProj dim Xb - Xb = σ • Z := by
        have h1 := congr_arg (fun u : BlockSymmSpace dim ↦ σ • u) hZfix
        dsimp only at h1
        rwa [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul] at h1
      calc blockPsdProj dim Xb = σ • Z + Xb := eq_add_of_sub_eq hmul
        _ = σ • Z + (X - σ • Z) := by rw [hXb]
        _ = X := by abel
    have hXmem : X ∈ blockPsdCone dim := by
      rw [← hProj]
      exact blockPsdProj_mem Xb
    have hGap : ⟪X, Z⟫ = 0 := by
      rw [← hProj, ← hZfix]
      dsimp only
      rw [inner_smul_right, inner_blockPsdProj_sub Xb, mul_zero]
    exact ⟨MultiBlockSDP.isPrimalFeasible_iff.2 ⟨hPrimalEq, hXmem⟩,
      MultiBlockSDP.isDualFeasible_iff.2 ⟨hDualEq, hZmem⟩, hGap⟩
  · rintro ⟨hP, hD, hGap⟩
    have hP' := MultiBlockSDP.isPrimalFeasible_iff.1 hP
    have hD' := MultiBlockSDP.isDualFeasible_iff.1 hD
    have hyHalf : sgsAdmmStepYHalf S gramInv σ X Z = y := by
      rw [sgsAdmmStepYHalf_def]
      have hZsub : Z - S.cost = -S.linMap.adjoint y :=
        sub_eq_of_eq_add' (by rw [← hD'.1]; abel)
      have hrhs : σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • X + Z - S.cost) =
          S.linMap (S.linMap.adjoint y) := by
        rw [add_sub_assoc, map_add, map_smul, hZsub, map_neg, hP'.1]
        abel
      rw [hrhs, hInvL_apply]
    have hZNext : sgsAdmmStepS S σ X y = Z := by
      rw [sgsAdmmStepS_def]
      set Xb := X + σ • (S.linMap.adjoint y - S.cost)
      have hXb : Xb = X - σ • Z := by
        have hsub : S.linMap.adjoint y - S.cost = -Z :=
          sub_eq_of_eq_add' (by rw [← hD'.1]; abel)
        change X + σ • (S.linMap.adjoint y - S.cost) = X - σ • Z
        rw [hsub, smul_neg, sub_eq_add_neg]
      have hProj : blockPsdProj dim Xb = X := by
        rw [blockPsdProj_eq_properCone_proj]
        symm
        rw [ProperCone.eq_proj_iff]
        refine ⟨hP'.2, ?_, ?_⟩
        · have hsub : Xb - X = -(σ • Z) := by rw [hXb]; abel
          rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm X Z,
            hGap, mul_zero, neg_zero]
        · rw [ProperCone.mem_polar_iff_neg_mem_innerDual, isSelfDual_blockPsdCone.innerDual_eq]
          have hsub : -(Xb - X) = σ • Z := by rw [hXb]; abel
          rw [hsub]
          exact smul_mem_blockPsdCone hσ.le hD'.2
      change σ⁻¹ • (blockPsdProj dim Xb - Xb) = Z
      rw [hProj, hXb]
      have hsub : X - (X - σ • Z) = σ • Z := by abel
      rw [hsub, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    have hyNext : sgsAdmmStepY S gramInv σ X Z = y := hyHalf
    have hXNext : sgsAdmmStepX S σ τ X Z y = X := by
      rw [sgsAdmmStepX_def]
      have h0 : Z + S.linMap.adjoint y - S.cost = 0 := by
        rw [add_comm Z, hD'.1, sub_self]
      rw [h0, smul_zero, add_zero]
    rw [sgsAdmmAlgoStep_def]
    dsimp only
    rw [hyHalf, hZNext, hyNext, hXNext]

/-! #### 1.1 Global Convergence of Algorithm 1 (`sgsAdmmAlgoIter`) on the Dual Multi-Block SDP -/

private noncomputable def gramProj (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) :
    BlockSymmSpace dim →L[ℝ] BlockSymmSpace dim :=
  S.linMap.adjoint.comp (gramInv.comp S.linMap)

private lemma gramInv_adjoint_eq (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _) :
    gramInv.adjoint = gramInv := by
  have hG : (S.linMap.comp S.linMap.adjoint).adjoint = S.linMap.comp S.linMap.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h1 : gramInv.adjoint.comp (S.linMap.comp S.linMap.adjoint) =
      ContinuousLinearMap.id ℝ _ := by
    have h := congr_arg ContinuousLinearMap.adjoint hInvR
    rwa [ContinuousLinearMap.adjoint_comp, hG, ContinuousLinearMap.adjoint_id] at h
  calc gramInv.adjoint
      = gramInv.adjoint.comp (ContinuousLinearMap.id ℝ _) := by rw [ContinuousLinearMap.comp_id]
    _ = gramInv.adjoint.comp ((S.linMap.comp S.linMap.adjoint).comp gramInv) := by rw [hInvR]
    _ = (gramInv.adjoint.comp (S.linMap.comp S.linMap.adjoint)).comp gramInv := by
          rw [← ContinuousLinearMap.comp_assoc]
    _ = (ContinuousLinearMap.id ℝ _).comp gramInv := by rw [h1]
    _ = gramInv := ContinuousLinearMap.id_comp _

private lemma gramProj_adjoint (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _) :
    (gramProj S gramInv).adjoint = gramProj S gramInv := by
  dsimp only [gramProj]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, gramInv_adjoint_eq S gramInv hInvR,
    ContinuousLinearMap.comp_assoc]

private lemma gramProj_idemp (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvL : gramInv.comp (S.linMap.comp S.linMap.adjoint) = ContinuousLinearMap.id ℝ _)
    (Z : BlockSymmSpace dim) :
    gramProj S gramInv (gramProj S gramInv Z) = gramProj S gramInv Z := by
  have hL : ∀ u, gramInv (S.linMap (S.linMap.adjoint u)) = u := fun u ↦
    congr_arg (fun f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ f u) hInvL
  simp only [gramProj, ContinuousLinearMap.comp_apply, hL]

private lemma gramProj_inner_orth (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _)
    (hInvL : gramInv.comp (S.linMap.comp S.linMap.adjoint) = ContinuousLinearMap.id ℝ _)
    (u v : BlockSymmSpace dim) :
    ⟪gramProj S gramInv u, v - gramProj S gramInv v⟫ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, gramProj_adjoint S gramInv hInvR,
    map_sub, gramProj_idemp S gramInv hInvL, sub_self, inner_zero_right]

private lemma linMap_gramProj (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _)
    (Z : BlockSymmSpace dim) :
    S.linMap (gramProj S gramInv Z) = S.linMap Z := by
  have hR : ∀ v, S.linMap (S.linMap.adjoint (gramInv v)) = v := fun v ↦
    congr_arg (fun f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ f v) hInvR
  simpa only [gramProj, ContinuousLinearMap.comp_apply] using hR (S.linMap Z)

private lemma sgsAdmmAlgoStep_lyapunov (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _)
    (hInvL : gramInv.comp (S.linMap.comp S.linMap.adjoint) = ContinuousLinearMap.id ℝ _)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ₀ : 0 < τ)
    {XStar ZStar : BlockSymmSpace dim} {yStar : EuclideanSpace ℝ m}
    (hPStar : S.IsPrimalFeasible XStar) (hDStar : S.IsDualFeasible yStar ZStar)
    (hGapStar : ⟪XStar, ZStar⟫ = 0)
    (st : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) :
    let P := gramProj S gramInv
    let st' := sgsAdmmAlgoStep S gramInv σ τ st
    let p := P (st.1 - XStar)
    let x := (st.1 - XStar) - p
    let s := P (st.2.2 - ZStar)
    let p' := P (st'.1 - XStar)
    let x' := (st'.1 - XStar) - p'
    let s' := P (st'.2.2 - ZStar)
    let q' := (st'.2.2 - ZStar) - s'
    let yHalf := sgsAdmmStepYHalf S gramInv σ st.1 st.2.2
    let U := blockPsdProj dim (st.1 + σ • (S.linMap.adjoint yHalf - S.cost))
    p' = (1 - τ) • p ∧
      st'.2.1 - yStar = gramInv (S.linMap (-(σ⁻¹ • p) - s')) ∧
      U - st'.1 = -p' + (σ * (1 - τ)) • q' + σ • (s' - s) ∧
      ((1 / (τ * σ)) * ‖x'‖ ^ 2 + σ * ‖s'‖ ^ 2) +
          σ * (2 - τ) * ‖q'‖ ^ 2 + σ * ‖s' - s‖ ^ 2 ≤
        (1 / (τ * σ)) * ‖x‖ ^ 2 + σ * ‖s‖ ^ 2 ∧
      ⟪U, st'.2.2⟫ = 0 ∧ U ∈ blockPsdCone dim ∧ st'.2.2 ∈ blockPsdCone dim := by
  intro P st' p x s p' x' s' q' yHalf U
  have hP' := MultiBlockSDP.isPrimalFeasible_iff.1 hPStar
  have hD' := MultiBlockSDP.isDualFeasible_iff.1 hDStar
  have hL : ∀ u, gramInv (S.linMap (S.linMap.adjoint u)) = u := fun u ↦
    congr_arg (fun f : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ f u) hInvL
  have hP_idemp : ∀ Z, P (P Z) = P Z := gramProj_idemp S gramInv hInvL
  have hP_orth : ∀ u v, ⟪P u, v - P v⟫ = 0 := gramProj_inner_orth S gramInv hInvR hInvL
  have hA_P : ∀ Z, S.linMap (P Z) = S.linMap Z := linMap_gramProj S gramInv hInvR
  have hy_sub : ∀ Z : BlockSymmSpace dim,
      gramInv (σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • st.1 + Z - S.cost)) - yStar =
        gramInv (S.linMap (-(σ⁻¹ • p) - P (Z - ZStar))) := by
    intro Z
    have hrhs : σ⁻¹ • S.rhs - S.linMap (σ⁻¹ • st.1 + Z - S.cost) =
        S.linMap (S.linMap.adjoint yStar) + S.linMap (-(σ⁻¹ • p) - P (Z - ZStar)) := by
      have hdecomp : σ⁻¹ • st.1 + Z - S.cost =
          σ⁻¹ • (st.1 - XStar) + (Z - ZStar) + σ⁻¹ • XStar - S.linMap.adjoint yStar := by
        rw [← hD'.1, smul_sub]; abel
      simp only [hdecomp, map_sub, map_add, map_neg, map_smul, hP'.1, hA_P, p]
      abel
    rw [hrhs, map_add, hL]
    abel
  have hyHalf_adj : S.linMap.adjoint (yHalf - yStar) = -(σ⁻¹ • p) - s := by
    have h1 : yHalf - yStar = gramInv (S.linMap (-(σ⁻¹ • p) - s)) := hy_sub st.2.2
    calc S.linMap.adjoint (yHalf - yStar)
        = P (-(σ⁻¹ • p) - s) := by rw [h1]; rfl
      _ = -(σ⁻¹ • p) - s := by
            rw [map_sub, map_neg, map_smul, hP_idemp, hP_idemp]
  have hy'_eq : st'.2.1 - yStar = gramInv (S.linMap (-(σ⁻¹ • p) - s')) := by
    simpa [st', sgsAdmmAlgoStep_def, sgsAdmmStepY_def, s'] using hy_sub st'.2.2
  have hy'_adj : S.linMap.adjoint (st'.2.1 - yStar) = -(σ⁻¹ • p) - s' := by
    calc S.linMap.adjoint (st'.2.1 - yStar)
        = P (-(σ⁻¹ • p) - s') := by rw [hy'_eq]; rfl
      _ = -(σ⁻¹ • p) - s' := by
            rw [map_sub, map_neg, map_smul, hP_idemp, hP_idemp]
  have hX'_diff : st'.1 - XStar = (1 - τ) • p + (x + (τ * σ) • q') := by
    have hX'_step : st'.1 = st.1 + (τ * σ) • (st'.2.2 + S.linMap.adjoint st'.2.1 - S.cost) := rfl
    have hres : st'.2.2 + S.linMap.adjoint st'.2.1 - S.cost = q' - σ⁻¹ • p := by
      have h1 : st'.2.2 + S.linMap.adjoint st'.2.1 - S.cost =
          (st'.2.2 - ZStar) + S.linMap.adjoint (st'.2.1 - yStar) := by
        rw [map_sub, ← hD'.1]; abel
      rw [h1, hy'_adj]
      have h2 : st'.2.2 - ZStar = s' + q' := by dsimp only [q']; abel
      rw [h2]; abel
    have hX_decomp : st.1 - XStar = p + x := by dsimp only [x]; abel
    calc st'.1 - XStar
        = (st.1 - XStar) + (τ * σ) • (st'.2.2 + S.linMap.adjoint st'.2.1 - S.cost) := by
            rw [hX'_step]; abel
      _ = (p + x) + (τ * σ) • (q' - σ⁻¹ • p) := by rw [hX_decomp, hres]
      _ = (p - τ • p) + (x + (τ * σ) • q') := by
            rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one]; abel
      _ = (1 - τ) • p + (x + (τ * σ) • q') := by rw [sub_smul, one_smul]
  have hp'_eq : p' = (1 - τ) • p := by
    dsimp only [p']
    rw [hX'_diff, map_add, map_add, map_smul, map_smul, hP_idemp]
    have hPx : P x = 0 := by dsimp only [x]; rw [map_sub, hP_idemp, sub_self]
    have hPq' : P q' = 0 := by dsimp only [q']; rw [map_sub, hP_idemp, sub_self]
    rw [hPx, hPq', smul_zero, add_zero, add_zero]
  have hx'_eq : x' = x + (τ * σ) • q' := by
    dsimp only [x']
    rw [hX'_diff, hp'_eq]; abel
  have hU_diff : U - XStar = (x + σ • q') + σ • (s' - s) := by
    set Xb := st.1 + σ • (S.linMap.adjoint yHalf - S.cost)
    have hZ'_def : st'.2.2 = σ⁻¹ • (U - Xb) := rfl
    have hU_eq : U = Xb + σ • st'.2.2 := by
      have h1 := congr_arg (fun w : BlockSymmSpace dim ↦ σ • w) hZ'_def
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul] at h1
      calc U = Xb + (U - Xb) := by abel
        _ = Xb + σ • st'.2.2 := by rw [← h1]
    have h1 : S.linMap.adjoint yHalf - S.cost + st'.2.2 =
        S.linMap.adjoint (yHalf - yStar) + (st'.2.2 - ZStar) := by
      rw [map_sub, ← hD'.1]; abel
    have hX_decomp : st.1 - XStar = p + x := by dsimp only [x]; abel
    have hZ_decomp : st'.2.2 - ZStar = s' + q' := by dsimp only [q']; abel
    calc U - XStar
        = (st.1 - XStar) + σ • (S.linMap.adjoint yHalf - S.cost + st'.2.2) := by
            rw [hU_eq, smul_add]; dsimp only [Xb]; abel
      _ = (p + x) + σ • (-(σ⁻¹ • p) - s + (s' + q')) := by
            rw [hX_decomp, h1, hyHalf_adj, hZ_decomp]
      _ = (p - p) + (x + σ • q') + σ • (s' - s) := by
            have hlin : -(σ⁻¹ • p) - s + (s' + q') = -(σ⁻¹ • p) + q' + (s' - s) := by abel
            rw [hlin, smul_add, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
            abel
      _ = (x + σ • q') + σ • (s' - s) := by rw [sub_self, zero_add]
  have hU_sub_X' : U - st'.1 = -p' + (σ * (1 - τ)) • q' + σ • (s' - s) := by
    have h1 : U - st'.1 = (U - XStar) - (st'.1 - XStar) := by abel
    rw [h1, hU_diff, hX'_diff, hp'_eq]
    have hq : σ • q' - (τ * σ) • q' = (σ * (1 - τ)) • q' := by
      rw [← sub_smul]; congr 1; ring
    calc (x + σ • q') + σ • (s' - s) - ((1 - τ) • p + (x + (τ * σ) • q'))
        = -((1 - τ) • p) + (σ • q' - (τ * σ) • q') + σ • (s' - s) := by abel
      _ = -((1 - τ) • p) + (σ * (1 - τ)) • q' + σ • (s' - s) := by rw [hq]
  have hU_mem : U ∈ blockPsdCone dim := blockPsdProj_mem _
  have hZ'_mem : st'.2.2 ∈ blockPsdCone dim := sgsAdmmStepS_mem_blockPsdCone S hσ st.1 yHalf
  have hUZ'_zero : ⟪U, st'.2.2⟫ = 0 := by
    change ⟪U, σ⁻¹ • (U - (st.1 + σ • (S.linMap.adjoint yHalf - S.cost)))⟫ = 0
    rw [inner_smul_right, inner_blockPsdProj_sub, mul_zero]
  have hInner_nonpos : ⟪U - XStar, st'.2.2 - ZStar⟫ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hUZ'_zero, hGapStar]
    have h1 : 0 ≤ ⟪U, ZStar⟫ := inner_nonneg_of_mem_blockPsdCone hU_mem hD'.2
    have h2 : 0 ≤ ⟪XStar, st'.2.2⟫ := inner_nonneg_of_mem_blockPsdCone hP'.2 hZ'_mem
    linarith
  have hOrth1 : ⟪s', x⟫ = 0 := hP_orth (st'.2.2 - ZStar) (st.1 - XStar)
  have hOrth2 : ⟪s', q'⟫ = 0 := hP_orth (st'.2.2 - ZStar) (st'.2.2 - ZStar)
  have hOrth3 : ⟪s' - s, q'⟫ = 0 := by
    have hss : s' - s = P ((st'.2.2 - ZStar) - (st.2.2 - ZStar)) := (map_sub P _ _).symm
    rw [hss]; exact hP_orth _ _
  have hInner_expand : ⟪U - XStar, st'.2.2 - ZStar⟫ =
      ⟪x, q'⟫ + σ * ‖q'‖ ^ 2 + σ * ⟪s' - s, s'⟫ := by
    have hZ_decomp : st'.2.2 - ZStar = s' + q' := by dsimp only [q']; abel
    have hOrth1' : ⟪x, s'⟫ = 0 := by rw [real_inner_comm]; exact hOrth1
    have hOrth2' : ⟪q', s'⟫ = 0 := by rw [real_inner_comm]; exact hOrth2
    simp only [hU_diff, hZ_decomp, inner_add_left, inner_add_right, inner_smul_left,
      RCLike.conj_to_real, hOrth1', hOrth2', hOrth3, real_inner_self_eq_norm_sq]
    ring
  have hKey : ⟪x, q'⟫ + σ * ‖q'‖ ^ 2 + σ * ⟪s' - s, s'⟫ ≤ 0 := by linarith
  have hx'_sq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 + 2 * (τ * σ) * ⟪x, q'⟫ + (τ * σ) ^ 2 * ‖q'‖ ^ 2 := by
    rw [hx'_eq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg
      (mul_pos hτ₀ hσ).le, mul_pow]
    ring
  have hs'_sq : ‖s'‖ ^ 2 - ‖s‖ ^ 2 = 2 * ⟪s' - s, s'⟫ - ‖s' - s‖ ^ 2 := by
    have h : ‖s' - s‖ ^ 2 = ‖s'‖ ^ 2 - 2 * ⟪s', s⟫ + ‖s‖ ^ 2 := norm_sub_sq_real s' s
    rw [inner_sub_left, real_inner_self_eq_norm_sq, h, real_inner_comm s s']
    ring
  have hLyap : ((1 / (τ * σ)) * ‖x'‖ ^ 2 + σ * ‖s'‖ ^ 2) +
      σ * (2 - τ) * ‖q'‖ ^ 2 + σ * ‖s' - s‖ ^ 2 ≤
      (1 / (τ * σ)) * ‖x‖ ^ 2 + σ * ‖s‖ ^ 2 := by
    have hτσ : τ * σ ≠ 0 := (mul_pos hτ₀ hσ).ne'
    have hdiff : ((1 / (τ * σ)) * ‖x'‖ ^ 2 + σ * ‖s'‖ ^ 2) -
        ((1 / (τ * σ)) * ‖x‖ ^ 2 + σ * ‖s‖ ^ 2) =
        2 * (⟪x, q'⟫ + σ * ‖q'‖ ^ 2 + σ * ⟪s' - s, s'⟫) -
          σ * (2 - τ) * ‖q'‖ ^ 2 - σ * ‖s' - s‖ ^ 2 := by
      have h1 : (1 / (τ * σ)) * ‖x'‖ ^ 2 - (1 / (τ * σ)) * ‖x‖ ^ 2 =
          2 * ⟪x, q'⟫ + (τ * σ) * ‖q'‖ ^ 2 := by
        rw [hx'_sq]; field_simp [hτσ]; ring
      have h2 : σ * ‖s'‖ ^ 2 - σ * ‖s‖ ^ 2 = 2 * σ * ⟪s' - s, s'⟫ - σ * ‖s' - s‖ ^ 2 := by
        calc σ * ‖s'‖ ^ 2 - σ * ‖s‖ ^ 2 = σ * (‖s'‖ ^ 2 - ‖s‖ ^ 2) := by ring
          _ = σ * (2 * ⟪s' - s, s'⟫ - ‖s' - s‖ ^ 2) := by rw [hs'_sq]
          _ = 2 * σ * ⟪s' - s, s'⟫ - σ * ‖s' - s‖ ^ 2 := by ring
      linarith
    linarith
  exact ⟨hp'_eq, hy'_eq, hU_sub_X', hLyap, hUZ'_zero, hU_mem, hZ'_mem⟩

private lemma tendsto_norm_sq_zero_iff {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} :
    Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h
    simpa using h.pow 2

/-- Global convergence of Algorithm 1 (`sgsAdmmAlgoIter`) applied to the dual multi-block SDP
(`sections/sgs-admm.tex:16`, `alg:strom:sgsadmm:sgsadmm`): for any `σ > 0`, any step size
`τ ∈ (0, 2)`, invertible Gram operator `𝒜 ∘ 𝒜^*` (`gramInv`), and nonempty KKT solution set,
the iterates `(X^k, y^k, S^k)` converge to a primal–dual KKT optimal triple `(XStar, yStar, ZStar)`.
-/
theorem sgsAdmm_dualSDP_convergence (S : MultiBlockSDP dim m)
    (gramInv : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (hInvR : (S.linMap.comp S.linMap.adjoint).comp gramInv = ContinuousLinearMap.id ℝ _)
    (hInvL : gramInv.comp (S.linMap.comp S.linMap.adjoint) = ContinuousLinearMap.id ℝ _)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ₀ : 0 < τ) (hτ₂ : τ < 2)
    (hkkt_ne : ∃ X₀ y₀ Z₀, S.IsPrimalFeasible X₀ ∧ S.IsDualFeasible y₀ Z₀ ∧ ⟪X₀, Z₀⟫ = 0)
    (st₀ : BlockSymmSpace dim × EuclideanSpace ℝ m × BlockSymmSpace dim) :
    let iter := sgsAdmmAlgoIter S gramInv σ τ st₀
    ∃ (XStar ZStar : BlockSymmSpace dim) (yStar : EuclideanSpace ℝ m),
      S.IsPrimalFeasible XStar ∧
      S.IsDualFeasible yStar ZStar ∧
      ⟪XStar, ZStar⟫ = 0 ∧
      (∀ X', S.IsPrimalFeasible X' → ⟪S.cost, XStar⟫ ≤ ⟪S.cost, X'⟫) ∧
      (∀ y' Z', S.IsDualFeasible y' Z' → ⟪S.rhs, y'⟫ ≤ ⟪S.rhs, yStar⟫) ∧
      Tendsto (fun k ↦ (iter k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (iter k).2.1) atTop (𝓝 yStar) ∧
      Tendsto (fun k ↦ (iter k).2.2) atTop (𝓝 ZStar) := by
  intro iter
  set P := gramProj S gramInv
  have hStep : ∀ k, iter (k + 1) = sgsAdmmAlgoStep S gramInv σ τ (iter k) := fun k ↦ by
    change (sgsAdmmAlgoStep S gramInv σ τ)^[k + 1] st₀ = _
    rw [Function.iterate_succ_apply']
    rfl
  obtain ⟨X₀, y₀, Z₀, hP₀, hD₀, hGap₀⟩ := hkkt_ne
  let p : ℕ → BlockSymmSpace dim := fun k ↦ P ((iter k).1 - X₀)
  let x : ℕ → BlockSymmSpace dim := fun k ↦ ((iter k).1 - X₀) - p k
  let s : ℕ → BlockSymmSpace dim := fun k ↦ P ((iter k).2.2 - Z₀)
  let q : ℕ → BlockSymmSpace dim := fun k ↦ ((iter k).2.2 - Z₀) - s k
  let V : ℕ → ℝ := fun k ↦ (1 / (τ * σ)) * ‖x k‖ ^ 2 + σ * ‖s k‖ ^ 2
  let U : ℕ → BlockSymmSpace dim := fun k ↦
    blockPsdProj dim ((iter k).1 + σ • (S.linMap.adjoint
      (sgsAdmmStepYHalf S gramInv σ (iter k).1 (iter k).2.2) - S.cost))
  have hLyapStep : ∀ k,
      p (k + 1) = (1 - τ) • p k ∧
      (iter (k + 1)).2.1 - y₀ = gramInv (S.linMap (-(σ⁻¹ • p k) - s (k + 1))) ∧
      U k - (iter (k + 1)).1 = -p (k + 1) + (σ * (1 - τ)) • q (k + 1) + σ • (s (k + 1) - s k) ∧
      V (k + 1) + σ * (2 - τ) * ‖q (k + 1)‖ ^ 2 + σ * ‖s (k + 1) - s k‖ ^ 2 ≤ V k ∧
      ⟪U k, (iter (k + 1)).2.2⟫ = 0 ∧ U k ∈ blockPsdCone dim ∧
        (iter (k + 1)).2.2 ∈ blockPsdCone dim := fun k ↦ by
    have h := sgsAdmmAlgoStep_lyapunov S gramInv hInvR hInvL hσ hτ₀ hP₀ hD₀ hGap₀ (iter k)
    simpa only [← hStep k, P, p, x, s, q, V, U] using h
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦
    add_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos hτ₀ hσ).le) (sq_nonneg _))
      (mul_nonneg hσ.le (sq_nonneg _))
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have h := (hLyapStep k).2.2.2.1
    have h1 : 0 ≤ σ * (2 - τ) * ‖q (k + 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hσ.le (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ σ * ‖s (k + 1) - s k‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
    linarith
  have hV_tend : Tendsto V atTop (𝓝 (⨅ k, V k)) :=
    tendsto_atTop_ciInf hV_anti ⟨0, Set.forall_mem_range.2 hV_nonneg⟩
  have hV_diff_tend : Tendsto (fun k ↦ V k - V (k + 1)) atTop (𝓝 0) := by
    have h := hV_tend.sub ((tendsto_add_atTop_iff_nat 1).2 hV_tend)
    simpa [sub_self] using h
  have hq_tend : Tendsto (fun k ↦ q (k + 1)) atTop (𝓝 0) := by
    rw [← tendsto_norm_sq_zero_iff]
    have hc : 0 < σ * (2 - τ) := mul_pos hσ (by linarith)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hV_diff_tend.div_const (σ * (2 - τ)))
    have h := (hLyapStep k).2.2.2.1
    have h2 : 0 ≤ σ * ‖s (k + 1) - s k‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
    rw [le_div_iff₀ hc]; linarith
  have hs_diff_tend : Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0) := by
    rw [← tendsto_norm_sq_zero_iff]
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hV_diff_tend.div_const σ)
    have h := (hLyapStep k).2.2.2.1
    have h1 : 0 ≤ σ * (2 - τ) * ‖q (k + 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hσ.le (by linarith)) (sq_nonneg _)
    rw [le_div_iff₀ hσ]; linarith
  have hp_pow : ∀ k, p k = (1 - τ) ^ k • p 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [(hLyapStep k).1, ih, smul_smul, pow_succ']
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    have hlt : |1 - τ| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hgeom : Tendsto (fun k : ℕ ↦ (1 - τ) ^ k • p 0) atTop (𝓝 0) := by
      simpa [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).smul_const (p 0)
    exact hgeom.congr fun k ↦ (hp_pow k).symm
  have hUX_tend : Tendsto (fun k ↦ U k - (iter (k + 1)).1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ -p (k + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 hp_tend).neg
    have h2 : Tendsto (fun k ↦ (σ * (1 - τ)) • q (k + 1)) atTop (𝓝 0) := by
      simpa using hq_tend.const_smul (σ * (1 - τ))
    have h3 : Tendsto (fun k ↦ σ • (s (k + 1) - s k)) atTop (𝓝 0) := by
      simpa using hs_diff_tend.const_smul σ
    have hsum : Tendsto (fun k ↦ -p (k + 1) + (σ * (1 - τ)) • q (k + 1) + σ • (s (k + 1) - s k))
        atTop (𝓝 0) := by simpa using (h1.add h2).add h3
    exact hsum.congr fun k ↦ ((hLyapStep k).2.2.1).symm
  -- Boundedness of `(X^{k+1}, Z^{k+1})` and extraction of a convergent subsequence
  have hBdd : ∃ R : ℝ, ∀ k : ℕ,
      ((iter (k + 1)).1, (iter (k + 1)).2.2) ∈ Metric.closedBall (0 : _ × _) R := by
    let Rx : ℝ := Real.sqrt (τ * σ * V 0) + ‖p 0‖ + ‖X₀‖
    let Rz : ℝ := Real.sqrt (V 0 / σ) + Real.sqrt (V 0 / (σ * (2 - τ))) + ‖Z₀‖
    refine ⟨max Rx Rz, fun k ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hVk : V (k + 1) ≤ V 0 := hV_anti (Nat.zero_le _)
    have hVk0 : V k ≤ V 0 := hV_anti (Nat.zero_le _)
    have hx_norm : ‖x (k + 1)‖ ≤ Real.sqrt (τ * σ * V 0) := by
      have hsq : ‖x (k + 1)‖ ^ 2 ≤ τ * σ * V 0 := by
        have h1 : (1 / (τ * σ)) * ‖x (k + 1)‖ ^ 2 ≤ V (k + 1) := by
          dsimp only [V]; linarith [mul_nonneg hσ.le (sq_nonneg ‖s (k + 1)‖)]
        have h2 : (1 / (τ * σ)) * ‖x (k + 1)‖ ^ 2 ≤ V 0 := le_trans h1 hVk
        have hpos : 0 < τ * σ := mul_pos hτ₀ hσ
        calc ‖x (k + 1)‖ ^ 2 = (τ * σ) * ((1 / (τ * σ)) * ‖x (k + 1)‖ ^ 2) := by
              field_simp [hpos.ne']
          _ ≤ τ * σ * V 0 := mul_le_mul_of_nonneg_left h2 hpos.le
      calc ‖x (k + 1)‖ = Real.sqrt (‖x (k + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (τ * σ * V 0) := Real.sqrt_le_sqrt hsq
    have hp_norm : ‖p (k + 1)‖ ≤ ‖p 0‖ := by
      rw [hp_pow, norm_smul, norm_pow, Real.norm_eq_abs]
      have hle : |1 - τ| ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      exact le_trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by rw [one_mul])
    have hX_norm : ‖(iter (k + 1)).1‖ ≤ Rx := by
      have hdecomp : (iter (k + 1)).1 = x (k + 1) + p (k + 1) + X₀ := by dsimp only [x]; abel
      rw [hdecomp]
      exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add hx_norm hp_norm)) le_rfl)
    have hs_norm : ‖s (k + 1)‖ ≤ Real.sqrt (V 0 / σ) := by
      have hsq : ‖s (k + 1)‖ ^ 2 ≤ V 0 / σ := by
        have h1 : σ * ‖s (k + 1)‖ ^ 2 ≤ V (k + 1) := by
          dsimp only [V]
          linarith [mul_nonneg (div_nonneg zero_le_one (mul_pos hτ₀ hσ).le) (sq_nonneg ‖x (k + 1)‖)]
        rw [le_div_iff₀ hσ]; linarith
      calc ‖s (k + 1)‖ = Real.sqrt (‖s (k + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (V 0 / σ) := Real.sqrt_le_sqrt hsq
    have hq_norm : ‖q (k + 1)‖ ≤ Real.sqrt (V 0 / (σ * (2 - τ))) := by
      have hsq : ‖q (k + 1)‖ ^ 2 ≤ V 0 / (σ * (2 - τ)) := by
        have h1 := (hLyapStep k).2.2.2.1
        have hpos : 0 < σ * (2 - τ) := mul_pos hσ (by linarith)
        rw [le_div_iff₀ hpos]
        linarith [hV_nonneg (k + 1), mul_nonneg hσ.le (sq_nonneg ‖s (k + 1) - s k‖)]
      calc ‖q (k + 1)‖ = Real.sqrt (‖q (k + 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (V 0 / (σ * (2 - τ))) := Real.sqrt_le_sqrt hsq
    have hZ_norm : ‖(iter (k + 1)).2.2‖ ≤ Rz := by
      have hdecomp : (iter (k + 1)).2.2 = s (k + 1) + q (k + 1) + Z₀ := by dsimp only [q]; abel
      rw [hdecomp]
      exact le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add hs_norm hq_norm)) le_rfl)
    exact max_le (le_trans hX_norm (le_max_left _ _)) (le_trans hZ_norm (le_max_right _ _))
  obtain ⟨R, hR⟩ := hBdd
  obtain ⟨⟨XBar, ZBar⟩, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : BlockSymmSpace dim × BlockSymmSpace dim) R).tendsto_subseq hR
  have hX_sub : Tendsto (fun j ↦ (iter (φ j + 1)).1) atTop (𝓝 XBar) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hZ_sub : Tendsto (fun j ↦ (iter (φ j + 1)).2.2) atTop (𝓝 ZBar) :=
    (continuous_snd.tendsto _).comp hφ_tend
  let yBar : EuclideanSpace ℝ m := y₀ - gramInv (S.linMap (P (ZBar - Z₀)))
  -- Verify KKT optimality of the cluster point `(XBar, yBar, ZBar)`
  have hP0' := MultiBlockSDP.isPrimalFeasible_iff.1 hP₀
  have hD0' := MultiBlockSDP.isDualFeasible_iff.1 hD₀
  have hPXBar : P (XBar - X₀) = 0 := by
    have h1 : Tendsto (fun j ↦ p (φ j + 1)) atTop (𝓝 (P (XBar - X₀))) :=
      (P.continuous.tendsto _).comp (hX_sub.sub tendsto_const_nhds)
    have h2 : Tendsto (fun j ↦ p (φ j + 1)) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat 1).2 hp_tend).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hPrimalEqBar : S.linMap XBar = S.rhs := by
    have h1 : S.linMap (XBar - X₀) = 0 := by
      rw [← linMap_gramProj S gramInv hInvR, hPXBar, map_zero]
    rw [map_sub, hP0'.1, sub_eq_zero] at h1
    exact h1
  have hQZBar : (ZBar - Z₀) - P (ZBar - Z₀) = 0 := by
    have h1 : Tendsto (fun j ↦ q (φ j + 1)) atTop (𝓝 ((ZBar - Z₀) - P (ZBar - Z₀))) :=
      (hZ_sub.sub tendsto_const_nhds).sub
        ((P.continuous.tendsto _).comp (hZ_sub.sub tendsto_const_nhds))
    have h2 : Tendsto (fun j ↦ q (φ j + 1)) atTop (𝓝 0) := hq_tend.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hDualEqBar : S.linMap.adjoint yBar + ZBar = S.cost := by
    have hPZ : P (ZBar - Z₀) = ZBar - Z₀ := (sub_eq_zero.1 hQZBar).symm
    have h1 : S.linMap.adjoint yBar = S.linMap.adjoint y₀ - P (P (ZBar - Z₀)) := by
      dsimp only [yBar]; rw [map_sub]; rfl
    rw [h1, gramProj_idemp S gramInv hInvL, hPZ, ← hD0'.1]
    abel
  have hZBar_mem : ZBar ∈ blockPsdCone dim :=
    (blockPsdCone dim).isClosed.mem_of_tendsto hZ_sub
      (Eventually.of_forall fun j ↦ (hLyapStep (φ j)).2.2.2.2.2.2)
  have hU_sub : Tendsto (fun j ↦ U (φ j)) atTop (𝓝 XBar) := by
    have h1 : Tendsto (fun j ↦ U (φ j) - (iter (φ j + 1)).1) atTop (𝓝 0) :=
      hUX_tend.comp hφ_mono.tendsto_atTop
    have h2 := hX_sub.add h1
    simpa [add_zero, add_sub_cancel] using h2
  have hXBar_mem : XBar ∈ blockPsdCone dim :=
    (blockPsdCone dim).isClosed.mem_of_tendsto hU_sub
      (Eventually.of_forall fun j ↦ (hLyapStep (φ j)).2.2.2.2.2.1)
  have hGapBar : ⟪XBar, ZBar⟫ = 0 := by
    have h1 : Tendsto (fun j ↦ ⟪U (φ j), (iter (φ j + 1)).2.2⟫) atTop (𝓝 ⟪XBar, ZBar⟫) :=
      hU_sub.inner hZ_sub
    have h2 : Tendsto (fun j ↦ ⟪U (φ j), (iter (φ j + 1)).2.2⟫) atTop (𝓝 0) := by
      simpa only [(hLyapStep _).2.2.2.2.1] using tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hPBar : S.IsPrimalFeasible XBar :=
    MultiBlockSDP.isPrimalFeasible_iff.2 ⟨hPrimalEqBar, hXBar_mem⟩
  have hDBar : S.IsDualFeasible yBar ZBar :=
    MultiBlockSDP.isDualFeasible_iff.2 ⟨hDualEqBar, hZBar_mem⟩
  -- Re-center the Lyapunov function at the KKT cluster point `(XBar, yBar, ZBar)`
  let pBar : ℕ → BlockSymmSpace dim := fun k ↦ P ((iter k).1 - XBar)
  let xBar : ℕ → BlockSymmSpace dim := fun k ↦ ((iter k).1 - XBar) - pBar k
  let sBar : ℕ → BlockSymmSpace dim := fun k ↦ P ((iter k).2.2 - ZBar)
  let qBar : ℕ → BlockSymmSpace dim := fun k ↦ ((iter k).2.2 - ZBar) - sBar k
  let VBar : ℕ → ℝ := fun k ↦ (1 / (τ * σ)) * ‖xBar k‖ ^ 2 + σ * ‖sBar k‖ ^ 2
  have hLyapBar : ∀ k,
      pBar (k + 1) = (1 - τ) • pBar k ∧
      (iter (k + 1)).2.1 - yBar = gramInv (S.linMap (-(σ⁻¹ • pBar k) - sBar (k + 1))) ∧
      VBar (k + 1) + σ * (2 - τ) * ‖qBar (k + 1)‖ ^ 2 + σ * ‖sBar (k + 1) - sBar k‖ ^ 2 ≤
        VBar k := fun k ↦ by
    have h := sgsAdmmAlgoStep_lyapunov S gramInv hInvR hInvL hσ hτ₀ hPBar hDBar hGapBar (iter k)
    exact ⟨by simpa only [← hStep k, P, pBar] using h.1,
      by simpa only [← hStep k, P, pBar, sBar] using h.2.1,
      by simpa only [← hStep k, P, pBar, xBar, sBar, qBar, VBar] using h.2.2.2.1⟩
  have hVBar_nonneg : ∀ k, 0 ≤ VBar k := fun k ↦
    add_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos hτ₀ hσ).le) (sq_nonneg _))
      (mul_nonneg hσ.le (sq_nonneg _))
  have hVBar_anti : Antitone VBar := antitone_nat_of_succ_le fun k ↦ by
    have h := (hLyapBar k).2.2
    have h1 : 0 ≤ σ * (2 - τ) * ‖qBar (k + 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hσ.le (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ σ * ‖sBar (k + 1) - sBar k‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
    linarith
  have hVBar_tend_inf : Tendsto VBar atTop (𝓝 (⨅ k, VBar k)) :=
    tendsto_atTop_ciInf hVBar_anti ⟨0, Set.forall_mem_range.2 hVBar_nonneg⟩
  have hVBar_sub_zero : Tendsto (fun j ↦ VBar (φ j + 1)) atTop (𝓝 0) := by
    have hx_sub : Tendsto (fun j ↦ xBar (φ j + 1)) atTop (𝓝 0) := by
      have hX0 : Tendsto (fun j ↦ (iter (φ j + 1)).1 - XBar) atTop (𝓝 0) := by
        simpa [sub_self] using hX_sub.sub (tendsto_const_nhds (x := XBar))
      have h := hX0.sub ((P.continuous.tendsto 0).comp hX0)
      simpa [map_zero, sub_self, Function.comp_def, xBar, pBar] using h
    have hs_sub : Tendsto (fun j ↦ sBar (φ j + 1)) atTop (𝓝 0) := by
      have hZ0 : Tendsto (fun j ↦ (iter (φ j + 1)).2.2 - ZBar) atTop (𝓝 0) := by
        simpa [sub_self] using hZ_sub.sub (tendsto_const_nhds (x := ZBar))
      simpa [map_zero, Function.comp_def, sBar] using (P.continuous.tendsto 0).comp hZ0
    have h1 := (tendsto_norm_sq_zero_iff.2 hx_sub).const_mul (1 / (τ * σ))
    have h2 := (tendsto_norm_sq_zero_iff.2 hs_sub).const_mul σ
    simpa [VBar, mul_zero, add_zero] using h1.add h2
  have hVBar_zero : Tendsto VBar atTop (𝓝 0) := by
    have hinf_eq : (⨅ k, VBar k) = 0 :=
      tendsto_nhds_unique
        (((tendsto_add_atTop_iff_nat 1).2 hVBar_tend_inf).comp hφ_mono.tendsto_atTop)
        hVBar_sub_zero
    rwa [hinf_eq] at hVBar_tend_inf
  have hxBar_tend : Tendsto xBar atTop (𝓝 0) := by
    rw [← tendsto_norm_sq_zero_iff]
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hVBar_zero.const_mul (τ * σ))
    have hpos : 0 < τ * σ := mul_pos hτ₀ hσ
    have h1 : (1 / (τ * σ)) * ‖xBar k‖ ^ 2 ≤ VBar k := by
      dsimp only [VBar]; linarith [mul_nonneg hσ.le (sq_nonneg ‖sBar k‖)]
    calc ‖xBar k‖ ^ 2 = (τ * σ) * ((1 / (τ * σ)) * ‖xBar k‖ ^ 2) := by field_simp [hpos.ne']
      _ ≤ τ * σ * VBar k := mul_le_mul_of_nonneg_left h1 hpos.le
  have hsBar_tend : Tendsto sBar atTop (𝓝 0) := by
    rw [← tendsto_norm_sq_zero_iff]
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hVBar_zero.div_const σ)
    have h1 : σ * ‖sBar k‖ ^ 2 ≤ VBar k := by
      dsimp only [VBar]
      linarith [mul_nonneg (div_nonneg zero_le_one (mul_pos hτ₀ hσ).le) (sq_nonneg ‖xBar k‖)]
    rw [le_div_iff₀ hσ]; linarith
  have hqBar_tend : Tendsto (fun k ↦ qBar (k + 1)) atTop (𝓝 0) := by
    rw [← tendsto_norm_sq_zero_iff]
    have hc : 0 < σ * (2 - τ) := mul_pos hσ (by linarith)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using hVBar_zero.div_const (σ * (2 - τ)))
    have h := (hLyapBar k).2.2
    rw [le_div_iff₀ hc]
    linarith [hVBar_nonneg (k + 1), mul_nonneg hσ.le (sq_nonneg ‖sBar (k + 1) - sBar k‖)]
  have hpBar_tend : Tendsto pBar atTop (𝓝 0) := by
    have hpow : ∀ k, pBar k = (1 - τ) ^ k • pBar 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [(hLyapBar k).1, ih, smul_smul, pow_succ']
    have hlt : |1 - τ| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hgeom : Tendsto (fun k : ℕ ↦ (1 - τ) ^ k • pBar 0) atTop (𝓝 0) := by
      simpa [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).smul_const (pBar 0)
    exact hgeom.congr fun k ↦ (hpow k).symm
  have htendX : Tendsto (fun k ↦ (iter k).1) atTop (𝓝 XBar) := by
    have h := (hpBar_tend.add hxBar_tend).add (tendsto_const_nhds (x := XBar))
    have heq : ∀ k, pBar k + xBar k + XBar = (iter k).1 := fun k ↦ by dsimp only [xBar]; abel
    simpa [heq, zero_add] using h
  have htendZ : Tendsto (fun k ↦ (iter k).2.2) atTop (𝓝 ZBar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := (((tendsto_add_atTop_iff_nat 1).2 hsBar_tend).add hqBar_tend).add
      (tendsto_const_nhds (x := ZBar))
    have heq : ∀ k, sBar (k + 1) + qBar (k + 1) + ZBar = (iter (k + 1)).2.2 := fun k ↦ by
      dsimp only [qBar]; abel
    simpa [heq, zero_add] using h
  have htendY : Tendsto (fun k ↦ (iter k).2.1) atTop (𝓝 yBar) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have harg : Tendsto (fun k ↦ -(σ⁻¹ • pBar k) - sBar (k + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ -(σ⁻¹ • pBar k)) atTop (𝓝 0) := by
        simpa using (hpBar_tend.const_smul σ⁻¹).neg
      have h2 := (tendsto_add_atTop_iff_nat 1).2 hsBar_tend
      simpa using h1.sub h2
    have hdiff : Tendsto (fun k ↦ (iter (k + 1)).2.1 - yBar) atTop (𝓝 0) := by
      have hcont : Tendsto (fun k ↦ gramInv (S.linMap (-(σ⁻¹ • pBar k) - sBar (k + 1))))
          atTop (𝓝 0) := by
        simpa only [map_zero, Function.comp_def, ContinuousLinearMap.comp_apply] using
          ((gramInv.comp S.linMap).continuous.tendsto 0).comp harg
      exact hcont.congr fun k ↦ ((hLyapBar k).2.1).symm
    have h := hdiff.add (tendsto_const_nhds (x := yBar))
    simpa [sub_add_cancel, zero_add] using h
  have hOpt := S.isOptimal_of_zero_gap hPBar hDBar hGapBar
  exact ⟨XBar, ZBar, yBar, hPBar, hDBar, hGapBar, hOpt.1, hOpt.2, htendX, htendY, htendZ⟩

/-! #### 1.2 KKT Residuals (`eq:strom:sgsadmm:kkt-residual`) -/

/-- Relative primal feasibility residual `η_p = ‖𝒜 X - b‖ / (1 + ‖b‖)`
(`eq:strom:sgsadmm:kkt-residual`). -/
noncomputable def kktPrimalRes (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim) : ℝ :=
  ‖S.linMap X - S.rhs‖ / (1 + ‖S.rhs‖)

/-- Definitional unfolding of `kktPrimalRes`. -/
theorem kktPrimalRes_def (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim) :
    kktPrimalRes S X = ‖S.linMap X - S.rhs‖ / (1 + ‖S.rhs‖) := by
  rfl

/-- Relative dual feasibility residual `η_d = ‖𝒜^* y + Z - C‖ / (1 + ‖C‖)`
(`eq:strom:sgsadmm:kkt-residual`). -/
noncomputable def kktDualRes (S : MultiBlockSDP dim m) (y : EuclideanSpace ℝ m)
    (Z : BlockSymmSpace dim) : ℝ :=
  ‖S.linMap.adjoint y + Z - S.cost‖ / (1 + ‖S.cost‖)

/-- Definitional unfolding of `kktDualRes`. -/
theorem kktDualRes_def (S : MultiBlockSDP dim m) (y : EuclideanSpace ℝ m)
    (Z : BlockSymmSpace dim) :
    kktDualRes S y Z = ‖S.linMap.adjoint y + Z - S.cost‖ / (1 + ‖S.cost‖) := by
  rfl

/-- Relative duality-gap residual `η_g = |⟪C, X⟫ - ⟪b, y⟫| / (1 + |⟪C, X⟫| + |⟪b, y⟫|)`
(`eq:strom:sgsadmm:kkt-residual`). -/
noncomputable def kktGapRes (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) : ℝ :=
  |⟪S.cost, X⟫ - ⟪S.rhs, y⟫| / (1 + |⟪S.cost, X⟫| + |⟪S.rhs, y⟫|)

/-- Definitional unfolding of `kktGapRes`. -/
theorem kktGapRes_def (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) :
    kktGapRes S X y = |⟪S.cost, X⟫ - ⟪S.rhs, y⟫| / (1 + |⟪S.cost, X⟫| + |⟪S.rhs, y⟫|) := by
  rfl

/-- Maximum KKT residual `η = max {η_p, η_d, η_g}` (`sections/sgs-admm.tex:22`). -/
noncomputable def kktMaxRes (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) (Z : BlockSymmSpace dim) : ℝ :=
  max (kktPrimalRes S X) (max (kktDualRes S y Z) (kktGapRes S X y))

/-- Definitional unfolding of `kktMaxRes`. -/
theorem kktMaxRes_def (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) (Z : BlockSymmSpace dim) :
    kktMaxRes S X y Z = max (kktPrimalRes S X) (max (kktDualRes S y Z) (kktGapRes S X y)) := by
  rfl

/-- `kktPrimalRes` is always nonnegative. -/
theorem kktPrimalRes_nonneg (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim) :
    0 ≤ kktPrimalRes S X := by
  rw [kktPrimalRes_def]
  exact div_nonneg (norm_nonneg _) (by linarith [norm_nonneg S.rhs])

/-- `kktDualRes` is always nonnegative. -/
theorem kktDualRes_nonneg (S : MultiBlockSDP dim m) (y : EuclideanSpace ℝ m)
    (Z : BlockSymmSpace dim) :
    0 ≤ kktDualRes S y Z := by
  rw [kktDualRes_def]
  exact div_nonneg (norm_nonneg _) (by linarith [norm_nonneg S.cost])

/-- `kktGapRes` is always nonnegative. -/
theorem kktGapRes_nonneg (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) :
    0 ≤ kktGapRes S X y := by
  rw [kktGapRes_def]
  exact div_nonneg (abs_nonneg _)
    (by linarith [abs_nonneg ⟪S.cost, X⟫, abs_nonneg ⟪S.rhs, y⟫])

/-- `kktMaxRes` is always nonnegative. -/
theorem kktMaxRes_nonneg (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) (Z : BlockSymmSpace dim) :
    0 ≤ kktMaxRes S X y Z := by
  rw [kktMaxRes_def]
  exact le_trans (kktPrimalRes_nonneg S X) (le_max_left _ _)

/-- Zero maximum KKT residual `η = 0` is equivalent to exact affine primal feasibility, affine
dual feasibility, and zero primal–dual objective gap. -/
theorem kktMaxRes_eq_zero_iff (S : MultiBlockSDP dim m) (X : BlockSymmSpace dim)
    (y : EuclideanSpace ℝ m) (Z : BlockSymmSpace dim) :
    kktMaxRes S X y Z = 0 ↔
      S.linMap X = S.rhs ∧ S.linMap.adjoint y + Z = S.cost ∧ ⟪S.cost, X⟫ = ⟪S.rhs, y⟫ := by
  have h1 : 0 < 1 + ‖S.rhs‖ := by linarith [norm_nonneg S.rhs]
  have h2 : 0 < 1 + ‖S.cost‖ := by linarith [norm_nonneg S.cost]
  have h3 : 0 < 1 + |⟪S.cost, X⟫| + |⟪S.rhs, y⟫| := by
    linarith [abs_nonneg ⟪S.cost, X⟫, abs_nonneg ⟪S.rhs, y⟫]
  have hp : kktPrimalRes S X = 0 ↔ S.linMap X = S.rhs := by
    rw [kktPrimalRes_def, div_eq_zero_iff]
    simp [h1.ne', norm_eq_zero, sub_eq_zero]
  have hd : kktDualRes S y Z = 0 ↔ S.linMap.adjoint y + Z = S.cost := by
    rw [kktDualRes_def, div_eq_zero_iff]
    simp [h2.ne', norm_eq_zero, sub_eq_zero]
  have hg : kktGapRes S X y = 0 ↔ ⟪S.cost, X⟫ = ⟪S.rhs, y⟫ := by
    rw [kktGapRes_def, div_eq_zero_iff]
    simp [h3.ne', abs_eq_zero, sub_eq_zero]
  rw [kktMaxRes_def, ← hp, ← hd, ← hg]
  constructor
  · intro hmax
    have hp0 : kktPrimalRes S X = 0 :=
      le_antisymm (hmax ▸ le_max_left _ _) (kktPrimalRes_nonneg S X)
    have hdg0 : max (kktDualRes S y Z) (kktGapRes S X y) = 0 :=
      le_antisymm (hmax ▸ le_max_right _ _)
        (le_trans (kktDualRes_nonneg S y Z) (le_max_left _ _))
    have hd0 : kktDualRes S y Z = 0 :=
      le_antisymm (hdg0 ▸ le_max_left _ _) (kktDualRes_nonneg S y Z)
    have hg0 : kktGapRes S X y = 0 :=
      le_antisymm (hdg0 ▸ le_max_right _ _) (kktGapRes_nonneg S X y)
    exact ⟨hp0, hd0, hg0⟩
  · rintro ⟨hp0, hd0, hg0⟩
    simp [hp0, hd0, hg0]

/-- Any cone-feasible triple `(X, y, Z)` with `kktMaxRes S X y Z = 0` is primal–dual optimal. -/
theorem isOptimal_of_kktMaxRes_eq_zero (S : MultiBlockSDP dim m)
    {X Z : BlockSymmSpace dim} {y : EuclideanSpace ℝ m}
    (hX : X ∈ blockPsdCone dim) (hZ : Z ∈ blockPsdCone dim)
    (hres : kktMaxRes S X y Z = 0) :
    S.IsPrimalFeasible X ∧ S.IsDualFeasible y Z ∧ ⟪X, Z⟫ = 0 ∧
      (∀ X', S.IsPrimalFeasible X' → ⟪S.cost, X⟫ ≤ ⟪S.cost, X'⟫) ∧
      (∀ y' Z', S.IsDualFeasible y' Z' → ⟪S.rhs, y'⟫ ≤ ⟪S.rhs, y⟫) := by
  obtain ⟨hPeq, hDeq, hGeq⟩ := (kktMaxRes_eq_zero_iff S X y Z).1 hres
  have hP : S.IsPrimalFeasible X := MultiBlockSDP.isPrimalFeasible_iff.2 ⟨hPeq, hX⟩
  have hD : S.IsDualFeasible y Z := MultiBlockSDP.isDualFeasible_iff.2 ⟨hDeq, hZ⟩
  have hgap : ⟪X, Z⟫ = 0 := by
    have h := S.duality_gap_eq_inner hPeq hDeq
    linarith
  have hopt := S.isOptimal_of_zero_gap hP hD hgap
  exact ⟨hP, hD, hgap, hopt.1, hopt.2⟩

end SgsAdmmAlgorithm

/-! ### 2. Section 3 Linear Algebra (Regularized Gram System and Permuted `LDLᵀ` Solve) -/

section GPULinearAlgebra

variable {Block : Type*} [Fintype Block] {dim : Block → Type*} [∀ β, Fintype (dim β)]
  {m : Type*} [Fintype m]

/-- For every `ε > 0`, the regularized Gram operator `ε • I + 𝒜 ∘ 𝒜^*` has strictly positive
quadratic form on every nonzero vector (`eq:strom:gpu:cholesky`). -/
theorem regGram_pos_inner (S : MultiBlockSDP dim m) {ε : ℝ} (hε : 0 < ε)
    {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    0 < ⟪y, (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) +
      S.linMap.comp S.linMap.adjoint) y⟫ := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hpos : 0 < ε * ‖y‖ ^ 2 := mul_pos hε (sq_pos_of_pos (norm_pos_iff.2 hy))
  have hnn : 0 ≤ ‖S.linMap.adjoint y‖ ^ 2 := sq_nonneg _
  linarith

/-- For every `ε > 0`, the regularized Gram operator `ε • I + 𝒜 ∘ 𝒜^*` is symmetric positive
definite (`eq:strom:gpu:cholesky`). -/
theorem regGram_isSPD (S : MultiBlockSDP dim m) {ε : ℝ} (hε : 0 < ε) :
    IsSPD (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) +
      S.linMap.comp S.linMap.adjoint) := by
  rw [Optimization.isSPD_def]
  refine ⟨?_, fun y hy ↦ regGram_pos_inner S hε hy⟩
  rw [isSelfAdjoint_iff, star_add, star_smul, star_trivial,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- For every `ε > 0`, the regularized Gram operator `ε • I + 𝒜 ∘ 𝒜^*` is bijective (invertible)
on `EuclideanSpace ℝ m` (`eq:strom:gpu:cholesky`). -/
theorem regGram_bijective (S : MultiBlockSDP dim m) {ε : ℝ} (hε : 0 < ε) :
    Function.Bijective (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) +
      S.linMap.comp S.linMap.adjoint) := by
  have hInj : Function.Injective (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) +
      S.linMap.comp S.linMap.adjoint) := (regGram_isSPD S hε).injective
  exact ⟨hInj, LinearMap.injective_iff_surjective.1 hInj⟩

/-- Permuted `LDLᵀ` linear-system solve identity: for invertible matrices `P, M` with `Pᵀ = P⁻¹`,
`(P * M * Pᵀ)⁻¹ *ᵥ r = P *ᵥ (M⁻¹ *ᵥ (Pᵀ *ᵥ r))` (`sections/gpu-solver.tex:37-38`). -/
theorem perm_ldl_solve_eq [DecidableEq m] (P M : Matrix m m ℝ)
    (hP : IsUnit P) (hP_orth : Pᵀ = P⁻¹) (hM : IsUnit M) (r : m → ℝ) :
    (P * M * Pᵀ)⁻¹ *ᵥ r = P *ᵥ (M⁻¹ *ᵥ (Pᵀ *ᵥ r)) := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have hPPt : P * Pᵀ = 1 := by rw [hP_orth, Matrix.mul_nonsing_inv P hPdet]
  have hPtP : Pᵀ * P = 1 := by rw [hP_orth, Matrix.nonsing_inv_mul P hPdet]
  have hMMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  have hmul : (P * M * Pᵀ) * (P * M⁻¹ * Pᵀ) = 1 := by
    calc (P * M * Pᵀ) * (P * M⁻¹ * Pᵀ)
        = P * (M * ((Pᵀ * P) * M⁻¹)) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * (M * M⁻¹) * Pᵀ := by rw [hPtP, Matrix.one_mul]
      _ = P * Pᵀ := by rw [hMMi, Matrix.mul_one]
      _ = 1 := hPPt
  have hinv : (P * M * Pᵀ)⁻¹ = P * M⁻¹ * Pᵀ := Matrix.inv_eq_right_inv hmul
  rw [hinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end GPULinearAlgebra

/-! ### 3. Refined Certificate of Suboptimality (`sections/sgs-admm.tex:36-79`) -/

section RefinedCertificate

/-- Minimum eigenvalue `λ_min(A)` of a real symmetric matrix `A : Matrix.SymmFrobenius n`
(returning `0` on an empty index type). -/
noncomputable def symmMinEigenvalue {n : Type*} [Fintype n]
    (A : Matrix.SymmFrobenius n) : ℝ := by
  classical
  exact if h : Nonempty n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) A.isHermitian_toMatrix.eigenvalues
  else 0

/-- Definitional unfolding of `symmMinEigenvalue`. -/
theorem symmMinEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.SymmFrobenius n) :
    symmMinEigenvalue A =
      @dite ℝ (Nonempty n) (Classical.propDecidable _)
        (fun h ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.2 h)
          A.isHermitian_toMatrix.eigenvalues)
        (fun _ ↦ 0) := by
  have hdec : Classical.decEq n = ‹DecidableEq n› := Subsingleton.elim _ _
  cases hdec
  rfl

/-- `symmMinEigenvalue A` is less than or equal to every eigenvalue of `A`. -/
theorem symmMinEigenvalue_le_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.SymmFrobenius n) (i : n) :
    symmMinEigenvalue A ≤ A.isHermitian_toMatrix.eigenvalues i := by
  have hne : Nonempty n := ⟨i⟩
  rw [symmMinEigenvalue_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ i)

private lemma posSemidef_sub_minEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.SymmFrobenius n) :
    (A.toMatrix - symmMinEigenvalue A • (1 : Matrix n n ℝ)).PosSemidef := by
  set hA := A.isHermitian_toMatrix
  set lam := symmMinEigenvalue A
  set U := hA.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i : n ↦ hA.eigenvalues i - lam)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.2 (symmMinEigenvalue_le_eigenvalue A i)
  have hconj : A.toMatrix - lam • (1 : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * Matrix.diagonal (fun i : n ↦ hA.eigenvalues i - lam) *
        (U : Matrix n n ℝ)ᴴ := by
    have h1 : (1 : Matrix n n ℝ) = (U : Matrix n n ℝ) * 1 * (U : Matrix n n ℝ)ᴴ := by
      rw [Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff.1 U.2).symm
    have hspec : A.toMatrix =
        (U : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues * (U : Matrix n n ℝ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
    have hsubdiag : Matrix.diagonal (fun i : n ↦ hA.eigenvalues i - lam) =
        Matrix.diagonal hA.eigenvalues - lam • (1 : Matrix n n ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsubdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← h1, ← hspec]
  rw [hconj]
  exact hdiag.mul_mul_conjTranspose_same (U : Matrix n n ℝ)

/-- Spectral trace inequality: for any symmetric `A` and PSD `X`,
`λ_min(A) * tr(X) ≤ ⟪A, X⟫`. -/
theorem symm_inner_ge_minEigenvalue_mul_trace {n : Type*} [Fintype n]
    (A : Matrix.SymmFrobenius n) {X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) :
    symmMinEigenvalue A * X.toMatrix.trace ≤ ⟪A, X⟫ := by
  classical
  have hPSD : (A.toMatrix - symmMinEigenvalue A • (1 : Matrix n n ℝ)).PosSemidef :=
    posSemidef_sub_minEigenvalue_smul_one A
  have hXpsd : X.toMatrix.PosSemidef := (ProperCone.mem_psdCone_iff).1 hX
  have htr : 0 ≤ ((A.toMatrix - symmMinEigenvalue A • (1 : Matrix n n ℝ)) * X.toMatrix).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hPSD hXpsd
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, ← Matrix.SymmFrobenius.inner_eq_trace_mul] at htr
  linarith

/-- Trace-bounded lower bound: for any symmetric `A`, PSD `X`, and `R ≥ tr(X)`,
`R * min(0, λ_min(A)) ≤ ⟪A, X⟫`. -/
theorem symm_inner_ge_bound_mul_min_zero_minEigenvalue {n : Type*} [Fintype n]
    (A : Matrix.SymmFrobenius n) {X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n)
    {R : ℝ} (hR : X.toMatrix.trace ≤ R) :
    R * min 0 (symmMinEigenvalue A) ≤ ⟪A, X⟫ := by
  classical
  have hXpsd : X.toMatrix.PosSemidef := (ProperCone.mem_psdCone_iff).1 hX
  have htr_nn : 0 ≤ X.toMatrix.trace := by
    have h := Matrix.PosSemidef.trace_mul_nonneg (Matrix.PosSemidef.one (n := n) (R := ℝ)) hXpsd
    rwa [Matrix.one_mul] at h
  have h1 : R * min 0 (symmMinEigenvalue A) ≤ X.toMatrix.trace * min 0 (symmMinEigenvalue A) :=
    mul_le_mul_of_nonpos_right hR (min_le_left _ _)
  have h2 : X.toMatrix.trace * min 0 (symmMinEigenvalue A) ≤
      X.toMatrix.trace * symmMinEigenvalue A :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) htr_nn
  have h3 : symmMinEigenvalue A * X.toMatrix.trace ≤ ⟪A, X⟫ :=
    symm_inner_ge_minEigenvalue_mul_trace A hX
  linarith

/-- Inexact dual lower bound `⟪b, y⟫ + ∑_β R_β · min(0, λ_min((C - 𝒜^* y)_β))`
(`eq:inexact-lower-bound`, `sections/sgs-admm.tex:52-54`). -/
noncomputable def inexactLowerBound {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ) (y : EuclideanSpace ℝ m) : ℝ :=
  ⟪S.rhs, y⟫ + ∑ β : Block, R β * min 0 (symmMinEigenvalue ((S.cost - S.linMap.adjoint y) β))

/-- Definitional unfolding of `inexactLowerBound`. -/
theorem inexactLowerBound_def {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ) (y : EuclideanSpace ℝ m) :
    inexactLowerBound S R y =
      ⟪S.rhs, y⟫ +
        ∑ β : Block, R β * min 0 (symmMinEigenvalue ((S.cost - S.linMap.adjoint y) β)) := by
  rfl

/-- Inexact lower bound inequality (`eq:inexact-lower-bound`): for ANY `y ∈ ℝ^m` (not necessarily
dual feasible) and any primal-feasible `X` with blockwise trace bounds `tr(X_β) ≤ R_β`,
`inexactLowerBound S R y ≤ ⟪C, X⟫`. -/
theorem inexact_lower_bound {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ) {X : BlockSymmSpace dim}
    (hX : S.IsPrimalFeasible X) (hR : ∀ β : Block, (X β).toMatrix.trace ≤ R β)
    (y : EuclideanSpace ℝ m) :
    inexactLowerBound S R y ≤ ⟪S.cost, X⟫ := by
  have hX' := MultiBlockSDP.isPrimalFeasible_iff.1 hX
  have hXpsd := mem_blockPsdCone_iff.1 hX'.2
  have hsplit : ⟪S.cost, X⟫ = ⟪S.rhs, y⟫ + ⟪S.cost - S.linMap.adjoint y, X⟫ := by
    have h1 : S.cost = (S.cost - S.linMap.adjoint y) + S.linMap.adjoint y := by abel
    conv_lhs => rw [h1]
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hX'.1, real_inner_comm S.rhs y]
    ring
  rw [hsplit, inexactLowerBound_def, inner_blockSymmSpace_eq_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun β _ ↦
    symm_inner_ge_bound_mul_min_zero_minEigenvalue
      ((S.cost - S.linMap.adjoint y) β) (hXpsd β) (hR β))

/-- Valid lower bound for the chain-sparse POP optimal value `P.optVal`
(`eq:strom:sgsadmm:valid-lowerbound`, `sections/sgs-admm.tex:58-63`): for any dual vector `y`,
uniform trace bounds `R` over all POP-feasible rank-1 liftings, and any POP-feasible `zHat`,
`inexactLowerBound S R y ≤ P.optVal ≤ ⟪C, X(zHat)⟫ = P.objective zHat`. -/
theorem valid_lower_bound_pop {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ)
    (R : POPBlock P → ℝ)
    (hR : ∀ z : Fin d → ℝ, P.IsFeasible z →
      ∀ β : POPBlock P, ((P.rankOneLift κ z) β).toMatrix.trace ≤ R β)
    {zHat : Fin d → ℝ} (hzHat : P.IsFeasible zHat)
    (y : EuclideanSpace ℝ (POPConstraintIdx P κ)) :
    let S := popToMultiBlockSDP P hN κ hκ
    inexactLowerBound S R y ≤ P.optVal ∧
      P.optVal ≤ ⟪S.cost, P.rankOneLift κ zHat⟫ ∧
      ⟪S.cost, P.rankOneLift κ zHat⟫ = P.objective zHat := by
  intro S
  have hlb_all : ∀ r ∈ P.objectiveSet, inexactLowerBound S R y ≤ r := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := ChainSparsePOP.mem_objectiveSet_iff.1 hr
    obtain ⟨hfeas, hobj⟩ := rankOneLift_isPrimalFeasible P hN κ hκ hz
    rw [← hobj]
    exact inexact_lower_bound S R hfeas (hR z hz) y
  have hne : P.objectiveSet.Nonempty :=
    ⟨P.objective zHat, ChainSparsePOP.mem_objectiveSet_iff.2 ⟨zHat, hzHat, rfl⟩⟩
  have hbdd : BddBelow P.objectiveSet := ⟨inexactLowerBound S R y, hlb_all⟩
  have hHat := rankOneLift_isPrimalFeasible P hN κ hκ hzHat
  refine ⟨?_, ?_, hHat.2⟩
  · rw [ChainSparsePOP.optVal_def]
    exact le_csInf hne hlb_all
  · rw [ChainSparsePOP.optVal_def, hHat.2]
    exact csInf_le hbdd (ChainSparsePOP.mem_objectiveSet_iff.2 ⟨zHat, hzHat, rfl⟩)

/-- Refined suboptimality gap certificate (`eq:strom:sgsadmm:suboptimality-gap`,
`sections/sgs-admm.tex:64-76`). -/
noncomputable def refinedSuboptGap {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ)
    (X : BlockSymmSpace dim) (y : EuclideanSpace ℝ m) : ℝ :=
  suboptimalityGap ⟪S.cost, X⟫ (inexactLowerBound S R y)

/-- Definitional unfolding of `refinedSuboptGap`. -/
theorem refinedSuboptGap_def {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ)
    (X : BlockSymmSpace dim) (y : EuclideanSpace ℝ m) :
    refinedSuboptGap S R X y = suboptimalityGap ⟪S.cost, X⟫ (inexactLowerBound S R y) := by
  rfl

/-- `refinedSuboptGap` is nonnegative whenever `X` is primal-feasible with trace bounds `R`. -/
theorem refinedSuboptGap_nonneg {Block : Type*} [Fintype Block] {dim : Block → Type*}
    [∀ β, Fintype (dim β)] {m : Type*} [Fintype m]
    (S : MultiBlockSDP dim m) (R : Block → ℝ) {X : BlockSymmSpace dim}
    (hX : S.IsPrimalFeasible X) (hR : ∀ β : Block, (X β).toMatrix.trace ≤ R β)
    (y : EuclideanSpace ℝ m) :
    0 ≤ refinedSuboptGap S R X y := by
  rw [refinedSuboptGap_def]
  exact suboptimalityGap_nonneg (inexact_lower_bound S R hX hR y)

/-- Global suboptimality certification guarantee for `refinedSuboptGap` on a chain-sparse POP:
`0 ≤ ξ`, `P.objective zHat - P.optVal ≤ ξ · (1 + |P.objective zHat| + |inexactLowerBound S R y|)`,
and `ξ = 0` certifies global optimality `P.objective zHat = P.optVal`. -/
theorem refinedSuboptGap_pop_guarantee {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ)
    (R : POPBlock P → ℝ)
    (hR : ∀ z : Fin d → ℝ, P.IsFeasible z →
      ∀ β : POPBlock P, ((P.rankOneLift κ z) β).toMatrix.trace ≤ R β)
    {zHat : Fin d → ℝ} (hzHat : P.IsFeasible zHat)
    (y : EuclideanSpace ℝ (POPConstraintIdx P κ)) :
    let S := popToMultiBlockSDP P hN κ hκ
    let ξ := refinedSuboptGap S R (P.rankOneLift κ zHat) y
    0 ≤ ξ ∧
      P.objective zHat - P.optVal ≤
        ξ * (1 + |P.objective zHat| + |inexactLowerBound S R y|) ∧
      (ξ = 0 → P.objective zHat = P.optVal) := by
  intro S ξ
  obtain ⟨hlo, hhi, hobj⟩ := valid_lower_bound_pop P hN κ hκ R hR hzHat y
  have hdenom : 0 < 1 + |P.objective zHat| + |inexactLowerBound S R y| :=
    suboptimalityGap_denom_pos (P.objective zHat) (inexactLowerBound S R y)
  have hξ_eq : ξ =
      (P.objective zHat - inexactLowerBound S R y) /
        (1 + |P.objective zHat| + |inexactLowerBound S R y|) := by
    change refinedSuboptGap S R (P.rankOneLift κ zHat) y = _
    rw [refinedSuboptGap_def, hobj, suboptimalityGap_def]
  have hξ_nn : 0 ≤ ξ := by
    rw [hξ_eq]
    exact div_nonneg (by linarith) hdenom.le
  have hmul : ξ * (1 + |P.objective zHat| + |inexactLowerBound S R y|) =
      P.objective zHat - inexactLowerBound S R y := by
    rw [hξ_eq, div_mul_cancel₀ _ hdenom.ne']
  refine ⟨hξ_nn, ?_, fun h0 ↦ ?_⟩
  · rw [hmul]
    linarith
  · rw [h0, zero_mul] at hmul
    linarith

end RefinedCertificate

end Papers.arxiv_2406_05846
