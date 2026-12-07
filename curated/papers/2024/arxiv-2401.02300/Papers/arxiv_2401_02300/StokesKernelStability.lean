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
public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Continuity, Kernel Characterization, Schur Reduction, and Stability Setup for Discrete Stokes

This module formalizes the first half of Section 3.6.2 (`main.tex:1317–1439`) of
*Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`) under standard Lean axioms (the generalized eigenproblem on `V_G` vs `U`
and `Malkus` inf–sup theorems are formalized in `StokesInfSup.lean`):

1. **Boundedness `μ = 1`** (`main.tex:1324–1340`): `stokesBilin_bounded`.
2. **Exact kernel `ker B = ker Bᵀ` and `L^2_h` splitting** (`main.tex:1346–1364`):
   `stokesKernelVec`, printed discrepancies (`constDh_not_mem_dpTildeSubmodule`,
   `stokesOp_stokesKernelVec_ne_zero`), `eq_smul_stokesKernelVec_of_forall_stokesBilin_left`,
   `eq_smul_stokesKernelVec_of_forall_stokesBilin_right`, `stokesBilinMatrix_mulVec_eq_zero_iff`,
   `stokesBilinMatrix_transpose_mulVec_eq_zero_iff`, and `stokesUProj`.
3. **Inner `sup` reduction and Schur / Lagrangian / Rayleigh errata** (`main.tex:1374–1439`):
   `stokesSchurMatrix` (`R = B M⁻¹ Bᵀ`), `stokesInnerSup_eq_stokesTildeInnerSup`,
   `stokesInnerSup_eq_sqrt_schur`, `lagrangian_printed_stationarity_fails` (`main.tex:1413`), and
   `rayleigh_denominator_typo_fails` (`main.tex:1428`).
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace Matrix MatrixOrder

public section

private lemma l2Inner_neg_left (N : ℕ) (u v : Dh N) : l2Inner N (-u) v = -l2Inner N u v := by
  have heq : -u = (-1 : ℝ) • u := by ext p; simp
  rw [heq, l2Inner_smul_left]; ring

private lemma l2Inner_neg_right (N : ℕ) (u v : Dh N) : l2Inner N u (-v) = -l2Inner N u v := by
  rw [l2Inner_comm, l2Inner_neg_left, l2Inner_comm]

private lemma l2Inner_self_eq_zero_iff {N : ℕ} [NeZero N] (w : Dh N) :
    l2Inner N w w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ l2Inner_zero_left N 0⟩
  rw [l2Inner_def, mul_eq_zero] at hw
  rcases hw with h0 | hsum
  · exact absurd h0 (stepSize_sq_pos N).ne'
  · ext p
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_self_nonneg (w q)).mp hsum p (Finset.mem_univ p))

private lemma stokesL2Inner_add_left (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesL2Inner N (u₁ + u₂) v = stokesL2Inner N u₁ v + stokesL2Inner N u₂ v := by
  rw [stokesL2Inner_def, map_add, stokesRawL2Inner_add_left, stokesL2Inner_def, stokesL2Inner_def]

private lemma stokesL2Inner_add_right (N : ℕ) (u v₁ v₂ : StokesTilde N) :
    stokesL2Inner N u (v₁ + v₂) = stokesL2Inner N u v₁ + stokesL2Inner N u v₂ := by
  rw [stokesL2Inner_comm, stokesL2Inner_add_left, stokesL2Inner_comm N v₁ u,
    stokesL2Inner_comm N v₂ u]

private lemma stokesL2Inner_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N (c • u) v = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_left, stokesL2Inner_def]

private lemma stokesL2Inner_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N u (c • v) = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_right, stokesL2Inner_def]

private lemma stokesL2Inner_zero_left (N : ℕ) (v : StokesTilde N) : stokesL2Inner N 0 v = 0 := by
  rw [stokesL2Inner_def, map_zero, stokesRawL2Inner_zero_left]

private lemma stokesL2Inner_zero_right (N : ℕ) (u : StokesTilde N) : stokesL2Inner N u 0 = 0 := by
  rw [stokesL2Inner_def, map_zero, stokesRawL2Inner_zero_right]

private lemma stokesL2Inner_self_nonneg (N : ℕ) (u : StokesTilde N) :
    0 ≤ stokesL2Inner N u u := by
  rw [stokesL2Inner_def]
  exact stokesRawL2Inner_self_nonneg N u.toRaw

private lemma stokesL2Norm_nonneg (N : ℕ) (u : StokesTilde N) : 0 ≤ stokesL2Norm N u := by
  rw [stokesL2Norm_def]
  exact Real.sqrt_nonneg _

private lemma stokesL2Norm_sq (N : ℕ) (u : StokesTilde N) :
    stokesL2Norm N u ^ 2 = stokesL2Inner N u u := by
  rw [stokesL2Norm_def]
  exact Real.sq_sqrt (stokesL2Inner_self_nonneg N u)

private lemma dotProduct_stokesCoords_basis (N : ℕ) (y : StokesTildeIdx N → ℝ)
    (i : StokesTildeIdx N) :
    y ⬝ᵥ stokesCoords N (stokesTildeBasis N i) = y i := by
  classical
  have hc : stokesCoords N (stokesTildeBasis N i) = Pi.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji; rw [stokesCoords_basis_self, Pi.single_eq_same]
    · rw [stokesCoords_basis_ne N (Ne.symm hji), Pi.single_eq_of_ne hji]
  rw [hc, dotProduct_single, mul_one]

/-! ### 1. Continuity Constant `μ = 1` (`main.tex:1324–1340`) -/

private lemma rawToEuclidean_norm (N : ℕ) (x : StokesRaw N) :
    ‖rawToEuclidean N x‖ = stokesRawL2Norm N x := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_rawToEuclidean,
    stokesRawL2Norm_def]

lemma abs_stokesRawL2Inner_le (N : ℕ) (x y : StokesRaw N) :
    |stokesRawL2Inner N x y| ≤ stokesRawL2Norm N x * stokesRawL2Norm N y := by
  rw [← inner_rawToEuclidean, ← rawToEuclidean_norm N x, ← rawToEuclidean_norm N y]
  exact abs_real_inner_le_norm (rawToEuclidean N x) (rawToEuclidean N y)

/-- Continuity of `stokesBilin` with sharp constant `μ = 1` (`main.tex:1332–1340`). -/
theorem stokesBilin_bounded (N : ℕ) (u v : StokesTilde N) :
    |stokesBilin N u v| ≤ 1 * stokesL2Norm N u * stokesGraphNorm N v := by
  rw [one_mul, stokesBilin_eq_adjoint]
  have hcs := abs_stokesRawL2Inner_le N u.toRaw (stokesAdjointOp N v.toRaw)
  have hu : stokesRawL2Norm N u.toRaw = stokesL2Norm N u := by
    rw [stokesRawL2Norm_def, stokesL2Norm_def, stokesL2Inner_def]
  have hv : stokesRawL2Norm N (stokesAdjointOp N v.toRaw) ≤ stokesGraphNorm N v := by
    rw [stokesRawL2Norm_def, stokesGraphNorm_def, stokesGraphInner_def]
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ stokesL2Inner N v v := stokesL2Inner_self_nonneg N v
    linarith
  have hu_nn : 0 ≤ stokesL2Norm N u := stokesL2Norm_nonneg N u
  exact hcs.trans (by rw [hu]; exact mul_le_mul_of_nonneg_left hv hu_nn)

/-! ### 2. Kernel of `Ã` and `Ã*` and `L^2_h`-Orthogonal Splitting -/

/-- Constant `1` on `Ω_h \ Γ_p`, vanishing on `Γ_p` (`DpTildeIdx` indicator). -/
noncomputable def dpTildeConst (N : ℕ) : Dh N :=
  ⟨fun q ↦ if isPressureBdry N q then 0 else 1⟩

theorem dpTildeConst_def (N : ℕ) :
    dpTildeConst N = ⟨fun q ↦ if isPressureBdry N q then 0 else 1⟩ := by rfl

@[simp]
theorem dpTildeConst_apply (N : ℕ) (q : GridPt N) :
    dpTildeConst N q = if isPressureBdry N q then 0 else 1 := by rfl

lemma dpTildeConst_mem (N : ℕ) : dpTildeConst N ∈ dpTildeSubmodule N := by
  rw [mem_dpTildeSubmodule_iff]
  intro q hq
  simp only [dpTildeConst_apply, hq, ↓reduceIte]

/-- Canonical generator `(0, 0, dpTildeConst N)` spanning `ker B = ker Bᵀ` (`N ≥ 2`). -/
noncomputable def stokesKernelVec (N : ℕ) : StokesTilde N :=
  { s11 := 0, s12 := 0, s21 := 0, s22 := 0, u1 := 0, u2 := 0, p := dpTildeConst N
    s11_mem := (dsigma1Submodule N).zero_mem
    s12_mem := (dsigma2Submodule N).zero_mem
    s21_mem := (dsigma1Submodule N).zero_mem
    s22_mem := (dsigma2Submodule N).zero_mem
    p_mem := dpTildeConst_mem N }

theorem stokesKernelVec_def (N : ℕ) :
    stokesKernelVec N =
      { s11 := 0, s12 := 0, s21 := 0, s22 := 0, u1 := 0, u2 := 0, p := dpTildeConst N
        s11_mem := (dsigma1Submodule N).zero_mem
        s12_mem := (dsigma2Submodule N).zero_mem
        s21_mem := (dsigma1Submodule N).zero_mem
        s22_mem := (dsigma2Submodule N).zero_mem
        p_mem := dpTildeConst_mem N } := by rfl

@[simp] lemma stokesKernelVec_s11 (N : ℕ) : (stokesKernelVec N).s11 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_s12 (N : ℕ) : (stokesKernelVec N).s12 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_s21 (N : ℕ) : (stokesKernelVec N).s21 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_s22 (N : ℕ) : (stokesKernelVec N).s22 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_u1 (N : ℕ) : (stokesKernelVec N).u1 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_u2 (N : ℕ) : (stokesKernelVec N).u2 = 0 := by
  rw [stokesKernelVec_def]
@[simp] lemma stokesKernelVec_p (N : ℕ) : (stokesKernelVec N).p = dpTildeConst N := by
  rw [stokesKernelVec_def]

/-- Anchor pressure index `(1, 1) ∈ DpTildeIdx N` for `2 ≤ N`. -/
def dpIdx11 (N : ℕ) (hN : 2 ≤ N) : DpTildeIdx N :=
  ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), by rw [isPressureBdry_iff]; dsimp; omega⟩

theorem dpIdx11_val (N : ℕ) (hN : 2 ≤ N) :
    (dpIdx11 N hN).1 = (⟨1, by omega⟩, ⟨1, by omega⟩) := by rfl

lemma stokesKernelVec_ne_zero (N : ℕ) (hN : 2 ≤ N) : stokesKernelVec N ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : StokesTilde N ↦ u.p (dpIdx11 N hN).1) h0
  rw [stokesKernelVec_p, dpTildeConst_apply, dpIdx11_val] at hval
  have hnot : ¬ isPressureBdry N (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    rw [isPressureBdry_iff]; dsimp; omega
  simp only [hnot, ↓reduceIte, StokesTilde.zero_p, NumericalAnalysis.DiscreteL2Space.zero_apply,
    one_ne_zero] at hval

/-- **Discrepancy (`main.tex:1354–1356`)**: a nonzero constant grid function `constDh N c`
does not vanish on `Γ_p` (e.g. at `(0, 0)`), hence lies outside `D̃^p_h`. -/
theorem constDh_not_mem_dpTildeSubmodule (N : ℕ) {c : ℝ} (hc : c ≠ 0) :
    constDh N c ∉ dpTildeSubmodule N := by
  intro hmem
  rw [mem_dpTildeSubmodule_iff] at hmem
  have h0 := hmem (0, 0) (by rw [isPressureBdry_iff]; exact Or.inl rfl)
  simp only [constDh_apply] at h0
  exact hc h0

/-- **Discrepancy (`main.tex:1354–1356`)**: even for the sharp boundary-compatible kernel
generator `(0, 0, dpTildeConst N)`, the pointwise strong operator `stokesOp` is nonzero at
`(0, 1)` for `2 ≤ N` (it lies in the kernel of the weak bilinear form `stokesBilin`). -/
theorem stokesOp_stokesKernelVec_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    stokesOp N (stokesKernelVec N).toRaw ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  intro h0
  have hu1 := congrArg (fun r : StokesRaw N ↦ r.u1 (0, ⟨1, by omega⟩)) h0
  simp only [stokesOp_u1, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12, StokesTilde.toRaw_p,
    stokesKernelVec_s11, stokesKernelVec_s12, stokesKernelVec_p, map_zero, add_zero, neg_zero,
    zero_add, StokesRaw.zero_u1, NumericalAnalysis.DiscreteL2Space.zero_apply] at hu1
  have hlt : (0 : Fin (N + 1)).1 < N := by dsimp; omega
  rw [nablaXPos_apply] at hu1
  split_ifs at hu1 with hdummy
  · have hnot : ¬ isPressureBdry N (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      rw [isPressureBdry_iff]; dsimp; omega
    have hbd : isPressureBdry N ((0 : Fin (N + 1)), ⟨1, by omega⟩) := by
      rw [isPressureBdry_iff]; exact Or.inl rfl
    have h01 : (⟨((0 : Fin (N + 1)), (⟨1, by omega⟩ : Fin (N + 1))).1.1 + 1, by omega⟩,
        (⟨1, by omega⟩ : Fin (N + 1))) =
        ((⟨1, by omega⟩, ⟨1, by omega⟩) : GridPt N) := by
      ext <;> simp
    rw [h01] at hu1
    simp only [dpTildeConst_apply, hnot, hbd, ↓reduceIte, sub_zero] at hu1
    have : (1 / stepSize N : ℝ) ≠ 0 := one_div_ne_zero (stepSize_ne_zero N)
    exact this hu1
  · exact absurd hlt hdummy

private lemma nablaXNeg_d0h_eq_zero_of_isPressureBdry {N : ℕ} (v : D0h N) {q : GridPt N}
    (hq : isPressureBdry N q) : nablaXNeg N v.toDh q = 0 := by
  rw [isPressureBdry_iff] at hq
  rcases hq with hx0 | hy0 | ⟨hxN, hyN⟩
  · rw [nablaXNeg_apply]; simp [hx0]
  · have hq0 : q = (q.1, 0) := Prod.ext rfl (Fin.ext hy0)
    rw [hq0, nablaXNeg_apply]
    split_ifs with hgt
    · have h1 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (q.1, 0)).mpr (Or.inr (Or.inr (Or.inl rfl))))
      have h2 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (⟨q.1.1 - 1, by omega⟩, 0)).mpr (Or.inr (Or.inr (Or.inl rfl))))
      simp [D0h.coe_toDh, h1, h2]
    · rfl
  · have hqN : q = (q.1, Fin.last N) := Prod.ext rfl (Fin.ext hyN)
    rw [hqN, nablaXNeg_apply]
    split_ifs with hgt
    · have h1 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (q.1, Fin.last N)).mpr (Or.inr (Or.inr (Or.inr rfl))))
      have h2 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (⟨q.1.1 - 1, by omega⟩, Fin.last N)).mpr
          (Or.inr (Or.inr (Or.inr rfl))))
      simp [D0h.coe_toDh, h1, h2]
    · rfl

private lemma nablaYNeg_d0h_eq_zero_of_isPressureBdry {N : ℕ} (v : D0h N) {q : GridPt N}
    (hq : isPressureBdry N q) : nablaYNeg N v.toDh q = 0 := by
  rw [isPressureBdry_iff] at hq
  rcases hq with hx0 | hy0 | ⟨hxN, hyN⟩
  · have hq0 : q = (0, q.2) := Prod.ext (Fin.ext hx0) rfl
    rw [hq0, nablaYNeg_apply]
    split_ifs with hgt
    · have h1 := v.eq_zero_of_isBoundaryIdx ((isBoundaryIdx_iff N (0, q.2)).mpr (Or.inl rfl))
      have h2 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (0, ⟨q.2.1 - 1, by omega⟩)).mpr (Or.inl rfl))
      simp [D0h.coe_toDh, h1, h2]
    · rfl
  · rw [nablaYNeg_apply]; simp [hy0]
  · have hqN : q = (Fin.last N, q.2) := Prod.ext (Fin.ext hxN) rfl
    rw [hqN, nablaYNeg_apply]
    split_ifs with hgt
    · have h1 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (Fin.last N, q.2)).mpr (Or.inr (Or.inl rfl)))
      have h2 := v.eq_zero_of_isBoundaryIdx
        ((isBoundaryIdx_iff N (Fin.last N, ⟨q.2.1 - 1, by omega⟩)).mpr (Or.inr (Or.inl rfl)))
      simp [D0h.coe_toDh, h1, h2]
    · rfl

private lemma nablaXPos_constDh (N : ℕ) (c : ℝ) : nablaXPos N (constDh N c) = 0 := by
  ext p
  rw [nablaXPos_apply]
  split_ifs <;> simp

private lemma nablaYPos_constDh (N : ℕ) (c : ℝ) : nablaYPos N (constDh N c) = 0 := by
  ext p
  rw [nablaYPos_apply]
  split_ifs <;> simp

private lemma l2Inner_dpTildeConst_nablaXNeg (N : ℕ) (v : D0h N) :
    l2Inner N (dpTildeConst N) (nablaXNeg N v.toDh) = 0 := by
  have hconst : l2Inner N (constDh N 1) (nablaXNeg N v.toDh) = 0 := by
    have h := l2Inner_nablaXPos_d0h_right N (constDh N 1) v
    rw [nablaXPos_constDh, l2Inner_zero_left] at h
    linarith
  rw [← hconst, l2Inner_def, l2Inner_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : isPressureBdry N q
  · rw [nablaXNeg_d0h_eq_zero_of_isPressureBdry v hq, mul_zero, mul_zero]
  · simp only [dpTildeConst_apply, hq, ↓reduceIte, constDh_apply]

private lemma l2Inner_dpTildeConst_nablaYNeg (N : ℕ) (v : D0h N) :
    l2Inner N (dpTildeConst N) (nablaYNeg N v.toDh) = 0 := by
  have hconst : l2Inner N (constDh N 1) (nablaYNeg N v.toDh) = 0 := by
    have h := l2Inner_nablaYPos_d0h_right N (constDh N 1) v
    rw [nablaYPos_constDh, l2Inner_zero_left] at h
    linarith
  rw [← hconst, l2Inner_def, l2Inner_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : isPressureBdry N q
  · rw [nablaYNeg_d0h_eq_zero_of_isPressureBdry v hq, mul_zero, mul_zero]
  · simp only [dpTildeConst_apply, hq, ↓reduceIte, constDh_apply]

theorem stokesBilin_stokesKernelVec_left (N : ℕ) (v : StokesTilde N) :
    stokesBilin N (stokesKernelVec N) v = 0 := by
  rw [stokesBilin_eq_expanded]
  simp only [stokesKernelVec_s11, stokesKernelVec_s12, stokesKernelVec_s21, stokesKernelVec_s22,
    stokesKernelVec_u1, stokesKernelVec_u2, stokesKernelVec_p, D0h.toDh_zero, map_zero,
    add_zero, neg_zero, zero_add, sub_zero, l2Inner_zero_left]
  rw [l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right,
    l2Inner_dpTildeConst_nablaXNeg, l2Inner_dpTildeConst_nablaYNeg]
  ring

theorem stokesBilin_stokesKernelVec_right (N : ℕ) (u : StokesTilde N) :
    stokesBilin N u (stokesKernelVec N) = 0 := by
  rw [stokesBilin_eq_expanded]
  simp only [stokesKernelVec_s11, stokesKernelVec_s12, stokesKernelVec_s21, stokesKernelVec_s22,
    stokesKernelVec_u1, stokesKernelVec_u2, stokesKernelVec_p, D0h.toDh_zero, l2Inner_zero_right,
    zero_add, add_zero]
  rw [l2Inner_add_left, l2Inner_comm N (nablaXNeg N u.u1.toDh),
    l2Inner_comm N (nablaYNeg N u.u2.toDh), l2Inner_dpTildeConst_nablaXNeg,
    l2Inner_dpTildeConst_nablaYNeg, add_zero]

theorem stokesBilinMatrix_mulVec_kernel (N : ℕ) :
    stokesBilinMatrix N *ᵥ stokesCoords N (stokesKernelVec N) = 0 := by
  ext i
  have heq : (stokesBilinMatrix N *ᵥ stokesCoords N (stokesKernelVec N)) i =
      stokesBilin N (stokesKernelVec N) (stokesTildeBasis N i) := by
    rw [← stokesBilin_eq_dotProduct N (stokesKernelVec N) (stokesTildeBasis N i),
      dotProduct_comm, dotProduct_stokesCoords_basis]
  rw [heq, stokesBilin_stokesKernelVec_left, Pi.zero_apply]

theorem stokesBilinMatrix_transpose_mulVec_kernel (N : ℕ) :
    (stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N (stokesKernelVec N) = 0 := by
  ext i
  have heq : ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N (stokesKernelVec N)) i =
      stokesBilin N (stokesTildeBasis N i) (stokesKernelVec N) := by
    rw [← stokesBilin_eq_dotProduct N (stokesTildeBasis N i) (stokesKernelVec N),
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_stokesCoords_basis]
  rw [heq, stokesBilin_stokesKernelVec_right, Pi.zero_apply]

private lemma nablaXNeg_d0h_mem_dsigma1 {N : ℕ} (u : D0h N) :
    nablaXNeg N u.toDh ∈ dsigma1Submodule N := by
  rw [mem_dsigma1Submodule_iff]
  intro p hp
  rw [isSigma1Bdry_iff] at hp
  rw [nablaXNeg_apply]; simp [hp]

private lemma nablaYNeg_d0h_mem_dsigma2 {N : ℕ} (u : D0h N) :
    nablaYNeg N u.toDh ∈ dsigma2Submodule N := by
  rw [mem_dsigma2Submodule_iff]
  intro p hp
  rw [isSigma2Bdry_iff] at hp
  rw [nablaYNeg_apply]; simp [hp]

private lemma eq_zero_of_nabla_pos_zero {N : ℕ} [NeZero N] {u : D0h N}
    (hx : nablaXNeg N u.toDh = 0) (hy : nablaYNeg N u.toDh = 0) : u = 0 := by
  have hgn : gradInner N u.toDh u.toDh = 0 := by
    rw [gradInner_eq_neg, hx, hy, l2Inner_zero_left, add_zero]
  exact (D0h.gradInner_self_eq_zero_iff u).mp hgn

private lemma dpTilde_eq_smul_dpTildeConst_of_nablaPos_interior {N : ℕ} (hN : 2 ≤ N)
    {p : Dh N} (hp : p ∈ dpTildeSubmodule N)
    (hx : ∀ q : InteriorPt N, nablaXPos N p (interiorToGrid N q) = 0)
    (hy : ∀ q : InteriorPt N, nablaYPos N p (interiorToGrid N q) = 0) :
    ∃ c : ℝ, p = c • dpTildeConst N := by
  have : NeZero N := ⟨by omega⟩
  have hh := stepSize_ne_zero N
  let c : ℝ := p (dpIdx11 N hN).1
  refine ⟨c, ?_⟩
  have hx_step : ∀ (i j : ℕ) (hi0 : 0 < i) (hiN : i < N) (hj0 : 0 < j) (hjN : j < N),
      p (⟨i + 1, by omega⟩, ⟨j, by omega⟩) = p (⟨i, by omega⟩, ⟨j, by omega⟩) := by
    intro i j hi0 hiN hj0 hjN
    let q : InteriorPt N := (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
    have hxq := hx q
    have hlt : (interiorToGrid N q).1.1 < N := by
      simp only [q, interiorToGrid_fst]; omega
    rw [nablaXPos_apply] at hxq
    simp only [hlt, ↓reduceDIte, div_eq_zero_iff] at hxq
    have hsub : p (⟨(interiorToGrid N q).1.1 + 1, by omega⟩, (interiorToGrid N q).2) -
        p (interiorToGrid N q) = 0 := hxq.resolve_right hh
    have h1 : (⟨(interiorToGrid N q).1.1 + 1, by omega⟩, (interiorToGrid N q).2) =
        ((⟨i + 1, by omega⟩, ⟨j, by omega⟩) : GridPt N) := by
      ext <;> simp only [q, interiorToGrid_fst, interiorToGrid_snd] <;> omega
    have h2 : interiorToGrid N q = ((⟨i, by omega⟩, ⟨j, by omega⟩) : GridPt N) := by
      ext <;> simp only [q, interiorToGrid_fst, interiorToGrid_snd] <;> omega
    rw [h1, h2] at hsub
    linarith
  have hy_step : ∀ (i j : ℕ) (hi0 : 0 < i) (hiN : i < N) (hj0 : 0 < j) (hjN : j < N),
      p (⟨i, by omega⟩, ⟨j + 1, by omega⟩) = p (⟨i, by omega⟩, ⟨j, by omega⟩) := by
    intro i j hi0 hiN hj0 hjN
    let q : InteriorPt N := (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
    have hyq := hy q
    have hlt : (interiorToGrid N q).2.1 < N := by
      simp only [q, interiorToGrid_snd]; omega
    rw [nablaYPos_apply] at hyq
    simp only [hlt, ↓reduceDIte, div_eq_zero_iff] at hyq
    have hsub : p ((interiorToGrid N q).1, ⟨(interiorToGrid N q).2.1 + 1, by omega⟩) -
        p (interiorToGrid N q) = 0 := hyq.resolve_right hh
    have h1 : ((interiorToGrid N q).1, ⟨(interiorToGrid N q).2.1 + 1, by omega⟩) =
        ((⟨i, by omega⟩, ⟨j + 1, by omega⟩) : GridPt N) := by
      ext <;> simp only [q, interiorToGrid_fst, interiorToGrid_snd] <;> omega
    have h2 : interiorToGrid N q = ((⟨i, by omega⟩, ⟨j, by omega⟩) : GridPt N) := by
      ext <;> simp only [q, interiorToGrid_fst, interiorToGrid_snd] <;> omega
    rw [h1, h2] at hsub
    linarith
  have hcol1 : ∀ i : ℕ, 0 < i → ∀ hi : i < N,
      p (⟨i, by omega⟩, ⟨1, by omega⟩) = c := by
    intro i hi0 hiN
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; dsimp only [c]; rw [dpIdx11_val]
      · have hk0 : 0 < k := by omega
        have hkN : k < N := by omega
        rw [hx_step k 1 hk0 hkN (by omega) hN, ih hk0 hkN]
  have hint : ∀ (i j : ℕ) (hi0 : 0 < i) (hiN : i < N) (hj0 : 0 < j) (hjN : j < N),
      p (⟨i, by omega⟩, ⟨j, by omega⟩) = c := by
    intro i j hi0 hiN hj0 hjN
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact hcol1 i hi0 hiN
      · have hk0 : 0 < k := by omega
        have hkN : k < N := by omega
        rw [hy_step i k hi0 hiN hk0 hkN, ih hk0 hkN]
  ext r
  rw [NumericalAnalysis.DiscreteL2Space.smul_apply, dpTildeConst_apply]
  by_cases hr : isPressureBdry N r
  · rw [mem_dpTildeSubmodule_iff] at hp
    simp only [hr, ↓reduceIte, mul_zero, hp r hr]
  · simp only [hr, ↓reduceIte, mul_one]
    rw [isPressureBdry_iff] at hr
    have hi0 : 0 < r.1.1 := by omega
    have hj0 : 0 < r.2.1 := by omega
    have hiLe : r.1.1 ≤ N := Nat.lt_succ_iff.mp r.1.2
    have hjLe : r.2.1 ≤ N := Nat.lt_succ_iff.mp r.2.2
    have hr_eq : (⟨r.1.1, by omega⟩, ⟨r.2.1, by omega⟩) = r := by ext <;> rfl
    by_cases hiN : r.1.1 < N
    · by_cases hjN : r.2.1 < N
      · rw [← hr_eq]; exact hint r.1.1 r.2.1 hi0 hiN hj0 hjN
      · have hjEq : r.2.1 = N := by omega
        have hstep := hy_step r.1.1 (N - 1) hi0 hiN (by omega) (by omega)
        have hsub : (⟨r.1.1, by omega⟩, ⟨N - 1 + 1, by omega⟩) = r := by
          ext <;> [rfl; (dsimp; omega)]
        rw [← hsub, hstep]
        exact hint r.1.1 (N - 1) hi0 hiN (by omega) (by omega)
    · have hiEq : r.1.1 = N := by omega
      have hjN : r.2.1 < N := by omega
      have hstep := hx_step (N - 1) r.2.1 (by omega) (by omega) hj0 hjN
      have hsub : (⟨N - 1 + 1, by omega⟩, ⟨r.2.1, by omega⟩) = r := by
        ext <;> [(dsimp; omega); rfl]
      rw [← hsub, hstep]
      exact hint (N - 1) r.2.1 (by omega) (by omega) hj0 hjN

theorem eq_smul_stokesKernelVec_of_forall_stokesBilin_left (N : ℕ) (hN : 2 ≤ N)
    {u : StokesTilde N} (hu : ∀ v : StokesTilde N, stokesBilin N u v = 0) :
    ∃ c : ℝ, u = c • stokesKernelVec N := by
  have : NeZero N := ⟨by omega⟩
  let w11 : Dh N := u.s11 - nablaXNeg N u.u1.toDh
  let w12 : Dh N := u.s12 - nablaYNeg N u.u1.toDh
  let w21 : Dh N := u.s21 - nablaXNeg N u.u2.toDh
  let w22 : Dh N := u.s22 - nablaYNeg N u.u2.toDh
  have hw11_mem : w11 ∈ dsigma1Submodule N :=
    (dsigma1Submodule N).sub_mem u.s11_mem (nablaXNeg_d0h_mem_dsigma1 u.u1)
  have hw12_mem : w12 ∈ dsigma2Submodule N :=
    (dsigma2Submodule N).sub_mem u.s12_mem (nablaYNeg_d0h_mem_dsigma2 u.u1)
  have hw21_mem : w21 ∈ dsigma1Submodule N :=
    (dsigma1Submodule N).sub_mem u.s21_mem (nablaXNeg_d0h_mem_dsigma1 u.u2)
  have hw22_mem : w22 ∈ dsigma2Submodule N :=
    (dsigma2Submodule N).sub_mem u.s22_mem (nablaYNeg_d0h_mem_dsigma2 u.u2)
  let vs : StokesTilde N :=
    ⟨w11, w12, w21, w22, 0, 0, 0, hw11_mem, hw12_mem, hw21_mem, hw22_mem,
      (dpTildeSubmodule N).zero_mem⟩
  have hvs := hu vs
  rw [stokesBilin_eq_expanded] at hvs
  simp only [vs, D0h.toDh_zero, l2Inner_zero_right, add_zero, zero_add] at hvs
  have hn11 := l2Inner_self_nonneg N w11; have hn12 := l2Inner_self_nonneg N w12
  have hn21 := l2Inner_self_nonneg N w21; have hn22 := l2Inner_self_nonneg N w22
  have hs11 : u.s11 = nablaXNeg N u.u1.toDh :=
    sub_eq_zero.mp ((l2Inner_self_eq_zero_iff w11).mp (by linarith))
  have hs12 : u.s12 = nablaYNeg N u.u1.toDh :=
    sub_eq_zero.mp ((l2Inner_self_eq_zero_iff w12).mp (by linarith))
  have hs21 : u.s21 = nablaXNeg N u.u2.toDh :=
    sub_eq_zero.mp ((l2Inner_self_eq_zero_iff w21).mp (by linarith))
  have hs22 : u.s22 = nablaYNeg N u.u2.toDh :=
    sub_eq_zero.mp ((l2Inner_self_eq_zero_iff w22).mp (by linarith))
  let vp : StokesTilde N :=
    ⟨0, 0, 0, 0, 0, 0, u.p, (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem, u.p_mem⟩
  have hvp := hu vp
  rw [stokesBilin_eq_expanded] at hvp
  simp only [vp, D0h.toDh_zero, l2Inner_zero_right, add_zero, zero_add] at hvp
  let vu : StokesTilde N :=
    ⟨0, 0, 0, 0, u.u1, u.u2, 0, (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dpTildeSubmodule N).zero_mem⟩
  have hvu := hu vu
  rw [stokesBilin_eq_expanded] at hvu
  simp only [vu, l2Inner_zero_right, add_zero] at hvu
  rw [l2Inner_add_left, l2Inner_add_left, l2Inner_neg_left, l2Inner_neg_left, l2Inner_add_left,
    l2Inner_add_left] at hvu
  simp_rw [l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right] at hvu
  rw [← hs11, ← hs12, ← hs21, ← hs22] at hvu
  have hdiv :
      l2Inner N u.p u.s11 + l2Inner N u.p u.s22 = 0 := by
    rw [hs11, hs22, ← l2Inner_add_right, l2Inner_comm]; exact hvp
  have hz11 := l2Inner_self_nonneg N u.s11; have hz12 := l2Inner_self_nonneg N u.s12
  have hz21 := l2Inner_self_nonneg N u.s21; have hz22 := l2Inner_self_nonneg N u.s22
  have hu_s11 : u.s11 = 0 := (l2Inner_self_eq_zero_iff u.s11).mp (by linarith)
  have hu_s12 : u.s12 = 0 := (l2Inner_self_eq_zero_iff u.s12).mp (by linarith)
  have hu_s21 : u.s21 = 0 := (l2Inner_self_eq_zero_iff u.s21).mp (by linarith)
  have hu_s22 : u.s22 = 0 := (l2Inner_self_eq_zero_iff u.s22).mp (by linarith)
  have hu1 : u.u1 = 0 := eq_zero_of_nabla_pos_zero
    (by rw [← hs11, hu_s11]) (by rw [← hs12, hu_s12])
  have hu2 : u.u2 = 0 := eq_zero_of_nabla_pos_zero
    (by rw [← hs21, hu_s21]) (by rw [← hs22, hu_s22])
  have hpx : ∀ q : InteriorPt N, nablaXPos N u.p (interiorToGrid N q) = 0 := fun q ↦ by
    have hq := hu (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inl q))))
    rw [stokesBilin_def, stokesTildeBasis_u1] at hq
    simp only [stokesRawL2Inner_def, stokesOp_u1, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
      StokesTilde.toRaw_p, hu_s11, hu_s12, map_zero, add_zero, neg_zero, zero_add,
      l2Inner_zero_right, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_delta_right] at hq
    exact (mul_eq_zero.mp (by linarith)).resolve_left (stepSize_sq_pos N).ne'
  have hpy : ∀ q : InteriorPt N, nablaYPos N u.p (interiorToGrid N q) = 0 := fun q ↦ by
    have hq := hu (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inr q))))
    rw [stokesBilin_def, stokesTildeBasis_u2] at hq
    simp only [stokesRawL2Inner_def, stokesOp_u2, StokesTilde.toRaw_s21, StokesTilde.toRaw_s22,
      StokesTilde.toRaw_p, hu_s21, hu_s22, map_zero, add_zero, neg_zero, zero_add,
      l2Inner_zero_right, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_delta_right] at hq
    exact (mul_eq_zero.mp (by linarith)).resolve_left (stepSize_sq_pos N).ne'
  obtain ⟨c, hpc⟩ := dpTilde_eq_smul_dpTildeConst_of_nablaPos_interior hN u.p_mem hpx hpy
  refine ⟨c, StokesTilde.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [hu_s11]
  · simp [hu_s12]
  · simp [hu_s21]
  · simp [hu_s22]
  · simp [hu1]
  · simp [hu2]
  · simpa using hpc

theorem eq_smul_stokesKernelVec_of_forall_stokesBilin_right (N : ℕ) (hN : 2 ≤ N)
    {u : StokesTilde N} (hu : ∀ v : StokesTilde N, stokesBilin N v u = 0) :
    ∃ c : ℝ, u = c • stokesKernelVec N := by
  have : NeZero N := ⟨by omega⟩
  let w11 : Dh N := u.s11 + nablaXNeg N u.u1.toDh
  let w12 : Dh N := u.s12 + nablaYNeg N u.u1.toDh
  let w21 : Dh N := u.s21 + nablaXNeg N u.u2.toDh
  let w22 : Dh N := u.s22 + nablaYNeg N u.u2.toDh
  have hw11_mem : w11 ∈ dsigma1Submodule N :=
    (dsigma1Submodule N).add_mem u.s11_mem (nablaXNeg_d0h_mem_dsigma1 u.u1)
  have hw12_mem : w12 ∈ dsigma2Submodule N :=
    (dsigma2Submodule N).add_mem u.s12_mem (nablaYNeg_d0h_mem_dsigma2 u.u1)
  have hw21_mem : w21 ∈ dsigma1Submodule N :=
    (dsigma1Submodule N).add_mem u.s21_mem (nablaXNeg_d0h_mem_dsigma1 u.u2)
  have hw22_mem : w22 ∈ dsigma2Submodule N :=
    (dsigma2Submodule N).add_mem u.s22_mem (nablaYNeg_d0h_mem_dsigma2 u.u2)
  let vs : StokesTilde N :=
    ⟨w11, w12, w21, w22, 0, 0, 0, hw11_mem, hw12_mem, hw21_mem, hw22_mem,
      (dpTildeSubmodule N).zero_mem⟩
  have hvs := hu vs
  rw [stokesBilin_eq_adjoint] at hvs
  simp only [vs, stokesRawL2Inner_def, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p, D0h.toDh_zero, l2Inner_zero_left, add_zero, stokesAdjointOp_s11,
    stokesAdjointOp_s12, stokesAdjointOp_s21, stokesAdjointOp_s22] at hvs
  have hn11 := l2Inner_self_nonneg N w11; have hn12 := l2Inner_self_nonneg N w12
  have hn21 := l2Inner_self_nonneg N w21; have hn22 := l2Inner_self_nonneg N w22
  have hs11 : u.s11 = -nablaXNeg N u.u1.toDh :=
    eq_neg_of_add_eq_zero_left ((l2Inner_self_eq_zero_iff w11).mp (by linarith))
  have hs12 : u.s12 = -nablaYNeg N u.u1.toDh :=
    eq_neg_of_add_eq_zero_left ((l2Inner_self_eq_zero_iff w12).mp (by linarith))
  have hs21 : u.s21 = -nablaXNeg N u.u2.toDh :=
    eq_neg_of_add_eq_zero_left ((l2Inner_self_eq_zero_iff w21).mp (by linarith))
  have hs22 : u.s22 = -nablaYNeg N u.u2.toDh :=
    eq_neg_of_add_eq_zero_left ((l2Inner_self_eq_zero_iff w22).mp (by linarith))
  let vp : StokesTilde N :=
    ⟨0, 0, 0, 0, 0, 0, u.p, (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem, u.p_mem⟩
  have hvp := hu vp
  rw [stokesBilin_eq_adjoint] at hvp
  simp only [vp, stokesRawL2Inner_def, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p, D0h.toDh_zero, l2Inner_zero_left, zero_add, stokesAdjointOp_p] at hvp
  let vu : StokesTilde N :=
    ⟨0, 0, 0, 0, u.u1, u.u2, 0, (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dsigma1Submodule N).zero_mem, (dsigma2Submodule N).zero_mem,
      (dpTildeSubmodule N).zero_mem⟩
  have hvu := hu vu
  rw [stokesBilin_eq_adjoint] at hvu
  simp only [vu, stokesRawL2Inner_def, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
    StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
    StokesTilde.toRaw_p, l2Inner_zero_left, zero_add, add_zero, stokesAdjointOp_u1,
    stokesAdjointOp_u2] at hvu
  have hdiv :
      l2Inner N (nablaXNeg N u.u1.toDh) u.p + l2Inner N (nablaYNeg N u.u2.toDh) u.p = 0 := by
    rw [l2Inner_neg_right, l2Inner_add_right, l2Inner_comm N u.p, l2Inner_comm N u.p] at hvp
    linarith
  have h_ibp1 : l2Inner N u.u1.toDh (nablaXPos N u.s11 + nablaYPos N u.s12 - nablaXPos N u.p) =
      -l2Inner N (nablaXNeg N u.u1.toDh) u.s11 - l2Inner N (nablaYNeg N u.u1.toDh) u.s12 +
        l2Inner N (nablaXNeg N u.u1.toDh) u.p := by
    rw [l2Inner_sub_right, l2Inner_add_right, l2Inner_comm N u.u1.toDh (nablaXPos N u.s11),
      l2Inner_comm N u.u1.toDh (nablaYPos N u.s12), l2Inner_comm N u.u1.toDh (nablaXPos N u.p),
      l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right, l2Inner_nablaXPos_d0h_right,
      l2Inner_comm N u.s11, l2Inner_comm N u.s12, l2Inner_comm N u.p]
    ring
  have h_ibp2 : l2Inner N u.u2.toDh (nablaXPos N u.s21 + nablaYPos N u.s22 - nablaYPos N u.p) =
      -l2Inner N (nablaXNeg N u.u2.toDh) u.s21 - l2Inner N (nablaYNeg N u.u2.toDh) u.s22 +
        l2Inner N (nablaYNeg N u.u2.toDh) u.p := by
    rw [l2Inner_sub_right, l2Inner_add_right, l2Inner_comm N u.u2.toDh (nablaXPos N u.s21),
      l2Inner_comm N u.u2.toDh (nablaYPos N u.s22), l2Inner_comm N u.u2.toDh (nablaYPos N u.p),
      l2Inner_nablaXPos_d0h_right, l2Inner_nablaYPos_d0h_right, l2Inner_nablaYPos_d0h_right,
      l2Inner_comm N u.s21, l2Inner_comm N u.s22, l2Inner_comm N u.p]
    ring
  rw [h_ibp1, h_ibp2] at hvu
  have h_s11_sq : -l2Inner N (nablaXNeg N u.u1.toDh) u.s11 = l2Inner N u.s11 u.s11 := by
    rw [hs11, l2Inner_neg_left, l2Inner_neg_right]
  have h_s12_sq : -l2Inner N (nablaYNeg N u.u1.toDh) u.s12 = l2Inner N u.s12 u.s12 := by
    rw [hs12, l2Inner_neg_left, l2Inner_neg_right]
  have h_s21_sq : -l2Inner N (nablaXNeg N u.u2.toDh) u.s21 = l2Inner N u.s21 u.s21 := by
    rw [hs21, l2Inner_neg_left, l2Inner_neg_right]
  have h_s22_sq : -l2Inner N (nablaYNeg N u.u2.toDh) u.s22 = l2Inner N u.s22 u.s22 := by
    rw [hs22, l2Inner_neg_left, l2Inner_neg_right]
  have hsum_sq : l2Inner N u.s11 u.s11 + l2Inner N u.s12 u.s12 +
      l2Inner N u.s21 u.s21 + l2Inner N u.s22 u.s22 = 0 := by linarith
  have hz11 := l2Inner_self_nonneg N u.s11; have hz12 := l2Inner_self_nonneg N u.s12
  have hz21 := l2Inner_self_nonneg N u.s21; have hz22 := l2Inner_self_nonneg N u.s22
  have hu_s11 : u.s11 = 0 := (l2Inner_self_eq_zero_iff u.s11).mp (by linarith)
  have hu_s12 : u.s12 = 0 := (l2Inner_self_eq_zero_iff u.s12).mp (by linarith)
  have hu_s21 : u.s21 = 0 := (l2Inner_self_eq_zero_iff u.s21).mp (by linarith)
  have hu_s22 : u.s22 = 0 := (l2Inner_self_eq_zero_iff u.s22).mp (by linarith)
  have hu1 : u.u1 = 0 := eq_zero_of_nabla_pos_zero
    (by have := hs11; rw [hu_s11] at this; exact (neg_eq_zero.mp this.symm))
    (by have := hs12; rw [hu_s12] at this; exact (neg_eq_zero.mp this.symm))
  have hu2 : u.u2 = 0 := eq_zero_of_nabla_pos_zero
    (by have := hs21; rw [hu_s21] at this; exact (neg_eq_zero.mp this.symm))
    (by have := hs22; rw [hu_s22] at this; exact (neg_eq_zero.mp this.symm))
  have hpx : ∀ q : InteriorPt N, nablaXPos N u.p (interiorToGrid N q) = 0 := fun q ↦ by
    have hq := hu (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inl q))))
    rw [stokesBilin_eq_adjoint, stokesTildeBasis_u1] at hq
    simp only [stokesRawL2Inner_def, stokesAdjointOp_u1, StokesTilde.toRaw_s11,
      StokesTilde.toRaw_s12, StokesTilde.toRaw_p, hu_s11, hu_s12, map_zero, add_zero, zero_sub,
      l2Inner_zero_left, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_neg_right,
      l2Inner_delta_left] at hq
    exact (mul_eq_zero.mp (by linarith)).resolve_left (stepSize_sq_pos N).ne'
  have hpy : ∀ q : InteriorPt N, nablaYPos N u.p (interiorToGrid N q) = 0 := fun q ↦ by
    have hq := hu (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inr q))))
    rw [stokesBilin_eq_adjoint, stokesTildeBasis_u2] at hq
    simp only [stokesRawL2Inner_def, stokesAdjointOp_u2, StokesTilde.toRaw_s21,
      StokesTilde.toRaw_s22, StokesTilde.toRaw_p, hu_s21, hu_s22, map_zero, add_zero, zero_sub,
      l2Inner_zero_left, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_neg_right,
      l2Inner_delta_left] at hq
    exact (mul_eq_zero.mp (by linarith)).resolve_left (stepSize_sq_pos N).ne'
  obtain ⟨c, hpc⟩ := dpTilde_eq_smul_dpTildeConst_of_nablaPos_interior hN u.p_mem hpx hpy
  refine ⟨c, StokesTilde.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [hu_s11]
  · simp [hu_s12]
  · simp [hu_s21]
  · simp [hu_s22]
  · simp [hu1]
  · simp [hu2]
  · simpa using hpc

theorem stokesBilinMatrix_mulVec_eq_zero_iff (N : ℕ) (hN : 2 ≤ N)
    {x : StokesTildeIdx N → ℝ} :
    stokesBilinMatrix N *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • stokesCoords N (stokesKernelVec N) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let u : StokesTilde N := (stokesCoords N).symm x
    have hux : stokesCoords N u = x := (stokesCoords N).apply_symm_apply x
    have hu : ∀ v : StokesTilde N, stokesBilin N u v = 0 := fun v ↦ by
      rw [← stokesBilin_eq_dotProduct, hux, hx, dotProduct_zero]
    obtain ⟨c, huc⟩ := eq_smul_stokesKernelVec_of_forall_stokesBilin_left N hN hu
    rw [huc, map_smul] at hux
    exact ⟨c, hux.symm⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, stokesBilinMatrix_mulVec_kernel, smul_zero]

theorem stokesBilinMatrix_transpose_mulVec_eq_zero_iff (N : ℕ) (hN : 2 ≤ N)
    {x : StokesTildeIdx N → ℝ} :
    (stokesBilinMatrix N)ᵀ *ᵥ x = 0 ↔
      ∃ c : ℝ, x = c • stokesCoords N (stokesKernelVec N) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let u : StokesTilde N := (stokesCoords N).symm x
    have hux : stokesCoords N u = x := (stokesCoords N).apply_symm_apply x
    have hu : ∀ v : StokesTilde N, stokesBilin N v u = 0 := fun v ↦ by
      rw [← stokesBilin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hux, hx, zero_dotProduct]
    obtain ⟨c, huc⟩ := eq_smul_stokesKernelVec_of_forall_stokesBilin_right N hN hu
    rw [huc, map_smul] at hux
    exact ⟨c, hux.symm⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, stokesBilinMatrix_transpose_mulVec_kernel, smul_zero]

theorem stokesL2Inner_stokesKernelVec_left (N : ℕ) (u : StokesTilde N) :
    stokesL2Inner N u (stokesKernelVec N) = l2Inner N u.p (constDh N 1) := by
  simp only [stokesL2Inner_def, stokesRawL2Inner_def, StokesTilde.toRaw_s11,
    StokesTilde.toRaw_s12, StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1,
    StokesTilde.toRaw_u2, StokesTilde.toRaw_p, stokesKernelVec_s11, stokesKernelVec_s12,
    stokesKernelVec_s21, stokesKernelVec_s22, stokesKernelVec_u1, stokesKernelVec_u2,
    stokesKernelVec_p, D0h.toDh_zero, l2Inner_zero_right, zero_add]
  rw [l2Inner_def, l2Inner_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : isPressureBdry N q
  · rw [(mem_dpTildeSubmodule_iff.mp u.p_mem) q hq, zero_mul, zero_mul]
  · simp only [dpTildeConst_apply, hq, ↓reduceIte, constDh_apply]

theorem stokesL2Inner_stokesKernelVec_self (N : ℕ) :
    stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N) =
      (N ^ 2 - 1 : ℕ) * stepSize N ^ 2 := by
  rw [stokesL2Inner_stokesKernelVec_left, stokesKernelVec_p, l2Inner_def]
  have hsum : ∑ q : GridPt N, dpTildeConst N q * constDh N 1 q =
      ∑ q : GridPt N, if ¬ isPressureBdry N q then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : isPressureBdry N q <;>
      simp only [dpTildeConst_apply, constDh_apply, hq, ↓reduceIte, not_true_eq_false,
        not_false_eq_true, mul_one]
  rw [hsum, Finset.sum_boole, mul_comm]
  congr 1
  have hcard : Fintype.card (DpTildeIdx N) =
      (Finset.univ.filter fun q : GridPt N ↦ ¬ isPressureBdry N q).card :=
    Fintype.card_subtype _
  have hdp : Fintype.card (DpTildeIdx N) = N ^ 2 - 1 := by
    have hft := finrank_stokesTilde N
    rw [(stokesTildeToFunEquiv N).finrank_eq, Module.finrank_fintype_fun_eq_card] at hft
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hft
    have h4 : N * (N + 1) + (N + 1) * N + (N * (N + 1) + (N + 1) * N) = 4 * N * (N + 1) := by
      ring
    have h2 : (N - 1) * (N - 1) + (N - 1) * (N - 1) = 2 * (N - 1) ^ 2 := by ring
    omega
  rw [← hcard, hdp]

theorem stokesL2Inner_stokesKernelVec_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N) := by
  have : NeZero N := ⟨by omega⟩
  rw [stokesL2Inner_stokesKernelVec_self]
  have h1 : 0 < N ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  exact mul_pos (Nat.cast_pos.mpr h1) (stepSize_sq_pos N)

/-- Exact `L^2_h` orthogonal complement characterization: `U = (ker B)^⊥_U` (`main.tex:1360`). -/
theorem mem_stokesUSubmodule_iff_stokesL2Inner_kernel (N : ℕ) {u : StokesTilde N} :
    u ∈ stokesUSubmodule N ↔ stokesL2Inner N u (stokesKernelVec N) = 0 := by
  rw [mem_stokesUSubmodule_iff, stokesL2Inner_stokesKernelVec_left]

/-- `L^2_h`-orthogonal projection of `StokesTilde N` onto `stokesUSubmodule N`. -/
noncomputable def stokesUProj (N : ℕ) : StokesTilde N →ₗ[ℝ] StokesTilde N where
  toFun u :=
    let k := stokesKernelVec N
    u - (stokesL2Inner N u k / stokesL2Inner N k k) • k
  map_add' u v := by
    simp only [stokesL2Inner_add_left, add_div, add_smul]
    abel
  map_smul' c u := by
    simp only [stokesL2Inner_smul_left, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub]

theorem stokesUProj_def (N : ℕ) (u : StokesTilde N) :
    stokesUProj N u =
      u - (stokesL2Inner N u (stokesKernelVec N) /
        stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N)) • stokesKernelVec N := by rfl

theorem stokesUProj_mem_stokesUSubmodule (N : ℕ) (hN : 2 ≤ N) (u : StokesTilde N) :
    stokesUProj N u ∈ stokesUSubmodule N := by
  rw [mem_stokesUSubmodule_iff_stokesL2Inner_kernel, stokesUProj_def]
  have hkpos := stokesL2Inner_stokesKernelVec_pos N hN
  rw [sub_eq_add_neg, ← neg_smul, stokesL2Inner_add_left, stokesL2Inner_smul_left, neg_mul,
    div_mul_cancel₀ _ hkpos.ne', add_neg_cancel]

theorem stokesUProj_eq_self {N : ℕ} {u : StokesTilde N} (hu : u ∈ stokesUSubmodule N) :
    stokesUProj N u = u := by
  rw [stokesUProj_def, (mem_stokesUSubmodule_iff_stokesL2Inner_kernel N).mp hu, zero_div,
    zero_smul, sub_zero]

theorem stokes_eq_stokesUProj_add_smul_kernel (N : ℕ) (u : StokesTilde N) :
    u = stokesUProj N u +
      (stokesL2Inner N u (stokesKernelVec N) /
        stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N)) • stokesKernelVec N := by
  rw [stokesUProj_def N u, sub_add_cancel]

theorem stokesL2Inner_stokesUProj_add_smul_kernel (N : ℕ) (hN : 2 ≤ N) (u : StokesTilde N) :
    let c := stokesL2Inner N u (stokesKernelVec N) /
      stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N)
    stokesL2Inner N u u =
      stokesL2Inner N (stokesUProj N u) (stokesUProj N u) +
        c ^ 2 * stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N) := by
  dsimp only
  set c := stokesL2Inner N u (stokesKernelVec N) /
    stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N)
  have hu0 := (mem_stokesUSubmodule_iff_stokesL2Inner_kernel N).mp
    (stokesUProj_mem_stokesUSubmodule N hN u)
  conv_lhs => rw [stokes_eq_stokesUProj_add_smul_kernel N u]
  change stokesL2Inner N (stokesUProj N u + c • stokesKernelVec N)
      (stokesUProj N u + c • stokesKernelVec N) = _
  rw [stokesL2Inner_add_left, stokesL2Inner_add_right, stokesL2Inner_add_right,
    stokesL2Inner_smul_right, stokesL2Inner_smul_left, stokesL2Inner_smul_left,
    stokesL2Inner_smul_right, hu0, stokesL2Inner_comm N (stokesKernelVec N), hu0]
  ring

/-! ### 3. Inner Supremum Reduction, Schur Matrix `R`, and Lagrangian / Rayleigh Errata -/

/-- Schur matrix `R = B * M⁻¹ * Bᵀ` (`main.tex:1434`). -/
noncomputable def stokesSchurMatrix (N : ℕ) [DecidableEq (StokesTildeIdx N)] :
    Matrix (StokesTildeIdx N) (StokesTildeIdx N) ℝ :=
  stokesBilinMatrix N * (stokesL2Gram N)⁻¹ * (stokesBilinMatrix N)ᵀ

theorem stokesSchurMatrix_def (N : ℕ) [DecidableEq (StokesTildeIdx N)] :
    stokesSchurMatrix N =
      stokesBilinMatrix N * (stokesL2Gram N)⁻¹ * (stokesBilinMatrix N)ᵀ := by rfl

theorem stokesSchurMatrix_isSymm (N : ℕ) (hN : 1 ≤ N) [DecidableEq (StokesTildeIdx N)] :
    (stokesSchurMatrix N).IsSymm := by
  have hMinv : ((stokesL2Gram N)⁻¹).IsSymm := (stokesL2Gram_posDef N hN).inv.isHermitian.isSymm
  rw [stokesSchurMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hMinv.eq, Matrix.mul_assoc]

theorem stokesSchurMatrix_posSemidef (N : ℕ) (hN : 1 ≤ N) [DecidableEq (StokesTildeIdx N)] :
    (stokesSchurMatrix N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (stokesSchurMatrix_isSymm N hN)) fun x ↦ ?_
  rw [star_trivial, stokesSchurMatrix_def]
  have hquad : x ⬝ᵥ ((stokesBilinMatrix N * (stokesL2Gram N)⁻¹ *
      (stokesBilinMatrix N)ᵀ) *ᵥ x) =
      ((stokesBilinMatrix N)ᵀ *ᵥ x) ⬝ᵥ
        ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hquad]
  simpa only [star_trivial] using (stokesL2Gram_posDef N hN).inv.posSemidef.dotProduct_mulVec_nonneg
    ((stokesBilinMatrix N)ᵀ *ᵥ x)

/-- Inner supremum over `U = stokesUSubmodule N`: `sup_{u ∈ U \ {0}} (Au, v)_h / ‖u‖_U`. -/
noncomputable def stokesInnerSup (N : ℕ) (v : StokesTilde N) : ℝ :=
  sSup (Set.range fun u : {u : stokesUSubmodule N // u ≠ 0} ↦
    stokesBilin N u.1 v / stokesL2Norm N u.1)

/-- Unrestricted inner supremum over `Ũ = StokesTilde N`. -/
noncomputable def stokesTildeInnerSup (N : ℕ) (v : StokesTilde N) : ℝ :=
  sSup (Set.range fun u : {u : StokesTilde N // u ≠ 0} ↦
    stokesBilin N u v / stokesL2Norm N u)

private lemma stokesL2Norm_pos_of_ne_zero (N : ℕ) (hN : 1 ≤ N) {u : StokesTilde N}
    (hu : u ≠ 0) : 0 < stokesL2Norm N u := by
  have hx : stokesCoords N u ≠ 0 := fun h0 ↦
    hu ((stokesCoords N).injective (h0.trans (map_zero _).symm))
  have hquad : 0 < stokesCoords N u ⬝ᵥ (stokesL2Gram N *ᵥ stokesCoords N u) := by
    simpa only [star_trivial] using (stokesL2Gram_posDef N hN).dotProduct_mulVec_pos hx
  rw [stokesL2Inner_eq_dotProduct] at hquad
  rw [stokesL2Norm_def]
  exact Real.sqrt_pos.mpr hquad

private lemma stokesGraphNorm_pos_of_ne_zero (N : ℕ) (hN : 1 ≤ N) {v : StokesTilde N}
    (hv : v ≠ 0) : 0 < stokesGraphNorm N v := by
  have h1 := stokesL2Norm_pos_of_ne_zero N hN hv
  have hL2 : 0 < stokesL2Inner N v v := by
    rw [← stokesL2Norm_sq]; exact sq_pos_of_pos h1
  have hle := stokesL2Inner_le_stokesGraphInner N v
  rw [stokesGraphNorm_def]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le hL2 hle)

private lemma stokesRieszU_spec (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)]
    (v : StokesTilde N) :
    let w : StokesTilde N := (stokesCoords N).symm
      ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v))
    w ∈ stokesUSubmodule N ∧
      (∀ u : StokesTilde N, stokesBilin N u v = stokesL2Inner N w u) ∧
      stokesL2Inner N w w = stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) := by
  have h1 : 1 ≤ N := by omega
  let wCoords := (stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v)
  let w : StokesTilde N := (stokesCoords N).symm wCoords
  have hwc : stokesCoords N w = wCoords := (stokesCoords N).apply_symm_apply wCoords
  have hMw : stokesL2Gram N *ᵥ wCoords = (stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (stokesL2Gram_posDef N h1).isUnit
    have hMmul : stokesL2Gram N * (stokesL2Gram N)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hunit
    dsimp only [wCoords]
    rw [Matrix.mulVec_mulVec, hMmul, Matrix.one_mulVec]
  have hbil : ∀ u : StokesTilde N, stokesBilin N u v = stokesL2Inner N w u := fun u ↦ by
    rw [← stokesBilin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← hMw, ← hwc, dotProduct_comm, stokesL2Inner_eq_dotProduct]
  have hw_mem : w ∈ stokesUSubmodule N := by
    rw [mem_stokesUSubmodule_iff_stokesL2Inner_kernel, ← hbil,
      stokesBilin_stokesKernelVec_left]
  have hquad : stokesL2Inner N w w =
      stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) := by
    rw [← stokesL2Inner_eq_dotProduct, hwc, hMw, stokesSchurMatrix_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    change wCoords ⬝ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v) =
      stokesCoords N v ⬝ᵥ (stokesBilinMatrix N *ᵥ wCoords)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  exact ⟨hw_mem, hbil, hquad⟩

/-- Exact equality between `U`-supremum, `Ũ`-supremum, and `√(vᵀ R v)` (`main.tex:1392–1433`).
-/
theorem stokesInnerSup_eq_sqrt_schur (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)]
    (v : StokesTilde N) :
    stokesInnerSup N v =
      Real.sqrt (stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v)) ∧
      stokesTildeInnerSup N v =
        Real.sqrt (stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v)) := by
  have h1 : 1 ≤ N := by omega
  obtain ⟨hw_mem, hbil, hquad⟩ := stokesRieszU_spec N hN v
  set w : StokesTilde N := (stokesCoords N).symm
    ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v))
  have hnorm_w : stokesL2Norm N w =
      Real.sqrt (stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v)) := by
    rw [stokesL2Norm_def, hquad]
  have hub : ∀ u : StokesTilde N, u ≠ 0 →
      stokesBilin N u v / stokesL2Norm N u ≤ stokesL2Norm N w := fun u hu ↦ by
    have hu_pos := stokesL2Norm_pos_of_ne_zero N h1 hu
    rw [div_le_iff₀ hu_pos, hbil u, stokesL2Inner_def]
    exact (le_abs_self _).trans (by
      simpa [stokesRawL2Norm_def, stokesL2Norm_def, stokesL2Inner_def] using
        abs_stokesRawL2Inner_le N w.toRaw u.toRaw)
  have hneU : Nonempty {u : stokesUSubmodule N // u ≠ 0} := by
    let u0 := stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))))
    have hu0_mem : u0 ∈ stokesUSubmodule N := by
      rw [mem_stokesUSubmodule_iff]
      have hp : u0.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [u0]
      rw [hp, l2Inner_zero_left]
    have hu0_ne : (⟨u0, hu0_mem⟩ : stokesUSubmodule N) ≠ 0 := fun h ↦ by
      have h0 : u0 = 0 := congrArg Subtype.val h
      have hval := congrArg (fun x : StokesTilde N ↦ stokesCoords N x
        (Sum.inl (Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))))) h0
      rw [stokesCoords_basis_self, map_zero, Pi.zero_apply] at hval
      exact one_ne_zero hval
    exact ⟨⟨⟨u0, hu0_mem⟩, hu0_ne⟩⟩
  have hneT : Nonempty {u : StokesTilde N // u ≠ 0} :=
    ⟨⟨stokesKernelVec N, stokesKernelVec_ne_zero N hN⟩⟩
  by_cases hw0 : w = 0
  · have hzero : stokesL2Norm N w = 0 := by rw [hw0, stokesL2Norm_def, stokesL2Inner_def]; simp
    have hval0 : ∀ u : StokesTilde N, stokesBilin N u v / stokesL2Norm N u = 0 := fun u ↦ by
      rw [hbil u, hw0]; simp [stokesL2Inner_def]
    rw [← hnorm_w, hzero]
    constructor
    · rw [stokesInnerSup]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup ⟨0, ?_⟩ ?_)
      · rintro _ ⟨u, rfl⟩; exact le_of_eq (hval0 u.1)
      · rintro _ ⟨u, rfl⟩; exact le_of_eq (hval0 u.1)
      · obtain ⟨u₀⟩ := hneU; exact ⟨u₀, hval0 u₀.1⟩
    · rw [stokesTildeInnerSup]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup ⟨0, ?_⟩ ?_)
      · rintro _ ⟨u, rfl⟩; exact le_of_eq (hval0 u.1)
      · rintro _ ⟨u, rfl⟩; exact le_of_eq (hval0 u.1)
      · obtain ⟨u₀⟩ := hneT; exact ⟨u₀, hval0 u₀.1⟩
  · have hw_pos := stokesL2Norm_pos_of_ne_zero N h1 hw0
    have hw_eval : stokesBilin N w v / stokesL2Norm N w = stokesL2Norm N w := by
      rw [hbil w, stokesL2Norm_def, Real.div_sqrt]
    have hwU : (⟨w, hw_mem⟩ : stokesUSubmodule N) ≠ 0 := fun h ↦
      hw0 (congrArg Subtype.val h)
    rw [← hnorm_w]
    constructor
    · rw [stokesInnerSup]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup ⟨stokesL2Norm N w, ?_⟩ ?_)
      · rintro _ ⟨u, rfl⟩
        exact hub u.1.1 (fun hu0 ↦ u.2 (Subtype.ext hu0))
      · rintro _ ⟨u, rfl⟩
        exact hub u.1.1 (fun hu0 ↦ u.2 (Subtype.ext hu0))
      · exact ⟨⟨⟨w, hw_mem⟩, hwU⟩, hw_eval⟩
    · rw [stokesTildeInnerSup]
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup ⟨stokesL2Norm N w, ?_⟩ ?_)
      · rintro _ ⟨u, rfl⟩; exact hub u.1 u.2
      · rintro _ ⟨u, rfl⟩; exact hub u.1 u.2
      · exact ⟨⟨w, hw0⟩, hw_eval⟩

theorem stokesInnerSup_eq_stokesTildeInnerSup (N : ℕ) (hN : 2 ≤ N)
    (v : StokesTilde N) :
    stokesInnerSup N v = stokesTildeInnerSup N v := by
  classical
  obtain ⟨h1, h2⟩ := stokesInnerSup_eq_sqrt_schur N hN v
  rw [h1, h2]

theorem stokesInnerSup_div_graphNorm_eq_sqrt (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] {v : StokesTilde N} (hv : v ≠ 0) :
    stokesInnerSup N v / stokesGraphNorm N v =
      Real.sqrt ((stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v)) /
        (stokesCoords N v ⬝ᵥ (stokesGraphGram N *ᵥ stokesCoords N v))) := by
  have h := (stokesInnerSup_eq_sqrt_schur N hN v).1
  rw [h, stokesGraphNorm_def]
  have hgn : 0 ≤ stokesGraphInner N v v := by
    have := stokesGraphNorm_pos_of_ne_zero N (by omega) hv
    rw [stokesGraphNorm_def] at this
    exact (Real.sqrt_pos.mp this).le
  rw [← Real.sqrt_div' _ hgn, stokesGraphInner_eq_dotProduct]

/-- Exact transposition equivalence for the Lagrangian gradient `∇_u L = 0` (`main.tex:1407`):
`vᵀ B - 2λ uᵀ M = 0` transposes to `(2λ) M u = Bᵀ v` (not `M u = 2λ Bᵀ v`). -/
theorem lagrangian_gradient_transpose_iff (N : ℕ) (u v : StokesTilde N) (lam : ℝ) :
    stokesCoords N v ᵥ* stokesBilinMatrix N -
        (2 * lam) • (stokesCoords N u ᵥ* stokesL2Gram N) = 0 ↔
      (2 * lam) • (stokesL2Gram N *ᵥ stokesCoords N u) =
        (stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v := by
  have hM := (stokesL2Gram_isSymm N).eq
  rw [sub_eq_zero, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hM, eq_comm]

private lemma transpose_mulVec_apply_eq_stokesBilin (N : ℕ) (i : StokesTildeIdx N)
    (v : StokesTilde N) :
    ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v) i =
      stokesBilin N (stokesTildeBasis N i) v := by
  rw [← stokesBilin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_stokesCoords_basis]

private lemma stokesBilin_s11_01_u1_00 (N : ℕ) (hN : 2 ≤ N) :
    let qU : InteriorPt N := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let qS1 : Sigma1Idx N := (⟨0, by omega⟩, ⟨1, by omega⟩)
    stokesBilin N (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inl qS1)))))
      (stokesTildeBasis N (Sum.inl (Sum.inr (Sum.inl qU)))) = stepSize N := by
  have : NeZero N := ⟨by omega⟩
  dsimp only
  let qU : InteriorPt N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let qS1 : Sigma1Idx N := (⟨0, by omega⟩, ⟨1, by omega⟩)
  rw [stokesBilin_def, stokesTildeBasis_s11, stokesTildeBasis_u1]
  simp only [stokesRawL2Inner_def, stokesOp_s11, stokesOp_s12, stokesOp_s21, stokesOp_s22,
    stokesOp_u1, stokesOp_u2, stokesOp_p, map_zero, zero_sub, neg_zero, add_zero, zero_add,
    l2Inner_zero_right, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_delta_right,
    NumericalAnalysis.DiscreteL2Space.neg_apply]
  have hgrid : interiorToGrid N qU = (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    ext <;> simp only [qU, interiorToGrid_fst, interiorToGrid_snd]
  have hsgrid : sigma1ToGrid N qS1 = (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    ext <;> simp only [qS1, sigma1ToGrid_def]
  have hlt : ((⟨1, by omega⟩, ⟨1, by omega⟩) : GridPt N).1.1 < N := by dsimp; omega
  rw [sigma1Delta_def, hsgrid, hgrid, nablaXPos_apply]
  simp only [hlt, ↓reduceDIte]
  have hne : ((⟨1 + 1, by omega⟩, ⟨1, by omega⟩) : GridPt N) ≠
      (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    intro h; have := congrArg (fun r : GridPt N ↦ r.1.1) h; simp at this
  simp only [delta_apply, hne, ↓reduceIte, zero_sub]
  have hh := stepSize_ne_zero N
  field_simp [hh]

private lemma stokesBilin_s11_11_u1_00 :
    stokesBilin 2
      (stokesTildeBasis 2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl (1, 1))))))
      (stokesTildeBasis 2 (Sum.inl (Sum.inr (Sum.inl (0, 0))))) = -stepSize 2 := by
  rw [stokesBilin_def, stokesTildeBasis_s11, stokesTildeBasis_u1]
  simp only [stokesRawL2Inner_def, stokesOp_s11, stokesOp_s12, stokesOp_s21, stokesOp_s22,
    stokesOp_u1, stokesOp_u2, stokesOp_p, map_zero, zero_sub, neg_zero, add_zero, zero_add,
    l2Inner_zero_right, d0hDelta_def, D0h.toDh_deltaInterior, l2Inner_delta_right,
    NumericalAnalysis.DiscreteL2Space.neg_apply]
  have hgrid : interiorToGrid 2 (0, 0) = (1, 1) := by
    ext <;> simp only [interiorToGrid_fst, interiorToGrid_snd] <;> decide
  have hsgrid : sigma1ToGrid 2 (1, 1) = (2, 1) := by
    ext <;> simp only [sigma1ToGrid_def] ; decide
  rw [sigma1Delta_def, hsgrid, hgrid, nablaXPos_apply]
  split_ifs with hlt
  · simp only [delta_apply]
    split_ifs with h1 h2
    · exfalso; revert h2; decide
    · have hh := stepSize_ne_zero 2
      field_simp [hh]; norm_num
    · exfalso; apply h1; ext <;> simp
    · exfalso; apply h1; ext <;> simp
  · exfalso; revert hlt; decide

/-- **Discrepancy (`main.tex:1413`)**: at `N = 2`, there exist `v`, unit `u`
(`‖u‖_U = 1`), and `lam > 0` satisfying the true stationarity equation `2λ M u = Bᵀ v` while
violating the printed `M u = 2λ Bᵀ v`. -/
theorem lagrangian_printed_stationarity_fails :
    ∃ (u v : StokesTilde 2) (lam : ℝ),
      0 < lam ∧
      stokesL2Norm 2 u = 1 ∧
      (2 * lam) • (stokesL2Gram 2 *ᵥ stokesCoords 2 u) =
        (stokesBilinMatrix 2)ᵀ *ᵥ stokesCoords 2 v ∧
      stokesL2Gram 2 *ᵥ stokesCoords 2 u ≠
        (2 * lam) • ((stokesBilinMatrix 2)ᵀ *ᵥ stokesCoords 2 v) := by
  classical
  let qU : InteriorPt 2 := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let qS1 : Sigma1Idx 2 := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let qS2 : Sigma1Idx 2 := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let idxU : StokesTildeIdx 2 := Sum.inl (Sum.inr (Sum.inl qU))
  let idxS1 : StokesTildeIdx 2 := Sum.inl (Sum.inl (Sum.inl (Sum.inl qS1)))
  let idxS2 : StokesTildeIdx 2 := Sum.inl (Sum.inl (Sum.inl (Sum.inl qS2)))
  let v : StokesTilde 2 := stokesTildeBasis 2 idxU
  let rhs : StokesTildeIdx 2 → ℝ := (stokesBilinMatrix 2)ᵀ *ᵥ stokesCoords 2 v
  let wCoords : StokesTildeIdx 2 → ℝ := (4 : ℝ) • rhs
  let w : StokesTilde 2 := (stokesCoords 2).symm wCoords
  have hwc : stokesCoords 2 w = wCoords := (stokesCoords 2).apply_symm_apply wCoords
  have hM : stokesL2Gram 2 = (stepSize 2 ^ 2) •
      (1 : Matrix (StokesTildeIdx 2) (StokesTildeIdx 2) ℝ) := stokesL2Gram_eq_smul_one 2
  have hh2 : stepSize 2 ^ 2 = (1 / 4 : ℝ) := by rw [stepSize_def]; norm_num
  have hMw : stokesL2Gram 2 *ᵥ wCoords = rhs := by
    dsimp only [wCoords]
    rw [hM, hh2, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  have hr1 : rhs idxS1 = 1 / 2 := by
    dsimp only [rhs, idxS1, v, idxU, qS1, qU]
    rw [transpose_mulVec_apply_eq_stokesBilin, stokesBilin_s11_01_u1_00 2 (by omega), stepSize_def]
    norm_num
  have hr2 : rhs idxS2 = -(1 / 2) := by
    dsimp only [rhs, idxS2, v, idxU]
    rw [transpose_mulVec_apply_eq_stokesBilin]
    have hstep : -stepSize 2 = -(1 / 2 : ℝ) := by rw [stepSize_def]; norm_num
    rw [← hstep]
    exact stokesBilin_s11_11_u1_00
  have hne12 : idxS1 ≠ idxS2 := by
    intro h
    simp only [idxS1, idxS2, qS1, qS2, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    omega
  have hww_ge : 2 ≤ stokesL2Inner 2 w w := by
    rw [← stokesL2Inner_eq_dotProduct, hwc, hMw]
    have hdot : wCoords ⬝ᵥ rhs = 4 * ∑ j : StokesTildeIdx 2, rhs j * rhs j := by
      dsimp only [wCoords]
      rw [smul_dotProduct, smul_eq_mul]
      rfl
    have hsum : (1 / 2 : ℝ) ≤ ∑ j : StokesTildeIdx 2, rhs j * rhs j := by
      have hsub : {idxS1, idxS2} ⊆ (Finset.univ : Finset (StokesTildeIdx 2)) :=
        Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ ↦ mul_self_nonneg (rhs j))
      rw [Finset.sum_pair hne12, hr1, hr2] at hle
      linarith
    linarith
  set r : ℝ := stokesL2Norm 2 w
  have hr_sq : r ^ 2 = stokesL2Inner 2 w w := stokesL2Norm_sq 2 w
  have hr_nn : 0 ≤ r := stokesL2Norm_nonneg 2 w
  have hr_gt1 : 1 < r := by nlinarith
  have hr_pos : 0 < r := by linarith
  let u : StokesTilde 2 := (1 / r) • w
  let lam : ℝ := r / 2
  refine ⟨u, v, lam, show 0 < lam by dsimp only [lam]; linarith, ?_, ?_, ?_⟩
  · rw [stokesL2Norm_def, stokesL2Inner_smul_left, stokesL2Inner_smul_right, ← hr_sq]
    have heq : (1 / r) * ((1 / r) * r ^ 2) = 1 := by field_simp
    rw [heq, Real.sqrt_one]
  · rw [show stokesCoords 2 u = (1 / r) • wCoords by simp only [u, map_smul, hwc],
      Matrix.mulVec_smul, smul_smul, hMw]
    have hcoeff : 2 * lam * (1 / r) = 1 := by dsimp only [lam]; field_simp
    rw [hcoeff, one_smul]
  · intro hbad
    have heval := congrArg (fun f : StokesTildeIdx 2 → ℝ ↦ f idxS1) hbad
    have hL : (stokesL2Gram 2 *ᵥ stokesCoords 2 u) idxS1 = 1 / (2 * r) := by
      rw [show stokesCoords 2 u = (1 / r) • wCoords by simp only [u, map_smul, hwc],
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMw, hr1]
      ring
    have hR : ((2 * lam) • rhs) idxS1 = r / 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, hr1, lam]
      ring
    change (stokesL2Gram 2 *ᵥ stokesCoords 2 u) idxS1 = ((2 * lam) • rhs) idxS1 at heval
    rw [hL, hR] at heval
    have hsq1 : r ^ 2 = 1 := by
      have : r * (r / 2) = r * (1 / (2 * r)) := congrArg (r * ·) heval.symm
      field_simp at this
      linarith
    linarith

/-- **Discrepancy (`main.tex:1428`)**: for all `2 ≤ N`, there exists `v ∈ U ∩ V_G`
(`v ≠ 0`) whose printed denominator quadratic form `(M⁻¹ B v)ᵀ M (M⁻¹ Bᵀ v)` is strictly
negative (`< 0`), whereas the true denominator `(M⁻¹ Bᵀ v)ᵀ M (M⁻¹ Bᵀ v)` is strictly
positive (`> 0`). -/
theorem rayleigh_denominator_typo_fails (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] :
    ∃ v : StokesTilde N,
      v ∈ stokesUSubmodule N ∧
      stokesGraphInner N v (stokesKernelVec N) = 0 ∧
      v ≠ 0 ∧
      ((stokesL2Gram N)⁻¹ *ᵥ (stokesBilinMatrix N *ᵥ stokesCoords N v)) ⬝ᵥ
        (stokesL2Gram N *ᵥ
          ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v))) < 0 ∧
      0 < ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v)) ⬝ᵥ
        (stokesL2Gram N *ᵥ
          ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v))) := by
  have : NeZero N := ⟨by omega⟩
  have h1 : 1 ≤ N := by omega
  let qU : InteriorPt N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let qS1 : Sigma1Idx N := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let idxU : StokesTildeIdx N := Sum.inl (Sum.inr (Sum.inl qU))
  let idxS1 : StokesTildeIdx N := Sum.inl (Sum.inl (Sum.inl (Sum.inl qS1)))
  let v : StokesTilde N := stokesTildeBasis N idxU
  have hv_mem : v ∈ stokesUSubmodule N := by
    rw [mem_stokesUSubmodule_iff]
    have hp : v.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [v, idxU]
    rw [hp, l2Inner_zero_left]
  have hv_graph : stokesGraphInner N v (stokesKernelVec N) = 0 := by
    rw [stokesGraphInner_def, stokesL2Inner_stokesKernelVec_left]
    have hp : v.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [v, idxU]
    have hs11 : v.s11 = 0 := by rw [← StokesTilde.toRaw_s11]; simp [v, idxU]
    have hs12 : v.s12 = 0 := by rw [← StokesTilde.toRaw_s12]; simp [v, idxU]
    have hs21 : v.s21 = 0 := by rw [← StokesTilde.toRaw_s21]; simp [v, idxU]
    have hs22 : v.s22 = 0 := by rw [← StokesTilde.toRaw_s22]; simp [v, idxU]
    have hu2 : v.u2.toDh = 0 := by rw [← StokesTilde.toRaw_u2]; simp [v, idxU]
    simp only [hp, l2Inner_zero_left, zero_add, stokesRawL2Inner_def, stokesAdjointOp_s11,
      stokesAdjointOp_s12, stokesAdjointOp_s21, stokesAdjointOp_s22, stokesAdjointOp_u1,
      stokesAdjointOp_u2, stokesAdjointOp_p, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12,
      StokesTilde.toRaw_s21, StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2,
      StokesTilde.toRaw_p, hs11, hs12, hs21, hs22, hu2, stokesKernelVec_s11, stokesKernelVec_s12,
      stokesKernelVec_s21, stokesKernelVec_s22, stokesKernelVec_u1, stokesKernelVec_u2,
      D0h.toDh_zero, map_zero, add_zero, zero_sub, zero_add, l2Inner_zero_left,
      l2Inner_zero_right, neg_zero]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : StokesTilde N ↦ stokesCoords N x idxU) h0
    rw [stokesCoords_basis_self, map_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hanti_bil : ∀ w : StokesTilde N, stokesBilin N v w = -stokesBilin N w v := by
    intro w
    have hs11 : v.s11 = 0 := by rw [← StokesTilde.toRaw_s11]; simp [v, idxU]
    have hs12 : v.s12 = 0 := by rw [← StokesTilde.toRaw_s12]; simp [v, idxU]
    have hs21 : v.s21 = 0 := by rw [← StokesTilde.toRaw_s21]; simp [v, idxU]
    have hs22 : v.s22 = 0 := by rw [← StokesTilde.toRaw_s22]; simp [v, idxU]
    have hu2 : v.u2.toDh = 0 := by rw [← StokesTilde.toRaw_u2]; simp [v, idxU]
    have hp : v.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [v, idxU]
    rw [stokesBilin_def, stokesBilin_eq_adjoint]
    simp only [stokesRawL2Inner_def, stokesOp_s11, stokesOp_s12, stokesOp_s21, stokesOp_s22,
      stokesOp_u1, stokesOp_u2, stokesOp_p, stokesAdjointOp_s11, stokesAdjointOp_s12,
      stokesAdjointOp_s21, stokesAdjointOp_s22, stokesAdjointOp_u1, stokesAdjointOp_u2,
      stokesAdjointOp_p, StokesTilde.toRaw_s11, StokesTilde.toRaw_s12, StokesTilde.toRaw_s21,
      StokesTilde.toRaw_s22, StokesTilde.toRaw_u1, StokesTilde.toRaw_u2, StokesTilde.toRaw_p,
      hs11, hs12, hs21, hs22, hu2, hp, map_zero, add_zero, zero_sub, neg_zero, l2Inner_zero_left,
      l2Inner_zero_right, zero_add]
    rw [l2Inner_neg_left, l2Inner_neg_left, l2Inner_comm N (nablaXNeg N v.u1.toDh) w.s11,
      l2Inner_comm N (nablaYNeg N v.u1.toDh) w.s12,
      l2Inner_neg_right, l2Inner_comm N w.p (nablaXNeg N v.u1.toDh)]
    ring
  let y : StokesTildeIdx N → ℝ := (stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v
  have hBy : stokesBilinMatrix N *ᵥ stokesCoords N v = -y := by
    ext i
    have hl : (stokesBilinMatrix N *ᵥ stokesCoords N v) i =
        stokesBilin N v (stokesTildeBasis N i) := by
      rw [← stokesBilin_eq_dotProduct, dotProduct_comm, dotProduct_stokesCoords_basis]
    have hr : y i = stokesBilin N (stokesTildeBasis N i) v :=
      transpose_mulVec_apply_eq_stokesBilin N i v
    rw [Pi.neg_apply, hl, hr, hanti_bil]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hy1 : y idxS1 = stepSize N := by
      dsimp only [y, idxS1, v, idxU]
      rw [transpose_mulVec_apply_eq_stokesBilin, stokesBilin_s11_01_u1_00 N hN]
    have h01 : y idxS1 = 0 := congrFun h0 idxS1
    rw [hy1] at h01
    exact stepSize_ne_zero N h01
  have hquad : 0 < y ⬝ᵥ ((stokesL2Gram N)⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using (stokesL2Gram_posDef N h1).inv.dotProduct_mulVec_pos hy_ne
  have hMmul : stokesL2Gram N *ᵥ ((stokesL2Gram N)⁻¹ *ᵥ y) = y := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (stokesL2Gram_posDef N h1).isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine ⟨v, hv_mem, hv_graph, hv_ne, ?_, ?_⟩
  · change ((stokesL2Gram N)⁻¹ *ᵥ (stokesBilinMatrix N *ᵥ stokesCoords N v)) ⬝ᵥ
        (stokesL2Gram N *ᵥ ((stokesL2Gram N)⁻¹ *ᵥ y)) < 0
    rw [hBy, hMmul, Matrix.mulVec_neg, neg_dotProduct, dotProduct_comm]
    linarith
  · change 0 < ((stokesL2Gram N)⁻¹ *ᵥ y) ⬝ᵥ (stokesL2Gram N *ᵥ ((stokesL2Gram N)⁻¹ *ᵥ y))
    rw [hMmul, dotProduct_comm]
    exact hquad

end

end Papers.arxiv_2401_02300
