module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Becker, Holger Hermanns, "Stability
   Checking of Markov Jump Linear Systems via Probabilistic Temporal Logic (Extended Version)",
   arXiv:2606.24880, https://arxiv.org/abs/2606.24880. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24880.Defs
public import Papers.arxiv_2606_24880.Expectation
public import Papers.arxiv_2606_24880.PCTL
public import Papers.arxiv_2606_24880.Stability

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basis-Independent Jordan Branch Counterexample for Algorithm 1

This module provides a compiling, standard-Lean-axioms disproof of Algorithm 1's literal
block-indexed Jordan branch (`alg:sat-long-term-exp`, `main.tex` lines 804–816): on an `8`-mode,
`1`-dimensional non-diagonalizable MJLS (`jordanCounterexample`) with `ρ(B_J) ≥ 2 > 1`, initial
state `(![1], 6)` satisfies `E_{0}` (since `E[x(k)] = 0` for all `k ≥ 3`), yet is excluded from
`literalJordanSatE` for EVERY complex Jordan decomposition of `jordanCounterexample.complexMeanOp`.

## Main definitions

* `Papers.arxiv_2606_24880.jordanCounterexample`: `8`-mode, `1`-dimensional MJLS with
  `2`-generalized eigenspace `J_3(2) ⊕ J_1(2)`.

## Main results

* `Papers.arxiv_2606_24880.two_le_realSpectralRadius_jordanCounterexample`
* `Papers.arxiv_2606_24880.not_isDiagonalizable_jordanCounterexample`
* `Papers.arxiv_2606_24880.jordanCounterexample_mem_sat_longTermExp`
* `Papers.arxiv_2606_24880.jordanCounterexample_notMem_literalJordanSatE`
* `Papers.arxiv_2606_24880.jordanCounterexample_sat_longTermExp_ne_literalJordanSatE`
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology
open scoped Matrix

universe u

/-! ### 5. Counterexample 4: Block-Indexed `∞_{j, d}` in Jordan Branch of Algorithm 1 -/

/-- `8`-mode, `1`-dimensional MJLS whose `B_J` is non-diagonalizable (`J_3(2) ⊕ J_1(2)` on the
`2`-generalized eigenspace) with `ρ(B_J) ≥ 2 > 1`: initial state `(![1], 6)` has `E[x(k)] = 0`
for all `k ≥ 3` (hence belongs to `Sat(E_{0})`), yet is excluded by Algorithm 1's literal
block-indexed Jordan branch for EVERY complex Jordan decomposition (`main.tex` lines 804–816). -/
noncomputable def jordanCounterexample : MJLS 8 1 where
  stateMatrix := ![Matrix.of ![![(4 : ℝ)]], Matrix.of ![![(-4 : ℝ)]], Matrix.of ![![(0 : ℝ)]],
    Matrix.of ![![(4 : ℝ)]], Matrix.of ![![(4 : ℝ)]], Matrix.of ![![(2 : ℝ)]],
    Matrix.of ![![(2 : ℝ)]], Matrix.of ![![(-8 : ℝ)]]]
  transition := Matrix.of
    ![![(1 / 2 : ℝ), 1 / 2, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0],
      ![(1 / 2 : ℝ), 0, 0, 1 / 2, 0, 0, 0, 0],
      ![0, 0, 0, 1 / 2, 1 / 2, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1 / 2, 0, 0, 0, 1 / 2],
      ![0, 0, 0, 0, 0, 1, 0, 0]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> norm_num

private noncomputable abbrev B8 : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ :=
  jordanCounterexample.complexMeanOp
private noncomputable abbrev N8 : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ := B8 - (2 : ℂ) • 1

private def u1Vec : Fin (8 * 1) → ℂ := ![1, 1, -2, 0, 0, 0, 0, 0]
private def u2Vec : Fin (8 * 1) → ℂ := ![0, -1, 4, 1, 0, 0, 0, 0]
private def u3Vec : Fin (8 * 1) → ℂ := ![0, 1, -6, 0, 1, 0, 0, 0]
private def w1Vec : Fin (8 * 1) → ℂ := ![0, 0, 0, 0, 0, 1, 0, 0]
private noncomputable def p2Vec : Fin (8 * 1) → ℂ := ![-1 / 2, -1, 3, 1 / 2, 0, -2, 0, 0]
private noncomputable def r0Vec : Fin (8 * 1) → ℂ := ![1 / 2, 1, -3, -1 / 2, 0, 2, 1, 0]

private theorem finProdFinEquiv_symm_8_1 (i : Fin (8 * 1)) :
    finProdFinEquiv.symm i = ((⟨i.1, i.2⟩ : Fin 8), (0 : Fin 1)) := by
  apply finProdFinEquiv.injective
  ext
  simp [finProdFinEquiv]

private theorem B8_eq :
    B8 = Matrix.of
      ![![(2 : ℂ), 0, 0, 2, 0, 0, 0, 0],
        ![2, 0, 0, 0, 0, 0, 0, 0],
        ![0, -4, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 2, 2, 0, 1, 0],
        ![0, 0, 0, 0, 2, 0, 0, 0],
        ![0, 0, 0, 0, 0, 2, 0, -8],
        ![0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 0]] := by
  ext i j
  change jordanCounterexample.complexMeanOp i j = _
  rw [MJLS.complexMeanOp_apply, MJLS.meanOp_apply, finProdFinEquiv_symm_8_1,
    finProdFinEquiv_symm_8_1]
  fin_cases i <;> fin_cases j <;> simp [jordanCounterexample] <;> norm_num

private theorem N8_mulVec_u1 : N8 *ᵥ u1Vec = 0 := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, B8_eq]
  fin_cases i <;> simp [u1Vec]
  norm_num

private theorem N8_mulVec_u2 : N8 *ᵥ u2Vec = (2 : ℂ) • u1Vec := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, B8_eq]
  fin_cases i <;> simp [u1Vec, u2Vec]
  norm_num

private theorem N8_mulVec_u3 : N8 *ᵥ u3Vec = (2 : ℂ) • u2Vec := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, B8_eq]
  fin_cases i <;> simp [u2Vec, u3Vec]
  norm_num

private theorem N8_mulVec_w1 : N8 *ᵥ w1Vec = 0 := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, B8_eq]
  fin_cases i <;> simp [w1Vec]

private theorem p2Vec_eq : p2Vec = (1 / 2 : ℂ) • u2Vec - (1 / 2 : ℂ) • u1Vec - (2 : ℂ) • w1Vec := by
  ext i
  fin_cases i <;> simp [p2Vec, u1Vec, u2Vec, w1Vec] <;> norm_num

private theorem N8_mulVec_p2 : N8 *ᵥ p2Vec = u1Vec := by
  rw [p2Vec_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, N8_mulVec_u2, N8_mulVec_u1, N8_mulVec_w1]
  ext i; simp

private theorem e6_eq_p2_add_r0 :
    complexModeKronVec (fun _ : Fin 1 ↦ (1 : ℝ), (6 : Fin 8)) = p2Vec + r0Vec := by
  ext i
  rw [complexModeKronVec_apply, finProdFinEquiv_symm_8_1]
  fin_cases i <;> simp [modeKronVec_apply, p2Vec, r0Vec] <;> norm_num

private theorem B8_pow_three_mulVec_r0 : (B8 ^ 3) *ᵥ r0Vec = 0 := by
  have h1 : B8 *ᵥ r0Vec = ![0, 1, -4, 0, 0, 4, 0, 1] := by
    ext i; rw [B8_eq]
    fin_cases i <;> simp [r0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> norm_num
  have h2 : B8 *ᵥ ![0, 1, -4, 0, 0, 4, 0, 1] = ![0, 0, -4, 0, 0, 0, 0, 0] := by
    ext i; rw [B8_eq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    norm_num
  have h3 : B8 *ᵥ ![0, 0, -4, 0, 0, 0, 0, 0] = 0 := by
    ext i; rw [B8_eq]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, h1, h2, h3]

/-- `jordanCounterexample` has spectral radius at least `2` (so Algorithm 1 skips the `ρ < 1`
branch). -/
theorem two_le_realSpectralRadius_jordanCounterexample :
    2 ≤ realSpectralRadius jordanCounterexample.meanOp := by
  let v : Fin 8 × Fin 1 → ℂ := fun p ↦ u1Vec (finProdFinEquiv p)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [v, u1Vec, finProdFinEquiv] at h0
  have heig : (jordanCounterexample.meanOp.map Complex.ofReal) *ᵥ v = (2 : ℂ) • v := by
    have hB : B8 *ᵥ u1Vec = (2 : ℂ) • u1Vec := by
      have h := N8_mulVec_u1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
      exact h
    ext p
    have hp := congrFun hB (finProdFinEquiv p)
    simp only [Matrix.mulVec, dotProduct, MJLS.complexMeanOp_apply, Matrix.map_apply,
      Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [← finProdFinEquiv.sum_comp] at hp
    simpa [v] using hp
  have hle := norm_le_realSpectralRadius_of_mulVec hv heig
  simpa using hle

/-- `jordanCounterexample.complexMeanOp` is not diagonalizable over `ℂ` (so Algorithm 1 enters the
Jordan branch). -/
theorem not_isDiagonalizable_jordanCounterexample :
    ¬ jordanCounterexample.complexMeanOp.IsDiagonalizable := by
  intro hdiag
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hdiag
  let U : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ := u
  let Uinv : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ := (u⁻¹ : GL (Fin (8 * 1)) ℂ)
  have hUU : U * Uinv = 1 := Units.mul_inv u
  have hUinvU : Uinv * U = 1 := Units.inv_mul u
  have hN2 : (N8 ^ 2) *ᵥ u2Vec = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, N8_mulVec_u2, Matrix.mulVec_smul, N8_mulVec_u1, smul_zero]
  have hNu : Uinv * N8 * U = Matrix.diagonal (fun i ↦ d i - 2) := by
    calc Uinv * (B8 - (2 : ℂ) • 1) * U
        = Uinv * B8 * U - (2 : ℂ) • (Uinv * U) := by simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = Matrix.diagonal d - (2 : ℂ) • (1 : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ) := by
            rw [hu, hUinvU]
      _ = Matrix.diagonal (fun i ↦ d i - 2) := by
            ext i j; by_cases h : i = j <;> simp [h]
  let z : Fin (8 * 1) → ℂ := Uinv *ᵥ u2Vec
  have hz2 : Matrix.diagonal (fun i ↦ (d i - 2) ^ 2) *ᵥ z = 0 := by
    have hD2 : Matrix.diagonal (fun i ↦ (d i - 2) ^ 2) = Uinv * (N8 ^ 2) * U := by
      have : Matrix.diagonal (fun i ↦ (d i - 2) ^ 2) =
          Matrix.diagonal (fun i ↦ d i - 2) * Matrix.diagonal (fun i ↦ d i - 2) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
      rw [this, ← hNu, sq]
      calc Uinv * N8 * U * (Uinv * N8 * U)
          = Uinv * N8 * (U * Uinv) * N8 * U := by simp only [Matrix.mul_assoc]
        _ = Uinv * (N8 * N8) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hD2]
    dsimp [z]
    rw [Matrix.mulVec_mulVec]
    have hsimp : Uinv * N8 ^ 2 * U * Uinv = Uinv * N8 ^ 2 := by
      rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [hsimp, ← Matrix.mulVec_mulVec, hN2, Matrix.mulVec_zero]
  have hz1 : Matrix.diagonal (fun i ↦ d i - 2) *ᵥ z = 0 := by
    ext i
    have hi := congrFun hz2 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with h | h
    · rw [sq_eq_zero_iff.mp h, zero_mul]
    · rw [h, mul_zero]
  have hNu2_0 : N8 *ᵥ u2Vec = 0 := by
    have hmul : U *ᵥ (Matrix.diagonal (fun i ↦ d i - 2) *ᵥ z) = 0 := by
      rw [hz1, Matrix.mulVec_zero]
    rw [← hNu] at hmul
    dsimp [z] at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
    have hsimp : U * (Uinv * N8 * U) * Uinv = N8 := by
      calc U * (Uinv * N8 * U) * Uinv
          = (U * Uinv) * N8 * (U * Uinv) := by simp only [Matrix.mul_assoc]
        _ = N8 := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp] at hmul
  rw [N8_mulVec_u2] at hNu2_0
  have h0 := congrFun hNu2_0 0
  simp [u1Vec] at h0

/-- Initial state `(![1], 6)` of `jordanCounterexample` satisfies `E_{0}` because
`E_{(1, 6)}[x(k)] = 0` for all `k ≥ 3`. -/
theorem jordanCounterexample_mem_sat_longTermExp {APx APθ : Type u}
    (BL : BaseLabeling 8 1 APx APθ) :
    (fun _ : Fin 1 ↦ (1 : ℝ), (6 : Fin 8)) ∈
      satSet jordanCounterexample (extendedLabeling jordanCounterexample BL)
        (.atom (.longTermExp {0} (Cslib.Polyhedra.isPolytope_singleton 0))) := by
  rw [mem_satSet_longTermExp_iff, MJLS.hasLongTermExpIn_iff]
  refine ⟨0, Set.mem_singleton 0, ?_⟩
  have hfm0 : ∀ k : ℕ, 3 ≤ k →
      jordanCounterexample.firstMoment (fun _ ↦ 1, (6 : Fin 8)) k = 0 := by
    intro k hk
    have hBpow_p2 : ∀ t : ℕ, (B8 ^ t) *ᵥ p2Vec =
        ((2 : ℂ) ^ t) • p2Vec + ((t : ℂ) * (2 : ℂ) ^ (t - 1)) • u1Vec := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hBp2 : B8 *ᵥ p2Vec = (2 : ℂ) • p2Vec + u1Vec := by
          have h := N8_mulVec_p2
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
          exact eq_add_of_sub_eq' h
        have hBu1 : B8 *ᵥ u1Vec = (2 : ℂ) • u1Vec := by
          have h := N8_mulVec_u1
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
          exact h
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hBp2, hBu1]
        ext i
        cases t with
        | zero => simp
        | succ t' =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
            Nat.cast_one]
          rw [pow_succ (2 : ℂ) t', pow_succ (2 : ℂ) (t' + 1)]
          ring
    have hBr0 : (B8 ^ k) *ᵥ r0Vec = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_add, ← Matrix.mulVec_mulVec, B8_pow_three_mulVec_r0, Matrix.mulVec_zero]
    have hL : complexBlockSumLin 8 1
        ((B8 ^ k) *ᵥ complexModeKronVec (fun _ ↦ 1, (6 : Fin 8))) = 0 := by
      rw [e6_eq_p2_add_r0, Matrix.mulVec_add, hBr0, add_zero, hBpow_p2 k, map_add, map_smul,
        map_smul]
      have hLp2 : complexBlockSumLin 8 1 p2Vec = 0 := by
        ext r; fin_cases r
        rw [complexBlockSumLin_apply]
        simp [Fin.sum_univ_eight, finProdFinEquiv, p2Vec]
        norm_num
      have hLu1 : complexBlockSumLin 8 1 u1Vec = 0 := by
        ext r; fin_cases r
        rw [complexBlockSumLin_apply]
        simp [Fin.sum_univ_eight, finProdFinEquiv, u1Vec]
        norm_num
      rw [hLp2, hLu1, smul_zero, smul_zero, add_zero]
    have hC : ∀ r : Fin 1, Complex.ofReal
        (jordanCounterexample.firstMoment (fun _ ↦ 1, (6 : Fin 8)) k r) = 0 := by
      intro r
      have h0 := congrFun hL r
      have hpow : ∀ t : ℕ, B8 ^ t =
          ((jordanCounterexample.meanOp ^ t).map Complex.ofReal).reindex
            finProdFinEquiv finProdFinEquiv := by
        intro t
        induction t with
        | zero =>
          ext a b
          simp [Matrix.reindex_apply, Matrix.one_apply]
        | succ t ih =>
          rw [pow_succ, ih, pow_succ]
          ext a b
          simp only [Matrix.mul_apply, MJLS.complexMeanOp_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
          rw [← finProdFinEquiv.sum_comp]
          refine Finset.sum_congr rfl fun p _ ↦ by simp
      rw [jordanCounterexample.firstMoment_eq_blockSum_meanOp_pow, blockSum_apply,
        Complex.ofReal_sum]
      rw [complexBlockSumLin_apply, hpow k] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, complexModeKronVec_apply, Equiv.symm_apply_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ by simp
    ext r
    exact Complex.ofReal_eq_zero.mp (hC r)
  have hlim0 : Tendsto (jordanCounterexample.firstMoment (fun _ ↦ 1, (6 : Fin 8)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact (hfm0 k hk).symm
  rw [tendsto_pi_nhds]
  intro r
  have hc := (Filter.Tendsto.cesaro_smul (tendsto_pi_nhds.mp hlim0 r)).comp
    (tendsto_add_atTop_nat 1)
  refine hc.congr fun k ↦ ?_
  rw [jordanCounterexample.cesaroFirstMoment_eq]
  simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, Nat.cast_add, Nat.cast_one]

private theorem N8_mulVec_coords (x : Fin (8 * 1) → ℂ) :
    (N8 *ᵥ x) 0 = 2 * x 3 ∧
    (N8 *ᵥ x) 1 = 2 * x 0 - 2 * x 1 ∧
    (N8 *ᵥ x) 2 = -4 * x 1 - 2 * x 2 ∧
    (N8 *ᵥ x) 3 = 2 * x 4 + x 6 ∧
    (N8 *ᵥ x) 4 = 0 ∧
    (N8 *ᵥ x) 5 = -8 * x 7 ∧
    (N8 *ᵥ x) 6 = -2 * x 6 ∧
    (N8 *ᵥ x) 7 = x 6 - 2 * x 7 := by
  have hN : N8 = Matrix.of
      ![![(0 : ℂ), 0, 0, 2, 0, 0, 0, 0],
        ![2, -2, 0, 0, 0, 0, 0, 0],
        ![0, -4, -2, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 2, 0, 1, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, -8],
        ![0, 0, 0, 0, 0, 0, -2, 0],
        ![0, 0, 0, 0, 0, 0, 1, -2]] := by
    ext i j
    change (B8 - (2 : ℂ) • 1) i j = _
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, B8_eq]
    fin_cases i <;> fin_cases j <;> simp
  rw [hN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

private theorem N8_pow_three_ker_eq {x : Fin (8 * 1) → ℂ} (hx : (N8 ^ 3) *ᵥ x = 0) :
    x = x 0 • u1Vec + x 3 • u2Vec + x 4 • u3Vec + x 5 • w1Vec := by
  have h1 := N8_mulVec_coords x
  have h2 := N8_mulVec_coords (N8 *ᵥ x)
  have h3 := N8_mulVec_coords (N8 *ᵥ (N8 *ᵥ x))
  have hEq : (N8 ^ 3) *ᵥ x = N8 *ᵥ (N8 *ᵥ (N8 *ᵥ x)) := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [hEq] at hx
  have hr0 : (N8 *ᵥ (N8 *ᵥ (N8 *ᵥ x))) 0 = 0 := congrFun hx 0
  have hr1 : (N8 *ᵥ (N8 *ᵥ (N8 *ᵥ x))) 1 = 0 := congrFun hx 1
  have hr2 : (N8 *ᵥ (N8 *ᵥ (N8 *ᵥ x))) 2 = 0 := congrFun hx 2
  have hr5 : (N8 *ᵥ (N8 *ᵥ (N8 *ᵥ x))) 5 = 0 := congrFun hx 5
  rw [h3.1, h2.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.1] at hr0
  have hx6 : x 6 = 0 := by
    have : (-4 : ℂ) * x 6 = 0 := by linear_combination hr0
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [h3.2.2.2.2.2.1, h2.2.2.2.2.2.2.2, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, hx6] at hr5
  have hx7 : x 7 = 0 := by
    have : (-32 : ℂ) * x 7 = 0 := by linear_combination hr5
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [h3.2.1, h2.1, h2.2.1, h1.1, h1.2.1, h1.2.2.2.1, hx6] at hr1
  have hx1 : x 1 = x 0 - x 3 + x 4 := by
    have : (8 : ℂ) * (x 1 - (x 0 - x 3 + x 4)) = 0 := by linear_combination -hr1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
  rw [h3.2.2.1, h2.2.1, h2.2.2.1, h1.1, h1.2.1, h1.2.2.1, hx1] at hr2
  have hx2 : x 2 = -2 * x 0 + 4 * x 3 - 6 * x 4 := by
    have : (8 : ℂ) * (x 2 - (-2 * x 0 + 4 * x 3 - 6 * x 4)) = 0 := by linear_combination -hr2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
  ext i
  fin_cases i <;>
    simp [u1Vec, u2Vec, u3Vec, w1Vec, hx1, hx2, hx6, hx7] <;> ring

private theorem N8_pow_ker_le_three (t : ℕ) {x : Fin (8 * 1) → ℂ} (hx : (N8 ^ t) *ᵥ x = 0) :
    (N8 ^ 3) *ᵥ x = 0 := by
  have hstep : ∀ y : Fin (8 * 1) → ℂ, (N8 ^ 3) *ᵥ (N8 *ᵥ y) = 0 → (N8 ^ 3) *ᵥ y = 0 := by
    intro y hy
    have hy_span := N8_pow_three_ker_eq hy
    have hny := N8_mulVec_coords y
    have hy6 : (N8 *ᵥ y) 6 = 0 := by
      simpa [u1Vec, u2Vec, u3Vec, w1Vec] using congrFun hy_span 6
    have hy7 : (N8 *ᵥ y) 7 = 0 := by
      simpa [u1Vec, u2Vec, u3Vec, w1Vec] using congrFun hy_span 7
    have hy1 : (N8 *ᵥ y) 1 = (N8 *ᵥ y) 0 - (N8 *ᵥ y) 3 + (N8 *ᵥ y) 4 := by
      have := congrFun hy_span 1; simp [u1Vec, u2Vec, u3Vec, w1Vec] at this; linear_combination this
    have hy2 : (N8 *ᵥ y) 2 = -2 * (N8 *ᵥ y) 0 + 4 * (N8 *ᵥ y) 3 - 6 * (N8 *ᵥ y) 4 := by
      have := congrFun hy_span 2; simp [u1Vec, u2Vec, u3Vec, w1Vec] at this; linear_combination this
    have h6 : y 6 = 0 := by
      rw [hny.2.2.2.2.2.2.1] at hy6
      exact (mul_eq_zero.mp hy6).resolve_left (by norm_num)
    have h7 : y 7 = 0 := by
      rw [hny.2.2.2.2.2.2.2, h6, zero_sub, neg_eq_zero] at hy7
      exact (mul_eq_zero.mp hy7).resolve_left (by norm_num)
    have h1 : y 1 = y 0 - y 3 + y 4 := by
      rw [hny.1, hny.2.1, hny.2.2.2.1, hny.2.2.2.2.1, h6] at hy1
      have : (2 : ℂ) * (y 1 - (y 0 - y 3 + y 4)) = 0 := by linear_combination -hy1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have h2 : y 2 = -2 * y 0 + 4 * y 3 - 6 * y 4 := by
      rw [hny.1, hny.2.2.1, hny.2.2.2.1, hny.2.2.2.2.1, h6, h1] at hy2
      have : (2 : ℂ) * (y 2 - (-2 * y 0 + 4 * y 3 - 6 * y 4)) = 0 := by linear_combination -hy2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
    have hy_eq : y = y 0 • u1Vec + y 3 • u2Vec + y 4 • u3Vec + y 5 • w1Vec := by
      ext i
      fin_cases i <;> simp [u1Vec, u2Vec, u3Vec, w1Vec, h1, h2, h6, h7] <;> ring
    rw [hy_eq, show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, N8_mulVec_u1, N8_mulVec_u2, N8_mulVec_u3,
      N8_mulVec_w1, smul_zero, add_zero, zero_add]
  induction t generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec] at hx
    rw [hx, Matrix.mulVec_zero]
  | succ t ih =>
    by_cases hle : t + 1 ≤ 3
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, add_comm, pow_add, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    · have ht3 : 3 ≤ t := by omega
      rw [pow_succ, ← Matrix.mulVec_mulVec] at hx
      exact hstep x (ih hx)

private theorem elemJordanBlock_pow_mulVec_eq_zero {s t : ℕ} {μ : ℂ} (hμ : μ ≠ 0)
    {c : Fin s → ℂ} (hc : ((Matrix.elemJordanBlock s μ) ^ t) *ᵥ c = 0) : c = 0 := by
  have hone : ∀ v : Fin s → ℂ, Matrix.elemJordanBlock s μ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hback : ∀ d : ℕ, ∀ r : Fin s, s - 1 - r.1 ≤ d → v r = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hlast : ¬ (r.1 + 1 < s) := by omega
        have hrow := congrFun hv r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single r] at hrow
        · rw [Matrix.elemJordanBlock_apply_diag] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left hμ
        · intro j _ hjr
          have hj : j.1 ≠ r.1 + 1 := fun h ↦ hlast (h ▸ j.2)
          rw [Matrix.elemJordanBlock_apply_of_ne μ hjr.symm hj, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
      | succ d ih =>
        intro r hr
        by_cases hlt : r.1 + 1 < s
        · let r' : Fin s := ⟨r.1 + 1, hlt⟩
          have hr'0 : v r' = 0 := ih r' (by dsimp [r']; omega)
          have hrow := congrFun hv r
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          have hne : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
          have hsub : ∑ j : Fin s, Matrix.elemJordanBlock s μ r j * v j =
              ∑ j ∈ ({r, r'} : Finset (Fin s)), Matrix.elemJordanBlock s μ r j * v j := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_).symm
            have h1 : r ≠ j := fun h ↦ hnot (by simp [h])
            have h2 : j.1 ≠ r.1 + 1 := fun h ↦ hnot (by have : j = r' := Fin.ext h; simp [this])
            rw [Matrix.elemJordanBlock_apply_of_ne μ h1 h2, zero_mul]
          rw [hsub, Finset.sum_pair hne, Matrix.elemJordanBlock_apply_diag,
            Matrix.elemJordanBlock_apply_superdiag μ (show r'.1 = r.1 + 1 from rfl), hr'0,
            mul_zero, add_zero] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left hμ
        · exact ih r (by omega)
    ext r
    exact hback (s - 1) r (by omega)
  induction t generalizing c with
  | zero => simpa using hc
  | succ t ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec] at hc
    exact hone c (ih hc)

/-- **Basis-independent disproof of the Jordan branch of Algorithm 1 (`main.tex` lines 804–816)**:
for EVERY complex Jordan decomposition `(k, sizes, hsum, eigs, S)` of
`jordanCounterexample.complexMeanOp`, initial state `(![1], 6)` is excluded from the literal
block-indexed `literalJordanSatE`, even though it belongs to `Sat(E_{0})`. -/
theorem jordanCounterexample_notMem_literalJordanSatE {k : ℕ} (sizes : Fin k → ℕ)
    (eigs : Fin k → ℂ) (hsum : ∑ b, sizes b = 8 * 1)
    (S : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ)
    (hpos : ∀ b, 0 < sizes b) (hS : IsUnit S)
    (hJ : jordanCounterexample.complexMeanOp = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹) :
    (fun _ : Fin 1 ↦ (1 : ℝ), (6 : Fin 8)) ∉ literalJordanSatE sizes eigs hsum S {0} := by
  classical
  intro hmem
  have hSdet : IsUnit S.det := hS.map Matrix.detMonoidHom
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  let J := Matrix.jordanBlockMatrix sizes eigs hsum
  let Pb : Fin k → Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ :=
    fun b ↦ S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹
  -- Key algebraic properties of the block projections `Pb b`
  have hsum_diag : ∑ b : Fin k, jordanSingleBlockDiagMatrix sizes hsum b 0 = 1 := by
    ext row col
    obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e.surjective row
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e.surjective col
    rw [Matrix.sum_apply]
    by_cases h12 : b₁ = b₂
    · subst h12
      rw [Finset.sum_eq_single b₁]
      · rw [jordanSingleBlockDiagMatrix_apply_index]
        by_cases hr : r₁ = r₂
        · subst hr; simp
        · have hne : e ⟨b₁, r₁⟩ ≠ e ⟨b₁, r₂⟩ := fun h ↦ hr (eq_of_heq (Sigma.mk.inj_iff.mp
            (e.injective h)).2)
          have hval : r₂.1 ≠ r₁.1 := fun h ↦ hr (Fin.ext h.symm)
          simp [Matrix.one_apply_ne hne, hval]
      · intro b _ hb
        rw [jordanSingleBlockDiagMatrix_apply_index]
        simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · rw [Matrix.one_apply_ne (fun h ↦ h12 (congrArg Sigma.fst (e.injective h)))]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [jordanSingleBlockDiagMatrix_apply_index]
      split_ifs with hc
      · exact absurd (hc.1.trans hc.2.1.symm) h12
      · rfl
  have hsum_Pb : ∑ b : Fin k, Pb b = 1 := by
    simp only [Pb, ← Matrix.mul_sum, ← Matrix.sum_mul, hsum_diag, Matrix.mul_one, hSSinv]
  have hBsub_pow : ∀ (c : ℂ) (m : ℕ), (B8 - c • 1) ^ m = S * (J - c • 1) ^ m * S⁻¹ := by
    intro c m
    have h1 : B8 - c • 1 = S * (J - c • 1) * S⁻¹ := by
      change jordanCounterexample.complexMeanOp - c • 1 = S * (J - c • 1) * S⁻¹
      rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hSSinv]
    induction m with
    | zero => simp [hSSinv]
    | succ m ih =>
      rw [pow_succ, ih, h1]
      calc S * (J - c • 1) ^ m * S⁻¹ * (S * (J - c • 1) * S⁻¹)
          = S * (J - c • 1) ^ m * (S⁻¹ * S) * (J - c • 1) * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = S * ((J - c • 1) ^ m * (J - c • 1)) * S⁻¹ := by
            rw [hSinvS, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = S * (J - c • 1) ^ (m + 1) * S⁻¹ := by rw [pow_succ]
  have hPb_comm : ∀ (b : Fin k) (c : ℂ) (t : ℕ),
      (B8 - c • 1) ^ t * Pb b = Pb b * (B8 - c • 1) ^ t := by
    intro b c t
    have hdiag_comm : (J - c • 1) * jordanSingleBlockDiagMatrix sizes hsum b 0 =
        jordanSingleBlockDiagMatrix sizes hsum b 0 * (J - c • 1) := by
      ext row col
      obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e.surjective row
      obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e.surjective col
      rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, ← e.sum_comp,
        Fintype.sum_sigma]
      have hL : ∑ x : Fin k, ∑ r : Fin (sizes x),
          (J - c • 1) (e ⟨b₁, r₁⟩) (e ⟨x, r⟩) *
            jordanSingleBlockDiagMatrix sizes hsum b 0 (e ⟨x, r⟩) (e ⟨b₂, r₂⟩) =
          if b₂ = b then (J - c • 1) (e ⟨b₁, r₁⟩) (e ⟨b₂, r₂⟩) else 0 := by
        split_ifs with hb2
        · subst hb2
          rw [Finset.sum_eq_single b₂]
          · rw [Finset.sum_eq_single r₂]
            · rw [jordanSingleBlockDiagMatrix_apply_index]; simp
            · intro r _ hrr
              rw [jordanSingleBlockDiagMatrix_apply_index]
              have hval : r₂.1 ≠ r.1 := fun h ↦ hrr (Fin.ext h.symm)
              simp [hval]
            · intro h; exact absurd (Finset.mem_univ r₂) h
          · intro x _ hxb
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hxb]
          · intro h; exact absurd (Finset.mem_univ b₂) h
        · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hb2]
      have hR : ∑ x : Fin k, ∑ r : Fin (sizes x),
          jordanSingleBlockDiagMatrix sizes hsum b 0 (e ⟨b₁, r₁⟩) (e ⟨x, r⟩) *
            (J - c • 1) (e ⟨x, r⟩) (e ⟨b₂, r₂⟩) =
          if b₁ = b then (J - c • 1) (e ⟨b₁, r₁⟩) (e ⟨b₂, r₂⟩) else 0 := by
        split_ifs with hb1
        · subst hb1
          rw [Finset.sum_eq_single b₁]
          · rw [Finset.sum_eq_single r₁]
            · rw [jordanSingleBlockDiagMatrix_apply_index]; simp
            · intro r _ hrr
              rw [jordanSingleBlockDiagMatrix_apply_index]
              have hval : r.1 ≠ r₁.1 := fun h ↦ hrr (Fin.ext h)
              simp [hval]
            · intro h; exact absurd (Finset.mem_univ r₁) h
          · intro x _ hxb
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hxb]
          · intro h; exact absurd (Finset.mem_univ b₁) h
        · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hb1]
      rw [hL, hR]
      by_cases h12 : b₁ = b₂
      · subst h12; rfl
      · have hzero : (J - c • 1) (e ⟨b₁, r₁⟩) (e ⟨b₂, r₂⟩) = 0 := by
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [J, e]
          rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ h12,
            Matrix.one_apply_ne (fun h ↦ h12 (congrArg Sigma.fst (e.injective h)))]
          simp
        rw [hzero]; split_ifs <;> rfl
    have hpow_comm : (J - c • 1) ^ t * jordanSingleBlockDiagMatrix sizes hsum b 0 =
        jordanSingleBlockDiagMatrix sizes hsum b 0 * (J - c • 1) ^ t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, Matrix.mul_assoc, hdiag_comm, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    rw [hBsub_pow c t]
    dsimp [Pb]
    calc S * (J - c • 1) ^ t * S⁻¹ * (S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹)
        = S * ((J - c • 1) ^ t * jordanSingleBlockDiagMatrix sizes hsum b 0) * S⁻¹ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul]
      _ = S * (jordanSingleBlockDiagMatrix sizes hsum b 0 * (J - c • 1) ^ t) * S⁻¹ := by
            rw [hpow_comm]
      _ = S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹ * (S * (J - c • 1) ^ t * S⁻¹) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul]
  -- Helper: action of `(J - c • 1)^t` on a vector supported in block `b`
  have hshift_J : ∀ (c : ℂ),
      J - c • 1 = Matrix.jordanBlockMatrix sizes (fun b ↦ eigs b - c) hsum := by
    intro c
    ext row col
    obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e.surjective row
    obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e.surjective col
    by_cases h12 : b₁ = b₂
    · subst h12
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      dsimp only [J, e]
      rw [Matrix.jordanBlockMatrix_apply_block_eq, Matrix.jordanBlockMatrix_apply_block_eq]
      by_cases hr : r₁ = r₂
      · subst hr
        simp
      · have hne : e ⟨b₁, r₁⟩ ≠ e ⟨b₁, r₂⟩ := fun h ↦ hr (eq_of_heq (Sigma.mk.inj_iff.mp
          (e.injective h)).2)
        rw [Matrix.one_apply_ne hne, mul_zero, sub_zero]
        by_cases hsup : r₂.1 = r₁.1 + 1
        · rw [Matrix.elemJordanBlock_apply_superdiag _ hsup,
            Matrix.elemJordanBlock_apply_superdiag _ hsup]
        · rw [Matrix.elemJordanBlock_apply_of_ne _ hr hsup,
            Matrix.elemJordanBlock_apply_of_ne _ hr hsup]
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      dsimp only [J, e]
      rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ h12,
        Matrix.jordanBlockMatrix_apply_block_ne _ _ _ h12,
        Matrix.one_apply_ne (fun h ↦ h12 (congrArg Sigma.fst (e.injective h)))]
      simp
  -- Helper: if `(B8 - c • 1)^t *ᵥ x = 0` and `eigs b ≠ c`, then `Pb b *ᵥ x = 0`
  have hPb_zero_of_ne : ∀ (b : Fin k) (c : ℂ) (t : ℕ) (x : Fin (8 * 1) → ℂ),
      eigs b ≠ c → ((B8 - c • 1) ^ t) *ᵥ x = 0 → Pb b *ᵥ x = 0 := by
    intro b c t x hne hx
    have hcomm : ((B8 - c • 1) ^ t) *ᵥ (Pb b *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, hPb_comm b c t, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    let y : Fin (8 * 1) → ℂ := jordanSingleBlockDiagMatrix sizes hsum b 0 *ᵥ (S⁻¹ *ᵥ x)
    have hy_supp : ∀ (b' : Fin k) (r' : Fin (sizes b')), b' ≠ b → y (e ⟨b', r'⟩) = 0 := by
      intro b' r' hbb'
      simp only [y, Matrix.mulVec, dotProduct]
      rw [← e.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hbb']
    have hJy : ((J - c • 1) ^ t) *ᵥ y = 0 := by
      have hPb_eq : Pb b *ᵥ x = S *ᵥ y := by
        dsimp [Pb, y]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hPb_eq, hBsub_pow c t, Matrix.mulVec_mulVec] at hcomm
      have hmul := congrArg (S⁻¹ *ᵥ ·) hcomm
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
      have hsimp : S⁻¹ * (S * (J - c • 1) ^ t * S⁻¹ * S) = (J - c • 1) ^ t := by
        simp only [Matrix.mul_assoc]
        rw [hSinvS, Matrix.mul_one, ← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul]
      rwa [hsimp] at hmul
    have hblock_zero : (fun r : Fin (sizes b) ↦ y (e ⟨b, r⟩)) = 0 := by
      refine elemJordanBlock_pow_mulVec_eq_zero (t := t) (sub_ne_zero.mpr hne) ?_
      ext r₁
      have hrow := congrFun hJy (e ⟨b, r₁⟩)
      rw [hshift_J c] at hrow
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
      rw [← e.sum_comp, Fintype.sum_sigma] at hrow
      rw [Finset.sum_eq_single b] at hrow
      · refine Eq.trans (Finset.sum_congr rfl fun r₂ _ ↦ ?_) hrow
        rw [jordanBlockMatrix_pow_apply_block_eq]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
        rw [hy_supp b' r₂ hb', mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hy0 : y = 0 := by
      ext idx
      obtain ⟨⟨b', r'⟩, rfl⟩ := e.surjective idx
      by_cases hb' : b' = b
      · subst hb'; exact congrFun hblock_zero r'
      · exact hy_supp b' r' hb'
    dsimp [Pb]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show jordanSingleBlockDiagMatrix sizes hsum b 0 *ᵥ (S⁻¹ *ᵥ x) = y from rfl, hy0,
      Matrix.mulVec_zero]
  -- Helper: `(B8 - eigs b • 1) ^ sizes b` annihilates `S.col (e ⟨b, r⟩)` and `Pb b *ᵥ x`
  have hPb_annih : ∀ (b : Fin k) (x : Fin (8 * 1) → ℂ),
      ((B8 - eigs b • 1) ^ sizes b) *ᵥ (Pb b *ᵥ x) = 0 := by
    intro b x
    dsimp [Pb]
    rw [hBsub_pow (eigs b) (sizes b), Matrix.mulVec_mulVec]
    have hprod : (J - eigs b • 1) ^ sizes b * jordanSingleBlockDiagMatrix sizes hsum b 0 = 0 := by
      rw [hshift_J (eigs b)]
      ext row col
      obtain ⟨⟨b₁, r₁⟩, rfl⟩ := e.surjective row
      obtain ⟨⟨b₂, r₂⟩, rfl⟩ := e.surjective col
      rw [Matrix.mul_apply, Matrix.zero_apply, ← e.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
      rw [jordanSingleBlockDiagMatrix_apply_index]
      split_ifs with hc
      · obtain ⟨hb'b, _, hr'⟩ := hc
        subst hb'b
        by_cases h1 : b₁ = b'
        · subst h1
          rw [jordanBlockMatrix_pow_apply_block_eq, elemJordanBlock_pow_apply]
          split_ifs with hle
          · have hgt : 0 < sizes b₁ - (r'.1 - r₁.1) := by omega
            simp [zero_pow hgt.ne']
          · simp
        · rw [jordanBlockMatrix_pow_apply_block_ne _ _ _ _ h1, zero_mul]
      · simp
    have hzero : S * (J - eigs b • 1) ^ sizes b * S⁻¹ *
        (S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹) = 0 := by
      calc S * (J - eigs b • 1) ^ sizes b * S⁻¹ *
            (S * jordanSingleBlockDiagMatrix sizes hsum b 0 * S⁻¹)
          = S * ((J - eigs b • 1) ^ sizes b * jordanSingleBlockDiagMatrix sizes hsum b 0) *
              S⁻¹ := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul]
        _ = 0 := by rw [hprod, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, Matrix.zero_mulVec]
  -- Step 1: Bound `∑_{b | eigs b = 2} sizes b ≤ 4` using the `4`-dimensional kernel `ker(N8^3)`.
  let idx2 : Finset (Fin (8 * 1)) := Finset.univ.filter fun q ↦ eigs (e.symm q).1 = 2
  have hcol_ker : ∀ q ∈ idx2, (N8 ^ 3) *ᵥ S.col q = 0 := by
    intro q hq
    obtain ⟨⟨b, r⟩, rfl⟩ := e.surjective q
    have heb : eigs b = 2 := by
      have := (Finset.mem_filter.mp hq).2
      simpa [e] using this
    have hPb_col : Pb b *ᵥ S.col (e ⟨b, r⟩) = S.col (e ⟨b, r⟩) := by
      have hSinv_col : S⁻¹ *ᵥ S.col (e ⟨b, r⟩) = Pi.single (e ⟨b, r⟩) 1 := by
        ext j
        change (S⁻¹ * S) j (e ⟨b, r⟩) = _
        rw [hSinvS, Matrix.one_apply, Pi.single_apply]
      dsimp [Pb]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSinv_col, Matrix.mulVec_single_one]
      have hdiag_col :
          (jordanSingleBlockDiagMatrix sizes hsum b 0).col (e ⟨b, r⟩) =
            Pi.single (e ⟨b, r⟩) 1 := by
        ext j
        obtain ⟨⟨b', r'⟩, rfl⟩ := e.surjective j
        rw [Matrix.col_apply, jordanSingleBlockDiagMatrix_apply_index, Pi.single_apply]
        by_cases h : b' = b ∧ r.1 = r'.1
        · have heq : e ⟨b', r'⟩ = e ⟨b, r⟩ := by
            obtain ⟨rfl, hr⟩ := h
            exact congrArg (fun x ↦ e ⟨b', x⟩) (Fin.ext hr.symm)
          simp [h.1, h.2, heq]
        · have hne : e ⟨b', r'⟩ ≠ e ⟨b, r⟩ := fun heq ↦ h (by
            have hsig := e.injective heq
            have hb : b' = b := congrArg Sigma.fst hsig
            subst hb
            have hr : r' = r := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
            exact ⟨rfl, congrArg Fin.val hr.symm⟩)
          simp only [hne, ↓reduceIte]
          split_ifs with hc
          · exact absurd ⟨hc.1, by omega⟩ h
          · rfl
      rw [hdiag_col, Matrix.mulVec_single_one]
    have hann := hPb_annih b (S.col (e ⟨b, r⟩))
    rw [heb, hPb_col] at hann
    exact N8_pow_ker_le_three (sizes b) hann
  have hcard_le4 : idx2.card ≤ 4 := by
    let π : (Fin (8 * 1) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun x ↦ ![x 0, x 3, x 4, x 5]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    have hli_S : LinearIndependent ℂ (fun q : idx2 ↦ S.col q.1) := by
      have hli_all : LinearIndependent ℂ (fun q : Fin (8 * 1) ↦ S.col q) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hMg : S *ᵥ g = 0 := by
          ext i
          have hi := congrFun hg i
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
        have hg0 : g = 0 := by
          have := congrArg (S⁻¹ *ᵥ ·) hMg
          rwa [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        intro i; exact congrFun hg0 i
      exact hli_all.comp Subtype.val Subtype.val_injective
    have hli_π : LinearIndependent ℂ (fun q : idx2 ↦ π (S.col q.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_ker : (N8 ^ 3) *ᵥ (∑ q : idx2, g q • S.col q.1) = 0 := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [Matrix.mulVec_smul, hcol_ker q.1 q.2, smul_zero]
      have hπ0 : π (∑ q : idx2, g q • S.col q.1) = 0 := by
        rw [map_sum]
        simpa [map_smul] using hg
      have hspan := N8_pow_three_ker_eq hsum_ker
      have hc0 : (∑ q : idx2, g q • S.col q.1) 0 = 0 := congrFun hπ0 0
      have hc3 : (∑ q : idx2, g q • S.col q.1) 3 = 0 := congrFun hπ0 1
      have hc4 : (∑ q : idx2, g q • S.col q.1) 4 = 0 := congrFun hπ0 2
      have hc5 : (∑ q : idx2, g q • S.col q.1) 5 = 0 := congrFun hπ0 3
      rw [hc0, hc3, hc4, hc5, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero,
        add_zero] at hspan
      exact Fintype.linearIndependent_iff.mp hli_S g hspan
    have hle := hli_π.fintype_card_le_finrank
    simpa [Fintype.card_coe, Module.finrank_fin_fun] using hle
  have hsum_sizes_le4 : ∑ b : Fin k with eigs b = 2, sizes b ≤ 4 := by
    have hcard_eq : idx2.card = ∑ b : Fin k with eigs b = 2, sizes b := by
      have hbij : idx2 = (Finset.univ.filter fun b : Fin k ↦ eigs b = 2).biUnion
          fun b ↦ Finset.univ.image fun r : Fin (sizes b) ↦ e ⟨b, r⟩ := by
        ext q
        obtain ⟨⟨b, r⟩, rfl⟩ := e.surjective q
        simp only [idx2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Equiv.symm_apply_apply]
        constructor
        · intro h; exact ⟨b, h, r, rfl⟩
        · rintro ⟨b', hb', r', heq⟩
          have hb : b' = b := congrArg Sigma.fst (e.injective heq)
          exact hb ▸ hb'
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
          eq_of_heq (Sigma.mk.inj_iff.mp (e.injective heq)).2]
        simp
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
        exact hne (congrArg Sigma.fst (e.injective heq)).symm
    omega
  -- Step 2: There exists a block `bStar` with `eigs bStar = 2` and `3 ≤ sizes bStar`.
  have hex_bStar : ∃ bStar : Fin k, eigs bStar = 2 ∧ 3 ≤ sizes bStar := by
    by_contra hall
    push Not at hall
    have hN2_u3 : (N8 ^ 2) *ᵥ u3Vec = 0 := by
      have hdecomp : u3Vec = ∑ b : Fin k, Pb b *ᵥ u3Vec := by
        rw [← Matrix.sum_mulVec, hsum_Pb, Matrix.one_mulVec]
      rw [hdecomp, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb2 : eigs b = 2
      · have hle2 : sizes b ≤ 2 := Nat.lt_succ_iff.mp (hall b hb2)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle2
        rw [hd, pow_add, ← Matrix.mulVec_mulVec]
        have hann := hPb_annih b u3Vec
        rw [hb2] at hann
        rw [show N8 = B8 - (2 : ℂ) • 1 from rfl, hann, Matrix.mulVec_zero]
      · have hN3_u3 : (N8 ^ 3) *ᵥ u3Vec = 0 := by
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, N8_mulVec_u3, Matrix.mulVec_smul, N8_mulVec_u2,
            Matrix.mulVec_smul, Matrix.mulVec_smul, N8_mulVec_u1, smul_zero, smul_zero]
        rw [hPb_zero_of_ne b 2 3 u3Vec hb2 hN3_u3, Matrix.mulVec_zero]
    have hN2_u3' : (N8 ^ 2) *ᵥ u3Vec = (4 : ℂ) • u1Vec := by
      rw [sq, ← Matrix.mulVec_mulVec, N8_mulVec_u3, Matrix.mulVec_smul, N8_mulVec_u2, smul_smul]
      norm_num
    rw [hN2_u3'] at hN2_u3
    have h0 := congrFun hN2_u3 0
    simp [u1Vec] at h0
  obtain ⟨bStar, hbStar_eig, hbStar_sz⟩ := hex_bStar
  -- Every OTHER block with eigenvalue `2` has size `1`.
  have hother_sz : ∀ b : Fin k, eigs b = 2 → b ≠ bStar → sizes b = 1 := by
    intro b hb2 hne
    have hpair : sizes b + sizes bStar ≤ ∑ b' : Fin k with eigs b' = 2, sizes b' := by
      have hsub : ({b, bStar} : Finset (Fin k)) ⊆ Finset.univ.filter fun b' ↦ eigs b' = 2 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbStar_eig⟩
      have hle : ∑ x ∈ ({b, bStar} : Finset (Fin k)), sizes x ≤
          ∑ b' : Fin k with eigs b' = 2, sizes b' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      rwa [Finset.sum_pair hne] at hle
    have hposb : 0 < sizes b := hpos b
    omega
  -- Step 3: Let `vStar := Pb bStar *ᵥ e6`. Show `N8 *ᵥ vStar = u1Vec` and `vStar ∈ im(N8)`.
  let e6 : Fin (8 * 1) → ℂ := complexModeKronVec (fun _ : Fin 1 ↦ (1 : ℝ), (6 : Fin 8))
  let vStar : Fin (8 * 1) → ℂ := Pb bStar *ᵥ e6
  have hPb_e6_eq : ∀ b : Fin k, eigs b = 2 → Pb b *ᵥ e6 = Pb b *ᵥ p2Vec := by
    intro b hb2
    rw [show e6 = p2Vec + r0Vec from e6_eq_p2_add_r0, Matrix.mulVec_add]
    have hr0_0 : Pb b *ᵥ r0Vec = 0 := by
      refine hPb_zero_of_ne b 0 3 r0Vec (by rw [hb2]; norm_num) ?_
      simpa using B8_pow_three_mulVec_r0
    rw [hr0_0, add_zero]
  have hN_vStar : N8 *ᵥ vStar = u1Vec := by
    have hsum_p2 : ∑ b : Fin k with eigs b = 2, Pb b *ᵥ p2Vec = p2Vec := by
      have htot : ∑ b : Fin k, Pb b *ᵥ p2Vec = p2Vec := by
        rw [← Matrix.sum_mulVec, hsum_Pb, Matrix.one_mulVec]
      conv_rhs => rw [← htot]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot ↦ ?_
      have hne2 : eigs b ≠ 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      have hN2_p2 : (N8 ^ 2) *ᵥ p2Vec = 0 := by
        rw [sq, ← Matrix.mulVec_mulVec, N8_mulVec_p2, N8_mulVec_u1]
      exact hPb_zero_of_ne b 2 2 p2Vec hne2 hN2_p2
    have hN_other : ∀ b : Fin k, eigs b = 2 → b ≠ bStar → N8 *ᵥ (Pb b *ᵥ p2Vec) = 0 := by
      intro b hb2 hne
      have h1 := hPb_annih b p2Vec
      rw [hb2, hother_sz b hb2 hne, pow_one] at h1
      exact h1
    have hN_sum : ∑ b : Fin k with eigs b = 2, N8 *ᵥ (Pb b *ᵥ p2Vec) = u1Vec := by
      rw [← Matrix.mulVec_sum, hsum_p2, N8_mulVec_p2]
    rw [Finset.sum_eq_single bStar] at hN_sum
    · rw [← hPb_e6_eq bStar hbStar_eig] at hN_sum
      exact hN_sum
    · intro b hb hne
      exact hN_other b (Finset.mem_filter.mp hb).2 hne
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ bStar, hbStar_eig⟩) h
  -- Show `vStar ∈ im(N8)` on `ker(N8^3)`, hence `vStar = α • u1Vec + β • u2Vec`!
  have hvStar_im : ∃ z : Fin (8 * 1) → ℂ, (N8 ^ 3) *ᵥ z = 0 ∧ N8 *ᵥ z = vStar := by
    have hN2_vStar : (N8 ^ 2) *ᵥ vStar = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, hN_vStar, N8_mulVec_u1]
    -- Write `vStar = S *ᵥ y` where `y` is supported on block `bStar` and `N_J^2 *ᵥ y = 0`.
    let y : Fin (8 * 1) → ℂ := jordanSingleBlockDiagMatrix sizes hsum bStar 0 *ᵥ (S⁻¹ *ᵥ e6)
    have hvStar_eq : vStar = S *ᵥ y := by
      dsimp [vStar, Pb, y]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hy_supp : ∀ (b' : Fin k) (r' : Fin (sizes b')), b' ≠ bStar → y (e ⟨b', r'⟩) = 0 := by
      intro b' r' hne
      simp only [y, Matrix.mulVec, dotProduct]
      rw [← e.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [jordanSingleBlockDiagMatrix_apply_index]; simp [hne]
    have hJy2 : ((J - (2 : ℂ) • 1) ^ 2) *ᵥ y = 0 := by
      have h1 : N8 = S * (J - (2 : ℂ) • 1) * S⁻¹ := by
        change jordanCounterexample.complexMeanOp - (2 : ℂ) • 1 = S * (J - (2 : ℂ) • 1) * S⁻¹
        rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hSSinv]
      have h2 : N8 ^ 2 = S * (J - (2 : ℂ) • 1) ^ 2 * S⁻¹ := by
        rw [sq, h1, sq]
        calc S * (J - (2 : ℂ) • 1) * S⁻¹ * (S * (J - (2 : ℂ) • 1) * S⁻¹)
            = S * (J - (2 : ℂ) • 1) * (S⁻¹ * S) * (J - (2 : ℂ) • 1) * S⁻¹ := by
                simp [Matrix.mul_assoc]
          _ = S * ((J - (2 : ℂ) • 1) * (J - (2 : ℂ) • 1)) * S⁻¹ := by
              rw [hSinvS, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hvStar_eq, h2, Matrix.mulVec_mulVec] at hN2_vStar
      have hmul := congrArg (S⁻¹ *ᵥ ·) hN2_vStar
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
      have hsimp : S⁻¹ * (S * (J - (2 : ℂ) • 1) ^ 2 * S⁻¹ * S) = (J - (2 : ℂ) • 1) ^ 2 := by
        simp only [Matrix.mul_assoc]
        rw [hSinvS, Matrix.mul_one, ← Matrix.mul_assoc S⁻¹, hSinvS, Matrix.one_mul]
      rwa [hsimp] at hmul
    -- Because `(J_bStar - 2I)^2 *ᵥ y_bStar = 0` and `sizes bStar ≥ 3`, the last coordinate of `y`
    -- vanishes! Hence `y` is in the image of `(J - 2I)` on block `bStar`!
    have hy_last : y (e ⟨bStar, ⟨sizes bStar - 1, by omega⟩⟩) = 0 := by
      have hrow := congrFun hJy2 (e ⟨bStar, ⟨sizes bStar - 3, by omega⟩⟩)
      rw [hshift_J 2] at hrow
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single bStar] at hrow
      · rw [Finset.sum_eq_single ⟨sizes bStar - 1, by omega⟩] at hrow
        · rw [jordanBlockMatrix_pow_apply_block_eq, elemJordanBlock_pow_apply, hbStar_eig,
            sub_self] at hrow
          have hle : sizes bStar - 3 ≤ sizes bStar - 1 := by omega
          have hdiff : sizes bStar - 1 - (sizes bStar - 3) = 2 := by omega
          simp only [hle, ↓reduceIte, hdiff, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
            mul_one, one_mul] at hrow
          exact hrow
        · intro r' _ hne
          rw [jordanBlockMatrix_pow_apply_block_eq, elemJordanBlock_pow_apply, hbStar_eig,
            sub_self]
          split_ifs with hle
          · by_cases hlt2 : r'.1 - (sizes bStar - 3) < 2
            · have hpos2 : 0 < 2 - (r'.1 - (sizes bStar - 3)) := by omega
              simp [zero_pow hpos2.ne']
            · have hval : r'.1 = sizes bStar - 1 := by omega
              exact absurd (Fin.ext hval) hne
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        rw [hy_supp b' r' hb', mul_zero]
      · intro h; exact absurd (Finset.mem_univ bStar) h
    -- Construct preimage `w` supported on block `bStar` shifted down by `1`:
    let wAux : (b : Fin k) × Fin (sizes b) → ℂ := fun p ↦
      if h1 : p.1 = bStar then
        if h2 : 0 < p.2.1 then
          y (e ⟨bStar, ⟨p.2.1 - 1, by have hlt : p.2.1 < sizes bStar := h1 ▸ p.2.2; omega⟩⟩)
        else 0
      else 0
    let w : Fin (8 * 1) → ℂ := fun idx ↦ wAux (e.symm idx)
    have hw_apply : ∀ (b' : Fin k) (r' : Fin (sizes b')),
        w (e ⟨b', r'⟩) = if h1 : b' = bStar then
          if h2 : 0 < r'.1 then
            y (e ⟨bStar, ⟨r'.1 - 1, by have hlt : r'.1 < sizes bStar := h1 ▸ r'.2; omega⟩⟩)
          else 0 else 0 := by
      intro b' r'
      dsimp only [w]
      rw [Equiv.symm_apply_apply]
    have hJw : (J - (2 : ℂ) • 1) *ᵥ w = y := by
      ext idx
      obtain ⟨⟨b', r'⟩, rfl⟩ := e.surjective idx
      rw [hshift_J 2]
      simp only [Matrix.mulVec, dotProduct]
      rw [← e.sum_comp, Fintype.sum_sigma]
      by_cases hb' : b' = bStar
      · subst hb'
        rw [Finset.sum_eq_single b']
        · by_cases hlt : r'.1 + 1 < sizes b'
          · rw [Finset.sum_eq_single ⟨r'.1 + 1, hlt⟩]
            · rw [Matrix.jordanBlockMatrix_apply_block_eq,
                Matrix.elemJordanBlock_apply_superdiag _ (show (⟨r'.1 + 1, hlt⟩ : Fin _).1 =
                  r'.1 + 1 from rfl), one_mul, hw_apply]
              simp
            · intro r₂ _ hr2
              rw [Matrix.jordanBlockMatrix_apply_block_eq]
              by_cases heq : r' = r₂
              · subst heq
                rw [Matrix.elemJordanBlock_apply_diag, hbStar_eig, sub_self, zero_mul]
              · have hne_sup : r₂.1 ≠ r'.1 + 1 := fun h ↦ hr2 (Fin.ext h)
                rw [Matrix.elemJordanBlock_apply_of_ne _ heq hne_sup, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hlast : r' = ⟨sizes b' - 1, by omega⟩ :=
              Fin.ext (show r'.1 = sizes b' - 1 by have := r'.2; omega)
            rw [hlast, hy_last]
            refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
            rw [Matrix.jordanBlockMatrix_apply_block_eq]
            by_cases heq : (⟨sizes b' - 1, by omega⟩ : Fin (sizes b')) = r₂
            · subst heq
              rw [Matrix.elemJordanBlock_apply_diag, hbStar_eig, sub_self, zero_mul]
            · have hne_sup : r₂.1 ≠ (sizes b' - 1) + 1 := by omega
              rw [Matrix.elemJordanBlock_apply_of_ne _ heq hne_sup, zero_mul]
        · intro b₂ _ hb2
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          simp [hw_apply, hb2]
        · intro h; exact absurd (Finset.mem_univ b') h
      · rw [hy_supp b' r' hb']
        refine Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
        by_cases h2 : b₂ = bStar
        · subst h2
          rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ hb', zero_mul]
        · simp [hw_apply, h2]
    have hN1 : N8 *ᵥ (S *ᵥ w) = vStar := by
      have h1 : N8 = S * (J - (2 : ℂ) • 1) * S⁻¹ := by
        change jordanCounterexample.complexMeanOp - (2 : ℂ) • 1 = S * (J - (2 : ℂ) • 1) * S⁻¹
        rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hSSinv]
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSinvS, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hJw, ← hvStar_eq]
    refine ⟨S *ᵥ w, ?_, hN1⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec, hN1, hN2_vStar]
  -- Step 4: `vStar = α • u1Vec + (1/2) • u2Vec` forces `complexBlockSumLin vStar 0 = 2 ≠ 0`,
  -- contradicting `block_proj_eq_zero_of_mem_literalJordanSatE`!
  obtain ⟨z, hzker, hNz⟩ := hvStar_im
  have hz_span := N8_pow_three_ker_eq hzker
  have hvStar_form : vStar = (2 * z 3) • u1Vec + (2 * z 4) • u2Vec := by
    conv_lhs => rw [← hNz, hz_span]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, N8_mulVec_u1, N8_mulVec_u2, N8_mulVec_u3,
      N8_mulVec_w1, smul_zero, add_zero, zero_add, smul_smul, mul_comm]
  have h2z4 : 2 * z 4 = 1 / 2 := by
    have h := hN_vStar
    rw [hvStar_form, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, N8_mulVec_u1,
      N8_mulVec_u2, smul_zero, zero_add, smul_smul] at h
    have h0 := congrFun h 0
    simp [u1Vec] at h0
    linear_combination h0 / 2
  have hproj_ne : complexBlockSumLin 8 1 vStar 0 = 2 := by
    rw [hvStar_form, h2z4, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hLu1 : complexBlockSumLin 8 1 u1Vec 0 = 0 := by
      rw [complexBlockSumLin_apply]
      simp [Fin.sum_univ_eight, finProdFinEquiv, u1Vec]
      norm_num
    have hLu2 : complexBlockSumLin 8 1 u2Vec 0 = 4 := by
      rw [complexBlockSumLin_apply]
      simp [Fin.sum_univ_eight, finProdFinEquiv, u2Vec]
    rw [hLu1, hLu2]
    norm_num
  have hdiv : IsDivergingJordanPair (eigs bStar) 0 := by
    rw [isDivergingJordanPair_iff, hbStar_eig]
    left
    norm_num
  have hproj0 := congrFun (block_proj_eq_zero_of_mem_literalJordanSatE hmem bStar 0 hdiv) 0
  change complexBlockSumLin 8 1 vStar 0 = 0 at hproj0
  rw [hproj_ne] at hproj0
  norm_num at hproj0

/-- Corollary: `Sat(E_{0}) ≠ literalJordanSatE` for EVERY complex Jordan decomposition of
`jordanCounterexample.complexMeanOp` (`main.tex` lines 804–816). -/
theorem jordanCounterexample_sat_longTermExp_ne_literalJordanSatE {APx APθ : Type u}
    (BL : BaseLabeling 8 1 APx APθ) {k : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = 8 * 1) (S : Matrix (Fin (8 * 1)) (Fin (8 * 1)) ℂ)
    (hpos : ∀ b, 0 < sizes b) (hS : IsUnit S)
    (hJ : jordanCounterexample.complexMeanOp = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹) :
    satSet jordanCounterexample (extendedLabeling jordanCounterexample BL)
        (.atom (.longTermExp {0} (Cslib.Polyhedra.isPolytope_singleton 0))) ≠
      literalJordanSatE sizes eigs hsum S {0} := by
  intro heq
  have hmem := jordanCounterexample_mem_sat_longTermExp BL
  rw [heq] at hmem
  exact jordanCounterexample_notMem_literalJordanSatE sizes eigs hsum S hpos hS hJ hmem


end Papers.arxiv_2606_24880
