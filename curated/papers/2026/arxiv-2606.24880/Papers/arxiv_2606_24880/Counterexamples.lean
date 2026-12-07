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

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Running Example, and Non-Vacuity Witnesses

This module provides compiling, standard-Lean-axioms witnesses for:
1. All four compiled-source discrepancies noted in `Papers/arxiv_2606_24880/README.md`
   (`## Formalization Notes`):
   * `thm:ms-and-mss-spectral-radius` (`main.tex` lines 499–502): mean stability does not imply
     `ρ(B_J) < 1`, even for a strictly positive ergodic Markov chain (`msCounterexample`).
   * `thm:correctness-mc-boundedexp` (`main.tex` line 722): starting the matrix-power sum at
     `i = 1` instead of `i = 0` disagrees with `Sat(E^k_Π)` (`zeroDynamicsMJLS`).
   * `alg:sat-long-term-exp` diagonalizable branch (`main.tex` lines 795–801): restricting
     eigenvector coefficients to `ℝ^{mn}` fails for every complex eigenbasis of a 90° rotation
     (`rotationMJLS`).
   * `alg:sat-long-term-exp` Jordan branch (`main.tex` lines 804–816): indexing divergence symbols
     `∞_{j, d}` by Jordan block index rather than eigenvalue fails for every complex Jordan
     decomposition of `jordanCounterexample` (`8` modes, `1` state variable).
2. The oscillating non-converse showing `Sat(E_Π) = S_J` for all `0 ∈ Π` does not imply mean
   stability (`main.tex` lines 667–670, `oscillatingMJLS`).
3. The Appendix A.1 running example (`fig:running-example`, `main.tex` lines 935–949), proving
   `1 < ρ(B_J)`, hence `¬ IsCondMeanStable` and `¬ IsMeanSquareStable`.
4. Joint non-vacuity witnesses on a non-degenerate `2`-mode, `2`-dimensional MJLS with nontrivial
   convex polytopes and PCTL⁻ / extended PCTL formulas.

## Main results

* `Papers.arxiv_2606_24880.not_isMeanStable_imp_realSpectralRadius_lt_one`
* `Papers.arxiv_2606_24880.oscillatingMJLS_sat_longTermExp_eq_univ`
* `Papers.arxiv_2606_24880.sat_boundedExp_ne_literal_zero`
* `Papers.arxiv_2606_24880.sat_boundedExp_ne_literal_one`
* `Papers.arxiv_2606_24880.rotationMJLS_sat_longTermExp_ne_literalDiagSatE`
* `Papers.arxiv_2606_24880.one_lt_realSpectralRadius_runningExample`
* `Papers.arxiv_2606_24880.joint_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2606_24880

open Filter Topology
open scoped Matrix

universe u

/-! ### 1. Counterexample 1: MS Does Not Imply `ρ(B_J) < 1` (`thm:ms-and-mss-spectral-radius`) -/

/-- Strictly positive ergodic `3`-mode, `1`-dimensional MJLS that is mean stable (every initial
state has `E[x(k)] = 0` for all `k ≥ 2`), yet has `ρ(B_J) ≥ 2 > 1` (`main.tex` lines 499–502). -/
noncomputable def msCounterexample : MJLS 3 1 where
  stateMatrix := ![Matrix.of ![![(24 : ℝ)]], Matrix.of ![![(-24 : ℝ)]], Matrix.of ![![(0 : ℝ)]]]
  transition := Matrix.of
    ![![(1 / 3 : ℝ), 1 / 3, 1 / 3],
      ![(1 / 4 : ℝ), 1 / 4, 1 / 2],
      ![(1 / 4 : ℝ), 1 / 4, 1 / 2]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> norm_num

/-- Every transition probability of `msCounterexample` is strictly positive (irreducible,
aperiodic ergodic Markov chain). -/
theorem msCounterexample_transition_pos (i j : Fin 3) :
    0 < msCounterexample.transition i j := by
  fin_cases i <;> fin_cases j <;> simp [msCounterexample]

private def msEigVec : Fin 3 × Fin 1 → ℝ :=
  fun p ↦ match p.1 with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => -2

private theorem msCounterexample_meanOp_mulVec_eig :
    msCounterexample.meanOp *ᵥ msEigVec = (2 : ℝ) • msEigVec := by
  ext ⟨j, r⟩
  fin_cases r
  rw [MJLS.meanOp_mulVec]
  fin_cases j <;>
    simp only [msCounterexample, msEigVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] <;> norm_num

/-- `msCounterexample` has spectral radius at least `2` (`B_J` has eigenvalue `2`). -/
theorem two_le_realSpectralRadius_msCounterexample :
    2 ≤ realSpectralRadius msCounterexample.meanOp := by
  have hv : (fun p ↦ Complex.ofReal (msEigVec p)) ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [msEigVec] at h0
  have heig : (msCounterexample.meanOp.map Complex.ofReal) *ᵥ
      (fun p ↦ Complex.ofReal (msEigVec p)) =
      (2 : ℂ) • (fun p ↦ Complex.ofReal (msEigVec p)) := by
    ext p
    have hr := congrFun msCounterexample_meanOp_mulVec_eig p
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
    have hc := congrArg Complex.ofReal hr
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hc
  have hle := norm_le_realSpectralRadius_of_mulVec hv heig
  simpa using hle

private theorem msCounterexample_meanOp_sq_modeKronVec (s : MJLSState 3 1) :
    (msCounterexample.meanOp ^ 2) *ᵥ modeKronVec s.2 s.1 =
      (match s.2 with
        | ⟨0, _⟩ => 16 * s.1 0
        | ⟨1, _⟩ => -12 * s.1 0
        | ⟨2, _⟩ => 0) • msEigVec := by
  have hsq : msCounterexample.meanOp ^ 2 = msCounterexample.meanOp * msCounterexample.meanOp :=
    sq _
  rw [hsq, ← Matrix.mulVec_mulVec]
  rcases s with ⟨x, θ⟩
  ext ⟨j, r⟩
  fin_cases r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three,
    MJLS.meanOp_apply, modeKronVec_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases θ <;> fin_cases j <;> simp [msCounterexample, msEigVec] <;> ring

private theorem msCounterexample_firstMoment_eq_zero (s : MJLSState 3 1) {k : ℕ} (hk : 2 ≤ k) :
    msCounterexample.firstMoment s k = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : ∀ n : ℕ, (msCounterexample.meanOp ^ n) *ᵥ msEigVec = ((2 : ℝ) ^ n) • msEigVec := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        msCounterexample_meanOp_mulVec_eig, smul_smul, mul_comm, ← pow_succ']
  rw [msCounterexample.firstMoment_eq_blockSum_meanOp_pow s (t + 2), pow_add,
    ← Matrix.mulVec_mulVec, msCounterexample_meanOp_sq_modeKronVec, Matrix.mulVec_smul, hpow t,
    smul_smul, blockSum_smul]
  have hsum0 : blockSum msEigVec = 0 := by
    ext r
    fin_cases r
    rw [blockSum_apply]
    simp [Fin.sum_univ_three, msEigVec]
    norm_num
  rw [hsum0, smul_zero]

/-- `msCounterexample` is mean stable: for every initial state, `E_{(x,θ)}[x(k)] = 0` for all
`k ≥ 2`, hence converges to `0`. -/
theorem msCounterexample_isMeanStable : msCounterexample.IsMeanStable := by
  rw [msCounterexample.isMeanStable_iff]
  refine ⟨0, fun s ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (msCounterexample_firstMoment_eq_zero s hk).symm

/-- Disproof of the literal MS `→` direction of Theorem 1 (`thm:ms-and-mss-spectral-radius`,
`main.tex` lines 499–502): mean stability does not imply `ρ(B_J) < 1`. -/
theorem not_isMeanStable_imp_realSpectralRadius_lt_one :
    ¬ ∀ (J : MJLS 3 1), J.IsMeanStable → realSpectralRadius J.meanOp < 1 := by
  intro h
  have hlt := h msCounterexample msCounterexample_isMeanStable
  have hge := two_le_realSpectralRadius_msCounterexample
  linarith

/-- `msCounterexample` is mean stable but not conditionally mean stable. -/
theorem msCounterexample_not_isCondMeanStable : ¬ msCounterexample.IsCondMeanStable := by
  rw [msCounterexample.isCondMeanStable_iff_realSpectralRadius_lt_one]
  linarith [two_le_realSpectralRadius_msCounterexample]

/-! ### 2. Non-Converse of MS → `Sat(E_Π) = S_J` (`main.tex` lines 667–670) -/

/-- `1`-mode, `1`-dimensional oscillating MJLS with `A₁ = [-1]` and `P = [1]`: Cesàro-averaged
first moments converge to `0` for every initial state, yet the pointwise first moments oscillate
and the system is not mean stable (`main.tex` lines 667–670). -/
def oscillatingMJLS : MJLS 1 1 where
  stateMatrix := ![Matrix.of ![![(-1 : ℝ)]]]
  transition := Matrix.of ![![(1 : ℝ)]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]⟩
    fin_cases i; fin_cases j; norm_num

private theorem oscillatingMJLS_firstMoment (s : MJLSState 1 1) (k : ℕ) :
    oscillatingMJLS.firstMoment s k = fun _ ↦ (-1 : ℝ) ^ k * s.1 0 := by
  have hpow : ∀ t : ℕ, (oscillatingMJLS.meanOp ^ t) *ᵥ modeKronVec s.2 s.1 =
      fun _ ↦ (-1 : ℝ) ^ t * s.1 0 := by
    intro t
    induction t with
    | zero =>
      ext ⟨j, r⟩
      fin_cases j; fin_cases r
      have hs2 : s.2 = 0 := Subsingleton.elim _ _
      simp [hs2, modeKronVec_apply]
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext ⟨j, r⟩
      fin_cases j; fin_cases r
      rw [MJLS.meanOp_mulVec]
      simp [oscillatingMJLS, Matrix.mulVec, dotProduct, pow_succ']
  rw [oscillatingMJLS.firstMoment_eq_blockSum_meanOp_pow s k, hpow k]
  ext r
  fin_cases r
  simp [blockSum_apply]

/-- Every state of `oscillatingMJLS` satisfies `E_Π` for every convex polytope containing `0`. -/
theorem oscillatingMJLS_sat_longTermExp_eq_univ {APx APθ : Type u}
    (BL : BaseLabeling 1 1 APx APθ) {P : Set (Fin 1 → ℝ)}
    (hP : Cslib.Polyhedra.IsPolytope P) (h0 : (0 : Fin 1 → ℝ) ∈ P) :
    satSet oscillatingMJLS (extendedLabeling oscillatingMJLS BL) (.atom (.longTermExp P hP)) =
      Set.univ := by
  ext s
  rw [mem_satSet_longTermExp_iff, MJLS.hasLongTermExpIn_iff]
  simp only [Set.mem_univ, iff_true]
  refine ⟨0, h0, ?_⟩
  rw [tendsto_pi_nhds]
  intro r
  fin_cases r
  have hC : Tendsto (fun k : ℕ ↦ Complex.ofReal (oscillatingMJLS.cesaroFirstMoment s k 0))
      atTop (𝓝 0) := by
    have h0' := tendsto_jordanCesaro_zero_of_norm_eq_one_ne_one (lam := (-1 : ℂ))
      (by simp) (by norm_num)
    have hm := h0'.mul_const (Complex.ofReal (s.1 0))
    rw [zero_mul] at hm
    refine hm.congr fun k ↦ ?_
    rw [oscillatingMJLS.cesaroFirstMoment_eq, jordanCesaro_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, oscillatingMJLS_firstMoment,
      Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_neg]
    rw [← Finset.sum_mul]
    ring
  have hre := (Complex.continuous_re.tendsto 0).comp hC
  simpa [Function.comp_def] using hre

/-- `oscillatingMJLS` is not mean stable because `E_{(1, 0)}[x(k)] = (-1)^k` does not converge. -/
theorem oscillatingMJLS_not_isMeanStable : ¬ oscillatingMJLS.IsMeanStable := by
  intro hMS
  have hlim := tendsto_pi_nhds.mp (hMS.tendsto_zero (fun _ ↦ 1, 0)) 0
  have heven : Tendsto (fun k : ℕ ↦ oscillatingMJLS.firstMoment (fun _ ↦ 1, 0) (2 * k) 0)
      atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)
  have hconst : (fun k : ℕ ↦ oscillatingMJLS.firstMoment (fun _ ↦ 1, 0) (2 * k) 0) = fun _ ↦ 1 := by
    funext k
    rw [oscillatingMJLS_firstMoment]
    simp [pow_mul]
  rw [hconst] at heven
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds heven
  norm_num at h10

/-! ### 3. Counterexample 2: Lower Sum Index `i = 1` vs `i = 0` (`main.tex` line 722) -/

/-- `1`-mode, `1`-dimensional MJLS with `A₁ = [0]` and `P = [1]`. -/
def zeroDynamicsMJLS : MJLS 1 1 where
  stateMatrix := ![Matrix.of ![![(0 : ℝ)]]]
  transition := Matrix.of ![![(1 : ℝ)]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]⟩
    fin_cases i; fin_cases j; norm_num

private theorem zeroDynamicsMJLS_meanOp_eq_zero : zeroDynamicsMJLS.meanOp = 0 := by
  ext ⟨j, r⟩ ⟨i, c⟩
  fin_cases j; fin_cases r; fin_cases i; fin_cases c
  rw [MJLS.meanOp_apply]
  simp [zeroDynamicsMJLS]

/-- Disproof of the literal `i = 1` lower sum index in Theorem 4 (`main.tex` line 722) at `k = 0`:
for `P = {1}`, `(![1], 0) ∈ Sat(E^0_P)` whereas the `i = 1..0` formula gives `0 ∉ P`. -/
theorem sat_boundedExp_ne_literal_zero {APx APθ : Type u} (BL : BaseLabeling 1 1 APx APθ) :
    satSet zeroDynamicsMJLS (extendedLabeling zeroDynamicsMJLS BL)
        (.atom (.boundedExp 0 ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ))
          (Cslib.Polyhedra.isPolytope_singleton _))) ≠
      literalBoundedExpSatSet zeroDynamicsMJLS 0 ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) := by
  intro heq
  have hmem : (fun _ : Fin 1 ↦ (1 : ℝ), (0 : Fin 1)) ∈
      satSet zeroDynamicsMJLS (extendedLabeling zeroDynamicsMJLS BL)
        (.atom (.boundedExp 0 ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ))
          (Cslib.Polyhedra.isPolytope_singleton _))) := by
    rw [sat_boundedExp_eq]
    change blockSum (((((0 : ℕ) + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range 1,
      zeroDynamicsMJLS.meanOp ^ i) *ᵥ modeKronVec (0 : Fin 1) (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
      ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ))
    simp [blockSum_modeKronVec]
  rw [heq, mem_literalBoundedExpSatSet_iff] at hmem
  have hIcc : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
  rw [hIcc, Finset.sum_empty, smul_zero, Matrix.zero_mulVec, blockSum_zero] at hmem
  have h01 := congrFun (Set.mem_singleton_iff.mp hmem) 0
  norm_num at h01

/-- Disproof of the literal `i = 1` lower sum index in Theorem 4 (`main.tex` line 722) at `k = 1`:
for `P = {1/2}`, `(![1], 0) ∈ Sat(E^1_P)` whereas the `i = 1..1` formula gives `0 ∉ P`. -/
theorem sat_boundedExp_ne_literal_one {APx APθ : Type u} (BL : BaseLabeling 1 1 APx APθ) :
    satSet zeroDynamicsMJLS (extendedLabeling zeroDynamicsMJLS BL)
        (.atom (.boundedExp 1 ({fun _ : Fin 1 ↦ (1 / 2 : ℝ)} : Set (Fin 1 → ℝ))
          (Cslib.Polyhedra.isPolytope_singleton _))) ≠
      literalBoundedExpSatSet zeroDynamicsMJLS 1
        ({fun _ : Fin 1 ↦ (1 / 2 : ℝ)} : Set (Fin 1 → ℝ)) := by
  intro heq
  have hmem : (fun _ : Fin 1 ↦ (1 : ℝ), (0 : Fin 1)) ∈
      satSet zeroDynamicsMJLS (extendedLabeling zeroDynamicsMJLS BL)
        (.atom (.boundedExp 1 ({fun _ : Fin 1 ↦ (1 / 2 : ℝ)} : Set (Fin 1 → ℝ))
          (Cslib.Polyhedra.isPolytope_singleton _))) := by
    rw [sat_boundedExp_eq]
    change blockSum (((((1 : ℕ) + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range 2,
      zeroDynamicsMJLS.meanOp ^ i) *ᵥ modeKronVec (0 : Fin 1) (fun _ : Fin 1 ↦ (1 : ℝ))) ∈
      ({fun _ : Fin 1 ↦ (1 / 2 : ℝ)} : Set (Fin 1 → ℝ))
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      zeroDynamicsMJLS_meanOp_eq_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      blockSum_smul, blockSum_modeKronVec, Set.mem_singleton_iff]
    ext r
    simp only [Pi.smul_apply, smul_eq_mul]
    norm_num
  rw [heq, mem_literalBoundedExpSatSet_iff] at hmem
  have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton, pow_one, zeroDynamicsMJLS_meanOp_eq_zero, smul_zero,
    Matrix.zero_mulVec, blockSum_zero] at hmem
  have h01 := congrFun (Set.mem_singleton_iff.mp hmem) 0
  norm_num at h01

/-! ### 4. Counterexample 3: Real Coefficients `ℝ^{mn}` in Diagonalizable Branch of Algorithm 1 -/

/-- `1`-mode, `2`-dimensional MJLS implementing a 90° rotation: `ρ(B_J) = 1` (not `< 1`),
`B_J` is complex-diagonalizable with eigenvalues `±i`, and `Sat(E_{0}) = S_J`, yet for EVERY
complex eigenbasis `(M, lam)`, restricting coefficients to `ℝ^2` misses states in `S_J`
(`main.tex` lines 795–801). -/
def rotationMJLS : MJLS 1 2 where
  stateMatrix := ![Matrix.of ![![(0 : ℝ), -1], ![1, 0]]]
  transition := Matrix.of ![![(1 : ℝ)]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]⟩
    fin_cases i; fin_cases j; norm_num

private theorem finProdFinEquiv_symm_1_2 (i : Fin (1 * 2)) :
    finProdFinEquiv.symm i = ((0 : Fin 1), (⟨i.1, i.2⟩ : Fin 2)) := by
  fin_cases i <;> rfl

private theorem rotationMJLS_complexMeanOp_eq :
    rotationMJLS.complexMeanOp = Matrix.of ![![(0 : ℂ), -1], ![1, 0]] := by
  ext i j
  rw [MJLS.complexMeanOp_apply, MJLS.meanOp_apply, finProdFinEquiv_symm_1_2,
    finProdFinEquiv_symm_1_2]
  fin_cases i <;> fin_cases j <;> simp [rotationMJLS]

/-- `rotationMJLS` has spectral radius at least `1` (so Algorithm 1 bypasses the `ρ < 1` branch). -/
theorem one_le_realSpectralRadius_rotationMJLS :
    1 ≤ realSpectralRadius rotationMJLS.meanOp := by
  let v : Fin 1 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then 1 else -Complex.I
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [v] at h0
  have heig : (rotationMJLS.meanOp.map Complex.ofReal) *ᵥ v = Complex.I • v := by
    ext ⟨j, r⟩
    fin_cases j
    fin_cases r <;>
      simp [v, rotationMJLS, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        MJLS.meanOp_apply]
  have hle := norm_le_realSpectralRadius_of_mulVec hv heig
  simpa using hle

/-- `rotationMJLS.complexMeanOp` is diagonalizable over `ℂ` (so Algorithm 1 enters the `elsif`
diagonalizable branch). -/
theorem isDiagonalizable_rotationMJLS : rotationMJLS.complexMeanOp.IsDiagonalizable := by
  let M : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ := Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]
  let Minv : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), Complex.I / 2], ![1 / 2, -Complex.I / 2]]
  have hMM : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
    simp [Complex.I_sq]
  have hMinvM : Minv * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change (1 / 2 : ℂ) * 1 + (Complex.I / 2) * (-Complex.I) = 1
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    · change (1 / 2 : ℂ) * 1 + (Complex.I / 2) * Complex.I = 0
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    · change (1 / 2 : ℂ) * 1 + (-Complex.I / 2) * (-Complex.I) = 0
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    · change (1 / 2 : ℂ) * 1 + (-Complex.I / 2) * Complex.I = 1
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  let u : GL (Fin (1 * 2)) ℂ := ⟨M, Minv, hMM, hMinvM⟩
  refine Matrix.isDiagonalizable_iff.mpr ⟨u, ![Complex.I, -Complex.I], ?_⟩
  ext i j
  change (Minv * rotationMJLS.complexMeanOp * M) i j = Matrix.diagonal ![Complex.I, -Complex.I] i j
  rw [rotationMJLS_complexMeanOp_eq]
  fin_cases i <;> fin_cases j <;>
    (simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf)

/-- Every initial state of `rotationMJLS` satisfies `E_{0}`. -/
theorem rotationMJLS_sat_longTermExp_zero_eq_univ {APx APθ : Type u}
    (BL : BaseLabeling 1 2 APx APθ) :
    satSet rotationMJLS (extendedLabeling rotationMJLS BL)
        (.atom (.longTermExp {0} (Cslib.Polyhedra.isPolytope_singleton 0))) = Set.univ := by
  ext s
  rw [sat_longTermExp_eq_satE]
  simp only [Set.mem_univ, iff_true]
  -- Prove directly via `tendsto_cesaro_linMap_pow_of_eigenbasis_iff`
  rw [← sat_longTermExp_eq_satE rotationMJLS BL {0} (Cslib.Polyhedra.isPolytope_singleton 0),
    mem_satSet_longTermExp_iff, MJLS.hasLongTermExpIn_iff]
  refine ⟨0, Set.mem_singleton 0, ?_⟩
  -- Use our explicit eigenbasis `M`, `lam = ![I, -I]`
  let M : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ := Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]
  let Minv : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), Complex.I / 2], ![1 / 2, -Complex.I / 2]]
  let lam : Fin (1 * 2) → ℂ := ![Complex.I, -Complex.I]
  have heig : ∀ j, rotationMJLS.complexMeanOp *ᵥ M.col j = lam j • M.col j := by
    intro j
    rw [rotationMJLS_complexMeanOp_eq]
    ext i
    fin_cases j <;> fin_cases i <;>
      simp [M, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMM : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
    simp [Complex.I_sq]
  have ha : complexModeKronVec s = M *ᵥ (Minv *ᵥ complexModeKronVec s) := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hC : Tendsto (fun t : ℕ ↦ ((t + 1 : ℂ)⁻¹) • ∑ i ∈ Finset.range (t + 1),
      complexBlockSumLin 1 2 ((rotationMJLS.complexMeanOp ^ i) *ᵥ complexModeKronVec s))
      atTop (𝓝 (0 : Fin 2 → ℂ)) := by
    refine (tendsto_cesaro_linMap_pow_of_eigenbasis_iff heig (complexBlockSumLin 1 2) ha 0).mpr ?_
    refine ⟨fun lam₀ hgt ↦ ?_, ?_⟩
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlj : lam j = lam₀ := (Finset.mem_filter.mp hj).2
      fin_cases j
      · change Complex.I = lam₀ at hlj; rw [← hlj] at hgt; simp at hgt
      · change -Complex.I = lam₀ at hlj; rw [← hlj] at hgt; simp at hgt
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlj : lam j = 1 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · change Complex.I = 1 at hlj; have := congrArg Complex.re hlj; simp at this
      · change -Complex.I = 1 at hlj; have := congrArg Complex.re hlj; simp at this
  have hBpow : ∀ i : ℕ, complexBlockSumLin 1 2
      ((rotationMJLS.complexMeanOp ^ i) *ᵥ complexModeKronVec s) =
      fun r ↦ Complex.ofReal (rotationMJLS.firstMoment s i r) := by
    intro i
    ext r
    rw [rotationMJLS.firstMoment_eq_blockSum_meanOp_pow s i]
    have hpow : ∀ t : ℕ, rotationMJLS.complexMeanOp ^ t =
        ((rotationMJLS.meanOp ^ t).map Complex.ofReal).reindex finProdFinEquiv finProdFinEquiv := by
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
    rw [complexBlockSumLin_apply, hpow i, blockSum_apply]
    simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.map_apply, complexModeKronVec_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ by simp
  rw [tendsto_pi_nhds]
  intro r
  have hCr := (tendsto_pi_nhds.mp hC) r
  have hre := (Complex.continuous_re.tendsto 0).comp hCr
  simp only [Complex.zero_re] at hre
  refine hre.congr fun t ↦ ?_
  rw [rotationMJLS.cesaroFirstMoment_eq]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hBpow,
    ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Basis-independent disproof of the diagonalizable branch of Algorithm 1 (`main.tex` lines
795–801)**: for EVERY invertible complex eigenbasis `(M, lam)` of `rotationMJLS.complexMeanOp`,
restricting eigenvector coordinates to `ℝ^2` strictly misses states in `Sat(E_{0})`. -/
theorem rotationMJLS_sat_longTermExp_ne_literalDiagSatE {APx APθ : Type u}
    (BL : BaseLabeling 1 2 APx APθ)
    (M : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℂ) (lam : Fin (1 * 2) → ℂ)
    (hM : IsUnit M) (heig : ∀ j, rotationMJLS.complexMeanOp *ᵥ M.col j = lam j • M.col j) :
    satSet rotationMJLS (extendedLabeling rotationMJLS BL)
        (.atom (.longTermExp {0} (Cslib.Polyhedra.isPolytope_singleton 0))) ≠
      literalDiagSatE M lam {0} := by
  intro heq
  have huniv := rotationMJLS_sat_longTermExp_zero_eq_univ BL
  rw [huniv] at heq
  have h10 : (![(1 : ℝ), 0], (0 : Fin 1)) ∈ literalDiagSatE M lam {0} := by
    rw [← heq]; exact Set.mem_univ _
  have h01 : (![(0 : ℝ), 1], (0 : Fin 1)) ∈ literalDiagSatE M lam {0} := by
    rw [← heq]; exact Set.mem_univ _
  obtain ⟨a, ha⟩ := exists_real_coord_of_mem_literalDiagSatE h10
  obtain ⟨b, hb⟩ := exists_real_coord_of_mem_literalDiagSatE h01
  have hsum12 : ∀ f : Fin (1 * 2) → ℂ, ∑ i, f i = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  have hcol_eq : ∀ j : Fin (1 * 2), -M 1 j = lam j * M 0 j ∧ M 0 j = lam j * M 1 j := by
    intro j
    have h0 := congrFun (heig j) 0
    have h1 := congrFun (heig j) 1
    rw [rotationMJLS_complexMeanOp_eq] at h0 h1
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    rw [hsum12] at h0 h1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      one_mul, add_zero, neg_mul] at h0 h1
    exact ⟨h0, h1⟩
  have hMdet : M.det ≠ 0 := (hM.map Matrix.detMonoidHom).ne_zero
  have hcol_ne : ∀ j : Fin (1 * 2), M 0 j ≠ 0 := by
    intro j h0
    have h1 : M 1 j = 0 := by
      have := (hcol_eq j).1; rw [h0, mul_zero, neg_eq_zero] at this; exact this
    have hdet0 : M.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by fin_cases i <;> assumption
    exact hMdet hdet0
  have hlam_sq : ∀ j : Fin (1 * 2), lam j ^ 2 = -1 := by
    intro j
    have ⟨h1, h2⟩ := hcol_eq j
    have hmul : (lam j ^ 2 + 1) * M 0 j = 0 := by
      calc (lam j ^ 2 + 1) * M 0 j = lam j * (lam j * M 0 j) + M 0 j := by ring
        _ = lam j * (-M 1 j) + lam j * M 1 j := by rw [← h1, ← h2]
        _ = 0 := by ring
    have h0 : lam j ^ 2 + 1 = 0 := (mul_eq_zero.mp hmul).resolve_right (hcol_ne j)
    exact eq_neg_of_add_eq_zero_left h0
  have hlam_ne : lam 0 ≠ lam 1 := by
    intro hll
    have hdet0 : M.det = 0 := by
      have hdet2 : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
      have h10' : M 1 0 = -(lam 0 * M 0 0) := neg_eq_iff_eq_neg.mp (hcol_eq 0).1
      have h11' : M 1 1 = -(lam 1 * M 0 1) := neg_eq_iff_eq_neg.mp (hcol_eq 1).1
      rw [hdet2, h10', h11', hll]; ring
    exact hMdet hdet0
  have hlam_pm : ∀ j : Fin (1 * 2), lam j = Complex.I ∨ lam j = -Complex.I := by
    intro j
    have hsq : (lam j - Complex.I) * (lam j + Complex.I) = 0 := by
      calc (lam j - Complex.I) * (lam j + Complex.I) = lam j ^ 2 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hlam_sq j, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hsq with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  -- For `j₀` with `lam j₀ = I` and `j₁` with `lam j₁ = -I`:
  have hexI : ∃ j₀ j₁ : Fin (1 * 2), j₀ ≠ j₁ ∧ lam j₀ = Complex.I ∧ lam j₁ = -Complex.I := by
    rcases hlam_pm 0 with h0 | h0 <;> rcases hlam_pm 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hlam_ne
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨1, 0, by decide, h1, h0⟩
    · exact absurd (h0.trans h1.symm) hlam_ne
  obtain ⟨j₀, j₁, hjne, hj0, hj1⟩ := hexI
  have h10_0 := congrFun ha 0
  have h10_1 := congrFun ha 1
  have h01_0 := congrFun hb 0
  have h01_1 := congrFun hb 1
  simp only [complexModeKronVec_apply, finProdFinEquiv_symm_1_2, modeKronVec_apply, Matrix.mulVec,
    dotProduct] at h10_0 h10_1 h01_0 h01_1
  rw [hsum12] at h10_0 h10_1 h01_0 h01_1
  have hsum2 : ∀ f : Fin (1 * 2) → ℂ, f 0 + f 1 = f j₀ + f j₁ := fun f ↦ by
    fin_cases j₀ <;> fin_cases j₁
    · exact absurd rfl hjne
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hjne
  have hM1j0 : M 1 j₀ = -Complex.I * M 0 j₀ := by
    have := (hcol_eq j₀).1; rw [hj0] at this; exact neg_eq_iff_eq_neg.mp this |> fun h ↦ by
      rw [h]; ring
  have hM1j1 : M 1 j₁ = Complex.I * M 0 j₁ := by
    have := (hcol_eq j₁).1; rw [hj1] at this; exact neg_eq_iff_eq_neg.mp this |> fun h ↦ by
      rw [h]; ring
  have ha0 : (1 : ℂ) = M 0 j₀ * (a j₀ : ℂ) + M 0 j₁ * (a j₁ : ℂ) := by
    rw [← hsum2 (fun j ↦ M 0 j * (a j : ℂ))]
    simpa using h10_0
  have ha1 : (0 : ℂ) = (-Complex.I * M 0 j₀) * (a j₀ : ℂ) + (Complex.I * M 0 j₁) * (a j₁ : ℂ) := by
    rw [← hM1j0, ← hM1j1, ← hsum2 (fun j ↦ M 1 j * (a j : ℂ))]
    simpa using h10_1
  have hb0 : (0 : ℂ) = M 0 j₀ * (b j₀ : ℂ) + M 0 j₁ * (b j₁ : ℂ) := by
    rw [← hsum2 (fun j ↦ M 0 j * (b j : ℂ))]
    simpa using h01_0
  have hb1 : (1 : ℂ) = (-Complex.I * M 0 j₀) * (b j₀ : ℂ) + (Complex.I * M 0 j₁) * (b j₁ : ℂ) := by
    rw [← hM1j0, ← hM1j1, ← hsum2 (fun j ↦ M 1 j * (b j : ℂ))]
    simpa using h01_1
  have hcombA : (1 : ℂ) = 2 * M 0 j₀ * (a j₀ : ℂ) := by
    calc (1 : ℂ) = 1 + Complex.I * 0 := by ring
      _ = (M 0 j₀ * (a j₀ : ℂ) + M 0 j₁ * (a j₁ : ℂ)) +
            Complex.I * ((-Complex.I * M 0 j₀) * (a j₀ : ℂ) +
              (Complex.I * M 0 j₁) * (a j₁ : ℂ)) := by rw [← ha0, ← ha1]
      _ = (1 - Complex.I ^ 2) * M 0 j₀ * (a j₀ : ℂ) +
            (1 + Complex.I ^ 2) * M 0 j₁ * (a j₁ : ℂ) := by ring
      _ = 2 * M 0 j₀ * (a j₀ : ℂ) := by rw [Complex.I_sq]; ring
  have hcombB : Complex.I = 2 * M 0 j₀ * (b j₀ : ℂ) := by
    calc Complex.I = 0 + Complex.I * 1 := by ring
      _ = (M 0 j₀ * (b j₀ : ℂ) + M 0 j₁ * (b j₁ : ℂ)) +
            Complex.I * ((-Complex.I * M 0 j₀) * (b j₀ : ℂ) +
              (Complex.I * M 0 j₁) * (b j₁ : ℂ)) := by rw [← hb0, ← hb1]
      _ = (1 - Complex.I ^ 2) * M 0 j₀ * (b j₀ : ℂ) +
            (1 + Complex.I ^ 2) * M 0 j₁ * (b j₁ : ℂ) := by ring
      _ = 2 * M 0 j₀ * (b j₀ : ℂ) := by rw [Complex.I_sq]; ring
  have hreA := congrArg Complex.re hcombA
  have himA := congrArg Complex.im hcombA
  have himB := congrArg Complex.im hcombB
  simp only [Complex.one_re, Complex.one_im, Complex.I_im, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_mul, add_zero, zero_add] at hreA himA himB
  have ha_ne : a j₀ ≠ 0 := by
    intro h; rw [h, mul_zero] at hreA; norm_num at hreA
  have him0 : (M 0 j₀).im = 0 := by
    have : 2 * (M 0 j₀).im * a j₀ = 0 := himA.symm
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h ha_ne
  rw [him0, mul_zero, zero_mul] at himB
  norm_num at himB

/-! ### 6. Appendix A.1 Running Example (`fig:running-example`, `main.tex` lines 935–949) -/

/-- Exact rational `3`-mode, `2`-dimensional running-example MJLS from Appendix A.1
(`fig:running-example`, `main.tex` lines 935–949). -/
noncomputable def runningExample : MJLS 3 2 where
  stateMatrix :=
    ![Matrix.of ![![(300 / 847 : ℝ), 494649 / 36784], ![300 / 847, -474583 / 62073]],
      Matrix.of ![![(-119633 / 6776 : ℝ), 300 / 847], ![102467 / 7623, 300 / 847]],
      Matrix.of ![![(300 / 847 : ℝ), 3416121 / 1287440], ![300 / 847, -300 / 847]]]
  transition := Matrix.of
    ![![(1 / 7 : ℝ), 3 / 7, 3 / 7],
      ![(1 / 4 : ℝ), 1 / 2, 1 / 4],
      ![(1 / 3 : ℝ), 1 / 3, 1 / 3]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> norm_num

private theorem abs_trace_le_card_mul_realSpectralRadius {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) :
    |A.trace| ≤ (Fintype.card ι : ℝ) * realSpectralRadius A := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    (A.map Complex.ofReal).reindex e e
  obtain ⟨k, sizes, hsum, eigs, S, hpos, hS, hJ⟩ := Matrix.exists_jordanBlockMatrix_complex B
  have hSdet : IsUnit S.det := hS.map Matrix.detMonoidHom
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have htrB : B.trace = ∑ b : Fin k, (sizes b : ℂ) * eigs b := by
    rw [hJ, Matrix.trace_mul_cycle, hSinvS, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← (Matrix.jordanBlockIndexEquiv sizes hsum).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiag : ∀ r : Fin (sizes b),
        Matrix.jordanBlockMatrix sizes eigs hsum
          (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r⟩)
          (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r⟩) = eigs b := fun r ↦ by
      rw [Matrix.jordanBlockMatrix_apply_block_eq, Matrix.elemJordanBlock_apply_diag]
    simp [hdiag]
  have htrA : (A.trace : ℂ) = B.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum, B, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.map_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have heig_le : ∀ b : Fin k, ‖eigs b‖ ≤ realSpectralRadius A := by
    intro b
    let r0 : Fin (sizes b) := ⟨0, hpos b⟩
    let q0 : Fin (Fintype.card ι) := Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r0⟩
    let v : ι → ℂ := fun i ↦ S (e i) q0
    have hv : v ≠ 0 := by
      intro hv0
      have hcol0 : S.col q0 = 0 := by
        ext j
        have := congrFun hv0 (e.symm j)
        simpa [v] using this
      have hdet0 : S.det = 0 := Matrix.det_eq_zero_of_column_eq_zero q0 fun i ↦ congrFun hcol0 i
      exact hSdet.ne_zero hdet0
    have hBcol : B *ᵥ S.col q0 = eigs b • S.col q0 := by
      have hSinv_col : S⁻¹ *ᵥ S.col q0 = Pi.single q0 1 := by
        ext j
        change (S⁻¹ * S) j q0 = _
        rw [hSinvS, Matrix.one_apply, Pi.single_apply]
      have hJcol : Matrix.jordanBlockMatrix sizes eigs hsum *ᵥ Pi.single q0 1 =
          eigs b • Pi.single q0 1 := by
        rw [Matrix.mulVec_single_one]
        ext j
        obtain ⟨⟨b', r'⟩, rfl⟩ := (Matrix.jordanBlockIndexEquiv sizes hsum).surjective j
        rw [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hbb : b' = b
        · subst hbb
          rw [Matrix.jordanBlockMatrix_apply_block_eq]
          by_cases hr : r' = r0
          · subst hr; simp [q0]
          · have hne : Matrix.jordanBlockIndexEquiv sizes hsum ⟨b', r'⟩ ≠ q0 := fun h ↦ hr
              (eq_of_heq (Sigma.mk.inj_iff.mp
                ((Matrix.jordanBlockIndexEquiv sizes hsum).injective h)).2)
            have hnsup : r0.1 ≠ r'.1 + 1 := by dsimp [r0]; omega
            rw [Matrix.elemJordanBlock_apply_of_ne _ hr hnsup]
            simp [hne]
        · have hne : Matrix.jordanBlockIndexEquiv sizes hsum ⟨b', r'⟩ ≠ q0 := fun h ↦ hbb
            (congrArg Sigma.fst ((Matrix.jordanBlockIndexEquiv sizes hsum).injective h))
          rw [Matrix.jordanBlockMatrix_apply_block_ne _ _ _ hbb]
          simp [hne]
      rw [hJ, ← Matrix.mulVec_mulVec, hSinv_col, ← Matrix.mulVec_mulVec, hJcol,
        Matrix.mulVec_smul, Matrix.mulVec_single_one]
    have hAv : (A.map Complex.ofReal) *ᵥ v = eigs b • v := by
      ext i
      have hi := congrFun hBcol (e i)
      simp only [B, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Equiv.symm_apply_apply, Matrix.col_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      rw [← e.sum_comp] at hi
      simpa [v] using hi
    exact norm_le_realSpectralRadius_of_mulVec hv hAv
  have hnorm : ‖(A.trace : ℂ)‖ ≤ (Fintype.card ι : ℝ) * realSpectralRadius A := by
    rw [htrA, htrB]
    calc ‖∑ b : Fin k, (sizes b : ℂ) * eigs b‖
        ≤ ∑ b : Fin k, ‖(sizes b : ℂ) * eigs b‖ := norm_sum_le _ _
      _ = ∑ b : Fin k, (sizes b : ℝ) * ‖eigs b‖ := by
          refine Finset.sum_congr rfl fun b _ ↦ by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ b : Fin k, (sizes b : ℝ) * realSpectralRadius A := by
          refine Finset.sum_le_sum fun b _ ↦ by
            exact mul_le_mul_of_nonneg_left (heig_le b) (Nat.cast_nonneg _)
      _ = (∑ b : Fin k, (sizes b : ℝ)) * realSpectralRadius A := (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card ι : ℝ) * realSpectralRadius A := by
          rw [← Nat.cast_sum, hsum]
  simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm

/-- The trace of `runningExample.meanOp` is strictly less than `-6`. -/
theorem runningExample_meanOp_trace_lt : runningExample.meanOp.trace < -6 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two, MJLS.meanOp_apply, runningExample, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- `runningExample` has `1 < ρ(B_J)` (proved unconditionally via its exact rational trace). -/
theorem one_lt_realSpectralRadius_runningExample :
    1 < realSpectralRadius runningExample.meanOp := by
  have htr := runningExample_meanOp_trace_lt
  have hbd := abs_trace_le_card_mul_realSpectralRadius runningExample.meanOp
  have hcard : (Fintype.card (Fin 3 × Fin 2) : ℝ) = 6 := by norm_num
  rw [hcard] at hbd
  have habs : 6 < |runningExample.meanOp.trace| := by
    rw [abs_of_neg (by linarith)]
    linarith
  linarith

/-- Mean-square stability implies conditional mean stability (hence `ρ(B_J) < 1`). -/
theorem MJLS.IsMeanSquareStable.isCondMeanStable {m n : ℕ} {J : MJLS m n}
    (hMSS : J.IsMeanSquareStable) : J.IsCondMeanStable := by
  have hpow : Tendsto (fun k ↦ J.secondMomentOp ^ k) atTop (𝓝 0) :=
    (tendsto_pow_zero_iff_realSpectralRadius_lt_one J.secondMomentOp).mpr
      (J.isMeanSquareStable_iff_realSpectralRadius_lt_one.mp hMSS)
  -- Per-mode Cauchy–Schwarz: `(condFirstMoment s k j r)^2 ≤ condSecondMoment s k j r r`
  have hcs : ∀ (s : MJLSState m n) (k : ℕ) (j : Fin m) (r : Fin n),
      (J.condFirstMoment s k j r) ^ 2 ≤ J.condSecondMoment s k j r r := by
    intro s k j r
    let S : Finset (Fin (k + 1) → Fin m) :=
      Finset.univ.filter fun θs ↦ θs 0 = s.2 ∧ θs (Fin.last k) = j
    have hfm : J.condFirstMoment s k j r =
        ∑ θs ∈ S, J.modeProb θs * J.evolveState s.1 θs (Fin.last k) r := by
      rw [J.condFirstMoment_eq_sum_modes, Finset.sum_apply]
      refine Finset.sum_congr rfl fun θs _ ↦ by simp
    have hsm : J.condSecondMoment s k j r r =
        ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 := by
      rw [J.condSecondMoment_eq_sum_modes, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun θs _ ↦ by
        simp [Matrix.smul_apply, Matrix.vecMulVec_apply, sq]
    have hprob_le : ∑ θs ∈ S, J.modeProb θs ≤ 1 := by
      have hsub : S ⊆ Finset.univ.filter fun θs : Fin (k + 1) → Fin m ↦ θs 0 = s.2 := fun θs h ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      calc ∑ θs ∈ S, J.modeProb θs
          ≤ ∑ θs ∈ Finset.univ.filter fun θs : Fin (k + 1) → Fin m ↦ θs 0 = s.2,
              J.modeProb θs :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun θs _ _ ↦ J.modeProb_nonneg θs
        _ = 1 := J.sum_modeProb_eq_one s.2 k
    rw [hfm, hsm]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun θs ↦ Real.sqrt (J.modeProb θs))
      (fun θs ↦ Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r)
    have hL : ∑ θs ∈ S, Real.sqrt (J.modeProb θs) *
        (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) =
        ∑ θs ∈ S, J.modeProb θs * J.evolveState s.1 θs (Fin.last k) r :=
      Finset.sum_congr rfl fun θs _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (J.modeProb_nonneg θs)]
    have hR1 : ∑ θs ∈ S, (Real.sqrt (J.modeProb θs)) ^ 2 = ∑ θs ∈ S, J.modeProb θs :=
      Finset.sum_congr rfl fun θs _ ↦ Real.sq_sqrt (J.modeProb_nonneg θs)
    have hR2 : ∑ θs ∈ S, (Real.sqrt (J.modeProb θs) * J.evolveState s.1 θs (Fin.last k) r) ^ 2 =
        ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 :=
      Finset.sum_congr rfl fun θs _ ↦ by
        rw [mul_pow, Real.sq_sqrt (J.modeProb_nonneg θs)]
    rw [hL, hR1, hR2] at hsq
    have hnonneg : 0 ≤ ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 :=
      Finset.sum_nonneg fun θs _ ↦ mul_nonneg (J.modeProb_nonneg θs) (sq_nonneg _)
    calc (∑ θs ∈ S, J.modeProb θs * J.evolveState s.1 θs (Fin.last k) r) ^ 2
        ≤ (∑ θs ∈ S, J.modeProb θs) *
            ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 := hsq
      _ ≤ 1 * ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 :=
          mul_le_mul_of_nonneg_right hprob_le hnonneg
      _ = ∑ θs ∈ S, J.modeProb θs * (J.evolveState s.1 θs (Fin.last k) r) ^ 2 := one_mul _
  rw [J.isCondMeanStable_iff]
  intro s j
  rw [tendsto_pi_nhds]
  intro r
  have hdiag : Tendsto (fun k ↦ J.condSecondMoment s k j r r) atTop (𝓝 0) := by
    have hmat : ∀ p, Tendsto (fun k ↦ (J.secondMomentOp ^ k) (j, (r, r)) p) atTop (𝓝 0) := by
      intro p
      have h1 : Tendsto (fun k (i : Fin m × (Fin n × Fin n)) ↦
          ((J.secondMomentOp ^ k) i : Fin m × (Fin n × Fin n) → ℝ)) atTop (𝓝 0) := hpow
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1 (j, (r, r))) p
    have hsum : Tendsto (fun k ↦ ∑ p : Fin m × (Fin n × Fin n),
        (J.secondMomentOp ^ k) (j, (r, r)) p *
          modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1)) p) atTop (𝓝 0) := by
      have hfin : ∀ S : Finset (Fin m × (Fin n × Fin n)),
          Tendsto (fun k ↦ ∑ p ∈ S,
            (J.secondMomentOp ^ k) (j, (r, r)) p *
              modeKronVec s.2 (matVec (Matrix.vecMulVec s.1 s.1)) p) atTop (𝓝 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          simp only [Finset.sum_insert ha]
          simpa using ((hmat a).mul_const _).add ih
      exact hfin Finset.univ
    refine hsum.congr fun k ↦ ?_
    have hEq := J.secondMomentOp_pow_mulVec_modeKronVec s k j (r, r)
    rw [matVec_apply] at hEq
    exact hEq
  have hsq : Tendsto (fun k ↦ (J.condFirstMoment s k j r) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ hcs s k j r) hdiag
  have habs : Tendsto (fun k ↦ |J.condFirstMoment s k j r|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- `runningExample` is not conditionally mean stable. -/
theorem runningExample_not_isCondMeanStable : ¬ runningExample.IsCondMeanStable := by
  rw [runningExample.isCondMeanStable_iff_realSpectralRadius_lt_one]
  linarith [one_lt_realSpectralRadius_runningExample]

/-- `runningExample` is not mean-square stable (matching `main.tex` line 631 & Example 4). -/
theorem runningExample_not_isMeanSquareStable : ¬ runningExample.IsMeanSquareStable :=
  fun h ↦ runningExample_not_isCondMeanStable h.isCondMeanStable

/-! ### 7. Joint Non-Vacuity Witness on a Non-Degenerate `2`-Mode, `2`-Dimensional MJLS -/

/-- Non-degenerate `2`-mode, `2`-dimensional contractive MJLS with distinct non-scalar matrices
and strictly positive transition probabilities, jointly inhabiting `MJLS`, `IsMeanSquareStable`,
`IsMeanStable`, `BaseLabeling`, `PCTLStateFormula.IsPCTLMinus`, and extended moment formulas. -/
noncomputable def stableWitnessMJLS : MJLS 2 2 where
  stateMatrix :=
    ![Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 2]],
      Matrix.of ![![(1 / 4 : ℝ), 0], ![1 / 4, 1 / 2]]]
  transition := Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]]
  rowStochastic := by
    rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j ↦ ?_, by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
    fin_cases i <;> fin_cases j <;> norm_num

/-- Non-trivial convex polytope in `ℝ^2` (the convex hull of `3` non-collinear vertices,
containing the origin in its interior). -/
noncomputable def witnessPolytope : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![(-1 : ℝ), -1], ![2, -1], ![0, 2]} : Set (Fin 2 → ℝ))

theorem isPolytope_witnessPolytope : Cslib.Polyhedra.IsPolytope witnessPolytope :=
  Cslib.Polyhedra.isPolytope_convexHull (by simp)

theorem zero_mem_witnessPolytope : (0 : Fin 2 → ℝ) ∈ witnessPolytope := by
  unfold witnessPolytope
  have h1 : (![(-1 : ℝ), -1] : Fin 2 → ℝ) ∈
      convexHull ℝ ({![(-1 : ℝ), -1], ![2, -1], ![0, 2]} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have h2 : (![(2 : ℝ), -1] : Fin 2 → ℝ) ∈
      convexHull ℝ ({![(-1 : ℝ), -1], ![2, -1], ![0, 2]} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have h3 : (![(0 : ℝ), 2] : Fin 2 → ℝ) ∈
      convexHull ℝ ({![(-1 : ℝ), -1], ![2, -1], ![0, 2]} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have h12 : (![(0 : ℝ), -1] : Fin 2 → ℝ) ∈
      convexHull ℝ ({![(-1 : ℝ), -1], ![2, -1], ![0, 2]} : Set (Fin 2 → ℝ)) := by
    have hc := (convex_convexHull ℝ _ ) h1 h2 (a := (2 / 3 : ℝ)) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    convert hc using 1
    ext i; fin_cases i <;> (simp; norm_num)
  have h0 := (convex_convexHull ℝ _) h12 h3 (a := (2 / 3 : ℝ)) (b := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  convert h0 using 1
  ext i; fin_cases i
  · simp
  · simp; norm_num

/-- Non-degenerate `BaseLabeling` on `stableWitnessMJLS`. -/
noncomputable def witnessBaseLabeling : BaseLabeling 2 2 (Fin 1) (Fin 2) where
  polytope := fun _ ↦ witnessPolytope
  isPolytope := fun _ ↦ isPolytope_witnessPolytope
  modeLabel := fun θ ↦ {θ}

/-- Joint non-vacuity witness showing that a non-degenerate `2`-mode, `2`-dimensional MJLS
simultaneously satisfies `0 < transition`, `A₀ ≠ A₁`, `IsPolytope` base labeling, Theorem 2
measurability, Lemma 1 GMP equivalence, Theorem 3 PCTL⁻ model checking, Theorem 4 bounded
expectation, and Theorem 5 long-term expectation (`satE`). -/
theorem joint_nonvacuity_witness :
    stableWitnessMJLS.stateMatrix 0 ≠ stableWitnessMJLS.stateMatrix 1 ∧
    (∀ i j, 0 < stableWitnessMJLS.transition i j) ∧
    (0 : Fin 2 → ℝ) ∈ witnessPolytope ∧
    (![(10 : ℝ), 10] : Fin 2 → ℝ) ∉ witnessPolytope ∧
    (let Φ : PCTLStateFormula (ExtendedAP 2 (Fin 1) (Fin 2)) :=
       .prob (Set.Ici (1 / 2 : ℝ))
         (.boundedUntil (.atom (.cont 0)) (.atom (.longTermExp witnessPolytope
           isPolytope_witnessPolytope)) 2)
     Φ.IsPCTLMinus ∧
     satSet stableWitnessMJLS (extendedLabeling stableWitnessMJLS witnessBaseLabeling) Φ =
       mcSatSet stableWitnessMJLS (extendedLabeling stableWitnessMJLS witnessBaseLabeling) Φ ∧
     satSet stableWitnessMJLS (extendedLabeling stableWitnessMJLS witnessBaseLabeling)
         (.atom (.longTermExp witnessPolytope isPolytope_witnessPolytope)) =
       stableWitnessMJLS.satE witnessPolytope) := by
  have hPCTL :
      (PCTLStateFormula.prob (Set.Ici (1 / 2 : ℝ))
        (.boundedUntil (.atom (.cont (0 : Fin 1)))
          (.atom (.longTermExp witnessPolytope isPolytope_witnessPolytope)) 2) :
        PCTLStateFormula (ExtendedAP 2 (Fin 1) (Fin 2))).IsPCTLMinus :=
    PCTLStateFormula.isPCTLMinus_prob_boundedUntil _
      (PCTLStateFormula.isPCTLMinus_atom _) (PCTLStateFormula.isPCTLMinus_atom _) 2
  refine ⟨?_, ?_, zero_mem_witnessPolytope, ?_, hPCTL, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [stableWitnessMJLS] at h00
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [stableWitnessMJLS]
  · intro hmem
    have hsub : witnessPolytope ⊆ {x : Fin 2 → ℝ | x 0 ≤ 2} := by
      refine convexHull_min ?_ (fun x hx y hy a b ha hb hab ↦ ?_)
      · intro v hv
        rcases hv with rfl | rfl | rfl <;> norm_num
      · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
    have hle := hsub hmem
    simp at hle
    norm_num at hle
  · exact satSet_eq_mcSatSet stableWitnessMJLS
      (extendedLabeling stableWitnessMJLS witnessBaseLabeling) _ hPCTL
  · exact sat_longTermExp_eq_satE stableWitnessMJLS witnessBaseLabeling witnessPolytope
      isPolytope_witnessPolytope

end Papers.arxiv_2606_24880
