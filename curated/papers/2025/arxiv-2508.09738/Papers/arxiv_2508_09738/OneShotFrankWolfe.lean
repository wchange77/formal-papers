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

public import Papers.arxiv_2508_09738.BinaryEquivalence
public import Papers.arxiv_2508_09738.GreedyFrankWolfe

import Mathlib.Topology.Algebra.Module.Basic

/-!
# One-Shot Frank–Wolfe Convergence and Multiclass Gaussian-Graph Benchmark

One-Shot Frank–Wolfe (OSFW) single-iteration convergence for penalty-based multiclass graph
segmentation and end-to-end joint hypothesis verification on a concrete 3-node, 3-class
semi-supervised Gaussian similarity graph under standard Lean axioms: the OSFW single-step oracle
scheme, strict-concavity one-step descent and exact/Armijo unit step-size optimality on `[0, 1]`,
strict local optimality of binary partitions below the GFW penalty threshold `ε̃`, one-step GFW
stationarity and equivalence with OSFW when `0 < ε < \min(εBar, ε̃)` in both product and literal
division threshold forms, and joint inhabitation on a 3-node, 3-class Gaussian-graph benchmark.

## Main declarations

* **One-Shot Frank–Wolfe scheme & support-simplex gap nonnegativity**:
  `Papers.arxiv_2508_09738.IsOsfwOutput`,
  `Papers.arxiv_2508_09738.exists_isOsfwOutput`,
  `Papers.arxiv_2508_09738.IsOsfwOutput.mem_binaryFeasibleSet`,
  `Papers.arxiv_2508_09738.fwGap_nonneg_of_mem_glmoSet`,
  `Papers.arxiv_2508_09738.IsOsfwOutput.fwGap_nonneg`.
* **Small-penalty strict-concavity descent & unit step-size optimality**:
  `Papers.arxiv_2508_09738.isArmijoStep_one_of_small_penalty`,
  `Papers.arxiv_2508_09738.osfw_strict_descent_of_ne`,
  `Papers.arxiv_2508_09738.IsOsfwOutput.strict_descent_of_ne`,
  `Papers.arxiv_2508_09738.osfw_exact_lineSearch_eq_one`.
* **One-step stationarity, strict local optimality & GFW = OSFW equivalence**:
  `Papers.arxiv_2508_09738.isStrictLocalMinOn_of_mem_binaryFeasibleSet_below_threshold`,
  `Papers.arxiv_2508_09738.osfw_stationary_in_one_step`,
  `Papers.arxiv_2508_09738.osfw_stationary_in_one_step_of_lt_min`,
  `Papers.arxiv_2508_09738.osfw_stationary_in_one_step_of_lt_min_div`.
* **3-node, 3-class semi-supervised Gaussian-graph benchmark**:
  `Papers.arxiv_2508_09738.benchmarkFeatures`,
  `Papers.arxiv_2508_09738.benchmarkWeights`,
  `Papers.arxiv_2508_09738.benchmarkFidelityWeights`,
  `Papers.arxiv_2508_09738.benchmarkPrior`,
  `Papers.arxiv_2508_09738.benchmark_joint_hypotheses_inhabited`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`),
  `\label{sec:projectionfreeapproaches}` (`\label{alg:FW3}`, lines 511–530)
  and Appendix F (lines 1041–1047): `IsOsfwOutput`, `exists_isOsfwOutput`,
  `fwGap_nonneg_of_mem_glmoSet`, `isArmijoStep_one_of_small_penalty`,
  `osfw_strict_descent_of_ne`, `IsOsfwOutput.strict_descent_of_ne`,
  `osfw_exact_lineSearch_eq_one`,
  `isStrictLocalMinOn_of_mem_binaryFeasibleSet_below_threshold`,
  `osfw_stationary_in_one_step`, `osfw_stationary_in_one_step_of_lt_min`,
  `osfw_stationary_in_one_step_of_lt_min_div`.
* `main.tex` (`arXiv:2508.09738`), and `\label{sec:numexp}` (lines 136–150, 265–282,
  464–530, 557–558): `benchmarkFeatures`, `benchmarkWeights`, `benchmarkFidelityWeights`,
  `benchmarkPrior`, `benchmark_joint_hypotheses_inhabited`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Filter Matrix Optimization PaperLib
open scoped Gradient InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. One-Shot Frank–Wolfe Scheme and Support-Simplex Gap Nonnegativity -/

section OsfwScheme
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]

/-- Output relation of the One-Shot Frank–Wolfe (OSFW) method: given an initial feasible soft
assignment `U₀ ∈ feasibleSet V κ`, compute `U₁ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)`
in one oracle call. -/
def IsOsfwOutput (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (UHat U₀ U₁ : Matrix V κ ℝ) : Prop :=
  U₀ ∈ feasibleSet V κ ∧ U₁ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)

/-- Definitional expansion of `IsOsfwOutput`. -/
theorem isOsfwOutput_def (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (UHat U₀ U₁ : Matrix V κ ℝ) :
    IsOsfwOutput W ε ω UHat U₀ U₁ =
      (U₀ ∈ feasibleSet V κ ∧ U₁ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)) := by rfl

/-- Logical equivalence characterization of `IsOsfwOutput`. -/
@[simp, grind =] theorem isOsfwOutput_iff {W : Matrix V V ℝ} {ε : ℝ} {ω : V → ℝ}
    {UHat U₀ U₁ : Matrix V κ ℝ} :
    IsOsfwOutput W ε ω UHat U₀ U₁ ↔
      U₀ ∈ feasibleSet V κ ∧ U₁ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀) := by rfl

/-- For every feasible initialization `U₀ ∈ feasibleSet V κ`, at least one OSFW output `U₁`
exists. -/
theorem exists_isOsfwOutput (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (UHat : Matrix V κ ℝ)
    {U₀ : Matrix V κ ℝ} (hU₀ : U₀ ∈ feasibleSet V κ) :
    ∃ U₁ : Matrix V κ ℝ, IsOsfwOutput W ε ω UHat U₀ U₁ := by
  obtain ⟨U₁, hU₁⟩ := glmoSet_nonempty hU₀ (∇ (penalizedEnergy W ε ω UHat) U₀)
  exact ⟨U₁, isOsfwOutput_iff.mpr ⟨hU₀, hU₁⟩⟩

/-- Every OSFW output `U₁` is a binary partition matrix in `binaryFeasibleSet V κ`. -/
theorem IsOsfwOutput.mem_binaryFeasibleSet {W : Matrix V V ℝ} {ε : ℝ} {ω : V → ℝ}
    {UHat U₀ U₁ : Matrix V κ ℝ} (h : IsOsfwOutput W ε ω UHat U₀ U₁) :
    U₁ ∈ binaryFeasibleSet V κ :=
  glmoSet_subset_binaryFeasibleSet U₀ _ (isOsfwOutput_iff.mp h).2

omit [DecidableEq V] in
/-- Every GLMO selection `S ∈ glmoSet U G` from a feasible matrix `U ∈ feasibleSet V κ` has
nonnegative directional gap `0 ≤ fwGap G U S` (equivalently `⟪G, S⟫_F ≤ ⟪G, U⟫_F`). -/
theorem fwGap_nonneg_of_mem_glmoSet {U G S : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (hS : S ∈ glmoSet U G) : 0 ≤ fwGap G U S := by
  have hmin := ((mem_glmoSet_iff_supportSimplex_min hU).mp hS).2
  have hU_supp (i : V) : U i ∈ supportSimplex (U i) :=
    mem_supportSimplex.mpr ⟨mem_feasibleSet.mp hU i, fun j hj ↦ by
      by_contra hne; exact hj (mem_rowSupport_iff.mpr hne)⟩
  rw [fwGap_def, inner_sub_right, neg_sub, sub_nonneg, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hmin i (U i) (hU_supp i)

/-- Every OSFW output `U₁` satisfies `0 ≤ fwGap (∇ E(U₀)) U₀ U₁` without any penalty-size
restriction. -/
theorem IsOsfwOutput.fwGap_nonneg {W : Matrix V V ℝ} {ε : ℝ} {ω : V → ℝ}
    {UHat U₀ U₁ : Matrix V κ ℝ} (h : IsOsfwOutput W ε ω UHat U₀ U₁) :
    0 ≤ fwGap (∇ (penalizedEnergy W ε ω UHat) U₀) U₀ U₁ :=
  fwGap_nonneg_of_mem_glmoSet (isOsfwOutput_iff.mp h).1 (isOsfwOutput_iff.mp h).2
end OsfwScheme

/-! ### 2. Small-Penalty Strict-Concavity Descent and Unit Step-Size Optimality -/

private lemma frobenius_inner_smul_left_osfw {V κ : Type*} [Fintype V] [Fintype κ]
    (t : ℝ) (A B : Matrix V κ ℝ) : ⟪t • A, B⟫_ℝ = t * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left t A B

private lemma frobenius_inner_smul_right_osfw {V κ : Type*} [Fintype V] [Fintype κ]
    (t : ℝ) (A B : Matrix V κ ℝ) : ⟪A, t • B⟫_ℝ = t * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_osfw, real_inner_comm]

private lemma hessianQuadForm_smul_osfw {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (t : ℝ) (D : Matrix V κ ℝ) :
    hessianQuadForm W ε ω (t • D) = t ^ 2 * hessianQuadForm W ε ω D := by
  rw [hessianQuadForm_def, hessianQuadForm_def, Matrix.mul_smul, frobenius_inner_smul_left_osfw,
    frobenius_inner_smul_right_osfw]; ring

section SmallPenaltyLineSearch
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ]

/-- In the small-penalty strictly concave regime `0 < ε ≤ εBar` with
`εBar * λ_{\max}(L_s + D_ω) < 2`, Armijo backtracking terminates immediately at `j = 0` (`α = 1`)
whenever `γ ≤ 1` and `0 ≤ -⟪∇ E(U), D⟫_F`. -/
theorem isArmijoStep_one_of_small_penalty {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    (UHat U D : Matrix V κ ℝ) {γ δ : ℝ} (hγ : γ ≤ 1)
    (hgap : 0 ≤ -⟪∇ (penalizedEnergy W ε ω UHat) U, D⟫_ℝ) :
    IsArmijoStep (penalizedEnergy W ε ω UHat) U D γ δ 1 := by
  rw [isArmijoStep_iff]
  refine ⟨0, (pow_zero δ).symm, ?_, fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩
  simp only [pow_zero, one_smul]
  have hexp := penalizedEnergy_add_eq hW ε ω UHat U D
  have hq_nonpos : hessianQuadForm W ε ω D ≤ 0 := by
    by_cases hD : D = 0
    · simp [hessianQuadForm_def, hD]
    · exact (hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar hD).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hγ) hgap]

/-- First-order strict-concavity one-step descent inequality in the small-penalty regime: whenever
`S₀ ≠ U₀` and `0 ≤ -⟪∇ E(U₀), S₀ - U₀⟫_F`, the single-step decrease `E(U₀) - E(S₀)` strictly
exceeds the linearized decrease `-⟪∇ E(U₀), S₀ - U₀⟫_F` and is strictly positive. -/
theorem osfw_strict_descent_of_ne {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    (UHat U₀ S₀ : Matrix V κ ℝ)
    (hgap : 0 ≤ -⟪∇ (penalizedEnergy W ε ω UHat) U₀, S₀ - U₀⟫_ℝ) (hne : S₀ ≠ U₀) :
    -⟪∇ (penalizedEnergy W ε ω UHat) U₀, S₀ - U₀⟫_ℝ <
        penalizedEnergy W ε ω UHat U₀ - penalizedEnergy W ε ω UHat S₀ ∧
      0 < penalizedEnergy W ε ω UHat U₀ - penalizedEnergy W ε ω UHat S₀ := by
  have hexp := penalizedEnergy_add_eq hW ε ω UHat U₀ (S₀ - U₀)
  rw [add_sub_cancel] at hexp
  have hq_neg : hessianQuadForm W ε ω (S₀ - U₀) < 0 :=
    hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar (sub_ne_zero.mpr hne)
  have hlt : -⟪∇ (penalizedEnergy W ε ω UHat) U₀, S₀ - U₀⟫_ℝ <
      penalizedEnergy W ε ω UHat U₀ - penalizedEnergy W ε ω UHat S₀ := by linarith
  exact ⟨hlt, hgap.trans_lt hlt⟩

/-- For any OSFW output `U₁ ≠ U₀` in the small-penalty regime `0 < ε ≤ εBar` with
`εBar * λ_{\max}(L_s + D_ω) < 2`, `E(U₀) - E(U₁) > -⟪∇ E(U₀), U₁ - U₀⟫_F ≥ 0`. -/
theorem IsOsfwOutput.strict_descent_of_ne [DecidableEq κ] {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    {UHat U₀ U₁ : Matrix V κ ℝ} (hosfw : IsOsfwOutput W ε ω UHat U₀ U₁) (hne : U₁ ≠ U₀) :
    -⟪∇ (penalizedEnergy W ε ω UHat) U₀, U₁ - U₀⟫_ℝ <
        penalizedEnergy W ε ω UHat U₀ - penalizedEnergy W ε ω UHat U₁ ∧
      0 < penalizedEnergy W ε ω UHat U₀ - penalizedEnergy W ε ω UHat U₁ := by
  have hgap : 0 ≤ -⟪∇ (penalizedEnergy W ε ω UHat) U₀, U₁ - U₀⟫_ℝ := by
    rw [← fwGap_def]; exact hosfw.fwGap_nonneg
  exact osfw_strict_descent_of_ne hW hW_nonneg hd hω hε hε_le hεBar UHat U₀ U₁ hgap hne

/-- Exact line search on `[0, 1]` uniquely selects the unit step size `α = 1` in the small-penalty
strictly concave regime whenever `S₀ ≠ U₀` and `0 ≤ -⟪∇ E(U₀), S₀ - U₀⟫_F`. -/
theorem osfw_exact_lineSearch_eq_one {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    (UHat U₀ S₀ : Matrix V κ ℝ)
    (hgap : 0 ≤ -⟪∇ (penalizedEnergy W ε ω UHat) U₀, S₀ - U₀⟫_ℝ) (hne : S₀ ≠ U₀) :
    IsMinOn (fun α : ℝ ↦ penalizedEnergy W ε ω UHat (U₀ + α • (S₀ - U₀))) (Set.Icc 0 1) 1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 →
        penalizedEnergy W ε ω UHat S₀ < penalizedEnergy W ε ω UHat (U₀ + α • (S₀ - U₀)) := by
  let E := penalizedEnergy W ε ω UHat
  let D := S₀ - U₀
  have hq_neg : hessianQuadForm W ε ω D < 0 :=
    hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar (sub_ne_zero.mpr hne)
  have hstrict : ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 → E S₀ < E (U₀ + α • D) := by
    intro α hα hα_ne
    have hα_lt : α < 1 := lt_of_le_of_ne hα.2 hα_ne
    have hexp₁ := penalizedEnergy_add_eq hW ε ω UHat U₀ D
    have hexpα := penalizedEnergy_add_eq hW ε ω UHat U₀ (α • D)
    rw [add_sub_cancel U₀ S₀] at hexp₁
    rw [frobenius_inner_smul_right_osfw, hessianQuadForm_smul_osfw] at hexpα
    have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have h1pα_pos : 0 < 1 + α := by linarith [hα.1]
    have hsq_pos : 0 < 1 - α ^ 2 := by nlinarith
    have hlin_le : (1 - α) * ⟪∇ E U₀, D⟫_ℝ ≤ 0 := by nlinarith
    have hquad_neg : (1 / 2) * (1 - α ^ 2) * hessianQuadForm W ε ω D < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hq_neg
    dsimp only [E] at *; linarith
  refine ⟨isMinOn_iff.mpr fun α hα ↦ ?_, hstrict⟩
  rw [one_smul, add_sub_cancel]
  by_cases hα1 : α = 1
  · subst hα1; rw [one_smul, add_sub_cancel]
  · exact (hstrict α hα hα1).le
end SmallPenaltyLineSearch

/-! ### 3. One-Shot Frank–Wolfe Convergence and Strict Local Optimality -/

section OsfwConvergence
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ] [DecidableEq κ]

omit [DecidableEq V] [Nonempty V] in
private lemma frobenius_norm_sq_le_two_norm_mul_deficit {U Z : Matrix V κ ℝ}
    (hZ : Z ∈ feasibleSet V κ) {c : V → κ} (hc : ∀ i, U i = Pi.single (c i) 1) :
    ‖Z - U‖ ^ 2 ≤ 2 * ‖Z - U‖ * ∑ i : V, (1 - Z i (c i)) := by
  have hcoord_le (i : V) (j : κ) : |(Z - U) i j| ≤ ‖Z - U‖ := by
    have hsq : ((Z - U) i j) ^ 2 ≤ ‖Z - U‖ ^ 2 := by
      rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
      have hrow : ((Z - U) i j) ^ 2 ≤ ∑ m : κ, ((Z - U) i m) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hrow.trans (Finset.single_le_sum (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
  have hlhs : ‖Z - U‖ ^ 2 = ∑ i : V, ∑ j : κ, ((Z - U) i j) ^ 2 := by
    rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hU_ci : U i (c i) = 1 := by rw [hc i, Pi.single_eq_same]
  have hU_other (j : κ) (hjc : j ≠ c i) : U i j = 0 := by rw [hc i, Pi.single_eq_of_ne hjc]
  have hZ_erase : 1 - Z i (c i) = ∑ j ∈ Finset.univ.erase (c i), Z i j := by
    linarith [Finset.add_sum_erase Finset.univ (Z i) (Finset.mem_univ (c i)),
      row_sum_eq_one_of_mem_feasibleSet hZ i]
  have hl1 : ∑ j : κ, |(Z - U) i j| = 2 * (1 - Z i (c i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))]
    have h1 : |(Z - U) i (c i)| = 1 - Z i (c i) := by
      rw [Matrix.sub_apply, hU_ci, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (entry_le_one_of_mem_feasibleSet hZ i _))]
    have h2 : ∑ j ∈ Finset.univ.erase (c i), |(Z - U) i j| =
        ∑ j ∈ Finset.univ.erase (c i), Z i j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Matrix.sub_apply, hU_other j (Finset.ne_of_mem_erase hj), sub_zero,
          abs_of_nonneg (entry_nonneg_of_mem_feasibleSet hZ i j)]
    linarith
  calc ∑ j : κ, ((Z - U) i j) ^ 2
      = ∑ j : κ, |(Z - U) i j| * |(Z - U) i j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ j : κ, ‖Z - U‖ * |(Z - U) i j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcoord_le i j) (abs_nonneg _)
    _ = ‖Z - U‖ * ∑ j : κ, |(Z - U) i j| := (Finset.mul_sum _ _ _).symm
    _ = 2 * ‖Z - U‖ * (1 - Z i (c i)) := by rw [hl1]; ring

omit [DecidableEq κ] in
private lemma neg_gradLipschitzBound_mul_sq_le_hessianQuadForm {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {ε : ℝ} (hε : 0 < ε) (UHat U Z : Matrix V κ ℝ) :
    -(gradLipschitzBound hW ε ω * ‖Z - U‖ ^ 2) ≤ hessianQuadForm W ε ω (Z - U) := by
  have hpen : ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • Z) -
      ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U) = -((2 / ε) • (Z - U)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, onesMatrix_apply,
      smul_eq_mul, div_eq_mul_inv]; ring
  have hdiff : ∇ (penalizedEnergy W ε ω UHat) Z - ∇ (penalizedEnergy W ε ω UHat) U =
      (symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)) * (Z - U) := by
    rw [gradient_penalizedEnergy hW, gradient_penalizedEnergy hW, Matrix.sub_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_sub]
    exact sub_eq_zero.mp (by
      have : (2 / ε) • (Z - U) = -(ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • Z) -
          ε⁻¹ • (onesMatrix V κ - (2 : ℝ) • U)) := by rw [hpen, neg_neg]
      rw [this]; abel)
  have hcs : |hessianQuadForm W ε ω (Z - U)| ≤ gradLipschitzBound hW ε ω * ‖Z - U‖ ^ 2 := by
    rw [hessianQuadForm_def, ← hdiff]
    calc |⟪Z - U, ∇ (penalizedEnergy W ε ω UHat) Z - ∇ (penalizedEnergy W ε ω UHat) U⟫_ℝ|
        ≤ ‖Z - U‖ * ‖∇ (penalizedEnergy W ε ω UHat) Z - ∇ (penalizedEnergy W ε ω UHat) U‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖Z - U‖ * (gradLipschitzBound hW ε ω * ‖Z - U‖) := mul_le_mul_of_nonneg_left
          (norm_gradient_penalizedEnergy_sub_le hW hW_nonneg hd hε hω UHat Z U) (norm_nonneg _)
      _ = gradLipschitzBound hW ε ω * ‖Z - U‖ ^ 2 := by ring
  exact (abs_le.mp hcs).1

omit [DecidableEq κ] in
/-- Below the GFW penalty threshold `ε * (|κ| * (ρ^{\max} + d_ω^{\max})) < 1`, every binary
partition matrix `U ∈ binaryFeasibleSet V κ` is a strict local minimizer of `penalizedEnergy` on
`feasibleSet V κ`. -/
theorem isStrictLocalMinOn_of_mem_binaryFeasibleSet_below_threshold {W : Matrix V V ℝ}
    (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i)
    {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i) {UHat U : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
    (hU : U ∈ binaryFeasibleSet V κ) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1) :
    IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) U := by
  classical
  have hU_feas : U ∈ feasibleSet V κ := binaryFeasibleSet_subset_feasibleSet hU
  obtain ⟨c, hc⟩ := mem_binaryFeasibleSet_iff_exists_class.mp hU
  let G := ∇ (penalizedEnergy W ε ω UHat) U
  have hrow_strict (i : V) (j : κ) (hjc : j ≠ c i) : G i (c i) < G i j :=
    gradient_penalizedEnergy_strict_min_of_row_single hW hω hUHat hU_feas hε hε_lt (hc i) hjc
  let P : Finset (V × κ) := Finset.univ.filter fun p ↦ p.2 ≠ c p.1
  rw [isStrictLocalMinOn_iff]
  refine ⟨hU_feas, ?_⟩
  by_cases hP : P.Nonempty
  · let fgap : V × κ → ℝ := fun p ↦ G p.1 p.2 - G p.1 (c p.1)
    let μ : ℝ := P.inf' hP fgap
    have hμ_pos : 0 < μ := by
      obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' hP fgap
      have h1 : μ = fgap p := hp_eq
      rw [h1]; exact sub_pos.mpr (hrow_strict p.1 p.2 (Finset.mem_filter.mp hp).2)
    have hμ_le (i : V) (j : κ) (hjc : j ≠ c i) : μ ≤ G i j - G i (c i) :=
      Finset.inf'_le fgap (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hjc⟩)
    let LBar : ℝ := gradLipschitzBound hW ε ω
    have hLBar_pos : 0 < LBar := gradLipschitzBound_pos hW hW_nonneg hd hε hω
    filter_upwards [Metric.ball_mem_nhds U (div_pos hμ_pos hLBar_pos)]
      with Z hZ_ball hZ_feas hZ_ne
    have hdist : ‖Z - U‖ < μ / LBar := by simpa [dist_eq_norm] using Metric.mem_ball.mp hZ_ball
    have hL_mul : ‖Z - U‖ * LBar < μ := (lt_div_iff₀ hLBar_pos).mp hdist
    have hnorm_pos : 0 < ‖Z - U‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZ_ne)
    let S_Z : ℝ := ∑ i : V, (1 - Z i (c i))
    have hnorm_sq_le := frobenius_norm_sq_le_two_norm_mul_deficit hZ_feas hc
    have hSZ_pos : 0 < S_Z := by nlinarith [sq_pos_of_pos hnorm_pos]
    have hinner_ge : μ * S_Z ≤ ⟪G, Z - U⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hU_ci : U i (c i) = 1 := by rw [hc i, Pi.single_eq_same]
      have hU_other (j : κ) (hjc : j ≠ c i) : U i j = 0 := by rw [hc i, Pi.single_eq_of_ne hjc]
      have hZ_erase : 1 - Z i (c i) = ∑ j ∈ Finset.univ.erase (c i), Z i j := by
        linarith [Finset.add_sum_erase Finset.univ (Z i) (Finset.mem_univ (c i)),
          row_sum_eq_one_of_mem_feasibleSet hZ_feas i]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))]
      have h1 : G i (c i) * (Z - U) i (c i) = -(G i (c i) * (1 - Z i (c i))) := by
        rw [Matrix.sub_apply, hU_ci]; ring
      have h2 : ∑ j ∈ Finset.univ.erase (c i), G i j * (Z - U) i j =
          ∑ j ∈ Finset.univ.erase (c i), G i j * Z i j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Matrix.sub_apply, hU_other j (Finset.ne_of_mem_erase hj), sub_zero]
      have h3 : -(G i (c i) * (1 - Z i (c i))) + ∑ j ∈ Finset.univ.erase (c i), G i j * Z i j =
          ∑ j ∈ Finset.univ.erase (c i), (G i j - G i (c i)) * Z i j := by
        rw [hZ_erase, Finset.mul_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, h3, hZ_erase, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_right (hμ_le i j (Finset.ne_of_mem_erase hj))
          (entry_nonneg_of_mem_feasibleSet hZ_feas i j)
    have hq_lower := neg_gradLipschitzBound_mul_sq_le_hessianQuadForm
      hW hW_nonneg hd hω hε UHat U Z
    have hrem_lt : (1 / 2) * LBar * ‖Z - U‖ ^ 2 < μ * S_Z := by
      have h1 : (1 / 2) * LBar * ‖Z - U‖ ^ 2 ≤ (‖Z - U‖ * LBar) * S_Z := by
        nlinarith [mul_le_mul_of_nonneg_left hnorm_sq_le hLBar_pos.le]
      exact h1.trans_lt (mul_lt_mul_of_pos_right hL_mul hSZ_pos)
    have hexp := penalizedEnergy_add_eq hW ε ω UHat U (Z - U)
    rw [add_sub_cancel] at hexp
    dsimp only [G] at hinner_ge
    linarith
  · refine Filter.Eventually.of_forall fun Z hZ_feas hZ_ne ↦ False.elim (hZ_ne ?_)
    ext i j
    have hjc : j = c i := by
      by_contra hne
      exact hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩⟩
    subst hjc
    have hZ_sum : ∑ k : κ, Z i k = Z i (c i) := by
      rw [Finset.sum_eq_single (c i)]
      · intro k _ hk
        exact False.elim (hP ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k), hk⟩⟩)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ (c i)))
    rw [← hZ_sum, row_sum_eq_one_of_mem_feasibleSet hZ_feas i, hc i, Pi.single_eq_same]

/-- One-Shot Frank–Wolfe (OSFW) one-step convergence: when `0 < ε ≤ εBar` with
`εBar * λ_{\max}(L_s + D_ω) < 2` and `ε * (|κ| * (ρ^{\max} + d_ω^{\max})) < 1`, for any feasible
`U₀ ∈ feasibleSet V κ` and `S₀ ∈ glmoSet U₀ (∇ E(U₀))`, the OSFW output `S₀` is binary feasible,
minimizes `α ↦ E(U₀ + α • (S₀ - U₀))` over `[0, 1]` at `α = 1`, is accepted at `α = 1` by Armijo
line search, satisfies `glmoSet S₀ (∇ E(S₀)) = lmoSet (∇ E(S₀)) = {S₀}`, is stationary on `Σ` and
a strict local minimizer of `E` on `Σ`, and fixes all subsequent GFW iterates (`U k = S₀` for all
`k ≥ 1`). -/
theorem osfw_stationary_in_one_step {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {UHat U₀ S₀ : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ)
    (hU₀ : U₀ ∈ feasibleSet V κ) {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    (hε_lt : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1)
    (hS₀ : S₀ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)) :
    IsOsfwOutput W ε ω UHat U₀ S₀ ∧
      S₀ ∈ binaryFeasibleSet V κ ∧
      IsMinOn (fun α : ℝ ↦ penalizedEnergy W ε ω UHat (U₀ + α • (S₀ - U₀))) (Set.Icc 0 1) 1 ∧
      (∀ γ δ : ℝ, γ ≤ 1 → IsArmijoStep (penalizedEnergy W ε ω UHat) U₀ (S₀ - U₀) γ δ 1) ∧
      glmoSet S₀ (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      lmoSet (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      IsStationaryOnSigma (∇ (penalizedEnergy W ε ω UHat) S₀) S₀ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) S₀ ∧
      ∀ (U S : ℕ → Matrix V κ ℝ) (α : ℕ → ℝ),
        U 1 = S₀ → (∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k))) →
        (∀ k, U (k + 1) = U k + α k • (S k - U k)) → ∀ k ≥ 1, U k = S₀ := by
  let E := penalizedEnergy W ε ω UHat
  have hosfw : IsOsfwOutput W ε ω UHat U₀ S₀ := isOsfwOutput_iff.mpr ⟨hU₀, hS₀⟩
  have hS₀_bin : S₀ ∈ binaryFeasibleSet V κ := hosfw.mem_binaryFeasibleSet
  have hS₀_feas : S₀ ∈ feasibleSet V κ := binaryFeasibleSet_subset_feasibleSet hS₀_bin
  have hgap : 0 ≤ -⟪∇ E U₀, S₀ - U₀⟫_ℝ := by rw [← fwGap_def]; exact hosfw.fwGap_nonneg
  have hexact : IsMinOn (fun α : ℝ ↦ E (U₀ + α • (S₀ - U₀))) (Set.Icc 0 1) 1 := by
    by_cases hne : S₀ = U₀
    · subst hne; simp [isMinOn_iff]
    · exact (osfw_exact_lineSearch_eq_one hW hW_nonneg hd hω hε hε_le hεBar UHat U₀ S₀ hgap hne).1
  have harm_one (γ δ : ℝ) (hγ : γ ≤ 1) : IsArmijoStep E U₀ (S₀ - U₀) γ δ 1 :=
    isArmijoStep_one_of_small_penalty hW hW_nonneg hd hω hε hε_le hεBar UHat U₀ (S₀ - U₀) hγ hgap
  have hglmo_S₀ : glmoSet S₀ (∇ E S₀) = {S₀} :=
    glmoSet_eq_singleton_of_mem_binaryFeasibleSet hS₀_bin (∇ E S₀)
  have hlmo_S₀ : lmoSet (∇ E S₀) = {S₀} := by
    rw [← glmoSet_eq_lmoSet hW hω hUHat hS₀_feas hε hε_lt, hglmo_S₀]
  have hstat : IsStationaryOnSigma (∇ E S₀) S₀ :=
    isStationaryOnSigma_of_mem_lmoSet_self (hlmo_S₀ ▸ Set.mem_singleton S₀)
  have hstrict : IsStrictLocalMinOn E (feasibleSet V κ) S₀ :=
    isStrictLocalMinOn_of_mem_binaryFeasibleSet_below_threshold
      hW hW_nonneg hd hω hUHat hS₀_bin hε hε_lt
  refine ⟨hosfw, hS₀_bin, hexact, harm_one, hglmo_S₀, hlmo_S₀, hstat, hstrict, ?_⟩
  intro U S α hU1 hS hupd k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using hU1
  | succ m ih =>
    have hm_eq : U (1 + m) = S₀ := ih (Nat.le_add_right 1 m)
    have hSm : S (1 + m) = S₀ := by
      have hmem := hS (1 + m); rw [hm_eq, hglmo_S₀, Set.mem_singleton_iff] at hmem; exact hmem
    have hstep := hupd (1 + m)
    rw [Nat.add_assoc 1 m 1] at *; rw [hstep, hm_eq, hSm, sub_self, smul_zero, add_zero]
/-- Minimum-threshold form of One-Shot Frank–Wolfe convergence under
`0 < ε < min εBar (gfwPenaltyThreshold W κ ω)` and `εBar * λ_{\max}(L_s + D_ω) < 2`. -/
theorem osfw_stationary_in_one_step_of_lt_min {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hdenom : 0 < laplacianInfNorm W + omegaMax ω)
    {UHat U₀ S₀ : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ) (hU₀ : U₀ ∈ feasibleSet V κ)
    {ε εBar : ℝ} (hε : 0 < ε) (hε_lt_min : ε < min εBar (gfwPenaltyThreshold W κ ω))
    (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
    (hS₀ : S₀ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)) :
    IsOsfwOutput W ε ω UHat U₀ S₀ ∧
      S₀ ∈ binaryFeasibleSet V κ ∧
      IsMinOn (fun α : ℝ ↦ penalizedEnergy W ε ω UHat (U₀ + α • (S₀ - U₀))) (Set.Icc 0 1) 1 ∧
      (∀ γ δ : ℝ, γ ≤ 1 → IsArmijoStep (penalizedEnergy W ε ω UHat) U₀ (S₀ - U₀) γ δ 1) ∧
      glmoSet S₀ (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      lmoSet (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      IsStationaryOnSigma (∇ (penalizedEnergy W ε ω UHat) S₀) S₀ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) S₀ ∧
      ∀ (U S : ℕ → Matrix V κ ℝ) (α : ℕ → ℝ),
        U 1 = S₀ → (∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k))) →
        (∀ k, U (k + 1) = U k + α k • (S k - U k)) → ∀ k ≥ 1, U k = S₀ := by
  have hε_le : ε ≤ εBar := ((lt_min_iff.mp hε_lt_min).1).le
  have hK_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by
    let ⟨i₀⟩ := ‹Nonempty V›
    obtain ⟨j₀, _⟩ := rowSupport_nonempty_of_mem_stdSimplex (mem_feasibleSet.mp hU₀ i₀)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
  have hε_lt_thresh : ε < gfwPenaltyThreshold W κ ω := (lt_min_iff.mp hε_lt_min).2
  have hmul : ε * ((Fintype.card κ : ℝ) * (laplacianInfNorm W + omegaMax ω)) < 1 := by
    rwa [gfwPenaltyThreshold_def, lt_div_iff₀ (mul_pos hK_pos hdenom)] at hε_lt_thresh
  exact osfw_stationary_in_one_step hW hW_nonneg hd hω hUHat hU₀ hε hε_le hεBar hmul hS₀
/-- Literal division-threshold form of One-Shot Frank–Wolfe convergence under
`0 < λ_{\max}(L_s + D_ω)`, `εBar < 2 / λ_{\max}(L_s + D_ω)`,
`0 < laplacianInfNorm W + omegaMax ω`, and `0 < ε < min εBar (gfwPenaltyThreshold W κ ω)`. -/
theorem osfw_stationary_in_one_step_of_lt_min_div {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ}
    (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 < (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue)
    (hdenom : 0 < laplacianInfNorm W + omegaMax ω)
    {UHat U₀ S₀ : Matrix V κ ℝ} (hUHat : UHat ∈ feasibleSet V κ) (hU₀ : U₀ ∈ feasibleSet V κ)
    {ε εBar : ℝ} (hε : 0 < ε) (hε_lt_min : ε < min εBar (gfwPenaltyThreshold W κ ω))
    (hεBar : εBar < 2 / (posSemidef_symNormLaplacian_add_fidelityMatrix
      hW hW_nonneg hd hω).isHermitian.maxEigenvalue)
    (hS₀ : S₀ ∈ glmoSet U₀ (∇ (penalizedEnergy W ε ω UHat) U₀)) :
    IsOsfwOutput W ε ω UHat U₀ S₀ ∧
      S₀ ∈ binaryFeasibleSet V κ ∧
      IsMinOn (fun α : ℝ ↦ penalizedEnergy W ε ω UHat (U₀ + α • (S₀ - U₀))) (Set.Icc 0 1) 1 ∧
      (∀ γ δ : ℝ, γ ≤ 1 → IsArmijoStep (penalizedEnergy W ε ω UHat) U₀ (S₀ - U₀) γ δ 1) ∧
      glmoSet S₀ (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      lmoSet (∇ (penalizedEnergy W ε ω UHat) S₀) = {S₀} ∧
      IsStationaryOnSigma (∇ (penalizedEnergy W ε ω UHat) S₀) S₀ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) S₀ ∧
      ∀ (U S : ℕ → Matrix V κ ℝ) (α : ℕ → ℝ),
        U 1 = S₀ → (∀ k, S k ∈ glmoSet (U k) (∇ (penalizedEnergy W ε ω UHat) (U k))) →
        (∀ k, U (k + 1) = U k + α k • (S k - U k)) → ∀ k ≥ 1, U k = S₀ :=
  osfw_stationary_in_one_step_of_lt_min hW hW_nonneg hd hω hdenom hUHat hU₀ hε hε_lt_min
    ((lt_div_iff₀ hlam).mp hεBar) hS₀
end OsfwConvergence

/-! ### 4. Concrete 3-Node, 3-Class Semi-Supervised Gaussian-Graph Benchmark -/

section Benchmark
/-- 1D node feature coordinates `(0, 1, 2)` in `EuclideanSpace ℝ (Fin 1)` for the 3-node
multiclass Gaussian-graph benchmark. -/
noncomputable def benchmarkFeatures : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 fun _ ↦ (i.val : ℝ)
/-- Definitional expansion of `benchmarkFeatures`. -/
theorem benchmarkFeatures_def :
    benchmarkFeatures = fun i : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (i.val : ℝ) := by rfl
/-- Coordinate evaluation of `benchmarkFeatures`. -/
@[simp, grind =] theorem benchmarkFeatures_apply (i : Fin 3) (k : Fin 1) :
    benchmarkFeatures i k = (i.val : ℝ) := by rfl
/-- Gaussian similarity weight matrix `gaussianWeightMatrix benchmarkFeatures 1` on `Fin 3`. -/
noncomputable def benchmarkWeights : Matrix (Fin 3) (Fin 3) ℝ :=
  gaussianWeightMatrix benchmarkFeatures 1
/-- Definitional expansion of `benchmarkWeights`. -/
theorem benchmarkWeights_def : benchmarkWeights = gaussianWeightMatrix benchmarkFeatures 1 := by
  rfl
/-- Semi-supervised fidelity weights `(1, 1, 0)` on `Fin 3` (labeled nodes `0, 1` and unlabeled
node `2`). -/
def benchmarkFidelityWeights : Fin 3 → ℝ := ![1, 1, 0]
/-- Definitional expansion of `benchmarkFidelityWeights`. -/
theorem benchmarkFidelityWeights_def : benchmarkFidelityWeights = ![1, 1, 0] := by rfl
@[simp, grind =] theorem benchmarkFidelityWeights_zero : benchmarkFidelityWeights 0 = 1 := by rfl
@[simp, grind =] theorem benchmarkFidelityWeights_one : benchmarkFidelityWeights 1 = 1 := by rfl
@[simp, grind =] theorem benchmarkFidelityWeights_two : benchmarkFidelityWeights 2 = 0 := by rfl
/-- 3-class semi-supervised prior matrix on `Fin 3 × Fin 3`: pure phases `e₀, e₁` at labeled nodes
`0, 1` and uniform soft membership `(1/3, 1/3, 1/3)` at unlabeled node `2`. -/
noncomputable def benchmarkPrior : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (Pi.single 0 1 : Fin 3 → ℝ) j
    else if i = 1 then (Pi.single 1 1 : Fin 3 → ℝ) j
    else 1 / 3
/-- Definitional expansion of `benchmarkPrior`. -/
theorem benchmarkPrior_def :
    benchmarkPrior = Matrix.of fun (i j : Fin 3) ↦
      if i = 0 then (Pi.single 0 1 : Fin 3 → ℝ) j
      else if i = 1 then (Pi.single 1 1 : Fin 3 → ℝ) j
      else 1 / 3 := by rfl
/-- Entrywise evaluation of `benchmarkPrior`. -/
@[simp, grind =] theorem benchmarkPrior_apply (i j : Fin 3) :
    benchmarkPrior i j =
      if i = 0 then (Pi.single 0 1 : Fin 3 → ℝ) j
      else if i = 1 then (Pi.single 1 1 : Fin 3 → ℝ) j
      else 1 / 3 := by rfl
/-- The 3-node feature map `benchmarkFeatures` is injective (all three nodes are distinct). -/
theorem benchmarkFeatures_injective : Function.Injective benchmarkFeatures := by
  intro i j hij
  have h0 : benchmarkFeatures i 0 = benchmarkFeatures j 0 := congrArg (fun v ↦ v 0) hij
  simp only [benchmarkFeatures_apply, Nat.cast_inj] at h0; exact Fin.ext h0

/-- Joint non-vacuity and end-to-end instantiation check on the 3-node, 3-class (`K = 3 > 2`)
semi-supervised Gaussian-graph benchmark: all graph, spectral, penalty-threshold, and feasibility
hypotheses hold simultaneously on a nonempty open interval `(0, min εBar ε̃)`, where every OSFW
output from the fractional prior `U₀ = Û ∈ Σ \ Σ̄` achieves strict one-step descent and converges
in one iteration to a stationary strict local binary minimizer. -/
theorem benchmark_joint_hypotheses_inhabited :
    Fintype.card (Fin 3) = 3 ∧ 2 < Fintype.card (Fin 3) ∧
      Function.Injective benchmarkFeatures ∧ benchmarkWeights.IsSymm ∧
      (∀ i j, 0 < benchmarkWeights i j) ∧ (∀ i j, 0 ≤ benchmarkWeights i j) ∧
      (∀ i, 0 < vertexDegree benchmarkWeights i) ∧ (∀ i, 0 ≤ benchmarkFidelityWeights i) ∧
      (∃ i, 0 < benchmarkFidelityWeights i) ∧ (∃ i, benchmarkFidelityWeights i = 0) ∧
      benchmarkPrior ∈ feasibleSet (Fin 3) (Fin 3) ∧
      benchmarkPrior ∉ binaryFeasibleSet (Fin 3) (Fin 3) ∧
      0 < laplacianInfNorm benchmarkWeights + omegaMax benchmarkFidelityWeights ∧
      0 < gfwPenaltyThreshold benchmarkWeights (Fin 3) benchmarkFidelityWeights ∧
      ∃ (hW : benchmarkWeights.IsSymm) (hW_nn : ∀ i j, 0 ≤ benchmarkWeights i j)
        (hd : ∀ i, 0 < vertexDegree benchmarkWeights i)
        (hω : ∀ i, 0 ≤ benchmarkFidelityWeights i) (εBar ε : ℝ),
        0 < (posSemidef_symNormLaplacian_add_fidelityMatrix
          hW hW_nn hd hω).isHermitian.maxEigenvalue ∧
        εBar < 2 / (posSemidef_symNormLaplacian_add_fidelityMatrix
          hW hW_nn hd hω).isHermitian.maxEigenvalue ∧
        εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
          hW hW_nn hd hω).isHermitian.maxEigenvalue < 2 ∧
        0 < min εBar (gfwPenaltyThreshold benchmarkWeights (Fin 3) benchmarkFidelityWeights) ∧
        0 < ε ∧
        ε < min εBar (gfwPenaltyThreshold benchmarkWeights (Fin 3) benchmarkFidelityWeights) ∧
        ∃ S₀ : Matrix (Fin 3) (Fin 3) ℝ,
          IsOsfwOutput benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior
            benchmarkPrior S₀ ∧
          S₀ ≠ benchmarkPrior ∧ S₀ ∈ binaryFeasibleSet (Fin 3) (Fin 3) ∧
          -⟪∇ (penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior)
              benchmarkPrior, S₀ - benchmarkPrior⟫_ℝ <
            penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior
              benchmarkPrior -
            penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior S₀ ∧
          IsStationaryOnSigma
            (∇ (penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior) S₀)
            S₀ ∧
          IsStrictLocalMinOn
            (penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior)
            (feasibleSet (Fin 3) (Fin 3)) S₀ := by
  have hW : benchmarkWeights.IsSymm := by
    rw [benchmarkWeights_def]; exact isSymm_gaussianWeightMatrix benchmarkFeatures 1
  have hW_pos : ∀ i j, 0 < benchmarkWeights i j := fun i j ↦ by
    rw [benchmarkWeights_def]; exact gaussianWeightMatrix_pos benchmarkFeatures 1 i j
  have hW_nn : ∀ i j, 0 ≤ benchmarkWeights i j := fun i j ↦ (hW_pos i j).le
  have hd : ∀ i, 0 < vertexDegree benchmarkWeights i := fun i ↦ by
    rw [benchmarkWeights_def, vertexDegree_apply]
    exact sum_gaussianWeightMatrix_pos benchmarkFeatures 1 i
  have hω : ∀ i, 0 ≤ benchmarkFidelityWeights i := fun i ↦ by fin_cases i <;> simp
  have hPrior : benchmarkPrior ∈ feasibleSet (Fin 3) (Fin 3) := by
    rw [mem_feasibleSet_iff]; intro i; fin_cases i
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [benchmarkPrior_apply], by simp⟩
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [benchmarkPrior_apply], by simp⟩
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [benchmarkPrior_apply], ?_⟩
      norm_num [Fin.sum_univ_three]
  have hPrior_not_bin : benchmarkPrior ∉ binaryFeasibleSet (Fin 3) (Fin 3) := fun hbin ↦ by
    have h20 : benchmarkPrior 2 0 = 1 / 3 := by simp
    rcases (mem_binaryFeasibleSet.mp hbin).2 2 0 with h0 | h1 <;> linarith
  have hdenom_pos : 0 < laplacianInfNorm benchmarkWeights + omegaMax benchmarkFidelityWeights :=
    laplacianInfNorm_add_omegaMax_pos_of_pos_omega ⟨0, by simp⟩
  have hthresh_pos :
      0 < gfwPenaltyThreshold benchmarkWeights (Fin 3) benchmarkFidelityWeights := by
    rw [gfwPenaltyThreshold_def]; positivity
  let hPSD := posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nn hd hω
  have hlam_pos : 0 < hPSD.isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_pos_iff hPSD]; intro hzero
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hzero
    simp only [Matrix.add_apply, Matrix.zero_apply, fidelityMatrix_apply_self,
      benchmarkFidelityWeights_zero] at h00
    rw [symNormLaplacian_apply_self (hd 0)] at h00
    have hw00 : benchmarkWeights 0 0 = 1 := by
      rw [benchmarkWeights_def]; exact gaussianWeightMatrix_apply_self benchmarkFeatures 1 0
    have hle : benchmarkWeights 0 0 ≤ vertexDegree benchmarkWeights 0 := by
      rw [vertexDegree_apply]
      exact Finset.single_le_sum (fun j _ ↦ hW_nn 0 j) (Finset.mem_univ 0)
    linarith [(div_le_one (hd 0)).mpr hle]
  let lamMax := hPSD.isHermitian.maxEigenvalue
  let εBar : ℝ := 1 / lamMax
  have hεBar_pos : 0 < εBar := div_pos zero_lt_one hlam_pos
  have hεBar_div : εBar < 2 / lamMax := div_lt_div_of_pos_right one_lt_two hlam_pos
  have hεBar_lt : εBar * lamMax < 2 := (lt_div_iff₀ hlam_pos).mp hεBar_div
  let m := min εBar (gfwPenaltyThreshold benchmarkWeights (Fin 3) benchmarkFidelityWeights)
  have hm_pos : 0 < m := lt_min hεBar_pos hthresh_pos
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_lt : ε < m := half_lt_self hm_pos
  obtain ⟨S₀, hS₀⟩ := glmoSet_nonempty hPrior
    (∇ (penalizedEnergy benchmarkWeights ε benchmarkFidelityWeights benchmarkPrior)
      benchmarkPrior)
  have hosfw := osfw_stationary_in_one_step_of_lt_min_div hW hW_nn hd hω hlam_pos hdenom_pos
    hPrior hPrior hε_pos hε_lt hεBar_div hS₀
  have hS₀_ne : S₀ ≠ benchmarkPrior := fun heq ↦ hPrior_not_bin (heq ▸ hosfw.2.1)
  have hdesc := hosfw.1.strict_descent_of_ne hW hW_nn hd hω hε_pos
    ((lt_min_iff.mp hε_lt).1).le hεBar_lt hS₀_ne
  exact ⟨by simp, by decide, benchmarkFeatures_injective, hW, hW_pos, hW_nn, hd, hω,
    ⟨0, by simp⟩, ⟨2, by simp⟩, hPrior, hPrior_not_bin, hdenom_pos, hthresh_pos,
    hW, hW_nn, hd, hω, εBar, ε, hlam_pos, hεBar_div, hεBar_lt, hm_pos, hε_pos, hε_lt,
    S₀, hosfw.1, hS₀_ne, hosfw.2.1, hdesc.1, hosfw.2.2.2.2.2.2.1, hosfw.2.2.2.2.2.2.2.1⟩
end Benchmark

end Papers.arxiv_2508_09738
