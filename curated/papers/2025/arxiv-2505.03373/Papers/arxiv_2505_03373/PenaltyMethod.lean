module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Hu, Xiaoming Yuan, "SPAP: Structured
   Pruning via Alternating Optimization and Penalty Methods", arXiv:2505.03373 (v1),
   https://arxiv.org/abs/2505.03373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03373.Relaxation

/-!
# Quadratic Penalty Formulation and Asymptotic Exactness (SPAP Section 3.2)

This module formalizes Section 3.2 (`\label{sec:penalty}`, Algorithm 1 `\label{alg:penalty}`) and
Appendix B of Hanyu Hu and Xiaoming Yuan, *"SPAP: Structured Pruning via
Alternating Optimization and Penalty Methods"* (`arXiv:2505.03373v1`).

## Main declarations

- **Penalized objective, trace derivation, and `W`-subproblem**:
  `Papers.arxiv_2505_03373.penaltyObj`, `Papers.arxiv_2505_03373.penaltyGradW`,
  `Papers.arxiv_2505_03373.penaltyWOpt`, `Papers.arxiv_2505_03373.penaltyWPinv`,
  `Papers.arxiv_2505_03373.penaltyWStab`,
  `Papers.arxiv_2505_03373.penaltyTerm_eq_trace`,
  `Papers.arxiv_2505_03373.penaltyObj_eq_trace`,
  `Papers.arxiv_2505_03373.hasFDerivAt_penaltyObj_W`,
  `Papers.arxiv_2505_03373.penaltyGradW_eq_zero_iff`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyWOpt`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyWPinv`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyWStab`.
- **`s`-subproblem, Wanda composite score, soft update, and Algorithm 1**:
  `Papers.arxiv_2505_03373.wandaScore`, `Papers.arxiv_2505_03373.spapCompositeScore`,
  `Papers.arxiv_2505_03373.IsSmallestSubset`,
  `Papers.arxiv_2505_03373.exists_isSmallestSubset`,
  `Papers.arxiv_2505_03373.isMinOn_linear_cappedSimplex`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyObj_s_iff`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyObj_s`,
  `Papers.arxiv_2505_03373.softUpdateMask`,
  `Papers.arxiv_2505_03373.isRelaxedMask_softUpdateMask`,
  `Papers.arxiv_2505_03373.penaltyIterS`, `Papers.arxiv_2505_03373.penaltyIterW`,
  `Papers.arxiv_2505_03373.penaltyIterRho`,
  `Papers.arxiv_2505_03373.isRelaxedMask_penaltyIterS`,
  `Papers.arxiv_2505_03373.penaltyIterW_isMinOn`,
  `Papers.arxiv_2505_03373.penaltyIterW_eq_penaltyWStab`,
  `Papers.arxiv_2505_03373.penaltyAlgFinalSubset`,
  `Papers.arxiv_2505_03373.penaltyAlgFinalMask`,
  `Papers.arxiv_2505_03373.penaltyAlgFinalWeight`,
  `Papers.arxiv_2505_03373.penaltyAlgOutput`,
  `Papers.arxiv_2505_03373.isPruneFeasible_penaltyAlgFinal`,
  `Papers.arxiv_2505_03373.isMinOn_penaltyAlgFinalWeight`,
  `Papers.arxiv_2505_03373.penaltyAlgOutput_mul_eq`.

## Source correspondence

From `SPAP.tex` (`arXiv:2505.03373v1`):
- Section 3.2 `\eqref{eq:structured-penalty}`: `penaltyObj`.
- Appendix B `\label{W-derivation}`, `\eqref{equ:W-update}`, & diagonal perturbation `δ I`:
  `penaltyTerm_eq_trace`, `penaltyObj_eq_trace`, `penaltyGradW`, `hasFDerivAt_penaltyObj_W`,
  `penaltyGradW_eq_zero_iff`, `penaltyWOpt`, `penaltyWPinv`, `penaltyWStab`,
  `isMinOn_penaltyWOpt`, `isMinOn_penaltyWPinv`, `isMinOn_penaltyWStab`.
- Section 3.2 `\eqref{equ:s-update}`, `\eqref{eq:s-subproblem}`, & Eqs (7)–(8):
  `isMinOn_penaltyObj_s_iff`, `wandaScore`, `spapCompositeScore`, `IsSmallestSubset`,
  `exists_isSmallestSubset`, `isMinOn_linear_cappedSimplex`, `isMinOn_penaltyObj_s`,
  `softUpdateMask`, `isRelaxedMask_softUpdateMask`.
- Algorithm 1: `penaltyIterS`, `penaltyIterW`, `penaltyIterRho`,
  `isRelaxedMask_penaltyIterS`, `penaltyIterW_isMinOn`, `penaltyIterW_eq_penaltyWStab`,
  `penaltyAlgFinalSubset`, `penaltyAlgFinalMask`, `penaltyAlgFinalWeight`,
  `penaltyAlgOutput`, `isPruneFeasible_penaltyAlgFinal`, `isMinOn_penaltyAlgFinalWeight`,
  `penaltyAlgOutput_mul_eq`.

## Formalization Notes

1. **`SPAP.tex` lines 330–334 (Algorithm 1 inner loop)**: The pseudocode loops over index `l`
   while testing `score(s_j^{(k)}) ≤ Top_{n-λ}(score(s_j^{(k-1)}))`, which uses out-of-scope
   index `j`, references iteration `k - 1` (undefined at `k = 0`), and tests against the
   `(n - λ)`-th largest value `Top_{n-λ}` rather than selecting the `λ` smallest scores of
   iteration `k`. `penaltyIterS` repairs this by selecting a `λ`-element subset of smallest
   step-`k` scores (`PenaltyConvergence.lean` records the concrete witness
   `penaltyAlg1_top_complement_bug_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2505_03373

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open PaperLib

section PenaltyObjAndWSubproblem

/-- Quadratic penalty objective `\eqref{eq:structured-penalty}`:
`P_ρ(W, s) = (1/2) * ‖W * X - Y‖_F^2 + (ρ / 2) * ∑ i, s i * ‖W[:, i]‖₂²`. -/
noncomputable def penaltyObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) : ℝ :=
  pruneObj X Y W + (ρ / 2 : ℝ) * ∑ i : n, s i * Optimization.matrixColNormSq W i

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyObj`. -/
theorem penaltyObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    penaltyObj X Y ρ W s =
      pruneObj X Y W + (ρ / 2 : ℝ) * ∑ i : n, s i * Optimization.matrixColNormSq W i := rfl

/-- Exact identification of `penaltyObj X Y ρ W s` with `Optimization.weightedRidgeObj`
at column regularization weights `d i = ρ * s i`. -/
theorem penaltyObj_eq_weightedRidgeObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    penaltyObj X Y ρ W s = Optimization.weightedRidgeObj X Y (fun i ↦ ρ * s i) W := by
  rw [penaltyObj_def, pruneObj_def, Optimization.weightedRidgeObj_def]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity of `penaltyObj` when `0 ≤ ρ` and `∀ i, 0 ≤ s i`. -/
theorem penaltyObj_nonneg {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (W : Matrix m n ℝ) {s : n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ penaltyObj X Y ρ W s := by
  rw [penaltyObj_def]
  exact add_nonneg (pruneObj_nonneg X Y W)
    (mul_nonneg (by positivity)
      (Optimization.sum_mul_matrixColNormSq_nonneg W hs))

/-- On any pair `(W, s)` satisfying `W * Matrix.diagonal s = 0`, the penalty term vanishes and
`penaltyObj X Y ρ W s = pruneObj X Y W`. -/
theorem penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    {W : Matrix m n ℝ} {s : n → ℝ} (hW : W * Matrix.diagonal s = 0) :
    penaltyObj X Y ρ W s = pruneObj X Y W := by
  rw [penaltyObj_def]
  have hsum : (∑ i : n, s i * Optimization.matrixColNormSq W i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hsi : s i = 0
    · rw [hsi, zero_mul]
    · have hcol : Optimization.matrixColNormSq W i = 0 :=
        (Optimization.matrixColNormSq_eq_zero_iff W i).mpr
          ((mul_diagonal_eq_zero_iff W s).mp hW i hsi)
      rw [hcol, mul_zero]
  rw [hsum, mul_zero, add_zero]

/-- **Trace derivation of the penalty term** (Appendix B `\label{W-derivation}`):
`(ρ / 2) * ∑ i, s i * ‖W[:, i]‖₂² = (ρ / 2) * tr(Wᵀ W diag(s))`. -/
theorem penaltyTerm_eq_trace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ρ : ℝ) (W : Matrix m n ℝ) (s : n → ℝ) :
    (ρ / 2 : ℝ) * ∑ i : n, s i * Optimization.matrixColNormSq W i =
      (ρ / 2 : ℝ) * Matrix.trace (Wᵀ * W * Matrix.diagonal s) := by
  rw [Optimization.sum_mul_matrixColNormSq_eq_trace]

/-- **Trace representation of the penalized objective** (Appendix B Eq. (15)):
`P_ρ(W, s) = (1 / 2) * ‖W * X - Y‖_F^2 + (ρ / 2) * tr(Wᵀ W diag(s))`. -/
theorem penaltyObj_eq_trace {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    penaltyObj X Y ρ W s =
      (1 / 2 : ℝ) * ‖W * X - Y‖ ^ 2 +
        (ρ / 2 : ℝ) * Matrix.trace (Wᵀ * W * Matrix.diagonal s) := by
  rw [penaltyObj_def, pruneObj_def, penaltyTerm_eq_trace]

/-- Partial Frobenius gradient of `penaltyObj` with respect to `W`
(Appendix B `\label{W-derivation}`): `∇_W P_ρ(W, s) = (W * X - Y) * Xᵀ + W * diag(ρ * s)`. -/
def penaltyGradW {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) : Matrix m n ℝ :=
  Optimization.weightedRidgeGrad X Y (fun i ↦ ρ * s i) W

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyGradW`. -/
theorem penaltyGradW_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    penaltyGradW X Y ρ W s =
      (W * X - Y) * Xᵀ + W * Matrix.diagonal (fun i ↦ ρ * s i) :=
  Optimization.weightedRidgeGrad_def X Y (fun i ↦ ρ * s i) W

/-- Exact Fr\'echet derivative of `W' ↦ penaltyObj X Y ρ W' s` at `W`. -/
theorem hasFDerivAt_penaltyObj_W {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    HasFDerivAt (fun W' : Matrix m n ℝ ↦ penaltyObj X Y ρ W' s)
      (Optimization.frobeniusDualCLM (penaltyGradW X Y ρ W s)) W := by
  have hfun : (fun W' : Matrix m n ℝ ↦ penaltyObj X Y ρ W' s) =
      Optimization.weightedRidgeObj X Y (fun i ↦ ρ * s i) := by
    ext W'
    exact penaltyObj_eq_weightedRidgeObj X Y ρ W' s
  rw [hfun]
  exact Optimization.hasFDerivAt_weightedRidgeObj X Y (fun i ↦ ρ * s i) W

/-- Closed-form `W`-subproblem update `\eqref{equ:W-update}`:
`W_opt = Y * Xᵀ * (X * Xᵀ + diag(ρ * s))⁻¹`. -/
noncomputable def penaltyWOpt {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ) (s : n → ℝ) : Matrix m n ℝ :=
  Optimization.weightedRidgeSol X Y (fun i ↦ ρ * s i)

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyWOpt`. -/
theorem penaltyWOpt_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ) (s : n → ℝ) :
    penaltyWOpt X Y ρ s =
      Y * Xᵀ * (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i))⁻¹ := by
  rw [penaltyWOpt, Optimization.weightedRidgeSol_def, Optimization.weightedRidgeNormal_def]

/-- Moore--Penrose pseudoinverse `W`-subproblem update `W^+ = Y * Xᵀ * (X * Xᵀ + diag(ρ * s))⁺`,
well-defined even when the normal matrix `X * Xᵀ + diag(ρ * s)` is singular. -/
noncomputable def penaltyWPinv {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ) (s : n → ℝ) : Matrix m n ℝ :=
  Optimization.weightedRidgePinvSol X Y (fun i ↦ ρ * s i)

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyWPinv`. -/
theorem penaltyWPinv_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ) (s : n → ℝ) :
    penaltyWPinv X Y ρ s =
      Y * Xᵀ * (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i)).pinv := by
  rw [penaltyWPinv, Optimization.weightedRidgePinvSol_def, Optimization.weightedRidgeNormal_def]

/-- Global optimality of the closed-form `W`-update `penaltyWOpt` (`\eqref{equ:W-update}`) whenever
`0 ≤ ρ`, `∀ i, 0 ≤ s i`, and `X * Xᵀ + diag(ρ * s)` is invertible. -/
theorem isMinOn_penaltyWOpt {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hA : IsUnit (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i))) :
    IsMinOn (fun W : Matrix m n ℝ ↦ penaltyObj X Y ρ W s) Set.univ
      (penaltyWOpt X Y ρ s) := by
  intro W _
  change penaltyObj X Y ρ (penaltyWOpt X Y ρ s) s ≤ penaltyObj X Y ρ W s
  rw [penaltyObj_eq_weightedRidgeObj, penaltyObj_eq_weightedRidgeObj]
  rw [← Optimization.weightedRidgeNormal_def] at hA
  exact Optimization.weightedRidgeObj_ge_weightedRidgeSol
    (fun i ↦ mul_nonneg hρ (hs i)) hA Y W

/-- Unconditional global optimality of `penaltyWPinv` for the `W`-subproblem
`\eqref{equ:W-update}` whenever `0 ≤ ρ` and `∀ i, 0 ≤ s i`, without requiring invertibility. -/
theorem isMinOn_penaltyWPinv {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    IsMinOn (fun W : Matrix m n ℝ ↦ penaltyObj X Y ρ W s) Set.univ
      (penaltyWPinv X Y ρ s) := by
  intro W _
  change penaltyObj X Y ρ (penaltyWPinv X Y ρ s) s ≤ penaltyObj X Y ρ W s
  rw [penaltyObj_eq_weightedRidgeObj, penaltyObj_eq_weightedRidgeObj]
  exact Optimization.weightedRidgeObj_ge_weightedRidgePinvSol
    (fun i ↦ mul_nonneg hρ (hs i)) Y W

/-- Any global minimizer `W` of `W' ↦ penaltyObj X Y ρ W' s` satisfies the first-order stationarity
equation `penaltyGradW X Y ρ W s = 0`. -/
theorem penaltyGradW_eq_zero_of_isMinOn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : n → ℝ} (hs : ∀ i, 0 ≤ s i) {W : Matrix m n ℝ}
    (hmin : IsMinOn (fun W' : Matrix m n ℝ ↦ penaltyObj X Y ρ W' s) Set.univ W) :
    penaltyGradW X Y ρ W s = 0 := by
  set d : n → ℝ := fun i ↦ ρ * s i
  set G : Matrix m n ℝ := Optimization.weightedRidgeGrad X Y d W
  change G = 0
  by_contra hG
  have hGnorm : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  set Q : ℝ := (1 / 2 : ℝ) * ‖G * X‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ j : n, d j * Optimization.matrixColNormSq G j
  have hQ : 0 ≤ Q := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Optimization.sum_mul_matrixColNormSq_nonneg G
      (fun i ↦ mul_nonneg hρ (hs i))))
  set t : ℝ := ‖G‖ ^ 2 / (2 * (Q + 1))
  have ht_pos : 0 < t := div_pos hGnorm (by linarith)
  have hle : penaltyObj X Y ρ W s ≤ penaltyObj X Y ρ (W + ((-t) • G)) s :=
    hmin (Set.mem_univ _)
  rw [penaltyObj_eq_weightedRidgeObj, penaltyObj_eq_weightedRidgeObj, ← sub_nonneg] at hle
  have hadd := Optimization.weightedRidgeObj_add_eq X Y d W ((-t) • G)
  have hinner : ⟪G, (-t) • G⟫_ℝ = -t * ‖G‖ ^ 2 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul,
      Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Optimization.matrixColNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hquad : (1 / 2 : ℝ) * ‖((-t) • G) * X‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ j : n, d j * Optimization.matrixColNormSq ((-t) • G) j =
      t ^ 2 * Q := by
    have hmul : ((-t) • G) * X = (-t) • (G * X) := Matrix.smul_mul (-t) G X
    have hnorm_mul : ‖((-t) • G) * X‖ ^ 2 = t ^ 2 * ‖G * X‖ ^ 2 := by
      rw [hmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hcol : ∀ j : n, Optimization.matrixColNormSq ((-t) • G) j =
        t ^ 2 * Optimization.matrixColNormSq G j := by
      intro j
      simp only [Optimization.matrixColNormSq_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_t : (∑ j : n, d j * Optimization.matrixColNormSq ((-t) • G) j) =
        t ^ 2 * ∑ j : n, d j * Optimization.matrixColNormSq G j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcol j]
      ring
    rw [hnorm_mul, hsum_t]
    dsimp only [Q]
    ring
  rw [add_assoc, hinner, hquad] at hadd
  have hneg : -t * ‖G‖ ^ 2 + t ^ 2 * Q < 0 := by
    have ht_lt : t * Q < (1 / 2 : ℝ) * ‖G‖ ^ 2 := by
      have h1 : t * (2 * (Q + 1)) = ‖G‖ ^ 2 := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have hsq : t ^ 2 * Q = t * (t * Q) := by ring
    nlinarith
  linarith

/-- First-order stationarity `penaltyGradW X Y ρ W s = 0` holds if and only if `W` solves the
regularized normal equation `W * (X * Xᵀ + diag(ρ * s)) = Y * Xᵀ`
(Appendix B `\label{W-derivation}`). -/
theorem penaltyGradW_eq_zero_iff {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    penaltyGradW X Y ρ W s = 0 ↔
      W * (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i)) = Y * Xᵀ := by
  rw [penaltyGradW_def, ← Optimization.weightedRidgeGrad_def,
    Optimization.weightedRidgeGrad_eq_zero_iff, Optimization.weightedRidgeNormal_def]

/-- Tikhonov-stabilized `W`-subproblem update (`SPAP.tex` line 299):
`W_stab = Y * Xᵀ * (X * Xᵀ + diag(ρ * s) + δ • 1)⁻¹` for `δ > 0`. -/
noncomputable def penaltyWStab {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ δ : ℝ) (s : n → ℝ) : Matrix m n ℝ :=
  Optimization.weightedRidgeSol X Y (fun i ↦ ρ * s i + δ)

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyWStab`. -/
theorem penaltyWStab_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ δ : ℝ) (s : n → ℝ) :
    penaltyWStab X Y ρ δ s =
      Y * Xᵀ * (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i + δ))⁻¹ := by
  rw [penaltyWStab, Optimization.weightedRidgeSol_def, Optimization.weightedRidgeNormal_def]

/-- **Unconditional strict positivity, global optimality, and uniqueness under diagonal
perturbation `δ • I`** (`SPAP.tex` line 299): whenever `0 ≤ ρ`, `∀ i, 0 ≤ s i`, and `0 < δ`,
even if `X * Xᵀ + diag(ρ * s)` is singular, the perturbed normal matrix
`X * Xᵀ + diag(ρ * s) + δ • 1` is strictly positive definite and invertible, and `penaltyWStab` is
the unique global minimizer of `W ↦ penaltyObj X Y ρ W s + (δ / 2) * ‖W‖_F^2`. -/
theorem isMinOn_penaltyWStab {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    {s : n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i) + δ • (1 : Matrix n n ℝ)).PosDef ∧
      IsUnit (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i) + δ • (1 : Matrix n n ℝ)) ∧
      IsMinOn (fun W : Matrix m n ℝ ↦ penaltyObj X Y ρ W s + (δ / 2 : ℝ) * ‖W‖ ^ 2)
        Set.univ (penaltyWStab X Y ρ δ s) ∧
      ∀ W : Matrix m n ℝ,
        penaltyObj X Y ρ W s + (δ / 2 : ℝ) * ‖W‖ ^ 2 =
          penaltyObj X Y ρ (penaltyWStab X Y ρ δ s) s +
            (δ / 2 : ℝ) * ‖penaltyWStab X Y ρ δ s‖ ^ 2 →
        W = penaltyWStab X Y ρ δ s := by
  have hPD : (X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i) + δ • (1 : Matrix n n ℝ)).PosDef := by
    have h1 := Optimization.posDef_weightedRidgeNormal_add_smul_one X
      (fun i ↦ mul_nonneg hρ (hs i)) hδ
    rwa [Optimization.weightedRidgeNormal_def] at h1
  have hshift : Optimization.weightedRidgeNormal X (fun i ↦ ρ * s i + δ) =
      X * Xᵀ + Matrix.diagonal (fun i ↦ ρ * s i) + δ • (1 : Matrix n n ℝ) := by
    rw [Optimization.weightedRidgeNormal_def]
    ext i j
    by_cases hij : i = j
    · simp [hij]
      ring
    · simp [hij]
  have hPD' : (Optimization.weightedRidgeNormal X (fun i ↦ ρ * s i + δ)).PosDef := by
    rw [hshift]
    exact hPD
  have hobj : ∀ W : Matrix m n ℝ,
      penaltyObj X Y ρ W s + (δ / 2 : ℝ) * ‖W‖ ^ 2 =
        Optimization.weightedRidgeObj X Y (fun i ↦ ρ * s i + δ) W := by
    intro W
    rw [penaltyObj_def, pruneObj_def, Optimization.weightedRidgeObj_def,
      Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq W, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨hPD, hPD.isUnit, ?_, ?_⟩
  · intro W _
    change penaltyObj X Y ρ (penaltyWStab X Y ρ δ s) s +
        (δ / 2 : ℝ) * ‖penaltyWStab X Y ρ δ s‖ ^ 2 ≤
      penaltyObj X Y ρ W s + (δ / 2 : ℝ) * ‖W‖ ^ 2
    rw [hobj, hobj]
    exact Optimization.weightedRidgeObj_ge_weightedRidgeSol
      (fun i ↦ add_nonneg (mul_nonneg hρ (hs i)) hδ.le) hPD'.isUnit Y W
  · intro W hW
    rw [hobj, hobj] at hW
    exact Optimization.eq_weightedRidgeSol_of_weightedRidgeObj_eq hPD' Y hW

end PenaltyObjAndWSubproblem

section SSubproblemAndAlgorithm1

/-- Columnwise Wanda importance score `‖W[:, j]‖₁ * ‖X[j, :]‖₂` for channel `j`
(`SPAP.tex` Eq. (7)). -/
noncomputable def wandaScore {m n p : Type*} [Fintype m] [Fintype p]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (j : n) : ℝ :=
  (∑ i : m, |W i j|) * Real.sqrt (Optimization.matrixColNormSq Xᵀ j)

/-- Unfolded definition of `Papers.arxiv_2505_03373.wandaScore`. -/
theorem wandaScore_def {m n p : Type*} [Fintype m] [Fintype p]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (j : n) :
    wandaScore W X j =
      (∑ i : m, |W i j|) * Real.sqrt (Optimization.matrixColNormSq Xᵀ j) := rfl

/-- Composite SPAP column score
`score(s_j) = t * ‖W[:, j]‖₂² + (1 - t) * ‖W[:, j]‖₁ * ‖X[j, :]‖₂` (`SPAP.tex` Eq. (7)). -/
noncomputable def spapCompositeScore {m n p : Type*} [Fintype m] [Fintype p]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (t : ℝ) (j : n) : ℝ :=
  t * Optimization.matrixColNormSq W j + (1 - t) * wandaScore W X j

/-- Unfolded definition of `Papers.arxiv_2505_03373.spapCompositeScore`. -/
theorem spapCompositeScore_def {m n p : Type*} [Fintype m] [Fintype p]
    (W : Matrix m n ℝ) (X : Matrix n p ℝ) (t : ℝ) (j : n) :
    spapCompositeScore W X t j =
      t * Optimization.matrixColNormSq W j + (1 - t) * wandaScore W X j := rfl

/-- Predicate specifying that `J : Finset n` is a `lam`-element selection of smallest entries
of `c : n → ℝ`. -/
def IsSmallestSubset {n : Type*} (c : n → ℝ) (lam : ℕ) (J : Finset n) : Prop :=
  J.card = lam ∧ ∀ i ∈ J, ∀ j ∉ J, c i ≤ c j

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsSmallestSubset`. -/
theorem isSmallestSubset_iff {n : Type*} (c : n → ℝ) (lam : ℕ) (J : Finset n) :
    IsSmallestSubset c lam J ↔ J.card = lam ∧ ∀ i ∈ J, ∀ j ∉ J, c i ≤ c j := Iff.rfl

/-- Existence of a `lam`-element selection of smallest entries of `c : n → ℝ` for any
`lam ≤ Fintype.card n`. -/
theorem exists_isSmallestSubset {n : Type*} [Fintype n]
    (c : n → ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n) :
    ∃ J : Finset n, IsSmallestSubset c lam J := by
  classical
  induction lam with
  | zero =>
    exact ⟨∅, Finset.card_empty, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  | succ k ih =>
    obtain ⟨J, hJcard, hJmin⟩ := ih (Nat.le_of_succ_le hlam)
    have hcomp_ne : (Finset.univ \ J).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ J),
        Finset.card_univ, hJcard]
      omega
    obtain ⟨j₀, hj₀mem, hj₀min⟩ := Finset.exists_min_image (Finset.univ \ J) c hcomp_ne
    have hj₀notJ : j₀ ∉ J := (Finset.mem_sdiff.mp hj₀mem).2
    refine ⟨insert j₀ J, Finset.card_insert_of_notMem hj₀notJ |>.trans (by rw [hJcard]), ?_⟩
    intro i hi m hm
    have hm_sdiff : m ∈ Finset.univ \ J :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hmJ ↦ hm (Finset.mem_insert_of_mem hmJ)⟩
    have hj₀m : c j₀ ≤ c m := hj₀min m hm_sdiff
    rcases Finset.mem_insert.mp hi with rfl | hiJ
    · exact hj₀m
    · exact le_trans (hJmin i hiJ j₀ hj₀notJ) hj₀m

/-- Existence of a `lam`-element selection of largest entries of `c : n → ℝ` for any
`lam ≤ Fintype.card n`. -/
theorem exists_isLargestSubset {n : Type*} [Fintype n]
    (c : n → ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n) :
    ∃ J : Finset n, J.card = lam ∧ ∀ i ∈ J, ∀ j ∉ J, c j ≤ c i := by
  obtain ⟨J, hcard, hmin⟩ := exists_isSmallestSubset (fun i ↦ -c i) hlam
  exact ⟨J, hcard, fun i hi j hj ↦ neg_le_neg_iff.mp (hmin i hi j hj)⟩

/-- **Global optimality of smallest-`lam` selection over the capped simplex**
(`\eqref{eq:s-subproblem}`): for any cost vector `c : n → ℝ` and any `J` with
`IsSmallestSubset c lam J`, `maskOfSubset J` globally minimizes `s ↦ ∑ i, s i * c i` over
`{s | IsRelaxedMask s lam}`. -/
theorem isMinOn_linear_cappedSimplex {n : Type*} [Fintype n]
    (c : n → ℝ) {lam : ℕ} {J : Finset n} (hJ : IsSmallestSubset c lam J) :
    IsMinOn (fun s : n → ℝ ↦ ∑ i : n, s i * c i)
      {s : n → ℝ | IsRelaxedMask s lam} (maskOfSubset J) := by
  classical
  intro s hs
  change (∑ i : n, maskOfSubset J i * c i) ≤ ∑ i : n, s i * c i
  rw [sum_maskOfSubset_mul]
  by_cases hJne : J.Nonempty
  · set θ : ℝ := J.sup' hJne c
    have hleθ : ∀ i ∈ J, c i ≤ θ := fun i hi ↦ Finset.le_sup' c hi
    have hθle : ∀ j ∉ J, θ ≤ c j := by
      intro j hj
      exact Finset.sup'_le hJne c fun i hi ↦ hJ.2 i hi j hj
    have hpart1 : (∑ i ∈ J, c i) - ∑ i ∈ J, s i * c i ≤
        ((lam : ℝ) - ∑ i ∈ J, s i) * θ := by
      have hdiff : (∑ i ∈ J, c i) - ∑ i ∈ J, s i * c i =
          ∑ i ∈ J, (1 - s i) * c i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsumθ : ∑ i ∈ J, (1 - s i) * θ = ((lam : ℝ) - ∑ i ∈ J, s i) * θ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hJ.1]
      rw [hdiff, ← hsumθ]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left (hleθ i hi) (sub_nonneg.mpr (hs.1 i).2)
    have hpart2 : (∑ j ∈ Finset.univ \ J, s j) * θ ≤
        ∑ j ∈ Finset.univ \ J, s j * c j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjnotJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
      exact mul_le_mul_of_nonneg_left (hθle j hjnotJ) (hs.1 j).1
    have hsplit : (∑ i : n, s i) = (∑ i ∈ J, s i) + ∑ j ∈ Finset.univ \ J, s j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    have hsplitc : (∑ i : n, s i * c i) =
        (∑ i ∈ J, s i * c i) + ∑ j ∈ Finset.univ \ J, s j * c j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    have hbal : (lam : ℝ) - ∑ i ∈ J, s i = ∑ j ∈ Finset.univ \ J, s j := by
      linarith [hs.2]
    rw [hbal] at hpart1
    rw [hsplitc]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    have hzero : ∀ i : n, s i = 0 := by
      intro i
      have hlam0 : (lam : ℝ) = 0 := by simp [← hJ.1, hJne]
      have hsum0 : (∑ k : n, s k) = 0 := hs.2.trans hlam0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ (hs.1 k).1)).mp hsum0 i
        (Finset.mem_univ i)
    simp [hJne, hzero]

/-- Equivalence between the full penalized `s`-update `\eqref{equ:s-update}` and the reduced
linear `s`-subproblem `\eqref{eq:s-subproblem}` (`SPAP.tex` line 274). -/
theorem isMinOn_penaltyObj_s_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (ρ : ℝ) (W : Matrix m n ℝ)
    (lam : ℕ) (s : n → ℝ) :
    IsMinOn (fun s' : n → ℝ ↦ penaltyObj X Y ρ W s')
        {s' : n → ℝ | IsRelaxedMask s' lam} s ↔
      IsMinOn (fun s' : n → ℝ ↦ (ρ / 2 : ℝ) * ∑ i : n, s' i * Optimization.matrixColNormSq W i)
        {s' : n → ℝ | IsRelaxedMask s' lam} s := by
  simp only [IsMinOn, penaltyObj_def]
  refine forall₂_congr fun s' _ ↦ ?_
  exact add_le_add_iff_left _

/-- **Global optimality of `maskOfSubset J` for the `s`-subproblem `\eqref{eq:s-subproblem}`**
for fixed `W` and `0 ≤ ρ` whenever `IsSmallestSubset (Optimization.matrixColNormSq W) lam J`. -/
theorem isMinOn_penaltyObj_s {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (W : Matrix m n ℝ) {lam : ℕ} {J : Finset n}
    (hJ : IsSmallestSubset (Optimization.matrixColNormSq W) lam J) :
    IsMinOn (fun s : n → ℝ ↦ penaltyObj X Y ρ W s)
      {s : n → ℝ | IsRelaxedMask s lam} (maskOfSubset J) := by
  intro s hs
  change penaltyObj X Y ρ W (maskOfSubset J) ≤ penaltyObj X Y ρ W s
  rw [penaltyObj_def, penaltyObj_def]
  have hlin := isMinOn_linear_cappedSimplex (Optimization.matrixColNormSq W) hJ hs
  change (∑ i : n, maskOfSubset J i * Optimization.matrixColNormSq W i) ≤
    ∑ i : n, s i * Optimization.matrixColNormSq W i at hlin
  nlinarith

/-- Convex combination soft update `s_{k+1} = α * s_k + (1 - α) * s_new` (`SPAP.tex` Eq. (8)). -/
def softUpdateMask {n : Type*} (α : ℝ) (s sNew : n → ℝ) (i : n) : ℝ :=
  α * s i + (1 - α) * sNew i

/-- Unfolded definition of `Papers.arxiv_2505_03373.softUpdateMask`. -/
theorem softUpdateMask_def {n : Type*} (α : ℝ) (s sNew : n → ℝ) (i : n) :
    softUpdateMask α s sNew i = α * s i + (1 - α) * sNew i := rfl

/-- Simplex and box invariance of `softUpdateMask`: whenever `s` and `sNew` satisfy
`IsRelaxedMask _ lam` and `α ∈ [0, 1]`, `softUpdateMask α s sNew` also satisfies
`IsRelaxedMask _ lam`. -/
theorem isRelaxedMask_softUpdateMask {n : Type*} [Fintype n] {lam : ℕ}
    {s sNew : n → ℝ} (hs : IsRelaxedMask s lam) (hsNew : IsRelaxedMask sNew lam)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsRelaxedMask (softUpdateMask α s sNew) lam := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 : 0 ≤ α * s i := mul_nonneg hα.1 (hs.1 i).1
    have h2 : 0 ≤ (1 - α) * sNew i := mul_nonneg (sub_nonneg.mpr hα.2) (hsNew.1 i).1
    dsimp only [softUpdateMask]
    linarith
  · have h1 : α * s i ≤ α * 1 := mul_le_mul_of_nonneg_left (hs.1 i).2 hα.1
    have h2 : (1 - α) * sNew i ≤ (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left (hsNew.1 i).2 (sub_nonneg.mpr hα.2)
    dsimp only [softUpdateMask]
    linarith
  · simp only [softUpdateMask, Finset.sum_add_distrib, ← Finset.mul_sum, hs.2, hsNew.2]
    ring

/-- Penalty parameter schedule `ρ^{(k)} = τ^k * ρ₀` in Algorithm 1. -/
def penaltyIterRho (ρ₀ τ : ℝ) (k : ℕ) : ℝ :=
  τ ^ k * ρ₀

/-- Unfolded definition of `Papers.arxiv_2505_03373.penaltyIterRho`. -/
theorem penaltyIterRho_def (ρ₀ τ : ℝ) (k : ℕ) :
    penaltyIterRho ρ₀ τ k = τ ^ k * ρ₀ := rfl

/-- Positivity of the penalty parameter schedule `penaltyIterRho` when `0 < ρ₀` and `0 < τ`. -/
theorem penaltyIterRho_pos {ρ₀ τ : ℝ} (hρ : 0 < ρ₀) (hτ : 0 < τ) (k : ℕ) :
    0 < penaltyIterRho ρ₀ τ k :=
  mul_pos (pow_pos hτ k) hρ

/-- Coupled state `(W^{(k)}, s^{(k)})` of repaired Algorithm 1 at
iteration `k`. -/
noncomputable def penaltyIterPair {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) : ℕ → Matrix m n ℝ × (n → ℝ)
  | 0 => (W₀, s₀)
  | k + 1 =>
    let prev := penaltyIterPair X Y hlam t α ρ₀ τ δ W₀ s₀ k
    let Jk := Classical.choose (exists_isSmallestSubset (spapCompositeScore prev.1 X t) hlam)
    let sNext := softUpdateMask α prev.2 (maskOfSubset Jk)
    let WNext := Optimization.weightedRidgePinvSol X Y
      (fun i ↦ penaltyIterRho ρ₀ τ k * sNext i + δ)
    (WNext, sNext)

/-- Mask iterate `s^{(k)}` of repaired Algorithm 1. -/
noncomputable def penaltyIterS {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (penaltyIterPair X Y hlam t α ρ₀ τ δ W₀ s₀ k).2

/-- Weight iterate `W^{(k)}` of repaired Algorithm 1. -/
noncomputable def penaltyIterW {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (k : ℕ) : Matrix m n ℝ :=
  (penaltyIterPair X Y hlam t α ρ₀ τ δ W₀ s₀ k).1

/-- Feasibility invariance of Algorithm 1 mask iterates: if `IsRelaxedMask s₀ lam` and
`α ∈ [0, 1]`, then `IsRelaxedMask (penaltyIterS ... k) lam` for every `k : ℕ`. -/
theorem isRelaxedMask_penaltyIterS {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t : ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) {s₀ : n → ℝ} (hs₀ : IsRelaxedMask s₀ lam) :
    ∀ k : ℕ, IsRelaxedMask (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ k) lam
  | 0 => hs₀
  | k + 1 => by
    have ih := isRelaxedMask_penaltyIterS X Y hlam t hα ρ₀ τ δ W₀ hs₀ k
    have hJk := Classical.choose_spec
      (exists_isSmallestSubset
        (spapCompositeScore (penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ k) X t) hlam)
    exact isRelaxedMask_softUpdateMask ih (isRelaxedMask_maskOfSubset hJk.1) hα

/-- Subproblem global optimality of Algorithm 1 weight iterate `W^{(k+1)}` at every step `k`
(with `δ = 0` recovering exact `\eqref{equ:W-update}` optimality, and `δ > 0` recovering
Tikhonov-stabilized ridge optimality). -/
theorem penaltyIterW_isMinOn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t : ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {ρ₀ τ δ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (W₀ : Matrix m n ℝ) {s₀ : n → ℝ} (hs₀ : IsRelaxedMask s₀ lam) (k : ℕ) :
    IsMinOn
      (fun W : Matrix m n ℝ ↦
        penaltyObj X Y (penaltyIterRho ρ₀ τ k) W
          (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) +
        (δ / 2 : ℝ) * ‖W‖ ^ 2)
      Set.univ (penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) := by
  intro W _
  have hsNext := isRelaxedMask_penaltyIterS X Y hlam t hα ρ₀ τ δ W₀ hs₀ (k + 1)
  have hweight : ∀ i : n,
      0 ≤ penaltyIterRho ρ₀ τ k * penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) i + δ := by
    intro i
    exact add_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hτ k) hρ₀) (hsNext.1 i).1) hδ
  have hobj : ∀ W' : Matrix m n ℝ,
      penaltyObj X Y (penaltyIterRho ρ₀ τ k) W'
          (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) +
        (δ / 2 : ℝ) * ‖W'‖ ^ 2 =
      Optimization.weightedRidgeObj X Y
        (fun i ↦ penaltyIterRho ρ₀ τ k * penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) i + δ)
        W' := by
    intro W'
    rw [penaltyObj_def, pruneObj_def, Optimization.weightedRidgeObj_def,
      Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq W', Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change penaltyObj X Y (penaltyIterRho ρ₀ τ k)
      (penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1))
      (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) +
    (δ / 2 : ℝ) * ‖penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)‖ ^ 2 ≤
    penaltyObj X Y (penaltyIterRho ρ₀ τ k) W
      (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) +
    (δ / 2 : ℝ) * ‖W‖ ^ 2
  rw [hobj, hobj]
  exact Optimization.weightedRidgeObj_ge_weightedRidgePinvSol hweight Y W

/-- For `δ > 0`, `0 ≤ ρ₀`, `0 ≤ τ`, and `IsRelaxedMask s₀ lam`, the Algorithm 1 weight iterate
`penaltyIterW ... (k + 1)` coincides with the Tikhonov-stabilized closed-form estimator
`penaltyWStab X Y (penaltyIterRho ρ₀ τ k) δ (penaltyIterS ... (k + 1))`. -/
theorem penaltyIterW_eq_penaltyWStab {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t : ℝ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {ρ₀ τ δ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (W₀ : Matrix m n ℝ) {s₀ : n → ℝ} (hs₀ : IsRelaxedMask s₀ lam) (k : ℕ) :
    penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) =
      penaltyWStab X Y (penaltyIterRho ρ₀ τ k) δ
        (penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1)) := by
  have hsNext := isRelaxedMask_penaltyIterS X Y hlam t hα ρ₀ τ δ W₀ hs₀ (k + 1)
  have hunit : IsUnit
      (Optimization.weightedRidgeNormal X
        (fun i ↦ penaltyIterRho ρ₀ τ k *
          penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) i + δ)) := by
    have h1 := Optimization.isUnit_weightedRidgeNormal_add_smul_one X
      (fun i ↦ mul_nonneg (mul_nonneg (pow_nonneg hτ k) hρ₀) (hsNext.1 i).1) hδ
    have hshift : Optimization.weightedRidgeNormal X
          (fun i ↦ penaltyIterRho ρ₀ τ k *
            penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) i) +
          δ • (1 : Matrix n n ℝ) =
        Optimization.weightedRidgeNormal X
          (fun i ↦ penaltyIterRho ρ₀ τ k *
            penaltyIterS X Y hlam t α ρ₀ τ δ W₀ s₀ (k + 1) i + δ) := by
      rw [Optimization.weightedRidgeNormal_def, Optimization.weightedRidgeNormal_def,
        penaltyIterRho_def]
      ext i j
      by_cases hij : i = j
      · simp [hij]
        ring
      · simp [hij]
    rw [← penaltyIterRho_def ρ₀ τ k] at h1
    rwa [hshift] at h1
  exact Optimization.weightedRidgePinvSol_eq_weightedRidgeSol hunit Y

/-- Final hard-pruned index subset `J*` selected by Algorithm 1 (`SPAP.tex` line 339) as the
`lam`-element subset minimizing `spapCompositeScore (penaltyIterW ... K) X t`. -/
noncomputable def penaltyAlgFinalSubset {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) : Finset n :=
  Classical.choose
    (exists_isSmallestSubset (spapCompositeScore (penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ K) X t)
      hlam)

/-- Final binary pruning mask `s*` produced by Algorithm 1 (`SPAP.tex` line 339). -/
noncomputable def penaltyAlgFinalMask {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) : n → ℝ :=
  maskOfSubset (penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K)

/-- Final masked full-width weight matrix produced by Algorithm 1 (`SPAP.tex` line 340),
minimizing `pruneObj X Y W` subject to `W * Matrix.diagonal (penaltyAlgFinalMask ...) = 0`. -/
noncomputable def penaltyAlgFinalWeight {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) : Matrix m n ℝ :=
  pruneZeroColsMin X Y (penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K)

/-- Final column-compressed weight matrix `W* ∈ ℝ^{m × (n - λ)}` returned by Algorithm 1
(`SPAP.tex` lines 322, 340–341). -/
noncomputable def penaltyAlgOutput {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    Matrix m {i : n // i ∉ penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K} ℝ :=
  NeuralNetwork.gluPruneCols (penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K) Subtype.val

/-- The final hard-pruned subset `penaltyAlgFinalSubset` has cardinality `lam`. -/
theorem card_penaltyAlgFinalSubset {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    (penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K).card = lam :=
  (Classical.choose_spec
    (exists_isSmallestSubset
      (spapCompositeScore (penaltyIterW X Y hlam t α ρ₀ τ δ W₀ s₀ K) X t) hlam)).1

/-- The final mask `penaltyAlgFinalMask` is a valid binary mask (`IsBinaryMask _ lam`). -/
theorem isBinaryMask_penaltyAlgFinalMask {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    IsBinaryMask (penaltyAlgFinalMask X Y hlam t α ρ₀ τ δ W₀ s₀ K) lam :=
  isBinaryMask_maskOfSubset (card_penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K)

/-- Mixed-integer feasibility (`IsPruneFeasible`) of the final Algorithm 1 hard update
`(penaltyAlgFinalWeight, penaltyAlgFinalMask)` (`SPAP.tex` line 308). -/
theorem isPruneFeasible_penaltyAlgFinal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    IsPruneFeasible lam
      (penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K)
      (penaltyAlgFinalMask X Y hlam t α ρ₀ τ δ W₀ s₀ K) :=
  ⟨pruneZeroColsMin_mul_diagonal X Y _,
    isBinaryMask_penaltyAlgFinalMask X Y hlam t α ρ₀ τ δ W₀ s₀ K⟩

/-- Global optimality of `penaltyAlgFinalWeight` among all matrices `W` satisfying the final
pruning mask `W * Matrix.diagonal (penaltyAlgFinalMask ...) = 0`. -/
theorem isMinOn_penaltyAlgFinalWeight {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    IsMinOn (pruneObj X Y)
      {W : Matrix m n ℝ |
        W * Matrix.diagonal (penaltyAlgFinalMask X Y hlam t α ρ₀ τ δ W₀ s₀ K) = 0}
      (penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K) :=
  fun _ hW ↦ isMinOn_pruneZeroColsMin X Y _ hW

/-- Exact forward-pass agreement between the compressed `m × (n - λ)` Algorithm 1 output
`penaltyAlgOutput` and the full-width `m × n` masked matrix `penaltyAlgFinalWeight`. -/
theorem penaltyAlgOutput_mul_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) (Y : Matrix m p ℝ)
    {lam : ℕ} (hlam : lam ≤ Fintype.card n) (t α ρ₀ τ δ : ℝ)
    (W₀ : Matrix m n ℝ) (s₀ : n → ℝ) (K : ℕ) :
    penaltyAlgOutput X Y hlam t α ρ₀ τ δ W₀ s₀ K *
        NeuralNetwork.gluPruneRows X Subtype.val =
      penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K * X := by
  classical
  set J := penaltyAlgFinalSubset X Y hlam t α ρ₀ τ δ W₀ s₀ K
  have hdiag : penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K *
      Matrix.diagonal (maskOfSubset J) = 0 :=
    pruneZeroColsMin_mul_diagonal X Y J
  ext a b
  simp only [penaltyAlgOutput, NeuralNetwork.gluPruneCols_apply, NeuralNetwork.gluPruneRows_apply,
    Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : n ↦ i ∈ J)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : n ↦ i ∈ J),
      penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K a i * X i b) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiJ : i ∈ J := (Finset.mem_filter.mp hi).2
    have hWi : penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K a i = 0 :=
      (mul_diagonal_eq_zero_iff _ (maskOfSubset J)).mp hdiag i
        ((maskOfSubset_eq_one_iff J i).mpr hiJ ▸ one_ne_zero) a
    rw [hWi, zero_mul]
  rw [hzero, zero_add]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : n ↦ i ∉ J))
    (p := fun i : n ↦ i ∉ J) (fun x ↦ by simp)
    (fun i ↦ penaltyAlgFinalWeight X Y hlam t α ρ₀ τ δ W₀ s₀ K a i * X i b)).symm

end SSubproblemAndAlgorithm1

end Papers.arxiv_2505_03373
