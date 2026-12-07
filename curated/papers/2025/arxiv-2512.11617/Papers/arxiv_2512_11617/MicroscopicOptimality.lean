module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field

/-!
# Microscopic Truth-Teller Dynamics and Pontryagin Optimality

This module formalizes the Hegselmann–Krause truth-teller dynamics, the discrete Pontryagin
Hamiltonian and backward-Euler adjoint system, first-order optimality conditions and
large-regularisation limits across all five control formulations, and the state-dependent
simplified control law from Sections 2, 3.1–3.5, 4, and Appendix A.1 (Table 2) of
Glendinning, Gomes, and Wolfram (`arXiv:2512.11617v1`), under standard Lean axioms.

## Main declarations

- `hkVectorField_consensus_fixedPoint`, `sum_hkVectorField_eq_zero_of_symm`,
  `hkEulerStep_mem_opinionInterval`: consensus equilibrium, conservation under symmetric
  kernels, and interval invariance of forward-Euler steps (`eqn:HK-standard`).
- `discreteHamiltonian`, `backwardEulerAdjoint`, `adjointCouplingTerm`, `adjointODE_rhs`,
  `backwardEulerAdjoint_of_terminal_zero`, `hasDerivAt_discreteHamiltonian_state_update`,
  `adjointCouplingTerm_line135_counterexample`: discrete Pontryagin Hamiltonian, true costate
  equation `-∂_{x_i} H`, backward-Euler adjoint discretisation, and counterexample to the
  `∂_{x_j}` index typo in `eq:R` (`main.tex:135`, `eq:pin-basic`).
- `hasDerivAt_discreteHamiltonian_noReg`, `noReg_stationarity_iff`,
  `deriv_discreteHamiltonian_noReg_iff`, `noReg_stateDependent_targetLie`: unregularised
  first-order optimality and interval-projected target lie (`eq:noreg_optcontrol`, `eq:no-regyi`).
- `classic_stationarity_iff`, `deriv_discreteHamiltonian_classic_iff`,
  `classic_stateDependent_stationarity_iff`, `consistent_stationarity_iff`,
  `timeConsistent_stationarity_iff`, `varTimeConsistent_stationarity_iff`: optimality conditions
  and `ν → ∞` limits across all four regularised formulations (`eq:SR-control`, `eq:CP-control`,
  `eq:TC-euler`, `eq:control_likexi`, `eqn:simplified-binary-control`, Table 2).
- `microscopicOptimality_witness`: unconditional joint witness on `N = 3`, `P(x, y) = 1 - x^2`.

## Source correspondence

- `main.tex`, Sections 2–4 (`eqn:HK-standard`, `eq:xidyn`,
  `eq:R`, `eq:pin-basic`, `eq:noreg_optcontrol`, `eq:no-regyi`, `eq:SR-control`, `eq:CP-control`,
  `eq:TC-euler`, `eq:control_likexi`, `eqn:simplified-binary-control`) and Appendix A.1
  (`app:optimality-conditions`, Table 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_11617

open scoped BigOperators

/-! ### 1. Hegselmann–Krause Truth-Teller Dynamics -/

/-- Any uniform opinion profile `x_j = c` is a fixed point of the Hegselmann–Krause vector field
(`eqn:HK-standard`). -/
theorem hkVectorField_consensus_fixedPoint {N : ℕ} (P : ℝ → ℝ → ℝ) (x : Fin N → ℝ)
    (c : ℝ) (hx : ∀ j : Fin N, x j = c) (i : Fin N) :
    hkVectorField P x i = 0 := by
  rw [hkVectorField_def]
  simp [hx]

/-- When the interaction kernel `P` is symmetric (`P(a, b) = P(b, a)`), the sum of the
Hegselmann–Krause velocity components vanishes, conserving the mean opinion (`eqn:HK-standard`). -/
theorem sum_hkVectorField_eq_zero_of_symm {N : ℕ} (P : ℝ → ℝ → ℝ)
    (hPsymm : ∀ a b : ℝ, P a b = P b a) (x : Fin N → ℝ) :
    ∑ i : Fin N, hkVectorField P x i = 0 := by
  simp only [hkVectorField_def, ← Finset.mul_sum]
  suffices h : ∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) * (x j - x i) = 0 by
    rw [h, mul_zero]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) * (x j - x i) =
        ∑ i : Fin N, ∑ j : Fin N, P (x j) (x i) * (x i - x j) := by
    rw [Finset.sum_comm]
  have hneg :
      ∑ i : Fin N, ∑ j : Fin N, P (x j) (x i) * (x i - x j) =
        -(∑ i : Fin N, ∑ j : Fin N, P (x i) (x j) * (x j - x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hPsymm (x j) (x i)]
    ring
  linarith

/-- Under the CFL step-size bound `0 ≤ Δt ≤ 1`, nonnegative weights `P(x_i, x_j) ≥ 0`, and
row-sum bound `∑_j P(x_i, x_j) ≤ N`, a forward-Euler step of the Hegselmann–Krause dynamics
preserves `opinionInterval = [-1, 1]` (`eqn:HK-standard`). -/
theorem hkEulerStep_mem_opinionInterval {N : ℕ} (P : ℝ → ℝ → ℝ) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {x : Fin N → ℝ}
    (hx : ∀ j : Fin N, x j ∈ opinionInterval)
    (hP0 : ∀ i j : Fin N, 0 ≤ P (x i) (x j))
    (hPsum : ∀ i : Fin N, ∑ j : Fin N, P (x i) (x j) ≤ (N : ℝ)) (i : Fin N) :
    x i + dt * hkVectorField P x i ∈ opinionInterval := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [hkVectorField_def, hx i]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  set w : Fin N → ℝ := fun j ↦ (dt / (N : ℝ)) * P (x i) (x j)
  have hw0 : ∀ j : Fin N, 0 ≤ w j := fun j ↦
    mul_nonneg (div_nonneg hdt0 hN.le) (hP0 i j)
  have hwsum : ∑ j : Fin N, w j ≤ 1 := by
    have h1 : ∑ j : Fin N, w j = (dt / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) := by
      simp only [w, ← Finset.mul_sum]
    rw [h1]
    calc
      (dt / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j)
        ≤ (dt / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (hPsum i) (div_nonneg hdt0 hN.le)
      _ = dt := div_mul_cancel₀ dt hN.ne'
      _ ≤ 1 := hdt1
  have hconv :
      x i + dt * hkVectorField P x i =
        (1 - ∑ j : Fin N, w j) * x i + ∑ j : Fin N, w j * x j := by
    rw [hkVectorField_def]
    have hsum :
        dt * ((1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i)) =
          ∑ j : Fin N, w j * x j - (∑ j : Fin N, w j) * x i := by
      simp only [w, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [mem_opinionInterval, hconv]
  obtain ⟨hxi_lo, hxi_hi⟩ := (mem_opinionInterval).mp (hx i)
  have hsum_lo : ∑ j : Fin N, w j * (-1) ≤ ∑ j : Fin N, w j * x j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((mem_opinionInterval).mp (hx j)).1 (hw0 j)
  have hsum_hi : ∑ j : Fin N, w j * x j ≤ ∑ j : Fin N, w j * 1 :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((mem_opinionInterval).mp (hx j)).2 (hw0 j)
  simp only [mul_neg_one, Finset.sum_neg_distrib, mul_one] at hsum_lo hsum_hi
  have h1 : 0 ≤ (1 - ∑ j : Fin N, w j) * (x i + 1) :=
    mul_nonneg (sub_nonneg.mpr hwsum) (by linarith)
  have h2 : 0 ≤ (1 - ∑ j : Fin N, w j) * (1 - x i) :=
    mul_nonneg (sub_nonneg.mpr hwsum) (by linarith)
  constructor <;> linarith

/-! ### 2. Discrete Pontryagin Hamiltonian and Adjoint System -/

/-- Discrete Pontryagin Hamiltonian for the receding-horizon microscopic liar control problem
(`sec:Micro-model-no-reg`, `app:optimality-conditions`). -/
@[expose] def discreteHamiltonian {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (ν xd : ℝ) (x p y : Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase 0, p i * (1 / (N : ℝ)) *
    (∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i) + P (x i) (y i) * (y i - x i)) -
  ((1 / (N : ℝ)) * ∑ i : Fin N, (1 / 2 : ℝ) * (x i - xd) ^ 2 + ν * Ψ x y)

lemma discreteHamiltonian_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (ν xd : ℝ) (x p y : Fin N → ℝ) :
    discreteHamiltonian P Ψ ν xd x p y =
      ∑ i ∈ Finset.univ.erase 0, p i * (1 / (N : ℝ)) *
        (∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i) + P (x i) (y i) * (y i - x i)) -
      ((1 / (N : ℝ)) * ∑ i : Fin N, (1 / 2 : ℝ) * (x i - xd) ^ 2 + ν * Ψ x y) :=
  rfl

/-- Relation between `discreteHamiltonian`, `liarMicroRHS`, and `liarCostIntegrand`. -/
lemma discreteHamiltonian_eq_liarMicroRHS {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (ν xd : ℝ) (x p y : Fin N → ℝ) :
    discreteHamiltonian P Ψ ν xd x p y =
      ∑ i ∈ Finset.univ.erase 0, p i * liarMicroRHS P x y i - liarCostIntegrand Ψ ν xd x y := by
  rw [discreteHamiltonian_def, liarCostIntegrand_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  rw [liarMicroRHS_of_ne_zero P x y hi0]
  ring

/-- Pairwise adjoint coupling term `R_{ij}` appearing in the true Pontryagin costate ODE
`ṗ_i = -∂_{x_i} H(x, p, y)`, given by
`p_i (∂_1 P(x_i, x_j)(x_j - x_i) - P(x_i, x_j)) + p_j (∂_2 P(x_j, x_i)(x_i - x_j) + P(x_j, x_i))`
(correcting the index typo `∂_{x_j}` on the second term in `eq:R`). -/
@[expose] def adjointCouplingTerm {N : ℕ} (P : ℝ → ℝ → ℝ) (p : Fin N → ℝ)
    (dPx1 dPx2 : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (i j : Fin N) : ℝ :=
  p i * (dPx1 i j * (x j - x i) - P (x i) (x j)) +
    p j * (dPx2 j i * (x i - x j) + P (x j) (x i))

lemma adjointCouplingTerm_def {N : ℕ} (P : ℝ → ℝ → ℝ) (p : Fin N → ℝ)
    (dPx1 dPx2 : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    adjointCouplingTerm P p dPx1 dPx2 x i j =
      p i * (dPx1 i j * (x j - x i) - P (x i) (x j)) +
        p j * (dPx2 j i * (x i - x j) + P (x j) (x i)) :=
  rfl

@[simp]
lemma adjointCouplingTerm_self {N : ℕ} (P : ℝ → ℝ → ℝ) (p : Fin N → ℝ)
    (dPx1 dPx2 : Fin N → Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    adjointCouplingTerm P p dPx1 dPx2 x i i = 0 := by
  rw [adjointCouplingTerm_def]
  ring

/-- Right-hand side of the continuous-time Pontryagin adjoint ODE `ṗ_i(t) = -∂_{x_i} H(x, p, y)`
(`sec:Micro-model-no-reg`, `app:optimality-conditions`). -/
@[expose] def adjointODE_rhs {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (ν xd : ℝ)
    (x p y : Fin N → ℝ) (dPx1 dPx2 : Fin N → Fin N → ℝ) (dPy1 dPsiX : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * (x i - xd) + ν * dPsiX i -
    (1 / (N : ℝ)) *
      ((∑ j ∈ Finset.univ.erase 0, adjointCouplingTerm P p dPx1 dPx2 x i j) +
        p i * (dPy1 i * (y i - x i) - P (x i) (y i)))

lemma adjointODE_rhs_def {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (ν xd : ℝ)
    (x p y : Fin N → ℝ) (dPx1 dPx2 : Fin N → Fin N → ℝ) (dPy1 dPsiX : Fin N → ℝ)
    (i : Fin N) :
    adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i =
      (1 / (N : ℝ)) * (x i - xd) + ν * dPsiX i -
        (1 / (N : ℝ)) *
          ((∑ j ∈ Finset.univ.erase 0, adjointCouplingTerm P p dPx1 dPx2 x i j) +
            p i * (dPy1 i * (y i - x i) - P (x i) (y i))) :=
  rfl

/-- Backward-Euler discretised adjoint variable `p_i^n = -(Δt / N)(x_i^{n+1} - x_d)`
(`eq:pin-basic`). -/
@[expose] def backwardEulerAdjoint {N : ℕ} (dt xd : ℝ) (xNext : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(dt / (N : ℝ)) * (xNext i - xd)

lemma backwardEulerAdjoint_def {N : ℕ} (dt xd : ℝ) (xNext : Fin N → ℝ) (i : Fin N) :
    backwardEulerAdjoint dt xd xNext i = -(dt / (N : ℝ)) * (xNext i - xd) :=
  rfl

@[simp]
lemma backwardEulerAdjoint_apply {N : ℕ} (dt xd : ℝ) (xNext : Fin N → ℝ) (i : Fin N) :
    backwardEulerAdjoint dt xd xNext i = -(dt / (N : ℝ)) * (xNext i - xd) :=
  rfl

/-- With terminal condition `p^{n+1} = 0` and state-independent regularisation (`∂_{x_i} Ψ = 0`,
as in Section 3.1 and Appendix Table 2), one backward-Euler step of `adjointODE_rhs` yields
`backwardEulerAdjoint dt xd xNext i = -(Δt / N)(x_i^{n+1} - x_d)` (`eq:pin-basic`). -/
theorem backwardEulerAdjoint_of_terminal_zero {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (ν dt xd : ℝ) (xNext y : Fin N → ℝ) (dPx1 dPx2 : Fin N → Fin N → ℝ)
    (dPy1 : Fin N → ℝ) (i : Fin N) :
    adjointODE_rhs P ν xd xNext (fun _ ↦ 0) y dPx1 dPx2 dPy1 (fun _ ↦ 0) i =
      (1 / (N : ℝ)) * (xNext i - xd) ∧
    (0 : ℝ) - dt * adjointODE_rhs P ν xd xNext (fun _ ↦ 0) y dPx1 dPx2 dPy1 (fun _ ↦ 0) i =
      backwardEulerAdjoint dt xd xNext i := by
  have hrhs :
      adjointODE_rhs P ν xd xNext (fun _ ↦ 0) y dPx1 dPx2 dPy1 (fun _ ↦ 0) i =
        (1 / (N : ℝ)) * (xNext i - xd) := by
    simp [adjointODE_rhs_def, adjointCouplingTerm_def]
  refine ⟨hrhs, ?_⟩
  rw [hrhs, backwardEulerAdjoint_apply]
  ring

private lemma hasDerivAt_update_coord {N : ℕ} (y : Fin N → ℝ) (i k : Fin N) (c : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Function.update y i u k) (if k = i then 1 else 0) c := by
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self, ↓reduceIte]
    exact hasDerivAt_id c
  · simp only [Function.update_of_ne hki, hki, ↓reduceIte]
    exact hasDerivAt_const c (y k)

private lemma hasDerivAt_pairSum_state_update {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {x p : Fin N → ℝ} {dPx1 dPx2 : Fin N → Fin N → ℝ}
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPx1 : ∀ j ∈ Finset.univ.erase 0, j ≠ i →
      HasDerivAt (fun u : ℝ ↦ P u (x j)) (dPx1 i j) (x i))
    (hPx2 : ∀ j ∈ Finset.univ.erase 0, j ≠ i →
      HasDerivAt (fun u : ℝ ↦ P (x j) u) (dPx2 j i) (x i)) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.univ.erase 0, p k * (1 / (N : ℝ)) *
        ∑ l ∈ Finset.univ.erase 0,
          P (Function.update x i u k) (Function.update x i u l) *
            (Function.update x i u l - Function.update x i u k))
      ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase 0, adjointCouplingTerm P p dPx1 dPx2 x i j)
      (x i) := by
  let S := Finset.univ.erase (0 : Fin N)
  let g : Fin N → Fin N → ℝ → ℝ := fun k l u ↦
    p k * (1 / (N : ℝ)) *
      (P (Function.update x i u k) (Function.update x i u l) *
        (Function.update x i u l - Function.update x i u k))
  let dg1 : Fin N → Fin N → ℝ := fun k l ↦
    if k = i then p i * (1 / (N : ℝ)) * (dPx1 i l * (x l - x i) - P (x i) (x l)) else 0
  let dg2 : Fin N → Fin N → ℝ := fun k l ↦
    if l = i then p k * (1 / (N : ℝ)) * (dPx2 k i * (x i - x k) + P (x k) (x i)) else 0
  have hg : ∀ k ∈ S, ∀ l ∈ S, HasDerivAt (g k l) (dg1 k l + dg2 k l) (x i) := by
    intro k hk l hl
    by_cases hki : k = i <;> by_cases hli : l = i
    · have hdg : dg1 k l + dg2 k l = 0 := by simp only [dg1, dg2, hki, hli, ↓reduceIte]; ring
      rw [hdg]
      refine (hasDerivAt_const (x i) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [g, hki, hli]
    · subst hki
      have hmul :
          HasDerivAt (fun u : ℝ ↦ P u (x l) * (x l - u))
            (dPx1 k l * (x l - x k) - P (x k) (x l)) (x k) := by
        have hsub : HasDerivAt (fun u : ℝ ↦ x l - u) (-1) (x k) := by
          rw [show (-1 : ℝ) = 0 - 1 by norm_num]
          exact (hasDerivAt_const (x k) (x l)).sub (hasDerivAt_id (x k))
        convert (hPx1 l hl hli).mul hsub using 1
        ring
      have hterm := hmul.const_mul (p k * (1 / (N : ℝ)))
      have hdg : dg1 k l + dg2 k l =
          p k * (1 / (N : ℝ)) * (dPx1 k l * (x l - x k) - P (x k) (x l)) := by
        simp [dg1, dg2, hli]
      rw [hdg]
      refine hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [g, Function.update_of_ne hli]
    · subst hli
      have hmul :
          HasDerivAt (fun u : ℝ ↦ P (x k) u * (u - x k))
            (dPx2 k l * (x l - x k) + P (x k) (x l)) (x l) := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - x k) 1 (x l) :=
          (hasDerivAt_id (x l)).sub_const (x k)
        convert (hPx2 k hk hki).mul hsub using 1
        ring
      have hterm := hmul.const_mul (p k * (1 / (N : ℝ)))
      have hdg : dg1 k l + dg2 k l =
          p k * (1 / (N : ℝ)) * (dPx2 k l * (x l - x k) + P (x k) (x l)) := by
        simp [dg1, dg2, hki]
      rw [hdg]
      refine hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [g, Function.update_of_ne hki]
    · have hdg : dg1 k l + dg2 k l = 0 := by simp [dg1, dg2, hki, hli]
      rw [hdg]
      refine (hasDerivAt_const (x i) (g k l (x i))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [g, Function.update_of_ne hki, Function.update_of_ne hli]
  have hsum :
      HasDerivAt (fun u : ℝ ↦ ∑ k ∈ S, ∑ l ∈ S, g k l u)
        (∑ k ∈ S, ∑ l ∈ S, (dg1 k l + dg2 k l)) (x i) := by
    have hpi :
        HasDerivAt (∑ k ∈ S, ∑ l ∈ S, g k l)
          (∑ k ∈ S, ∑ l ∈ S, (dg1 k l + dg2 k l)) (x i) :=
      HasDerivAt.sum fun k hk ↦ HasDerivAt.sum fun l hl ↦ hg k hk l hl
    convert hpi using 1
    ext u
    simp only [Finset.sum_apply]
  have hsum_val :
      (∑ k ∈ S, ∑ l ∈ S, (dg1 k l + dg2 k l)) =
        (1 / (N : ℝ)) * ∑ j ∈ S, adjointCouplingTerm P p dPx1 dPx2 x i j := by
    have hsplit :
        (∑ k ∈ S, ∑ l ∈ S, (dg1 k l + dg2 k l)) =
          (∑ k ∈ S, ∑ l ∈ S, dg1 k l) + (∑ k ∈ S, ∑ l ∈ S, dg2 k l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_add_distrib]
    have h1 :
        (∑ k ∈ S, ∑ l ∈ S, dg1 k l) =
          ∑ j ∈ S, p i * (1 / (N : ℝ)) * (dPx1 i j * (x j - x i) - P (x i) (x j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [dg1]
      rw [Finset.sum_ite_eq']
      simp [S, hi]
    have h2 :
        (∑ k ∈ S, ∑ l ∈ S, dg2 k l) =
          ∑ j ∈ S, p j * (1 / (N : ℝ)) * (dPx2 j i * (x i - x j) + P (x j) (x i)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [dg2]
      rw [Finset.sum_ite_eq']
      simp [S, hi]
    rw [hsplit, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointCouplingTerm_def]
    ring
  rw [hsum_val] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

private lemma hasDerivAt_liarTerm_state_update {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {x p y : Fin N → ℝ} {dPy1 : Fin N → ℝ} {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPy1 : HasDerivAt (fun u : ℝ ↦ P u (y i)) (dPy1 i) (x i)) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.univ.erase 0, p k * (1 / (N : ℝ)) *
        (P (Function.update x i u k) (y k) * (y k - Function.update x i u k)))
      ((1 / (N : ℝ)) * (p i * (dPy1 i * (y i - x i) - P (x i) (y i)))) (x i) := by
  let S := Finset.univ.erase (0 : Fin N)
  have hpi :
      HasDerivAt
        (∑ k ∈ S, fun u : ℝ ↦ p k * (1 / (N : ℝ)) *
          (P (Function.update x i u k) (y k) * (y k - Function.update x i u k)))
        (∑ k ∈ S, if k = i then
          p i * (1 / (N : ℝ)) * (dPy1 i * (y i - x i) - P (x i) (y i)) else 0) (x i) := by
    refine HasDerivAt.sum fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      have hsub : HasDerivAt (fun u : ℝ ↦ y k - u) (-1) (x k) := by
        rw [show (-1 : ℝ) = 0 - 1 by norm_num]
        exact (hasDerivAt_const (x k) (y k)).sub (hasDerivAt_id (x k))
      have hmul :
          HasDerivAt (fun u : ℝ ↦ P u (y k) * (y k - u))
            (dPy1 k * (y k - x k) - P (x k) (y k)) (x k) := by
        convert hPy1.mul hsub using 1
        ring
      have hterm := hmul.const_mul (p k * (1 / (N : ℝ)))
      simp only [↓reduceIte]
      refine hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp
    · simp only [hki, ↓reduceIte]
      refine (hasDerivAt_const (x i) (p k * (1 / (N : ℝ)) * (P (x k) (y k) * (y k - x k))))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      simp [Function.update_of_ne hki]
  have hsum_val :
      (∑ k ∈ S, if k = i then
          p i * (1 / (N : ℝ)) * (dPy1 i * (y i - x i) - P (x i) (y i)) else 0) =
        (1 / (N : ℝ)) * (p i * (dPy1 i * (y i - x i) - P (x i) (y i))) := by
    rw [Finset.sum_ite_eq']
    simp only [S, hi, ↓reduceIte]
    ring
  rw [hsum_val] at hpi
  convert hpi using 1
  ext u
  simp only [Finset.sum_apply, S]

private lemma hasDerivAt_quadCost_state_update {N : ℕ} (xd : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun u : ℝ ↦ (1 / (N : ℝ)) * ∑ k : Fin N, (1 / 2 : ℝ) * (Function.update x i u k - xd) ^ 2)
      ((1 / (N : ℝ)) * (x i - xd)) (x i) := by
  have hpi :
      HasDerivAt
        (∑ k : Fin N, fun u : ℝ ↦ (1 / 2 : ℝ) * (Function.update x i u k - xd) ^ 2)
        (∑ k : Fin N, (1 / 2 : ℝ) *
          (↑(2 : ℕ) * (x k - xd) ^ (2 - 1) * (if k = i then 1 else 0))) (x i) := by
    refine HasDerivAt.sum fun k _ ↦ ?_
    have hk := (((hasDerivAt_update_coord x i k (x i)).sub_const xd).pow 2).const_mul (1 / 2 : ℝ)
    rwa [Function.update_eq_self] at hk
  have hsum :
      HasDerivAt (fun u : ℝ ↦ ∑ k : Fin N, (1 / 2 : ℝ) * (Function.update x i u k - xd) ^ 2)
        (x i - xd) (x i) := by
    have hval :
        (∑ k : Fin N, (1 / 2 : ℝ) *
          (↑(2 : ℕ) * (x k - xd) ^ (2 - 1) * (if k = i then 1 else 0))) = x i - xd := by
      have hrew :
          (∑ k : Fin N, (1 / 2 : ℝ) *
            (↑(2 : ℕ) * (x k - xd) ^ (2 - 1) * (if k = i then 1 else 0))) =
            ∑ k : Fin N, if k = i then x k - xd else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> [norm_num; skip] <;> ring
      rw [hrew, Finset.sum_ite_eq']
      simp
    rw [hval] at hpi
    convert hpi using 1
    ext u
    simp only [Finset.sum_apply]
  exact hsum.const_mul (1 / (N : ℝ))

/-- Partial derivative of `discreteHamiltonian` with respect to the `i`-th state coordinate `x_i`
(`i ≠ 0`) via `Function.update x i`: equals `-adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i`
under `HasDerivAt` hypotheses on `P (·) (x j)`, `P (x j) (·)`, `P (·) (y i)`, and `Ψ`
(`sec:Micro-model-no-reg`, `app:optimality-conditions`). -/
theorem hasDerivAt_discreteHamiltonian_state_update {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ} {ν xd : ℝ} {x p y : Fin N → ℝ}
    {dPx1 dPx2 : Fin N → Fin N → ℝ} {dPy1 dPsiX : Fin N → ℝ}
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPx1 : ∀ j ∈ Finset.univ.erase 0, j ≠ i →
      HasDerivAt (fun u : ℝ ↦ P u (x j)) (dPx1 i j) (x i))
    (hPx2 : ∀ j ∈ Finset.univ.erase 0, j ≠ i →
      HasDerivAt (fun u : ℝ ↦ P (x j) u) (dPx2 j i) (x i))
    (hPy1 : HasDerivAt (fun u : ℝ ↦ P u (y i)) (dPy1 i) (x i))
    (hPsi : HasDerivAt (fun u : ℝ ↦ Ψ (Function.update x i u) y) (dPsiX i) (x i)) :
    HasDerivAt (fun u : ℝ ↦ discreteHamiltonian P Ψ ν xd (Function.update x i u) p y)
      (-adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i) (x i) := by
  have h1 := hasDerivAt_pairSum_state_update (p := p) hi hPx1 hPx2
  have h2 := hasDerivAt_liarTerm_state_update (p := p) (y := y) hi hPy1
  have h3 := hasDerivAt_quadCost_state_update xd x i
  have h4 := hPsi.const_mul ν
  have hcomb := (h1.add h2).sub (h3.add h4)
  have hderiv :
      (1 / (N : ℝ)) * (∑ j ∈ Finset.univ.erase 0, adjointCouplingTerm P p dPx1 dPx2 x i j) +
          (1 / (N : ℝ)) * (p i * (dPy1 i * (y i - x i) - P (x i) (y i))) -
          ((1 / (N : ℝ)) * (x i - xd) + ν * dPsiX i) =
        -adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i := by
    rw [adjointODE_rhs_def]
    ring
  rw [hderiv] at hcomb
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [discreteHamiltonian_def]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma hasDerivAt_one_sub_sq (a : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * a) a := by
  have h := (hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).pow 2)
  rw [show (-2 * a : ℝ) = 0 - ↑(2 : ℕ) * a ^ (2 - 1) * 1 by norm_num]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma deriv_one_sub_sq_mul_sub (a c : ℝ) :
    deriv (fun u : ℝ ↦ (1 - u ^ 2) * (c - u)) a = (-2 * a) * (c - a) - (1 - a ^ 2) := by
  have hsub : HasDerivAt (fun u : ℝ ↦ c - u) (-1) a := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    exact (hasDerivAt_const a c).sub (hasDerivAt_id a)
  have h :
      HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) * (c - u))
        (-2 * a * (c - a) + (1 - a ^ 2) * -1) a :=
    ((hasDerivAt_one_sub_sq a).mul hsub).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h.deriv]
  ring

/-- Counterexample showing that the printed formula
`R_{ij} = p_i ∂_{x_i}{P(x_i, x_j)(x_j - x_i)} + p_j ∂_{x_j}{P(x_j, x_i)(x_i - x_j)}`
in `main.tex:135` (`eq:R`, differentiating the second term with respect to `x_j` instead of `x_i`)
disagrees both pairwise and in the summed Pontryagin costate equation `ṗ_1 = -∂_{x_1} H(x, p, y)`
on `N = 3` with `P(x, ·) = 1 - x^2`, `x ∈ [-1, 1]^3`, `y ∈ [-1, 1]^3`, and `p = ![0, 1, -1]`. -/
theorem adjointCouplingTerm_line135_counterexample :
    let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
    let x : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]
    let y : Fin 3 → ℝ := ![0, 0, 0]
    let p : Fin 3 → ℝ := ![0, 1, -1]
    let dPx1 : Fin 3 → Fin 3 → ℝ := fun k _ ↦ -2 * x k
    let dPx2 : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    let dPy1 : Fin 3 → ℝ := fun k ↦ -2 * x k
    let dPsiX : Fin 3 → ℝ := fun _ ↦ 0
    let line135R : Fin 3 → Fin 3 → ℝ := fun i j ↦
      p i * deriv (fun u : ℝ ↦ P u (x j) * (x j - u)) (x i) +
        p j * deriv (fun v : ℝ ↦ P v (x i) * (x i - v)) (x j)
    (∀ k : Fin 3, x k ∈ opinionInterval) ∧
    (∀ k : Fin 3, y k ∈ opinionInterval) ∧
    (∀ k l : Fin 3, 0 ≤ P (x k) (x l)) ∧
    adjointCouplingTerm P p dPx1 dPx2 x 1 2 ≠ line135R 1 2 ∧
    (1 / (3 : ℝ)) * (x 1 - 0) -
        (1 / (3 : ℝ)) *
          ((∑ j ∈ Finset.univ.erase (0 : Fin 3), line135R 1 j) +
            p 1 * deriv (fun u : ℝ ↦ P u (y 1) * (y 1 - u)) (x 1)) ≠
      -deriv (fun u : ℝ ↦
        discreteHamiltonian P psiNoReg 0 0 (Function.update x 1 u) p y) (x 1) ∧
    adjointODE_rhs P 0 0 x p y dPx1 dPx2 dPy1 dPsiX 1 =
      -deriv (fun u : ℝ ↦
        discreteHamiltonian P psiNoReg 0 0 (Function.update x 1 u) p y) (x 1) := by
  dsimp only
  set P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
  set x : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]
  set y : Fin 3 → ℝ := ![0, 0, 0]
  set p : Fin 3 → ℝ := ![0, 1, -1]
  set dPx1 : Fin 3 → Fin 3 → ℝ := fun k _ ↦ -2 * x k
  set dPx2 : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
  set dPy1 : Fin 3 → ℝ := fun k ↦ -2 * x k
  set dPsiX : Fin 3 → ℝ := fun _ ↦ 0
  have hx : ∀ k : Fin 3, x k ∈ opinionInterval := by
    intro k; fin_cases k <;> simp [x] <;> norm_num
  have hy : ∀ k : Fin 3, y k ∈ opinionInterval := by
    intro k; fin_cases k <;> simp [y]
  have hP0 : ∀ k l : Fin 3, 0 ≤ P (x k) (x l) := by
    intro k l; fin_cases k <;> simp [P, x] <;> norm_num
  have hd :
      HasDerivAt (fun u : ℝ ↦ discreteHamiltonian P psiNoReg 0 0 (Function.update x 1 u) p y)
        (-adjointODE_rhs P 0 0 x p y dPx1 dPx2 dPy1 dPsiX 1) (x 1) :=
    hasDerivAt_discreteHamiltonian_state_update (by simp)
      (fun j _ _ ↦ hasDerivAt_one_sub_sq (x 1))
      (fun j _ _ ↦ hasDerivAt_const (x 1) (P (x j) (x 1)))
      (hasDerivAt_one_sub_sq (x 1))
      (by simpa only [psiNoReg_def] using hasDerivAt_const (x 1) (0 : ℝ))
  have hderiv :
      -deriv (fun u : ℝ ↦ discreteHamiltonian P psiNoReg 0 0 (Function.update x 1 u) p y) (x 1) =
        adjointODE_rhs P 0 0 x p y dPx1 dPx2 dPy1 dPsiX 1 := by
    rw [hd.deriv, neg_neg]
  refine ⟨hx, hy, hP0, ?_, ?_, hderiv.symm⟩
  · simp [adjointCouplingTerm_def, deriv_one_sub_sq_mul_sub, P, x, p, dPx1, dPx2]
    norm_num
  · rw [hderiv]
    have hS : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [hS, Finset.sum_pair (by decide)]
    simp only [adjointODE_rhs_def, adjointCouplingTerm_def, deriv_one_sub_sq_mul_sub, P, x, y, p,
      dPx1, dPx2, dPy1, dPsiX, hS]
    rw [Finset.sum_pair (by decide)]
    norm_num [x, y, p]

/-- Partial derivative of `discreteHamiltonian` with respect to the `i`-th control coordinate `y_i`
(`i ≠ 0`) via `Function.update y i`. -/
theorem hasDerivAt_discreteHamiltonian_update {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {Ψ : (Fin N → ℝ) → (Fin N → ℝ) → ℝ} {ν xd dPhi dPsi : ℝ} {x p y : Fin N → ℝ}
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i))
    (hPsi : HasDerivAt (fun u : ℝ ↦ Ψ x (Function.update y i u)) dPsi (y i)) :
    HasDerivAt (fun u : ℝ ↦ discreteHamiltonian P Ψ ν xd x p (Function.update y i u))
      (p i * (1 / (N : ℝ)) * dPhi - ν * dPsi) (y i) := by
  let S := Finset.univ.erase (0 : Fin N)
  have hsum_pi :
      HasDerivAt
        (∑ k ∈ S, fun u : ℝ ↦ p k * (1 / (N : ℝ)) *
          (∑ j ∈ S, P (x k) (x j) * (x j - x k) +
            P (x k) (Function.update y i u k) * (Function.update y i u k - x k)))
        (∑ k ∈ S, if k = i then p i * (1 / (N : ℝ)) * dPhi else 0) (y i) := by
    refine HasDerivAt.sum fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      have hterm :
          HasDerivAt
            (fun u : ℝ ↦ p k * (1 / (N : ℝ)) *
              (∑ j ∈ S, P (x k) (x j) * (x j - x k) + P (x k) u * (u - x k)))
            (p k * (1 / (N : ℝ)) * (0 + dPhi)) (y k) :=
        ((hasDerivAt_const (y k) _).add hPhi).const_mul (p k * (1 / (N : ℝ)))
      simpa only [Function.update_self, ↓reduceIte, zero_add] using hterm
    · simpa only [Function.update_of_ne hki, hki, ↓reduceIte] using
        hasDerivAt_const (y i) (p k * (1 / (N : ℝ)) *
          (∑ j ∈ S, P (x k) (x j) * (x j - x k) + P (x k) (y k) * (y k - x k)))
  have hsum :
      HasDerivAt
        (fun u : ℝ ↦ ∑ k ∈ S, p k * (1 / (N : ℝ)) *
          (∑ j ∈ S, P (x k) (x j) * (x j - x k) +
            P (x k) (Function.update y i u k) * (Function.update y i u k - x k)))
        (p i * (1 / (N : ℝ)) * dPhi) (y i) := by
    convert hsum_pi using 1
    · ext u; simp only [Finset.sum_apply]
    · rw [Finset.sum_ite_eq']; simp [S, hi]
  have hcost :
      HasDerivAt
        (fun u : ℝ ↦ (1 / (N : ℝ)) * ∑ k : Fin N, (1 / 2 : ℝ) * (x k - xd) ^ 2 +
          ν * Ψ x (Function.update y i u))
        (ν * dPsi) (y i) := by
    convert (hasDerivAt_const (y i) _).add (hPsi.const_mul ν) using 1
    ring
  convert hsum.sub hcost using 1
  ext u
  simp only [Pi.sub_apply, discreteHamiltonian_def, S]

/-- Partial derivative of the unregularised Hamiltonian (`Ψ = psiNoReg`) with backward-Euler
adjoint `p = backwardEulerAdjoint dt xd xNext` (`sec:Micro-model-no-reg`). -/
theorem hasDerivAt_discreteHamiltonian_noReg {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    HasDerivAt
      (fun u : ℝ ↦ discreteHamiltonian P psiNoReg ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u))
      (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi) (y i) := by
  have hPsi : HasDerivAt (fun u : ℝ ↦ psiNoReg x (Function.update y i u)) 0 (y i) := by
    simpa only [psiNoReg_def] using hasDerivAt_const (y i) (0 : ℝ)
  have hd := hasDerivAt_discreteHamiltonian_update (ν := ν) (xd := xd)
    (p := backwardEulerAdjoint dt xd xNext) hi hPhi hPsi
  convert hd using 1
  simp only [backwardEulerAdjoint_apply]; ring

/-- Stationarity equivalence under no regularisation (`eq:noreg_optcontrol`, `eq:no-regyi`). -/
theorem noReg_stationarity_iff {N : ℕ} [NeZero N] {dt xd dPhi : ℝ} {xNext : Fin N → ℝ}
    (i : Fin N) (hdt : dt ≠ 0) :
    -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi = 0 ↔ (xNext i - xd) * dPhi = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcoeff : -(dt / (N : ℝ) ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hdt (pow_ne_zero 2 hN))
  rw [show -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi =
    -(dt / (N : ℝ) ^ 2) * ((xNext i - xd) * dPhi) by ring, mul_eq_zero, or_iff_right hcoeff]

/-- Derivative form of the unregularised stationarity condition (`eq:noreg_optcontrol`). -/
theorem deriv_discreteHamiltonian_noReg_iff {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0) (hdt : dt ≠ 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    deriv (fun u : ℝ ↦ discreteHamiltonian P psiNoReg ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u)) (y i) = 0 ↔
      (xNext i - xd) * dPhi = 0 := by
  rw [(hasDerivAt_discreteHamiltonian_noReg hi hPhi).deriv]
  exact noReg_stationarity_iff i hdt

/-- Solving `liarEulerStep P dt x y i = x_d` for the target lie `ỹ_i^n` when `P(x_i, y_i) = P₀ ≠ 0`,
and boundary saturation `projInterval ỹ ∈ {-1, 1}` whenever `|ỹ| ≥ 1` (`sec:Micro-model-no-reg`). -/
theorem noReg_stateDependent_targetLie {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {P₀ dt xd : ℝ} {x y : Fin N → ℝ} {i : Fin N} (hi : i ≠ 0)
    (hP : P (x i) (y i) = P₀) (hP₀ : P₀ ≠ 0) (hdt : dt ≠ 0) :
    (liarEulerStep P dt x y i = xd ↔
      y i = x i + ((N : ℝ) / dt * (xd - x i) -
        ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i)) / P₀) ∧
    (∀ ytilde : ℝ, 1 ≤ |ytilde| → projInterval ytilde ∈ ({-1, 1} : Set ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨?_, ?_⟩
  · rw [liarEulerStep_of_ne_zero P dt x y hi, hP]
    set S := ∑ j ∈ Finset.univ.erase 0, P (x i) (x j) * (x j - x i)
    constructor
    · intro h
      have h1 : (dt / (N : ℝ)) * (P₀ * (y i - x i) + S) = xd - x i := by linarith
      have h2 : P₀ * (y i - x i) + S = (N : ℝ) / dt * (xd - x i) := by
        rw [← h1]; field_simp [hN, hdt]
      have h3 : y i - x i = ((N : ℝ) / dt * (xd - x i) - S) / P₀ := by
        rw [show (N : ℝ) / dt * (xd - x i) - S = P₀ * (y i - x i) by linarith]
        field_simp [hP₀]
      linarith
    · intro hy; rw [hy]; field_simp [hN, hdt, hP₀]; ring
  · intro ytilde hyt
    rcases le_abs.mp hyt with h1 | h2
    · rw [projInterval_of_one_le h1]; simp
    · rw [projInterval_of_le_neg_one (by linarith)]; simp

/-! ### 3. Regularised Control Formulations and Large-Regularisation Limits -/

private lemma hasDerivAt_sum_half_sq_update {N : ℕ} [NeZero N] (f : Fin N → ℝ → ℝ)
    (df : Fin N → ℝ) (y : Fin N → ℝ) {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hf : ∀ k ∈ Finset.univ.erase 0, HasDerivAt (f k) (df k) (y k)) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.univ.erase 0, (1 / 2 : ℝ) * (f k (Function.update y i u k)) ^ 2)
      (f i (y i) * df i) (y i) := by
  let S := Finset.univ.erase (0 : Fin N)
  have hsum_pi :
      HasDerivAt
        (∑ k ∈ S, fun u : ℝ ↦ (1 / 2 : ℝ) * (f k (Function.update y i u k)) ^ 2)
        (∑ k ∈ S, (1 / 2 : ℝ) * (↑(2 : ℕ) * (f k (y k)) ^ (2 - 1) *
          (df k * (if k = i then 1 else 0)))) (y i) := by
    refine HasDerivAt.sum fun k hk ↦ ?_
    have hfk : HasDerivAt (f k) (df k) (Function.update y i (y i) k) := by
      rw [Function.update_eq_self]; exact hf k hk
    have hc : HasDerivAt (fun u : ℝ ↦ f k (Function.update y i u k))
        (df k * (if k = i then 1 else 0)) (y i) :=
      hfk.comp (y i) (hasDerivAt_update_coord y i k (y i))
    have hp := (hc.pow 2).const_mul (1 / 2 : ℝ)
    rwa [Function.update_eq_self] at hp
  convert hsum_pi using 1
  · ext u; simp only [Finset.sum_apply, S]
  · have hrew :
        (∑ k ∈ S, (1 / 2 : ℝ) * (↑(2 : ℕ) * (f k (y k)) ^ (2 - 1) *
          (df k * (if k = i then 1 else 0)))) =
          ∑ k ∈ S, if k = i then f k (y k) * df k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> [norm_num; skip] <;> ring
    rw [hrew, Finset.sum_ite_eq']; simp [S, hi]

private lemma tendsto_const_sub_mul_div_atTop (a b c d : ℝ) :
    Filter.Tendsto (fun ν : ℝ ↦ a - (b / (ν * c)) * d) Filter.atTop (nhds a) := by
  have hrew : (fun ν : ℝ ↦ a - (b / (ν * c)) * d) = fun ν : ℝ ↦ a - (b * d / c) / ν := by
    ext ν; simp only [mul_comm ν]; ring
  rw [hrew]
  have h0 : Filter.Tendsto (fun ν : ℝ ↦ (b * d / c) / ν) Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_const_nhds (x := b * d / c)).div_atTop
      (Filter.tendsto_id (x := Filter.atTop (α := ℝ)))
  simpa using (tendsto_const_nhds (x := a)).sub h0

/-- Partial derivative of the classic L2 penalty `psiClassic xd` with respect to `y_i`. -/
theorem hasDerivAt_psiClassic_update {N : ℕ} [NeZero N] (xd : ℝ) (x y : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0) :
    HasDerivAt (fun u : ℝ ↦ psiClassic xd x (Function.update y i u))
      ((1 / (N : ℝ)) * (y i - xd)) (y i) := by
  have hd := hasDerivAt_sum_half_sq_update (fun _ u ↦ u - xd) (fun _ ↦ 1) y hi
    (fun k _ ↦ (hasDerivAt_id (y k)).sub_const xd)
  simpa only [psiClassic_def, mul_one] using hd.const_mul (1 / (N : ℝ))

/-- Partial derivative of the Hamiltonian under classic regularisation (`eq:std-reg-cost`). -/
theorem hasDerivAt_discreteHamiltonian_classic {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N} (hi : i ∈ Finset.univ.erase 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    HasDerivAt
      (fun u : ℝ ↦ discreteHamiltonian P (psiClassic xd) ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u))
      (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi - (ν / (N : ℝ)) * (y i - xd)) (y i) := by
  have hd := hasDerivAt_discreteHamiltonian_update (ν := ν) (xd := xd)
    (p := backwardEulerAdjoint dt xd xNext) hi hPhi (hasDerivAt_psiClassic_update xd x y hi)
  convert hd using 1
  simp only [backwardEulerAdjoint_apply]; ring

/-- Stationarity condition for classic regularisation (`eq:SR-control`, Table 2). -/
theorem classic_stationarity_iff {N : ℕ} [NeZero N] {ν xd dt dPhi : ℝ}
    {xNext y : Fin N → ℝ} (i : Fin N) (hν : 0 < ν) :
    -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi - (ν / (N : ℝ)) * (y i - xd) = 0 ↔
      y i = xd - (dt / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hνne : ν ≠ 0 := hν.ne'
  constructor
  · intro h
    have h1 : y i - xd = -(dt / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
      calc
        y i - xd = ((N : ℝ) / ν) * ((ν / (N : ℝ)) * (y i - xd)) := by field_simp [hN, hνne]
        _ = ((N : ℝ) / ν) * (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi) := by
          congr 1; linarith
        _ = -(dt / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by field_simp [hN, hνne]
    linarith
  · intro h; rw [h]; field_simp [hN, hνne]; ring

/-- Derivative form of the classic-regularisation optimality equation (`eq:SR-control`). -/
theorem deriv_discreteHamiltonian_classic_iff {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0) (hν : 0 < ν)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    deriv (fun u : ℝ ↦ discreteHamiltonian P (psiClassic xd) ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u)) (y i) = 0 ↔
      y i = xd - (dt / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
  rw [(hasDerivAt_discreteHamiltonian_classic hi hPhi).deriv]
  exact classic_stationarity_iff i hν

/-- Simplified classic-regularisation control law when `P(x_i, ·) = P_state(x_i)` depends only on
the truth-teller's state (`eqn:simplified-binary-control`). -/
theorem classic_stateDependent_stationarity_iff {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {P_state : ℝ → ℝ} {ν xd dt : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0) (hν : 0 < ν)
    (hP : ∀ u : ℝ, P (x i) u = P_state (x i)) :
    deriv (fun u : ℝ ↦ discreteHamiltonian P (psiClassic xd) ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u)) (y i) = 0 ↔
      y i = xd - (dt / (ν * (N : ℝ))) * P_state (x i) * (xNext i - xd) := by
  have hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) (P_state (x i)) (y i) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ P_state (x i) * (u - x i)) (P_state (x i)) (y i) := by
      simpa using ((hasDerivAt_id (y i)).sub_const (x i)).const_mul (P_state (x i))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hP u]
  rw [deriv_discreteHamiltonian_classic_iff hi hν hPhi,
    show (dt / (ν * (N : ℝ))) * (xNext i - xd) * P_state (x i) =
      (dt / (ν * (N : ℝ))) * P_state (x i) * (xNext i - xd) by ring]

/-- Large-regularisation limit `ν → ∞` for classic regularisation (`ℓ(y) = x_d`, Table 2). -/
theorem tendsto_classic_control_atTop {N : ℕ} (dt xd dPhi : ℝ)
    (xNext : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto
      (fun ν : ℝ ↦ xd - (dt / (ν * (N : ℝ))) * (xNext i - xd) * dPhi)
      Filter.atTop (nhds xd) := by
  simpa only [mul_assoc] using
    tendsto_const_sub_mul_div_atTop xd dt (N : ℝ) ((xNext i - xd) * dPhi)

/-- Arithmetic mean of the truth-tellers' apparent opinions `1/(N - 1) ∑_{j ≠ 0} y_j`
(`eq:CP-control`, Table 2). -/
@[expose] def consistentControlMean {N : ℕ} [NeZero N] (y : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase 0, y j

lemma consistentControlMean_def {N : ℕ} [NeZero N] (y : Fin N → ℝ) :
    consistentControlMean y = (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase 0, y j :=
  rfl

/-- Partial derivative of the pairwise consistent-control penalty `psiConsistent` with respect
to `y_i` for `N ≥ 2` (`sec:Micro-model-consis-reg`). -/
theorem hasDerivAt_psiConsistent_update {N : ℕ} [NeZero N] (x y : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ Finset.univ.erase 0) (hN : 2 ≤ N) :
    HasDerivAt (fun u : ℝ ↦ psiConsistent x (Function.update y i u))
      ((1 / ((N : ℝ) * (N : ℝ))) *
        (((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j)) (y i) := by
  let S := Finset.univ.erase (0 : Fin N)
  let d : Fin N → ℝ := fun k ↦ if k = i then 1 else 0
  have hsum_pi :
      HasDerivAt
        (∑ k ∈ S, ∑ j ∈ S, fun u : ℝ ↦
          (1 / 2 : ℝ) * (Function.update y i u k - Function.update y i u j) ^ 2)
        (∑ k ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * (↑(2 : ℕ) * (y k - y j) ^ (2 - 1) * (d k - d j)))
        (y i) := by
    refine HasDerivAt.sum fun k _ ↦ HasDerivAt.sum fun j _ ↦ ?_
    have hdiff :
        HasDerivAt (fun u : ℝ ↦ Function.update y i u k - Function.update y i u j)
          (d k - d j) (y i) :=
      (hasDerivAt_update_coord y i k (y i)).sub (hasDerivAt_update_coord y i j (y i))
    have hp := (hdiff.pow 2).const_mul (1 / 2 : ℝ)
    rwa [Function.update_eq_self] at hp
  have hsum :
      HasDerivAt
        (fun u : ℝ ↦ ∑ k ∈ S, ∑ j ∈ S,
          (1 / 2 : ℝ) * (Function.update y i u k - Function.update y i u j) ^ 2)
        (∑ k ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * (2 * (y k - y j) ^ 1 * (d k - d j))) (y i) := by
    convert hsum_pi using 1; ext u; simp only [Finset.sum_apply]
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 := by
    have hScard : S.card = N - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin N))]
    rw [hScard, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsum_val :
      (∑ k ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * (2 * (y k - y j) ^ 1 * (d k - d j))) =
        2 * (((N : ℝ) - 1) * y i - ∑ j ∈ S, y j) := by
    have h1 :
        (∑ k ∈ S, ∑ j ∈ S, (1 / 2 : ℝ) * (2 * (y k - y j) ^ 1 * (d k - d j))) =
          (∑ k ∈ S, ∑ j ∈ S, if k = i then y k - y j else 0) -
            (∑ k ∈ S, ∑ j ∈ S, if j = i then y k - y j else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [d]; split_ifs <;> ring
    have h2 : (∑ k ∈ S, ∑ j ∈ S, if k = i then y k - y j else 0) = ∑ j ∈ S, (y i - y j) := by
      rw [Finset.sum_comm]; simp [S, hi]
    have h3 : (∑ k ∈ S, ∑ j ∈ S, if j = i then y k - y j else 0) = ∑ k ∈ S, (y k - y i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq']; simp [S, hi]
    rw [h1, h2, h3, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard]
    ring
  rw [hsum_val] at hsum
  convert hsum.const_mul (1 / (2 * (N : ℝ) ^ 2)) using 1
  · simp only [psiConsistent_def, S]
  · ring

/-- Partial derivative of the Hamiltonian under consistent control
(`eq:cost-fun-consis-control`). -/
theorem hasDerivAt_discreteHamiltonian_consistent {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0) (hN : 2 ≤ N)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    HasDerivAt
      (fun u : ℝ ↦ discreteHamiltonian P psiConsistent ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u))
      (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / ((N : ℝ) * (N : ℝ))) *
          (((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j))) (y i) := by
  have hd := hasDerivAt_discreteHamiltonian_update (ν := ν) (xd := xd)
    (p := backwardEulerAdjoint dt xd xNext) hi hPhi (hasDerivAt_psiConsistent_update x y hi hN)
  convert hd using 1
  simp only [backwardEulerAdjoint_apply]; ring

/-- Stationarity condition for consistent control (`eq:CP-control`, Table 2). -/
theorem consistent_stationarity_iff {N : ℕ} [NeZero N] {ν xd dt dPhi : ℝ}
    {xNext y : Fin N → ℝ} (i : Fin N) (hN : 2 ≤ N) (hν : 0 < ν) :
    -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / ((N : ℝ) * (N : ℝ))) *
          (((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j)) = 0 ↔
      y i = consistentControlMean y - (dt / (ν * ((N : ℝ) - 1))) * (xNext i - xd) * dPhi := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hνne : ν ≠ 0 := hν.ne'
  rw [consistentControlMean_def]
  constructor
  · intro h
    have h2 :
        ((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j =
          -(dt / ν) * (xNext i - xd) * dPhi := by
      calc
        ((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j
          = ((N : ℝ) * (N : ℝ) / ν) *
              (ν * ((1 / ((N : ℝ) * (N : ℝ))) *
                (((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j))) := by
                  field_simp [hN0, hνne]
        _ = ((N : ℝ) * (N : ℝ) / ν) * (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi) := by
          congr 1; linarith
        _ = -(dt / ν) * (xNext i - xd) * dPhi := by field_simp [hN0, hνne]
    calc
      y i = (1 / ((N : ℝ) - 1)) *
            ((((N : ℝ) - 1) * y i - ∑ j ∈ Finset.univ.erase 0, y j) +
              ∑ j ∈ Finset.univ.erase 0, y j) := by field_simp [hN1]; ring
      _ = (1 / ((N : ℝ) - 1)) *
            (-(dt / ν) * (xNext i - xd) * dPhi + ∑ j ∈ Finset.univ.erase 0, y j) := by rw [h2]
      _ = (1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase 0, y j -
            (dt / (ν * ((N : ℝ) - 1))) * (xNext i - xd) * dPhi := by field_simp [hN1, hνne]; ring
  · intro h; rw [h]; field_simp [hN0, hN1, hνne]; ring

/-- Large-regularisation limit `ν → ∞` for consistent control
(`ℓ(y) = 1/(N - 1) ∑_{j ≠ 0} y_j`, Table 2). -/
theorem tendsto_consistent_control_atTop {N : ℕ} [NeZero N] (dt xd dPhi : ℝ)
    (xNext y : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto
      (fun ν : ℝ ↦ consistentControlMean y -
        (dt / (ν * ((N : ℝ) - 1))) * (xNext i - xd) * dPhi)
      Filter.atTop (nhds (consistentControlMean y)) := by
  simpa only [mul_assoc] using
    tendsto_const_sub_mul_div_atTop (consistentControlMean y)
      dt ((N : ℝ) - 1) ((xNext i - xd) * dPhi)

/-- Partial derivative of the time-consistent penalty `psiTimeConsistent dt yPrev` with respect
to `y_i` (`sec:Micro-model-timecon`). -/
theorem hasDerivAt_psiTimeConsistent_update {N : ℕ} [NeZero N] (dt : ℝ)
    (yPrev x y : Fin N → ℝ) {i : Fin N} (hi : i ∈ Finset.univ.erase 0) :
    HasDerivAt (fun u : ℝ ↦ psiTimeConsistent dt yPrev x (Function.update y i u))
      ((1 / (N : ℝ)) * ((y i - yPrev i) / dt ^ 2)) (y i) := by
  have hd := hasDerivAt_sum_half_sq_update (fun k u ↦ (u - yPrev k) / dt) (fun _ ↦ 1 / dt) y hi
    (fun k _ ↦ ((hasDerivAt_id (y k)).sub_const (yPrev k)).div_const dt)
  rw [show ((y i - yPrev i) / dt) * (1 / dt) = (y i - yPrev i) / dt ^ 2 by ring] at hd
  simpa only [psiTimeConsistent_def] using hd.const_mul (1 / (N : ℝ))

/-- Partial derivative of the Hamiltonian under time-consistent control (`eq:TC-euler`). -/
theorem hasDerivAt_discreteHamiltonian_timeConsistent {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {yPrev x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    HasDerivAt
      (fun u : ℝ ↦ discreteHamiltonian P (psiTimeConsistent dt yPrev) ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u))
      (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / (N : ℝ)) * ((y i - yPrev i) / dt ^ 2))) (y i) := by
  have hd := hasDerivAt_discreteHamiltonian_update (ν := ν) (xd := xd)
    (p := backwardEulerAdjoint dt xd xNext) hi hPhi
    (hasDerivAt_psiTimeConsistent_update dt yPrev x y hi)
  convert hd using 1
  simp only [backwardEulerAdjoint_apply]; ring

/-- Stationarity condition for time-consistent control (`sec:Micro-model-timecon`, Table 2). -/
theorem timeConsistent_stationarity_iff {N : ℕ} [NeZero N] {ν xd dt dPhi : ℝ}
    {yPrev xNext y : Fin N → ℝ} (i : Fin N) (hdt : dt ≠ 0) (hν : 0 < ν) :
    -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / (N : ℝ)) * ((y i - yPrev i) / dt ^ 2)) = 0 ↔
      y i = yPrev i - (dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hνne : ν ≠ 0 := hν.ne'
  constructor
  · intro h
    have h2 : y i - yPrev i = -(dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
      calc
        y i - yPrev i = ((N : ℝ) * dt ^ 2 / ν) *
            (ν * ((1 / (N : ℝ)) * ((y i - yPrev i) / dt ^ 2))) := by field_simp [hN, hdt, hνne]
        _ = ((N : ℝ) * dt ^ 2 / ν) * (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi) := by
          congr 1; linarith
        _ = -(dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by field_simp [hN, hdt, hνne]
    linarith
  · intro h; rw [h]; field_simp [hN, hdt, hνne]; ring

/-- Large-regularisation limit `ν → ∞` for time-consistent control (`ℓ(y) = y_i^{n-1}`,
Table 2). -/
theorem tendsto_timeConsistent_control_atTop {N : ℕ} (dt xd dPhi : ℝ)
    (yPrev xNext : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto
      (fun ν : ℝ ↦ yPrev i - (dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi)
      Filter.atTop (nhds (yPrev i)) := by
  simpa only [mul_assoc] using
    tendsto_const_sub_mul_div_atTop (yPrev i) (dt ^ 3) (N : ℝ) ((xNext i - xd) * dPhi)

/-- Partial derivative of the variant time-consistent penalty `psiVarTimeConsistent` with
respect to `y_i` (`sec:Micro-model-var-timecon`). -/
theorem hasDerivAt_psiVarTimeConsistent_update {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ) (dt : ℝ)
    (xPrev yPrev x y : Fin N → ℝ) {i : Fin N} (hi : i ∈ Finset.univ.erase 0) :
    HasDerivAt (fun u : ℝ ↦ psiVarTimeConsistent P dt xPrev yPrev x (Function.update y i u))
      ((1 / (N : ℝ)) *
        (((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) * (1 / dt))) (y i) := by
  have hd := hasDerivAt_sum_half_sq_update
    (fun k u ↦ (u - yPrev k) / dt - expectedLiarDrift P xPrev yPrev k) (fun _ ↦ 1 / dt) y hi
    (fun k _ ↦ (((hasDerivAt_id (y k)).sub_const (yPrev k)).div_const dt).sub_const _)
  simpa only [psiVarTimeConsistent_def] using hd.const_mul (1 / (N : ℝ))

/-- Partial derivative of the Hamiltonian under variant time-consistent control
(`eq:var-time-con-prob`). -/
theorem hasDerivAt_discreteHamiltonian_varTimeConsistent {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {xPrev yPrev x xNext y : Fin N → ℝ} {i : Fin N}
    (hi : i ∈ Finset.univ.erase 0)
    (hPhi : HasDerivAt (fun u : ℝ ↦ P (x i) u * (u - x i)) dPhi (y i)) :
    HasDerivAt
      (fun u : ℝ ↦ discreteHamiltonian P (psiVarTimeConsistent P dt xPrev yPrev) ν xd x
        (backwardEulerAdjoint dt xd xNext) (Function.update y i u))
      (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / (N : ℝ)) *
          (((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) * (1 / dt)))) (y i) := by
  have hd := hasDerivAt_discreteHamiltonian_update (ν := ν) (xd := xd)
    (p := backwardEulerAdjoint dt xd xNext) hi hPhi
    (hasDerivAt_psiVarTimeConsistent_update P dt xPrev yPrev x y hi)
  convert hd using 1
  simp only [backwardEulerAdjoint_apply]; ring

/-- Stationarity condition for variant time-consistent control (`eq:control_likexi`, Table 2). -/
theorem varTimeConsistent_stationarity_iff {N : ℕ} [NeZero N] {P : ℝ → ℝ → ℝ}
    {ν xd dt dPhi : ℝ} {xPrev yPrev xNext y : Fin N → ℝ}
    (i : Fin N) (hdt : dt ≠ 0) (hν : 0 < ν) :
    -(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi -
        ν * ((1 / (N : ℝ)) *
          (((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) * (1 / dt))) = 0 ↔
      (y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i =
        -(dt ^ 2 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hνne : ν ≠ 0 := hν.ne'
  constructor
  · intro h
    calc
      (y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i
        = ((N : ℝ) * dt / ν) *
            (ν * ((1 / (N : ℝ)) *
              (((y i - yPrev i) / dt - expectedLiarDrift P xPrev yPrev i) * (1 / dt)))) := by
          field_simp [hN, hdt, hνne]
      _ = ((N : ℝ) * dt / ν) * (-(dt / (N : ℝ) ^ 2) * (xNext i - xd) * dPhi) := by
        congr 1; linarith
      _ = -(dt ^ 2 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi := by field_simp [hN, hdt, hνne]
  · intro h; rw [h]; field_simp [hN, hdt, hνne]; ring

/-- Large-regularisation limit `ν → ∞` for variant time-consistent control
(`ℓ(y) = y_i^{n-1} + Δt expectedLiarDrift`, Table 2). -/
theorem tendsto_varTimeConsistent_control_atTop {N : ℕ} [NeZero N] (P : ℝ → ℝ → ℝ)
    (dt xd dPhi : ℝ) (xPrev yPrev xNext : Fin N → ℝ) (i : Fin N) :
    Filter.Tendsto
      (fun ν : ℝ ↦ yPrev i + dt * expectedLiarDrift P xPrev yPrev i -
        (dt ^ 3 / (ν * (N : ℝ))) * (xNext i - xd) * dPhi)
      Filter.atTop (nhds (yPrev i + dt * expectedLiarDrift P xPrev yPrev i)) := by
  simpa only [mul_assoc] using
    tendsto_const_sub_mul_div_atTop
      (yPrev i + dt * expectedLiarDrift P xPrev yPrev i)
      (dt ^ 3) (N : ℝ) ((xNext i - xd) * dPhi)

/-! ### 4. Unconditional Non-Vacuity Witness -/

/-- Unconditional joint witness instantiating the Hegselmann–Krause interval invariance,
discrete Hamiltonian, classic-regularisation stationarity (`∂_{y_i} H = 0`), and
state-update Pontryagin costate derivative (`∂_{x_i} H = -adjointODE_rhs`) at a non-zero
costate `p = ![0, 1, -1]` on `N = 3`, `P(x, y) = 1 - x^2`, `Δt = 1/2`, `ν = 1`, and `x_d = 0`. -/
theorem microscopicOptimality_witness :
    ∃ (x y p : Fin 3 → ℝ),
      let P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
      let dt : ℝ := 1 / 2
      let ν : ℝ := 1
      let xd : ℝ := 0
      let xNext : Fin 3 → ℝ := liarEulerStep P dt x y
      let dPx1 : Fin 3 → Fin 3 → ℝ := fun k _ ↦ -2 * x k
      let dPx2 : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
      let dPy1 : Fin 3 → ℝ := fun k ↦ -2 * x k
      let dPsiX : Fin 3 → ℝ := fun _ ↦ 0
      (∀ i : Fin 3, x i ∈ opinionInterval) ∧
      (∀ i : Fin 3, y i ∈ opinionInterval) ∧
      (∀ i : Fin 3, x i + dt * hkVectorField P x i ∈ opinionInterval) ∧
      (∀ i ∈ Finset.univ.erase (0 : Fin 3),
        deriv (fun u : ℝ ↦ discreteHamiltonian P (psiClassic xd) ν xd x
            (backwardEulerAdjoint dt xd xNext) (Function.update y i u)) (y i) = 0 ∧
          y i ≠ 0) ∧
      p ≠ 0 ∧
      adjointCouplingTerm P p dPx1 dPx2 x 1 2 ≠ 0 ∧
      (∀ i ∈ Finset.univ.erase (0 : Fin 3),
        HasDerivAt (fun u : ℝ ↦
            discreteHamiltonian P (psiClassic xd) ν xd (Function.update x i u) p y)
          (-adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i) (x i) ∧
          adjointODE_rhs P ν xd x p y dPx1 dPx2 dPy1 dPsiX i ≠ 0) := by
  refine ⟨![0, 1 / 2, -1 / 2], ![0, -1 / 26, 1 / 26], ![0, 1, -1], ?_⟩
  dsimp only
  set P : ℝ → ℝ → ℝ := fun u _ ↦ 1 - u ^ 2
  set x : Fin 3 → ℝ := ![0, 1 / 2, -1 / 2]
  set y : Fin 3 → ℝ := ![0, -1 / 26, 1 / 26]
  set p : Fin 3 → ℝ := ![0, 1, -1]
  set xNext : Fin 3 → ℝ := liarEulerStep P (1 / 2) x y
  set dPx1 : Fin 3 → Fin 3 → ℝ := fun k _ ↦ -2 * x k
  set dPx2 : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
  set dPy1 : Fin 3 → ℝ := fun k ↦ -2 * x k
  set dPsiX : Fin 3 → ℝ := fun _ ↦ 0
  have hx : ∀ i : Fin 3, x i ∈ opinionInterval := by
    intro i; fin_cases i <;> simp [x] <;> norm_num
  have hy : ∀ i : Fin 3, y i ∈ opinionInterval := by
    intro i; fin_cases i <;> simp [y] <;> norm_num
  have hhk : ∀ i : Fin 3, x i + (1 / 2 : ℝ) * hkVectorField P x i ∈ opinionInterval := by
    refine hkEulerStep_mem_opinionInterval P (by norm_num) (by norm_num) hx ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [P, x] <;> norm_num
    · intro i
      fin_cases i
      · simp [P, x]
      · simp [P, x]
      · simp [P, x]; norm_num
  have hstat_all :
      ∀ i ∈ Finset.univ.erase (0 : Fin 3),
        deriv (fun u : ℝ ↦ discreteHamiltonian P (psiClassic 0) 1 0 x
            (backwardEulerAdjoint (1 / 2) 0 xNext) (Function.update y i u)) (y i) = 0 ∧
          y i ≠ 0 := by
    intro i hi
    have hstat :
        deriv (fun u : ℝ ↦ discreteHamiltonian P (psiClassic 0) 1 0 x
            (backwardEulerAdjoint (1 / 2) 0 xNext) (Function.update y i u)) (y i) = 0 ↔
          y i = 0 - ((1 / 2 : ℝ) / (1 * (3 : ℝ))) * (1 - (x i) ^ 2) * (xNext i - 0) :=
      classic_stateDependent_stationarity_iff (P_state := fun u ↦ 1 - u ^ 2) hi (by norm_num)
        (fun _ ↦ rfl)
    fin_cases i
    · simp at hi
    · rw [hstat]
      constructor <;>
        simp [xNext, liarEulerStep_of_ne_zero, P, x, y, Fin.sum_univ_three]
      norm_num
    · rw [hstat]
      constructor <;>
        simp [xNext, liarEulerStep_of_ne_zero, P, x, y, Fin.sum_univ_three]
      norm_num
  have hp : p ≠ 0 := by
    intro h
    have h1 : p 1 = 0 := congrFun h 1
    simp [p] at h1
  have hcoup : adjointCouplingTerm P p dPx1 dPx2 x 1 2 ≠ 0 := by
    simp [adjointCouplingTerm_def, P, x, p, dPx1, dPx2]
    norm_num
  refine ⟨hx, hy, hhk, hstat_all, hp, hcoup, ?_⟩
  intro i hi
  have hderiv :
      HasDerivAt (fun u : ℝ ↦
          discreteHamiltonian P (psiClassic 0) 1 0 (Function.update x i u) p y)
        (-adjointODE_rhs P 1 0 x p y dPx1 dPx2 dPy1 dPsiX i) (x i) :=
    hasDerivAt_discreteHamiltonian_state_update hi
      (fun j _ _ ↦ hasDerivAt_one_sub_sq (x i))
      (fun j _ _ ↦ hasDerivAt_const (x i) (P (x j) (x i)))
      (hasDerivAt_one_sub_sq (x i))
      (by
        refine (hasDerivAt_const (x i) (psiClassic 0 x y)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ ?_)
        simp [psiClassic_def])
  refine ⟨hderiv, ?_⟩
  have hS : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  fin_cases i
  · simp at hi
  · simp only [adjointODE_rhs_def, adjointCouplingTerm_def, P, x, y, p, dPx1, dPx2, dPy1, dPsiX,
      hS]
    rw [Finset.sum_pair (by decide)]
    norm_num [x, y, p]
  · simp only [adjointODE_rhs_def, adjointCouplingTerm_def, P, x, y, p, dPx1, dPx2, dPy1, dPsiX,
      hS]
    rw [Finset.sum_pair (by decide)]
    norm_num [x, y, p]

end Papers.arxiv_2512_11617
