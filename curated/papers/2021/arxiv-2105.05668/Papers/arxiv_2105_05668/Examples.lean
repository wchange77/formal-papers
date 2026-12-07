module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.ExplicitMethodsOneTwo
public import Papers.arxiv_2105_05668.ExplicitMethodsThree
public import Papers.arxiv_2105_05668.ExplicitMethodsFour
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Experiment Problem Formulations, Exact Benchmarks, and Witnesses

Formalization of the test problems, rescaled nonuniform stepsize pattern, empirical order
estimator, exact analytical benchmark solution in Section 4 (``,
`main.tex:1685-1996`) of Jalilian, Abdi, and Hojjati (`arXiv:2105.05668`), and joint
non-vacuity instantiations of Section 2 theorems on the explicit Section 3 methods, under standard
Lean axioms.

## Main declarations

- `rawStepSizes`, `rescaledStepSizes`, `rescaledGridPoint`, `rescaledNonuniformGrid`: rapidly
  varying stepsize sequence $h_{n+1} = \rho^{(-1)^n \sin(5\pi n / (X - x_0))} h_n$
  (`main.tex:1690-1695`) rescaled to span $[x_0, X]$, together with positivity, strict
  monotonicity, and `NonuniformGrid` extension.
- `observedOrderOfConvergence`: empirical order estimator
  $O_N = \log(\mathrm{ge}_1 / \mathrm{ge}_2) / \log(N_2 / N_1)$ (`main.tex:1701`).
- `linearTestRHS`, `linearTestSecondDeriv`, `linearTestExactSol`, `linearTestRHS_secondDeriv`,
  `linearTestExactSol_hasDerivAt`, `linearTestExactSol_hasSecondDerivAt`,
  `linearTestExactSol_contDiff`, `linearTestExactSol_initial`: Example 1 (`\eqref{eq:lin}`,
  `main.tex:1709-1740`), verification of $g = f'f$, $C^\infty$ regularity, and exact solution
  $y_1(x) = 3\sin x + 2\cos x$, $y_2(x) = \cos x - 5\sin x$.
- `brusselatorRHS`, `brusselatorInitial`, `brusselatorRHS_contDiff`: Example 2
  (`\eqref{eq:bruss}`, `main.tex:1826-1833`).
- `diffusedBrusselatorMOLRHS`, `diffusedBrusselatorMOLInitial`,
  `diffusedBrusselatorMOLRHS_contDiff`: Example 3 (`\eqref{eq:SBRUSS}`, `main.tex:1925-1948`),
  $2N$-dimensional method-of-lines semi-discretization on $[0, 1] \times [0, 10]$.
- Joint non-vacuity witnesses (`vsSdimsimOrderTwo_zeroStability_witness`,
  `vsSdimsimOrderTwo_linearTest_propagation_witness`, `vsSdimsimOrderThree_uniform_OC_witness`,
  `vsSdimsimOrderTwo_explicit_propagation_witness`,
  `vsSdimsimOrderTwo_explicit_propagation_inhabited`, `implicitOrderOne`,
  `implicitOrderOne_not_isExplicit`, `implicitOrderOne_smallStep_witness`,
  `implicitOrderOne_smallStep_inhabited`, `vsSdimsimOrderTwo_necessary_OC_witness`,
  `vsSdimsimOrderFour_uniform_LTE_witness`, `vsSdimsimOrderFour_uniform_LTE_inhabited`,
  `vsSdimsimOrderFour_rescaledGrid_orderConditions`): uniform non-degenerate instantiations and
  joint domain inhabitation lemmas for all Section 2 main theorems on explicit order-$2, 3, 4$
  methods, a genuinely implicit order-$1$ SGLM, and nonuniform grids.

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`):
  - Stepsize law & $O_N$ (`main.tex:1690-1706`): `rawStepSizes`, `rescaledStepSizes`,
    `rescaledGridPoint`, `rescaledNonuniformGrid`, `observedOrderOfConvergence`.
  - Example 1 `\eqref{eq:lin}` (`main.tex:1709-1740`): `linearTestRHS`, `linearTestSecondDeriv`,
    `linearTestRHS_secondDeriv`, `linearTestExactSol`, `linearTestExactSol_hasDerivAt`,
    `linearTestExactSol_hasSecondDerivAt`, `linearTestExactSol_contDiff`.
  - Example 2 `\eqref{eq:bruss}` (`main.tex:1826-1833`): `brusselatorRHS`, `brusselatorInitial`,
    `brusselatorRHS_contDiff`.
  - Example 3 `\eqref{eq:SBRUSS}` (`main.tex:1925-1948`): `diffusedBrusselatorMOLRHS`,
    `diffusedBrusselatorMOLInitial`, `diffusedBrusselatorMOLRHS_contDiff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_05668

/-! ### Rapidly Varying Stepsize Law and Empirical Order Estimator (`main.tex:1690-1706`) -/

/-- Unscaled stepsize sequence $h_0 = (X - x_0)/N$ and
$h_{n+1} = \rho^{(-1)^n \sin(5\pi n / (X - x_0))} h_n$ (`main.tex:1690-1693`). -/
noncomputable def rawStepSizes (x0 X base : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => (X - x0) / (N : ℝ)
  | n + 1 =>
    base ^ (((-1 : ℝ) ^ n) * Real.sin (5 * Real.pi * (n : ℝ) / (X - x0))) *
      rawStepSizes x0 X base N n

/-- Positivity of every unscaled stepsize when $x_0 < X$, $N \ge 1$, and $\rho > 0$. -/
theorem rawStepSizes_pos {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) : ∀ n : ℕ, 0 < rawStepSizes x0 X base N n
  | 0 => div_pos (sub_pos.mpr hx) (Nat.cast_pos.mpr hN)
  | n + 1 =>
    mul_pos (Real.rpow_pos_of_pos hbase _) (rawStepSizes_pos hx hN hbase n)

/-- Uniformly rescaled stepsizes $\tilde{h}_n = h_n (X - x_0) / \sum_{k=0}^{N-1} h_k$ so that
the grid spans $[x_0, X]$ (`main.tex:1694-1695`). -/
noncomputable def rescaledStepSizes (x0 X base : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  rawStepSizes x0 X base N (n : ℕ) * (X - x0) /
    ∑ k : Fin N, rawStepSizes x0 X base N (k : ℕ)

/-- Positivity of every rescaled stepsize when $x_0 < X$, $N \ge 1$, and $\rho > 0$. -/
theorem rescaledStepSizes_pos {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) (n : Fin N) : 0 < rescaledStepSizes x0 X base N n := by
  have hnum : 0 < rawStepSizes x0 X base N (n : ℕ) * (X - x0) :=
    mul_pos (rawStepSizes_pos hx hN hbase (n : ℕ)) (sub_pos.mpr hx)
  have hden : 0 < ∑ k : Fin N, rawStepSizes x0 X base N (k : ℕ) := by
    refine Finset.sum_pos (fun k _ ↦ rawStepSizes_pos hx hN hbase (k : ℕ)) ?_
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hN⟩⟩
  exact div_pos hnum hden

/-- Partial-sum grid nodes $x_k = x_0 + \sum_{j < k} \tilde{h}_j$ for $k \in \{0, \dots, N\}$
(`main.tex:1694-1695`). -/
noncomputable def rescaledGridPoint (x0 X base : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  x0 + ∑ j ∈ Finset.filter (fun i : Fin N ↦ (i : ℕ) < (k : ℕ)) Finset.univ,
    rescaledStepSizes x0 X base N j

/-- Initial grid point $x_0$ of `rescaledGridPoint`. -/
theorem rescaledGridPoint_zero (x0 X base : ℝ) (N : ℕ) :
    rescaledGridPoint x0 X base N 0 = x0 := by
  simp [rescaledGridPoint]

/-- Terminal grid point $x_N = X$ of `rescaledGridPoint` (`main.tex:1695`). -/
theorem rescaledGridPoint_last {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) :
    rescaledGridPoint x0 X base N ⟨N, Nat.lt_succ_self N⟩ = X := by
  have hall : Finset.filter (fun i : Fin N ↦ (i : ℕ) < N) Finset.univ = Finset.univ := by
    ext i; simp
  rw [rescaledGridPoint, hall]
  have hsum : ∑ j : Fin N, rescaledStepSizes x0 X base N j = X - x0 := by
    simp only [rescaledStepSizes, div_eq_mul_inv, ← Finset.sum_mul]
    have hden : ∑ k : Fin N, rawStepSizes x0 X base N (k : ℕ) ≠ 0 := by
      refine ne_of_gt (Finset.sum_pos (fun k _ ↦ rawStepSizes_pos hx hN hbase (k : ℕ)) ?_)
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, hN⟩⟩
    field_simp [hden]
  rw [hsum]
  ring

/-- Strict monotonicity of `rescaledGridPoint` when $x_0 < X$, $N \ge 1$, and $\rho > 0$. -/
theorem rescaledGridPoint_strictMono {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) : StrictMono (rescaledGridPoint x0 X base N) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have hsplit : Finset.filter (fun i : Fin N ↦ (i : ℕ) < (k.succ : ℕ)) Finset.univ =
      insert ⟨(k : ℕ), k.isLt⟩
        (Finset.filter (fun i : Fin N ↦ (i : ℕ) < (k.castSucc : ℕ)) Finset.univ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : (⟨(k : ℕ), k.isLt⟩ : Fin N) ∉
      Finset.filter (fun i : Fin N ↦ (i : ℕ) < (k.castSucc : ℕ)) Finset.univ := by
    simp
  simp only [rescaledGridPoint, hsplit, Finset.sum_insert hnotmem]
  have hpos := rescaledStepSizes_pos hx hN hbase ⟨(k : ℕ), k.isLt⟩
  linarith

/-- Empirical order of convergence $O_N := \log(\mathrm{ge}_1 / \mathrm{ge}_2) / \log(N_2 / N_1)$
(`main.tex:1701`). -/
noncomputable def observedOrderOfConvergence (ge1 ge2 N1 N2 : ℝ) : ℝ :=
  Real.log (ge1 / ge2) / Real.log (N2 / N1)

/-! ### Example 1: Linear Nonstiff ODE System `\eqref{eq:lin}` (`main.tex:1709-1740`) -/

/-- Right-hand side $f(y_1, y_2) = (y_1 + y_2, -2 y_1 - y_2)^T$ of Example 1 `\eqref{eq:lin}`
(`main.tex:1709-1725`). -/
def linearTestRHS (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 0 + y 1, -2 * y 0 - y 1]

/-- Second derivative $g(y) = f'(y) f(y) = -y$ for `\eqref{eq:lin}` since
$\begin{pmatrix} 1 & 1 \\ -2 & -1 \end{pmatrix}^2 = -I_2$. -/
def linearTestSecondDeriv (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-y 0, -y 1]

/-- Exact analytical solution $y_1(x) = 3\sin x + 2\cos x$, $y_2(x) = \cos x - 5\sin x$ of
`\eqref{eq:lin}` (`main.tex:1739`). -/
noncomputable def linearTestExactSol (x : ℝ) : Fin 2 → ℝ :=
  ![3 * Real.sin x + 2 * Real.cos x, Real.cos x - 5 * Real.sin x]

/-- Initial condition $y(0) = (2, 1)^T$ of `linearTestExactSol` (`main.tex:1726-1735`). -/
theorem linearTestExactSol_initial :
    linearTestExactSol 0 = ![2, 1] := by
  ext i
  fin_cases i <;> simp [linearTestExactSol]

/-- Componentwise derivative verification that `linearTestExactSol` solves `\eqref{eq:lin}`
(`main.tex:1709-1740`) for every $x \in \mathbb{R}$. -/
theorem linearTestExactSol_hasDerivAt (x : ℝ) (i : Fin 2) :
    HasDerivAt (fun t ↦ linearTestExactSol t i) (linearTestRHS (linearTestExactSol x) i) x := by
  fin_cases i
  · have h1 := ((Real.hasDerivAt_sin x).const_mul 3).add ((Real.hasDerivAt_cos x).const_mul 2)
    convert h1 using 1
    · funext t; simp [linearTestExactSol]
    · simp [linearTestExactSol, linearTestRHS]; ring
  · have h2 := (Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul 5)
    convert h2 using 1
    · funext t; simp [linearTestExactSol]
    · simp [linearTestExactSol, linearTestRHS]; ring

/-- Componentwise second-derivative verification that `linearTestExactSol` satisfies
$y''(x) = g(y(x))$ for `\eqref{eq:lin}` at every $x \in \mathbb{R}$. -/
theorem linearTestExactSol_hasSecondDerivAt (x : ℝ) (i : Fin 2) :
    HasDerivAt (fun t ↦ linearTestRHS (linearTestExactSol t) i)
      (linearTestSecondDeriv (linearTestExactSol x) i) x := by
  fin_cases i
  · have h1 := (((Real.hasDerivAt_sin x).const_mul 3).add
      ((Real.hasDerivAt_cos x).const_mul 2)).add
      ((Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul 5))
    convert h1 using 1
    · funext t; simp [linearTestExactSol, linearTestRHS]
    · simp [linearTestExactSol, linearTestSecondDeriv]; ring
  · have h2 := ((((Real.hasDerivAt_sin x).const_mul 3).add
      ((Real.hasDerivAt_cos x).const_mul 2)).const_mul (-2)).sub
      ((Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul 5))
    convert h2 using 1
    · funext t; simp [linearTestExactSol, linearTestRHS]
    · simp [linearTestExactSol, linearTestSecondDeriv]; ring

/-! ### Example 2: Brusselator ODE System `\eqref{eq:bruss}` (`main.tex:1826-1833`) -/

/-- Right-hand side $f(y_1, y_2) = (1 + y_1^2 y_2 - 4 y_1, 3 y_1 - y_1^2 y_2)^T$ of the
Brusselator system `\eqref{eq:bruss}` (`main.tex:1829-1830`). -/
def brusselatorRHS (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + y 0 ^ 2 * y 1 - 4 * y 0, 3 * y 0 - y 0 ^ 2 * y 1]

/-- Initial condition $y(0) = (3/2, 3)^T$ for `\eqref{eq:bruss}` (`main.tex:1829-1830`). -/
noncomputable def brusselatorInitial : Fin 2 → ℝ :=
  ![3 / 2, 3]

/-! ### Example 3: Diffused Brusselator MOL System `\eqref{eq:SBRUSS}` (`main.tex:1925-1948`) -/

/-- Method-of-lines $2N$-dimensional ODE right-hand side (`main.tex:1942-1945`) for the diffused
Brusselator `\eqref{eq:SBRUSS}` on $N$ interior spatial grid points $x_i = i / (N + 1)$ with
$\Delta x = 1 / (N + 1)$, $A = 1$, $B = 3$, $\alpha = 1/50$, and Dirichlet boundary values
$u_0 = u_{N+1} = 1$, $v_0 = v_{N+1} = 3$ (components $0 \dots N-1$ hold $u_1 \dots u_N$,
components $N \dots 2N-1$ hold $v_1 \dots v_N$). -/
noncomputable def diffusedBrusselatorMOLRHS (N : ℕ) (state : Fin (2 * N) → ℝ) :
    Fin (2 * N) → ℝ :=
  fun k ↦
    let dx : ℝ := 1 / ((N : ℝ) + 1)
    let coeff : ℝ := (1 / 50 : ℝ) / dx ^ 2
    if hk : (k : ℕ) < N then
      let i : ℕ := (k : ℕ)
      let ui : ℝ := state ⟨i, by omega⟩
      let vi : ℝ := state ⟨N + i, by omega⟩
      let uLeft : ℝ := if hi : 0 < i then state ⟨i - 1, by omega⟩ else 1
      let uRight : ℝ := if hi : i + 1 < N then state ⟨i + 1, by omega⟩ else 1
      1 + ui ^ 2 * vi - 4 * ui + coeff * (uLeft - 2 * ui + uRight)
    else
      let i : ℕ := (k : ℕ) - N
      let ui : ℝ := state ⟨i, by omega⟩
      let vi : ℝ := state ⟨N + i, by omega⟩
      let vLeft : ℝ := if hi : 0 < i then state ⟨N + (i - 1), by omega⟩ else 3
      let vRight : ℝ := if hi : i + 1 < N then state ⟨N + (i + 1), by omega⟩ else 3
      3 * ui - ui ^ 2 * vi + coeff * (vLeft - 2 * vi + vRight)

/-- Method-of-lines initial state $u_i(0) = 1 + \sin(2\pi i / (N + 1))$, $v_i(0) = 3$ for
$i = 1, \dots, N$ (`main.tex:1946-1947`). -/
noncomputable def diffusedBrusselatorMOLInitial (N : ℕ) : Fin (2 * N) → ℝ :=
  fun k ↦
    if (k : ℕ) < N then
      let idx : ℝ := ((k : ℕ) + 1 : ℝ)
      1 + Real.sin (2 * Real.pi * idx / ((N : ℝ) + 1))
    else
      3

/-- Nonuniform grid extending `rescaledGridPoint` to all $k \in \mathbb{Z}$ (`main.tex:245-254`,
`1690-1695`) by constant step $\tilde{h}_0$ outside $\{0, \dots, N\}$. -/
noncomputable def rescaledNonuniformGrid (x0 X base : ℝ) (N : ℕ) (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) : NonuniformGrid where
  point k :=
    if hk0 : k ≤ 0 then
      x0 + (k : ℝ) * rescaledStepSizes x0 X base N ⟨0, hN⟩
    else if hkN : k ≤ N then
      rescaledGridPoint x0 X base N ⟨k.toNat, by omega⟩
    else
      X + ((k : ℝ) - (N : ℝ)) * rescaledStepSizes x0 X base N ⟨0, hN⟩
  strictMono := by
    refine strictMono_int_of_lt_succ fun k ↦ ?_
    set h0 := rescaledStepSizes x0 X base N ⟨0, hN⟩
    have hh0 : 0 < h0 := rescaledStepSizes_pos hx hN hbase ⟨0, hN⟩
    by_cases hk_neg : k < 0
    · have hk0 : k ≤ 0 := hk_neg.le
      rw [dite_eq_left hk0]
      by_cases hk1 : k = -1
      · subst hk1
        have hk10 : (-1 + 1 : ℤ) ≤ 0 := by omega
        rw [dite_eq_left hk10]
        push_cast; linarith
      · have hk1_le : k + 1 ≤ 0 := by omega
        rw [dite_eq_left hk1_le]
        push_cast; linarith
    · have hk_nonneg : 0 ≤ k := not_lt.mp hk_neg
      have hk1_pos : ¬ k + 1 ≤ 0 := by omega
      by_cases hk_lt : k < N
      · have hk1_le : k + 1 ≤ N := by omega
        rw [dite_eq_right hk1_pos, dite_eq_left hk1_le]
        by_cases hk_zero : k = 0
        · subst hk_zero
          have h0le : (0 : ℤ) ≤ 0 := le_rfl
          rw [dite_eq_left h0le]
          simp only [Int.cast_zero, zero_mul, add_zero]
          have h0eq : x0 = rescaledGridPoint x0 X base N 0 :=
            (rescaledGridPoint_zero x0 X base N).symm
          conv_lhs => rw [h0eq]
          exact rescaledGridPoint_strictMono hx hN hbase (Fin.mk_lt_mk.mpr (by simp))
        · have hk_not_le : ¬ k ≤ 0 := by omega
          rw [dite_eq_right hk_not_le, dite_eq_left hk_lt.le]
          exact rescaledGridPoint_strictMono hx hN hbase (Fin.mk_lt_mk.mpr (by omega))
      · have hk_ge : (N : ℤ) ≤ k := not_lt.mp hk_lt
        have hk1_not : ¬ k + 1 ≤ N := by omega
        rw [dite_eq_right hk1_pos, dite_eq_right hk1_not]
        by_cases hk_eqN : k = N
        · subst hk_eqN
          have hN_not_le0 : ¬ (N : ℤ) ≤ 0 := by omega
          have hN_le_N : (N : ℤ) ≤ N := le_rfl
          rw [dite_eq_right hN_not_le0, dite_eq_left hN_le_N]
          have hfin : (⟨((N : ℤ)).toNat, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
            Fin.ext (Int.toNat_natCast N)
          rw [hfin, rescaledGridPoint_last hx hN hbase]
          push_cast; linarith
        · have hk_gtN : (N : ℤ) < k := lt_of_le_of_ne hk_ge (Ne.symm hk_eqN)
          have hk_not0 : ¬ k ≤ 0 := by omega
          have hk_notN : ¬ k ≤ N := by omega
          rw [dite_eq_right hk_not0, dite_eq_right hk_notN]
          push_cast; linarith

/-- Initial node $x_0$ of `rescaledNonuniformGrid`. -/
theorem rescaledNonuniformGrid_point_zero {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) :
    (rescaledNonuniformGrid x0 X base N hx hN hbase).point 0 = x0 := by
  dsimp only [rescaledNonuniformGrid]
  have h0le : (0 : ℤ) ≤ 0 := le_rfl
  rw [dite_eq_left h0le]
  simp

/-- Terminal node $x_N = X$ of `rescaledNonuniformGrid` (`main.tex:1695`). -/
theorem rescaledNonuniformGrid_point_last {x0 X base : ℝ} {N : ℕ} (hx : x0 < X) (hN : 0 < N)
    (hbase : 0 < base) :
    (rescaledNonuniformGrid x0 X base N hx hN hbase).point N = X := by
  dsimp only [rescaledNonuniformGrid]
  have h1 : ¬ (N : ℤ) ≤ 0 := by omega
  have h2 : (N : ℤ) ≤ N := le_rfl
  rw [dite_eq_right h1, dite_eq_left h2]
  have hfin : (⟨(N : ℤ).toNat, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
    Fin.ext (Int.toNat_natCast N)
  rw [hfin]
  exact rescaledGridPoint_last hx hN hbase

/-- Smoothness ($C^\infty$) of every component of `linearTestExactSol`. -/
theorem linearTestExactSol_contDiff (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ linearTestExactSol x i) := by
  fin_cases i
  · exact (contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)
  · exact Real.contDiff_cos.sub (contDiff_const.mul Real.contDiff_sin)

private noncomputable def linearTestCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := linearTestRHS
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [linearTestRHS] <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [linearTestRHS] <;> ring }

private lemma linearTestCLM_apply (y : Fin 2 → ℝ) :
    linearTestCLM y = linearTestRHS y := rfl

/-- Exact Fréchet differentiability of `linearTestRHS`. -/
theorem linearTestRHS_differentiable : Differentiable ℝ linearTestRHS := by
  intro y
  exact linearTestCLM.differentiableAt

/-- Smoothness ($C^\infty$) of `linearTestRHS`. -/
theorem linearTestRHS_contDiff : ContDiff ℝ (⊤ : ℕ∞) linearTestRHS :=
  linearTestCLM.contDiff

/-- Exact second-derivative vector field identity
$g(y) = f'(y) f(y) = -y = \mathrm{linearTestSecondDeriv}(y)$ for `\eqref{eq:lin}`. -/
theorem linearTestRHS_secondDeriv (y : Fin 2 → ℝ) :
    secondDerivVectorField linearTestRHS y = linearTestSecondDeriv y := by
  rw [secondDerivVectorField_apply, show fderiv ℝ linearTestRHS y = linearTestCLM from
    linearTestCLM.hasFDerivAt.fderiv, linearTestCLM_apply]
  ext i
  fin_cases i <;> simp [linearTestRHS, linearTestSecondDeriv] <;> ring

/-- Direct connection between `iteratedDeriv 2` on `linearTestExactSol`,
`iteratedDeriv_two_eq_secondDerivVectorField`, and `linearTestSecondDeriv`. -/
theorem linearTestExactSol_iteratedDeriv_two (x : ℝ) :
    iteratedDeriv 2 linearTestExactSol x = linearTestSecondDeriv (linearTestExactSol x) := by
  have hsol : ∀ t : ℝ, HasDerivAt linearTestExactSol (linearTestRHS (linearTestExactSol t)) t := by
    intro t
    have hfd := (hasFDerivAt_pi.mpr fun i ↦
      (linearTestExactSol_hasDerivAt t i).hasFDerivAt).hasDerivAt
    simpa [ContinuousLinearMap.pi_apply] using hfd
  rw [iteratedDeriv_two_eq_secondDerivVectorField linearTestRHS_differentiable hsol x,
    linearTestRHS_secondDeriv]

private lemma contDiff_coord {m : ℕ} (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin m → ℝ ↦ x i) :=
  contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i

/-- Smoothness ($C^\infty$) of the Brusselator right-hand side `brusselatorRHS`
(`\eqref{eq:bruss}`). -/
theorem brusselatorRHS_contDiff : ContDiff ℝ (⊤ : ℕ∞) brusselatorRHS := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_const.add (((contDiff_coord (0 : Fin 2)).pow 2).mul
      (contDiff_coord (1 : Fin 2)))).sub (contDiff_const.mul (contDiff_coord (0 : Fin 2))))
  · exact ((contDiff_const.mul (contDiff_coord (0 : Fin 2))).sub
      (((contDiff_coord (0 : Fin 2)).pow 2).mul (contDiff_coord (1 : Fin 2))))

/-- Smoothness ($C^\infty$) of the $2N$-dimensional diffused Brusselator method-of-lines right-hand
side `diffusedBrusselatorMOLRHS N` (`\eqref{eq:SBRUSS}`). -/
theorem diffusedBrusselatorMOLRHS_contDiff (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (diffusedBrusselatorMOLRHS N) := by
  rw [contDiff_pi]
  intro k
  dsimp only [diffusedBrusselatorMOLRHS]
  by_cases hk : (k : ℕ) < N
  · simp only [dite_eq_left hk]
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun state : Fin (2 * N) → ℝ ↦ state ⟨(k : ℕ), by omega⟩) :=
      contDiff_coord _
    have hv : ContDiff ℝ (⊤ : ℕ∞)
        (fun state : Fin (2 * N) → ℝ ↦ state ⟨N + (k : ℕ), by omega⟩) :=
      contDiff_coord _
    have huL : ContDiff ℝ (⊤ : ℕ∞) (fun state : Fin (2 * N) → ℝ ↦
        if hi : 0 < (k : ℕ) then state ⟨(k : ℕ) - 1, by omega⟩ else 1) := by
      by_cases hi : 0 < (k : ℕ)
      · simp only [dite_eq_left hi]; exact contDiff_coord _
      · simp only [dite_eq_right hi]; exact contDiff_const
    have huR : ContDiff ℝ (⊤ : ℕ∞) (fun state : Fin (2 * N) → ℝ ↦
        if hi : (k : ℕ) + 1 < N then state ⟨(k : ℕ) + 1, by omega⟩ else 1) := by
      by_cases hi : (k : ℕ) + 1 < N
      · simp only [dite_eq_left hi]; exact contDiff_coord _
      · simp only [dite_eq_right hi]; exact contDiff_const
    exact ((contDiff_const.add ((hu.pow 2).mul hv)).sub (contDiff_const.mul hu)).add
      (contDiff_const.mul ((huL.sub (contDiff_const.mul hu)).add huR))
  · simp only [dite_eq_right hk]
    have hu : ContDiff ℝ (⊤ : ℕ∞)
        (fun state : Fin (2 * N) → ℝ ↦ state ⟨(k : ℕ) - N, by omega⟩) :=
      contDiff_coord _
    have hv : ContDiff ℝ (⊤ : ℕ∞)
        (fun state : Fin (2 * N) → ℝ ↦ state ⟨N + ((k : ℕ) - N), by omega⟩) :=
      contDiff_coord _
    have hvL : ContDiff ℝ (⊤ : ℕ∞) (fun state : Fin (2 * N) → ℝ ↦
        if hi : 0 < (k : ℕ) - N then state ⟨N + ((k : ℕ) - N - 1), by omega⟩ else 3) := by
      by_cases hi : 0 < (k : ℕ) - N
      · simp only [dite_eq_left hi]; exact contDiff_coord _
      · simp only [dite_eq_right hi]; exact contDiff_const
    have hvR : ContDiff ℝ (⊤ : ℕ∞) (fun state : Fin (2 * N) → ℝ ↦
        if hi : (k : ℕ) - N + 1 < N then state ⟨N + ((k : ℕ) - N + 1), by omega⟩ else 3) := by
      by_cases hi : (k : ℕ) - N + 1 < N
      · simp only [dite_eq_left hi]; exact contDiff_coord _
      · simp only [dite_eq_right hi]; exact contDiff_const
    exact ((contDiff_const.mul hu).sub ((hu.pow 2).mul hv)).add
      (contDiff_const.mul ((hvL.sub (contDiff_const.mul hv)).add hvR))

/-! ### Joint Non-Vacuity Witnesses Connecting Sections 2, 3, and 4 -/

/-- Joint non-vacuity witness for `VSSDIMSIM.HasRankOneV.zero_rhs_iter_eq`: applying
`vsSdimsimOrderTwo` with nonconstant step ratios $\sigma_k = [(k+1)/(k+2)]$ to $y' = 0$ from
$y^{[0]} = [3, -5]^T$ collapses $y^{[n+1]}$ to $e v_2^T y^{[0]}$ for every $n \in \mathbb{N}$. -/
theorem vsSdimsimOrderTwo_zeroStability_witness (n : ℕ) :
    let σ : ℕ → Fin 1 → ℝ := fun k _ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)
    let y : ℕ → Fin 2 → ℝ :=
      Nat.rec ![3, -5] (fun k prev ↦ vsSdimsimOrderTwo.V (σ k) *ᵥ prev)
    y (n + 1) = Matrix.vecMulVec (fun _ : Fin 2 ↦ 1) vsSdimsimOrderTwoWeight *ᵥ ![3, -5] :=
  vsSdimsimOrderTwo_hasRankOneV.zero_rhs_iter_eq _ _ (fun _ ↦ rfl) n

/-- Joint non-vacuity witness for `VSSDIMSIM.linearTest_output_eq_propagationMatrix_mulVec`:
on `vsSdimsimOrderTwo` at $z = -1$, nonunit ratio $\sigma = [3/2]$, and input $y^{[n]} = [2, -1]^T$,
the stage stability pencil has unit determinant ($= 1$) and the explicit step yields
$y^{[n+1]} = M(-1; [3/2]) y^{[n]}$. -/
theorem vsSdimsimOrderTwo_linearTest_propagation_witness :
    let z : ℂ := -1
    let σ : Fin 1 → ℝ := fun _ ↦ 3 / 2
    let yIn : Fin 2 → ℂ := ![2, -1]
    let A := (vsSdimsimOrderTwo.A σ).map Complex.ofReal
    let Abar := (vsSdimsimOrderTwo.Abar σ).map Complex.ofReal
    let U := (vsSdimsimOrderTwo.U σ).map Complex.ofReal
    let B := (vsSdimsimOrderTwo.B σ).map Complex.ofReal
    let Bbar := (vsSdimsimOrderTwo.Bbar σ).map Complex.ofReal
    let V := (vsSdimsimOrderTwo.V σ).map Complex.ofReal
    let Y0 : ℂ := (U *ᵥ yIn) 0
    let Y1 : ℂ := z * (A 1 0 * Y0) + z ^ 2 * (Abar 1 0 * Y0) + (U *ᵥ yIn) 1
    let Y : Fin 2 → ℂ := ![Y0, Y1]
    let yOut : Fin 2 → ℂ := z • (B *ᵥ Y) + z ^ 2 • (Bbar *ᵥ Y) + V *ᵥ yIn
    IsUnit (vsSdimsimOrderTwo.stageStabilityPencil z σ).det ∧
      yOut = vsSdimsimOrderTwo.propagationMatrix z σ *ᵥ yIn := by
  dsimp only
  have hdet1 : (vsSdimsimOrderTwo.stageStabilityPencil (-1) (fun _ ↦ 3 / 2)).det = 1 := by
    rw [VSSDIMSIM.stageStabilityPencil_def, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, vsSdimsimOrderTwo_A_apply, vsSdimsimOrderTwo_Abar_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hunit : IsUnit (vsSdimsimOrderTwo.stageStabilityPencil (-1) (fun _ ↦ 3 / 2)).det := by
    rw [hdet1]; exact isUnit_one
  refine ⟨hunit, ?_⟩
  refine vsSdimsimOrderTwo.linearTest_output_eq_propagationMatrix_mulVec (-1) (fun _ ↦ 3 / 2)
    ![2, -1] _ _ hunit ?_ rfl
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Joint non-vacuity witness for `thm_OC_sufficient_uniform`: instantiating the uniform
order-condition sufficiency theorem on the explicit order-$3$ method `vsSdimsimOrderThree`,
nonunit ratio vector $\sigma = [2, 1/2]$, and the first component of the linear test benchmark
solution `linearTestExactSol`. -/
theorem vsSdimsimOrderThree_uniform_OC_witness :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = 0 → G.stepRatioVec 2 n = ![2, 1 / 2] → G.stepSize n ≤ 1 →
          ‖stageDefect vsSdimsimOrderThree G 1 (fun t ↦ linearTestExactSol t 0) n‖ ≤
              C * G.stepSize n ^ 3 ∧
            ‖outputDefect vsSdimsimOrderThree G 1 (fun t ↦ linearTestExactSol t 0) n‖ ≤
              C * G.stepSize n ^ 3 := by
  have hy : ContDiff ℝ (max 2 (3 + 1)) (fun t ↦ linearTestExactSol t 0) :=
    (linearTestExactSol_contDiff 0).of_le (by simp)
  have hord := vsSdimsimOrderThree_satisfiesOrderConditions (σ := ![2, 1 / 2])
    (by simp) (by norm_num) (by norm_num)
  have hoc := (vsSdimsimOrderThree.cor_OC_Matrix 3 1 ![2, 1 / 2]).mp hord
  exact thm_OC_sufficient_uniform vsSdimsimOrderThree 1 0 ![2, 1 / 2] hy hoc

private noncomputable def negIdScalarCLM : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  -ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

private lemma negIdScalarCLM_apply (u : Fin 1 → ℝ) : negIdScalarCLM u = fun _ ↦ -u 0 := by
  ext i
  rw [Fin.eq_zero i]
  simp [negIdScalarCLM]

private lemma negId_differentiable :
    Differentiable ℝ (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) := by
  have hf_eq : (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) = negIdScalarCLM := by
    ext u i; exact (congr_fun (negIdScalarCLM_apply u) i).symm
  rw [hf_eq]
  exact negIdScalarCLM.differentiable

private lemma negId_lipschitz :
    ∀ u v : Fin 1 → ℝ,
      ‖(fun _ : Fin 1 ↦ -u 0) - (fun _ : Fin 1 ↦ -v 0)‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h0 := norm_le_pi_norm (u - v) 0
  simp only [Pi.sub_apply, Real.norm_eq_abs, neg_sub_neg] at h0 ⊢
  rwa [abs_sub_comm] at h0

private lemma negId_secondDeriv_eq :
    secondDerivVectorField (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) = id := by
  have hf_eq : (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) = negIdScalarCLM := by
    ext u i; exact (congr_fun (negIdScalarCLM_apply u) i).symm
  ext u i
  rw [Fin.eq_zero i]
  have hfd : fderiv ℝ (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) u = negIdScalarCLM := by
    rw [hf_eq]; exact negIdScalarCLM.hasFDerivAt.fderiv
  simp only [secondDerivVectorField_apply, hfd, negIdScalarCLM_apply, neg_neg, id_eq]

private lemma negId_secondDeriv_lipschitz :
    ∀ u v : Fin 1 → ℝ,
      ‖secondDerivVectorField (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) u -
        secondDerivVectorField (fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) v‖ ≤
        1 * ‖u - v‖ := fun u v ↦ by
  rw [negId_secondDeriv_eq, one_mul]; exact le_rfl

private lemma negExp_ode (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t))
      ((fun (u : Fin 1 → ℝ) (_ : Fin 1) ↦ -u 0) (fun _ ↦ Real.exp (-x)) 0) x := by
  simpa using (hasDerivAt_neg x).exp

private noncomputable def exampleRatioGridStep {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) : ℝ :=
  if _ : k < 0 then
    if hi : (-k - 1).toNat < ρ then σ ⟨(-k - 1).toNat, hi⟩ * h else h
  else h

private lemma exampleRatioGridStep_pos {ρ : ℕ} {σ : Fin ρ → ℝ} (hσ : ∀ i : Fin ρ, 0 < σ i)
    {h : ℝ} (hh : 0 < h) (k : ℤ) : 0 < exampleRatioGridStep σ h k := by
  unfold exampleRatioGridStep
  split_ifs with _ hi
  · exact mul_pos (hσ _) hh
  · exact hh
  · exact hh

private noncomputable def exampleRatioGridPoint {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ∑ j ∈ Finset.range k.toNat, exampleRatioGridStep σ h j
  else -∑ j ∈ Finset.range (-k).toNat, exampleRatioGridStep σ h (-((j : ℤ) + 1))

private lemma exampleRatioGridPoint_succ_sub {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (k : ℤ) :
    exampleRatioGridPoint σ h (k + 1) - exampleRatioGridPoint σ h k =
      exampleRatioGridStep σ h k := by
  unfold exampleRatioGridPoint
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    rw [ite_eq_left hk1, ite_eq_left hk]
    have hnat : (k + 1).toNat = k.toNat + 1 := by omega
    rw [hnat, Finset.sum_range_succ, Int.toNat_of_nonneg hk]; ring
  · by_cases hk1 : k = -1
    · subst hk1; simp [exampleRatioGridStep]
    · have hk1_neg : ¬ 0 ≤ k + 1 := by omega
      rw [ite_eq_right hk1_neg, ite_eq_right hk]
      have hnat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hnat, Finset.sum_range_succ]
      have hidx : -((((-(k + 1)).toNat : ℕ) : ℤ) + 1) = k := by omega
      rw [hidx]; ring

private noncomputable def exampleRatioGrid {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ)
    (hh : 0 < h) (hσ : ∀ i : Fin ρ, 0 < σ i) : NonuniformGrid where
  point k := x₀ + exampleRatioGridPoint σ h k
  strictMono := strictMono_int_of_lt_succ fun k ↦ by
    have hdiff := exampleRatioGridPoint_succ_sub σ h k
    linarith [exampleRatioGridStep_pos hσ hh k]

private lemma exampleRatioGrid_point_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ)
    (hh : 0 < h) (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (exampleRatioGrid x₀ σ h hh hσ).point 0 = x₀ := by
  change x₀ + exampleRatioGridPoint σ h 0 = x₀
  simp [exampleRatioGridPoint]

private lemma exampleRatioGridStep_neg_succ {ρ : ℕ} (σ : Fin ρ → ℝ) (h : ℝ) (i : Fin ρ) :
    exampleRatioGridStep σ h (-((i : ℤ) + 1)) = σ i * h := by
  unfold exampleRatioGridStep
  split_ifs with h1 h2
  · have hnat : (-(-((i : ℤ) + 1)) - 1).toNat = (i : ℕ) := by omega
    congr 2; exact Fin.ext hnat
  · exfalso; exact h2 (by omega)
  · exfalso; exact h1 (by omega)

private lemma exampleRatioGrid_stepSize_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ)
    (hh : 0 < h) (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (exampleRatioGrid x₀ σ h hh hσ).stepSize 0 = h := by
  rw [NonuniformGrid.stepSize_def]
  change (x₀ + exampleRatioGridPoint σ h (0 + 1)) - (x₀ + exampleRatioGridPoint σ h 0) = h
  have hr := exampleRatioGridPoint_succ_sub σ h 0
  have hstep : exampleRatioGridStep σ h 0 = h := by simp [exampleRatioGridStep]
  linarith

private lemma exampleRatioGrid_stepRatioVec_zero {ρ : ℕ} (x₀ : ℝ) (σ : Fin ρ → ℝ) (h : ℝ)
    (hh : 0 < h) (hσ : ∀ i : Fin ρ, 0 < σ i) :
    (exampleRatioGrid x₀ σ h hh hσ).stepRatioVec ρ 0 = σ := by
  ext i
  rw [NonuniformGrid.stepRatioVec_apply, NonuniformGrid.stepRatio_def,
    exampleRatioGrid_stepSize_zero, NonuniformGrid.stepSize_def]
  change ((x₀ + exampleRatioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ) + 1)) -
      (x₀ + exampleRatioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ)))) / h = σ i
  have hsub : (x₀ + exampleRatioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ) + 1)) -
      (x₀ + exampleRatioGridPoint σ h (0 - ((i : ℕ) + 1 : ℕ))) =
      exampleRatioGridPoint σ h (-((i : ℤ) + 1) + 1) -
        exampleRatioGridPoint σ h (-((i : ℤ) + 1)) := by
    have h1 : (0 : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) + 1 = -((i : ℤ) + 1) + 1 := by omega
    have h2 : (0 : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) = -((i : ℤ) + 1) := by omega
    rw [h1, h2]; ring
  rw [hsub, exampleRatioGridPoint_succ_sub, exampleRatioGridStep_neg_succ,
    mul_div_cancel_right₀ _ hh.ne']

/-- Uniform joint non-vacuity witness for `thm_OC_explicit_stage_output_order`: applying
`vsSdimsimOrderTwo` at $x_0 = 0$ and $\sigma = [3/2]$ to $y'(x) = -y(x)$, $y(x) = e^{-x}$
with input bound $K_{\mathrm{in}} = 1 > 0$ yields uniform constants $K_{\mathrm{stage}},
K_{\mathrm{out}}$ across all nonuniform grids and steps with $h_n \le 1$. -/
theorem vsSdimsimOrderTwo_explicit_propagation_witness :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let σ : Fin 1 → ℝ := ![(3 : ℝ) / 2]
    let g := secondDerivVectorField f
    ∃ Kstage Kout : ℝ, 0 ≤ Kstage ∧ 0 ≤ Kout ∧
      ∀ (G : NonuniformGrid) (n : ℤ)
        (yIn : Fin 2 → Fin 1 → ℝ) (Y : Fin 2 → Fin 1 → ℝ) (yOut : Fin 2 → Fin 1 → ℝ),
        G.point n = 0 → G.stepRatioVec 1 n = σ → G.stepSize n ≤ 1 →
        Y = vsSdimsimOrderTwo.stageStep f g (G.stepSize n) (G.stepRatioVec 1 n) yIn Y →
        yOut = vsSdimsimOrderTwo.outputStep f g (G.stepSize n) (G.stepRatioVec 1 n) yIn Y →
        ‖yIn - fun j _ ↦ ∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j l *
          y (G.point (n - (l : ℕ)))‖ ≤ 1 * G.stepSize n ^ 3 →
        ‖Y - fun j _ ↦ y (G.point n + vsSdimsimOrderTwo.c (G.stepRatioVec 1 n) j *
          G.stepSize n)‖ ≤ Kstage * G.stepSize n ^ 3 ∧
        ‖yOut - fun i _ ↦ ∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i l *
          y (G.point (n + 1 - (l : ℕ)))‖ ≤ Kout * G.stepSize n ^ 3 := by
  dsimp only
  have hy : ContDiff ℝ (max 2 (2 + 1)) (fun x ↦ Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hord := vsSdimsimOrderTwo_satisfiesOrderConditions (σ := ![(3 : ℝ) / 2]) (by norm_num)
  have hoc := (vsSdimsimOrderTwo.cor_OC_Matrix 2 1 ![(3 : ℝ) / 2]).mp hord
  exact thm_OC_explicit_stage_output_order vsSdimsimOrderTwo vsSdimsimOrderTwo_isExplicit 1 0
    ![(3 : ℝ) / 2] _ negId_differentiable zero_le_one zero_le_one negId_lipschitz
    negId_secondDeriv_lipschitz hy negExp_ode 1 zero_le_one hoc

/-- Joint inhabitation of every hypothesis of `vsSdimsimOrderTwo_explicit_propagation_witness`
for every stepsize $0 < h \le 1$, with nonzero input perturbation $h^3 = 1 \cdot h^3$. -/
theorem vsSdimsimOrderTwo_explicit_propagation_inhabited {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let σ : Fin 1 → ℝ := ![(3 : ℝ) / 2]
    let g := secondDerivVectorField f
    ∃ (G : NonuniformGrid) (n : ℤ)
      (yIn : Fin 2 → Fin 1 → ℝ) (Y : Fin 2 → Fin 1 → ℝ) (yOut : Fin 2 → Fin 1 → ℝ),
      G.point n = 0 ∧ G.stepRatioVec 1 n = σ ∧ G.stepSize n = h ∧ G.stepSize n ≤ 1 ∧
      Y = vsSdimsimOrderTwo.stageStep f g (G.stepSize n) (G.stepRatioVec 1 n) yIn Y ∧
      yOut = vsSdimsimOrderTwo.outputStep f g (G.stepSize n) (G.stepRatioVec 1 n) yIn Y ∧
      ‖yIn - fun j _ ↦ ∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j l *
        y (G.point (n - (l : ℕ)))‖ ≤ 1 * G.stepSize n ^ 3 := by
  dsimp only
  set f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
  set y : ℝ → ℝ := fun x ↦ Real.exp (-x)
  set σ : Fin 1 → ℝ := ![(3 : ℝ) / 2]
  set g := secondDerivVectorField f
  have hσpos : ∀ i : Fin 1, 0 < σ i := fun i ↦ by rw [Fin.eq_zero i]; norm_num [σ]
  let G := exampleRatioGrid 0 σ h hh hσpos
  have hG0 : G.point 0 = 0 := exampleRatioGrid_point_zero 0 σ h hh hσpos
  have hGh : G.stepSize 0 = h := exampleRatioGrid_stepSize_zero 0 σ h hh hσpos
  have hGσ : G.stepRatioVec 1 0 = σ := exampleRatioGrid_stepRatioVec_zero 0 σ h hh hσpos
  let yIn : Fin 2 → Fin 1 → ℝ :=
    fun j _ ↦ (∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j l * y (G.point (0 - (l : ℕ)))) +
      h ^ 3
  let Y0 : Fin 1 → ℝ := (vsSdimsimOrderTwo.stageStep f g h σ yIn (fun _ _ ↦ 0)) 0
  let Y : Fin 2 → Fin 1 → ℝ :=
    ![Y0, (vsSdimsimOrderTwo.stageStep f g h σ yIn ![Y0, 0]) 1]
  let yOut := vsSdimsimOrderTwo.outputStep f g h σ yIn Y
  refine ⟨G, 0, yIn, Y, yOut, hG0, hGσ, hGh, hGh.symm ▸ hh1, ?_, ?_, ?_⟩
  · rw [hGh, hGσ]
    ext i α
    fin_cases i
    · simp only [Y, Y0, Matrix.cons_val_zero, VSSDIMSIM.stageStep_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, vsSdimsimOrderTwo_A_apply,
        vsSdimsimOrderTwo_Abar_apply]
      norm_num
    · simp only [Y, Matrix.cons_val_one, Matrix.cons_val_fin_one, VSSDIMSIM.stageStep_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, vsSdimsimOrderTwo_A_apply,
        vsSdimsimOrderTwo_Abar_apply, Matrix.cons_val_zero]
      norm_num
  · rw [hGh, hGσ]
  · rw [hGh, one_mul, pi_norm_le_iff_of_nonneg (pow_nonneg hh.le 3)]
    intro j
    rw [pi_norm_le_iff_of_nonneg (pow_nonneg hh.le 3)]
    intro α
    rw [Fin.eq_zero α]
    simp only [yIn, y, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_pos (pow_pos hh 3)]
    exact le_rfl

/-- Implicit one-stage, one-value second-derivative general linear method (`ρ = 0`, `β = 1`)
of order $p = 1$ and stage order $q = 1$: $A = [1]$, $\overline{A} = [-1/2]$, $U = [1]$,
$B = [1]$, $\overline{B} = [-1/2]$, $V = [1]$, and $c = [1]$. -/
noncomputable def implicitOrderOne : VSSDIMSIM 1 1 0 where
  A _ := 1
  Abar _ := ![![-1 / 2]]
  U _ := 1
  B _ := 1
  Bbar _ := ![![-1 / 2]]
  V _ := 1
  c _ := ![1]

/-- Definitional unfolding of `implicitOrderOne`. -/
lemma implicitOrderOne_def : implicitOrderOne =
    { A := fun _ ↦ 1
      Abar := fun _ ↦ ![![-1 / 2]]
      U := fun _ ↦ 1
      B := fun _ ↦ 1
      Bbar := fun _ ↦ ![![-1 / 2]]
      V := fun _ ↦ 1
      c := fun _ ↦ ![1] } := by rfl

/-- Entrywise evaluation of `implicitOrderOne.A`. -/
@[simp, grind =] lemma implicitOrderOne_A_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.A σ i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Entrywise evaluation of `implicitOrderOne.Abar`. -/
@[simp, grind =] lemma implicitOrderOne_Abar_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.Abar σ i j = (![![-1 / 2]] : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Entrywise evaluation of `implicitOrderOne.U`. -/
@[simp, grind =] lemma implicitOrderOne_U_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.U σ i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Entrywise evaluation of `implicitOrderOne.B`. -/
@[simp, grind =] lemma implicitOrderOne_B_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.B σ i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Entrywise evaluation of `implicitOrderOne.Bbar`. -/
@[simp, grind =] lemma implicitOrderOne_Bbar_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.Bbar σ i j = (![![-1 / 2]] : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Entrywise evaluation of `implicitOrderOne.V`. -/
@[simp, grind =] lemma implicitOrderOne_V_apply (σ : Fin 0 → ℝ) (i j : Fin 1) :
    implicitOrderOne.V σ i j = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl

/-- Componentwise evaluation of `implicitOrderOne.c`. -/
@[simp, grind =] lemma implicitOrderOne_c_apply (σ : Fin 0 → ℝ) (i : Fin 1) :
    implicitOrderOne.c σ i = (![1] : Fin 1 → ℝ) i := by rfl

/-- `implicitOrderOne` is genuinely implicit (`A_{00} = 1 \ne 0`). -/
theorem implicitOrderOne_not_isExplicit : ¬ implicitOrderOne.IsExplicit := by
  intro hExp
  have h0 := ((VSSDIMSIM.isExplicit_def implicitOrderOne).mp hExp Fin.elim0 0 0 le_rfl).1
  norm_num [implicitOrderOne_A_apply] at h0

/-- `implicitOrderOne` satisfies the order-$p = 1$ and stage-order-$q = 1$ conditions
`\eqref{OC.Matrix}` with $\beta = 1$. -/
theorem implicitOrderOne_satisfiesOrderConditions (σ : Fin 0 → ℝ) :
    implicitOrderOne.SatisfiesOrderConditions 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ := by
  rw [VSSDIMSIM.cor_OC_Matrix]
  intro μ
  rcases μ with ⟨_ | m, hμ⟩
  · constructor <;>
    · ext i; rw [Fin.eq_zero i]
      simp [stageOrderErrorVec_zero_apply, outputOrderErrorVec_zero_apply]
  · have hm : m = 0 := by omega
    subst hm
    constructor
    · ext i; rw [Fin.eq_zero i]
      simp [stageOrderErrorVec_one_apply]
    · ext i; rw [Fin.eq_zero i]
      simp [outputOrderErrorVec_one_apply]

/-- Joint non-vacuity witness for `thm_OC_stage_output_order_of_small_step`: on the genuinely
implicit order-$1$ method `implicitOrderOne` with $K_{\mathrm{in}} = 1 > 0$, applying the method
to $y'(x) = -y(x)$, $y(x) = e^{-x}$ at $x_0 = 0$ yields uniform stage and output accuracy
$O(h_n^2)$ over all grids satisfying $h_n \le 1$ and the small-step contraction bound. -/
theorem implicitOrderOne_smallStep_witness :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let σ : Fin 0 → ℝ := Fin.elim0
    let g := secondDerivVectorField f
    ∃ Kstage Kout : ℝ, 0 ≤ Kstage ∧ 0 ≤ Kout ∧
      ∀ (G : NonuniformGrid) (n : ℤ)
        (yIn : Fin 1 → Fin 1 → ℝ) (Y : Fin 1 → Fin 1 → ℝ) (yOut : Fin 1 → Fin 1 → ℝ),
        G.point n = 0 → G.stepRatioVec 0 n = σ → G.stepSize n ≤ 1 →
        (∀ i : Fin 1,
          G.stepSize n * 1 * (∑ j : Fin 1, |implicitOrderOne.A (G.stepRatioVec 0 n) i j|) +
            G.stepSize n ^ 2 * 1 *
              (∑ j : Fin 1, |implicitOrderOne.Abar (G.stepRatioVec 0 n) i j|) ≤ 1 / 2) →
        Y = implicitOrderOne.stageStep f g (G.stepSize n) (G.stepRatioVec 0 n) yIn Y →
        yOut = implicitOrderOne.outputStep f g (G.stepSize n) (G.stepRatioVec 0 n) yIn Y →
        ‖yIn - fun j _ ↦ ∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) j l *
          y (G.point (n - (l : ℕ)))‖ ≤ 1 * G.stepSize n ^ 2 →
        ‖Y - fun j _ ↦ y (G.point n + implicitOrderOne.c (G.stepRatioVec 0 n) j *
          G.stepSize n)‖ ≤ Kstage * G.stepSize n ^ 2 ∧
        ‖yOut - fun i _ ↦ ∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i l *
          y (G.point (n + 1 - (l : ℕ)))‖ ≤ Kout * G.stepSize n ^ 2 := by
  dsimp only
  have hy : ContDiff ℝ (max 2 (1 + 1)) (fun x ↦ Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hoc := (implicitOrderOne.cor_OC_Matrix 1 1 Fin.elim0).mp
    (implicitOrderOne_satisfiesOrderConditions Fin.elim0)
  exact thm_OC_stage_output_order_of_small_step implicitOrderOne 1 0 Fin.elim0 _
    negId_differentiable zero_le_one zero_le_one negId_lipschitz negId_secondDeriv_lipschitz
    hy negExp_ode 1 zero_le_one hoc

/-- Joint inhabitation of every hypothesis of `implicitOrderOne_smallStep_witness` for every
stepsize $0 < h \le 1/4$, with nonzero input perturbation $h^2 = 1 \cdot h^2$ and exact implicit
stage solution $Y_{00} = y_{\mathrm{in},00} / (1 + h + h^2 / 2)$. -/
theorem implicitOrderOne_smallStep_inhabited {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let σ : Fin 0 → ℝ := Fin.elim0
    let g := secondDerivVectorField f
    ∃ (G : NonuniformGrid) (n : ℤ)
      (yIn : Fin 1 → Fin 1 → ℝ) (Y : Fin 1 → Fin 1 → ℝ) (yOut : Fin 1 → Fin 1 → ℝ),
      G.point n = 0 ∧ G.stepRatioVec 0 n = σ ∧ G.stepSize n = h ∧ G.stepSize n ≤ 1 ∧
      (∀ i : Fin 1,
        G.stepSize n * 1 * (∑ j : Fin 1, |implicitOrderOne.A (G.stepRatioVec 0 n) i j|) +
          G.stepSize n ^ 2 * 1 *
            (∑ j : Fin 1, |implicitOrderOne.Abar (G.stepRatioVec 0 n) i j|) ≤ 1 / 2) ∧
      Y = implicitOrderOne.stageStep f g (G.stepSize n) (G.stepRatioVec 0 n) yIn Y ∧
      yOut = implicitOrderOne.outputStep f g (G.stepSize n) (G.stepRatioVec 0 n) yIn Y ∧
      ‖yIn - fun j _ ↦ ∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) j l *
        y (G.point (n - (l : ℕ)))‖ ≤ 1 * G.stepSize n ^ 2 := by
  dsimp only
  set f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ -u 0
  set y : ℝ → ℝ := fun x ↦ Real.exp (-x)
  set σ : Fin 0 → ℝ := Fin.elim0
  set g := secondDerivVectorField f
  have hσpos : ∀ i : Fin 0, 0 < σ i := fun i ↦ Fin.elim0 i
  let G := exampleRatioGrid 0 σ h hh hσpos
  have hG0 : G.point 0 = 0 := exampleRatioGrid_point_zero 0 σ h hh hσpos
  have hGh : G.stepSize 0 = h := exampleRatioGrid_stepSize_zero 0 σ h hh hσpos
  have hGσ : G.stepRatioVec 0 0 = σ := funext fun i ↦ Fin.elim0 i
  have hh1 : h ≤ 1 := by linarith
  let yIn : Fin 1 → Fin 1 → ℝ :=
    fun j _ ↦ (∑ l : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) j l * y (G.point (0 - (l : ℕ)))) +
      h ^ 2
  let Y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ yIn 0 0 / (1 + h + h ^ 2 / 2)
  let yOut := implicitOrderOne.outputStep f g h σ yIn Y
  refine ⟨G, 0, yIn, Y, yOut, hG0, hGσ, hGh, hGh.symm ▸ hh1, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.eq_zero i, hGh, hGσ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      implicitOrderOne_A_apply, implicitOrderOne_Abar_apply, Matrix.one_apply_eq,
      Matrix.cons_val_fin_one, abs_one]
    have habs : |(-1 : ℝ) / 2| = 1 / 2 := by norm_num
    rw [habs]
    nlinarith
  · rw [hGh, hGσ]
    ext i α
    rw [Fin.eq_zero i, Fin.eq_zero α]
    simp only [Y, VSSDIMSIM.stageStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, implicitOrderOne_A_apply,
      implicitOrderOne_Abar_apply, implicitOrderOne_U_apply, Matrix.one_apply_eq,
      Matrix.cons_val_fin_one, negId_secondDeriv_eq, id_eq, f, g]
    have hden : (1 : ℝ) + h + h ^ 2 / 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  · rw [hGh, hGσ]
  · rw [hGh, one_mul, pi_norm_le_iff_of_nonneg (sq_nonneg h)]
    intro j
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg h)]
    intro α
    rw [Fin.eq_zero α]
    simp only [yIn, y, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_pos (sq_pos_of_pos hh)]
    exact le_rfl

/-- Joint non-vacuity witness for `thm_OC_necessary`: verifying that `vsSdimsimOrderTwo` at
$x_0 = 0$ and $\sigma = [3/2]$ satisfies the asymptotic hypothesis of `thm_OC_necessary` via
`thm_OC_sufficient_uniform`, and recovering $C_\mu([3/2]) = \widehat{C}_\mu([3/2]) = 0$ for
$\mu \le 2$. -/
theorem vsSdimsimOrderTwo_necessary_OC_witness :
    ∀ μ : Fin 3,
      stageOrderErrorVec vsSdimsimOrderTwo 1 ![(3 : ℝ) / 2] μ = 0 ∧
        outputOrderErrorVec vsSdimsimOrderTwo 1 ![(3 : ℝ) / 2] μ = 0 := by
  have hσ_pos : ∀ i : Fin 1, (0 : ℝ) < ![(3 : ℝ) / 2] i := fun i ↦ by
    rw [Fin.eq_zero i]; norm_num
  have hord := vsSdimsimOrderTwo_satisfiesOrderConditions (σ := ![(3 : ℝ) / 2]) (by norm_num)
  have hoc := (vsSdimsimOrderTwo.cor_OC_Matrix 2 1 ![(3 : ℝ) / 2]).mp hord
  refine thm_OC_necessary vsSdimsimOrderTwo 1 0 hσ_pos 2 fun y hy ↦ ?_
  obtain ⟨C, hC, hbd⟩ := thm_OC_sufficient_uniform vsSdimsimOrderTwo 1 0 ![(3 : ℝ) / 2]
    (hy.of_le (by simp)) hoc
  exact ⟨C, 1, hC, zero_lt_one, fun G n hx hσ hh1 ↦ hbd G n hx hσ hh1.le⟩

/-- Uniform joint non-vacuity witness for `VSSDIMSIM.thm_LTE`: instantiating `Theorem `
on the repaired order-$4$ explicit method `vsSdimsimOrderFour` at $x_0 = 0$ and
$\sigma = [2, 1/2, 3/2]^T$ for the linear benchmark solution `linearTestExactSol`. -/
theorem vsSdimsimOrderFour_uniform_LTE_witness :
    let y : ℝ → ℝ := fun t ↦ linearTestExactSol t 0
    let σ : Fin 3 → ℝ := ![2, 1 / 2, 3 / 2]
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : NonuniformGrid) (n : ℤ),
        G.point n = 0 → G.stepRatioVec 3 n = σ → G.stepSize n ≤ 1 →
          ‖G.stepSize n • outputDefect vsSdimsimOrderFour G 1 y n -
            iteratedDeriv 5 y 0 •
              (G.stepSize n ^ 5 • vsSdimsimOrderFour.lteCoeff 4 1 σ)‖ ≤
            K * G.stepSize n ^ 6 := by
  dsimp only
  have hord := vsSdimsimOrderFour_satisfiesOrderConditions (σ := ![2, 1 / 2, 3 / 2])
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy : ContDiff ℝ (4 + 2) (fun t ↦ linearTestExactSol t 0) :=
    (linearTestExactSol_contDiff 0).of_le (by simp)
  exact vsSdimsimOrderFour.thm_LTE 1 0 ![2, 1 / 2, 3 / 2] hy hord

/-- Joint inhabitation of every hypothesis of `vsSdimsimOrderFour_uniform_LTE_witness` for every
stepsize $0 < h \le 1$. -/
theorem vsSdimsimOrderFour_uniform_LTE_inhabited {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    let σ : Fin 3 → ℝ := ![2, 1 / 2, 3 / 2]
    ∃ (G : NonuniformGrid) (n : ℤ),
      G.point n = 0 ∧ G.stepRatioVec 3 n = σ ∧ G.stepSize n = h ∧ G.stepSize n ≤ 1 := by
  set σ : Fin 3 → ℝ := ![2, 1 / 2, 3 / 2]
  have hσpos : ∀ i : Fin 3, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  let G := exampleRatioGrid 0 σ h hh hσpos
  exact ⟨G, 0, exampleRatioGrid_point_zero 0 σ h hh hσpos,
    exampleRatioGrid_stepRatioVec_zero 0 σ h hh hσpos,
    exampleRatioGrid_stepSize_zero 0 σ h hh hσpos,
    (exampleRatioGrid_stepSize_zero 0 σ h hh hσpos).symm ▸ hh1⟩

/-- Order-condition verification for `vsSdimsimOrderFour` along the oscillating stepsize pattern
`rescaledNonuniformGrid` ($N = 12$, $\rho = 2$) at $n = 6$. -/
theorem vsSdimsimOrderFour_rescaledGrid_orderConditions :
    let G := rescaledNonuniformGrid 0 (5 * Real.pi) 2 12 (by positivity) (by omega) (by norm_num)
    vsSdimsimOrderFour.SatisfiesOrderConditions 4 1 (G.stepRatioVec 3 6) := by
  dsimp only
  set G := rescaledNonuniformGrid 0 (5 * Real.pi) 2 12 (by positivity) (by omega) (by norm_num)
  set σ := G.stepRatioVec 3 6
  have h0 : 0 < σ 0 := G.stepRatioVec_pos 3 6 0
  have h1 : 0 < σ 1 := G.stepRatioVec_pos 3 6 1
  have h2 : 0 < σ 2 := G.stepRatioVec_pos 3 6 2
  exact vsSdimsimOrderFour_satisfiesOrderConditions h0.ne' h1.ne' h2.ne'
    (add_pos h0 h1).ne' (add_pos h1 h2).ne' (add_pos (add_pos h0 h1) h2).ne'

end Papers.arxiv_2105_05668
