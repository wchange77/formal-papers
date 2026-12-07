module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Faleichik, Andrew Moisa, "Explicit
   Runge-Kutta-Chebyshev methods of second order with monotonic stability polynomial",
   arXiv:2504.00323, https://arxiv.org/abs/2504.00323. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2504_00323.StabilityPolynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Module

/-!
# Explicit Runge–Kutta–Chebyshev Scheme, Butcher Tableau, and Implementation Formulas

This module formalizes the `(s + 1)`-stage explicit Runge–Kutta–Chebyshev numerical method of
Faleichik and Moisa (`arXiv:2504.00323v1`, Sections 2–4), connects it directly to the canonical
`ButcherTableau (s + 1)` and `ButcherTableau.stabilityFunction` carriers, and formalizes the
stage-count estimator and asymptotic local error expansion.

## Main declarations

* Non-autonomous three-term Runge–Kutta–Chebyshev stage recurrence and step readout:
  `Papers.«arxiv-2504.00323».monotonicRKStages`,
  `Papers.«arxiv-2504.00323».monotonicRKStep`.
* Canonical explicit `ButcherTableau (s + 1)` representation and order/stability theorems:
  `Papers.«arxiv-2504.00323».monotonicButcherTableau`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_isExplicit`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_isNodeConsistent`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_isOrderOne`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_isOrderTwo`,
  `Papers.«arxiv-2504.00323».monotonicRKStages_isStageSolution`,
  `Papers.«arxiv-2504.00323».monotonicRKStep_eq_stageOut`,
  `Papers.«arxiv-2504.00323».monotonicRKStages_linear`,
  `Papers.«arxiv-2504.00323».monotonicRKStep_linear`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_stabilityFunction`,
  `Papers.«arxiv-2504.00323».monotonicButcherTableau_stabilityFunction_ofReal`.
* Implementation stage-count fit and local error estimator:
  `Papers.«arxiv-2504.00323».monotonicRhoFit`,
  `Papers.«arxiv-2504.00323».monotonicStageEstimate`,
  `Papers.«arxiv-2504.00323».monotonicErrorEstimateCorrected`,
  `Papers.«arxiv-2504.00323».monotonicErrorEstimateLiteral`,
  `Papers.«arxiv-2504.00323».monotonicErrorEstimateCorrected_taylor`.

## Source correspondence

* `Monotonic-RK.tex` (`arXiv:2504.00323v1`, Sections 2–4):
  - `\label{method}`, lines 260–264: `monotonicRKStages`, `monotonicRKStep`,
    `monotonicButcherTableau`, `monotonicButcherTableau_isExplicit`,
    `monotonicButcherTableau_isNodeConsistent`, `monotonicRKStages_isStageSolution`,
    `monotonicRKStep_eq_stageOut`.
  - Lines 269–271 (stage stability functions $\tilde R_j$ and method stability function $R_s$):
    `monotonicRKStages_linear`, `monotonicRKStep_linear`,
    `monotonicButcherTableau_stabilityFunction`, `monotonicButcherTableau_stabilityFunction_ofReal`,
    `monotonicButcherTableau_isOrderOne`, `monotonicButcherTableau_isOrderTwo`.
  - Display on line 297 and `\label{s_est}`, line 355: `monotonicRhoFit`,
    `monotonicStageEstimate`.
  - Display (21), line 363 and `\label{errest}`, line 367: `monotonicErrorEstimateCorrected`,
    `monotonicErrorEstimateLiteral`, `monotonicErrorEstimateCorrected_taylor`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2504_00323

/-! ### Section 1: Three-Term Runge–Kutta–Chebyshev Scheme -/

section ThreeTermScheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage sequence `Y_0, Y_1, ..., Y_s` of the `s`-stage second-order monotonic
Runge–Kutta–Chebyshev method for `y'(t) = f(t, y(t))` starting from `(t₀, y₀)` with step `h`. -/
noncomputable def monotonicRKStages (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | 1 => y₀ + (h * monotonicBCoeff s 1 * monotonicW1 s) • f (t₀ + monotonicNode s 0 * h) y₀
  | j + 2 =>
      let Yj1 := monotonicRKStages s f h t₀ y₀ (j + 1)
      let Yj := monotonicRKStages s f h t₀ y₀ j
      (1 - monotonicMu s (j + 2) - monotonicNu s (j + 2)) • y₀ +
        monotonicMu s (j + 2) • Yj1 +
        monotonicNu s (j + 2) • Yj +
        (h * monotonicTildeMu s (j + 2)) •
          (f (t₀ + monotonicNode s (j + 1) * h) Yj1 -
            monotonicBCoeff s (j + 1) • f (t₀ + monotonicNode s 0 * h) y₀)

/-- Initial stage `Y_0 = y₀`. -/
@[simp, grind =]
theorem monotonicRKStages_zero (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) :
    monotonicRKStages s f h t₀ y₀ 0 = y₀ :=
  rfl

/-- First internal stage `Y_1 = y₀ + h b_1 w_1 f(t₀, y₀)`. -/
@[simp, grind =]
theorem monotonicRKStages_one (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) :
    monotonicRKStages s f h t₀ y₀ 1 =
      y₀ + (h * monotonicBCoeff s 1 * monotonicW1 s) • f (t₀ + monotonicNode s 0 * h) y₀ :=
  rfl

/-- Three-term stage recurrence for `Y_{j+2}`. -/
theorem monotonicRKStages_add_two (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) (j : ℕ) :
    monotonicRKStages s f h t₀ y₀ (j + 2) =
      (1 - monotonicMu s (j + 2) - monotonicNu s (j + 2)) • y₀ +
        monotonicMu s (j + 2) • monotonicRKStages s f h t₀ y₀ (j + 1) +
        monotonicNu s (j + 2) • monotonicRKStages s f h t₀ y₀ j +
        (h * monotonicTildeMu s (j + 2)) •
          (f (t₀ + monotonicNode s (j + 1) * h) (monotonicRKStages s f h t₀ y₀ (j + 1)) -
            monotonicBCoeff s (j + 1) • f (t₀ + monotonicNode s 0 * h) y₀) :=
  rfl

/-- Final single-step output `y_1` of the `s`-stage second-order monotonic
Runge–Kutta–Chebyshev method. -/
noncomputable def monotonicRKStep (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) : E :=
  let Ys := monotonicRKStages s f h t₀ y₀ s
  let Ys2 := monotonicRKStages s f h t₀ y₀ (s - 2)
  (1 - monotonicGamma s / monotonicBCoeff s s -
      monotonicDelta s / monotonicBCoeff s (s - 2)) • y₀ +
    (monotonicGamma s / monotonicBCoeff s s) • Ys +
    (monotonicDelta s / monotonicBCoeff s (s - 2)) • Ys2 +
    (h * monotonicBCoeff s (s - 1)) • f (t₀ + monotonicNode s 0 * h) y₀

/-- Definitional unfolding of `monotonicRKStep`. -/
theorem monotonicRKStep_def (s : ℕ) (f : ℝ → E → E) (h t₀ : ℝ) (y₀ : E) :
    monotonicRKStep s f h t₀ y₀ =
      (1 - monotonicGamma s / monotonicBCoeff s s -
          monotonicDelta s / monotonicBCoeff s (s - 2)) • y₀ +
        (monotonicGamma s / monotonicBCoeff s s) • monotonicRKStages s f h t₀ y₀ s +
        (monotonicDelta s / monotonicBCoeff s (s - 2)) • monotonicRKStages s f h t₀ y₀ (s - 2) +
        (h * monotonicBCoeff s (s - 1)) • f (t₀ + monotonicNode s 0 * h) y₀ :=
  rfl

/-- Stage stability action on a linear test equation `y'(t) = λ y(t)`: `Y_j = \tilde R_j(h λ) y₀`
for all `j : ℕ` when `s ≥ 3`. -/
theorem monotonicRKStages_linear {s : ℕ} (hs : 3 ≤ s) (lam h t₀ : ℝ) (y₀ : E) (j : ℕ) :
    monotonicRKStages s (fun _ y ↦ lam • y) h t₀ y₀ j =
      monotonicInternalEval s j (h * lam) • y₀ := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [monotonicRKStages_one, monotonicInternalEval_one, monotonicNode_one, smul_smul]
    calc
      y₀ + ((h * monotonicBCoeff s 1 * monotonicW1 s) * lam) • y₀
        = (1 + (monotonicW1 s * monotonicBCoeff s 1) * (h * lam)) • y₀ := by
            rw [add_smul, one_smul]
            exact congrArg (fun r : ℝ ↦ y₀ + r • y₀) (by ring)
  | more j ih0 ih1 =>
    rw [monotonicRKStages_add_two, ih0, ih1]
    have hrec := congrArg (Polynomial.eval (h * lam)) (monotonicInternalPoly_add_two hs j)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ← monotonicInternalEval_def] at hrec
    rw [hrec]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    exact congrArg (fun r : ℝ ↦ r • y₀) (by ring)

/-- Step stability action on a linear test equation `y'(t) = λ y(t)`: `y_1 = R_s(h λ) y₀` when
`s ≥ 3`. -/
theorem monotonicRKStep_linear {s : ℕ} (hs : 3 ≤ s) (lam h t₀ : ℝ) (y₀ : E) :
    monotonicRKStep s (fun _ y ↦ lam • y) h t₀ y₀ =
      monotonicStabilityEval s (h * lam) • y₀ := by
  rw [monotonicRKStep_def, monotonicRKStages_linear hs lam h t₀ y₀ s,
    monotonicRKStages_linear hs lam h t₀ y₀ (s - 2)]
  have hdecomp := congrArg (Polynomial.eval (h * lam)) (monotonicStabilityPoly_eq_internal hs)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, ← monotonicStabilityEval_def,
    ← monotonicInternalEval_def] at hdecomp
  rw [hdecomp]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

end ThreeTermScheme

/-! ### Section 2: Canonical `ButcherTableau (s + 1)` Representation & Linear Stability Function -/

section ButcherRepresentation

/-- Recursive row coefficients `a_{j, k}` of the `(s + 1)`-stage explicit Butcher tableau
realizing the three-term monotonic Runge–Kutta–Chebyshev recurrence. -/
noncomputable def monotonicButcherMatrixAux (s : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 0 then monotonicBCoeff s 1 * monotonicW1 s else 0
  | j + 2, k =>
      monotonicMu s (j + 2) * monotonicButcherMatrixAux s (j + 1) k +
        monotonicNu s (j + 2) * monotonicButcherMatrixAux s j k +
        (if k = 0 then -(monotonicTildeMu s (j + 2) * monotonicBCoeff s (j + 1)) else 0) +
        (if k = j + 1 then monotonicTildeMu s (j + 2) else 0)

/-- Quadrature weight `b^{(s)}_k` of the `(s + 1)`-stage Butcher tableau. -/
noncomputable def monotonicButcherWeightAux (s k : ℕ) : ℝ :=
  (monotonicGamma s / monotonicBCoeff s s) * monotonicButcherMatrixAux s s k +
    (monotonicDelta s / monotonicBCoeff s (s - 2)) * monotonicButcherMatrixAux s (s - 2) k +
    (if k = 0 then monotonicBCoeff s (s - 1) else 0)

/-- Canonical `(s + 1)`-stage explicit `ButcherTableau (s + 1)` representing the `s`-stage
second-order monotonic Runge–Kutta–Chebyshev scheme. -/
noncomputable def monotonicButcherTableau (s : ℕ) : ButcherTableau (s + 1) where
  matrix := Matrix.of fun i j : Fin (s + 1) ↦ monotonicButcherMatrixAux s i.1 j.1
  weights := fun i : Fin (s + 1) ↦ monotonicButcherWeightAux s i.1
  nodes := fun i : Fin (s + 1) ↦ monotonicNode s i.1

/-- Strict lower-triangularity of `monotonicButcherMatrixAux`: `a_{j, k} = 0` for `j ≤ k`. -/
theorem monotonicButcherMatrixAux_eq_zero_of_le (s : ℕ) :
    ∀ {j k : ℕ}, j ≤ k → monotonicButcherMatrixAux s j k = 0 := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro k _
    rfl
  | one =>
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [monotonicButcherMatrixAux, hk0]
  | more j ih0 ih1 =>
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hkj1 : k ≠ j + 1 := by omega
    have h0 : monotonicButcherMatrixAux s j k = 0 := @ih0 k (by omega)
    have h1 : monotonicButcherMatrixAux s (j + 1) k = 0 := @ih1 k (by omega)
    simp [monotonicButcherMatrixAux, h0, h1, hk0, hkj1]

/-- The canonical `(s + 1)`-stage monotonic RKC Butcher tableau is explicit. -/
theorem monotonicButcherTableau_isExplicit (s : ℕ) :
    (monotonicButcherTableau s).IsExplicit := by
  intro i j hij
  exact monotonicButcherMatrixAux_eq_zero_of_le s hij

private lemma sum_monotonicButcherMatrixAux (s j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), monotonicButcherMatrixAux s j k = monotonicNode s j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp [monotonicButcherMatrixAux]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [monotonicButcherMatrixAux, mul_comm]
  | more j ih0 ih1 =>
    have hsum_j1 :
        ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s (j + 1) k =
          monotonicNode s (j + 1) := by
      rw [Finset.sum_range_succ,
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j + 1 ≤ j + 2), add_zero]
      exact ih1
    have hsum_j :
        ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s j k =
          monotonicNode s j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j ≤ j + 2),
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j ≤ j + 1), add_zero, add_zero]
      exact ih0
    simp only [monotonicButcherMatrixAux, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_range, show 0 < j + 3 by omega,
      show j + 1 < j + 3 by omega, ↓reduceIte, hsum_j1, hsum_j, monotonicNode_add_two]
    ring

/-- The canonical `(s + 1)`-stage monotonic RKC Butcher tableau is node-consistent
(`c_i = ∑_k a_{ik}`). -/
theorem monotonicButcherTableau_isNodeConsistent (s : ℕ) :
    (monotonicButcherTableau s).IsNodeConsistent := by
  intro i
  change monotonicNode s i.1 = ∑ k : Fin (s + 1), monotonicButcherMatrixAux s i.1 k.1
  symm
  calc
    ∑ k : Fin (s + 1), monotonicButcherMatrixAux s i.1 k.1
      = ∑ k ∈ Finset.range (s + 1), monotonicButcherMatrixAux s i.1 k :=
          Fin.sum_univ_eq_sum_range _ _
    _ = ∑ k ∈ Finset.range (i.1 + 1), monotonicButcherMatrixAux s i.1 k := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
          intro k _ hnot
          rw [Finset.mem_range, not_lt] at hnot
          exact monotonicButcherMatrixAux_eq_zero_of_le s (by omega)
    _ = monotonicNode s i.1 := sum_monotonicButcherMatrixAux s i.1

section AutonomousStages

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma monotonicRKStages_eq_add_smul_sum (s : ℕ) (f : E → E) (h : ℝ) (y₀ : E) (j : ℕ) :
    monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ j =
      y₀ + h • ∑ k ∈ Finset.range (j + 1),
        monotonicButcherMatrixAux s j k • f (monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ k) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp [monotonicButcherMatrixAux]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [monotonicButcherMatrixAux, mul_smul]
  | more j ih0 ih1 =>
    set Y := monotonicRKStages s (fun _ y ↦ f y) h 0 y₀
    have hsum_j1 :
        ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s (j + 1) k • f (Y k) =
          ∑ k ∈ Finset.range (j + 2), monotonicButcherMatrixAux s (j + 1) k • f (Y k) := by
      rw [Finset.sum_range_succ,
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j + 1 ≤ j + 2), zero_smul, add_zero]
    have hsum_j :
        ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s j k • f (Y k) =
          ∑ k ∈ Finset.range (j + 1), monotonicButcherMatrixAux s j k • f (Y k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j ≤ j + 2),
        monotonicButcherMatrixAux_eq_zero_of_le s (by omega : j ≤ j + 1),
        zero_smul, zero_smul, add_zero, add_zero]
    have hsum_decomp :
        ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s (j + 2) k • f (Y k) =
          monotonicMu s (j + 2) •
              ∑ k ∈ Finset.range (j + 2), monotonicButcherMatrixAux s (j + 1) k • f (Y k) +
            monotonicNu s (j + 2) •
              ∑ k ∈ Finset.range (j + 1), monotonicButcherMatrixAux s j k • f (Y k) +
            monotonicTildeMu s (j + 2) • (f (Y (j + 1)) - monotonicBCoeff s (j + 1) • f (Y 0)) := by
      simp only [monotonicButcherMatrixAux, add_smul, mul_smul, ite_smul, zero_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_range,
        show 0 < j + 3 by omega, show j + 1 < j + 3 by omega, ↓reduceIte, hsum_j1, hsum_j]
      rw [neg_smul, smul_sub]
      module
    have hYj1 :
        h • ∑ k ∈ Finset.range (j + 2), monotonicButcherMatrixAux s (j + 1) k • f (Y k) =
          Y (j + 1) - y₀ :=
      eq_sub_of_add_eq' ih1.symm
    have hYj :
        h • ∑ k ∈ Finset.range (j + 1), monotonicButcherMatrixAux s j k • f (Y k) =
          Y j - y₀ :=
      eq_sub_of_add_eq' ih0.symm
    change (1 - monotonicMu s (j + 2) - monotonicNu s (j + 2)) • y₀ +
        monotonicMu s (j + 2) • Y (j + 1) +
        monotonicNu s (j + 2) • Y j +
        (h * monotonicTildeMu s (j + 2)) • (f (Y (j + 1)) - monotonicBCoeff s (j + 1) • f (Y 0)) =
      y₀ + h • ∑ k ∈ Finset.range (j + 3), monotonicButcherMatrixAux s (j + 2) k • f (Y k)
    rw [hsum_decomp]
    conv_rhs =>
      rw [smul_add, smul_add, smul_smul, mul_comm h (monotonicMu s (j + 2)),
        ← smul_smul, hYj1, smul_smul, mul_comm h (monotonicNu s (j + 2)), ← smul_smul, hYj,
        smul_smul]
    simp only [sub_smul, one_smul, smul_sub]
    module

/-- For any autonomous vector field `f : E → E`, the stages `Y_0, ..., Y_s` form a stage
solution of `monotonicButcherTableau s`. -/
theorem monotonicRKStages_isStageSolution (s : ℕ) (f : E → E) (h : ℝ) (y₀ : E) :
    (monotonicButcherTableau s).IsStageSolution f h y₀
      (fun i : Fin (s + 1) ↦ monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ i.1) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro i
  change y₀ + h • ∑ k : Fin (s + 1),
      monotonicButcherMatrixAux s i.1 k.1 • f (monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ k.1) =
    monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ i.1
  rw [monotonicRKStages_eq_add_smul_sum s f h y₀ i.1]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ monotonicButcherMatrixAux s i.1 k •
    f (monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ k)) (s + 1)]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
  intro k _ hnot
  rw [Finset.mem_range, not_lt] at hnot
  rw [monotonicButcherMatrixAux_eq_zero_of_le s (by omega), zero_smul]

/-- For any autonomous vector field `f : E → E`, `monotonicRKStep` coincides with the canonical
Butcher tableau stage readout `(monotonicButcherTableau s).stageOut`. -/
theorem monotonicRKStep_eq_stageOut (s : ℕ) (f : E → E) (h : ℝ) (y₀ : E) :
    monotonicRKStep s (fun _ y ↦ f y) h 0 y₀ =
      (monotonicButcherTableau s).stageOut f h y₀
        (fun i : Fin (s + 1) ↦ monotonicRKStages s (fun _ y ↦ f y) h 0 y₀ i.1) := by
  set Y := monotonicRKStages s (fun _ y ↦ f y) h 0 y₀
  have hsum_s :
      ∑ k : Fin (s + 1), monotonicButcherMatrixAux s s k.1 • f (Y k.1) =
        ∑ k ∈ Finset.range (s + 1), monotonicButcherMatrixAux s s k • f (Y k) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ monotonicButcherMatrixAux s s k • f (Y k)) (s + 1)
  have hsum_s2 :
      ∑ k : Fin (s + 1), monotonicButcherMatrixAux s (s - 2) k.1 • f (Y k.1) =
        ∑ k ∈ Finset.range (s - 2 + 1), monotonicButcherMatrixAux s (s - 2) k • f (Y k) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ monotonicButcherMatrixAux s (s - 2) k • f (Y k)) (s + 1)]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro k _ hnot
    rw [Finset.mem_range, not_lt] at hnot
    rw [monotonicButcherMatrixAux_eq_zero_of_le s (by omega), zero_smul]
  have hYs : h • ∑ k : Fin (s + 1), monotonicButcherMatrixAux s s k.1 • f (Y k.1) = Y s - y₀ := by
    rw [hsum_s]
    exact eq_sub_of_add_eq' (monotonicRKStages_eq_add_smul_sum s f h y₀ s).symm
  have hYs2 :
      h • ∑ k : Fin (s + 1), monotonicButcherMatrixAux s (s - 2) k.1 • f (Y k.1) =
        Y (s - 2) - y₀ := by
    rw [hsum_s2]
    exact eq_sub_of_add_eq' (monotonicRKStages_eq_add_smul_sum s f h y₀ (s - 2)).symm
  rw [ButcherTableau.stageOut_apply, monotonicRKStep_def]
  change (1 - monotonicGamma s / monotonicBCoeff s s -
        monotonicDelta s / monotonicBCoeff s (s - 2)) • y₀ +
      (monotonicGamma s / monotonicBCoeff s s) • Y s +
      (monotonicDelta s / monotonicBCoeff s (s - 2)) • Y (s - 2) +
      (h * monotonicBCoeff s (s - 1)) • f (Y 0) =
    y₀ + h • ∑ k : Fin (s + 1), monotonicButcherWeightAux s k.1 • f (Y k.1)
  have hweight_sum :
      ∑ k : Fin (s + 1), monotonicButcherWeightAux s k.1 • f (Y k.1) =
        (monotonicGamma s / monotonicBCoeff s s) •
            ∑ k : Fin (s + 1), monotonicButcherMatrixAux s s k.1 • f (Y k.1) +
          (monotonicDelta s / monotonicBCoeff s (s - 2)) •
            ∑ k : Fin (s + 1), monotonicButcherMatrixAux s (s - 2) k.1 • f (Y k.1) +
          monotonicBCoeff s (s - 1) • f (Y 0) := by
    simp only [monotonicButcherWeightAux, add_smul, mul_smul, ite_smul, zero_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (s + 1))]
    · simp
    · intro k _ hk
      simp [hk]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hweight_sum]
  conv_rhs =>
    rw [smul_add, smul_add,
      smul_smul, mul_comm h (monotonicGamma s / monotonicBCoeff s s), ← smul_smul, hYs,
      smul_smul, mul_comm h (monotonicDelta s / monotonicBCoeff s (s - 2)), ← smul_smul, hYs2,
      smul_smul]
  simp only [sub_smul, one_smul]
  module

end AutonomousStages

private theorem stabilityPoly_eq_one_add_X_mul_sum {s : ℕ} (hs : 3 ≤ s) :
    monotonicStabilityPoly s =
      1 + Polynomial.X *
        ∑ i : Fin (s + 1),
          Polynomial.C ((monotonicButcherTableau s).weights i) * monotonicInternalPoly s i.1 := by
  refine Polynomial.funext fun h ↦ ?_
  have h1 := monotonicRKStep_linear hs 1 h 0 (1 : ℝ)
  have h2 := monotonicRKStep_eq_stageOut s (fun y : ℝ ↦ y) h 1
  simp only [one_smul, mul_one] at h1
  rw [h2, ButcherTableau.stageOut_apply] at h1
  simp only [smul_eq_mul, mul_one] at h1
  have hstages :
      ∀ i : Fin (s + 1),
        monotonicRKStages s (fun _ (y : ℝ) ↦ y) h 0 1 i.1 = monotonicInternalEval s i.1 h := by
    intro i
    simpa [mul_one, one_smul] using monotonicRKStages_linear hs 1 h 0 (1 : ℝ) i.1
  simp_rw [hstages] at h1
  have heval_sum :
      (∑ i : Fin (s + 1),
          Polynomial.C ((monotonicButcherTableau s).weights i) *
            monotonicInternalPoly s i.1).eval h =
        ∑ i : Fin (s + 1),
          (monotonicButcherTableau s).weights i * monotonicInternalEval s i.1 h := by
    change Polynomial.evalRingHom h _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [monotonicInternalEval_def]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
    heval_sum, ← monotonicStabilityEval_def]
  exact h1.symm

/-- For `s ≥ 3`, `monotonicButcherTableau s` satisfies the classical first-order condition
`∑_i b_i = 1`. -/
theorem monotonicButcherTableau_isOrderOne {s : ℕ} (hs : 3 ≤ s) :
    (monotonicButcherTableau s).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  have hpoly := congrArg (fun p : ℝ[X] ↦ p.derivative.eval 0)
    (stabilityPoly_eq_one_add_X_mul_sum hs)
  have heval_sum :
      (∑ i : Fin (s + 1),
          Polynomial.C ((monotonicButcherTableau s).weights i) *
            monotonicInternalPoly s i.1).eval 0 =
        ∑ i : Fin (s + 1), (monotonicButcherTableau s).weights i := by
    change Polynomial.evalRingHom 0 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← monotonicInternalEval_def, monotonicInternalEval_eq, monotonicShiftArg_zero]
  simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, heval_sum] at hpoly
  have hd0 :
      HasDerivAt (monotonicStabilityEval s) ((monotonicStabilityPoly s).derivative.eval 0) 0 :=
    (monotonicStabilityPoly s).hasDerivAt 0
  have h0 : (monotonicStabilityPoly s).derivative.eval 0 = 1 := by
    rw [← hd0.deriv]
    exact deriv_monotonicStabilityEval_zero hs
  rw [h0] at hpoly
  simp only [zero_mul, add_zero] at hpoly
  exact hpoly.symm

/-- For `s ≥ 3`, `monotonicButcherTableau s` satisfies the classical second-order conditions
`∑_i b_i = 1` and `∑_i b_i c_i = 1 / 2`. -/
theorem monotonicButcherTableau_isOrderTwo {s : ℕ} (hs : 3 ≤ s) :
    (monotonicButcherTableau s).IsOrderTwo := by
  refine ⟨monotonicButcherTableau_isOrderOne hs, ?_⟩
  have hpoly := congrArg (fun p : ℝ[X] ↦ (Polynomial.derivative^[2] p).eval 0)
    (stabilityPoly_eq_one_add_X_mul_sum hs)
  have h0 : (Polynomial.derivative^[2] (monotonicStabilityPoly s)).eval 0 = 1 := by
    have hd1 : deriv (monotonicStabilityEval s) =
        fun x ↦ (monotonicStabilityPoly s).derivative.eval x :=
      funext fun x ↦ ((monotonicStabilityPoly s).hasDerivAt x).deriv
    have hd2 : HasDerivAt (fun x ↦ (monotonicStabilityPoly s).derivative.eval x)
        ((Polynomial.derivative^[2] (monotonicStabilityPoly s)).eval 0) 0 := by
      simpa [Function.iterate_succ] using (monotonicStabilityPoly s).derivative.hasDerivAt 0
    have h2 := iteratedDeriv_two_monotonicStabilityEval_zero hs
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv] at h2
    exact h2
  rw [h0] at hpoly
  have hd_rhs :
      (Polynomial.derivative^[2]
          (1 + Polynomial.X * ∑ i : Fin (s + 1),
            Polynomial.C ((monotonicButcherTableau s).weights i) *
              monotonicInternalPoly s i.1)).eval 0 =
        2 * ∑ i : Fin (s + 1),
          (monotonicButcherTableau s).weights i * (monotonicButcherTableau s).nodes i := by
    have hsum_deriv :
        (∑ i : Fin (s + 1),
            Polynomial.C ((monotonicButcherTableau s).weights i) *
              monotonicInternalPoly s i.1).derivative.eval 0 =
          ∑ i : Fin (s + 1),
            (monotonicButcherTableau s).weights i * (monotonicButcherTableau s).nodes i := by
      rw [Polynomial.derivative_sum]
      change Polynomial.evalRingHom 0 _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C]
      congr 1
      change (monotonicInternalPoly s i.1).derivative.eval 0 = monotonicNode s i.1
      rw [monotonicInternalPoly_def, monotonicNode_eq_closed hs i.1]
      simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_comp, derivative_monotonicShiftPoly,
        Polynomial.derivative_C, sub_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, eval_monotonicShiftPoly, monotonicShiftArg_zero]
      ring
    simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply,
      Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, hsum_deriv]
    ring
  rw [hd_rhs] at hpoly
  linarith

/-- For every `s ≥ 3` and every `z : ℂ`, the canonical `ButcherTableau.stabilityFunction` of
`monotonicButcherTableau s` equals the complex evaluation of `monotonicStabilityPoly s` at `z`. -/
theorem monotonicButcherTableau_stabilityFunction {s : ℕ} (hs : 3 ≤ s) (z : ℂ) :
    (monotonicButcherTableau s).stabilityFunction z =
      (monotonicStabilityPoly s).eval₂ (algebraMap ℝ ℂ) z := by
  let T := monotonicButcherTableau s
  let u : Fin (s + 1) → ℂ := fun i ↦ (monotonicInternalPoly s i.1).eval₂ (algebraMap ℝ ℂ) z
  have hpencil_tri :
      ∀ i j : Fin (s + 1), i < j → T.stabilityPencil z i j = 0 := by
    intro i j hij
    rw [ButcherTableau.stabilityPencil_apply,
      Matrix.one_apply_ne (ne_of_lt hij),
      monotonicButcherTableau_isExplicit s i j (le_of_lt hij)]
    simp
  have hdet_one : (T.stabilityPencil z).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hpencil_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq,
      monotonicButcherTableau_isExplicit s i i le_rfl]
    simp
  have hdet_ne : (T.stabilityPencil z).det ≠ 0 := by
    rw [hdet_one]
    exact one_ne_zero
  have hu_sol : (T.stabilityPencil z) *ᵥ u = 1 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsum_split :
        ∑ j : Fin (s + 1), T.stabilityPencil z i j * u j =
          u i - z * ∑ j : Fin (s + 1), (T.matrix i j : ℂ) * u j := by
      simp only [ButcherTableau.stabilityPencil_apply, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rw [hsum_split, Pi.one_apply, sub_eq_iff_eq_add, add_comm]
    have hstage_poly :
        monotonicInternalPoly s i.1 =
          1 + Polynomial.X * ∑ j : Fin (s + 1),
            Polynomial.C (T.matrix i j) * monotonicInternalPoly s j.1 := by
      refine Polynomial.funext fun h ↦ ?_
      have h2 := monotonicRKStages_isStageSolution s (fun y : ℝ ↦ (1 : ℝ) * y) h 1
      rw [ButcherTableau.isStageSolution_iff_forall] at h2
      have h2i := h2 i
      simp only [one_mul, smul_eq_mul] at h2i
      have hstages :
          ∀ j : Fin (s + 1),
            monotonicRKStages s (fun _ (y : ℝ) ↦ y) h 0 1 j.1 = monotonicInternalEval s j.1 h := by
        intro j
        simpa [mul_one, one_smul] using monotonicRKStages_linear hs 1 h 0 (1 : ℝ) j.1
      simp_rw [hstages] at h2i
      have heval_sum :
          (∑ j : Fin (s + 1),
              Polynomial.C (T.matrix i j) * monotonicInternalPoly s j.1).eval h =
            ∑ j : Fin (s + 1), T.matrix i j * monotonicInternalEval s j.1 h := by
        change Polynomial.evalRingHom h _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [monotonicInternalEval_def]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
        heval_sum, ← monotonicInternalEval_def]
      exact h2i.symm
    have hstage_z := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z) hstage_poly
    have heval2_sum :
        (∑ j : Fin (s + 1),
            Polynomial.C (T.matrix i j) * monotonicInternalPoly s j.1).eval₂
            (algebraMap ℝ ℂ) z =
          ∑ j : Fin (s + 1), (T.matrix i j : ℂ) * u j := by
      change Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      heval2_sum] at hstage_z
    exact hstage_z.trans (add_comm _ _)
  have hinv_u : (T.stabilityPencil z)⁻¹ *ᵥ 1 = u := by
    rw [← hu_sol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
  rw [T.stabilityFunction_of_det_ne_zero hdet_ne, hinv_u, dotProduct]
  have hpoly_z := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z)
    (stabilityPoly_eq_one_add_X_mul_sum hs)
  have heval2_wsum :
      (∑ i : Fin (s + 1),
          Polynomial.C ((monotonicButcherTableau s).weights i) *
            monotonicInternalPoly s i.1).eval₂ (algebraMap ℝ ℂ) z =
        ∑ i : Fin (s + 1),
          ((monotonicButcherTableau s).weights i : ℂ) * u i := by
    change Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    heval2_wsum] at hpoly_z
  simpa [T, u, ButcherTableau.complexWeights_apply] using hpoly_z.symm

/-- Along the real axis `z = (x : ℂ)`, `(monotonicButcherTableau s).stabilityFunction (x : ℂ)`
coincides with `monotonicStabilityEval s x` for `s ≥ 3`. -/
theorem monotonicButcherTableau_stabilityFunction_ofReal {s : ℕ} (hs : 3 ≤ s) (x : ℝ) :
    (monotonicButcherTableau s).stabilityFunction (x : ℂ) =
      (monotonicStabilityEval s x : ℂ) := by
  rw [monotonicButcherTableau_stabilityFunction hs (x : ℂ), monotonicStabilityEval_def]
  exact (Polynomial.hom_eval₂ (monotonicStabilityPoly s)
    (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

end ButcherRepresentation

/-! ### Section 3: Implementation Stage-Count Fit & Local Error Estimator -/

section ImplementationDetails

/-- Empirical monotonicity-interval fit `ρ_s ≈ 0.31 * (s + 0.83)^{1.87}` (Section 3, line 297). -/
noncomputable def monotonicRhoFit (s : ℝ) : ℝ :=
  0.31 * (s + 0.83) ^ (1.87 : ℝ)

/-- Definitional unfolding of `monotonicRhoFit`. -/
theorem monotonicRhoFit_def (s : ℝ) :
    monotonicRhoFit s = 0.31 * (s + 0.83) ^ (1.87 : ℝ) :=
  rfl

/-- Empirical stage-count estimator
`s ≈ -0.8306782178712795 + 1.8547887825836553 * ρ^{0.533871357807877}`
for spectral radius estimate `ρ` (`\label{s_est}`, line 355). -/
noncomputable def monotonicStageEstimate (ρ : ℝ) : ℝ :=
  -0.8306782178712795 + 1.8547887825836553 * ρ ^ (0.533871357807877 : ℝ)

/-- Definitional unfolding of `monotonicStageEstimate`. -/
theorem monotonicStageEstimate_def (ρ : ℝ) :
    monotonicStageEstimate ρ =
      -0.8306782178712795 + 1.8547887825836553 * ρ ^ (0.533871357807877 : ℝ) :=
  rfl

/-- Dimensionally consistent local error estimator `(1 / 5) (y₀ - y₁ + h f(t₀ + h, y₁))`
matching the leading local error `(1 / 10) h^2 y''(t₀)` when `y₁ = y(t₀ + h) + O(h^3)`. -/
noncomputable def monotonicErrorEstimateCorrected {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (y₀ y₁ : E) : E :=
  (1 / 5 : ℝ) • (y₀ - y₁ + h • f (t₀ + h) y₁)

/-- Definitional unfolding of `monotonicErrorEstimateCorrected`. -/
theorem monotonicErrorEstimateCorrected_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (y₀ y₁ : E) :
    monotonicErrorEstimateCorrected f h t₀ y₀ y₁ =
      (1 / 5 : ℝ) • (y₀ - y₁ + h • f (t₀ + h) y₁) :=
  rfl

/-- Literal printed expression `(1 / 10) (y₀ - y₁ + f(t₀ + h, y₁))` from display `\label{errest}`
(line 367, where the step-size factor `h` multiplying `f(t₀ + h, y₁)` is omitted). -/
noncomputable def monotonicErrorEstimateLiteral {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (y₀ y₁ : E) : E :=
  (1 / 10 : ℝ) • (y₀ - y₁ + f (t₀ + h) y₁)

/-- Definitional unfolding of `monotonicErrorEstimateLiteral`. -/
theorem monotonicErrorEstimateLiteral_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (y₀ y₁ : E) :
    monotonicErrorEstimateLiteral f h t₀ y₀ y₁ =
      (1 / 10 : ℝ) • (y₀ - y₁ + f (t₀ + h) y₁) :=
  rfl

/-- Exact algebraic Taylor consistency identity for `monotonicErrorEstimateCorrected`: if
`y(t₀ + h) = y₀ + h • y'₀ + ((1 / 2) * h ^ 2) • y''₀ + r_y` and
`f(t₀ + h, y₁) = y'₀ + h • y''₀ + r_f`, then
`(1 / 5) • (y₀ - y₁ + h • f(t₀ + h, y₁)) = ((1 / 10) * h ^ 2) • y''₀ +
(1 / 5) • (y(t₀ + h) - y₁ - r_y + h • r_f)`. -/
theorem monotonicErrorEstimateCorrected_taylor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (h t₀ : ℝ) (y₀ y₁ y_exact y'₀ y''₀ r_y r_f : E)
    (hy : y_exact = y₀ + h • y'₀ + ((1 / 2 : ℝ) * h ^ 2) • y''₀ + r_y)
    (hf : f (t₀ + h) y₁ = y'₀ + h • y''₀ + r_f) :
    monotonicErrorEstimateCorrected f h t₀ y₀ y₁ =
      ((1 / 10 : ℝ) * h ^ 2) • y''₀ +
        (1 / 5 : ℝ) • (y_exact - y₁ - r_y + h • r_f) := by
  rw [monotonicErrorEstimateCorrected_def, hf]
  have hy0 : y₀ = y_exact - h • y'₀ - ((1 / 2 : ℝ) * h ^ 2) • y''₀ - r_y := by
    rw [hy]
    abel
  rw [hy0]
  simp only [smul_add, smul_sub, smul_smul]
  module

end ImplementationDetails

end Papers.arxiv_2504_00323
