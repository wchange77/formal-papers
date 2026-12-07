module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2405_08771.SparseRegression

/-!
# Multi-Objective Soft-Constraint SINDy, Penalty Recovery, and Error Metrics

Formalization under standard Lean axioms of the attractor derivative formulas, multi-objective
soft-constraint sparse regression, penalty-limit recovery of hard-constrained SINDy, and
model-discovery accuracy metrics from Sections 3.1, 3.3, and 5.1 of Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`, `manuscript_arxiv.tex`):

1. **Attractor derivatives, multi-objective soft constraints, and penalty-limit recovery**
   (Sections 3.1 & 3.3, `\eqref{musindy}`, `\eqref{musindy_stack}`, `\eqref{musindy_fail}`):
   analytical derivatives of $K$-harmonic Fourier limit cycles, fixed-point loss reduction, Pareto
   efficiency of `musindyMultiObj` on `Multiobjective.IsEfficient`, equivalence of
   `musindyObjective` with row-weighted stacked SINDy, $O(1/\alpha)$ attractor residual bound for
   `0 ≤ lam`, lower semicontinuity of `Matrix.entryZeroNorm`, and recovery of hard-constrained
   $\ell_0$-penalized regression (`\eqref{musindy_fail}`) as $\alpha \to +\infty$.
2. **Relative Frobenius coefficient error and sparsity-pattern equivalence**
   (Section 5.1, Eq. (8), lines 387–391): `modelCoeffError` and `SameSparsityPattern` with zero/pos
   characterizations and `Matrix.entryZeroNorm` invariance.

## Main declarations

- `fourierCycleState`, `fourierCycleDeriv`, `hasDerivAt_fourierCycleState`, `transientLoss`,
  `attractorLoss`, `attractorLoss_fixedPoint`, `musindyMultiObj`, `musindyObjective`,
  `stackedDeriv`, `stackedLibrary`, `frobenius_norm_sq_fromRows`, `musindyObjective_eq_stacked`,
  `musindyObjective_one_eq_sindy`, `isEfficient_of_isMinOn_musindy`,
  `attractorLoss_le_of_isMinOn_musindy`, `tendsto_attractorLoss_of_isMinOn_musindy`,
  `eventually_entryZeroNorm_le_of_tendsto`, `isMinOn_sindyL0Objective_of_tendsto_musindy`,
  `isMinOn_hardConstrained_sindy_of_tendsto_musindy`.
- `modelCoeffError`, `modelCoeffError_nonneg`, `modelCoeffError_self`,
  `modelCoeffError_eq_zero_iff`, `modelCoeffError_pos_iff`, `SameSparsityPattern`,
  `sameSparsityPattern_iff`, `entryZeroNorm_eq_of_sameSparsityPattern`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 3.1 (`\label{sec:method}`, lines 176–188);
  Section 3.3 (`\eqref{musindy}`, `\eqref{musindy_stack}`, lines 212–236).
- Section 5.1 (`\label{sec:results}`, Eq. (8), lines 387–391).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

open Matrix
open scoped Matrix

/-! ### 1. Attractor Derivatives, Multi-Objective Sparse Regression, and Penalty-Limit Recovery -/

section MultiObjectiveSINDy

open scoped Matrix.Norms.Frobenius

private lemma frobenius_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ r : m, ∑ c : n, (M r c) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Real $K$-harmonic Fourier-series state representation of a periodic limit-cycle attractor
with fundamental angular frequency $\omega$:
$x_i(t) = a_{0,i} + \sum_{k=0}^{K-1} (a_{k,i}\cos((k+1)\omega t) + b_{k,i}\sin((k+1)\omega t))$. -/
noncomputable def fourierCycleState {n K : ℕ} (ω : ℝ) (a0 : Fin n → ℝ)
    (a b : Fin K → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  a0 i + ∑ k : Fin K, (a k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t) +
    b k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t))

lemma fourierCycleState_def {n K : ℕ} (ω : ℝ) (a0 : Fin n → ℝ) (a b : Fin K → Fin n → ℝ) :
    fourierCycleState ω a0 a b = fun t i ↦ a0 i + ∑ k : Fin K,
      (a k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t) +
        b k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t)) := rfl
@[simp, grind =] lemma fourierCycleState_apply {n K : ℕ} (ω : ℝ) (a0 : Fin n → ℝ)
    (a b : Fin K → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    fourierCycleState ω a0 a b t i = a0 i + ∑ k : Fin K,
      (a k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t) +
        b k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t)) := rfl

/-- Analytical time derivative $\dot{x}_i(t)$ of the $K$-harmonic Fourier-series limit-cycle
representation `fourierCycleState`. -/
noncomputable def fourierCycleDeriv {n K : ℕ} (ω : ℝ) (a b : Fin K → Fin n → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin K, (((k : ℕ) + 1 : ℝ) * ω) * (-a k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t) +
    b k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t))

lemma fourierCycleDeriv_def {n K : ℕ} (ω : ℝ) (a b : Fin K → Fin n → ℝ) :
    fourierCycleDeriv ω a b = fun t i ↦ ∑ k : Fin K, (((k : ℕ) + 1 : ℝ) * ω) *
      (-a k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t) +
        b k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t)) := rfl
@[simp, grind =] lemma fourierCycleDeriv_apply {n K : ℕ} (ω : ℝ) (a b : Fin K → Fin n → ℝ)
    (t : ℝ) (i : Fin n) :
    fourierCycleDeriv ω a b t i = ∑ k : Fin K, (((k : ℕ) + 1 : ℝ) * ω) *
      (-a k i * Real.sin (((k : ℕ) + 1 : ℝ) * ω * t) +
        b k i * Real.cos (((k : ℕ) + 1 : ℝ) * ω * t)) := rfl

/-- Exact analytical time derivative of a $K$-harmonic Fourier-series limit cycle: for every
$t \in \mathbb{R}$ and coordinate $i \in \mathrm{Fin}\,n$, `s ↦ fourierCycleState ω a0 a b s i`
has derivative `fourierCycleDeriv ω a b t i` at `t`. -/
theorem hasDerivAt_fourierCycleState {n K : ℕ} (ω : ℝ) (a0 : Fin n → ℝ)
    (a b : Fin K → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ fourierCycleState ω a0 a b s i) (fourierCycleDeriv ω a b t i) t := by
  simp only [fourierCycleState_apply, fourierCycleDeriv_apply]
  refine HasDerivAt.const_add (a0 i) (HasDerivAt.fun_sum fun k _ ↦ ?_)
  let c : ℝ := ((k : ℕ) + 1 : ℝ) * ω
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t :=
    ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-Real.sin (c * t) * c) t :=
    (Real.hasDerivAt_cos (c * t)).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t :=
    (Real.hasDerivAt_sin (c * t)).comp t hlin
  exact ((hcos.const_mul (a k i)).add (hsin.const_mul (b k i))).congr_deriv (by ring)

/-- Transient data fit error
$J_{\mathrm{tr}}(\Xi) = \|\dot{X}_{\mathrm{tr}} - \Theta_{\mathrm{tr}} \Xi\|_F^2$. -/
noncomputable def transientLoss {mtr d n : Type*} [Fintype mtr] [Fintype d] [Fintype n]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ) (Ξ : Matrix d n ℝ) : ℝ :=
  ‖Xtrdot - Θtr * Ξ‖ ^ 2

lemma transientLoss_def {mtr d n : Type*} [Fintype mtr] [Fintype d] [Fintype n]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ) (Ξ : Matrix d n ℝ) :
    transientLoss Xtrdot Θtr Ξ = ‖Xtrdot - Θtr * Ξ‖ ^ 2 := rfl
lemma transientLoss_nonneg {mtr d n : Type*} [Fintype mtr] [Fintype d] [Fintype n]
    (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ) (Ξ : Matrix d n ℝ) :
    0 ≤ transientLoss Xtrdot Θtr Ξ := sq_nonneg _

/-- Attractor data fit error
$J_{\mathrm{att}}(\Xi) = \|\dot{X}_{\mathrm{att}} - \Theta_{\mathrm{att}} \Xi\|_F^2$. -/
noncomputable def attractorLoss {ratt d n : Type*} [Fintype ratt] [Fintype d] [Fintype n]
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) : ℝ :=
  ‖Xattdot - Θatt * Ξ‖ ^ 2

lemma attractorLoss_def {ratt d n : Type*} [Fintype ratt] [Fintype d] [Fintype n]
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) :
    attractorLoss Xattdot Θatt Ξ = ‖Xattdot - Θatt * Ξ‖ ^ 2 := rfl
lemma attractorLoss_nonneg {ratt d n : Type*} [Fintype ratt] [Fintype d] [Fintype n]
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) :
    0 ≤ attractorLoss Xattdot Θatt Ξ := sq_nonneg _

/-- For fixed-point attractor samples ($\dot{X}_{\mathrm{att}} = 0$),
$J_{\mathrm{att}}(\Xi) = \|\Theta_{\mathrm{att}} \Xi\|_F^2$. -/
theorem attractorLoss_fixedPoint {ratt d n : Type*} [Fintype ratt] [Fintype d] [Fintype n]
    (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) :
    attractorLoss (0 : Matrix ratt n ℝ) Θatt Ξ = ‖Θatt * Ξ‖ ^ 2 := by simp [attractorLoss_def]

/-- Bi-objective vector `(transientLoss Xtrdot Θtr Ξ, attractorLoss Xattdot Θatt Ξ)` for Pareto
efficiency analysis. -/
noncomputable def musindyMultiObj {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) : Fin 2 → ℝ :=
  ![transientLoss Xtrdot Θtr Ξ, attractorLoss Xattdot Θatt Ξ]

lemma musindyMultiObj_def {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (Ξ : Matrix d n ℝ) :
    musindyMultiObj Xtrdot Θtr Xattdot Θatt Ξ =
      ![transientLoss Xtrdot Θtr Ξ, attractorLoss Xattdot Θatt Ξ] := rfl

/-- Multi-objective SINDy cost function
$J_{\mathrm{tr}}(\Xi) + \alpha J_{\mathrm{att}}(\Xi) + \lambda \|\Xi\|_0$. -/
noncomputable def musindyObjective {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α lam : ℝ) (Ξ : Matrix d n ℝ) : ℝ :=
  transientLoss Xtrdot Θtr Ξ + α * attractorLoss Xattdot Θatt Ξ + lam * (Ξ.entryZeroNorm : ℝ)

lemma musindyObjective_def {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (α lam : ℝ) (Ξ : Matrix d n ℝ) :
    musindyObjective Xtrdot Θtr Xattdot Θatt α lam Ξ =
      transientLoss Xtrdot Θtr Ξ + α * attractorLoss Xattdot Θatt Ξ +
        lam * (Ξ.entryZeroNorm : ℝ) := rfl

/-- Row-weighted stacked derivative matrix
$[\dot{X}_{\mathrm{tr}}; \sqrt{\alpha}\,\dot{X}_{\mathrm{att}}]$. -/
noncomputable def stackedDeriv {mtr ratt n : Type*}
    (Xtrdot : Matrix mtr n ℝ) (Xattdot : Matrix ratt n ℝ) (α : ℝ) : Matrix (mtr ⊕ ratt) n ℝ :=
  Matrix.fromRows Xtrdot (Real.sqrt α • Xattdot)

/-- Row-weighted stacked library matrix
$[\Theta_{\mathrm{tr}}; \sqrt{\alpha}\,\Theta_{\mathrm{att}}]$. -/
noncomputable def stackedLibrary {mtr ratt d : Type*}
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) : Matrix (mtr ⊕ ratt) d ℝ :=
  Matrix.fromRows Θtr (Real.sqrt α • Θatt)

lemma stackedDeriv_def {mtr ratt n : Type*}
    (Xtrdot : Matrix mtr n ℝ) (Xattdot : Matrix ratt n ℝ) (α : ℝ) :
    stackedDeriv Xtrdot Xattdot α = Matrix.fromRows Xtrdot (Real.sqrt α • Xattdot) := rfl
lemma stackedLibrary_def {mtr ratt d : Type*}
    (Θtr : Matrix mtr d ℝ) (Θatt : Matrix ratt d ℝ) (α : ℝ) :
    stackedLibrary Θtr Θatt α = Matrix.fromRows Θtr (Real.sqrt α • Θatt) := rfl

/-- Exact squared Frobenius norm identity for block-row stacked matrices. -/
theorem frobenius_norm_sq_fromRows {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) : ‖Matrix.fromRows A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_sq_eq_sum, frobenius_sq_eq_sum, frobenius_sq_eq_sum, Fintype.sum_sum_type]; rfl

/-- Exact equivalence between the multi-objective SINDy cost and standard SINDy on
`stackedDeriv Xtrdot Xattdot α` and `stackedLibrary Θtr Θatt α` for `0 ≤ α`. -/
theorem musindyObjective_eq_stacked {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) {α : ℝ} (hα : 0 ≤ α) (lam : ℝ)
    (Ξ : Matrix d n ℝ) :
    musindyObjective Xtrdot Θtr Xattdot Θatt α lam Ξ =
      sindyL0Objective (stackedDeriv Xtrdot Xattdot α) (stackedLibrary Θtr Θatt α) lam Ξ := by
  have hres : stackedDeriv Xtrdot Xattdot α - stackedLibrary Θtr Θatt α * Ξ =
      Matrix.fromRows (Xtrdot - Θtr * Ξ) (Real.sqrt α • (Xattdot - Θatt * Ξ)) := by
    rw [stackedDeriv_def, stackedLibrary_def, Matrix.fromRows_mul, Matrix.smul_mul]
    ext (i | j) c <;> simp [mul_sub]
  rw [sindyL0Objective_def, hres, frobenius_norm_sq_fromRows, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg α), mul_pow, Real.sq_sqrt hα]; rfl

/-- At `α = 1`, `musindyObjective` reduces to standard SINDy on unweighted stacked matrices. -/
theorem musindyObjective_one_eq_sindy {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) :
    musindyObjective Xtrdot Θtr Xattdot Θatt 1 lam Ξ =
      sindyL0Objective (Matrix.fromRows Xtrdot Xattdot) (Matrix.fromRows Θtr Θatt) lam Ξ := by
  simpa [stackedDeriv_def, stackedLibrary_def] using
    musindyObjective_eq_stacked Xtrdot Θtr Xattdot Θatt zero_le_one lam Ξ

/-- For `0 < α`, any minimizer `Ξ ∈ S` of `musindyObjective Xtrdot Θtr Xattdot Θatt α 0` over `S`
is Pareto efficient for `musindyMultiObj Xtrdot Θtr Xattdot Θatt` on `S`. -/
theorem isEfficient_of_isMinOn_musindy {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] (Xtrdot : Matrix mtr n ℝ) (Θtr : Matrix mtr d ℝ)
    (Xattdot : Matrix ratt n ℝ) (Θatt : Matrix ratt d ℝ) {α : ℝ} (hα : 0 < α)
    (S : Set (Matrix d n ℝ)) {Ξ : Matrix d n ℝ} (hΞS : Ξ ∈ S)
    (hmin : IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α 0) S Ξ) :
    Multiobjective.IsEfficient S (musindyMultiObj Xtrdot Θtr Xattdot Θatt) Ξ := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj hΞS
    (w := ![1, α]) (fun i ↦ by fin_cases i <;> [exact zero_lt_one; exact hα]) fun Ξ' hΞ'S ↦ ?_
  have hle : musindyObjective Xtrdot Θtr Xattdot Θatt α 0 Ξ ≤
      musindyObjective Xtrdot Θtr Xattdot Θatt α 0 Ξ' := hmin hΞ'S
  simpa [Multiobjective.weightedObj_fin_two, musindyMultiObj_def, musindyObjective_def] using hle

/-- Quantitative $O(1 / \alpha)$ attractor residual bound and $\ell_0$-penalized transient loss
bound for minimizers of `musindyObjective` when `0 < α` and `0 ≤ lam`. -/
theorem attractorLoss_le_of_isMinOn_musindy {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {S : Set (Matrix d n ℝ)}
    {Ξfeas Ξ : Matrix d n ℝ} (hfeas_mem : Ξfeas ∈ S) (hfeas : Θatt * Ξfeas = Xattdot)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hmin : IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α lam) S Ξ) :
    attractorLoss Xattdot Θatt Ξ ≤
        (transientLoss Xtrdot Θtr Ξfeas + lam * (Ξfeas.entryZeroNorm : ℝ)) / α ∧
      transientLoss Xtrdot Θtr Ξ + lam * (Ξ.entryZeroNorm : ℝ) ≤
        transientLoss Xtrdot Θtr Ξfeas + lam * (Ξfeas.entryZeroNorm : ℝ) := by
  have hle : musindyObjective Xtrdot Θtr Xattdot Θatt α lam Ξ ≤
      musindyObjective Xtrdot Θtr Xattdot Θatt α lam Ξfeas := hmin hfeas_mem
  have hatt0 : attractorLoss Xattdot Θatt Ξfeas = 0 := by simp [attractorLoss_def, hfeas]
  rw [musindyObjective_def, musindyObjective_def, hatt0, mul_zero, add_zero] at hle
  have htr_nn : 0 ≤ transientLoss Xtrdot Θtr Ξ := transientLoss_nonneg _ _ _
  have hatt_nn : 0 ≤ attractorLoss Xattdot Θatt Ξ := attractorLoss_nonneg _ _ _
  have hpen_nn : 0 ≤ lam * (Ξ.entryZeroNorm : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
  have hα_att : attractorLoss Xattdot Θatt Ξ * α ≤
      transientLoss Xtrdot Θtr Ξfeas + lam * (Ξfeas.entryZeroNorm : ℝ) := by linarith
  have htr_le : transientLoss Xtrdot Θtr Ξ + lam * (Ξ.entryZeroNorm : ℝ) ≤
      transientLoss Xtrdot Θtr Ξfeas + lam * (Ξfeas.entryZeroNorm : ℝ) := by
    nlinarith [mul_nonneg hα.le hatt_nn]
  exact ⟨(le_div_iff₀ hα).mpr hα_att, htr_le⟩

private lemma tendsto_attractorLoss_of_le_atTop {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {S : Set (Matrix d n ℝ)}
    {Ξfeas : Matrix d n ℝ} (hfeas_mem : Ξfeas ∈ S) (hfeas : Θatt * Ξfeas = Xattdot)
    {l : Filter ℝ} (hl : l ≤ Filter.atTop) {lam : ℝ} (hlam : 0 ≤ lam) {Ξ : ℝ → Matrix d n ℝ}
    (hΞ : ∀ᶠ α in l, IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α lam) S (Ξ α)) :
    Filter.Tendsto (fun α ↦ attractorLoss Xattdot Θatt (Ξ α)) l (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := transientLoss Xtrdot Θtr Ξfeas + lam * (Ξfeas.entryZeroNorm : ℝ)
  have hC_nn : 0 ≤ C :=
    add_nonneg (transientLoss_nonneg _ _ _) (mul_nonneg hlam (Nat.cast_nonneg _))
  have hdiv_nn : 0 ≤ C / ε := div_nonneg hC_nn hε.le
  refine (hΞ.and ((Filter.eventually_ge_atTop (C / ε + 1)).filter_mono hl)).mono
    fun α ⟨hmin, hα⟩ ↦ ?_
  have hα_pos : 0 < α := by linarith
  have hbound := (attractorLoss_le_of_isMinOn_musindy hfeas_mem hfeas hα_pos hlam hmin).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (attractorLoss_nonneg _ _ _)]
  have hlt : C / α < ε := by
    rw [div_lt_iff₀ hα_pos, mul_comm]; exact (div_lt_iff₀ hε).mp (by linarith)
  exact lt_of_le_of_lt hbound hlt

/-- Hard-constraint residual limit as $\alpha \to +\infty$: when `S` contains a feasible
`Ξfeas ∈ S` satisfying `Θatt * Ξfeas = Xattdot` and `0 ≤ lam`, along any family `Ξ` eventually
minimizing `musindyObjective Xtrdot Θtr Xattdot Θatt α lam` on `S`, `attractorLoss` converges to
`0` along `Filter.atTop`. -/
theorem tendsto_attractorLoss_of_isMinOn_musindy {mtr ratt d n : Type*} [Fintype mtr] [Fintype ratt]
    [Fintype d] [Fintype n] {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {S : Set (Matrix d n ℝ)}
    {Ξfeas : Matrix d n ℝ} (hfeas_mem : Ξfeas ∈ S) (hfeas : Θatt * Ξfeas = Xattdot)
    {lam : ℝ} (hlam : 0 ≤ lam) {Ξ : ℝ → Matrix d n ℝ}
    (hΞ : ∀ᶠ α in Filter.atTop,
      Ξ α ∈ S ∧ IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α lam) S (Ξ α)) :
    Filter.Tendsto (fun α ↦ attractorLoss Xattdot Θatt (Ξ α)) Filter.atTop (nhds 0) :=
  tendsto_attractorLoss_of_le_atTop hfeas_mem hfeas le_rfl hlam (hΞ.mono fun _ h ↦ h.2)

/-- Lower semicontinuity of `Matrix.entryZeroNorm` along any filter: if `Ξ` converges entrywise to
`Ξstar`, then eventually `Ξstar.entryZeroNorm ≤ (Ξ a).entryZeroNorm`. -/
theorem eventually_entryZeroNorm_le_of_tendsto {α d n : Type*} [Fintype d] [Fintype n]
    {l : Filter α} {Ξ : α → Matrix d n ℝ} {Ξstar : Matrix d n ℝ}
    (htend : Filter.Tendsto Ξ l (nhds Ξstar)) :
    ∀ᶠ a in l, Ξstar.entryZeroNorm ≤ (Ξ a).entryZeroNorm := by
  let S : Finset (d × n) := {p : d × n | Ξstar p.1 p.2 ≠ 0}.toFinite.toFinset
  have hall : ∀ p ∈ S, ∀ᶠ a in l, Ξ a p.1 p.2 ≠ 0 := fun p hp ↦ by
    have hp_ne : Ξstar p.1 p.2 ≠ 0 := by simpa [S] using hp
    have hcont : Continuous fun M : Matrix d n ℝ ↦ M p.1 p.2 := by fun_prop
    exact ((hcont.tendsto Ξstar).comp htend).eventually_ne hp_ne
  refine ((Filter.eventually_all_finset S).mpr hall).mono fun a ha ↦ ?_
  rw [Matrix.entryZeroNorm_def, Matrix.entryZeroNorm_def]
  exact Finset.card_le_card fun p hp ↦ by simpa using ha p hp

private lemma continuous_frobenius_residual_sq {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) :
    Continuous fun Ξ : Matrix d n ℝ ↦ ‖Xdot - Θ * Ξ‖ ^ 2 := by
  have heq : (fun Ξ : Matrix d n ℝ ↦ ‖Xdot - Θ * Ξ‖ ^ 2) =
      fun Ξ ↦ ∑ r : m, ∑ i : n, (Xdot r i - ∑ j : d, Θ r j * Ξ j i) ^ 2 := by
    ext Ξ; rw [frobenius_sq_eq_sum]; rfl
  rw [heq]; fun_prop

/-- Exact penalty-limit recovery of hard-constrained $\ell_0$-penalized sparse regression as
$\alpha \to +\infty$: along any nontrivial filter `l ≤ Filter.atTop` on which `Ξ α` converges to
`Ξstar` and eventually minimizes `musindyObjective Xtrdot Θtr Xattdot Θatt α lam` on `S` (with
`0 ≤ lam` and a feasible `Ξfeas ∈ S` satisfying `Θatt * Ξfeas = Xattdot`), `Ξstar` satisfies
`Θatt * Ξstar = Xattdot` and minimizes `sindyL0Objective Xtrdot Θtr lam` on
`{Ξ' ∈ S | Θatt * Ξ' = Xattdot}`. -/
theorem isMinOn_sindyL0Objective_of_tendsto_musindy {mtr ratt d n : Type*} [Fintype mtr]
    [Fintype ratt] [Fintype d] [Fintype n] {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ} {S : Set (Matrix d n ℝ)}
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ Filter.atTop) {lam : ℝ} (hlam : 0 ≤ lam)
    {Ξ : ℝ → Matrix d n ℝ} {Ξstar : Matrix d n ℝ} (htend : Filter.Tendsto Ξ l (nhds Ξstar))
    (hmin : ∀ᶠ α in l, IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α lam) S (Ξ α))
    (hfeas : ∃ Ξfeas ∈ S, Θatt * Ξfeas = Xattdot) :
    Θatt * Ξstar = Xattdot ∧
      IsMinOn (sindyL0Objective Xtrdot Θtr lam) {Ξ' ∈ S | Θatt * Ξ' = Xattdot} Ξstar := by
  obtain ⟨Ξ₀, hΞ₀S, hΞ₀att⟩ := hfeas
  have hatt_zero := tendsto_attractorLoss_of_le_atTop hΞ₀S hΞ₀att hl hlam hmin
  have hatt_lim := ((continuous_frobenius_residual_sq Xattdot Θatt).tendsto Ξstar).comp htend
  have hatt_eq : attractorLoss Xattdot Θatt Ξstar = 0 := tendsto_nhds_unique hatt_lim hatt_zero
  have hstar_feas : Θatt * Ξstar = Xattdot := by
    rw [attractorLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hatt_eq
    exact hatt_eq.symm
  refine ⟨hstar_feas, fun Ξ' ⟨hΞ'S, hΞ'att⟩ ↦ ?_⟩
  change sindyL0Objective Xtrdot Θtr lam Ξstar ≤ sindyL0Objective Xtrdot Θtr lam Ξ'
  have hpos : ∀ᶠ α in l, 0 < α := (Filter.eventually_gt_atTop (0 : ℝ)).filter_mono hl
  have hlsc := eventually_entryZeroNorm_le_of_tendsto htend
  have hev : ∀ᶠ α in l, transientLoss Xtrdot Θtr (Ξ α) + lam * (Ξstar.entryZeroNorm : ℝ) ≤
      sindyL0Objective Xtrdot Θtr lam Ξ' :=
    (hpos.and (hmin.and hlsc)).mono fun α ⟨hα, hmin_α, hlsc_α⟩ ↦ by
      have htr_le := (attractorLoss_le_of_isMinOn_musindy hΞ'S hΞ'att hα hlam hmin_α).2
      have hpen_le : lam * (Ξstar.entryZeroNorm : ℝ) ≤ lam * ((Ξ α).entryZeroNorm : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlsc_α) hlam
      rw [sindyL0Objective_def, ← transientLoss_def]; linarith
  have htr_tend : Filter.Tendsto
      (fun α ↦ transientLoss Xtrdot Θtr (Ξ α) + lam * (Ξstar.entryZeroNorm : ℝ)) l
      (nhds (sindyL0Objective Xtrdot Θtr lam Ξstar)) := by
    rw [sindyL0Objective_def, ← transientLoss_def]
    exact (((continuous_frobenius_residual_sq Xtrdot Θtr).tendsto Ξstar).comp htend).add
      tendsto_const_nhds
  exact le_of_tendsto htr_tend hev

/-- Penalty-limit recovery of vectorized hard-constrained SINDy as $\alpha \to +\infty$: when
`S = {Ξ' | C *ᵥ Ξ'.vec = dvec}` is closed under convergence and contains a jointly feasible `Ξfeas`
satisfying `combinedConstraint Θatt C *ᵥ Ξfeas.vec = Sum.elim Xattdot.vec dvec`, any cluster point
`Ξstar` of minimizers of `musindyObjective` over `S` satisfies the full combined hard constraint
`combinedConstraint Θatt C *ᵥ Ξstar.vec = Sum.elim Xattdot.vec dvec` and minimizes
`sindyL0Objective Xtrdot Θtr lam` over that combined constraint set. -/
theorem isMinOn_hardConstrained_sindy_of_tendsto_musindy {mtr ratt d n p : Type*}
    [Fintype mtr] [Fintype ratt] [Fintype d] [Fintype n] [DecidableEq n]
    {Xtrdot : Matrix mtr n ℝ} {Θtr : Matrix mtr d ℝ}
    {Xattdot : Matrix ratt n ℝ} {Θatt : Matrix ratt d ℝ}
    {C : Matrix p (n × d) ℝ} {dvec : p → ℝ}
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ Filter.atTop) {lam : ℝ} (hlam : 0 ≤ lam)
    {Ξ : ℝ → Matrix d n ℝ} {Ξstar : Matrix d n ℝ} (htend : Filter.Tendsto Ξ l (nhds Ξstar))
    (hmem : ∀ᶠ α in l, C *ᵥ (Ξ α).vec = dvec)
    (hmin : ∀ᶠ α in l, IsMinOn (musindyObjective Xtrdot Θtr Xattdot Θatt α lam)
      {Ξ' | C *ᵥ Ξ'.vec = dvec} (Ξ α))
    (hfeas : ∃ Ξfeas : Matrix d n ℝ,
      combinedConstraint Θatt C *ᵥ Ξfeas.vec = Sum.elim Xattdot.vec dvec) :
    combinedConstraint Θatt C *ᵥ Ξstar.vec = Sum.elim Xattdot.vec dvec ∧
      IsMinOn (sindyL0Objective Xtrdot Θtr lam)
        {Ξ' | combinedConstraint Θatt C *ᵥ Ξ'.vec = Sum.elim Xattdot.vec dvec} Ξstar := by
  have hvec_iff : ∀ M : Matrix d n ℝ,
      blockDiagLibrary Θatt *ᵥ M.vec = Xattdot.vec ↔ Θatt * M = Xattdot := fun M ↦ by
    rw [blockDiagLibrary_mulVec_vec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    ext k i; exact congrFun h (i, k)
  obtain ⟨Ξ₀, hΞ₀⟩ := hfeas
  obtain ⟨hΞ₀_att, hΞ₀_C⟩ :=
    (combinedConstraint_mulVec_eq_iff Θatt C Xattdot.vec dvec Ξ₀.vec).mp hΞ₀
  have hstar_C : C *ᵥ Ξstar.vec = dvec := by
    ext q
    have hcont : Continuous fun M : Matrix d n ℝ ↦ (C *ᵥ M.vec) q := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vec]; fun_prop
    exact tendsto_nhds_unique ((hcont.tendsto Ξstar).comp htend)
      (tendsto_const_nhds.congr' (hmem.mono fun α hα ↦ (congrFun hα q).symm))
  obtain ⟨hstar_att, hstar_min⟩ := isMinOn_sindyL0Objective_of_tendsto_musindy hl hlam htend hmin
    ⟨Ξ₀, hΞ₀_C, (hvec_iff Ξ₀).mp hΞ₀_att⟩
  have hset_eq : {Ξ' : Matrix d n ℝ |
      combinedConstraint Θatt C *ᵥ Ξ'.vec = Sum.elim Xattdot.vec dvec} =
      {Ξ' ∈ {M : Matrix d n ℝ | C *ᵥ M.vec = dvec} | Θatt * Ξ' = Xattdot} := by
    ext M; simp only [Set.mem_ofPred_eq, combinedConstraint_mulVec_eq_iff, hvec_iff, and_comm]
  exact ⟨(combinedConstraint_mulVec_eq_iff Θatt C Xattdot.vec dvec Ξstar.vec).mpr
    ⟨(hvec_iff Ξstar).mpr hstar_att, hstar_C⟩, hset_eq.symm ▸ hstar_min⟩

end MultiObjectiveSINDy

/-! ### 2. Relative Frobenius coefficient error and sparsity-pattern equivalence -/

section ErrorAndSparsity

open scoped Matrix.Norms.Frobenius

/-- Relative Frobenius coefficient error
$\|\Xi - \Xi_{\mathrm{true}}\|_F / \|\Xi_{\mathrm{true}}\|_F$ between an identified coefficient
matrix $\Xi$ and a reference coefficient matrix $\Xi_{\mathrm{true}}$. -/
noncomputable def modelCoeffError {d n : Type*} [Fintype d] [Fintype n]
    (Ξ Ξtrue : Matrix d n ℝ) : ℝ := ‖Ξ - Ξtrue‖ / ‖Ξtrue‖

lemma modelCoeffError_def {d n : Type*} [Fintype d] [Fintype n] (Ξ Ξtrue : Matrix d n ℝ) :
    modelCoeffError Ξ Ξtrue = ‖Ξ - Ξtrue‖ / ‖Ξtrue‖ := rfl

/-- Nonnegativity of `modelCoeffError`. -/
theorem modelCoeffError_nonneg {d n : Type*} [Fintype d] [Fintype n] (Ξ Ξtrue : Matrix d n ℝ) :
    0 ≤ modelCoeffError Ξ Ξtrue := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact zero relative error when the identified matrix equals the ground-truth matrix. -/
@[simp, grind =] theorem modelCoeffError_self {d n : Type*} [Fintype d] [Fintype n]
    (Ξtrue : Matrix d n ℝ) : modelCoeffError Ξtrue Ξtrue = 0 := by
  rw [modelCoeffError_def, sub_self, norm_zero, zero_div]

/-- For $\Xi_{\mathrm{true}} \ne 0$, `modelCoeffError Ξ Ξtrue` vanishes iff
$\Xi = \Xi_{\mathrm{true}}$. -/
theorem modelCoeffError_eq_zero_iff {d n : Type*} [Fintype d] [Fintype n]
    {Ξ Ξtrue : Matrix d n ℝ} (hΞ : Ξtrue ≠ 0) : modelCoeffError Ξ Ξtrue = 0 ↔ Ξ = Ξtrue := by
  rw [modelCoeffError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hΞ, Or.inl⟩

/-- For $\Xi_{\mathrm{true}} \ne 0$, `modelCoeffError Ξ Ξtrue` is strictly positive iff
$\Xi \ne \Xi_{\mathrm{true}}$. -/
theorem modelCoeffError_pos_iff {d n : Type*} [Fintype d] [Fintype n]
    {Ξ Ξtrue : Matrix d n ℝ} (hΞ : Ξtrue ≠ 0) : 0 < modelCoeffError Ξ Ξtrue ↔ Ξ ≠ Ξtrue :=
  (modelCoeffError_nonneg Ξ Ξtrue).lt_iff_ne'.trans (not_congr (modelCoeffError_eq_zero_iff hΞ))

/-- Entrywise support equivalence between two real coefficient matrices $\Xi$ and
$\Xi_{\mathrm{true}}$. -/
def SameSparsityPattern {d n : Type*} (Ξ Ξtrue : Matrix d n ℝ) : Prop :=
  ∀ j i, (Ξ j i ≠ 0 ↔ Ξtrue j i ≠ 0)

lemma sameSparsityPattern_def {d n : Type*} (Ξ Ξtrue : Matrix d n ℝ) :
    SameSparsityPattern Ξ Ξtrue ↔ ∀ j i, (Ξ j i ≠ 0 ↔ Ξtrue j i ≠ 0) := Iff.rfl
@[simp, grind =] lemma sameSparsityPattern_iff {d n : Type*} {Ξ Ξtrue : Matrix d n ℝ} :
    SameSparsityPattern Ξ Ξtrue ↔ ∀ j i, (Ξ j i ≠ 0 ↔ Ξtrue j i ≠ 0) := Iff.rfl

/-- Reflexivity of `SameSparsityPattern`. -/
theorem SameSparsityPattern.refl {d n : Type*} (Ξ : Matrix d n ℝ) : SameSparsityPattern Ξ Ξ :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameSparsityPattern`. -/
theorem SameSparsityPattern.symm {d n : Type*} {Ξ₁ Ξ₂ : Matrix d n ℝ}
    (h : SameSparsityPattern Ξ₁ Ξ₂) : SameSparsityPattern Ξ₂ Ξ₁ := fun j i ↦ (h j i).symm

/-- Transitivity of `SameSparsityPattern`. -/
theorem SameSparsityPattern.trans {d n : Type*} {Ξ₁ Ξ₂ Ξ₃ : Matrix d n ℝ}
    (h₁₂ : SameSparsityPattern Ξ₁ Ξ₂) (h₂₃ : SameSparsityPattern Ξ₂ Ξ₃) :
    SameSparsityPattern Ξ₁ Ξ₃ := fun j i ↦ (h₁₂ j i).trans (h₂₃ j i)

/-- Matrices with the same sparsity pattern have equal `Matrix.entryZeroNorm`. -/
theorem entryZeroNorm_eq_of_sameSparsityPattern {d n : Type*} [Fintype d] [Fintype n]
    {Ξ Ξtrue : Matrix d n ℝ} (h : SameSparsityPattern Ξ Ξtrue) :
    Ξ.entryZeroNorm = Ξtrue.entryZeroNorm := by
  rw [Matrix.entryZeroNorm_def, Matrix.entryZeroNorm_def]
  congr 1; ext ⟨j, i⟩; simp [sameSparsityPattern_iff.mp h j i]

end ErrorAndSparsity

end Papers.arxiv_2405_08771
