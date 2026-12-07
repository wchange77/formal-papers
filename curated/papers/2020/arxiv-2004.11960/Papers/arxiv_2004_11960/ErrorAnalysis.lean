module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Das, Ian Briggs, Ganesh
   Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy, "An Abstraction-guided Approach to
   Scalable and Rigorous Floating-Point Error Analysis", arXiv:2004.11960 (v1),
   https://arxiv.org/abs/2004.11960. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Error Analysis, Reverse-Mode AD, and Gradual Abstraction Soundness

Formalizes Section 4 (`\label{sec:error-analysis}`, `error-analysis.tex:1-291`) and Figure 1
(`\label{fig:gradual-abstraction}`, `figs/abstraction-fig.pdf`) of Satire (`arXiv:2004.11960v1`).

## Main declarations

- `Papers.arxiv_2004_11960.StraightLineProgram`, `Papers.arxiv_2004_11960.evalExact`,
  `Papers.arxiv_2004_11960.evalRounded`, `Papers.arxiv_2004_11960.totalError`,
  `Papers.arxiv_2004_11960.localError`.
- `Papers.arxiv_2004_11960.stepInputPartial`, `Papers.arxiv_2004_11960.stepNodePartial`,
  `Papers.arxiv_2004_11960.secondOrderRem`, `Papers.arxiv_2004_11960.HasLipschitzStepGrad`,
  `Papers.arxiv_2004_11960.totalError_eq_firstOrder_add_secondOrderRem`,
  `Papers.arxiv_2004_11960.abs_totalError_le`,
  `Papers.arxiv_2004_11960.abs_secondOrderRem_le_mul_sq`,
  `Papers.arxiv_2004_11960.isBigO_secondOrderRem_sq`.
- `Papers.arxiv_2004_11960.adjointNode`, `Papers.arxiv_2004_11960.adjointInput`,
  `Papers.arxiv_2004_11960.reverse_ad_propagated_unroll`,
  `Papers.arxiv_2004_11960.totalError_eq_sum_adjoint`.
- `Papers.arxiv_2004_11960.abs_totalError_concolic_partition_le`,
  `Papers.arxiv_2004_11960.abstractPrefix`, `Papers.arxiv_2004_11960.IsSoundStepBound`,
  `Papers.arxiv_2004_11960.isSoundStepBound_of_abstractPrefix`,
  `Papers.arxiv_2004_11960.gradual_abstraction_soundness`,
  `Papers.arxiv_2004_11960.nonlinearExampleSLP`.

## Source correspondence

- `error-analysis.tex`:
  - Lines 7–58, Eqs. `(6)`–`(8)`: `StraightLineProgram`, `evalExact`,
    `evalRounded`, `isFloatRound_evalRounded`, `totalError`, `localError`.
  - Lines 67–120, Eqs. `(9)`–`(10)`:
    `stepInputPartial`, `stepNodePartial`, `secondOrderRem`,
    `totalError_eq_firstOrder_add_secondOrderRem`, `abs_totalError_le`,
    `abs_secondOrderRem_le_mul_sq`, `isBigO_secondOrderRem_sq`.
  - Lines 180–197: `adjointNode`, `adjointInput`, `reverse_ad_propagated_unroll`,
    `totalError_eq_sum_adjoint`.
  - Lines 235–260, Eq. `(11)`: `abs_totalError_concolic_partition_le`.
  - Lines 263–291 & `figs/abstraction-fig.pdf`:
    `abstractPrefix`, `abstractInputSet`, `IsSoundStepBound`,
    `isSoundStepBound_of_abstractPrefix`, `gradual_abstraction_soundness`.

## Formalization notes

- In `error-analysis.tex:64, 72`, `s_{i-1} + e_{s_{n-1}}` is a typographical index for
  `s_{n-1} + e_{s_{n-1}}`.
- In `error-analysis.tex:249-252` (Eq. `(11)`), the ground-abstracted sum over `s_j ∈ α` is
  printed as `|∑_{s_j ∈ α} (∂s_n / ∂s_j) E^{tr}(s_i)|`. Since `s_j ∈ α` carries only a magnitude
  bound `|e_{s_j}| ≤ E^{tr}(s_j)`, conservative soundness places absolute-value bars inside the
  `α`-sum: `∑_{s_j ∈ α} |∂s_n / ∂s_j| E^{tr}(s_j)` (`abs_totalError_concolic_partition_le`);
  see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2004_11960

open Filter Topology FloatingPoint

private lemma abs_add₄_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d; have h2 := abs_add_le (a + b) c; have h3 := abs_add_le a b
  linarith

private lemma abs_sum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {M : ℝ}
    (hb : ∀ i ∈ s, |b i| ≤ M) : |∑ i ∈ s, a i * b i| ≤ (∑ i ∈ s, |a i|) * M := by
  calc |∑ i ∈ s, a i * b i| ≤ ∑ i ∈ s, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |a i| * M := Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)
    _ = (∑ i ∈ s, |a i|) * M := (Finset.sum_mul _ _ _).symm

/-! ### 1. Causal Straight-Line Programs and Exact / Rounded Execution -/

section StraightLineProgram

/-- A causal straight-line program (expression DAG) with `m` primary real inputs and `n`
sequential steps (`error-analysis.tex:7-28`, Equation `(6)`). -/
@[ext] structure StraightLineProgram (m n : ℕ) where
  /-- Operator `f_i(x, s_0, ..., s_{i-1})` evaluated at step `i : Fin n`. -/
  stepFn : (i : Fin n) → (Fin m → ℝ) → (Fin i → ℝ) → ℝ

/-- Prefix `(s_0, ..., s_{i-1})` of `s : Fin n → ℝ` strictly preceding step `i`. -/
def causalPrefix {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : Fin i → ℝ :=
  fun j ↦ s ⟨j.1, lt_trans j.2 i.2⟩

@[simp, grind =] theorem causalPrefix_apply {n : ℕ} (s : Fin n → ℝ) (i : Fin n) (j : Fin i) :
    causalPrefix s i j = s ⟨j.1, lt_trans j.2 i.2⟩ := by unfold causalPrefix; rfl

variable {m n : ℕ}

/-- Exact real-valued causal execution `s_i = f_i(x, s_0, ..., s_{i-1})` (`error-analysis.tex:20`,
Equation `(6)`). -/
def evalExact (slp : StraightLineProgram m n) (x : Fin m → ℝ) : Fin n → ℝ
  | i => slp.stepFn i x (fun j ↦ evalExact slp x ⟨j.1, lt_trans j.2 i.2⟩)
termination_by i => i.1
decreasing_by exact j.2

@[simp, grind =] theorem evalExact_apply (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) : evalExact slp x i = slp.stepFn i x (causalPrefix (evalExact slp x) i) := by
  rw [evalExact]; unfold causalPrefix; rfl

/-- Rounded causal execution `s_tilde_i = f_i(x_tilde, s_tilde_0, ..., s_tilde_{i-1}) * (1 + δ_i)`
under relative rounding perturbations `δ : Fin n → ℝ` (`error-analysis.tex:39-58`). -/
def evalRounded (slp : StraightLineProgram m n) (x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) : Fin n → ℝ
  | i => slp.stepFn i x_tilde
      (fun j ↦ evalRounded slp x_tilde δ ⟨j.1, lt_trans j.2 i.2⟩) * (1 + δ i)
termination_by i => i.1
decreasing_by exact j.2

@[simp, grind =] theorem evalRounded_apply (slp : StraightLineProgram m n)
    (x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) (i : Fin n) :
    evalRounded slp x_tilde δ i =
      slp.stepFn i x_tilde (causalPrefix (evalRounded slp x_tilde δ) i) * (1 + δ i) := by
  rw [evalRounded]; unfold causalPrefix; rfl

/-- With zero rounding perturbations `δ = 0`, rounded execution coincides with exact execution. -/
@[simp, grind =] theorem evalRounded_zero (slp : StraightLineProgram m n) (x : Fin m → ℝ) :
    evalRounded slp x 0 = evalExact slp x := by
  suffices ∀ (k : ℕ) (hk : k < n), evalRounded slp x 0 ⟨k, hk⟩ = evalExact slp x ⟨k, hk⟩ by
    ext i; exact this i.1 i.2
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; rw [evalRounded_apply, evalExact_apply]
    have hpre : causalPrefix (evalRounded slp x 0) ⟨k, hk⟩ =
        causalPrefix (evalExact slp x) ⟨k, hk⟩ := by ext j; exact ih j.1 j.2 (lt_trans j.2 hk)
    simp [hpre]

/-- Each step of `evalRounded` satisfies `FloatingPoint.IsFloatRound u` whenever `|δ i| ≤ u`
(`error-analysis.tex:53-57`). -/
theorem isFloatRound_evalRounded (slp : StraightLineProgram m n) (x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) {u : ℝ} {i : Fin n} (hδ : |δ i| ≤ u) :
    IsFloatRound u (slp.stepFn i x_tilde (causalPrefix (evalRounded slp x_tilde δ) i))
      (evalRounded slp x_tilde δ i) :=
  (isFloatRound_iff _ _ _).mpr ⟨δ i, hδ, evalRounded_apply slp x_tilde δ i⟩

/-- Total accumulated error `e_{s_i} = s_tilde_i - s_i` at step `i` (`error-analysis.tex:42-47`). -/
def totalError (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ)
    (i : Fin n) : ℝ := evalRounded slp x_tilde δ i - evalExact slp x i

theorem totalError_def (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ)
    (i : Fin n) : totalError slp x x_tilde δ i = evalRounded slp x_tilde δ i - evalExact slp x i :=
  by unfold totalError; rfl

/-- Local round-off error `s_i * δ_i` generated at operator site `i`
(`error-analysis.tex:87-90`). -/
def localError (slp : StraightLineProgram m n) (x : Fin m → ℝ) (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  evalExact slp x i * δ i

theorem localError_def (slp : StraightLineProgram m n) (x : Fin m → ℝ) (δ : Fin n → ℝ)
    (i : Fin n) : localError slp x δ i = evalExact slp x i * δ i := by unfold localError; rfl

end StraightLineProgram

/-! ### 2. First-Order Taylor Expansion and Quadratic Remainder Bounds -/

section TaylorExpansion

variable {m n : ℕ}

/-- Uncurried step operator `(x', s') ↦ f_i(x', s')` on `(Fin m → ℝ) × (Fin i → ℝ)`. -/
def uncurryStep (slp : StraightLineProgram m n) (i : Fin n) (p : (Fin m → ℝ) × (Fin i → ℝ)) : ℝ :=
  slp.stepFn i p.1 p.2

/-- Exact input pair `(x, s_0, ..., s_{i-1})` fed to step `i`. -/
def exactStepPoint (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n) :
    (Fin m → ℝ) × (Fin i → ℝ) := (x, causalPrefix (evalExact slp x) i)

/-- Partial derivative `∂f_i / ∂x_j` at `(x, s_0, ..., s_{i-1})` via `fderiv ℝ` on `Fin m → ℝ`
(`error-analysis.tex:74-75`). -/
noncomputable def stepInputPartial (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) (j : Fin m) : ℝ :=
  fderiv ℝ (fun x' ↦ slp.stepFn i x' (causalPrefix (evalExact slp x) i)) x (Pi.single j 1)

theorem stepInputPartial_def (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n)
    (j : Fin m) : stepInputPartial slp x i j =
      fderiv ℝ (fun x' ↦ slp.stepFn i x' (causalPrefix (evalExact slp x) i)) x (Pi.single j 1) := by
  unfold stepInputPartial; rfl

/-- Partial derivative `∂f_i / ∂s_k` (`k < i`) at `(x, s_0, ..., s_{i-1})` via `fderiv ℝ` on
`Fin i → ℝ` (`error-analysis.tex:74`). -/
noncomputable def stepNodePartial (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) (k : Fin i) : ℝ :=
  fderiv ℝ (fun s' ↦ slp.stepFn i x s') (causalPrefix (evalExact slp x) i) (Pi.single k 1)

theorem stepNodePartial_def (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n)
    (k : Fin i) : stepNodePartial slp x i k =
      fderiv ℝ (fun s' ↦ slp.stepFn i x s') (causalPrefix (evalExact slp x) i) (Pi.single k 1) := by
  unfold stepNodePartial; rfl

private noncomputable def stepTaylorRem (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  slp.stepFn i x_tilde (causalPrefix (evalRounded slp x_tilde δ) i) - evalExact slp x i -
    (∑ k : Fin i, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) -
    (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j))

/-- Total second-order remainder at step `i` (`error-analysis.tex:73-83`), combining the scaled
multivariable Taylor remainder and the propagated-error rounding cross-term. -/
noncomputable def secondOrderRem (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  stepTaylorRem slp x x_tilde δ i * (1 + δ i) +
    ((∑ k : Fin i, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
      (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j))) * δ i

/-- Equation `(9)` (`error-analysis.tex:70-84`): exact first-order
error decomposition into local error, propagated errors, and `secondOrderRem`. -/
theorem totalError_eq_firstOrder_add_secondOrderRem (slp : StraightLineProgram m n)
    (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) (i : Fin n) :
    totalError slp x x_tilde δ i = localError slp x δ i +
      (∑ k : Fin i, stepNodePartial slp x i k *
        totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
      (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j)) +
      secondOrderRem slp x x_tilde δ i := by
  rw [totalError_def, evalRounded_apply, localError_def]
  unfold secondOrderRem stepTaylorRem; ring

/-- Equation `(10)` (`error-analysis.tex:94-108`):
triangle-inequality bound on `|totalError i|`. -/
theorem abs_totalError_le (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) :
    |totalError slp x x_tilde δ i| ≤ |localError slp x δ i| +
      |∑ k : Fin i, stepNodePartial slp x i k *
        totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩| +
      |∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j)| +
      |secondOrderRem slp x x_tilde δ i| := by
  rw [totalError_eq_firstOrder_add_secondOrderRem]; exact abs_add₄_le _ _ _ _

private lemma fderiv_uncurryStep_apply (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n)
    (hdiff : DifferentiableAt ℝ (uncurryStep slp i) (exactStepPoint slp x i))
    (dx : Fin m → ℝ) (ds : Fin i → ℝ) :
    fderiv ℝ (uncurryStep slp i) (exactStepPoint slp x i) (dx, ds) =
      (∑ k : Fin i, stepNodePartial slp x i k * ds k) +
        (∑ j : Fin m, stepInputPartial slp x i j * dx j) := by
  set φ := fderiv ℝ (uncurryStep slp i) (exactStepPoint slp x i)
  have hφ : HasFDerivAt (uncurryStep slp i) φ (exactStepPoint slp x i) := hdiff.hasFDerivAt
  let inlL := (ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (0 : (Fin m → ℝ) →L[ℝ] (Fin i → ℝ))
  let inrL := (0 : (Fin i → ℝ) →L[ℝ] (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin i → ℝ))
  have hx_emb : HasFDerivAt (fun x' : Fin m → ℝ ↦ (x', causalPrefix (evalExact slp x) i))
      inlL x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)
  have hs_emb : HasFDerivAt (fun s' : Fin i → ℝ ↦ (x, s'))
      inrL (causalPrefix (evalExact slp x) i) := (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
  have hx_comp : HasFDerivAt (fun x' ↦ slp.stepFn i x' (causalPrefix (evalExact slp x) i))
      (φ.comp inlL) x := by exact hφ.comp x hx_emb
  have hs_comp : HasFDerivAt (fun s' ↦ slp.stepFn i x s')
      (φ.comp inrL) (causalPrefix (evalExact slp x) i) := by
    exact hφ.comp (causalPrefix (evalExact slp x) i) hs_emb
  have hinp : ∀ j : Fin m, stepInputPartial slp x i j = (φ.comp inlL) (Pi.single j 1) := fun j ↦ by
    rw [stepInputPartial_def, hx_comp.fderiv]
  have hnode : ∀ k : Fin i, stepNodePartial slp x i k = (φ.comp inrL) (Pi.single k 1) := fun k ↦ by
    rw [stepNodePartial_def, hs_comp.fderiv]
  have hsplit : (dx, ds) = inlL dx + inrL ds := by ext <;> simp [inlL, inrL]
  have hdx : dx = ∑ j : Fin m, dx j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hds : ds = ∑ k : Fin i, ds k • Pi.single k (1 : ℝ) := by ext k; simp [Pi.single_apply]
  rw [hsplit, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hdx, hds]
  rw [map_sum, map_sum, add_comm]
  simp only [map_smul, smul_eq_mul, ← hinp, ← hnode]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma quadratic_fderiv_remainder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p₀ q : E} {R L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ z ∈ Metric.closedBall p₀ R, DifferentiableAt ℝ F z)
    (hlip : ∀ z ∈ Metric.closedBall p₀ R, ‖fderiv ℝ F z - fderiv ℝ F p₀‖ ≤ L * ‖z - p₀‖)
    (hq : q ∈ Metric.closedBall p₀ R) :
    |F q - F p₀ - fderiv ℝ F p₀ (q - p₀)| ≤ L * ‖q - p₀‖ ^ 2 := by
  set r := ‖q - p₀‖
  have hsub : Metric.closedBall p₀ r ⊆ Metric.closedBall p₀ R :=
    Metric.closedBall_subset_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm, r] using hq)
  have hbound : ∀ z ∈ Metric.closedBall p₀ r, ‖fderiv ℝ F z - fderiv ℝ F p₀‖ ≤ L * r := fun z hz ↦
    le_trans (hlip z (hsub hz))
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hL)
  have hq_mem : q ∈ Metric.closedBall p₀ r := by simp [Metric.mem_closedBall, dist_eq_norm, r]
  have hmvt := (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ hdiff z (hsub hz)) hbound (Metric.mem_closedBall_self (norm_nonneg _)) hq_mem
  simpa [Real.norm_eq_abs, sq, mul_assoc, r] using hmvt

private noncomputable def stepGradL1 (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  (∑ k : Fin i, |stepNodePartial slp x i k|) + (∑ j : Fin m, |stepInputPartial slp x i j|)

private lemma stepGradL1_nonneg (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n) :
    0 ≤ stepGradL1 slp x i := by unfold stepGradL1; positivity

/-- Step operators of `slp` are Fréchet differentiable with `L`-Lipschitz gradients on radius-`R`
closed balls around `exactStepPoint slp x i`. -/
def HasLipschitzStepGrad (slp : StraightLineProgram m n) (x : Fin m → ℝ) (R L : ℝ) : Prop :=
  ∀ i : Fin n, (∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
      DifferentiableAt ℝ (uncurryStep slp i) z) ∧
    (∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
      ‖fderiv ℝ (uncurryStep slp i) z - fderiv ℝ (uncurryStep slp i) (exactStepPoint slp x i)‖ ≤
        L * ‖z - exactStepPoint slp x i‖)

@[simp, grind =] theorem hasLipschitzStepGrad_iff (slp : StraightLineProgram m n)
    (x : Fin m → ℝ) (R L : ℝ) : HasLipschitzStepGrad slp x R L ↔
      ∀ i : Fin n, (∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
          DifferentiableAt ℝ (uncurryStep slp i) z) ∧
        (∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
          ‖fderiv ℝ (uncurryStep slp i) z -
              fderiv ℝ (uncurryStep slp i) (exactStepPoint slp x i)‖ ≤
            L * ‖z - exactStepPoint slp x i‖) := by unfold HasLipschitzStepGrad; rfl

private lemma abs_secondOrderRem_le_of_prefix_bound (slp : StraightLineProgram m n)
    (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) (i : Fin n)
    {R L c_e u : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c_e) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (htube : c_e * u ≤ R)
    (hdiff : ∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
      DifferentiableAt ℝ (uncurryStep slp i) z)
    (hlip : ∀ z ∈ Metric.closedBall (exactStepPoint slp x i) R,
      ‖fderiv ℝ (uncurryStep slp i) z - fderiv ℝ (uncurryStep slp i) (exactStepPoint slp x i)‖ ≤
        L * ‖z - exactStepPoint slp x i‖)
    (hx_err : ∀ j : Fin m, |x_tilde j - x j| ≤ c_e * u)
    (hs_err : ∀ k : Fin i, |totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩| ≤ c_e * u)
    (hδ : |δ i| ≤ u) :
    |secondOrderRem slp x x_tilde δ i| ≤
      (2 * L * c_e ^ 2 + stepGradL1 slp x i * c_e) * u ^ 2 := by
  have hcu : 0 ≤ c_e * u := mul_nonneg hc hu0
  set p₀ := exactStepPoint slp x i
  set q : (Fin m → ℝ) × (Fin i → ℝ) := (x_tilde, causalPrefix (evalRounded slp x_tilde δ) i)
  have hqp : ‖q - p₀‖ ≤ c_e * u := max_le
    ((pi_norm_le_iff_of_nonneg hcu).mpr fun j ↦ by
      simpa [q, p₀, exactStepPoint, Real.norm_eq_abs] using hx_err j)
    ((pi_norm_le_iff_of_nonneg hcu).mpr fun k ↦ by
      simpa [q, p₀, exactStepPoint, causalPrefix_apply, totalError_def, Real.norm_eq_abs] using
        hs_err k)
  have hq_mem : q ∈ Metric.closedBall p₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans hqp htube
  have hp₀_mem : p₀ ∈ Metric.closedBall p₀ R := Metric.mem_closedBall_self (le_trans hcu htube)
  have hrem_eq : stepTaylorRem slp x x_tilde δ i =
      uncurryStep slp i q - uncurryStep slp i p₀ - fderiv ℝ (uncurryStep slp i) p₀ (q - p₀) := by
    have hf := fderiv_uncurryStep_apply slp x i (hdiff p₀ hp₀_mem) (x_tilde - x)
      (causalPrefix (evalRounded slp x_tilde δ) i - causalPrefix (evalExact slp x) i)
    change stepTaylorRem slp x x_tilde δ i = uncurryStep slp i q - uncurryStep slp i p₀ -
      fderiv ℝ (uncurryStep slp i) p₀ (x_tilde - x,
        causalPrefix (evalRounded slp x_tilde δ) i - causalPrefix (evalExact slp x) i)
    rw [hf]; unfold stepTaylorRem uncurryStep; rw [evalExact_apply]
    simp only [p₀, q, exactStepPoint, Pi.sub_apply, causalPrefix_apply, totalError_def]; ring
  have hrem_b : |stepTaylorRem slp x x_tilde δ i| ≤ L * (c_e * u) ^ 2 := by
    rw [hrem_eq]; exact le_trans (quadratic_fderiv_remainder_bound hL hdiff hlip hq_mem)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqp 2) hL)
  set lin := (∑ k : Fin i, stepNodePartial slp x i k *
      totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
    (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j))
  have hlin_b : |lin| ≤ stepGradL1 slp x i * (c_e * u) := by
    have hn := abs_sum_mul_le Finset.univ (stepNodePartial slp x i)
      (fun k ↦ totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) (fun k _ ↦ hs_err k)
    have hx := abs_sum_mul_le Finset.univ (stepInputPartial slp x i)
      (fun j ↦ x_tilde j - x j) (fun j _ ↦ hx_err j)
    have hadd := abs_add_le
      (∑ k : Fin i, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩)
      (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j))
    unfold stepGradL1; linarith
  have h1δ : |1 + δ i| ≤ 2 := by have := abs_add_le 1 (δ i); norm_num at this; linarith
  unfold secondOrderRem
  calc |stepTaylorRem slp x x_tilde δ i * (1 + δ i) + lin * δ i|
      ≤ |stepTaylorRem slp x x_tilde δ i| * |1 + δ i| + |lin| * |δ i| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (L * (c_e * u) ^ 2) * 2 + (stepGradL1 slp x i * (c_e * u)) * u := add_le_add
        (mul_le_mul hrem_b h1δ (abs_nonneg _) (by positivity))
        (mul_le_mul hlin_b hδ (abs_nonneg _) (mul_nonneg (stepGradL1_nonneg slp x i) hcu))
    _ = (2 * L * c_e ^ 2 + stepGradL1 slp x i * c_e) * u ^ 2 := by ring

/-- Causal total-error linear coefficient propagated across steps `0, ..., n - 1`. -/
noncomputable def slpTotalCoeff (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (L c_x : ℝ) : Fin n → ℝ
  | i =>
    let c_in := c_x + ∑ k : Fin i, slpTotalCoeff slp x L c_x ⟨k.1, lt_trans k.2 i.2⟩
    |evalExact slp x i| + stepGradL1 slp x i * c_in + (2 * L * c_in ^ 2 + stepGradL1 slp x i * c_in)
termination_by i => i.1
decreasing_by exact k.2

/-- Explicit quadratic remainder coefficient at step `i` for the full causal SLP. -/
noncomputable def slpRemCoeff (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (L c_x : ℝ) (i : Fin n) : ℝ :=
  let c_in := c_x + ∑ k : Fin i, slpTotalCoeff slp x L c_x ⟨k.1, lt_trans k.2 i.2⟩
  2 * L * c_in ^ 2 + stepGradL1 slp x i * c_in

/-- Explicit positive unit-roundoff threshold keeping the perturbed trajectory inside the
radius-`R` tube around exact execution at every step. -/
noncomputable def slpTubeThreshold (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (R L c_x : ℝ) : ℝ := min 1 (R / (1 + c_x + ∑ i : Fin n, slpTotalCoeff slp x L c_x i))

private lemma slpTotalCoeff_nonneg (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    {L c_x : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c_x) (i : Fin n) : 0 ≤ slpTotalCoeff slp x L c_x i := by
  suffices ∀ (k : ℕ) (hk : k < n), 0 ≤ slpTotalCoeff slp x L c_x ⟨k, hk⟩ from this i.1 i.2
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk; let i' : Fin n := ⟨k, hk⟩; rw [slpTotalCoeff]
    have hsum : 0 ≤ ∑ r : Fin i', slpTotalCoeff slp x L c_x ⟨r.1, lt_trans r.2 i'.2⟩ :=
      Finset.sum_nonneg fun r _ ↦ ih r.1 r.2 (lt_trans r.2 i'.2)
    have hcin : 0 ≤ c_x + ∑ r : Fin i', slpTotalCoeff slp x L c_x ⟨r.1, lt_trans r.2 i'.2⟩ :=
      add_nonneg hc hsum
    have hg := stepGradL1_nonneg slp x i'; positivity

/-- `slpTubeThreshold` is strictly positive whenever `0 < R`, `0 ≤ L`, and `0 ≤ c_x`. -/
theorem slpTubeThreshold_pos (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    {R L c_x : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hc : 0 ≤ c_x) :
    0 < slpTubeThreshold slp x R L c_x := by
  unfold slpTubeThreshold; rw [lt_min_iff]; refine ⟨by norm_num, div_pos hR ?_⟩
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ slpTotalCoeff_nonneg slp x hL hc i
  linarith

private lemma slp_causal_error_and_rem_bounds (slp : StraightLineProgram m n)
    (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) {R L c_x u : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c_x)
    (hu0 : 0 ≤ u) (hu_max : u ≤ slpTubeThreshold slp x R L c_x)
    (hsmooth : HasLipschitzStepGrad slp x R L) (hx_err : ∀ j : Fin m, |x_tilde j - x j| ≤ c_x * u)
    (hδ : ∀ i : Fin n, |δ i| ≤ u) (i : Fin n) :
    |totalError slp x x_tilde δ i| ≤ slpTotalCoeff slp x L c_x i * u ∧
      |secondOrderRem slp x x_tilde δ i| ≤ slpRemCoeff slp x L c_x i * u ^ 2 := by
  unfold slpTubeThreshold at hu_max
  have hu1 : u ≤ 1 := le_trans hu_max (min_le_left _ _)
  have hsum_all : 0 ≤ ∑ r : Fin n, slpTotalCoeff slp x L c_x r :=
    Finset.sum_nonneg fun r _ ↦ slpTotalCoeff_nonneg slp x hL hc r
  have hd_pos : 0 < 1 + c_x + ∑ r : Fin n, slpTotalCoeff slp x L c_x r := by linarith
  have htube_all : (1 + c_x + ∑ r : Fin n, slpTotalCoeff slp x L c_x r) * u ≤ R := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hu_max (min_le_right _ _)) hd_pos.le
    rwa [mul_div_cancel₀ _ hd_pos.ne'] at hmul
  suffices ∀ (idx : ℕ) (hidx : idx < n),
      |totalError slp x x_tilde δ ⟨idx, hidx⟩| ≤ slpTotalCoeff slp x L c_x ⟨idx, hidx⟩ * u ∧
        |secondOrderRem slp x x_tilde δ ⟨idx, hidx⟩| ≤
          slpRemCoeff slp x L c_x ⟨idx, hidx⟩ * u ^ 2 from this i.1 i.2
  intro idx; induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro hidx; let i' : Fin n := ⟨idx, hidx⟩
    set c_in := c_x + ∑ k : Fin i', slpTotalCoeff slp x L c_x ⟨k.1, lt_trans k.2 i'.2⟩
    have hsub_sum : (∑ k : Fin i', slpTotalCoeff slp x L c_x ⟨k.1, lt_trans k.2 i'.2⟩) ≤
        ∑ r : Fin n, slpTotalCoeff slp x L c_x r := by
      let emb : Fin i' ↪ Fin n := ⟨fun k ↦ ⟨k.1, lt_trans k.2 i'.2⟩, fun a b hab ↦ by
        ext; exact Fin.mk.inj hab⟩
      change (∑ k : Fin i', (slpTotalCoeff slp x L c_x) (emb k)) ≤ _
      rw [← Finset.sum_map Finset.univ emb]
      exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ slpTotalCoeff_nonneg slp x hL hc r
    have hsum_i : 0 ≤ ∑ k : Fin i', slpTotalCoeff slp x L c_x ⟨k.1, lt_trans k.2 i'.2⟩ :=
      Finset.sum_nonneg fun k _ ↦ slpTotalCoeff_nonneg slp x hL hc _
    have hcin_nn : 0 ≤ c_in := add_nonneg hc hsum_i
    have hcin_tube : c_in * u ≤ R :=
      le_trans (mul_le_mul_of_nonneg_right (by dsimp [c_in]; linarith) hu0) htube_all
    have hx_in : ∀ j : Fin m, |x_tilde j - x j| ≤ c_in * u := fun j ↦
      le_trans (hx_err j) (mul_le_mul_of_nonneg_right (by dsimp [c_in]; linarith) hu0)
    have hs_in : ∀ k : Fin i',
        |totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i'.2⟩| ≤ c_in * u := fun k ↦ by
      have hk_tot := (ih k.1 k.2 (lt_trans k.2 i'.2)).1
      have hk_le := Finset.single_le_sum
        (fun r _ ↦ slpTotalCoeff_nonneg slp x hL hc ⟨r.1, lt_trans r.2 i'.2⟩) (Finset.mem_univ k)
      exact le_trans hk_tot (mul_le_mul_of_nonneg_right (by dsimp [c_in]; linarith) hu0)
    obtain ⟨hdiff_i, hlip_i⟩ := (hasLipschitzStepGrad_iff slp x R L).mp hsmooth i'
    have hrem : |secondOrderRem slp x x_tilde δ i'| ≤ slpRemCoeff slp x L c_x i' * u ^ 2 :=
      abs_secondOrderRem_le_of_prefix_bound slp x x_tilde δ i' hL hcin_nn hu0 hu1 hcin_tube
        hdiff_i hlip_i hx_in hs_in (hδ i')
    refine ⟨?_, hrem⟩
    have hloc : |localError slp x δ i'| ≤ |evalExact slp x i'| * u := by
      rw [localError_def, abs_mul]; exact mul_le_mul_of_nonneg_left (hδ i') (abs_nonneg _)
    have hnl := abs_sum_mul_le Finset.univ (stepNodePartial slp x i')
      (fun k ↦ totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i'.2⟩) (fun k _ ↦ hs_in k)
    have hil := abs_sum_mul_le Finset.univ (stepInputPartial slp x i')
      (fun j ↦ x_tilde j - x j) (fun j _ ↦ hx_in j)
    have hr_nn : 0 ≤ slpRemCoeff slp x L c_x i' := by
      unfold slpRemCoeff; have := stepGradL1_nonneg slp x i'; positivity
    have hrem_u := le_trans hrem (mul_le_mul_of_nonneg_left (by nlinarith : u ^ 2 ≤ u) hr_nn)
    have htot := abs_totalError_le slp x x_tilde δ i'
    have hce : slpTotalCoeff slp x L c_x i' =
        |evalExact slp x i'| + stepGradL1 slp x i' * c_in + slpRemCoeff slp x L c_x i' := by
      rw [slpTotalCoeff]; unfold slpRemCoeff; rfl
    have hgs : (∑ k : Fin i', |stepNodePartial slp x i' k|) * (c_in * u) +
        (∑ j : Fin m, |stepInputPartial slp x i' j|) * (c_in * u) =
        (stepGradL1 slp x i' * c_in) * u := by unfold stepGradL1; ring
    rw [hce]; linarith

/-- Full-SLP explicit non-asymptotic quadratic remainder bound (`error-analysis.tex:76, 101,
112-120`): under `HasLipschitzStepGrad slp x R L`, whenever `0 ≤ u ≤ slpTubeThreshold slp x R L
c_x`, `|x_tilde j - x j| ≤ c_x * u`, and `|δ i| ≤ u`,
`|secondOrderRem slp x x_tilde δ i| ≤ slpRemCoeff slp x L c_x i * u ^ 2`. -/
theorem abs_secondOrderRem_le_mul_sq (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) {R L c_x u : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c_x) (hu0 : 0 ≤ u)
    (hu_max : u ≤ slpTubeThreshold slp x R L c_x) (hsmooth : HasLipschitzStepGrad slp x R L)
    (hx_err : ∀ j : Fin m, |x_tilde j - x j| ≤ c_x * u) (hδ : ∀ i : Fin n, |δ i| ≤ u)
    (i : Fin n) : |secondOrderRem slp x x_tilde δ i| ≤ slpRemCoeff slp x L c_x i * u ^ 2 :=
  (slp_causal_error_and_rem_bounds slp x x_tilde δ hL hc hu0 hu_max hsmooth hx_err hδ i).2

/-- Asymptotic quadratic remainder theorem (`error-analysis.tex:76, 101, 112-120`): as unit
round-off `u → 0⁺`, `secondOrderRem slp x (x_tilde u) (δ u) i =O[𝓝[≥] 0] (fun u ↦ u ^ 2)`. -/
theorem isBigO_secondOrderRem_sq (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (x_tilde : ℝ → Fin m → ℝ) (δ : ℝ → Fin n → ℝ) {R L c_x : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hc : 0 ≤ c_x) (hsmooth : HasLipschitzStepGrad slp x R L)
    (hx_err : ∀ u : ℝ, 0 ≤ u → ∀ j : Fin m, |x_tilde u j - x j| ≤ c_x * u)
    (hδ : ∀ u : ℝ, 0 ≤ u → ∀ l : Fin n, |δ u l| ≤ u) (i : Fin n) :
    (fun u : ℝ ↦ secondOrderRem slp x (x_tilde u) (δ u) i) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨slpRemCoeff slp x L c_x i, ?_⟩
  set u₀ := slpTubeThreshold slp x R L c_x
  have hmem : Set.Icc (0 : ℝ) u₀ ∈ 𝓝[≥] (0 : ℝ) := mem_nhdsWithin.mpr
    ⟨Set.Iio u₀, isOpen_Iio, slpTubeThreshold_pos slp x hR hL hc, fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  exact abs_secondOrderRem_le_mul_sq slp x (x_tilde u) (δ u) hL hc hu.1 hu.2 hsmooth
    (hx_err u hu.1) (hδ u hu.1) i

end TaylorExpansion

/-! ### 3. Reverse-Mode Automatic Differentiation and Path-Strength Unrolling -/

section ReverseModeAD

variable {m n : ℕ}

/-- Backward reverse-mode AD node sensitivity (effective path strength) from target step `i`
backward to step `k` (`error-analysis.tex:180-194`): `1` when `k = i`,
`∑_{k < l ≤ i} (∂f_l / ∂s_k) * adjointNode i l` when `k < i`, and `0` when `i < k`. -/
noncomputable def adjointNode (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i k : Fin n) : ℝ :=
  if k = i then 1
  else if k < i then
    (Finset.Ioc k i).attach.sum fun ⟨l, hl⟩ ↦
      stepNodePartial slp x l ⟨k.1, (Finset.mem_Ioc.mp hl).1⟩ * adjointNode slp x i l
  else 0
termination_by i.1 - k.1
decreasing_by
  have : k.1 < l.1 := (Finset.mem_Ioc.mp hl).1
  have : l.1 ≤ i.1 := (Finset.mem_Ioc.mp hl).2
  omega

@[simp, grind =] theorem adjointNode_self (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) : adjointNode slp x i i = 1 := by rw [adjointNode]; simp

/-- Causality of reverse-mode AD: `adjointNode i k = 0` when `i < k`. -/
theorem adjointNode_of_gt (slp : StraightLineProgram m n) (x : Fin m → ℝ) {i k : Fin n}
    (h : i < k) : adjointNode slp x i k = 0 := by rw [adjointNode]; simp [h.ne', not_lt_of_gt h]

/-- Backward reverse-mode AD recurrence for `k < i`. -/
theorem adjointNode_of_lt (slp : StraightLineProgram m n) (x : Fin m → ℝ) {i k : Fin n}
    (h : k < i) : adjointNode slp x i k = (Finset.Ioc k i).attach.sum fun ⟨l, hl⟩ ↦
      stepNodePartial slp x l ⟨k.1, (Finset.mem_Ioc.mp hl).1⟩ * adjointNode slp x i l := by
  rw [adjointNode]; simp [h.ne, h]

/-- Backward reverse-mode AD sensitivity from output step `i` to primary input `x_j`:
`∑_{l ≤ i} adjointNode i l * (∂f_l / ∂x_j)` (`error-analysis.tex:180-194`). -/
noncomputable def adjointInput (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (i : Fin n) (j : Fin m) : ℝ :=
  ∑ l ∈ Finset.Iic i, adjointNode slp x i l * stepInputPartial slp x l j

theorem adjointInput_def (slp : StraightLineProgram m n) (x : Fin m → ℝ) (i : Fin n)
    (j : Fin m) : adjointInput slp x i j =
      ∑ l ∈ Finset.Iic i, adjointNode slp x i l * stepInputPartial slp x l j := by
  unfold adjointInput; rfl

private lemma Iic_eq_insert_Iio (i : Fin n) : Finset.Iic i = insert i (Finset.Iio i) := by
  ext l; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
  exact ⟨fun h ↦ (lt_or_eq_of_le h).symm, fun h ↦ h.elim le_of_eq le_of_lt⟩

private noncomputable def edgeWeight (slp : StraightLineProgram m n) (x : Fin m → ℝ)
    (l k : Fin n) : ℝ := if h : k < l then stepNodePartial slp x l ⟨k.1, h⟩ else 0

private lemma sum_Iio_eq_sum_fin (i : Fin n) (f : Fin n → ℝ) :
    (∑ l ∈ Finset.Iio i, f l) = ∑ k : Fin i, f ⟨k.1, lt_trans k.2 i.2⟩ := by
  symm; refine Finset.sum_bij (fun (k : Fin i) _ ↦ (⟨k.1, lt_trans k.2 i.2⟩ : Fin n))
    (fun k _ ↦ Finset.mem_Iio.mpr k.2) (fun _ _ _ _ hab ↦ by ext; exact Fin.mk.inj hab)
    (fun b hb ↦ ⟨⟨b.1, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_stepNodePartial_eq_sum_edgeWeight (slp : StraightLineProgram m n)
    (x : Fin m → ℝ) (l : Fin n) (g : Fin n → ℝ) :
    (∑ k : Fin l, stepNodePartial slp x l k * g ⟨k.1, lt_trans k.2 l.2⟩) =
      ∑ k : Fin n, edgeWeight slp x l k * g k := by
  have hfilter : (∑ k : Fin n, edgeWeight slp x l k * g k) =
      ∑ k ∈ Finset.Iio l, edgeWeight slp x l k * g k := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iio l))]
    intro k _ hk; have hnlt : ¬ k < l := by simpa [Finset.mem_Iio] using hk
    simp [edgeWeight, hnlt]
  rw [hfilter, sum_Iio_eq_sum_fin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkl : (⟨k.1, lt_trans k.2 l.2⟩ : Fin n) < l := k.2; simp [edgeWeight, hkl]

private lemma adjointNode_eq_sum_Ioc_edgeWeight (slp : StraightLineProgram m n)
    (x : Fin m → ℝ) {i k : Fin n} (hki : k < i) :
    adjointNode slp x i k = ∑ l ∈ Finset.Ioc k i, edgeWeight slp x l k * adjointNode slp x i l := by
  rw [adjointNode_of_lt slp x hki,
    ← Finset.sum_attach (Finset.Ioc k i) (fun l ↦ edgeWeight slp x l k * adjointNode slp x i l)]
  refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ ↦ ?_
  have hkl : k < l := (Finset.mem_Ioc.mp hl).1; simp [edgeWeight, hkl]

private lemma adjointNode_eq_sum_Iic_edgeWeight (slp : StraightLineProgram m n)
    (x : Fin m → ℝ) {i k : Fin n} (hki : k < i) :
    adjointNode slp x i k = ∑ l ∈ Finset.Iic i, edgeWeight slp x l k * adjointNode slp x i l := by
  rw [adjointNode_eq_sum_Ioc_edgeWeight slp x hki]
  refine Finset.sum_subset (fun l hl ↦ Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hl).2) fun l hl hn ↦ ?_
  have hnkl : ¬ k < l := fun hkl ↦ hn (Finset.mem_Ioc.mpr ⟨hkl, Finset.mem_Iic.mp hl⟩)
  simp [edgeWeight, hnkl]

/-- Full Reverse-Mode AD Unrolling Identity (`error-analysis.tex:180-197`): `totalError i` equals
the inner product of `adjointNode i` with forward site errors `localError + secondOrderRem` over
`k ≤ i` plus the inner product of `adjointInput i` with primary input errors `x_tilde - x`. -/
theorem totalError_eq_sum_adjoint (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) :
    totalError slp x x_tilde δ i =
      (∑ k ∈ Finset.Iic i, adjointNode slp x i k *
          (localError slp x δ k + secondOrderRem slp x x_tilde δ k)) +
        (∑ j : Fin m, adjointInput slp x i j * (x_tilde j - x j)) := by
  set η : Fin n → ℝ := fun l ↦ localError slp x δ l + secondOrderRem slp x x_tilde δ l
  set e : Fin n → ℝ := fun l ↦ totalError slp x x_tilde δ l
  have hstep : ∀ l : Fin n, e l = η l + (∑ k : Fin n, edgeWeight slp x l k * e k) +
      (∑ j : Fin m, stepInputPartial slp x l j * (x_tilde j - x j)) := fun l ↦ by
    have hexp := totalError_eq_firstOrder_add_secondOrderRem slp x x_tilde δ l
    rw [sum_stepNodePartial_eq_sum_edgeWeight] at hexp; dsimp [e, η]; linarith
  have hsum_Iic : (∑ l ∈ Finset.Iic i, adjointNode slp x i l * e l) =
      (∑ l ∈ Finset.Iic i, adjointNode slp x i l * η l) +
        (∑ l ∈ Finset.Iic i, ∑ k : Fin n, adjointNode slp x i l * (edgeWeight slp x l k * e k)) +
        (∑ l ∈ Finset.Iic i, ∑ j : Fin m,
          adjointNode slp x i l * (stepInputPartial slp x l j * (x_tilde j - x j))) := by
    calc (∑ l ∈ Finset.Iic i, adjointNode slp x i l * e l)
        = ∑ l ∈ Finset.Iic i, (adjointNode slp x i l * η l +
            adjointNode slp x i l * (∑ k : Fin n, edgeWeight slp x l k * e k) +
            adjointNode slp x i l *
              (∑ j : Fin m, stepInputPartial slp x l j * (x_tilde j - x j))) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [hstep l]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hswap_node :
      (∑ l ∈ Finset.Iic i, ∑ k : Fin n, adjointNode slp x i l * (edgeWeight slp x l k * e k)) =
        ∑ k ∈ Finset.Iio i, adjointNode slp x i k * e k := by
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ (Finset.Iio i))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      calc (∑ l ∈ Finset.Iic i, adjointNode slp x i l * (edgeWeight slp x l k * e k))
          = (∑ l ∈ Finset.Iic i, edgeWeight slp x l k * adjointNode slp x i l) * e k := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = adjointNode slp x i k * e k := by
            rw [adjointNode_eq_sum_Iic_edgeWeight slp x (Finset.mem_Iio.mp hk)]
    · intro k _ hk; have hik : i ≤ k := not_lt.mp (by simpa [Finset.mem_Iio] using hk)
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hnkl : ¬ k < l := not_lt_of_ge (le_trans (Finset.mem_Iic.mp hl) hik)
      simp [edgeWeight, hnkl]
  have hswap_inp :
      (∑ l ∈ Finset.Iic i, ∑ j : Fin m,
          adjointNode slp x i l * (stepInputPartial slp x l j * (x_tilde j - x j))) =
        ∑ j : Fin m, adjointInput slp x i j * (x_tilde j - x j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointInput_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs_split : (∑ l ∈ Finset.Iic i, adjointNode slp x i l * e l) =
      e i + ∑ k ∈ Finset.Iio i, adjointNode slp x i k * e k := by
    rw [Iic_eq_insert_Iio, Finset.sum_insert (by simp), adjointNode_self, one_mul]
  rw [hlhs_split, hswap_node, hswap_inp] at hsum_Iic; dsimp [e, η] at hsum_Iic ⊢; linarith

/-- Reverse-Mode AD Chain-Rule Unrolling Theorem (`error-analysis.tex:180-197`): the propagated
intermediate and primary-input error terms at step `i` equal the backward adjoint-weighted sum of
earlier site errors `localError k + secondOrderRem k` (`k < i`) plus adjoint-weighted primary
input errors. -/
theorem reverse_ad_propagated_unroll (slp : StraightLineProgram m n) (x x_tilde : Fin m → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin i, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
      (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j)) =
    (∑ k : Fin i, adjointNode slp x i ⟨k.1, lt_trans k.2 i.2⟩ *
        (localError slp x δ ⟨k.1, lt_trans k.2 i.2⟩ +
          secondOrderRem slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩)) +
      (∑ j : Fin m, adjointInput slp x i j * (x_tilde j - x j)) := by
  have hfull := totalError_eq_sum_adjoint slp x x_tilde δ i
  have hfirst := totalError_eq_firstOrder_add_secondOrderRem slp x x_tilde δ i
  rw [Iic_eq_insert_Iio, Finset.sum_insert (by simp), adjointNode_self, one_mul,
    sum_Iio_eq_sum_fin] at hfull
  linarith

end ReverseModeAD

/-! ### 4. Concolic `(α, β)` Partition and Gradual Cut-Point Abstraction Soundness -/

section ConcolicAndAbstraction

variable {m n : ℕ}

/-- Equation `(11)` (`error-analysis.tex:239-253`): partitioning predecessor nodes `k : Fin i` by
`isAbstracted : Fin n → Bool` into ground-abstracted nodes `α` (`|totalError k| ≤ E_tr k`) and
symbolically retained nodes `β` yields a conservative mixed concolic error bound. -/
theorem abs_totalError_concolic_partition_le (slp : StraightLineProgram m n)
    (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) (isAbstracted : Fin n → Bool)
    (E_tr : Fin n → ℝ) (E_x : Fin m → ℝ) (i : Fin n)
    (hE_tr : ∀ k : Fin i, isAbstracted ⟨k.1, lt_trans k.2 i.2⟩ = true →
      |totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩| ≤ E_tr ⟨k.1, lt_trans k.2 i.2⟩)
    (hE_x : ∀ j : Fin m, |x_tilde j - x j| ≤ E_x j) :
    |totalError slp x x_tilde δ i| ≤
      |localError slp x δ i +
          ∑ k ∈ Finset.univ.filter (fun k : Fin i ↦ !isAbstracted ⟨k.1, lt_trans k.2 i.2⟩),
            stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩| +
        (∑ k ∈ Finset.univ.filter (fun k : Fin i ↦ isAbstracted ⟨k.1, lt_trans k.2 i.2⟩),
            |stepNodePartial slp x i k| * E_tr ⟨k.1, lt_trans k.2 i.2⟩) +
        (∑ j : Fin m, |stepInputPartial slp x i j| * E_x j) +
        |secondOrderRem slp x x_tilde δ i| := by
  set α := Finset.univ.filter fun k : Fin i ↦ isAbstracted ⟨k.1, lt_trans k.2 i.2⟩
  set β := Finset.univ.filter fun k : Fin i ↦ !isAbstracted ⟨k.1, lt_trans k.2 i.2⟩
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin i)))
    (p := fun k : Fin i ↦ isAbstracted ⟨k.1, lt_trans k.2 i.2⟩ = true)
    (f := fun k : Fin i ↦ stepNodePartial slp x i k *
      totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩)).symm
  have hβ_eq : β = Finset.univ.filter
      (fun k : Fin i ↦ ¬ isAbstracted ⟨k.1, lt_trans k.2 i.2⟩ = true) := by ext k; simp [β]
  have hdecomp : totalError slp x x_tilde δ i =
      (localError slp x δ i + ∑ k ∈ β, stepNodePartial slp x i k *
          totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
        (∑ k ∈ α, stepNodePartial slp x i k *
          totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩) +
        (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j)) +
        secondOrderRem slp x x_tilde δ i := by
    rw [totalError_eq_firstOrder_add_secondOrderRem, hβ_eq, hpart]; ring
  have hα : |∑ k ∈ α, stepNodePartial slp x i k *
        totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩| ≤
      ∑ k ∈ α, |stepNodePartial slp x i k| * E_tr ⟨k.1, lt_trans k.2 i.2⟩ := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE_tr k (Finset.mem_filter.mp hk).2) (abs_nonneg _)
  have hx : |∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j)| ≤
      ∑ j : Fin m, |stepInputPartial slp x i j| * E_x j := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE_x j) (abs_nonneg _)
  rw [hdecomp]
  have htri := abs_add₄_le
    (localError slp x δ i +
      ∑ k ∈ β, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩)
    (∑ k ∈ α, stepNodePartial slp x i k * totalError slp x x_tilde δ ⟨k.1, lt_trans k.2 i.2⟩)
    (∑ j : Fin m, stepInputPartial slp x i j * (x_tilde j - x j))
    (secondOrderRem slp x x_tilde δ i)
  linarith

/-- Cut-point abstraction (`error-analysis.tex:282-291`, `figs/abstraction-fig.pdf`): replaces
the first `k` nodes `s_0, ..., s_{k-1}` (`k ≤ n`) of `slp` by `k` fresh independent primary input
variables `FV_0, ..., FV_{k-1}`, yielding a `StraightLineProgram (m + k) (n - k)`. -/
def abstractPrefix (slp : StraightLineProgram m n) (k : ℕ) (hk : k ≤ n) :
    StraightLineProgram (m + k) (n - k) where
  stepFn r x_aug s_rem :=
    slp.stepFn ⟨k + r.1, by omega⟩ (fun j ↦ x_aug (Fin.castAdd k j))
      (fun t ↦ if htk : t.1 < k then x_aug (Fin.natAdd m ⟨t.1, htk⟩)
        else s_rem ⟨t.1 - k, by have ht : t.1 < k + r.1 := t.2; omega⟩)

/-- Augmented input domain on `Fin (m + k) → ℝ` treating the `k` cut-point variables as
uncorrelated free inputs in `I_abs 0, ..., I_abs (k - 1)` alongside `x ∈ I_x`
(`error-analysis.tex:285-288`). -/
def abstractInputSet {k : ℕ} (I_x : Set (Fin m → ℝ)) (I_abs : Fin k → Set ℝ) :
    Set (Fin (m + k) → ℝ) :=
  { x_aug | (fun j : Fin m ↦ x_aug (Fin.castAdd k j)) ∈ I_x ∧
      ∀ t : Fin k, x_aug (Fin.natAdd m t) ∈ I_abs t }

@[simp, grind =] theorem mem_abstractInputSet_iff {k : ℕ} {I_x : Set (Fin m → ℝ)}
    {I_abs : Fin k → Set ℝ} {x_aug : Fin (m + k) → ℝ} :
    x_aug ∈ abstractInputSet I_x I_abs ↔ (fun j : Fin m ↦ x_aug (Fin.castAdd k j)) ∈ I_x ∧
      ∀ t : Fin k, x_aug (Fin.natAdd m t) ∈ I_abs t := by unfold abstractInputSet; rfl

private lemma abstractPrefix_stepFn (slp : StraightLineProgram m n) (k : ℕ) (hk : k ≤ n)
    (r : Fin (n - k)) (x_aug : Fin (m + k) → ℝ) (s_rem : Fin r → ℝ) :
    (abstractPrefix slp k hk).stepFn r x_aug s_rem =
      slp.stepFn ⟨k + r.1, by omega⟩ (fun j ↦ x_aug (Fin.castAdd k j))
        (fun t ↦ if htk : t.1 < k then x_aug (Fin.natAdd m ⟨t.1, htk⟩)
          else s_rem ⟨t.1 - k, by have ht : t.1 < k + r.1 := t.2; omega⟩) := rfl

/-- Rounded evaluation of `abstractPrefix slp k hk` at `Fin.append x_tilde (s_tilde_0, ...,
s_tilde_{k-1})` coincides with rounded evaluation of `slp` on steps `k + r`. -/
theorem evalRounded_abstractPrefix (slp : StraightLineProgram m n) (k : ℕ) (hk : k ≤ n)
    (x_tilde : Fin m → ℝ) (δ : Fin n → ℝ) (r : Fin (n - k)) :
    evalRounded (abstractPrefix slp k hk)
        (Fin.append x_tilde
          (fun t : Fin k ↦ evalRounded slp x_tilde δ ⟨t.1, lt_of_lt_of_le t.2 hk⟩))
        (fun s : Fin (n - k) ↦ δ ⟨k + s.1, by omega⟩) r =
      evalRounded slp x_tilde δ ⟨k + r.1, by omega⟩ := by
  suffices ∀ (idx : ℕ) (hidx : idx < n - k),
      evalRounded (abstractPrefix slp k hk)
        (Fin.append x_tilde
          (fun t : Fin k ↦ evalRounded slp x_tilde δ ⟨t.1, lt_of_lt_of_le t.2 hk⟩))
        (fun s : Fin (n - k) ↦ δ ⟨k + s.1, by omega⟩) ⟨idx, hidx⟩ =
      evalRounded slp x_tilde δ ⟨k + idx, by omega⟩ from this r.1 r.2
  intro idx; induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro hidx; rw [evalRounded_apply, abstractPrefix_stepFn, evalRounded_apply]
    simp only [Fin.append_left]; congr 2; ext t
    have ht : t.1 < k + idx := t.2
    by_cases htk : t.1 < k
    · simp only [htk, ↓reduceDIte, Fin.append_right, causalPrefix_apply]
    · simp only [htk, ↓reduceDIte, causalPrefix_apply]
      rw [ih (t.1 - k) (by omega) (by omega)]; congr 1; ext; dsimp; omega

/-- Exact evaluation of `abstractPrefix slp k hk` at `Fin.append x (s_0, ..., s_{k-1})` coincides
with exact evaluation of `slp` on steps `k + r`. -/
theorem evalExact_abstractPrefix (slp : StraightLineProgram m n) (k : ℕ) (hk : k ≤ n)
    (x : Fin m → ℝ) (r : Fin (n - k)) :
    evalExact (abstractPrefix slp k hk)
        (Fin.append x (fun t : Fin k ↦ evalExact slp x ⟨t.1, lt_of_lt_of_le t.2 hk⟩)) r =
      evalExact slp x ⟨k + r.1, by omega⟩ := by
  have h := evalRounded_abstractPrefix slp k hk x 0 r
  have h0 : (fun s : Fin (n - k) ↦ (0 : Fin n → ℝ) ⟨k + s.1, by omega⟩) = 0 := rfl
  rw [h0] at h; simpa only [evalRounded_zero] using h

/-- `B` is a conservative upper bound on `|totalError slp x x_tilde δ i|` over all inputs `x ∈ I`,
perturbed inputs `|x_tilde j - x j| ≤ E j`, and per-step round-offs `|δ l| ≤ u`
(`error-analysis.tex:263-291`). -/
def IsSoundStepBound (slp : StraightLineProgram m n) (I : Set (Fin m → ℝ)) (E : Fin m → ℝ)
    (u : ℝ) (i : Fin n) (B : ℝ) : Prop :=
  ∀ (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ),
    x ∈ I → (∀ j : Fin m, |x_tilde j - x j| ≤ E j) → (∀ l : Fin n, |δ l| ≤ u) →
      |totalError slp x x_tilde δ i| ≤ B

@[simp, grind =] theorem isSoundStepBound_iff (slp : StraightLineProgram m n)
    (I : Set (Fin m → ℝ)) (E : Fin m → ℝ) (u : ℝ) (i : Fin n) (B : ℝ) :
    IsSoundStepBound slp I E u i B ↔ ∀ (x x_tilde : Fin m → ℝ) (δ : Fin n → ℝ),
      x ∈ I → (∀ j : Fin m, |x_tilde j - x j| ≤ E j) → (∀ l : Fin n, |δ l| ≤ u) →
        |totalError slp x x_tilde δ i| ≤ B := by unfold IsSoundStepBound; rfl

private lemma evalExact_mem_of_abstractPrefix (slp : StraightLineProgram m n) {k : ℕ} (hk : k ≤ n)
    {I_x : Set (Fin m → ℝ)} {I_abs : Fin k → Set ℝ}
    (hI_abs : ∀ x ∈ I_x, ∀ t : Fin k, evalExact slp x ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ∈ I_abs t)
    {r : Fin (n - k)} {J : Set ℝ}
    (hJ : ∀ x_aug ∈ abstractInputSet I_x I_abs, evalExact (abstractPrefix slp k hk) x_aug r ∈ J) :
    ∀ x ∈ I_x, evalExact slp x ⟨k + r.1, by omega⟩ ∈ J := fun x hx ↦ by
  rw [← evalExact_abstractPrefix slp k hk x r]
  exact hJ _ (mem_abstractInputSet_iff.mpr ⟨by simpa [Fin.append_left] using hx,
    fun t ↦ by simpa [Fin.append_right] using hI_abs x hx t⟩)

/-- Cut-Point Abstraction Soundness Theorem (`error-analysis.tex:282-291`): if `I_abs` soundly
encloses the exact values of the first `k` nodes and `E_abs` soundly bounds their total errors on
`slp`, then any sound error bound `B` for step `r` of `abstractPrefix slp k hk` is a conservative
sound error bound for step `k + r` of `slp`. -/
theorem isSoundStepBound_of_abstractPrefix (slp : StraightLineProgram m n) {k : ℕ} (hk : k ≤ n)
    {I_x : Set (Fin m → ℝ)} {E_x : Fin m → ℝ} {u : ℝ} {I_abs : Fin k → Set ℝ} {E_abs : Fin k → ℝ}
    (hI_abs : ∀ x ∈ I_x, ∀ t : Fin k, evalExact slp x ⟨t.1, lt_of_lt_of_le t.2 hk⟩ ∈ I_abs t)
    (hE_abs : ∀ t : Fin k, IsSoundStepBound slp I_x E_x u ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (E_abs t))
    {r : Fin (n - k)} {B : ℝ} (hRem : IsSoundStepBound (abstractPrefix slp k hk)
      (abstractInputSet I_x I_abs) (Fin.append E_x E_abs) u r B) :
    IsSoundStepBound slp I_x E_x u ⟨k + r.1, by omega⟩ B := by
  rw [isSoundStepBound_iff] at hRem ⊢; intro x x_tilde δ hx hx_err hδ
  rw [totalError_def, ← evalRounded_abstractPrefix slp k hk x_tilde δ r,
    ← evalExact_abstractPrefix slp k hk x r, ← totalError_def]
  refine hRem _ _ _ (mem_abstractInputSet_iff.mpr ⟨by simpa [Fin.append_left] using hx,
      fun t ↦ by simpa [Fin.append_right] using hI_abs x hx t⟩) ?_ (fun s ↦ hδ ⟨k + s.1, by omega⟩)
  refine fun idx ↦ Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hx_err j) (fun t ↦ ?_) idx
  simp only [Fin.append_right, ← totalError_def]
  exact (isSoundStepBound_iff _ _ _ _ _ _).mp (hE_abs t) x x_tilde δ hx hx_err hδ

/-- Multi-Stage Gradual Abstraction Soundness (`figs/abstraction-fig.pdf`,
`error-analysis.tex:282-291`, `heuristics.tex:40-44`): given an `S`-stage monotone cut schedule
`0 = cuts 0 ≤ cuts 1 ≤ ... ≤ cuts S ≤ n`, stagewise validation of `I_node` and `E_node` on
`abstractPrefix slp (cuts s.castSucc) ...` plus a direct-solve bound `B` on `abstractPrefix slp
(cuts (Fin.last S)) ...` implies `IsSoundStepBound slp I_x E_x u ⟨cuts (Fin.last S) + r.1, _⟩ B`. -/
theorem gradual_abstraction_soundness {S : ℕ} (slp : StraightLineProgram m n)
    (I_x : Set (Fin m → ℝ)) (E_x : Fin m → ℝ) (u : ℝ)
    (I_node : Fin n → Set ℝ) (E_node : Fin n → ℝ) (cuts : Fin (S + 1) → ℕ)
    (h0 : cuts 0 = 0) (hmono : Monotone cuts) (hlast : cuts (Fin.last S) ≤ n)
    (hStageVal : ∀ (s : Fin S), let c := cuts s.castSucc
      let hc : c ≤ n := le_trans (hmono (Fin.le_last s.castSucc)) hlast
      ∀ (w : Fin (n - c)), c + w.1 < cuts s.succ →
        ∀ x_aug ∈ abstractInputSet I_x (fun t : Fin c ↦ I_node ⟨t.1, lt_of_lt_of_le t.2 hc⟩),
          evalExact (abstractPrefix slp c hc) x_aug w ∈ I_node ⟨c + w.1, by omega⟩)
    (hStageErr : ∀ (s : Fin S), let c := cuts s.castSucc
      let hc : c ≤ n := le_trans (hmono (Fin.le_last s.castSucc)) hlast
      ∀ (w : Fin (n - c)), c + w.1 < cuts s.succ →
        IsSoundStepBound (abstractPrefix slp c hc)
          (abstractInputSet I_x (fun t : Fin c ↦ I_node ⟨t.1, lt_of_lt_of_le t.2 hc⟩))
          (Fin.append E_x (fun t : Fin c ↦ E_node ⟨t.1, lt_of_lt_of_le t.2 hc⟩))
          u w (E_node ⟨c + w.1, by omega⟩))
    {r : Fin (n - cuts (Fin.last S))} {B : ℝ}
    (hDirectSolve : IsSoundStepBound (abstractPrefix slp (cuts (Fin.last S)) hlast)
      (abstractInputSet I_x
        (fun t : Fin (cuts (Fin.last S)) ↦ I_node ⟨t.1, lt_of_lt_of_le t.2 hlast⟩))
      (Fin.append E_x (fun t : Fin (cuts (Fin.last S)) ↦ E_node ⟨t.1, lt_of_lt_of_le t.2 hlast⟩))
      u r B) : IsSoundStepBound slp I_x E_x u ⟨cuts (Fin.last S) + r.1, by omega⟩ B := by
  have hStageInd : ∀ (q : ℕ) (hq : q ≤ S), let cq := cuts ⟨q, Nat.lt_succ_of_le hq⟩
      let hcq : cq ≤ n := le_trans (hmono (Fin.le_last ⟨q, Nat.lt_succ_of_le hq⟩)) hlast
      (∀ x ∈ I_x, ∀ t : Fin cq, evalExact slp x ⟨t.1, lt_of_lt_of_le t.2 hcq⟩ ∈
          I_node ⟨t.1, lt_of_lt_of_le t.2 hcq⟩) ∧
        (∀ t : Fin cq, IsSoundStepBound slp I_x E_x u ⟨t.1, lt_of_lt_of_le t.2 hcq⟩
          (E_node ⟨t.1, lt_of_lt_of_le t.2 hcq⟩)) := by
    intro q hq; induction q with
    | zero =>
      have hcz : cuts ⟨0, Nat.zero_lt_succ S⟩ = 0 := h0
      exact ⟨fun _ _ t ↦ False.elim (by have := t.2; omega),
        fun t ↦ False.elim (by have := t.2; omega)⟩
    | succ q' ih =>
      obtain ⟨hValPrev, hErrPrev⟩ := ih (Nat.le_of_succ_le hq)
      let s : Fin S := ⟨q', Nat.lt_of_succ_le hq⟩
      set c := cuts s.castSucc
      have hc : c ≤ n := le_trans (hmono (Fin.le_last s.castSucc)) hlast
      have hc_next : cuts s.succ ≤ n := le_trans (hmono (Fin.le_last s.succ)) hlast
      have hboth : ∀ t : Fin (cuts s.succ),
          (∀ x ∈ I_x, evalExact slp x ⟨t.1, lt_of_lt_of_le t.2 hc_next⟩ ∈
              I_node ⟨t.1, lt_of_lt_of_le t.2 hc_next⟩) ∧
            IsSoundStepBound slp I_x E_x u ⟨t.1, lt_of_lt_of_le t.2 hc_next⟩
              (E_node ⟨t.1, lt_of_lt_of_le t.2 hc_next⟩) := fun t ↦ by
        by_cases htc : t.1 < c
        · exact ⟨fun x hx ↦ hValPrev x hx ⟨t.1, htc⟩, hErrPrev ⟨t.1, htc⟩⟩
        · let w : Fin (n - c) := ⟨t.1 - c, by have := t.2; omega⟩
          have hcw_lt : c + w.1 < cuts s.succ := by have := t.2; dsimp [w]; omega
          have hidx : (⟨c + w.1, by omega⟩ : Fin n) = ⟨t.1, lt_of_lt_of_le t.2 hc_next⟩ := by
            ext; dsimp [w]; omega
          have hmem := evalExact_mem_of_abstractPrefix slp hc hValPrev (hStageVal s w hcw_lt)
          have hsound := isSoundStepBound_of_abstractPrefix slp hc hValPrev hErrPrev
            (hStageErr s w hcw_lt)
          rw [hidx] at hmem hsound; exact ⟨hmem, hsound⟩
      exact ⟨fun x hx t ↦ (hboth t).1 x hx, fun t ↦ (hboth t).2⟩
  obtain ⟨hValFinal, hErrFinal⟩ := hStageInd S le_rfl
  exact isSoundStepBound_of_abstractPrefix slp hlast hValFinal hErrFinal hDirectSolve

end ConcolicAndAbstraction

/-! ### 5. Concrete 2-Step Nonlinear SLP Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete 2-input, 2-step nonlinear straight-line program (`s_0 = x_0 * x_1`, `s_1 = s_0 + x_0`)
witnessing exact derivatives, adjoints, Lipschitz-gradient smoothness, and abstraction soundness. -/
def nonlinearExampleSLP : StraightLineProgram 2 2 where
  stepFn
    | ⟨0, _⟩, x, _ => x 0 * x 1
    | ⟨1, _⟩, x, s => s ⟨0, Nat.zero_lt_one⟩ + x 0

/-- Exact step evaluations `s_0 = x_0 * x_1` and `s_1 = x_0 * x_1 + x_0`. -/
theorem evalExact_nonlinearExampleSLP (x : Fin 2 → ℝ) :
    evalExact nonlinearExampleSLP x 0 = x 0 * x 1 ∧
      evalExact nonlinearExampleSLP x 1 = x 0 * x 1 + x 0 := by
  refine ⟨by rw [evalExact_apply]; rfl, ?_⟩
  rw [evalExact_apply]
  change causalPrefix (evalExact nonlinearExampleSLP x) 1 ⟨0, Nat.zero_lt_one⟩ + x 0 =
    x 0 * x 1 + x 0
  rw [causalPrefix_apply]
  have h0 : (⟨0, lt_trans Nat.zero_lt_one (by decide : 1 < 2)⟩ : Fin 2) = 0 := rfl
  rw [h0, evalExact_apply]; rfl

/-- Exact step partial derivatives of `nonlinearExampleSLP`. -/
theorem partials_nonlinearExampleSLP (x : Fin 2 → ℝ) :
    stepInputPartial nonlinearExampleSLP x 0 0 = x 1 ∧
      stepInputPartial nonlinearExampleSLP x 0 1 = x 0 ∧
      stepNodePartial nonlinearExampleSLP x 1 ⟨0, Nat.zero_lt_one⟩ = 1 ∧
      stepInputPartial nonlinearExampleSLP x 1 0 = 1 ∧
      stepInputPartial nonlinearExampleSLP x 1 1 = 0 := by
  let pr2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
  let pr1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 : Fin 2) ↦ ℝ)
  have hf0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦
      nonlinearExampleSLP.stepFn 0 x' (causalPrefix (evalExact nonlinearExampleSLP x) 0))
      (x 0 • pr2 1 + x 1 • pr2 0) x := (pr2 0).hasFDerivAt.mul (pr2 1).hasFDerivAt
  have hs1 : HasFDerivAt (fun s' : Fin (1 : Fin 2) → ℝ ↦ nonlinearExampleSLP.stepFn 1 x s')
      (pr1 ⟨0, Nat.zero_lt_one⟩) (causalPrefix (evalExact nonlinearExampleSLP x) 1) :=
    (pr1 ⟨0, Nat.zero_lt_one⟩).hasFDerivAt.add_const (x 0)
  have hf1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦
      nonlinearExampleSLP.stepFn 1 x' (causalPrefix (evalExact nonlinearExampleSLP x) 1))
      (pr2 0) x := by
    have hadd := (hasFDerivAt_const
      (causalPrefix (evalExact nonlinearExampleSLP x) 1 ⟨0, Nat.zero_lt_one⟩) x).add
      (pr2 0).hasFDerivAt
    rwa [zero_add] at hadd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stepInputPartial_def, hf0.fderiv]; simp [pr2]
  · rw [stepInputPartial_def, hf0.fderiv]; simp [pr2]
  · rw [stepNodePartial_def, hs1.fderiv]; simp [pr1]
  · rw [stepInputPartial_def, hf1.fderiv]; simp [pr2]
  · rw [stepInputPartial_def, hf1.fderiv]; simp [pr2]

/-- Reverse-mode AD backward sensitivities of `nonlinearExampleSLP` from output step `1`:
`adjointNode 1 0 = 1`, `adjointInput 1 0 = 1 + x_1`, and `adjointInput 1 1 = x_0`. -/
theorem adjoints_nonlinearExampleSLP (x : Fin 2 → ℝ) :
    adjointNode nonlinearExampleSLP x 1 0 = 1 ∧
      adjointInput nonlinearExampleSLP x 1 0 = 1 + x 1 ∧
      adjointInput nonlinearExampleSLP x 1 1 = x 0 := by
  obtain ⟨hp00, hp01, hpn10, hp10, hp11⟩ := partials_nonlinearExampleSLP x
  have hadj10 : adjointNode nonlinearExampleSLP x 1 0 = 1 := by
    rw [adjointNode_eq_sum_Ioc_edgeWeight nonlinearExampleSLP x (by decide : (0 : Fin 2) < 1),
      show Finset.Ioc (0 : Fin 2) 1 = {1} by decide, Finset.sum_singleton]
    have h01 : (0 : Fin 2) < 1 := by decide
    simp only [edgeWeight, h01, ↓reduceDIte, adjointNode_self, mul_one]; exact hpn10
  have hIic : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
  refine ⟨hadj10, ?_, ?_⟩ <;>
    (rw [adjointInput_def, hIic, Finset.sum_pair (by decide), hadj10, adjointNode_self];
      simp only [hp00, hp01, hp10, hp11]; ring)

/-- Global Fréchet differentiability and `2`-Lipschitz gradient property of `nonlinearExampleSLP`
on arbitrary radius-`R` balls, confirming non-vacuity of `HasLipschitzStepGrad`. -/
theorem hasLipschitzStepGrad_nonlinearExampleSLP (x : Fin 2 → ℝ) (R : ℝ) :
    HasLipschitzStepGrad nonlinearExampleSLP x R 2 := by
  rw [hasLipschitzStepGrad_iff]
  let π0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin (0 : Fin 2) → ℝ))
  let π1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin (0 : Fin 2) → ℝ))
  let σ0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 : Fin 2) ↦ ℝ)
    ⟨0, Nat.zero_lt_one⟩).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin (1 : Fin 2) → ℝ))
  let ρ0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin (1 : Fin 2) → ℝ))
  have hf0 : ∀ z : (Fin 2 → ℝ) × (Fin (0 : Fin 2) → ℝ),
      HasFDerivAt (uncurryStep nonlinearExampleSLP 0) (z.1 0 • π1 + z.1 1 • π0) z :=
    fun z ↦ (π0.hasFDerivAt (x := z)).mul (π1.hasFDerivAt (x := z))
  have hf1 : ∀ z : (Fin 2 → ℝ) × (Fin (1 : Fin 2) → ℝ),
      HasFDerivAt (uncurryStep nonlinearExampleSLP 1) (σ0 + ρ0) z :=
    fun z ↦ (σ0.hasFDerivAt (x := z)).add (ρ0.hasFDerivAt (x := z))
  intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · refine ⟨fun z _ ↦ (hf0 z).differentiableAt, fun z _ ↦ ?_⟩
    set p₀ := exactStepPoint nonlinearExampleSLP x 0
    rw [(hf0 z).fderiv, (hf0 p₀).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv0 : |v.1 0| ≤ ‖v‖ := le_trans (norm_le_pi_norm v.1 0) (le_max_left ‖v.1‖ ‖v.2‖)
    have hv1 : |v.1 1| ≤ ‖v‖ := le_trans (norm_le_pi_norm v.1 1) (le_max_left ‖v.1‖ ‖v.2‖)
    have hz0 : |z.1 0 - p₀.1 0| ≤ ‖z - p₀‖ :=
      le_trans (norm_le_pi_norm (z.1 - p₀.1) 0) (le_max_left ‖z.1 - p₀.1‖ ‖z.2 - p₀.2‖)
    have hz1 : |z.1 1 - p₀.1 1| ≤ ‖z - p₀‖ :=
      le_trans (norm_le_pi_norm (z.1 - p₀.1) 1) (le_max_left ‖z.1 - p₀.1‖ ‖z.2 - p₀.2‖)
    have hval : ((z.1 0 • π1 + z.1 1 • π0) - (p₀.1 0 • π1 + p₀.1 1 • π0)) v =
        (z.1 0 * v.1 1 + z.1 1 * v.1 0) - (p₀.1 0 * v.1 1 + p₀.1 1 * v.1 0) := by simp [π0, π1]
    have hrew : (z.1 0 * v.1 1 + z.1 1 * v.1 0) - (p₀.1 0 * v.1 1 + p₀.1 1 * v.1 0) =
        (z.1 0 - p₀.1 0) * v.1 1 + (z.1 1 - p₀.1 1) * v.1 0 := by ring
    rw [Real.norm_eq_abs, hval, hrew]
    calc |(z.1 0 - p₀.1 0) * v.1 1 + (z.1 1 - p₀.1 1) * v.1 0|
        ≤ |z.1 0 - p₀.1 0| * |v.1 1| + |z.1 1 - p₀.1 1| * |v.1 0| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖z - p₀‖ * ‖v‖ + ‖z - p₀‖ * ‖v‖ := add_le_add
          (mul_le_mul hz0 hv1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hz1 hv0 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖z - p₀‖ * ‖v‖ := by ring
  · refine ⟨fun z _ ↦ (hf1 z).differentiableAt, fun z _ ↦ ?_⟩
    rw [(hf1 z).fderiv, (hf1 (exactStepPoint nonlinearExampleSLP x 1)).fderiv, sub_self, norm_zero]
    positivity

/-- Concrete instantiation of Cut-Point Abstraction Soundness on `nonlinearExampleSLP` over
`x_0 ∈ [1, 2]`, `x_1 ∈ [1, 3]` with exact primary inputs (`E_x = 0`) and `0 ≤ u ≤ 1`: abstracting
`s_0 = x_0 * x_1 ∈ [1, 6]` with error bound `6 * u` yields the sound output bound `20 * u` on
`s_1`, instantiated at `x = ![2, 3]`. -/
theorem nonlinearExampleSLP_cutpoint_soundness {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let I_x : Set (Fin 2 → ℝ) := { x | x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ x 1 ∈ Set.Icc (1 : ℝ) 3 }
    IsSoundStepBound nonlinearExampleSLP I_x 0 u 1 (20 * u) ∧
      ∀ δ : Fin 2 → ℝ, (∀ i, |δ i| ≤ u) →
        |totalError nonlinearExampleSLP ![2, 3] ![2, 3] δ 1| ≤ 20 * u := by
  intro I_x
  let I_abs : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (1 : ℝ) 6
  let E_abs : Fin 1 → ℝ := fun _ ↦ 6 * u
  have hI_abs : ∀ x ∈ I_x, ∀ t : Fin 1,
      evalExact nonlinearExampleSLP x ⟨t.1, lt_of_lt_of_le t.2 (by decide : 1 ≤ 2)⟩ ∈ I_abs t := by
    intro x ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ t; fin_cases t
    change evalExact nonlinearExampleSLP x 0 ∈ Set.Icc (1 : ℝ) 6
    rw [(evalExact_nonlinearExampleSLP x).1]; exact ⟨by nlinarith, by nlinarith⟩
  have hE_abs : ∀ t : Fin 1, IsSoundStepBound nonlinearExampleSLP I_x 0 u
      ⟨t.1, lt_of_lt_of_le t.2 (by decide : 1 ≤ 2)⟩ (E_abs t) := by
    intro t; fin_cases t; rw [isSoundStepBound_iff]
    intro x x_tilde δ ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ hx_err hδ
    have hx_eq : x_tilde = x := by
      ext j; simpa only [Pi.zero_apply, abs_nonpos_iff, sub_eq_zero] using hx_err j
    rw [hx_eq]; change |totalError nonlinearExampleSLP x x δ 0| ≤ 6 * u
    rw [totalError_def, evalRounded_apply, (evalExact_nonlinearExampleSLP x).1]
    change |x 0 * x 1 * (1 + δ 0) - x 0 * x 1| ≤ 6 * u
    rw [show x 0 * x 1 * (1 + δ 0) - x 0 * x 1 = (x 0 * x 1) * δ 0 by ring, abs_mul]
    have hprod : |x 0 * x 1| ≤ 6 := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
    exact mul_le_mul hprod (hδ 0) (abs_nonneg _) (by norm_num)
  have hRem : IsSoundStepBound (abstractPrefix nonlinearExampleSLP 1 (by decide : 1 ≤ 2))
      (abstractInputSet I_x I_abs) (Fin.append (0 : Fin 2 → ℝ) E_abs) u ⟨0, by decide⟩
      (20 * u) := by
    rw [isSoundStepBound_iff]; intro x_aug x_aug_tilde δ_rem hx_aug haug_err hδ_rem
    obtain ⟨⟨⟨hx0_lo, hx0_hi⟩, _⟩, hfv⟩ := mem_abstractInputSet_iff.mp hx_aug
    obtain ⟨hfv_lo, hfv_hi⟩ := hfv 0
    have hx0_err : x_aug_tilde (Fin.castAdd 1 (0 : Fin 2)) =
        x_aug (Fin.castAdd 1 (0 : Fin 2)) := by
      have h0 := haug_err (Fin.castAdd 1 (0 : Fin 2)); rw [Fin.append_left] at h0
      simpa only [Pi.zero_apply, abs_nonpos_iff, sub_eq_zero] using h0
    have hfv_err : |x_aug_tilde (Fin.natAdd 2 (0 : Fin 1)) -
        x_aug (Fin.natAdd 2 (0 : Fin 1))| ≤ 6 * u := by
      have hf0 := haug_err (Fin.natAdd 2 (0 : Fin 1)); rwa [Fin.append_right] at hf0
    rw [totalError_def, evalRounded_apply, evalExact_apply]
    change |(x_aug_tilde (Fin.natAdd 2 (0 : Fin 1)) + x_aug_tilde (Fin.castAdd 1 (0 : Fin 2))) *
          (1 + δ_rem ⟨0, by decide⟩) -
        (x_aug (Fin.natAdd 2 (0 : Fin 1)) + x_aug (Fin.castAdd 1 (0 : Fin 2)))| ≤ 20 * u
    rw [hx0_err]
    set fv := x_aug (Fin.natAdd 2 (0 : Fin 1)); set fv_t := x_aug_tilde (Fin.natAdd 2 (0 : Fin 1))
    set x0 := x_aug (Fin.castAdd 1 (0 : Fin 2)); set d1 := δ_rem ⟨0, by decide⟩
    have hd1 : |d1| ≤ u := hδ_rem ⟨0, by decide⟩
    have h1d1 : |1 + d1| ≤ 2 := by have := abs_add_le 1 d1; norm_num at this; linarith
    have hsum_abs : |fv + x0| ≤ 8 := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [show (fv_t + x0) * (1 + d1) - (fv + x0) = (fv_t - fv) * (1 + d1) + (fv + x0) * d1 by ring]
    calc |(fv_t - fv) * (1 + d1) + (fv + x0) * d1|
        ≤ |fv_t - fv| * |1 + d1| + |fv + x0| * |d1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (6 * u) * 2 + 8 * u := add_le_add
          (mul_le_mul hfv_err h1d1 (abs_nonneg _) (by positivity))
          (mul_le_mul hsum_abs hd1 (abs_nonneg _) (by norm_num))
      _ = 20 * u := by ring
  have hSound : IsSoundStepBound nonlinearExampleSLP I_x 0 u 1 (20 * u) :=
    isSoundStepBound_of_abstractPrefix nonlinearExampleSLP (by decide : 1 ≤ 2) hI_abs hE_abs hRem
  refine ⟨hSound, fun δ hδ ↦ ?_⟩
  refine (isSoundStepBound_iff _ _ _ _ _ _).mp hSound ![2, 3] ![2, 3] δ ?_ (fun _ ↦ by simp) hδ
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end NonVacuityWitness

end Papers.arxiv_2004_11960
