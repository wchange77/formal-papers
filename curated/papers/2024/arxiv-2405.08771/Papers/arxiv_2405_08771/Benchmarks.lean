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

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Discretization, Saddle-Node Hysteresis, and Hopf Normal-Form Benchmarks

Formalization under standard Lean axioms of the numerical discretization and burst-sampling
protocol of Section 4 (`\label{sec:data}`, line 271) and Section 5 (`\label{sec:results}`,
line 365), together with the saddle-node hysteresis loop (Section 4.1, lines 298–308) and
supercritical Hopf normal form (Section 4.2, lines 309–322) benchmarks from Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`):

1. **Fourth-order central finite differences, burst sampling, and autonomous RK4** (Section 4,
   line 271; Section 5, line 365): `centralDiff4`, linearity, polynomial exactness
   `centralDiff4_polynomial_eq_deriv` up to degree $4$, fifth-degree truncation
   `centralDiff4_pow_five`, burst-sampling operators `burstCenter`, `burstStateSample`,
   `burstDerivApprox` (`burstDerivApprox_eq_of_poly`), and autonomous parameterized RK4
   `paramRK4Step` (`paramRK4Step_zero`, `paramRK4Step_eq_self_of_equilibrium`) on canonical
   `rk4Step`.
2. **Saddle-node hysteresis loop** (Section 4.1, lines 298–308): `saddleNodeField`, odd symmetry,
   fold state characterization `saddleNode_deriv_eq_zero_iff`, exact bifurcation parameter
   `saddleNodeBifParam` ($2 / (3\sqrt{3})$) with cubic double-root factorizations, counterexample
   `saddleNode_half_mem_paper_range_and_unique_eq` at $\mu = 1/2 \in (-1/\sqrt{3}, 1/\sqrt{3})$,
   bistability `exists_saddleNode_bistable_branches` for $|\mu| < 2 / (3\sqrt{3})$, and uniqueness
   `existsUnique_saddleNode_eq_of_gt_bifParam` for $|\mu| > 2 / (3\sqrt{3})$.
3. **Supercritical Hopf normal form** (Section 4.2, lines 309–322): `hopfField`, origin Jacobian
   `hopfJacobianZero` (`hasFDerivAt_hopfField_zero`) with complex eigenvalues $\mu \pm i$, radial
   Lyapunov identity `hasDerivAt_hopf_radiusSq`, clockwise counterexample
   `hopfClockwiseCurve_not_solution` with constant squared residual $4\mu > 0$, and
   counterclockwise limit cycle `hopfLimitCycle` (`hasDerivAt_hopfLimitCycle`,
   `hopfLimitCycle_radiusSq`, `hopfLimitCycle_periodic`).

## Main declarations

- `centralDiff4`, `centralDiff4_pow_le_four`, `centralDiff4_pow_five`,
  `centralDiff4_polynomial_eq_deriv`, `burstCenter`, `burstStateSample`, `burstDerivApprox`,
  `burstDerivApprox_eq_of_poly`, `paramRK4Step`, `paramRK4Step_zero`,
  `paramRK4Step_eq_self_of_equilibrium`.
- `saddleNodeField`, `saddleNode_deriv_eq_zero_iff`, `saddleNodeBifParam`,
  `saddleNodeField_pos_bifParam_factor`, `saddleNodeField_neg_bifParam_factor`,
  `saddleNode_half_mem_paper_range_and_unique_eq`, `exists_saddleNode_bistable_branches`,
  `existsUnique_saddleNode_eq_of_gt_bifParam`.
- `hopfField`, `hopfField_eq_zero_iff`, `hopfJacobianZero`, `hasFDerivAt_hopfField_zero`,
  `charpoly_hopfJacobianZero`, `aeval_charpoly_hopfJacobianZero_iff`, `hasDerivAt_hopf_radiusSq`,
  `hopfClockwiseCurve`, `hopfClockwiseCurve_not_solution`, `hopfLimitCycle`,
  `hopfLimitCycle_radiusSq`, `hasDerivAt_hopfLimitCycle`, `hopfLimitCycle_periodic`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 4 intro (`\label{sec:data}`, line 271) and Section 5 (`\label{sec:results}`, line 365):
  `centralDiff4`, `centralDiff4_polynomial_eq_deriv`, `burstCenter`, `burstStateSample`,
  `burstDerivApprox`, `burstDerivApprox_eq_of_poly`, `paramRK4Step`,
  `paramRK4Step_eq_self_of_equilibrium`.
- Section 4.1 (lines 298–308): `saddleNodeField`, `saddleNodeBifParam`,
  `saddleNode_deriv_eq_zero_iff`, `saddleNode_half_mem_paper_range_and_unique_eq`,
  `exists_saddleNode_bistable_branches`, `existsUnique_saddleNode_eq_of_gt_bifParam`.
- Section 4.2 (lines 309–322): `hopfField`, `hopfJacobianZero`, `hasFDerivAt_hopfField_zero`,
  `aeval_charpoly_hopfJacobianZero_iff`, `hasDerivAt_hopf_radiusSq`, `hopfClockwiseCurve`,
  `hopfClockwiseCurve_not_solution`, `hopfLimitCycle`, `hasDerivAt_hopfLimitCycle`,
  `hopfLimitCycle_radiusSq`, `hopfLimitCycle_periodic`.

## Formalization Notes

Records two statement discrepancies from `arXiv:2405.08771v1` (`README.md#formalization-notes`):
1. **Section 4.1 (line 305)**: states saddle-node bifurcations at $\mu = \pm 1/\sqrt{3}$ with
   bistability on $(-1/\sqrt{3}, 1/\sqrt{3})$; $x_* = \pm 1/\sqrt{3}$ is the fold state, while the
   bifurcation parameter is $\mu_c = \pm 2 / (3\sqrt{3})$ (`saddleNodeBifParam`), witnessed at
   $\mu = 1/2$ by `saddleNode_half_mem_paper_range_and_unique_eq`.
2. **Section 4.2 (line 319)**: writes the Hopf limit cycle clockwise as
   $\sqrt{\mu}(\sin(t + \phi), \cos(t + \phi))^\top$, which has squared ODE residual $4\mu > 0$
   (`hopfClockwiseCurve_not_solution`); the counterclockwise curve `hopfLimitCycle` solves the ODE
   (`hasDerivAt_hopfLimitCycle`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

/-! ### 1. Fourth-order central finite differences, burst sampling, and parameterized RK4 -/

section Discretization

/-- Five-point fourth-order central finite-difference quotient
$\frac{-f(t + 2h) + 8 f(t + h) - 8 f(t - h) + f(t - 2h)}{12 h}$ approximating $f'(t)$. -/
noncomputable def centralDiff4 (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-f (t + 2 * h) + 8 * f (t + h) - 8 * f (t - h) + f (t - 2 * h)) / (12 * h)

lemma centralDiff4_def (h : ℝ) (f : ℝ → ℝ) :
    centralDiff4 h f = fun t ↦
      (-f (t + 2 * h) + 8 * f (t + h) - 8 * f (t - h) + f (t - 2 * h)) / (12 * h) := rfl

@[simp, grind =] lemma centralDiff4_apply (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    centralDiff4 h f t =
      (-f (t + 2 * h) + 8 * f (t + h) - 8 * f (t - h) + f (t - 2 * h)) / (12 * h) := rfl

/-- `centralDiff4` vanishes identically on constant functions. -/
lemma centralDiff4_const (h c t : ℝ) : centralDiff4 h (fun _ ↦ c) t = 0 := by
  rw [centralDiff4_apply]; ring

/-- At zero step size $h = 0$, `centralDiff4` evaluates to $0$. -/
lemma centralDiff4_zero_step (f : ℝ → ℝ) (t : ℝ) : centralDiff4 0 f t = 0 := by
  simp [centralDiff4_apply]

/-- Additivity of `centralDiff4` in the differentiated function. -/
theorem centralDiff4_add (h : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    centralDiff4 h (fun s ↦ f s + g s) t = centralDiff4 h f t + centralDiff4 h g t := by
  simp only [centralDiff4_apply]; ring

/-- Subtraction linearity of `centralDiff4` in the differentiated function. -/
theorem centralDiff4_sub (h : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    centralDiff4 h (fun s ↦ f s - g s) t = centralDiff4 h f t - centralDiff4 h g t := by
  simp only [centralDiff4_apply]; ring

/-- Scalar homogeneity of `centralDiff4` in the differentiated function. -/
theorem centralDiff4_smul (h c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    centralDiff4 h (fun s ↦ c * f s) t = c * centralDiff4 h f t := by
  simp only [centralDiff4_apply]; ring

/-- Finite-sum linearity of `centralDiff4`. -/
theorem centralDiff4_sum {ι : Type*} (s : Finset ι) (h : ℝ) (f : ι → ℝ → ℝ) (t : ℝ) :
    centralDiff4 h (fun τ ↦ ∑ i ∈ s, f i τ) t = ∑ i ∈ s, centralDiff4 h (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [centralDiff4_add, ih]

/-- Exactness of `centralDiff4` on monomials $s \mapsto s^k$ for all $k \le 4$ and $h \ne 0$. -/
theorem centralDiff4_pow_le_four {k : ℕ} (hk : k ≤ 4) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    centralDiff4 h (fun s ↦ s ^ k) t = (k : ℝ) * t ^ (k - 1) := by
  rw [centralDiff4_apply, div_eq_iff (mul_ne_zero (by norm_num) hh)]
  interval_cases k <;> norm_num <;> ring

/-- Exact fifth-degree truncation identity for `centralDiff4`: on $s \mapsto s^5$ with $h \ne 0$,
`centralDiff4` equals $5 t^4 - 4 h^4$, witnessing exact fourth-order accuracy. -/
theorem centralDiff4_pow_five {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    centralDiff4 h (fun s ↦ s ^ 5) t = 5 * t ^ 4 - 4 * h ^ 4 := by
  rw [centralDiff4_apply, div_eq_iff (mul_ne_zero (by norm_num) hh)]; ring

/-- Exactness of `centralDiff4` on all real polynomials of degree at most $4$: for every
$P \in \mathbb{R}[X]$ with $\deg P \le 4$ and step $h \ne 0$, `centralDiff4` reproduces $P'(t)$
without truncation error. -/
theorem centralDiff4_polynomial_eq_deriv (P : Polynomial ℝ) (hP : P.natDegree ≤ 4)
    {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    centralDiff4 h (fun s ↦ P.eval s) t = P.derivative.eval t := by
  have hdecomp : P = ∑ i ∈ Finset.range 5, Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
    P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)
  have heval : (fun s ↦ P.eval s) = fun s ↦ ∑ i ∈ Finset.range 5, P.coeff i * s ^ i :=
    funext fun s ↦ P.eval_eq_sum_range' (Nat.lt_succ_of_le hP) s
  rw [heval, centralDiff4_sum]
  conv_rhs => rw [hdecomp]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [centralDiff4_smul, centralDiff4_pow_le_four (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hh,
    Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Center time $t_0 + b \, \Delta t_{\mathrm{att}}$ of the $b$-th attractor measurement burst. -/
def burstCenter (t0 dtAtt : ℝ) (b : ℕ) : ℝ := t0 + (b : ℝ) * dtAtt

lemma burstCenter_def (t0 dtAtt : ℝ) :
    burstCenter t0 dtAtt = fun (b : ℕ) ↦ t0 + (b : ℝ) * dtAtt := rfl

@[simp, grind =] lemma burstCenter_apply (t0 dtAtt : ℝ) (b : ℕ) :
    burstCenter t0 dtAtt b = t0 + (b : ℝ) * dtAtt := rfl

/-- Retained central state measurement $x(t_0 + b \, \Delta t_{\mathrm{att}})$ of the $b$-th
attractor burst. -/
def burstStateSample {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt : ℝ) (b : Fin r) : Fin n → ℝ :=
  x (burstCenter t0 dtAtt b)

lemma burstStateSample_def {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt : ℝ) :
    burstStateSample (r := r) x t0 dtAtt = fun (b : Fin r) ↦ x (burstCenter t0 dtAtt b) := rfl

@[simp, grind =] lemma burstStateSample_apply {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt : ℝ)
    (b : Fin r) : burstStateSample x t0 dtAtt b = x (burstCenter t0 dtAtt b) := rfl

/-- Burst-sampled fourth-order central finite-difference derivative approximation at the $b$-th
burst center using the fast intra-burst step $\Delta t_{\mathrm{tr}}$. -/
noncomputable def burstDerivApprox {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt dtTr : ℝ)
    (b : Fin r) (i : Fin n) : ℝ :=
  centralDiff4 dtTr (fun s ↦ x s i) (burstCenter t0 dtAtt b)

lemma burstDerivApprox_def {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt dtTr : ℝ) :
    burstDerivApprox (r := r) x t0 dtAtt dtTr =
      fun (b : Fin r) (i : Fin n) ↦ centralDiff4 dtTr (fun s ↦ x s i) (burstCenter t0 dtAtt b) :=
  rfl

@[simp, grind =] lemma burstDerivApprox_apply {r n : ℕ} (x : ℝ → Fin n → ℝ) (t0 dtAtt dtTr : ℝ)
    (b : Fin r) (i : Fin n) :
    burstDerivApprox x t0 dtAtt dtTr b i =
      centralDiff4 dtTr (fun s ↦ x s i) (burstCenter t0 dtAtt b) := rfl

/-- Exactness of `burstDerivApprox` on trajectories whose coordinates are polynomials of degree at
most $4$ whenever the intra-burst step $\Delta t_{\mathrm{tr}}$ is nonzero. -/
theorem burstDerivApprox_eq_of_poly {r n : ℕ} {x : ℝ → Fin n → ℝ}
    (hx : ∀ i, ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧ ∀ s, x s i = P.eval s)
    (t0 dtAtt : ℝ) {dtTr : ℝ} (hdt : dtTr ≠ 0) (b : Fin r) (i : Fin n) :
    burstDerivApprox x t0 dtAtt dtTr b i =
      deriv (fun s ↦ x s i) (burstCenter t0 dtAtt b) := by
  obtain ⟨P, hdeg, hP⟩ := hx i
  rw [burstDerivApprox_apply, show (fun s ↦ x s i) = fun s ↦ P.eval s from funext hP,
    centralDiff4_polynomial_eq_deriv P hdeg hdt, Polynomial.deriv]

/-- One step of explicit fourth-order Runge–Kutta integration for an autonomous parameterized
vector field $f : \mathbb{R} \to E \to E$ at parameter $\mu$ and step size $h$. -/
noncomputable def paramRK4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (μ h : ℝ) (x : E) : E :=
  rk4Step (fun _ z ↦ f μ z) h 0 x

lemma paramRK4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E) (μ h : ℝ) :
    paramRK4Step f μ h = fun x ↦ rk4Step (fun _ z ↦ f μ z) h 0 x := rfl

@[simp, grind =] lemma paramRK4Step_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (μ h : ℝ) (x : E) :
    paramRK4Step f μ h x = rk4Step (fun _ z ↦ f μ z) h 0 x := rfl

/-- At step size $h = 0$, `paramRK4Step` acts as the identity map. -/
theorem paramRK4Step_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (μ : ℝ) (x : E) : paramRK4Step f μ 0 x = x :=
  rk4Step_zero (fun _ z ↦ f μ z) 0 x

/-- Any equilibrium $x$ of $f(\mu, \cdot)$ is a fixed point of `paramRK4Step` for every step size
$h \in \mathbb{R}$. -/
theorem paramRK4Step_eq_self_of_equilibrium {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ℝ → E → E} {μ : ℝ} {x : E} (hx : f μ x = 0) (h : ℝ) :
    paramRK4Step f μ h x = x :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ hx) h 0

end Discretization

/-! ### 2. Section 4.1: Saddle-node hysteresis loop -/

section SaddleNode

/-- Scalar vector field $\dot{x} = \mu + x - x^3$ of the saddle-node hysteresis loop. -/
def saddleNodeField (μ x : ℝ) : ℝ := μ + x - x ^ 3

lemma saddleNodeField_def (μ : ℝ) : saddleNodeField μ = fun x ↦ μ + x - x ^ 3 := rfl

@[simp, grind =] lemma saddleNodeField_apply (μ x : ℝ) : saddleNodeField μ x = μ + x - x ^ 3 := rfl

/-- Joint odd symmetry of `saddleNodeField` under $(\mu, x) \mapsto (-\mu, -x)$. -/
theorem saddleNodeField_neg (μ x : ℝ) :
    saddleNodeField (-μ) (-x) = -saddleNodeField μ x := by
  simp only [saddleNodeField_apply]; ring

/-- State derivative $\partial_x (\mu + x - x^3) = 1 - 3 x^2$ of `saddleNodeField`. -/
theorem hasDerivAt_saddleNodeField (μ x : ℝ) :
    HasDerivAt (saddleNodeField μ) (1 - 3 * x ^ 2) x :=
  (((hasDerivAt_const x μ).add (hasDerivAt_id' x)).sub ((hasDerivAt_id' x).pow 3)).congr_deriv
    (by norm_num)

/-- Critical fold state characterization: the linearization $1 - 3 x^2$ of `saddleNodeField`
vanishes if and only if $x = 1 / \sqrt{3}$ or $x = -1 / \sqrt{3}$. -/
theorem saddleNode_deriv_eq_zero_iff (x : ℝ) :
    1 - 3 * x ^ 2 = 0 ↔ x = 1 / Real.sqrt 3 ∨ x = -(1 / Real.sqrt 3) := by
  have hc2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hfac : 1 - 3 * x ^ 2 = -3 * (x - 1 / Real.sqrt 3) * (x + 1 / Real.sqrt 3) := by
    linear_combination -3 * hc2
  rw [hfac, mul_assoc, mul_eq_zero, mul_eq_zero]
  simp only [show (-3 : ℝ) ≠ 0 by norm_num, false_or, sub_eq_zero]
  exact ⟨fun h ↦ h.imp id eq_neg_of_add_eq_zero_left,
    fun h ↦ h.imp id fun hx ↦ by rw [hx, neg_add_cancel]⟩

/-- Exact saddle-node bifurcation parameter magnitude $\mu_c = \frac{2}{3\sqrt{3}}$ of
$\dot{x} = \mu + x - x^3$. -/
noncomputable def saddleNodeBifParam : ℝ := 2 / (3 * Real.sqrt 3)

lemma saddleNodeBifParam_def : saddleNodeBifParam = 2 / (3 * Real.sqrt 3) := rfl

@[grind =] lemma saddleNodeBifParam_eq : saddleNodeBifParam = 2 / (3 * Real.sqrt 3) := rfl

/-- Strict positivity of `saddleNodeBifParam`. -/
theorem saddleNodeBifParam_pos : 0 < saddleNodeBifParam := by
  rw [saddleNodeBifParam_def]; positivity

/-- Double-root factorization of `saddleNodeField` at $+\mu_c$:
$\mu_c + x - x^3 = -(x - \frac{2}{\sqrt{3}})(x + \frac{1}{\sqrt{3}})^2$. -/
theorem saddleNodeField_pos_bifParam_factor (x : ℝ) :
    saddleNodeField saddleNodeBifParam x =
      -(x - 2 / Real.sqrt 3) * (x + 1 / Real.sqrt 3) ^ 2 := by
  let c : ℝ := 1 / Real.sqrt 3
  have hc2 : c ^ 2 = 1 / 3 := by dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hbif : saddleNodeBifParam = 2 * c ^ 3 := by
    calc saddleNodeBifParam = 2 * (1 / 3) * c := by
          rw [saddleNodeBifParam_def]; dsimp only [c]; ring
      _ = 2 * c ^ 3 := by rw [← hc2]; ring
  calc saddleNodeField saddleNodeBifParam x
      = 2 * c ^ 3 + 3 * c ^ 2 * x - x ^ 3 := by rw [saddleNodeField_apply, hbif, hc2]; ring
    _ = -(x - 2 * c) * (x + c) ^ 2 := by ring
    _ = -(x - 2 / Real.sqrt 3) * (x + 1 / Real.sqrt 3) ^ 2 := by dsimp only [c]; ring

/-- Double-root factorization of `saddleNodeField` at $-\mu_c$:
$-\mu_c + x - x^3 = -(x + \frac{2}{\sqrt{3}})(x - \frac{1}{\sqrt{3}})^2$. -/
theorem saddleNodeField_neg_bifParam_factor (x : ℝ) :
    saddleNodeField (-saddleNodeBifParam) x =
      -(x + 2 / Real.sqrt 3) * (x - 1 / Real.sqrt 3) ^ 2 := by
  calc saddleNodeField (-saddleNodeBifParam) x
      = -saddleNodeField saddleNodeBifParam (-x) := by
        simpa only [neg_neg] using saddleNodeField_neg saddleNodeBifParam (-x)
    _ = -(x + 2 / Real.sqrt 3) * (x - 1 / Real.sqrt 3) ^ 2 := by
        rw [saddleNodeField_pos_bifParam_factor]; ring

/-- At $\mu = +\mu_c$, $x = -1/\sqrt{3}$ is a degenerate equilibrium of `saddleNodeField`. -/
theorem saddleNodeField_bifParam_neg_crit :
    saddleNodeField saddleNodeBifParam (-(1 / Real.sqrt 3)) = 0 := by
  rw [saddleNodeField_pos_bifParam_factor]; ring

/-- At $\mu = -\mu_c$, $x = +1/\sqrt{3}$ is a degenerate equilibrium of `saddleNodeField`. -/
theorem saddleNodeField_neg_bifParam_pos_crit :
    saddleNodeField (-saddleNodeBifParam) (1 / Real.sqrt 3) = 0 := by
  rw [saddleNodeField_neg_bifParam_factor]; ring

private lemma existsUnique_saddleNode_eq_of_gt_pos {μ : ℝ} (hμ : saddleNodeBifParam < μ) :
    ∃! x : ℝ, saddleNodeField μ x = 0 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hμ_pos : 0 < μ := saddleNodeBifParam_pos.trans hμ
  have h_no_le : ∀ x ≤ 2 / Real.sqrt 3, 0 < saddleNodeField μ x := fun x hx ↦ by
    have hdiff : saddleNodeField μ x =
        (μ - saddleNodeBifParam) + saddleNodeField saddleNodeBifParam x := by
      simp only [saddleNodeField_apply]; ring
    rw [hdiff, saddleNodeField_pos_bifParam_factor]
    have hnn : 0 ≤ -(x - 2 / Real.sqrt 3) * (x + 1 / Real.sqrt 3) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have ha_lt_two : 2 / Real.sqrt 3 < 2 := (div_lt_iff₀ hs_pos).mpr (by nlinarith [hs2, hs_pos])
  let a : ℝ := 2 / Real.sqrt 3
  let b : ℝ := μ + 2
  have hfb : saddleNodeField μ b ≤ 0 := by rw [saddleNodeField_apply]; nlinarith [sq_nonneg μ]
  have hcont : ContinuousOn (saddleNodeField μ) (Set.Icc a b) := by
    rw [saddleNodeField_def]; fun_prop
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' (by linarith : a ≤ b) hcont
    ⟨hfb, (h_no_le a le_rfl).le⟩
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  have hc_lt_a : 1 / Real.sqrt 3 < 2 / Real.sqrt 3 := div_lt_div_of_pos_right one_lt_two hs_pos
  have hc_pos : 0 < 1 / Real.sqrt 3 := by positivity
  have hx₀_c : 1 / Real.sqrt 3 < x₀ := hc_lt_a.trans (by
    by_contra hle; exact (h_no_le x₀ (not_lt.mp hle)).ne' hx₀)
  have hy_c : 1 / Real.sqrt 3 < y := hc_lt_a.trans (by
    by_contra hle; exact (h_no_le y (not_lt.mp hle)).ne' hy)
  have hc2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs2]
  have hsub : (y - x₀) * (1 - (y ^ 2 + y * x₀ + x₀ ^ 2)) = 0 := by
    calc (y - x₀) * (1 - (y ^ 2 + y * x₀ + x₀ ^ 2))
        = saddleNodeField μ y - saddleNodeField μ x₀ := by simp only [saddleNodeField_apply]; ring
      _ = 0 := by rw [hy, hx₀, sub_self]
  rcases mul_eq_zero.mp hsub with h_eq | h_quad
  · exact sub_eq_zero.mp h_eq
  · exfalso
    nlinarith [hc2, mul_lt_mul'' hy_c hy_c hc_pos.le hc_pos.le,
      mul_lt_mul'' hx₀_c hx₀_c hc_pos.le hc_pos.le, mul_lt_mul'' hy_c hx₀_c hc_pos.le hc_pos.le]

/-- Beyond the fold bifurcation threshold ($|\mu| > \frac{2}{3\sqrt{3}}$), the saddle-node system
$\dot{x} = \mu + x - x^3$ admits a unique real equilibrium. -/
theorem existsUnique_saddleNode_eq_of_gt_bifParam {μ : ℝ} (hμ : saddleNodeBifParam < |μ|) :
    ∃! x : ℝ, saddleNodeField μ x = 0 := by
  rcases lt_abs.mp hμ with hpos | hneg
  · exact existsUnique_saddleNode_eq_of_gt_pos hpos
  · obtain ⟨y, hy, hy_uniq⟩ := existsUnique_saddleNode_eq_of_gt_pos hneg
    refine ⟨-y, ?_, fun z hz ↦ ?_⟩
    · simpa only [neg_neg, hy, neg_zero] using saddleNodeField_neg (-μ) y
    · have hz' : saddleNodeField (-μ) (-z) = 0 := by
        dsimp only at hz; rw [saddleNodeField_neg, hz, neg_zero]
      linarith [hy_uniq (-z) hz']

/-- At $\mu = 1/2$, the parameter lies strictly inside $(-1/\sqrt{3}, 1/\sqrt{3})$, yet
$\dot{x} = \mu + x - x^3$ admits a unique real equilibrium rather than two coexisting stable
equilibrium branches. -/
theorem saddleNode_half_mem_paper_range_and_unique_eq :
    (-(1 / Real.sqrt 3) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 / Real.sqrt 3) ∧
      ∃! x : ℝ, saddleNodeField (1 / 2) x = 0 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨by linarith [div_pos zero_lt_one hs_pos], ?_⟩,
    existsUnique_saddleNode_eq_of_gt_bifParam ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hs_pos]; nlinarith [hs2]
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), saddleNodeBifParam_def,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (3 * Real.sqrt 3) ^ 2 = 27 by calc
      (3 * Real.sqrt 3) ^ 2 = 9 * Real.sqrt 3 ^ 2 := by ring
      _ = 27 := by rw [hs2]; norm_num, hs_pos]

/-- Hysteresis bistability for `saddleNodeField`: for every $|\mu| < \frac{2}{3\sqrt{3}}$, the
system $\dot{x} = \mu + x - x^3$ possesses three distinct equilibria
$x_- < -1/\sqrt{3} < x_0 < 1/\sqrt{3} < x_+$, where the outer branches $x_\pm$ are linearly stable
($1 - 3 x_\pm^2 < 0$) and the middle branch $x_0$ is linearly unstable ($1 - 3 x_0^2 > 0$). -/
theorem exists_saddleNode_bistable_branches {μ : ℝ} (hμ : |μ| < saddleNodeBifParam) :
    ∃ xNeg xMid xPos : ℝ,
      xNeg < -(1 / Real.sqrt 3) ∧
      xMid ∈ Set.Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3) ∧
      1 / Real.sqrt 3 < xPos ∧
      saddleNodeField μ xNeg = 0 ∧
      saddleNodeField μ xMid = 0 ∧
      saddleNodeField μ xPos = 0 ∧
      1 - 3 * xNeg ^ 2 < 0 ∧
      0 < 1 - 3 * xMid ^ 2 ∧
      1 - 3 * xPos ^ 2 < 0 := by
  obtain ⟨hμ_lo, hμ_hi⟩ := abs_lt.mp hμ
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let c : ℝ := 1 / Real.sqrt 3
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := (div_lt_one hs_pos).mpr (by nlinarith [hs2, hs_pos])
  have hc2 : c ^ 2 = 1 / 3 := by dsimp only [c]; rw [div_pow, one_pow, hs2]
  have hc_cube : c - c ^ 3 = saddleNodeBifParam := by
    calc c - c ^ 3 = c * (1 - c ^ 2) := by ring
      _ = saddleNodeBifParam := by rw [hc2, saddleNodeBifParam_def]; dsimp only [c]; ring
  have hbif_lt_one : saddleNodeBifParam < 1 := by linarith [pow_pos hc_pos 3]
  have hf_neg2 : 0 < saddleNodeField μ (-2) := by rw [saddleNodeField_apply]; linarith
  have hf_negc : saddleNodeField μ (-c) < 0 := by
    linarith [hc_cube, show saddleNodeField μ (-c) = μ - (c - c ^ 3) by
      rw [saddleNodeField_apply]; ring]
  have hf_posc : 0 < saddleNodeField μ c := by
    linarith [hc_cube, show saddleNodeField μ c = μ + (c - c ^ 3) by
      rw [saddleNodeField_apply]; ring]
  have hf_pos2 : saddleNodeField μ 2 < 0 := by rw [saddleNodeField_apply]; linarith
  have hcont : Continuous (saddleNodeField μ) := by rw [saddleNodeField_def]; fun_prop
  obtain ⟨xNeg, hxNeg_mem, hxNeg_eq⟩ := intermediate_value_Icc' (by linarith : (-2 : ℝ) ≤ -c)
    hcont.continuousOn ⟨hf_negc.le, hf_neg2.le⟩
  obtain ⟨xMid, hxMid_mem, hxMid_eq⟩ := intermediate_value_Icc (by linarith : -c ≤ c)
    hcont.continuousOn ⟨hf_negc.le, hf_posc.le⟩
  obtain ⟨xPos, hxPos_mem, hxPos_eq⟩ := intermediate_value_Icc' (by linarith : c ≤ (2 : ℝ))
    hcont.continuousOn ⟨hf_pos2.le, hf_posc.le⟩
  have hxNeg_lt : xNeg < -c := lt_of_le_of_ne hxNeg_mem.2 fun h ↦ hf_negc.ne (h ▸ hxNeg_eq)
  have hxMid_gt : -c < xMid := lt_of_le_of_ne hxMid_mem.1 fun h ↦ hf_negc.ne (h ▸ hxMid_eq)
  have hxMid_lt : xMid < c := lt_of_le_of_ne hxMid_mem.2 fun h ↦ hf_posc.ne' (h ▸ hxMid_eq)
  have hxPos_gt : c < xPos := lt_of_le_of_ne hxPos_mem.1 fun h ↦ hf_posc.ne' (h ▸ hxPos_eq)
  exact ⟨xNeg, xMid, xPos, hxNeg_lt, ⟨hxMid_gt, hxMid_lt⟩, hxPos_gt,
    hxNeg_eq, hxMid_eq, hxPos_eq, by nlinarith [hc2], by nlinarith [hc2], by nlinarith [hc2]⟩

end SaddleNode

/-! ### 3. Section 4.2: Supercritical Hopf normal form -/

section HopfNormalForm

/-- Planar supercritical Hopf normal-form vector field
$\dot{x} = \mu x - y - x(x^2 + y^2)$, $\dot{y} = x + \mu y - y(x^2 + y^2)$. -/
def hopfField (μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2),
    x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)]

lemma hopfField_def (μ : ℝ) :
    hopfField μ = fun x ↦
      ![μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2),
        x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)] := rfl

@[simp, grind =] lemma hopfField_zero_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfField μ x 0 = μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2) := rfl

@[simp, grind =] lemma hopfField_one_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    hopfField μ x 1 = x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2) := rfl

/-- The origin is an equilibrium of `hopfField` for every $\mu \in \mathbb{R}$. -/
@[simp] theorem hopfField_zero (μ : ℝ) : hopfField μ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Odd state symmetry `hopfField μ (-x) = -hopfField μ x` of the Hopf normal form. -/
theorem hopfField_neg (μ : ℝ) (x : Fin 2 → ℝ) : hopfField μ (-x) = -hopfField μ x := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.neg_apply, hopfField_zero_coord,
      hopfField_one_coord] <;>
    ring

/-- The origin is the unique equilibrium of `hopfField` for every $\mu \in \mathbb{R}$. -/
theorem hopfField_eq_zero_iff (μ : ℝ) (x : Fin 2 → ℝ) : hopfField μ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hopfField_zero μ⟩
  have h0 : hopfField μ x 0 = 0 := congr_fun h 0
  have h1 : hopfField μ x 1 = 0 := congr_fun h 1
  simp only [hopfField_zero_coord, hopfField_one_coord] at h0 h1
  have hrad : x 0 ^ 2 + x 1 ^ 2 = 0 := by linear_combination x 0 * h1 - x 1 * h0
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Linearization matrix $\begin{pmatrix} \mu & -1 \\ 1 & \mu \end{pmatrix}$ of `hopfField` at the
origin. -/
def hopfJacobianZero (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, -1], ![1, μ]]

lemma hopfJacobianZero_def (μ : ℝ) : hopfJacobianZero μ = Matrix.of ![![μ, -1], ![1, μ]] := rfl

/-- `hopfJacobianZero μ` is the exact Fréchet derivative of `hopfField μ` at the origin. -/
theorem hasFDerivAt_hopfField_zero (μ : ℝ) :
    HasFDerivAt (hopfField μ) (Matrix.toLin' (hopfJacobianZero μ)).toContinuousLinearMap 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (hopfJacobianZero μ)).toContinuousLinearMap
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 0 := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 0 := p1.hasFDerivAt
  have hrad : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) _ 0 :=
    ((hp0.pow 2).add (hp1.pow 2))
  refine (hasFDerivAt_pi (φ := fun i x ↦ hopfField μ x i)
    (φ' := fun i ↦ (ContinuousLinearMap.proj i).comp L) |>.mpr fun i ↦ ?_).congr_fderiv
    (by ext v j; rfl)
  fin_cases i
  · change HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ * x 0 - x 1 - x 0 * (x 0 ^ 2 + x 1 ^ 2)) _ 0
    refine (((hp0.const_mul μ).sub hp1).sub (hp0.mul hrad)).congr_fderiv ?_
    ext v
    simp [L, p0, p1, hopfJacobianZero, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 + μ * x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2)) _ 0
    refine ((hp0.add (hp1.const_mul μ)).sub (hp1.mul hrad)).congr_fderiv ?_
    ext v
    simp [L, p0, p1, hopfJacobianZero, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]

/-- Trace $2\mu$ of `hopfJacobianZero`. -/
@[simp] theorem trace_hopfJacobianZero (μ : ℝ) : (hopfJacobianZero μ).trace = 2 * μ := by
  simp only [hopfJacobianZero, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Determinant $\mu^2 + 1$ of `hopfJacobianZero`. -/
@[simp] theorem det_hopfJacobianZero (μ : ℝ) : (hopfJacobianZero μ).det = μ ^ 2 + 1 := by
  rw [hopfJacobianZero, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Characteristic polynomial $X^2 - 2\mu X + (\mu^2 + 1)$ of `hopfJacobianZero`. -/
theorem charpoly_hopfJacobianZero (μ : ℝ) :
    (hopfJacobianZero μ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * μ) * Polynomial.X + Polynomial.C (μ ^ 2 + 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm]
  simp only [hopfJacobianZero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_mul, map_neg, map_one, map_ofNat, map_pow]; ring

/-- Complex eigenvalue characterization for `hopfJacobianZero`: the roots of the characteristic
polynomial are $\mu \pm i$, crossing the imaginary axis transversely at $\mu = 0$. -/
theorem aeval_charpoly_hopfJacobianZero_iff (μ : ℝ) (z : ℂ) :
    Polynomial.aeval z (hopfJacobianZero μ).charpoly = 0 ↔
      z = (μ : ℂ) + Complex.I ∨ z = (μ : ℂ) - Complex.I := by
  rw [charpoly_hopfJacobianZero]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have hfac : z ^ 2 - 2 * (μ : ℂ) * z + ((μ : ℂ) ^ 2 + 1) =
      (z - ((μ : ℂ) + Complex.I)) * (z - ((μ : ℂ) - Complex.I)) := by
    calc z ^ 2 - 2 * (μ : ℂ) * z + ((μ : ℂ) ^ 2 + 1)
        = (z - (μ : ℂ)) ^ 2 - (-1 : ℂ) := by ring
      _ = (z - (μ : ℂ)) ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = (z - ((μ : ℂ) + Complex.I)) * (z - ((μ : ℂ) - Complex.I)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Radial Lyapunov identity for `hopfField`: along any differentiable trajectory $\gamma$ solving
$\dot{\gamma} = \mathrm{hopfField}(\mu, \gamma)$ at time $t$, the squared radius
$r^2 = \gamma_0^2 + \gamma_1^2$ satisfies $\frac{d}{dt}(r^2) = 2 r^2 (\mu - r^2)$. -/
theorem hasDerivAt_hopf_radiusSq {μ : ℝ} {γ : ℝ → Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ γ s 0) (hopfField μ (γ t) 0) t)
    (h1 : HasDerivAt (fun s ↦ γ s 1) (hopfField μ (γ t) 1) t) :
    HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * (γ t 0 ^ 2 + γ t 1 ^ 2) * (μ - (γ t 0 ^ 2 + γ t 1 ^ 2))) t :=
  ((h0.pow 2).add (h1.pow 2)).congr_deriv (by
    simp only [hopfField_zero_coord, hopfField_one_coord]; norm_num; ring)

/-- Clockwise circle parametrization $\sqrt{\mu}(\sin(t + \phi), \cos(t + \phi))^\top$ of radius
$\sqrt{\mu}$ and phase $\phi$ for $\mu \ge 0$. -/
noncomputable def hopfClockwiseCurve (μ φ t : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt μ * Real.sin (t + φ), Real.sqrt μ * Real.cos (t + φ)]

lemma hopfClockwiseCurve_def (μ φ : ℝ) :
    hopfClockwiseCurve μ φ =
      fun t ↦ ![Real.sqrt μ * Real.sin (t + φ), Real.sqrt μ * Real.cos (t + φ)] := rfl

@[simp, grind =] lemma hopfClockwiseCurve_zero_coord (μ φ t : ℝ) :
    hopfClockwiseCurve μ φ t 0 = Real.sqrt μ * Real.sin (t + φ) := rfl

@[simp, grind =] lemma hopfClockwiseCurve_one_coord (μ φ t : ℝ) :
    hopfClockwiseCurve μ φ t 1 = Real.sqrt μ * Real.cos (t + φ) := rfl

/-- For every $\mu > 0$, phase $\phi \in \mathbb{R}$, and time $t \in \mathbb{R}$, the ODE residual
of `hopfClockwiseCurve` with respect to `hopfField` has squared Euclidean norm $4\mu > 0$, so
`hopfClockwiseCurve` fails to solve `hopfField` at every instant $t$. -/
theorem hopfClockwiseCurve_not_solution {μ : ℝ} (hμ : 0 < μ) (φ t : ℝ) :
    (Real.sqrt μ * Real.cos (t + φ) - hopfField μ (hopfClockwiseCurve μ φ t) 0) ^ 2 +
      (-Real.sqrt μ * Real.sin (t + φ) - hopfField μ (hopfClockwiseCurve μ φ t) 1) ^ 2 =
        4 * μ ∧
    ¬ (∀ i : Fin 2,
        HasDerivAt (fun s ↦ hopfClockwiseCurve μ φ s i)
          (hopfField μ (hopfClockwiseCurve μ φ t) i) t) := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsc : Real.sin (t + φ) ^ 2 + Real.cos (t + φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t + φ)
  have hrad : hopfClockwiseCurve μ φ t 0 ^ 2 + hopfClockwiseCurve μ φ t 1 ^ 2 = μ := by
    simp only [hopfClockwiseCurve_zero_coord, hopfClockwiseCurve_one_coord]
    linear_combination Real.sqrt μ ^ 2 * hsc + hsq
  have hres :
      (Real.sqrt μ * Real.cos (t + φ) - hopfField μ (hopfClockwiseCurve μ φ t) 0) ^ 2 +
        (-Real.sqrt μ * Real.sin (t + φ) - hopfField μ (hopfClockwiseCurve μ φ t) 1) ^ 2 =
          4 * μ := by
    rw [hopfField_zero_coord, hopfField_one_coord, hrad]
    simp only [hopfClockwiseCurve_zero_coord, hopfClockwiseCurve_one_coord]
    linear_combination 4 * Real.sqrt μ ^ 2 * hsc + 4 * hsq
  refine ⟨hres, fun hsol ↦ ?_⟩
  have hshift : HasDerivAt (fun s : ℝ ↦ s + φ) 1 t := (hasDerivAt_id' t).add_const φ
  have hd0 : HasDerivAt (fun s ↦ hopfClockwiseCurve μ φ s 0)
      (Real.sqrt μ * Real.cos (t + φ)) t :=
    (hshift.sin.const_mul (Real.sqrt μ)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s ↦ hopfClockwiseCurve μ φ s 1)
      (-Real.sqrt μ * Real.sin (t + φ)) t :=
    (hshift.cos.const_mul (Real.sqrt μ)).congr_deriv (by ring)
  rw [hd0.unique (hsol 0), hd1.unique (hsol 1)] at hres
  linarith [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by ring]

/-- Counterclockwise limit-cycle parametrization $\sqrt{\mu}(\cos(t + \phi), \sin(t + \phi))^\top$
of the supercritical Hopf normal form for $\mu \ge 0$. -/
noncomputable def hopfLimitCycle (μ φ t : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt μ * Real.cos (t + φ), Real.sqrt μ * Real.sin (t + φ)]

lemma hopfLimitCycle_def (μ φ : ℝ) :
    hopfLimitCycle μ φ =
      fun t ↦ ![Real.sqrt μ * Real.cos (t + φ), Real.sqrt μ * Real.sin (t + φ)] := rfl

@[simp, grind =] lemma hopfLimitCycle_zero_coord (μ φ t : ℝ) :
    hopfLimitCycle μ φ t 0 = Real.sqrt μ * Real.cos (t + φ) := rfl

@[simp, grind =] lemma hopfLimitCycle_one_coord (μ φ t : ℝ) :
    hopfLimitCycle μ φ t 1 = Real.sqrt μ * Real.sin (t + φ) := rfl

/-- Constant squared radius $x_0(t)^2 + x_1(t)^2 = \mu$ of `hopfLimitCycle` for $\mu \ge 0$. -/
theorem hopfLimitCycle_radiusSq {μ : ℝ} (hμ : 0 ≤ μ) (φ t : ℝ) :
    hopfLimitCycle μ φ t 0 ^ 2 + hopfLimitCycle μ φ t 1 ^ 2 = μ := by
  simp only [hopfLimitCycle_zero_coord, hopfLimitCycle_one_coord]
  linear_combination Real.sqrt μ ^ 2 * Real.sin_sq_add_cos_sq (t + φ) + Real.sq_sqrt hμ

/-- For every $\mu \ge 0$ and phase $\phi \in \mathbb{R}$, `hopfLimitCycle` is an exact solution of
`hopfField`. -/
theorem hasDerivAt_hopfLimitCycle {μ : ℝ} (hμ : 0 ≤ μ) (φ t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ hopfLimitCycle μ φ s i) (hopfField μ (hopfLimitCycle μ φ t) i) t := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + φ) 1 t := (hasDerivAt_id' t).add_const φ
  have hrad := hopfLimitCycle_radiusSq hμ φ t
  fin_cases i
  · change HasDerivAt (fun s ↦ hopfLimitCycle μ φ s 0) (hopfField μ (hopfLimitCycle μ φ t) 0) t
    exact (hshift.cos.const_mul (Real.sqrt μ)).congr_deriv (by
      rw [hopfField_zero_coord, hrad]
      simp only [hopfLimitCycle_zero_coord, hopfLimitCycle_one_coord]; ring)
  · change HasDerivAt (fun s ↦ hopfLimitCycle μ φ s 1) (hopfField μ (hopfLimitCycle μ φ t) 1) t
    exact (hshift.sin.const_mul (Real.sqrt μ)).congr_deriv (by
      rw [hopfField_one_coord, hrad]
      simp only [hopfLimitCycle_zero_coord, hopfLimitCycle_one_coord]; ring)

/-- Exact $2\pi$-periodicity of `hopfLimitCycle`. -/
theorem hopfLimitCycle_periodic (μ φ t : ℝ) :
    hopfLimitCycle μ φ (t + 2 * Real.pi) = hopfLimitCycle μ φ t := by
  have harg : t + 2 * Real.pi + φ = (t + φ) + 2 * Real.pi := by ring
  ext i; fin_cases i <;> simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

end HopfNormalForm

end Papers.arxiv_2405_08771
