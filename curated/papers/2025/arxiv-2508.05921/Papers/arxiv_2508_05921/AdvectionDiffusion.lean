module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Rout, "Fast, Convex and
   Conditioned Network for Multi-Fidelity Vectors and Stiff Univariate Differential Equations",
   arXiv:2508.05921 (v1), https://arxiv.org/abs/2508.05921. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_05921.Defs
public import Papers.arxiv_2508_05921.OdeGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Steady 1D Linear Stiff Advection–Diffusion Equation and Multiscale Target

This module formalizes Sections 5.2 and 5.3 of `arXiv:2508.05921v1` (while publicly re-exporting
the Section 5.1 ODE residual and gradient analysis from `Papers.«arxiv-2508.05921».OdeGradient`):

1. **Steady 1D Linear Stiff Advection–Diffusion Equation** (Section 5.2, Eqs. (9)–(11)): defines
   the boundary-value problem $u'(x) = \epsilon u''(x)$ on $[0, 1]$ with $u(0) = 0$ and $u(1) = 1$,
   proves smoothness, existence, and uniqueness on $[0, 1]$ (`isSteadyAdeSolution_iff_eqOn`),
   nonexistence at $\epsilon = 0$, exact 2-node exponential ELM representation, reflection symmetry
   $\epsilon \mapsto -\epsilon$, strict monotonicity for $\epsilon > 0$ and $\epsilon < 0$,
   global convexity for $\epsilon > 0$, distinct left/right limits as $\epsilon \to 0^\pm$, and
   boundary-layer gradient blow-up.
2. **PI-ELM Collocation Matrix Identities & Multiscale Target** (Section 5.3, Eq. (12)): links
   `pielmCompositeLoss` to $\|H \beta - T\|_2^2$ and defines the multiscale oscillatory target
   `multiscaleTargetFun` with arbitrary-order smoothness and uniform bound $|f(x)| \le 11/5$.

## Main declarations

- `Papers.«arxiv-2508.05921».steadyAdeOp`, `Papers.«arxiv-2508.05921».IsSteadyAdeSolution`,
  `Papers.«arxiv-2508.05921».steadyAdeExact`,
  `Papers.«arxiv-2508.05921».isSteadyAdeSolution_iff_eqOn`,
  `Papers.«arxiv-2508.05921».not_exists_isSteadyAdeSolution_zero`,
  `Papers.«arxiv-2508.05921».elmEval_steadyAdeTwoNode_eq_exact`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_steadyAdeTwoNode_eq_zero`,
  `Papers.«arxiv-2508.05921».steadyAdeExact_neg`,
  `Papers.«arxiv-2508.05921».tendsto_steadyAdeExact_nhdsGT_zero`,
  `Papers.«arxiv-2508.05921».tendsto_steadyAdeExact_nhdsLT_zero`,
  `Papers.«arxiv-2508.05921».not_tendsto_steadyAdeExact_nhds_zero`,
  `Papers.«arxiv-2508.05921».strictMono_steadyAdeExact`,
  `Papers.«arxiv-2508.05921».strictMono_steadyAdeExact_of_neg`,
  `Papers.«arxiv-2508.05921».convexOn_steadyAdeExact_of_pos`,
  `Papers.«arxiv-2508.05921».tendsto_deriv_steadyAdeExact_one_atTop`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_linearOdeResidual_eq_norm_sq`,
  `Papers.«arxiv-2508.05921».pielmCompositeLoss_steadyAdeOp_eq_norm_sq`,
  `Papers.«arxiv-2508.05921».multiscaleTargetFun`,
  `Papers.«arxiv-2508.05921».contDiff_multiscaleTargetFun`,
  `Papers.«arxiv-2508.05921».abs_multiscaleTargetFun_le`.

## Source correspondence

- `arXiv:2508.05921v1`, Section 5.2 (`\label{steadyAdvectionDiffusion}`, Eqs. (9)–(11)) and
  Section 5.3 (`\label{stiff Data}`, Eq. (12)).

## Formalization Notes

- None in this module; see `Papers.«arxiv-2508.05921».OdeGradient` and
  `Papers/arxiv-2508.05921/README.md` for source-level notes on `arXiv:2508.05921v1`.
-/

public section

namespace Papers.arxiv_2508_05921

open Filter Matrix Topology

/-! ### Steady 1D Linear Stiff Advection–Diffusion Equation -/

/-- Differential operator $\mathcal{A}_\epsilon[u](x) = u'(x) - \epsilon u''(x)$ of the steady 1D
linear advection–diffusion equation with constant diffusivity $\epsilon \in \mathbb{R}$. -/
noncomputable def steadyAdeOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - ε * iteratedDeriv 2 u x

lemma steadyAdeOp_def (ε : ℝ) (u : ℝ → ℝ) :
    steadyAdeOp ε u = fun x ↦ deriv u x - ε * iteratedDeriv 2 u x := by rfl

@[simp, grind =]
lemma steadyAdeOp_apply (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    steadyAdeOp ε u x = deriv u x - ε * iteratedDeriv 2 u x := by rfl

/-- Classical $C^2([0, 1])$ boundary-value problem predicate for the steady 1D advection–diffusion
equation $u'(x) = \epsilon u''(x)$ on $[0, 1]$ with Dirichlet boundary values $u(0) = 0$ and
$u(1) = 1$. -/
def IsSteadyAdeSolution (ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc 0 1,
      derivWithin u (Set.Icc 0 1) x = ε * iteratedDerivWithin 2 u (Set.Icc 0 1) x) ∧
    u 0 = 0 ∧ u 1 = 1

lemma isSteadyAdeSolution_def (ε : ℝ) (u : ℝ → ℝ) :
    IsSteadyAdeSolution ε u =
      (ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1,
          derivWithin u (Set.Icc 0 1) x = ε * iteratedDerivWithin 2 u (Set.Icc 0 1) x) ∧
        u 0 = 0 ∧ u 1 = 1) := by rfl

@[simp, grind =]
lemma isSteadyAdeSolution_iff (ε : ℝ) (u : ℝ → ℝ) :
    IsSteadyAdeSolution ε u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc 0 1,
          derivWithin u (Set.Icc 0 1) x = ε * iteratedDerivWithin 2 u (Set.Icc 0 1) x) ∧
        u 0 = 0 ∧ u 1 = 1 := Iff.rfl

/-- Exact closed-form solution $u_\epsilon(x) = \frac{e^{x/\epsilon} - 1}{e^{1/\epsilon} - 1}$ of
the steady 1D advection–diffusion boundary-value problem on $[0, 1]$ for $\epsilon \neq 0$. -/
noncomputable def steadyAdeExact (ε x : ℝ) : ℝ :=
  (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1)

lemma steadyAdeExact_def (ε : ℝ) :
    steadyAdeExact ε = fun x ↦ (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := by rfl

@[simp, grind =]
lemma steadyAdeExact_apply (ε x : ℝ) :
    steadyAdeExact ε x = (Real.exp (x / ε) - 1) / (Real.exp (1 / ε) - 1) := by rfl

/-- For nonzero diffusivity $\epsilon \neq 0$, the denominator $e^{1/\epsilon} - 1$ is nonzero. -/
theorem exp_one_div_sub_one_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    Real.exp (1 / ε) - 1 ≠ 0 := by
  rw [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
  exact one_div_ne_zero hε

/-- Arbitrary-order $C^n$ smoothness of `steadyAdeExact ε` on $\mathbb{R}$. -/
theorem contDiff_steadyAdeExact (ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (steadyAdeExact ε) := by
  rw [steadyAdeExact_def]
  exact ((Real.contDiff_exp.comp (contDiff_id.div_const ε)).sub contDiff_const).div_const _

/-- First derivative of `steadyAdeExact ε`:
$u_\epsilon'(x) = \frac{e^{x/\epsilon}}{\epsilon (e^{1/\epsilon} - 1)}$. -/
theorem deriv_steadyAdeExact (ε x : ℝ) :
    deriv (steadyAdeExact ε) x = Real.exp (x / ε) / (ε * (Real.exp (1 / ε) - 1)) := by
  have hd : HasDerivAt (steadyAdeExact ε)
      ((Real.exp (x / ε) * (1 / ε)) / (Real.exp (1 / ε) - 1)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := by
      simpa using (hasDerivAt_id x).div_const ε
    exact ((hlin.exp).sub_const 1).div_const (Real.exp (1 / ε) - 1)
  rw [hd.deriv, one_div, ← div_eq_mul_inv, div_div]

/-- Second derivative of `steadyAdeExact ε`:
$u_\epsilon''(x) = \frac{e^{x/\epsilon}}{\epsilon^2 (e^{1/\epsilon} - 1)}$. -/
theorem iteratedDeriv_two_steadyAdeExact (ε x : ℝ) :
    iteratedDeriv 2 (steadyAdeExact ε) x =
      Real.exp (x / ε) / (ε ^ 2 * (Real.exp (1 / ε) - 1)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_steadyAdeExact ε)]
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (y / ε) / (ε * (Real.exp (1 / ε) - 1)))
      ((Real.exp (x / ε) * (1 / ε)) / (ε * (Real.exp (1 / ε) - 1))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := by
      simpa using (hasDerivAt_id x).div_const ε
    exact (hlin.exp).div_const (ε * (Real.exp (1 / ε) - 1))
  rw [hd.deriv, one_div, ← div_eq_mul_inv, div_div]
  ring_nf

/-- Left boundary value $u_\epsilon(0) = 0$. -/
theorem steadyAdeExact_zero (ε : ℝ) : steadyAdeExact ε 0 = 0 := by simp

/-- Right boundary value $u_\epsilon(1) = 1$ for $\epsilon \neq 0$. -/
theorem steadyAdeExact_one {ε : ℝ} (hε : ε ≠ 0) : steadyAdeExact ε 1 = 1 := by
  rw [steadyAdeExact_apply]
  exact div_self (exp_one_div_sub_one_ne_zero hε)

/-- Pointwise satisfaction of the steady advection–diffusion equation
$u_\epsilon'(x) - \epsilon u_\epsilon''(x) = 0$ for $\epsilon \neq 0$. -/
theorem steadyAdeOp_steadyAdeExact {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    steadyAdeOp ε (steadyAdeExact ε) x = 0 := by
  rw [steadyAdeOp_apply, deriv_steadyAdeExact, iteratedDeriv_two_steadyAdeExact]
  have hden : Real.exp (1 / ε) - 1 ≠ 0 := exp_one_div_sub_one_ne_zero hε
  field_simp [hε, hden]
  ring

/-- For every $\epsilon \neq 0$, `steadyAdeExact ε` solves the boundary-value problem
`IsSteadyAdeSolution ε`. -/
theorem isSteadyAdeSolution_steadyAdeExact {ε : ℝ} (hε : ε ≠ 0) :
    IsSteadyAdeSolution ε (steadyAdeExact ε) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc : ContDiff ℝ (2 : ℕ) (steadyAdeExact ε) := contDiff_steadyAdeExact ε
  refine ⟨hc.contDiffOn, fun x hx ↦ ?_, steadyAdeExact_zero ε, steadyAdeExact_one hε⟩
  have hd1 : derivWithin (steadyAdeExact ε) (Set.Icc 0 1) x = deriv (steadyAdeExact ε) x :=
    (hc.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
      (hs x hx)
  have hd2 : iteratedDerivWithin 2 (steadyAdeExact ε) (Set.Icc 0 1) x =
      iteratedDeriv 2 (steadyAdeExact ε) x :=
    iteratedDerivWithin_eq_iteratedDeriv hs hc.contDiffAt hx
  rw [hd1, hd2]
  exact sub_eq_zero.mp (steadyAdeOp_steadyAdeExact hε x)

private lemma eq_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc 0 1) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f x = f 0 := by
  set s : Set ℝ := Set.Icc 0 1
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hfderiv : ∀ y ∈ s, fderivWithin ℝ f s y = 0 := fun y hy ↦ by
    simpa using (hf y hy).hasFDerivWithinAt.fderivWithin (hs_uniq y hy)
  exact (convex_Icc 0 1).is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (hf y hy).differentiableWithinAt) hfderiv hx (Set.left_mem_Icc.mpr zero_le_one)

/-- Uniqueness of the steady 1D advection–diffusion BVP on $[0, 1]$ for $\epsilon \neq 0$, proved
by integrating the ODE twice on $[0, 1]$ and applying $u(0) = 0$ and $u(1) = 1$. -/
theorem eq_steadyAdeExact_of_isSteadyAdeSolution {ε : ℝ} (hε : ε ≠ 0) {u : ℝ → ℝ}
    (hu : IsSteadyAdeSolution ε u) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    u x = steadyAdeExact ε x := by
  set s : Set ℝ := Set.Icc 0 1
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hu_c2, hu_ode, hu0, hu1⟩ := hu
  have hv_diff : DifferentiableOn ℝ (derivWithin u s) s := by
    rw [← iteratedDerivWithin_one]
    exact hu_c2.differentiableOn_iteratedDerivWithin (by norm_num) hs_uniq
  let F₁ : ℝ → ℝ := fun y ↦ Real.exp (-y / ε) * derivWithin u s y
  have hF₁_zero : ∀ y ∈ s, HasDerivWithinAt F₁ 0 s y := by
    intro y hy
    have hexp : HasDerivWithinAt (fun z : ℝ ↦ Real.exp (-z / ε))
        (Real.exp (-y / ε) * (-1 / ε)) s y := by
      have hlin : HasDerivWithinAt (fun z : ℝ ↦ -z / ε) (-1 / ε) s y := by
        simpa [neg_div] using ((hasDerivWithinAt_id y s).neg).div_const ε
      exact hlin.exp
    have hode_y : derivWithin (derivWithin u s) s y = derivWithin u s y / ε := by
      have h2 : iteratedDerivWithin 2 u s y = derivWithin (derivWithin u s) s y := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have heq := hu_ode y hy
      rw [h2] at heq
      exact (eq_div_iff hε).mpr (by linarith)
    refine (hexp.mul (hv_diff y hy).hasDerivWithinAt).congr_deriv ?_
    rw [hode_y]; field_simp [hε]; ring
  have hderiv_u : ∀ y ∈ s, derivWithin u s y = derivWithin u s 0 * Real.exp (y / ε) := by
    intro y hy
    have hc := eq_on_Icc_of_hasDerivWithinAt_zero hF₁_zero hy
    dsimp [F₁] at hc
    simp only [neg_zero, zero_div, Real.exp_zero, one_mul] at hc
    have hmul := congrArg (fun t ↦ Real.exp (y / ε) * t) hc
    have hexp_cancel : Real.exp (y / ε) * Real.exp (-y / ε) = 1 := by
      rw [← Real.exp_add, show y / ε + -y / ε = 0 by ring, Real.exp_zero]
    rw [← mul_assoc, hexp_cancel, one_mul, mul_comm] at hmul
    exact hmul
  let F₂ : ℝ → ℝ := fun y ↦ u y - derivWithin u s 0 * ε * Real.exp (y / ε)
  have hu_diff : DifferentiableOn ℝ u s := hu_c2.differentiableOn (by norm_num)
  have hF₂_zero : ∀ y ∈ s, HasDerivWithinAt F₂ 0 s y := by
    intro y hy
    have hexp : HasDerivWithinAt (fun z : ℝ ↦ derivWithin u s 0 * ε * Real.exp (z / ε))
        (derivWithin u s 0 * ε * (Real.exp (y / ε) * (1 / ε))) s y := by
      have hlin : HasDerivWithinAt (fun z : ℝ ↦ z / ε) (1 / ε) s y := by
        simpa using (hasDerivWithinAt_id y s).div_const ε
      exact (hlin.exp).const_mul (derivWithin u s 0 * ε)
    refine ((hu_diff y hy).hasDerivWithinAt.sub hexp).congr_deriv ?_
    rw [hderiv_u y hy]; field_simp [hε]; ring
  have hu_form : ∀ y ∈ s, u y = derivWithin u s 0 * ε * (Real.exp (y / ε) - 1) := by
    intro y hy
    have hc := eq_on_Icc_of_hasDerivWithinAt_zero hF₂_zero hy
    dsimp [F₂] at hc
    rw [hu0] at hc
    simp only [zero_div, Real.exp_zero, mul_one, zero_sub] at hc
    linarith
  have hc1 : 1 = derivWithin u s 0 * ε * (Real.exp (1 / ε) - 1) := by
    simpa [hu1] using hu_form 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hconst : derivWithin u s 0 * ε = 1 / (Real.exp (1 / ε) - 1) :=
    (eq_div_iff (exp_one_div_sub_one_ne_zero hε)).mpr hc1.symm
  rw [hu_form x hx, hconst, steadyAdeExact_apply]
  ring

/-- Complete existence-and-uniqueness characterization of `IsSteadyAdeSolution ε u` on $[0, 1]$
for nonzero diffusivity $\epsilon \neq 0$. -/
theorem isSteadyAdeSolution_iff_eqOn {ε : ℝ} (hε : ε ≠ 0) (u : ℝ → ℝ) :
    IsSteadyAdeSolution ε u ↔ Set.EqOn u (steadyAdeExact ε) (Set.Icc 0 1) := by
  refine ⟨fun hu _ hx ↦ eq_steadyAdeExact_of_isSteadyAdeSolution hε hu hx, fun heq ↦ ?_⟩
  obtain ⟨hc2, hode, h0, h1⟩ := isSteadyAdeSolution_steadyAdeExact hε
  refine ⟨hc2.congr heq, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [derivWithin_congr heq (heq hx), iteratedDerivWithin_congr heq hx]
    exact hode x hx
  · rw [heq (Set.left_mem_Icc.mpr zero_le_one), h0]
  · rw [heq (Set.right_mem_Icc.mpr zero_le_one), h1]

/-- Singular breakdown at zero diffusivity ($\epsilon = 0$): no solution exists because $u' = 0$ on
$[0, 1]$ forces $u$ to be constant, contradicting $u(0) = 0$ and $u(1) = 1$. -/
theorem not_exists_isSteadyAdeSolution_zero : ¬ ∃ u, IsSteadyAdeSolution 0 u := by
  rintro ⟨u, hu_c2, hu_ode, hu0, hu1⟩
  have hu_diff : DifferentiableOn ℝ u (Set.Icc 0 1) := hu_c2.differentiableOn (by norm_num)
  have hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u 0 (Set.Icc 0 1) x := fun x hx ↦ by
    have hd := (hu_diff x hx).hasDerivWithinAt
    have h0 : derivWithin u (Set.Icc 0 1) x = 0 := by simpa using hu_ode x hx
    rwa [h0] at hd
  have h10 : u 1 = u 0 :=
    eq_on_Icc_of_hasDerivWithinAt_zero hzero (Set.right_mem_Icc.mpr zero_le_one)
  rw [hu0, hu1] at h10
  exact one_ne_zero h10

/-! ### Exact 2-Node Single-Layer Exponential ELM Representation -/

/-- Input affine layer with two hidden nodes $(x \mapsto x/\epsilon,\; x \mapsto 0)$ representing
the steady 1D advection–diffusion solution under exponential activation. -/
noncomputable def steadyAdeTwoNodeLayer (ε : ℝ) : NeuralNetwork.AffineLayer 1 2 where
  weight := Matrix.of ![![1 / ε], ![0]]
  bias := ![0, 0]

lemma steadyAdeTwoNodeLayer_def (ε : ℝ) :
    steadyAdeTwoNodeLayer ε = { weight := Matrix.of ![![1 / ε], ![0]], bias := ![0, 0] } := by rfl

@[simp, grind =]
lemma steadyAdeTwoNodeLayer_weight (ε : ℝ) :
    (steadyAdeTwoNodeLayer ε).weight = Matrix.of ![![1 / ε], ![0]] := by rfl

@[simp, grind =]
lemma steadyAdeTwoNodeLayer_bias (ε : ℝ) :
    (steadyAdeTwoNodeLayer ε).bias = ![0, 0] := by rfl

/-- Output weights $(1/(e^{1/\epsilon} - 1),\; -1/(e^{1/\epsilon} - 1))$ of the 2-node exponential
ELM representation of `steadyAdeExact ε`. -/
noncomputable def steadyAdeTwoNodeWeights (ε : ℝ) : Fin 2 → ℝ :=
  ![1 / (Real.exp (1 / ε) - 1), -1 / (Real.exp (1 / ε) - 1)]

lemma steadyAdeTwoNodeWeights_def (ε : ℝ) :
    steadyAdeTwoNodeWeights ε =
      ![1 / (Real.exp (1 / ε) - 1), -1 / (Real.exp (1 / ε) - 1)] := by rfl

@[simp, grind =]
lemma steadyAdeTwoNodeWeights_zero (ε : ℝ) :
    steadyAdeTwoNodeWeights ε 0 = 1 / (Real.exp (1 / ε) - 1) := by rfl

@[simp, grind =]
lemma steadyAdeTwoNodeWeights_one (ε : ℝ) :
    steadyAdeTwoNodeWeights ε 1 = -1 / (Real.exp (1 / ε) - 1) := by rfl

/-- Exact 2-node exponential ELM representation: `elmEval Real.exp` with `steadyAdeTwoNodeLayer ε`
and `steadyAdeTwoNodeWeights ε` reproduces `steadyAdeExact ε` identically at every $x \in
\mathbb{R}$. -/
theorem elmEval_steadyAdeTwoNode_eq_exact (ε x : ℝ) :
    elmEval Real.exp (steadyAdeTwoNodeLayer ε) (steadyAdeTwoNodeWeights ε) ![x] =
      steadyAdeExact ε x := by
  rw [elmEval_eq_sum, Fin.sum_univ_two]
  simp only [elmBasis_apply, steadyAdeTwoNodeLayer, steadyAdeTwoNodeWeights, steadyAdeExact_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, zero_mul, Real.exp_zero]
  rw [show (1 / ε) * x = x / ε by ring]
  ring

/-- For any $\epsilon \neq 0$ and any finite collocation set `pts_f`, the 2-node exponential ELM
achieves exact zero `pielmCompositeLoss` for the steady advection–diffusion BVP. -/
theorem pielmCompositeLoss_steadyAdeTwoNode_eq_zero {ι_f : Type*} [Fintype ι_f] {ε : ℝ}
    (hε : ε ≠ 0) (pts_f : ι_f → ℝ) :
    pielmCompositeLoss (fun k z ↦ elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![z])
      (steadyAdeOp ε) ![0, 1] ![0, 1] pts_f (steadyAdeTwoNodeWeights ε) = 0 := by
  have hsum_eq : (fun z : ℝ ↦
      ∑ k : Fin 2, elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![z] *
        steadyAdeTwoNodeWeights ε k) = steadyAdeExact ε := funext fun z ↦ by
    rw [← elmEval_eq_sum]
    exact elmEval_steadyAdeTwoNode_eq_exact ε z
  rw [pielmCompositeLoss_def, pielmDataLoss_def, pielmPhysicsLoss_def]
  have hdata : (∑ i : Fin 2,
      ((∑ k : Fin 2, elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![![0, 1] i] *
        steadyAdeTwoNodeWeights ε k) - ![0, 1] i) ^ 2) = 0 := by
    rw [Fin.sum_univ_two]
    have h0 := congrFun hsum_eq 0
    have h1 := congrFun hsum_eq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
    rw [h0, h1, steadyAdeExact_zero, steadyAdeExact_one hε]
    norm_num
  have hphys : (∑ j : ι_f,
      (steadyAdeOp ε (fun z ↦
        ∑ k : Fin 2, elmBasis Real.exp (steadyAdeTwoNodeLayer ε) k ![z] *
          steadyAdeTwoNodeWeights ε k) (pts_f j)) ^ 2) = 0 := by
    rw [hsum_eq]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [steadyAdeOp_steadyAdeExact hε]
    norm_num
  linarith

/-! ### Symmetry, Singular Limits, Monotonicity, Convexity, and Gradient Blow-Up -/

/-- Sign-reversal / spatial-reflection symmetry of the exact solution:
$u_{-\epsilon}(x) = 1 - u_\epsilon(1 - x)$ for $\epsilon \neq 0$. -/
theorem steadyAdeExact_neg {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    steadyAdeExact (-ε) x = 1 - steadyAdeExact ε (1 - x) := by
  have hden_pos : Real.exp (1 / ε) - 1 ≠ 0 := exp_one_div_sub_one_ne_zero hε
  have hden_rev : 1 - Real.exp (1 / ε) ≠ 0 := fun h0 ↦ hden_pos (by linarith)
  have hden_neg : (Real.exp (1 / ε))⁻¹ - 1 ≠ 0 := by
    have h := exp_one_div_sub_one_ne_zero (neg_ne_zero.mpr hε)
    rwa [div_neg, Real.exp_neg] at h
  have hex : Real.exp (x / -ε) = (Real.exp (x / ε))⁻¹ := by rw [div_neg, Real.exp_neg]
  have he1 : Real.exp (1 / -ε) = (Real.exp (1 / ε))⁻¹ := by rw [div_neg, Real.exp_neg]
  have he1x : Real.exp ((1 - x) / ε) = Real.exp (1 / ε) / Real.exp (x / ε) := by
    rw [sub_div, Real.exp_sub]
  have hex_ne : Real.exp (x / ε) ≠ 0 := (Real.exp_pos _).ne'
  have he1_ne : Real.exp (1 / ε) ≠ 0 := (Real.exp_pos _).ne'
  rw [steadyAdeExact_apply, steadyAdeExact_apply, hex, he1, he1x]
  field_simp [hden_pos, hden_rev, hden_neg, hex_ne, he1_ne]
  ring

/-- Right-hand singular limit as diffusivity $\epsilon \to 0^+$: for every $x < 1$,
$u_\epsilon(x) \to 0$. -/
theorem tendsto_steadyAdeExact_nhdsGT_zero {x : ℝ} (hx1 : x < 1) :
    Tendsto (fun ε ↦ steadyAdeExact ε x) (𝓝[>] 0) (𝓝 0) := by
  have hrewrite : (fun ε ↦ steadyAdeExact ε x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ (Real.exp ((x - 1) / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hex1 : Real.exp ((x - 1) / ε) = Real.exp (x / ε) / Real.exp (1 / ε) := by
      rw [sub_div, Real.exp_sub]
    have hex0 : Real.exp (-1 / ε) = 1 / Real.exp (1 / ε) := by
      rw [neg_div, Real.exp_neg, inv_eq_one_div]
    have he1_ne : Real.exp (1 / ε) ≠ 0 := (Real.exp_pos _).ne'
    have hden1 : Real.exp (1 / ε) - 1 ≠ 0 := exp_one_div_sub_one_ne_zero hε.ne'
    have hden2 : 1 - 1 / Real.exp (1 / ε) ≠ 0 := fun h0 ↦ by
      apply hden1; field_simp [he1_ne] at h0; linarith
    change steadyAdeExact ε x =
      (Real.exp ((x - 1) / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε))
    rw [steadyAdeExact_apply, hex1, hex0]
    field_simp [he1_ne, hden1, hden2]
  refine Tendsto.congr' hrewrite.symm ?_
  have hlim_x : Tendsto (fun ε : ℝ ↦ Real.exp ((x - 1) / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hmul := Filter.Tendsto.const_mul_atTop (sub_pos.mpr hx1) tendsto_inv_nhdsGT_zero
    have hbot : Tendsto (fun ε : ℝ ↦ (x - 1) / ε) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp hmul).congr fun ε ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv]; ring
    exact Real.tendsto_exp_atBot.comp hbot
  have hlim_1 : Tendsto (fun ε : ℝ ↦ Real.exp (-1 / ε)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).congr fun ε ↦ by
        simp only [Function.comp_apply, neg_div, one_div]
  have hquot : Tendsto
      (fun ε : ℝ ↦ (Real.exp ((x - 1) / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε)))
      (𝓝[>] 0) (𝓝 ((0 - 0) / (1 - 0))) :=
    (hlim_x.sub hlim_1).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_1) (by norm_num)
  simpa using hquot

/-- Left-hand singular limit as diffusivity $\epsilon \to 0^-$: for every $x > 0$,
$u_\epsilon(x) \to 1$. -/
theorem tendsto_steadyAdeExact_nhdsLT_zero {x : ℝ} (hx0 : 0 < x) :
    Tendsto (fun ε ↦ steadyAdeExact ε x) (𝓝[<] 0) (𝓝 1) := by
  have hneg_nhds : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    have hc0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hc0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
    exact neg_pos.mpr hε
  have hsub : Tendsto (fun ε : ℝ ↦ 1 - steadyAdeExact (-ε) (1 - x)) (𝓝[<] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_steadyAdeExact_nhdsGT_zero (sub_lt_self 1 hx0)).comp hneg_nhds)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
  simpa using (steadyAdeExact_neg (neg_ne_zero.mpr hε.ne) x).symm

/-- Nonexistence of a two-sided limit at $\epsilon = 0$: for every $x \in (0, 1)$, left and right
limits around zero diffusivity disagree ($1 \neq 0$). -/
theorem not_tendsto_steadyAdeExact_nhds_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ¬ ∃ L : ℝ, Tendsto (fun ε ↦ steadyAdeExact ε x) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hL0 := tendsto_nhds_unique
    (hL.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
    (tendsto_steadyAdeExact_nhdsGT_zero hx1)
  have hL1 := tendsto_nhds_unique
    (hL.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h))
    (tendsto_steadyAdeExact_nhdsLT_zero hx0)
  linarith

/-- Strict monotonicity of `steadyAdeExact ε` for positive diffusivity $\epsilon > 0$. -/
theorem strictMono_steadyAdeExact {ε : ℝ} (hε : 0 < ε) :
    StrictMono (steadyAdeExact ε) := by
  intro x y hxy
  rw [steadyAdeExact_apply, steadyAdeExact_apply]
  have hden : 0 < Real.exp (1 / ε) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε))
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hxy hε)) 1) hden

/-- Strict monotonicity of `steadyAdeExact ε` for negative diffusivity $\epsilon < 0$, proved via
the reflection symmetry `steadyAdeExact_neg`. -/
theorem strictMono_steadyAdeExact_of_neg {ε : ℝ} (hε : ε < 0) :
    StrictMono (steadyAdeExact ε) := by
  intro x y hxy
  have hne : -ε ≠ 0 := neg_ne_zero.mpr hε.ne
  rw [← neg_neg ε, steadyAdeExact_neg hne x, steadyAdeExact_neg hne y]
  exact sub_lt_sub_left (strictMono_steadyAdeExact (neg_pos.mpr hε) (sub_lt_sub_left hxy 1)) 1

/-- Global convexity of `steadyAdeExact ε` on $\mathbb{R}$ for positive diffusivity $\epsilon > 0$,
proved from nonnegativity of its second derivative $u_\epsilon'' \ge 0$. -/
theorem convexOn_steadyAdeExact_of_pos {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (steadyAdeExact ε) := by
  have hc2 : ContDiff ℝ (2 : ℕ) (steadyAdeExact ε) := contDiff_steadyAdeExact ε
  have hf' : DifferentiableOn ℝ (steadyAdeExact ε) Set.univ :=
    (hc2.differentiable (by norm_num)).differentiableOn
  have hf'' : DifferentiableOn ℝ (deriv (steadyAdeExact ε)) Set.univ := by
    rw [funext (deriv_steadyAdeExact ε)]
    exact (((differentiable_id.div_const ε).exp).div_const _).differentiableOn
  refine convexOn_of_deriv2_nonneg' convex_univ hf' hf'' fun x _ ↦ ?_
  have h2 : (deriv^[2] (steadyAdeExact ε)) x = iteratedDeriv 2 (steadyAdeExact ε) x := by
    rw [Function.iterate_succ_apply', Function.iterate_one, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_two_steadyAdeExact]
  have hden : 0 < Real.exp (1 / ε) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε))
  exact div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg ε) hden.le)

/-- On $[0, 1]$ for $\epsilon > 0$, the steepest spatial gradient of `steadyAdeExact ε` occurs at
the right boundary layer $x = 1$. -/
theorem deriv_steadyAdeExact_le_one_on_Icc {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    deriv (steadyAdeExact ε) x ≤ deriv (steadyAdeExact ε) 1 := by
  rw [deriv_steadyAdeExact, deriv_steadyAdeExact]
  have hden : 0 ≤ ε * (Real.exp (1 / ε) - 1) :=
    mul_nonneg hε.le (sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε))).le
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx.2 hε.le)) hden

/-- Boundary-layer slope lower bound: for $\epsilon > 0$, $u_\epsilon'(1) > 1 / \epsilon$. -/
theorem one_div_lt_deriv_steadyAdeExact_one {ε : ℝ} (hε : 0 < ε) :
    1 / ε < deriv (steadyAdeExact ε) 1 := by
  rw [deriv_steadyAdeExact]
  have hden_pos : 0 < Real.exp (1 / ε) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hε))
  have hratio : 1 < Real.exp (1 / ε) / (Real.exp (1 / ε) - 1) :=
    (one_lt_div hden_pos).mpr (by linarith)
  have hmul := mul_lt_mul_of_pos_left hratio (one_div_pos.mpr hε)
  have hrw : (1 / ε) * (Real.exp (1 / ε) / (Real.exp (1 / ε) - 1)) =
      Real.exp (1 / ε) / (ε * (Real.exp (1 / ε) - 1)) := by
    rw [one_div_mul_eq_div, div_div, mul_comm]
  linarith

/-- Monotonicity of boundary-layer sharpening: as positive diffusivity $\epsilon > 0$ decreases,
the steepest gradient $u_\epsilon'(1)$ strictly increases. -/
theorem strictAntiOn_deriv_steadyAdeExact_one :
    StrictAntiOn (fun ε : ℝ ↦ deriv (steadyAdeExact ε) 1) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.exp t / (Real.exp t - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuous_id.mul Real.continuous_exp).continuousOn.div
      (Real.continuous_exp.sub continuous_const).continuousOn
      fun t (ht : 0 < t) ↦ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have hg_deriv : ∀ t ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv g t := fun t ht ↦ by
    have ht0 : 0 < t := interior_subset ht
    have hden_ne : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)).ne'
    have hdiv : HasDerivAt g
        (((1 * Real.exp t + t * Real.exp t) * (Real.exp t - 1) -
          (t * Real.exp t) * Real.exp t) / (Real.exp t - 1) ^ 2) t :=
      ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t)).div
        ((Real.hasDerivAt_exp t).sub_const 1) hden_ne
    have hsimp : ((1 * Real.exp t + t * Real.exp t) * (Real.exp t - 1) -
        (t * Real.exp t) * Real.exp t) / (Real.exp t - 1) ^ 2 =
        Real.exp t * (Real.exp t - 1 - t) / (Real.exp t - 1) ^ 2 := by ring
    rw [hdiv.deriv, hsimp]
    exact div_pos (mul_pos (Real.exp_pos t) (by linarith [Real.add_one_lt_exp ht0.ne']))
      (sq_pos_of_ne_zero hden_ne)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont hg_deriv
  have hcomp : StrictAntiOn (fun ε : ℝ ↦ g (1 / ε)) (Set.Ioi 0) :=
    hg_mono.comp_strictAntiOn (fun _ hε₁ _ hε₂ hlt ↦ one_div_lt_one_div_of_lt hε₁ hlt)
      fun _ (hε : 0 < _) ↦ one_div_pos.mpr hε
  refine hcomp.congr fun ε _ ↦ ?_
  rw [deriv_steadyAdeExact]; dsimp [g]; rw [one_div_mul_eq_div, div_div, mul_comm]

/-- Boundary-layer gradient sharpening: as diffusivity $\epsilon \to 0^+$, the boundary slope
$u_\epsilon'(1)$ diverges to $+\infty$. -/
theorem tendsto_deriv_steadyAdeExact_one_atTop :
    Tendsto (fun ε ↦ deriv (steadyAdeExact ε) 1) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (one_div_lt_deriv_steadyAdeExact_one hε).le

/-! ### PI-ELM Collocation Matrix Identities for Linear ODEs and Steady ADE -/

/-- General PI-ELM collocation identity for $n$-th order linear ODEs: on any family of $C^n$ basis
functions $\psi_k$, `pielmCompositeLoss` equals the squared Euclidean norm $\|H \beta - T\|_2^2$. -/
theorem pielmCompositeLoss_linearOdeResidual_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n M : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {ψ : Fin M → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ (n : ℕ) (ψ k))
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin M → ℝ) :
    pielmCompositeLoss ψ (linearOdeResidual a rhs) obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix ψ (linearOdeOp a) obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Pi.sub_apply]
  rw [Fintype.sum_sum_type, pielmCompositeLoss_def, pielmDataLoss_def, pielmPhysicsLoss_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearOdeResidual_apply, linearOdeOp_sum_mul a hψ β (pts_f j)]
    simp [Matrix.mulVec, dotProduct]

/-- PI-ELM collocation matrix identity for a 1D standard ELM with $C^n$ activation $\phi$. -/
theorem pielmCompositeLoss_elmBasis_linearOdeResidual_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin M → ℝ) :
    pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeResidual a rhs)
        obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix (fun k x ↦ elmBasis φ layer k ![x]) (linearOdeOp a) obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 := by
  have hvec : ContDiff ℝ (n : ℕ) (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) :=
    contDiff_pi.mpr fun r ↦ by fin_cases r; exact contDiff_fun_id
  exact pielmCompositeLoss_linearOdeResidual_eq_norm_sq a rhs
    (fun k ↦ (contDiff_elmBasis hφ layer k).comp hvec) obs_x obs_u pts_f β

/-- PI-ELM collocation matrix identity for a Shifted Gaussian Encoded ELM with $C^n$ activation
$\phi$. -/
theorem pielmCompositeLoss_shiftedGaussianElmBasis_linearOdeResidual_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {n L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin (L + 1) → ℝ) :
    pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (linearOdeResidual a rhs)
        obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix (shiftedGaussianElmBasis φ w b d) (linearOdeOp a) obs_x pts_f *ᵥ β -
          pielmTarget obs_u (fun j ↦ rhs (pts_f j)))‖ ^ 2 :=
  pielmCompositeLoss_linearOdeResidual_eq_norm_sq a rhs
    (contDiff_shiftedGaussianElmBasis hφ w b d) obs_x obs_u pts_f β

/-- Realization of `steadyAdeOp ε` as the second-order `linearOdeOp` with coefficients
$(0, 1, -\epsilon)$. -/
theorem steadyAdeOp_eq_linearOdeOp (ε : ℝ) :
    steadyAdeOp ε = linearOdeOp ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] := by
  ext u x
  rw [steadyAdeOp_apply, linearOdeOp_apply, Fin.sum_univ_three]
  simp
  ring

/-- Homogeneous residual realization of `steadyAdeOp ε` as
`linearOdeResidual ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0`. -/
theorem steadyAdeOp_eq_linearOdeResidual (ε : ℝ) :
    steadyAdeOp ε = linearOdeResidual ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 := by
  rw [steadyAdeOp_eq_linearOdeOp]
  ext u x
  simp

/-- Linearity of `steadyAdeOp ε` over finite linear combinations of $C^2$ basis functions. -/
theorem steadyAdeOp_sum_mul {M : ℕ} (ε : ℝ) {ψ : Fin M → ℝ → ℝ}
    (hψ : ∀ k, ContDiff ℝ (2 : ℕ) (ψ k)) (β : Fin M → ℝ) (x : ℝ) :
    steadyAdeOp ε (fun y ↦ ∑ k : Fin M, ψ k y * β k) x =
      ∑ k : Fin M, steadyAdeOp ε (ψ k) x * β k := by
  rw [steadyAdeOp_eq_linearOdeOp]
  exact linearOdeOp_sum_mul ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] hψ β x

/-- General PI-ELM collocation matrix identity for `steadyAdeOp ε` on any $C^2$ basis family. -/
theorem pielmCompositeLoss_steadyAdeOp_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {M : ℕ} (ε : ℝ) {ψ : Fin M → ℝ → ℝ}
    (hψ : ∀ k, ContDiff ℝ (2 : ℕ) (ψ k))
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin M → ℝ) :
    pielmCompositeLoss ψ (steadyAdeOp ε) obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix ψ (steadyAdeOp ε) obs_x pts_f *ᵥ β -
          pielmTarget obs_u 0)‖ ^ 2 := by
  nth_rw 1 [steadyAdeOp_eq_linearOdeResidual ε]
  nth_rw 1 [steadyAdeOp_eq_linearOdeOp ε]
  exact pielmCompositeLoss_linearOdeResidual_eq_norm_sq
    ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 hψ obs_x obs_u pts_f β

/-- Steady ADE PI-ELM collocation matrix identity for a 1D standard ELM with $C^2$ activation. -/
theorem pielmCompositeLoss_elmBasis_steadyAdeOp_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {M : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (layer : NeuralNetwork.AffineLayer 1 M) (ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin M → ℝ) :
    pielmCompositeLoss (fun k x ↦ elmBasis φ layer k ![x]) (steadyAdeOp ε)
        obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix (fun k x ↦ elmBasis φ layer k ![x]) (steadyAdeOp ε) obs_x pts_f *ᵥ β -
          pielmTarget obs_u 0)‖ ^ 2 := by
  nth_rw 1 [steadyAdeOp_eq_linearOdeResidual ε]
  nth_rw 1 [steadyAdeOp_eq_linearOdeOp ε]
  exact pielmCompositeLoss_elmBasis_linearOdeResidual_eq_norm_sq hφ layer
    ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 obs_x obs_u pts_f β

/-- Steady ADE PI-ELM collocation matrix identity for a Shifted Gaussian Encoded ELM with $C^2$
activation. -/
theorem pielmCompositeLoss_shiftedGaussianElmBasis_steadyAdeOp_eq_norm_sq {ι_u ι_f : Type*}
    [Fintype ι_u] [Fintype ι_f] {L : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ) φ)
    (w b : Fin (L + 1) → ℝ) (d ε : ℝ)
    (obs_x : ι_u → ℝ) (obs_u : ι_u → ℝ) (pts_f : ι_f → ℝ) (β : Fin (L + 1) → ℝ) :
    pielmCompositeLoss (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε)
        obs_x obs_u pts_f β =
      ‖WithLp.toLp 2
        (pielmMatrix (shiftedGaussianElmBasis φ w b d) (steadyAdeOp ε) obs_x pts_f *ᵥ β -
          pielmTarget obs_u 0)‖ ^ 2 := by
  nth_rw 1 [steadyAdeOp_eq_linearOdeResidual ε]
  nth_rw 1 [steadyAdeOp_eq_linearOdeOp ε]
  exact pielmCompositeLoss_shiftedGaussianElmBasis_linearOdeResidual_eq_norm_sq hφ w b d
    ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -ε] 0 obs_x obs_u pts_f β

/-! ### Multi-Scale Oscillatory Target Function (Section 5.3, Eq. (12)) -/

/-- Multi-scale oscillatory target function
$f(x) = \sin(10x) + 0.2 \cos(20x + 50x^2) + e^{-100x^2} \sin(200x)$ (Section 5.3, Eq. (12)). -/
noncomputable def multiscaleTargetFun (x : ℝ) : ℝ :=
  Real.sin (10 * x) + (1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2) +
    Real.exp (-100 * x ^ 2) * Real.sin (200 * x)

lemma multiscaleTargetFun_def :
    multiscaleTargetFun = fun x ↦
      Real.sin (10 * x) + (1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2) +
        Real.exp (-100 * x ^ 2) * Real.sin (200 * x) := by rfl

@[simp, grind =]
lemma multiscaleTargetFun_apply (x : ℝ) :
    multiscaleTargetFun x =
      Real.sin (10 * x) + (1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2) +
        Real.exp (-100 * x ^ 2) * Real.sin (200 * x) := by rfl

/-- Arbitrary-order $C^k$ smoothness of `multiscaleTargetFun`. -/
theorem contDiff_multiscaleTargetFun {k : WithTop ℕ∞} :
    ContDiff ℝ k multiscaleTargetFun := by
  rw [multiscaleTargetFun_def]
  have h1 : ContDiff ℝ k (fun x : ℝ ↦ Real.sin (10 * x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ k (fun x : ℝ ↦ (1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2)) :=
    contDiff_const.mul
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add
        (contDiff_const.mul (contDiff_id.pow 2))))
  have h3 : ContDiff ℝ k (fun x : ℝ ↦ Real.exp (-100 * x ^ 2) * Real.sin (200 * x)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact (h1.add h2).add h3

/-- Uniform bound $|f(x)| \le 11 / 5$ for the Section 5.3 multi-scale oscillatory target. -/
theorem abs_multiscaleTargetFun_le (x : ℝ) : |multiscaleTargetFun x| ≤ 11 / 5 := by
  rw [multiscaleTargetFun_apply]
  have h1 : |Real.sin (10 * x)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |(1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2)| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc (1 / 5 : ℝ) * |Real.cos (20 * x + 50 * x ^ 2)|
      _ ≤ (1 / 5 : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
      _ = 1 / 5 := mul_one _
  have hexp : Real.exp (-100 * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg x))
  have h3 : |Real.exp (-100 * x ^ 2) * Real.sin (200 * x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-100 * x ^ 2) * |Real.sin (200 * x)|
      _ ≤ 1 * 1 := mul_le_mul hexp (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith [abs_add_le (Real.sin (10 * x) + (1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2))
      (Real.exp (-100 * x ^ 2) * Real.sin (200 * x)),
    abs_add_le (Real.sin (10 * x)) ((1 / 5 : ℝ) * Real.cos (20 * x + 50 * x ^ 2))]

end Papers.arxiv_2508_05921

end
