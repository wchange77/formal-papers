module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Cao, Peiyang Song, Nikolaus
   Vertovec, Weiru Cui, Zhihao Yang, Mingkang Liu, Luxia Lin, Bai Xue, Alessandro Abate,
   "LLM2Cert: LLM Synthesis of Certificates with SMT/Lean Verification", arXiv:2610.30524 (v1),
   https://arxiv.org/abs/2610.30524v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30524.Defs
public import Papers.arxiv_2610_30524.Lyapunov
public import Papers.arxiv_2610_30524.Barrier

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Running Example (`Extend-S011`) and Intended-Domain Certificate Witnesses

Formalizes the Section 3 running example `Extend-S011` (`sys:bb-s011-ext`) from Cao et al.
(`arXiv:2610.30524v1`, Section 3.1–3.4), including its exact Lie derivative identity and all four
proof obligations $O_1$–$O_4$, discharging Problem 4 safety (`cor:barrier_safety`) and Problem 3
forward-invariant set synthesis (`cor:barrier_set_synthesis`), together with concrete
2-dimensional nonlinear and coupled witnesses on `EuclideanSpace ℝ (Fin 2)` for every continuous-
and discrete-time Lyapunov, exponential stability, ROA, and barrier theorem.

## Main declarations

* `extendS011Dynamics`, `extendS011InputSet`, `extendS011Init`, `extendS011Unsafe`,
  `extendS011Policy`, `extendS011Barrier`: Section 3 running example (`Extend-S011`).
* `extendS011_lieDerivative_eq`: exact algebraic decomposition of $L_{f_{\pi^{(1)}}} W^{(1)}(x)$.
* `extendS011_O1_admissible`, `extendS011_O2_initial`, `extendS011_O3_unsafe`,
  `extendS011_O4_lower_bound`, `extendS011_O4_boundary`: verification of obligations $O_1$–$O_4$.
* `extendS011_safe`, `extendS011_set_synthesis`: safety and forward-invariant set synthesis for
  `Extend-S011` via Corollaries 3 and 2.
* `ctCoupled_*` and `dtCoupled_*`: concrete 2-dimensional witnesses instantiating all continuous-
  and discrete-time Lyapunov, exponential stability, ROA, barrier, and safe-set invariance theorems.

## Source correspondence

* Section 3.1–3.4 (`sys:bb-s011-ext`): `extendS011Dynamics`, `extendS011_lieDerivative_eq`,
  `extendS011_O1_admissible`, `extendS011_O2_initial`, `extendS011_O3_unsafe`,
  `extendS011_O4_lower_bound`, `extendS011_safe`, `extendS011_set_synthesis`.
* Theorem 1 (`thm:lyapunov`), Corollary 1 (`cor:roa`), Theorem 2 (`thm:barrier_safety`),
  Corollaries 2–3 (`cor:barrier_set_synthesis`, `cor:barrier_safety`), and Remark 2
  (`rem:unsafe_set_choice`): instantiated on concrete 2-dimensional systems in `EuclideanSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30524

open Filter InnerProductSpace Metric Set

open scoped Topology

section CalculusHelpers

private lemma continuous_toLp2
    {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · simpa using hf₀
  · simpa using hf₁

private lemma continuous_coord2 (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma contDiff_quad2D (c a b : ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ c + a * (x 0) ^ 2 + b * (x 1) ^ 2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact ContDiff.add
    (ContDiff.add contDiff_const (ContDiff.mul contDiff_const (p0.contDiff.pow 2)))
    (ContDiff.mul contDiff_const (p1.contDiff.pow 2))

private lemma hasGradientAt_quad2D (c a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c + a * (y 0) ^ 2 + b * (y 1) ^ 2)
      (WithLp.toLp 2 ![2 * a * x 0, 2 * b * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hsum := ((hasFDerivAt_const c x).add ((p0.hasFDerivAt.pow 2).const_mul a)).add
    ((p1.hasFDerivAt.pow 2).const_mul b)
  refine hsum.congr_fderiv ?_
  ext v
  simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isRadiallyUnbounded_quad2D :
    IsRadiallyUnbounded (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2) := by
  rw [isRadiallyUnbounded_iff]
  intro M
  refine ⟨max M 1, fun x hx ↦ ?_⟩
  rw [← norm_sq_fin2]
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hx1 : 1 ≤ ‖x‖ := hM1.trans hx
  have hxM : M ≤ ‖x‖ := (le_max_left M 1).trans hx
  nlinarith

end CalculusHelpers

section RunningExampleExtendS011

/-- Open-loop continuous-time dynamics $f(x, u)$ for `Extend-S011` (`sys:bb-s011-ext`):
$\dot{x}_1 = x_2 + u_0$,
$\dot{x}_2 = -\frac{3}{10} x_1 - \frac{1}{5}(1 + \cos x_1) x_2 - \frac{1}{10} x_1^3 + u_1$. -/
noncomputable def extendS011Dynamics
    (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    x 1 + u 0,
    -(3 / 10 : ℝ) * x 0 - (1 / 5 : ℝ) * (1 + Real.cos (x 0)) * x 1 -
      (1 / 10 : ℝ) * (x 0) ^ 3 + u 1
  ]

@[simp]
lemma extendS011Dynamics_apply_zero (x u : EuclideanSpace ℝ (Fin 2)) :
    extendS011Dynamics x u 0 = x 1 + u 0 :=
  rfl

@[simp]
lemma extendS011Dynamics_apply_one (x u : EuclideanSpace ℝ (Fin 2)) :
    extendS011Dynamics x u 1 =
      -(3 / 10 : ℝ) * x 0 - (1 / 5 : ℝ) * (1 + Real.cos (x 0)) * x 1 -
        (1 / 10 : ℝ) * (x 0) ^ 3 + u 1 :=
  rfl

/-- Control input constraint set $\mathcal{U} = [-1, 1]^2$ for `Extend-S011`. -/
def extendS011InputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Icc (-1 : ℝ) 1 ∧ u 1 ∈ Icc (-1 : ℝ) 1}

@[simp]
lemma mem_extendS011InputSet {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ extendS011InputSet ↔ u 0 ∈ Icc (-1 : ℝ) 1 ∧ u 1 ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Initial state set $\mathcal{X}_I = \{x \in \mathbb{R}^2 : \|x\|_2 \le 3/5\}$ for
`Extend-S011`. -/
noncomputable def extendS011Init : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 5)

@[simp]
lemma mem_extendS011Init {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ extendS011Init ↔ ‖x‖ ≤ 3 / 5 :=
  mem_closedBall_zero_iff

/-- Unsafe state set $\mathcal{X}_U = \{x \in \mathbb{R}^2 : \|x - (2, 2)^\top\|_2 \le 1\}$ for
`Extend-S011`. -/
noncomputable def extendS011Unsafe : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (WithLp.toLp 2 ![2, 2]) 1

@[simp]
lemma mem_extendS011Unsafe {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ extendS011Unsafe ↔ dist x (WithLp.toLp 2 ![2, 2]) ≤ 1 :=
  mem_closedBall

/-- Synthesized feedback policy $\pi^{(1)}(x) = (-x_1/(1+x_1^2), -x_2/(1+x_2^2))^\top$ for
`Extend-S011`. -/
noncomputable def extendS011Policy
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 / (1 + (x 0) ^ 2), -x 1 / (1 + (x 1) ^ 2)]

@[simp]
lemma extendS011Policy_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    extendS011Policy x 0 = -x 0 / (1 + (x 0) ^ 2) :=
  rfl

@[simp]
lemma extendS011Policy_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    extendS011Policy x 1 = -x 1 / (1 + (x 1) ^ 2) :=
  rfl

/-- Synthesized barrier certificate $W^{(1)}(x) = 1 - x_1^2 - x_2^2$ for `Extend-S011`. -/
def extendS011Barrier (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (x 0) ^ 2 - (x 1) ^ 2

@[simp]
lemma extendS011Barrier_apply (x : EuclideanSpace ℝ (Fin 2)) :
    extendS011Barrier x = 1 - (x 0) ^ 2 - (x 1) ^ 2 :=
  rfl

lemma extendS011_barrier_contDiff : ContDiff ℝ 1 extendS011Barrier := by
  have heq : extendS011Barrier =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (-1 : ℝ) * (x 0) ^ 2 + (-1 : ℝ) * (x 1) ^ 2 := by
    ext x
    rw [extendS011Barrier_apply]
    ring
  rw [heq]
  exact contDiff_quad2D 1 (-1) (-1)

lemma extendS011_barrier_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt extendS011Barrier (WithLp.toLp 2 ![-2 * x 0, -2 * x 1]) x := by
  have heq : extendS011Barrier =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + (-1 : ℝ) * (y 0) ^ 2 + (-1 : ℝ) * (y 1) ^ 2 := by
    ext y
    rw [extendS011Barrier_apply]
    ring
  rw [heq]
  simpa using hasGradientAt_quad2D 1 (-1) (-1) x

lemma extendS011_barrier_gradient_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : extendS011Barrier x = 0) :
    gradient extendS011Barrier x ≠ 0 := by
  rw [(extendS011_barrier_hasGradientAt x).gradient]
  intro hzero
  have h0 : (-2 * x 0 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simpa using this
  have h1 : (-2 * x 1 : ℝ) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simpa using this
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  rw [extendS011Barrier_apply, hx0, hx1] at hx
  norm_num at hx

/-- Exact algebraic decomposition of the closed-loop Lie derivative
$L_{f_{\pi^{(1)}}} W^{(1)}(x)$ in Section 3.3 of `arXiv:2610.30524v1`:
$$L_{f_{\pi^{(1)}}} W^{(1)}(x) = \frac{2x_1^2}{1+x_1^2} + \frac{2x_2^2}{1+x_2^2}
+ \left(-\frac{7}{5} + \frac{x_1^2}{5}\right) x_1 x_2 + \frac{2}{5}(1 + \cos x_1) x_2^2.$$ -/
theorem extendS011_lieDerivative_eq (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivative extendS011Barrier extendS011Dynamics extendS011Policy x =
      2 * (x 0) ^ 2 / (1 + (x 0) ^ 2) + 2 * (x 1) ^ 2 / (1 + (x 1) ^ 2) +
        (-(7 / 5 : ℝ) + (x 0) ^ 2 / 5) * x 0 * x 1 +
        (2 / 5 : ℝ) * (1 + Real.cos (x 0)) * (x 1) ^ 2 := by
  rw [HasGradientAt.lieDerivative_eq _ _ (extendS011_barrier_hasGradientAt x)]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, closedLoop_apply, extendS011Dynamics_apply_zero,
    extendS011Dynamics_apply_one, extendS011Policy_apply_zero, extendS011Policy_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma neg_div_one_add_sq_mem_Icc (t : ℝ) : -t / (1 + t ^ 2) ∈ Icc (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]

/-- Obligation $O_1$ for `Extend-S011`: $\pi^{(1)}(x) \in \mathcal{U} = [-1, 1]^2$ for all
$x \in \mathbb{R}^2$. -/
theorem extendS011_O1_admissible :
    InputAdmissible extendS011InputSet extendS011Policy univ := by
  rw [inputAdmissible_iff]
  intro x _
  rw [mem_extendS011InputSet, extendS011Policy_apply_zero, extendS011Policy_apply_one]
  exact ⟨neg_div_one_add_sq_mem_Icc (x 0), neg_div_one_add_sq_mem_Icc (x 1)⟩

/-- Obligation $O_2$ for `Extend-S011`: $W^{(1)}(x) \ge 0$ for all $x \in \mathcal{X}_I$. -/
theorem extendS011_O2_initial :
    ∀ x ∈ extendS011Init, 0 ≤ extendS011Barrier x := by
  intro x hx
  rw [mem_extendS011Init] at hx
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
    rw [← norm_sq_fin2]
    exact sq_le_sq' (by linarith [norm_nonneg x]) hx
  rw [extendS011Barrier_apply]
  linarith

/-- Obligation $O_3$ for `Extend-S011`: $W^{(1)}(x) < 0$ for all $x \in \mathcal{X}_U$. -/
theorem extendS011_O3_unsafe :
    ∀ x ∈ extendS011Unsafe, extendS011Barrier x < 0 := by
  intro x hx
  rw [mem_extendS011Unsafe, dist_eq_norm] at hx
  have hsq : (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 ≤ 1 := by
    have h1 := norm_sq_fin2 (x - WithLp.toLp 2 ![2, 2])
    have h2 : ‖x - WithLp.toLp 2 ![2, 2]‖ ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - WithLp.toLp 2 ![2, 2])]) hx
    simpa using h1.symm.trans_le h2
  have hx0 : 1 ≤ x 0 := by nlinarith [sq_nonneg (x 1 - 2)]
  have hx1 : 1 ≤ x 1 := by nlinarith [sq_nonneg (x 0 - 2)]
  rw [extendS011Barrier_apply]
  nlinarith

/-- Explicit lower bound $L_{f_{\pi^{(1)}}} W^{(1)}(x) \ge 3/10$ on $\{x : W^{(1)}(x) = 0\}$ from
Section 3.3 of `arXiv:2610.30524v1`. -/
theorem extendS011_O4_lower_bound {x : EuclideanSpace ℝ (Fin 2)}
    (hx : extendS011Barrier x = 0) :
    (3 / 10 : ℝ) ≤ lieDerivative extendS011Barrier extendS011Dynamics extendS011Policy x := by
  rw [extendS011_lieDerivative_eq]
  rw [extendS011Barrier_apply] at hx
  have hunit : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by linarith
  have hx0_le : (x 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (x 1)]
  have hx1_le : (x 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (x 0)]
  have hpos0 : 0 < 1 + (x 0) ^ 2 := by positivity
  have hpos1 : 0 < 1 + (x 1) ^ 2 := by positivity
  have hterm0 : (x 0) ^ 2 ≤ 2 * (x 0) ^ 2 / (1 + (x 0) ^ 2) := by
    rw [le_div_iff₀ hpos0]
    nlinarith [sq_nonneg (x 0)]
  have hterm1 : (x 1) ^ 2 ≤ 2 * (x 1) ^ 2 / (1 + (x 1) ^ 2) := by
    rw [le_div_iff₀ hpos1]
    nlinarith [sq_nonneg (x 1)]
  have hcos : 0 ≤ (2 / 5 : ℝ) * (1 + Real.cos (x 0)) * (x 1) ^ 2 := by
    have h1 : 0 ≤ 1 + Real.cos (x 0) := by linarith [Real.neg_one_le_cos (x 0)]
    positivity
  have hcross : -(7 / 10 : ℝ) ≤ (-(7 / 5 : ℝ) + (x 0) ^ 2 / 5) * x 0 * x 1 := by
    have hcoeff_neg : -(7 / 5 : ℝ) + (x 0) ^ 2 / 5 ≤ 0 := by linarith
    have hprod_le : x 0 * x 1 ≤ 1 / 2 := by nlinarith [sq_nonneg (x 0 - x 1)]
    have hneg_prod_le : -(1 / 2 : ℝ) ≤ x 0 * x 1 := by nlinarith [sq_nonneg (x 0 + x 1)]
    have h1 : (-(7 / 5 : ℝ) + (x 0) ^ 2 / 5) * (1 / 2 : ℝ) ≤
        (-(7 / 5 : ℝ) + (x 0) ^ 2 / 5) * (x 0 * x 1) :=
      mul_le_mul_of_nonpos_left hprod_le hcoeff_neg
    have h2 : -(7 / 10 : ℝ) ≤ (-(7 / 5 : ℝ) + (x 0) ^ 2 / 5) * (1 / 2 : ℝ) := by
      linarith [sq_nonneg (x 0)]
    linarith
  linarith

/-- Obligation $O_4$ for `Extend-S011`: on $\{x : W^{(1)}(x) = 0\}$, $\nabla W^{(1)}(x) \neq 0$
and $L_{f_{\pi^{(1)}}} W^{(1)}(x) > 0$. -/
theorem extendS011_O4_boundary :
    ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), extendS011Barrier x = 0 →
      gradient extendS011Barrier x ≠ 0 ∧
        0 < lieDerivative extendS011Barrier extendS011Dynamics extendS011Policy x := by
  intro x _ hx
  refine ⟨extendS011_barrier_gradient_ne_zero hx, ?_⟩
  linarith [extendS011_O4_lower_bound hx]

/-- End-to-end safety verification for `Extend-S011` (`cor:barrier_safety`). -/
theorem extendS011_safe :
    IsContinuousSafe extendS011Dynamics extendS011Policy univ extendS011Init extendS011Unsafe :=
  continuous_barrier_safety extendS011Dynamics extendS011Policy univ extendS011Init
    extendS011Unsafe extendS011Barrier extendS011_barrier_contDiff extendS011_O3_unsafe
    extendS011_O4_boundary (subset_univ _) extendS011_O2_initial

/-- Forward-invariant set synthesis for `Extend-S011` via $\mathcal{C}_{W^{(1)}}$
(`cor:barrier_set_synthesis`). -/
theorem extendS011_set_synthesis :
    IsContinuousSetSynthesisSolution extendS011Dynamics extendS011Policy univ
      extendS011Unsafe (superlevelSet extendS011Barrier) := by
  refine continuous_barrier_set_synthesis extendS011Dynamics extendS011Policy univ
    extendS011Unsafe extendS011Barrier extendS011_barrier_contDiff extendS011_O3_unsafe
    extendS011_O4_boundary ⟨0, ?_⟩ (subset_univ _)
  rw [mem_superlevelSet, extendS011Barrier_apply]
  norm_num

end RunningExampleExtendS011

section Continuous2DWitnesses

/-- Nonlinear coupled 2-dimensional continuous-time open-loop dynamics:
$\dot{x}_1 = -x_1 + x_2 + u_0$, $\dot{x}_2 = -x_1 - x_2 - x_2^3 + u_1$. -/
def ctCoupledDynamics (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + x 1 + u 0, -x 0 - x 1 - (x 1) ^ 3 + u 1]

@[simp]
lemma ctCoupledDynamics_apply_zero (x u : EuclideanSpace ℝ (Fin 2)) :
    ctCoupledDynamics x u 0 = -x 0 + x 1 + u 0 :=
  rfl

@[simp]
lemma ctCoupledDynamics_apply_one (x u : EuclideanSpace ℝ (Fin 2)) :
    ctCoupledDynamics x u 1 = -x 0 - x 1 - (x 1) ^ 3 + u 1 :=
  rfl

/-- Linear feedback policy $\pi(x) = (-x_1, -x_2)^\top$. -/
def ctCoupledPolicy (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0, -x 1]

@[simp]
lemma ctCoupledPolicy_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ctCoupledPolicy x 0 = -x 0 :=
  rfl

@[simp]
lemma ctCoupledPolicy_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    ctCoupledPolicy x 1 = -x 1 :=
  rfl

/-- Quadratic Lyapunov function $V(x) = x_1^2 + x_2^2 = \|x\|_2^2$ on $\mathbb{R}^2$. -/
def quadLyapunov2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2

@[simp]
lemma quadLyapunov2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadLyapunov2D x = (x 0) ^ 2 + (x 1) ^ 2 :=
  rfl

lemma quadLyapunov2D_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    quadLyapunov2D x = ‖x‖ ^ 2 := by
  rw [quadLyapunov2D_apply, norm_sq_fin2]

lemma quadLyapunov2D_contDiff : ContDiff ℝ 1 quadLyapunov2D := by
  have heq : quadLyapunov2D =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 0 + (1 : ℝ) * (x 0) ^ 2 + (1 : ℝ) * (x 1) ^ 2 := by
    ext x
    rw [quadLyapunov2D_apply]
    ring
  rw [heq]
  exact contDiff_quad2D 0 1 1

lemma quadLyapunov2D_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quadLyapunov2D (WithLp.toLp 2 ![2 * x 0, 2 * x 1]) x := by
  have heq : quadLyapunov2D =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 0 + (1 : ℝ) * (y 0) ^ 2 + (1 : ℝ) * (y 1) ^ 2 := by
    ext y
    rw [quadLyapunov2D_apply]
    ring
  rw [heq]
  simpa using hasGradientAt_quad2D 0 1 1 x

lemma ctCoupled_equilibrium :
    IsContinuousEquilibrium ctCoupledDynamics ctCoupledPolicy 0 := by
  rw [isContinuousEquilibrium_iff, closedLoop_apply]
  ext i
  fin_cases i <;> simp

lemma ctCoupled_continuous :
    Continuous (closedLoop ctCoupledDynamics ctCoupledPolicy) := by
  have heq : closedLoop ctCoupledDynamics ctCoupledPolicy =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![-x 0 + x 1 + -x 0, -x 0 - x 1 - (x 1) ^ 3 + -x 1] := by
    ext x i
    fin_cases i <;> rfl
  rw [heq]
  refine continuous_toLp2 ?_ ?_
  · exact ((continuous_coord2 0).neg.add (continuous_coord2 1)).add (continuous_coord2 0).neg
  · exact ((((continuous_coord2 0).neg.sub (continuous_coord2 1)).sub
      ((continuous_coord2 1).pow 3)).add (continuous_coord2 1).neg)

lemma ctCoupled_lieDerivative_eq (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivative quadLyapunov2D ctCoupledDynamics ctCoupledPolicy x =
      -4 * (x 0) ^ 2 - 4 * (x 1) ^ 2 - 2 * (x 1) ^ 4 := by
  rw [HasGradientAt.lieDerivative_eq _ _ (quadLyapunov2D_hasGradientAt x)]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, closedLoop_apply, ctCoupledDynamics_apply_zero,
    ctCoupledDynamics_apply_one, ctCoupledPolicy_apply_zero, ctCoupledPolicy_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma ctCoupled_lieDerivative_le (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivative quadLyapunov2D ctCoupledDynamics ctCoupledPolicy x ≤
      -4 * quadLyapunov2D x := by
  rw [ctCoupled_lieDerivative_eq, quadLyapunov2D_apply]
  linarith [sq_nonneg ((x 1) ^ 2)]

lemma quadLyapunov2D_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < quadLyapunov2D x := by
  rw [quadLyapunov2D_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.2 hx)

lemma ctCoupled_lieDerivative_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    lieDerivative quadLyapunov2D ctCoupledDynamics ctCoupledPolicy x < 0 := by
  linarith [ctCoupled_lieDerivative_le x, quadLyapunov2D_pos hx]

/-- Joint intended-domain witness for continuous-time Theorem 1(1)–(4) and Corollary 1 on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
theorem ctCoupled_all_lyapunov_certificates :
    IsContinuousLyapunovStableOn ctCoupledDynamics ctCoupledPolicy univ ∧
      IsContinuousAsymptoticallyStableOn ctCoupledDynamics ctCoupledPolicy univ ∧
      IsContinuousGloballyAsymptoticallyStable ctCoupledDynamics ctCoupledPolicy ∧
      IsContinuousLocallyExponentiallyStable ctCoupledDynamics ctCoupledPolicy univ ∧
      IsContinuousGloballyExponentiallyStable ctCoupledDynamics ctCoupledPolicy ∧
      InContinuousROA ctCoupledDynamics ctCoupledPolicy (closedBall 0 1) := by
  have hV0 : quadLyapunov2D 0 = 0 := by simp
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      1 * ‖x‖ ^ 2 ≤ quadLyapunov2D x ∧ quadLyapunov2D x ≤ 1 * ‖x‖ ^ 2 := by
    intro x
    rw [quadLyapunov2D_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hK : IsCompact (sublevelSet quadLyapunov2D 1) :=
    isCompact_sublevelSet_of_isRadiallyUnbounded
      quadLyapunov2D_contDiff.continuous isRadiallyUnbounded_quad2D 1
  have hSub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ sublevelSet quadLyapunov2D 1 := by
    intro x hx
    rw [mem_sublevelSet, quadLyapunov2D_eq_norm_sq]
    rw [mem_closedBall_zero_iff] at hx
    nlinarith [norm_nonneg x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_lyapunov_stable ctCoupledDynamics ctCoupledPolicy univ quadLyapunov2D
      Filter.univ_mem quadLyapunov2D_contDiff hV0 (fun x _ hx ↦ quadLyapunov2D_pos hx)
      (fun x _ ↦ (ctCoupled_lieDerivative_le x).trans (by
        rw [quadLyapunov2D_eq_norm_sq]
        nlinarith [sq_nonneg ‖x‖]))
  · exact continuous_asymptotically_stable ctCoupledDynamics ctCoupledPolicy univ quadLyapunov2D
      ctCoupled_continuous Filter.univ_mem quadLyapunov2D_contDiff hV0
      (fun x _ hx ↦ quadLyapunov2D_pos hx) (fun x _ hx ↦ ctCoupled_lieDerivative_neg hx)
  · exact continuous_globally_asymptotically_stable ctCoupledDynamics ctCoupledPolicy
      quadLyapunov2D ctCoupled_continuous quadLyapunov2D_contDiff hV0
      (fun x hx ↦ quadLyapunov2D_pos hx) isRadiallyUnbounded_quad2D
      (fun x hx ↦ ctCoupled_lieDerivative_neg hx)
  · exact continuous_locally_exponentially_stable ctCoupledDynamics ctCoupledPolicy univ
      quadLyapunov2D zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 4)
      Filter.univ_mem quadLyapunov2D_contDiff (fun x _ ↦ hquad x)
      (fun x _ ↦ ctCoupled_lieDerivative_le x)
  · exact continuous_globally_exponentially_stable ctCoupledDynamics ctCoupledPolicy
      quadLyapunov2D zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 4)
      quadLyapunov2D_contDiff hquad ctCoupled_lieDerivative_le
  · exact (continuous_roa_of_lyapunov_sublevel ctCoupledDynamics ctCoupledPolicy univ
      (closedBall 0 1) quadLyapunov2D 1 ctCoupled_equilibrium ctCoupled_continuous Filter.univ_mem
      quadLyapunov2D_contDiff zero_lt_one hV0 (fun x _ hx ↦ quadLyapunov2D_pos hx)
      (fun x _ hx ↦ ctCoupled_lieDerivative_neg hx) hK hSub (subset_univ _)).2

/-- Witness for Remark 2 (`rem:unsafe_set_choice`, `continuous_safe_set_invariance`) with safe
set $\mathcal{X} = \{x \in \mathbb{R}^2 : \|x\|_2 \le 1\}$ and $\mathcal{X}_U = \mathbb{R}^2
\setminus \mathcal{X}$. -/
theorem ctCoupled_safe_set_invariance :
    ∀ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      ∀ φ, IsContinuousTrajectory ctCoupledDynamics ctCoupledPolicy x₀ φ →
        ∀ t ≥ 0, φ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine continuous_safe_set_invariance ctCoupledDynamics ctCoupledPolicy
    (closedBall 0 1) (closedBall 0 (1 / 2)) extendS011Barrier extendS011_barrier_contDiff
    ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hx
    have hsq : 1 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [← norm_sq_fin2]
      nlinarith [hx.2]
    rw [extendS011Barrier_apply]
    linarith
  · intro x _ hx
    refine ⟨extendS011_barrier_gradient_ne_zero hx, ?_⟩
    rw [HasGradientAt.lieDerivative_eq _ _ (extendS011_barrier_hasGradientAt x)]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, closedLoop_apply, ctCoupledDynamics_apply_zero,
      ctCoupledDynamics_apply_one, ctCoupledPolicy_apply_zero, ctCoupledPolicy_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [extendS011Barrier_apply] at hx
    have hunit : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by linarith
    have hval : (-x 0 + x 1 + -x 0) * (-2 * x 0) +
        (-x 0 - x 1 - (x 1) ^ 3 + -x 1) * (-2 * x 1) =
        4 * ((x 0) ^ 2 + (x 1) ^ 2) + 2 * (x 1) ^ 4 := by
      ring
    rw [hval, hunit]
    linarith [sq_nonneg ((x 1) ^ 2)]
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← norm_sq_fin2]
      exact sq_le_sq' (by linarith [norm_nonneg x]) hx
    rw [extendS011Barrier_apply]
    linarith

end Continuous2DWitnesses

section Discrete2DWitnesses

/-- Coupled 2-dimensional discrete-time rotational contraction dynamics:
$F(x, u) = (\frac{1}{2} x_1 + \frac{1}{4} x_2 + u_0,\
-\frac{1}{4} x_1 + \frac{1}{2} x_2 + u_1)^\top$. -/
noncomputable def dtCoupledDynamics
    (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + u 0,
    -(1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 + u 1
  ]

@[simp]
lemma dtCoupledDynamics_apply_zero (x u : EuclideanSpace ℝ (Fin 2)) :
    dtCoupledDynamics x u 0 = (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + u 0 :=
  rfl

@[simp]
lemma dtCoupledDynamics_apply_one (x u : EuclideanSpace ℝ (Fin 2)) :
    dtCoupledDynamics x u 1 = -(1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 + u 1 :=
  rfl

/-- Zero feedback policy $\pi(x) = (0, 0)^\top$ for the discrete-time witness. -/
def dtZeroPolicy (_x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  0

@[simp]
lemma dtZeroPolicy_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    dtZeroPolicy x i = 0 :=
  rfl

lemma dtCoupled_equilibrium :
    IsDiscreteEquilibrium dtCoupledDynamics dtZeroPolicy 0 := by
  rw [isDiscreteEquilibrium_iff, closedLoop_apply]
  ext i
  fin_cases i <;> simp

lemma dtCoupled_continuous :
    Continuous (closedLoop dtCoupledDynamics dtZeroPolicy) := by
  have heq : closedLoop dtCoupledDynamics dtZeroPolicy =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 + 0,
          -(1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 + 0] := by
    ext x i
    fin_cases i <;> rfl
  rw [heq]
  refine continuous_toLp2 ?_ ?_
  · exact ((continuous_const.mul (continuous_coord2 0)).add
      (continuous_const.mul (continuous_coord2 1))).add continuous_const
  · exact ((continuous_const.mul (continuous_coord2 0)).add
      (continuous_const.mul (continuous_coord2 1))).add continuous_const

lemma dtCoupled_lyapunov_eq (x : EuclideanSpace ℝ (Fin 2)) :
    quadLyapunov2D (closedLoop dtCoupledDynamics dtZeroPolicy x) =
      (5 / 16 : ℝ) * quadLyapunov2D x := by
  rw [quadLyapunov2D_apply, quadLyapunov2D_apply, closedLoop_apply,
    dtCoupledDynamics_apply_zero, dtCoupledDynamics_apply_one,
    dtZeroPolicy_apply, dtZeroPolicy_apply]
  ring

lemma dtCoupled_difference_eq (x : EuclideanSpace ℝ (Fin 2)) :
    discreteDifference quadLyapunov2D dtCoupledDynamics dtZeroPolicy x =
      -(11 / 16 : ℝ) * quadLyapunov2D x := by
  rw [discreteDifference_apply, dtCoupled_lyapunov_eq]
  ring

lemma dtCoupled_difference_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    discreteDifference quadLyapunov2D dtCoupledDynamics dtZeroPolicy x < 0 := by
  rw [dtCoupled_difference_eq]
  linarith [quadLyapunov2D_pos hx]

/-- Joint intended-domain witness for discrete-time Theorem 1(1)–(4) and Corollary 1 on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
theorem dtCoupled_all_lyapunov_certificates :
    IsDiscreteLyapunovStableOn dtCoupledDynamics dtZeroPolicy univ ∧
      IsDiscreteAsymptoticallyStableOn dtCoupledDynamics dtZeroPolicy univ ∧
      IsDiscreteGloballyAsymptoticallyStable dtCoupledDynamics dtZeroPolicy ∧
      IsDiscreteLocallyExponentiallyStable dtCoupledDynamics dtZeroPolicy univ ∧
      IsDiscreteGloballyExponentiallyStable dtCoupledDynamics dtZeroPolicy ∧
      InDiscreteROA dtCoupledDynamics dtZeroPolicy (closedBall 0 1) := by
  have hV0 : quadLyapunov2D 0 = 0 := by simp
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 2),
      1 * ‖x‖ ^ 2 ≤ quadLyapunov2D x ∧ quadLyapunov2D x ≤ 1 * ‖x‖ ^ 2 := by
    intro x
    rw [quadLyapunov2D_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hK : IsCompact (sublevelSet quadLyapunov2D 1) :=
    isCompact_sublevelSet_of_isRadiallyUnbounded
      quadLyapunov2D_contDiff.continuous isRadiallyUnbounded_quad2D 1
  have hSub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ sublevelSet quadLyapunov2D 1 := by
    intro x hx
    rw [mem_sublevelSet, quadLyapunov2D_eq_norm_sq]
    rw [mem_closedBall_zero_iff] at hx
    nlinarith [norm_nonneg x]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact discrete_lyapunov_stable dtCoupledDynamics dtZeroPolicy univ quadLyapunov2D
      Filter.univ_mem dtCoupled_continuous.continuousAt dtCoupled_equilibrium
      quadLyapunov2D_contDiff.continuous hV0 (fun x _ hx ↦ quadLyapunov2D_pos hx)
      (fun x _ ↦ by rw [dtCoupled_difference_eq, quadLyapunov2D_eq_norm_sq]
                    linarith [sq_nonneg ‖x‖])
  · exact discrete_asymptotically_stable dtCoupledDynamics dtZeroPolicy univ quadLyapunov2D
      Filter.univ_mem dtCoupled_continuous dtCoupled_equilibrium
      quadLyapunov2D_contDiff.continuous hV0 (fun x _ hx ↦ quadLyapunov2D_pos hx)
      (fun x _ hx ↦ dtCoupled_difference_neg hx)
  · exact discrete_globally_asymptotically_stable dtCoupledDynamics dtZeroPolicy
      quadLyapunov2D dtCoupled_continuous dtCoupled_equilibrium
      quadLyapunov2D_contDiff.continuous hV0 (fun x hx ↦ quadLyapunov2D_pos hx)
      isRadiallyUnbounded_quad2D (fun x hx ↦ dtCoupled_difference_neg hx)
  · exact discrete_locally_exponentially_stable_diff dtCoupledDynamics dtZeroPolicy univ
      quadLyapunov2D zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩ Filter.univ_mem
      dtCoupled_continuous.continuousAt dtCoupled_equilibrium (fun x _ ↦ hquad x)
      (fun x _ ↦ (dtCoupled_difference_eq x).le)
  · exact discrete_globally_exponentially_stable_diff dtCoupledDynamics dtZeroPolicy
      quadLyapunov2D zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩ hquad
      (fun x ↦ (dtCoupled_difference_eq x).le)
  · exact (discrete_roa_of_lyapunov_sublevel dtCoupledDynamics dtZeroPolicy univ
      (closedBall 0 1) quadLyapunov2D 1 dtCoupled_equilibrium dtCoupled_continuous Filter.univ_mem
      quadLyapunov2D_contDiff.continuous hV0 (fun x _ hx ↦ quadLyapunov2D_pos hx)
      (fun x _ hx ↦ dtCoupled_difference_neg hx) hK hSub (subset_univ _)).2

/-- Joint intended-domain witness for discrete-time Theorem 2 (`discrete_barrier_no_exit`),
Corollary 2 (`discrete_barrier_set_synthesis`), Corollary 3 (`discrete_barrier_safety`), and
Remark 2 (`discrete_safe_set_invariance`) on $\mathbb{R}^2$. -/
theorem dtCoupled_all_barrier_certificates :
    IsDiscreteSetSynthesisSolution dtCoupledDynamics dtZeroPolicy univ
        {x : EuclideanSpace ℝ (Fin 2) | 2 ≤ ‖x‖} (superlevelSet extendS011Barrier) ∧
      IsDiscreteSafe dtCoupledDynamics dtZeroPolicy univ
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
        {x : EuclideanSpace ℝ (Fin 2) | 2 ≤ ‖x‖} ∧
      (∀ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
        ∀ k : ℕ, discreteTrajectory dtCoupledDynamics dtZeroPolicy x₀ k ∈
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hStep : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ extendS011Barrier x →
        0 ≤ extendS011Barrier (closedLoop dtCoupledDynamics dtZeroPolicy x) := by
    intro x hx
    rw [extendS011Barrier_apply] at hx ⊢
    have heq : (closedLoop dtCoupledDynamics dtZeroPolicy x 0) ^ 2 +
        (closedLoop dtCoupledDynamics dtZeroPolicy x 1) ^ 2 =
        (5 / 16 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) := by
      simpa [quadLyapunov2D_apply] using dtCoupled_lyapunov_eq x
    linarith
  have hU_out : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) \ closedBall 0 1,
      extendS011Barrier x < 0 := by
    intro x hx
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hx
    have hsq : 1 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [← norm_sq_fin2]
      nlinarith [hx.2]
    rw [extendS011Barrier_apply]
    linarith
  have hU_far : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | 2 ≤ ‖x‖},
      extendS011Barrier x < 0 := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    have hsq : 4 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [← norm_sq_fin2]
      nlinarith
    rw [extendS011Barrier_apply]
    linarith
  have hXI : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      0 ≤ extendS011Barrier x := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← norm_sq_fin2]
      exact sq_le_sq' (by linarith [norm_nonneg x]) hx
    rw [extendS011Barrier_apply]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact discrete_barrier_set_synthesis dtCoupledDynamics dtZeroPolicy univ
      {x : EuclideanSpace ℝ (Fin 2) | 2 ≤ ‖x‖} extendS011Barrier hU_far
      (fun x _ ↦ hStep x) ⟨0, by rw [mem_superlevelSet, extendS011Barrier_apply]; norm_num⟩
      (subset_univ _)
  · exact discrete_barrier_safety dtCoupledDynamics dtZeroPolicy univ
      (closedBall 0 (1 / 2)) {x : EuclideanSpace ℝ (Fin 2) | 2 ≤ ‖x‖}
      extendS011Barrier hU_far (fun x _ ↦ hStep x) (subset_univ _) hXI
  · exact discrete_safe_set_invariance dtCoupledDynamics dtZeroPolicy
      (closedBall 0 1) (closedBall 0 (1 / 2)) extendS011Barrier hU_out
      (fun x _ ↦ hStep x) hXI

end Discrete2DWitnesses

end Papers.arxiv_2610_30524
