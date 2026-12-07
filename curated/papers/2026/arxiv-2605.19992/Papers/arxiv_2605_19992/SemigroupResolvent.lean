module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_19992.ClosedLoopLifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Operator $\mathcal{A}$, Agmon's Inequality, and Resolvent Matrix $M(\gamma)$

Formalizes Proposition 4.2 and its classical Hilbert estimates and
variation-of-parameters resolvent theory from Section 4.1 of Yongchun Bi, Jun Zheng, Guchuan Zhu,
and Jiye Zhang, *Robust synchronization for multi-agent systems governed by PDEs with observable
and unobservable disturbances* (`arXiv:2605.19992v1`).

## Main declarations

* Spatial operator and dissipativity: `operatorA`, `agmon_identity_pointwise`,
  `agmon_ineq_pointwise`, `agmon_ineq_unit_interval`, `integral_deriv_deriv_mul_self`,
  `operatorA_inner_eq`, `cyclic_boundary_quadratic_le`, `cyclic_boundary_quadratic_nonpos`,
  `operatorA_dissipative`.
* Resolvent boundary matrix and determinant ($N \ge 1$): `resolventGamma`, `resolventMatrix`,
  `resolventDetFormula`, `resolventMatrix_det_eq_sub`, `resolventMatrix_det_eq`,
  `resolventMatrix_mulVec_eq_zero`, `isUnit_resolventMatrix`, `isUnit_resolventMatrix_det`.
* Resolvent BVP and $m$-dissipativity: `resolventParticular`, `resolventBoundaryCoeff`,
  `resolventHomogeneous`, `resolventSolution`, `resolvent_bvp_unique_solution`,
  `prop_4_1_m_dissipative_generator`.

## Source correspondence

* `MAS_arxive_0515.tex`, Section 4.1 (Proposition 4.2, lines 680–793).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Spatial operator $\mathcal{A}$, Agmon's inequality, and dissipativity -/

/-- The spatial differential operator $(\mathcal{A}\Phi)_i(x) := \alpha \Phi_i''(x) - \lambda
\Phi_i(x)$ of the lifted multi-agent parabolic system. -/
def operatorA {N : ℕ} (P : MASParams N) (Φ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  P.α * deriv (deriv (Φ i)) x - P.lam * Φ i x
theorem operatorA_def {N : ℕ} (P : MASParams N) (Φ : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    operatorA P Φ i x = P.α * deriv (deriv (Φ i)) x - P.lam * Φ i x := by
  unfold operatorA; rfl

private lemma intervalIntegral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} (h : Set.EqOn f g (Ioo 0 1)) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma deriv_eq_derivWithin_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv f x = derivWithin f (Icc 0 1) x :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

private lemma deriv2_eq_derivWithin2_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv f) x = derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1) x := by
  have hev : deriv f =ᶠ[𝓝 x] derivWithin f (Icc 0 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact deriv_eq_derivWithin_Ioo hy
  rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Pointwise Fundamental Theorem of Calculus identity $\phi(x)^2 = 2 \int_0^x \phi(\xi)
\phi'(\xi)\,d\xi$ for $\phi \in C^1([0, 1])$ with $\phi(0) = 0$. -/
theorem agmon_identity_pointwise {φ : ℝ → ℝ} (hφ : DifferentiableOn ℝ φ (Icc 0 1))
    (hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1)) (h0 : φ 0 = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    φ x ^ 2 = 2 * ∫ ξ in (0 : ℝ)..x, φ ξ * derivWithin φ (Icc 0 1) ξ := by
  rcases eq_or_lt_of_le hx.1 with rfl | _
  · rw [h0, sq 0, mul_zero, intervalIntegral.integral_same, mul_zero]
  have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have hcont : ContinuousOn (fun y ↦ φ y ^ 2) (Icc 0 x) := (hφ.continuousOn.mono hsub).pow 2
  have hderiv : ∀ ξ ∈ Ioo (0 : ℝ) x,
      HasDerivAt (fun y ↦ φ y ^ 2) (2 * (φ ξ * derivWithin φ (Icc 0 1) ξ)) ξ :=
    fun ξ hξ ↦ by
      have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans_le hx.2⟩
      have hd : HasDerivAt φ (derivWithin φ (Icc 0 1) ξ) ξ :=
        (hφ ξ (Ioo_subset_Icc_self hξ_Ioo)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)
      exact (hd.pow 2).congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun ξ ↦ 2 * (φ ξ * derivWithin φ (Icc 0 1) ξ)) volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.1]
      exact continuousOn_const.mul ((hφ.continuousOn.mono hsub).mul (hφ'.mono hsub)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont hderiv hint
  rw [h0, sq 0, mul_zero, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul]

/-- Pointwise Agmon inequality on $[0, 1]$: for every $\phi \in C^1([0, 1])$ with $\phi(0) = 0$
and every $x \in [0, 1]$, $\phi(x)^2 \le \left(\int_0^1 \phi(\xi)^2\,d\xi\right) +
\left(\int_0^1 \phi'(\xi)^2\,d\xi\right)$. -/
theorem agmon_ineq_pointwise {φ : ℝ → ℝ} (hφ : DifferentiableOn ℝ φ (Icc 0 1))
    (hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1)) (h0 : φ 0 = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    φ x ^ 2 ≤
      (∫ ξ in (0 : ℝ)..1, φ ξ ^ 2) + (∫ ξ in (0 : ℝ)..1, derivWithin φ (Icc 0 1) ξ ^ 2) := by
  have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have hcont_φ : ContinuousOn φ (Icc 0 1) := hφ.continuousOn
  have hint_prod : IntervalIntegrable (fun ξ ↦ 2 * (φ ξ * derivWithin φ (Icc 0 1) ξ))
      volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.1]
      exact continuousOn_const.mul ((hcont_φ.mono hsub).mul (hφ'.mono hsub)))
  have hint_sq_1 : IntervalIntegrable (fun ξ ↦ φ ξ ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hcont_φ.pow 2)
  have hint_dsq_1 : IntervalIntegrable (fun ξ ↦ derivWithin φ (Icc 0 1) ξ ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hφ'.pow 2)
  have hint_sum_1 := hint_sq_1.add hint_dsq_1
  have hint_sum_x := hint_sum_1.mono_set
    (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact hsub)
  have hle1 : (∫ ξ in (0 : ℝ)..x, 2 * (φ ξ * derivWithin φ (Icc 0 1) ξ)) ≤
      ∫ ξ in (0 : ℝ)..x, (φ ξ ^ 2 + derivWithin φ (Icc 0 1) ξ ^ 2) :=
    intervalIntegral.integral_mono_on hx.1 hint_prod hint_sum_x
      fun ξ _ ↦ by nlinarith [sq_nonneg (φ ξ - derivWithin φ (Icc 0 1) ξ)]
  have hle2 : (∫ ξ in (0 : ℝ)..x, (φ ξ ^ 2 + derivWithin φ (Icc 0 1) ξ ^ 2)) ≤
      ∫ ξ in (0 : ℝ)..1, (φ ξ ^ 2 + derivWithin φ (Icc 0 1) ξ ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sum_x (hint_sum_1.mono_set
      (by rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1))
    have hnonneg : 0 ≤ ∫ ξ in x..(1 : ℝ), (φ ξ ^ 2 + derivWithin φ (Icc 0 1) ξ ^ 2) :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  rw [agmon_identity_pointwise hφ hφ' h0 hx, ← intervalIntegral.integral_const_mul]
  exact (hle1.trans hle2).trans_eq (intervalIntegral.integral_add hint_sq_1 hint_dsq_1)

/-- Agmon's inequality on $[0, 1]$ at $x = 1$ for $\phi \in C^1([0, 1])$ with $\phi(0) = 0$:
$\phi(1)^2 = 2 \int_0^1 \phi(x) \phi'(x)\,dx \le \left(\int_0^1 \phi(x)^2\,dx\right) +
\left(\int_0^1 \phi'(x)^2\,dx\right)$. -/
theorem agmon_ineq_unit_interval {φ : ℝ → ℝ} (hφ : DifferentiableOn ℝ φ (Icc 0 1))
    (hφ' : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1)) (h0 : φ 0 = 0) :
    φ 1 ^ 2 = 2 * (∫ x in (0 : ℝ)..1, φ x * derivWithin φ (Icc 0 1) x) ∧
      φ 1 ^ 2 ≤
        (∫ x in (0 : ℝ)..1, φ x ^ 2) + (∫ x in (0 : ℝ)..1, derivWithin φ (Icc 0 1) x ^ 2) :=
  ⟨agmon_identity_pointwise hφ hφ' h0 ⟨zero_le_one, le_rfl⟩,
    agmon_ineq_pointwise hφ hφ' h0 ⟨zero_le_one, le_rfl⟩⟩

/-- Integration by parts for a single component on $[0, 1]$: $\int_0^1 \phi''(x) \phi(x)\,dx =
\phi'(1)\phi(1) - \phi'(0)\phi(0) - \int_0^1 (\phi'(x))^2\,dx$. -/
theorem integral_deriv_deriv_mul_self {φ : ℝ → ℝ}
    (hφ : DifferentiableOn ℝ φ (Icc 0 1))
    (hφ' : DifferentiableOn ℝ (derivWithin φ (Icc 0 1)) (Icc 0 1))
    (hφ'' : ContinuousOn (derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x * φ x) =
      derivWithin φ (Icc 0 1) 1 * φ 1 - derivWithin φ (Icc 0 1) 0 * φ 0 -
        ∫ x in (0 : ℝ)..1, derivWithin φ (Icc 0 1) x ^ 2 := by
  have hsub : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hcont : ContinuousOn (fun y ↦ derivWithin φ (Icc 0 1) y * φ y) (Icc 0 1) :=
    hφ'.continuousOn.mul hφ.continuousOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ derivWithin φ (Icc 0 1) y * φ y)
        (derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x * φ x +
          derivWithin φ (Icc 0 1) x ^ 2) x :=
    fun x hx ↦ by
      have h1 : HasDerivAt φ (derivWithin φ (Icc 0 1) x) x :=
        (hφ x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have h2 : HasDerivAt (derivWithin φ (Icc 0 1))
          (derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x) x :=
        (hφ' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      exact (h2.mul h1).congr_deriv (by ring)
  have hint1 : IntervalIntegrable
      (fun x ↦ derivWithin (derivWithin φ (Icc 0 1)) (Icc 0 1) x * φ x) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hsub]; exact hφ''.mul hφ.continuousOn)
  have hint2 : IntervalIntegrable (fun x ↦ derivWithin φ (Icc 0 1) x ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hsub]; exact hφ'.continuousOn.pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc; linarith

/-- Integration-by-parts inner product identity on $D(\mathcal{A})$ (Proposition 4.2 Step 1):
$\sum_{i=1}^N \int_0^1 (\mathcal{A}\Phi)_i(x) \Phi_i(x)\,dx = -\alpha \sum_{i=1}^N \int_0^1
(\Phi_i'(x))^2\,dx - \lambda \sum_{i=1}^N \int_0^1 \Phi_i(x)^2\,dx + \alpha \sum_{i=1}^N (-l
\Phi_i(1)^2 + k_i \Phi_{i-1}(1) \Phi_i(1))$. -/
theorem operatorA_inner_eq {N : ℕ} [NeZero N] (P : MASParams N) {Φ : Fin N → ℝ → ℝ}
    (hΦ : InOperatorDomain P Φ) :
    (∑ i : Fin N, ∫ x in (0 : ℝ)..1, operatorA P Φ i x * Φ i x) =
      -P.α * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) -
        P.lam * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, Φ i x ^ 2) +
        P.α * (∑ i : Fin N, (-P.l * Φ i 1 ^ 2 + P.k i * Φ (prevAgent i) 1 * Φ i 1)) := by
  have hsub : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hterm : ∀ i : Fin N, (∫ x in (0 : ℝ)..1, operatorA P Φ i x * Φ i x) =
      -P.α * (∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) -
        P.lam * (∫ x in (0 : ℝ)..1, Φ i x ^ 2) +
        P.α * (-P.l * Φ i 1 ^ 2 + P.k i * Φ (prevAgent i) 1 * Φ i 1) := fun i ↦ by
    have h1_c : ContinuousOn (fun x ↦ derivWithin (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1) x *
        Φ i x) (Icc 0 1) := (hΦ.continuousOn_xx i).mul (hΦ.continuous_x i)
    have h1_eq : Set.EqOn
        (fun x ↦ deriv (deriv (Φ i)) x * Φ i x)
        (fun x ↦ derivWithin (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1) x * Φ i x)
        (Ioo 0 1) := fun x hx ↦ by dsimp only; rw [deriv2_eq_derivWithin2_Ioo hx]
    have hint1 : IntervalIntegrable (fun x ↦ deriv (deriv (Φ i)) x * Φ i x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (h1_c.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun x hx ↦ (h1_eq hx).symm) measurableSet_Ioo
    have hint2 : IntervalIntegrable (fun x ↦ Φ i x ^ 2) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [hsub]; exact (hΦ.continuous_x i).pow 2)
    have heq : (fun x ↦ operatorA P Φ i x * Φ i x) =
        fun x ↦ P.α * (deriv (deriv (Φ i)) x * Φ i x) - P.lam * (Φ i x ^ 2) := by
      ext x; rw [operatorA_def]; ring
    have hd2_int : (∫ x in (0 : ℝ)..1, deriv (deriv (Φ i)) x * Φ i x) =
        ∫ x in (0 : ℝ)..1, derivWithin (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1) x * Φ i x :=
      intervalIntegral_eq_of_eqOn_Ioo h1_eq
    have hd1_int : (∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) =
        ∫ x in (0 : ℝ)..1, derivWithin (Φ i) (Icc 0 1) x ^ 2 :=
      intervalIntegral_eq_of_eqOn_Ioo fun x hx ↦ by rw [deriv_eq_derivWithin_Ioo hx]
    rw [heq, intervalIntegral.integral_sub (hint1.const_mul P.α) (hint2.const_mul P.lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hd2_int, hd1_int,
      integral_deriv_deriv_mul_self (hΦ.differentiable_x i) (hΦ.differentiable_xx i)
        (hΦ.continuousOn_xx i), hΦ.bc_left i, hΦ.bc_right i]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Cyclic boundary quadratic form inequality: $\sum_{i=1}^N (-l w_i^2 + k_i w_{i-1} w_i) \le
\sum_{i=1}^N \left(\frac{k_i + k_{i+1}}{2} - l\right) w_i^2$. -/
theorem cyclic_boundary_quadratic_le {N : ℕ} [NeZero N] (P : MASParams N) (w : Fin N → ℝ) :
    (∑ i : Fin N, (-P.l * w i ^ 2 + P.k i * w (prevAgent i) * w i)) ≤
      ∑ i : Fin N, ((P.k i + P.k (nextAgent i)) / 2 - P.l) * w i ^ 2 := by
  have hle : (∑ i : Fin N, (-P.l * w i ^ 2 + P.k i * w (prevAgent i) * w i)) ≤
      ∑ i : Fin N, (-P.l * w i ^ 2 + P.k i / 2 * w i ^ 2 + P.k i / 2 * w (prevAgent i) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      nlinarith [mul_nonneg (P.k_pos i).le (sq_nonneg (w (prevAgent i) - w i))]
  have hreindex : (∑ i : Fin N, (P.k i / 2) * w (prevAgent i) ^ 2) =
      ∑ j : Fin N, (P.k (nextAgent j) / 2) * w j ^ 2 :=
    Finset.sum_bij' (fun i _ ↦ prevAgent i) (fun j _ ↦ nextAgent j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ nextAgent_prevAgent i) (fun j _ ↦ prevAgent_nextAgent j)
      (fun i _ ↦ by rw [nextAgent_prevAgent])
  refine hle.trans_eq ?_
  simp only [Finset.sum_add_distrib]
  rw [hreindex, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonpositivity of the cyclic boundary quadratic form since $k_i < l$ for all $i$. -/
theorem cyclic_boundary_quadratic_nonpos {N : ℕ} [NeZero N] (P : MASParams N) (w : Fin N → ℝ) :
    (∑ i : Fin N, (-P.l * w i ^ 2 + P.k i * w (prevAgent i) * w i)) ≤ 0 :=
  (cyclic_boundary_quadratic_le P w).trans <| Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith [P.k_lt_l i, P.k_lt_l (nextAgent i)]) (sq_nonneg _)

private lemma sum_integral_sq_nonneg {N : ℕ} (f : Fin N → ℝ → ℝ) :
    0 ≤ ∑ i : Fin N, ∫ x in (0 : ℝ)..1, f i x ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

private lemma single_integral_sq_le_sum {N : ℕ} (f : Fin N → ℝ → ℝ) (i : Fin N) :
    (∫ y in (0 : ℝ)..1, f i y ^ 2) ≤ ∑ j : Fin N, ∫ y in (0 : ℝ)..1, f j y ^ 2 :=
  Finset.single_le_sum (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one
    fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Strict dissipativity of the spatial operator $\mathcal{A}$ on $D(\mathcal{A})$ (Proposition
4.2 Step 1): $\sum_{i=1}^N \int_0^1 (\mathcal{A}\Phi)_i(x) \Phi_i(x)\,dx \le -\alpha
\sum_{i=1}^N \int_0^1 (\Phi_i'(x))^2\,dx - \lambda \sum_{i=1}^N \int_0^1 \Phi_i(x)^2\,dx \le
0$. -/
theorem operatorA_dissipative {N : ℕ} [NeZero N] (P : MASParams N) {Φ : Fin N → ℝ → ℝ}
    (hΦ : InOperatorDomain P Φ) :
    (∑ i : Fin N, ∫ x in (0 : ℝ)..1, operatorA P Φ i x * Φ i x) ≤
      -P.α * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) -
        P.lam * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, Φ i x ^ 2) ∧
    -P.α * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) -
        P.lam * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, Φ i x ^ 2) ≤ 0 := by
  constructor
  · rw [operatorA_inner_eq P hΦ]
    have hbd := mul_nonpos_of_nonneg_of_nonpos P.α_pos.le
      (cyclic_boundary_quadratic_nonpos P (fun i ↦ Φ i 1))
    linarith
  · have h1 := sum_integral_sq_nonneg (fun i ↦ deriv (Φ i))
    have h2 := sum_integral_sq_nonneg Φ
    nlinarith [P.α_pos, P.lam_pos]

/-! ### Section 2: Resolvent matrix $M(\gamma)$, cyclic determinant, and invertibility -/

/-- Spectral wave number $\gamma(\lambda_0) := \sqrt{(\lambda + \lambda_0) / \alpha}$ for the
resolvent equation $(\lambda_0 I - \mathcal{A})\Phi = \eta$. -/
def resolventGamma {N : ℕ} (P : MASParams N) (lam0 : ℝ) : ℝ :=
  Real.sqrt ((P.lam + lam0) / P.α)
theorem resolventGamma_def {N : ℕ} (P : MASParams N) (lam0 : ℝ) :
    resolventGamma P lam0 = Real.sqrt ((P.lam + lam0) / P.α) := by unfold resolventGamma; rfl
theorem resolventGamma_pos {N : ℕ} (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    0 < resolventGamma P lam0 :=
  Real.sqrt_pos.mpr (div_pos (by linarith [P.lam_pos]) P.α_pos)
theorem resolventGamma_sq {N : ℕ} (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    resolventGamma P lam0 ^ 2 = (P.lam + lam0) / P.α :=
  Real.sq_sqrt (div_nonneg (by linarith [P.lam_pos]) P.α_pos.le)
theorem alpha_mul_resolventGamma_sq {N : ℕ} (P : MASParams N) {lam0 : ℝ} (hlam0 : 0 ≤ lam0) :
    P.α * resolventGamma P lam0 ^ 2 = P.lam + lam0 := by
  rw [resolventGamma_sq P hlam0, mul_div_cancel₀ _ P.α_pos.ne']

/-- The resolvent boundary matrix $M(\gamma) := \gamma \cosh(\gamma) I_N - \sinh(\gamma) B$
from Step 2 of Proposition 4.2. -/
def resolventMatrix {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (γ * Real.cosh γ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Real.sinh γ • boundaryCouplingMatrix P
theorem resolventMatrix_def {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ) :
    resolventMatrix P γ =
      (γ * Real.cosh γ) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        Real.sinh γ • boundaryCouplingMatrix P := by unfold resolventMatrix; rfl
theorem resolventMatrix_apply {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ) (i j : Fin N) :
    resolventMatrix P γ i j = (if i = j then γ * Real.cosh γ + P.l * Real.sinh γ else 0) -
      (if j = prevAgent i then P.k i * Real.sinh γ else 0) := by
  rw [resolventMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul, boundaryCouplingMatrix_apply]
  split_ifs <;> ring

/-- Componentwise formula for $M(\gamma) c$: $(M(\gamma) c)_i = (\gamma \cosh\gamma + l
\sinh\gamma) c_i - k_i \sinh\gamma \, c_{i-1}$. -/
@[simp] theorem resolventMatrix_mulVec_apply {N : ℕ} [NeZero N] (P : MASParams N)
    (γ : ℝ) (c : Fin N → ℝ) (i : Fin N) :
    (resolventMatrix P γ).mulVec c i =
      (γ * Real.cosh γ + P.l * Real.sinh γ) * c i - P.k i * Real.sinh γ * c (prevAgent i) := by
  rw [resolventMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    boundaryCouplingMatrix_mulVec_apply]
  ring

/-- The cyclic determinant formula $\sinh^N(\gamma) \left((\gamma \coth(\gamma) + l)^N -
\prod_{i=1}^N k_i\right)$ from Step 2 of Proposition 4.2. -/
def resolventDetFormula {N : ℕ} (P : MASParams N) (γ : ℝ) : ℝ :=
  Real.sinh γ ^ N * ((γ * (Real.cosh γ / Real.sinh γ) + P.l) ^ N - ∏ i : Fin N, P.k i)
theorem resolventDetFormula_def {N : ℕ} (P : MASParams N) (γ : ℝ) :
    resolventDetFormula P γ =
      Real.sinh γ ^ N * ((γ * (Real.cosh γ / Real.sinh γ) + P.l) ^ N - ∏ i : Fin N, P.k i) := by
  unfold resolventDetFormula; rfl

/-- Algebraic equivalence between the factored determinant expression and $(\gamma \cosh\gamma
+ l \sinh\gamma)^N - \left(\prod_{i=1}^N k_i\right) \sinh^N(\gamma)$ for $\gamma > 0$. -/
theorem resolventDetFormula_eq {N : ℕ} (P : MASParams N) {γ : ℝ} (hγ : 0 < γ) :
    resolventDetFormula P γ =
      (γ * Real.cosh γ + P.l * Real.sinh γ) ^ N - (∏ i : Fin N, P.k i) * Real.sinh γ ^ N := by
  have hsinh : Real.sinh γ ≠ 0 := (Real.sinh_pos_iff.mpr hγ).ne'
  rw [resolventDetFormula_def, mul_sub, ← mul_pow, mul_comm (Real.sinh γ ^ N) (∏ i : Fin N, P.k i)]
  congr 1; congr 1; field_simp [hsinh]

/-- Strict positivity of the cyclic determinant formula for all $\gamma > 0$ (Proposition 4.2
Step 2). -/
theorem resolventDetFormula_pos {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ} (hγ : 0 < γ) :
    0 < resolventDetFormula P γ := by
  have hsinh : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ
  have hcoth : 0 < γ * (Real.cosh γ / Real.sinh γ) := mul_pos hγ (div_pos (Real.cosh_pos γ) hsinh)
  have hprod_lt : (∏ i : Fin N, P.k i) < P.l ^ N := by
    have hcalN := P.calN_lt_one; rwa [P.calN_eq_div_pow, div_lt_one (pow_pos P.l_pos N)] at hcalN
  have hl_lt : P.l ^ N < (γ * (Real.cosh γ / Real.sinh γ) + P.l) ^ N :=
    pow_lt_pow_left₀ (by linarith) P.l_pos.le (NeZero.ne N)
  exact mul_pos (pow_pos hsinh N) (sub_pos.mpr (hprod_lt.trans hl_lt))

private def nextEquiv {N : ℕ} [NeZero N] : Equiv.Perm (Fin N) :=
  ⟨nextAgent, prevAgent, prevAgent_nextAgent, nextAgent_prevAgent⟩
private lemma nextEquiv_eq_finRotate (N : ℕ) [NeZero N] : (nextEquiv (N := N)) = finRotate N := by
  apply Equiv.ext; intro i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  apply Fin.ext; change (nextAgent i).val = (finRotate (m + 1) i).val
  rw [nextAgent_def, coe_finRotate, Fin.val_mk]
  split_ifs with hlast
  · rw [hlast, Fin.val_last, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := Fin.val_lt_last hlast; omega)
private lemma shiftAgent_surjective {N : ℕ} [NeZero N] (i₀ i : Fin N) :
    ∃ m : ℕ, shiftAgent i₀ m = i := by
  have hpos := NeZero.pos N; have hi₀ := i₀.isLt; have hi := i.isLt
  by_cases hle : i.val ≤ i₀.val
  · refine ⟨i₀.val - i.val, Fin.ext ?_⟩
    rw [MASParams.shiftAgent_val_lt i₀ (by omega),
      show i₀.val + N - (i₀.val - i.val) = i.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · refine ⟨i₀.val + N - i.val, Fin.ext ?_⟩
    rw [MASParams.shiftAgent_val_lt i₀ (by omega),
      show i₀.val + N - (i₀.val + N - i.val) = i.val by omega, Nat.mod_eq_of_lt hi]
private lemma perm_eq_one_or_nextEquiv {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i : Fin N, σ i = i ∨ σ i = nextAgent i) :
    σ = 1 ∨ σ = nextEquiv := by
  by_cases hfix : ∃ i₀ : Fin N, σ i₀ = i₀
  · left; obtain ⟨i₀, hi₀⟩ := hfix
    have hshift : ∀ m : ℕ, σ (shiftAgent i₀ m) = shiftAgent i₀ m := fun m ↦ by
      induction m with
      | zero => simpa [shiftAgent_zero] using hi₀
      | succ m ih =>
        rw [shiftAgent_succ]
        refine (hσ _).resolve_right fun h ↦ ?_
        rw [nextAgent_prevAgent] at h
        exact prevAgent_ne_self hN (shiftAgent i₀ m) (σ.injective (h.trans ih.symm))
    exact Equiv.ext fun i ↦ let ⟨m, hm⟩ := shiftAgent_surjective i₀ i; hm ▸ hshift m
  · right; push Not at hfix; exact Equiv.ext fun i ↦ (hσ i).resolve_left (hfix i)

/-- Exact cyclic determinant identity for the resolvent boundary matrix $M(\gamma)$ valid for
all $N \ge 1$ and $\gamma \in \mathbb{R}$: $\det M(\gamma) = (\gamma \cosh\gamma + l
\sinh\gamma)^N - \left(\prod_{i=1}^N k_i\right) \sinh^N(\gamma)$. -/
theorem resolventMatrix_det_eq_sub {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ) :
    (resolventMatrix P γ).det =
      (γ * Real.cosh γ + P.l * Real.sinh γ) ^ N - (∏ i : Fin N, P.k i) * Real.sinh γ ^ N := by
  rcases Nat.eq_or_lt_of_le (NeZero.pos N) with h1 | hN
  · cases h1; rw [Matrix.det_fin_one, resolventMatrix_apply, Fin.prod_univ_one, pow_one, pow_one,
      Subsingleton.elim (prevAgent (0 : Fin 1)) 0]; simp
  have hne : (1 : Equiv.Perm (Fin N)) ≠ nextEquiv := fun h ↦ prevAgent_ne_self hN 0 <|
    (congrArg prevAgent (congrArg (fun τ : Equiv.Perm (Fin N) ↦ τ 0) h)).trans
      (prevAgent_nextAgent 0)
  let f : Equiv.Perm (Fin N) → ℝ :=
    fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, resolventMatrix P γ (σ i) i
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      σ ∉ ({1, nextEquiv} : Finset (Equiv.Perm (Fin N))) → f σ = 0 := fun σ _ hσ ↦ by
    have hnot : ¬ ∀ i : Fin N, σ i = i ∨ σ i = nextAgent i :=
      fun hall ↦ hσ (by simpa using perm_eq_one_or_nextEquiv hN σ hall)
    push Not at hnot; obtain ⟨i, hne1, hne2⟩ := hnot
    have hne_prev : i ≠ prevAgent (σ i) := fun hp ↦
      hne2 ((congrArg nextAgent hp).trans (nextAgent_prevAgent (σ i))).symm
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [resolventMatrix_apply]; simp [hne1, hne_prev]))
  have hsum : (∑ σ : Equiv.Perm (Fin N), f σ) = f 1 + f nextEquiv := by
    rw [← Finset.sum_subset (Finset.subset_univ ({1, nextEquiv} : Finset _)) hzero,
      Finset.sum_pair hne]
  have hf1 : f 1 = (γ * Real.cosh γ + P.l * Real.sinh γ) ^ N := by
    have hdiag : ∀ i : Fin N, resolventMatrix P γ i i = γ * Real.cosh γ + P.l * Real.sinh γ :=
      fun i ↦ by rw [resolventMatrix_apply]; simp [(prevAgent_ne_self hN i).symm]
    simp [f, hdiag]
  have hfnext : f nextEquiv = -(∏ i : Fin N, P.k i) * Real.sinh γ ^ N := by
    have hterm : ∀ i : Fin N,
        resolventMatrix P γ (nextEquiv i) i = (-1 : ℝ) * (P.k (nextAgent i) * Real.sinh γ) :=
      fun i ↦ by
        have hni : nextAgent i ≠ i := fun h ↦
          prevAgent_ne_self hN i ((congrArg prevAgent h).symm.trans (prevAgent_nextAgent i))
        change resolventMatrix P γ (nextAgent i) i = _
        rw [resolventMatrix_apply, prevAgent_nextAgent i]; simp [hni]
    have hprod : (∏ i : Fin N, resolventMatrix P γ (nextEquiv i) i) =
        (-1 : ℝ) ^ N * ((∏ i : Fin N, P.k i) * Real.sinh γ ^ N) := by
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      congr 1; congr 1; exact Equiv.prod_comp (nextEquiv (N := N)) P.k
    have hpow : ((Equiv.Perm.sign (nextEquiv (N := N)) : ℤ) : ℝ) * (-1 : ℝ) ^ N = -1 := by
      rw [nextEquiv_eq_finRotate, sign_finRotate]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.reduceNeg,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← pow_add, show (N - 1) + N = 2 * (N - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    dsimp only [f]; rw [hprod, ← mul_assoc, hpow]; ring
  rw [Matrix.det_apply']; change (∑ σ : Equiv.Perm (Fin N), f σ) = _; rw [hsum, hf1, hfnext]; ring

/-- Exact equivalence between $\det M(\gamma)$ and `resolventDetFormula P γ` for every $N \ge 1$
and $\gamma > 0$. -/
theorem resolventMatrix_det_eq {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ} (hγ : 0 < γ) :
    (resolventMatrix P γ).det = resolventDetFormula P γ := by
  rw [resolventMatrix_det_eq_sub, resolventDetFormula_eq P hγ]

/-- For $\gamma > 0$, the resolvent boundary matrix $M(\gamma)$ has trivial kernel: $M(\gamma)
c = 0 \implies c = 0$. -/
theorem resolventMatrix_mulVec_eq_zero {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ}
    (hγ : 0 < γ) {c : Fin N → ℝ} (hc : (resolventMatrix P γ).mulVec c = 0) : c = 0 := by
  have hsinh : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ
  have hγc : 0 < γ * Real.cosh γ := mul_pos hγ (Real.cosh_pos γ)
  have hpos1 : 0 < γ * Real.cosh γ + P.l * Real.sinh γ := by linarith [mul_pos P.l_pos hsinh]
  have hmax_nonneg : 0 ≤ maxAgent (fun j ↦ |c j|) := maxAgent_nonneg fun _ ↦ abs_nonneg _
  have hbound : ∀ i : Fin N, (γ * Real.cosh γ + P.l * Real.sinh γ) * |c i| ≤
      P.l * Real.sinh γ * maxAgent (fun j ↦ |c j|) := fun i ↦ by
    have hi : (resolventMatrix P γ).mulVec c i = 0 := congrFun hc i
    rw [resolventMatrix_mulVec_apply, sub_eq_zero] at hi
    have hpos2 : 0 < P.k i * Real.sinh γ := mul_pos (P.k_pos i) hsinh
    have habs := congrArg abs hi
    rw [abs_mul, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2] at habs; rw [habs]
    exact (mul_le_mul_of_nonneg_left (le_maxAgent (fun j ↦ |c j|) (prevAgent i)) hpos2.le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (P.k_lt_l i).le hsinh.le) hmax_nonneg)
  have hmax_le : (γ * Real.cosh γ + P.l * Real.sinh γ) * maxAgent (fun j ↦ |c j|) ≤
      P.l * Real.sinh γ * maxAgent (fun j ↦ |c j|) :=
    (le_div_iff₀' hpos1).mp <| maxAgent_le fun i ↦ (le_div_iff₀' hpos1).mpr (hbound i)
  have hmax_zero : maxAgent (fun j ↦ |c j|) = 0 := by nlinarith
  ext i; exact abs_nonpos_iff.mp (hmax_zero ▸ le_maxAgent (fun j ↦ |c j|) i)

/-- Injectivity of $c \mapsto M(\gamma) c$ for $\gamma > 0$. -/
theorem resolventMatrix_mulVec_injective {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ}
    (hγ : 0 < γ) : Function.Injective (resolventMatrix P γ).mulVec := fun c₁ c₂ h ↦
  sub_eq_zero.mp <| resolventMatrix_mulVec_eq_zero P hγ <| by rw [Matrix.mulVec_sub, h, sub_self]

/-- The resolvent boundary matrix $M(\gamma)$ is invertible for every $\gamma > 0$. -/
theorem isUnit_resolventMatrix {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (resolventMatrix P γ) :=
  Matrix.mulVec_injective_iff_isUnit.mp (resolventMatrix_mulVec_injective P hγ)

/-- The determinant of $M(\gamma)$ is a unit (nonzero) in $\mathbb{R}$ for every $\gamma > 0$. -/
theorem isUnit_resolventMatrix_det {N : ℕ} [NeZero N] (P : MASParams N) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (resolventMatrix P γ).det :=
  (Matrix.isUnit_iff_isUnit_det (resolventMatrix P γ)).mp (isUnit_resolventMatrix P hγ)
/-- Left inverse cancellation $M(\gamma) (M(\gamma)^{-1} b) = b$ for $\gamma > 0$. -/
theorem resolventMatrix_mulVec_inv_mulVec {N : ℕ} [NeZero N] (P : MASParams N)
    {γ : ℝ} (hγ : 0 < γ) (b : Fin N → ℝ) :
    (resolventMatrix P γ).mulVec ((resolventMatrix P γ)⁻¹.mulVec b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_resolventMatrix_det P hγ),
    Matrix.one_mulVec]

/-- Right inverse cancellation $M(\gamma)^{-1} (M(\gamma) c) = c$ for $\gamma > 0$. -/
theorem resolventMatrix_inv_mulVec_mulVec {N : ℕ} [NeZero N] (P : MASParams N)
    {γ : ℝ} (hγ : 0 < γ) (c : Fin N → ℝ) :
    (resolventMatrix P γ)⁻¹.mulVec ((resolventMatrix P γ).mulVec c) = c := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_resolventMatrix_det P hγ),
    Matrix.one_mulVec]

/-! ### Section 3: Variation-of-parameters resolvent solution and $m$-dissipativity -/

/-- Particular solution $\Phi_{p,i}(x) := -\frac{1}{\alpha \gamma} \int_0^x \sinh(\gamma(x -
\xi)) \eta_i(\xi)\,d\xi$ of the nonhomogeneous resolvent ODE $-\alpha \Phi'' + (\lambda +
\lambda_0)\Phi = \eta$ with $\Phi_p(0) = 0$ (Section 4.1). -/
def resolventParticular {N : ℕ} (P : MASParams N) (γ : ℝ) (η : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  -(1 / (P.α * γ)) * ∫ ξ in (0 : ℝ)..x, Real.sinh (γ * (x - ξ)) * η i ξ
/-- Unknown right-boundary coefficient vector $A = M(\gamma)^{-1}(B \Phi_p(1) - \Phi_p'(1))$
from Section 4.1. -/
def resolventBoundaryCoeff {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) : Fin N → ℝ :=
  (resolventMatrix P γ)⁻¹.mulVec
    (fun i ↦ (boundaryCouplingMatrix P).mulVec (fun j ↦ resolventParticular P γ η j 1) i -
      deriv (resolventParticular P γ η i) 1)
/-- Homogeneous resolvent term $\Phi_{h,i}(x) := A_i \sinh(\gamma x)$ from Section 4.1. -/
def resolventHomogeneous {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  resolventBoundaryCoeff P γ η i * Real.sinh (γ * x)
/-- Complete variation-of-parameters solution $\Phi = \Phi_p + \Phi_h$ to the resolvent
boundary value problem $(\lambda_0 I - \mathcal{A})\Phi = \eta$ on $[0, 1]$. -/
def resolventSolution {N : ℕ} [NeZero N] (P : MASParams N) (lam0 : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  let γ := resolventGamma P lam0; resolventParticular P γ η i x + resolventHomogeneous P γ η i x

theorem resolventParticular_def {N : ℕ} (P : MASParams N) (γ : ℝ) (η : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : resolventParticular P γ η i x =
      -(1 / (P.α * γ)) * ∫ ξ in (0 : ℝ)..x, Real.sinh (γ * (x - ξ)) * η i ξ := by
  unfold resolventParticular; rfl
theorem resolventBoundaryCoeff_def {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) : resolventBoundaryCoeff P γ η = (resolventMatrix P γ)⁻¹.mulVec
      (fun i ↦ (boundaryCouplingMatrix P).mulVec (fun j ↦ resolventParticular P γ η j 1) i -
        deriv (resolventParticular P γ η i) 1) := by unfold resolventBoundaryCoeff; rfl
theorem resolventHomogeneous_def {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    resolventHomogeneous P γ η i x = resolventBoundaryCoeff P γ η i * Real.sinh (γ * x) := by
  unfold resolventHomogeneous; rfl
theorem resolventSolution_def {N : ℕ} [NeZero N] (P : MASParams N) (lam0 : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    resolventSolution P lam0 η i x = resolventParticular P (resolventGamma P lam0) η i x +
      resolventHomogeneous P (resolventGamma P lam0) η i x := by unfold resolventSolution; rfl
@[simp] theorem resolventParticular_zero {N : ℕ} (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) :
    resolventParticular P γ η i 0 = 0 := by rw [resolventParticular_def]; simp
@[simp] theorem resolventHomogeneous_zero {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) :
    resolventHomogeneous P γ η i 0 = 0 := by rw [resolventHomogeneous_def]; simp

private lemma hasDerivAt_sinh_mul (γ x : ℝ) :
    HasDerivAt (fun y ↦ Real.sinh (γ * y)) (Real.cosh (γ * x) * γ) x :=
  ((Real.hasDerivAt_sinh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).congr_deriv (by ring)
private lemma hasDerivAt_cosh_mul (γ x : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (γ * y)) (Real.sinh (γ * x) * γ) x :=
  ((Real.hasDerivAt_cosh (γ * x)).comp x ((hasDerivAt_id' x).const_mul γ)).congr_deriv (by ring)
private lemma continuous_cosh_mul (γ : ℝ) : Continuous (fun ξ ↦ Real.cosh (γ * ξ)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)
private lemma continuous_sinh_mul (γ : ℝ) : Continuous (fun ξ ↦ Real.sinh (γ * ξ)) :=
  Real.continuous_sinh.comp (continuous_const.mul continuous_id)
private lemma hasDerivAt_integral_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : ℝ) : HasDerivAt (fun y ↦ ∫ ξ in (0 : ℝ)..y, f ξ * g ξ) (f x * g x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hf.mul hg).intervalIntegrable 0 x)
    ((hf.mul hg).stronglyMeasurableAtFilter volume (nhds x)) (hf.mul hg).continuousAt
private lemma integral_hyp_combo {g : ℝ → ℝ} (hg : Continuous g) (γ a b x : ℝ) :
    (∫ ξ in (0 : ℝ)..x, (a * (Real.cosh (γ * ξ) * g ξ) - b * (Real.sinh (γ * ξ) * g ξ))) =
      a * (∫ ξ in (0 : ℝ)..x, Real.cosh (γ * ξ) * g ξ) -
        b * (∫ ξ in (0 : ℝ)..x, Real.sinh (γ * ξ) * g ξ) := by
  have hc : Continuous (fun ξ ↦ Real.cosh (γ * ξ) * g ξ) := (continuous_cosh_mul γ).mul hg
  have hs : Continuous (fun ξ ↦ Real.sinh (γ * ξ) * g ξ) := (continuous_sinh_mul γ).mul hg
  rw [intervalIntegral.integral_sub ((hc.intervalIntegrable 0 x).const_mul a)
      ((hs.intervalIntegrable 0 x).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
private lemma integral_sinh_sub_eq {γ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    (∫ ξ in (0 : ℝ)..x, Real.sinh (γ * (x - ξ)) * g ξ) =
      Real.sinh (γ * x) * (∫ ξ in (0 : ℝ)..x, Real.cosh (γ * ξ) * g ξ) -
        Real.cosh (γ * x) * (∫ ξ in (0 : ℝ)..x, Real.sinh (γ * ξ) * g ξ) := by
  rw [← integral_hyp_combo hg γ]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [mul_sub, Real.sinh_sub]; ring
private lemma integral_cosh_sub_eq {γ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    (∫ ξ in (0 : ℝ)..x, Real.cosh (γ * (x - ξ)) * g ξ) =
      Real.cosh (γ * x) * (∫ ξ in (0 : ℝ)..x, Real.cosh (γ * ξ) * g ξ) -
        Real.sinh (γ * x) * (∫ ξ in (0 : ℝ)..x, Real.sinh (γ * ξ) * g ξ) := by
  rw [← integral_hyp_combo hg γ]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [mul_sub, Real.cosh_sub]; ring

/-- First derivative of the particular solution: $\Phi_{p,i}'(x) = -\frac{1}{\alpha} \int_0^x
\cosh(\gamma(x - \xi)) \eta_i(\xi)\,d\xi$ (Section 4.1). -/
theorem hasDerivAt_resolventParticular {N : ℕ} (P : MASParams N) {γ : ℝ} (hγ : γ ≠ 0)
    {η : Fin N → ℝ → ℝ} (i : Fin N) (hη : Continuous (η i)) (x : ℝ) :
    HasDerivAt (resolventParticular P γ η i)
      (-(1 / P.α) * ∫ ξ in (0 : ℝ)..x, Real.cosh (γ * (x - ξ)) * η i ξ) x := by
  have hfun : resolventParticular P γ η i = fun y ↦ -(1 / (P.α * γ)) *
      (Real.sinh (γ * y) * (∫ ξ in (0 : ℝ)..y, Real.cosh (γ * ξ) * η i ξ) -
        Real.cosh (γ * y) * (∫ ξ in (0 : ℝ)..y, Real.sinh (γ * ξ) * η i ξ)) := by
    ext y; rw [resolventParticular_def, integral_sinh_sub_eq hη y]
  rw [hfun, integral_cosh_sub_eq hη x]
  refine ((((hasDerivAt_sinh_mul γ x).mul
      (hasDerivAt_integral_mul (continuous_cosh_mul γ) hη x)).sub
    ((hasDerivAt_cosh_mul γ x).mul
      (hasDerivAt_integral_mul (continuous_sinh_mul γ) hη x))).const_mul
    (-(1 / (P.α * γ)))).congr_deriv ?_
  have hα : P.α ≠ 0 := P.α_pos.ne'; field_simp [hα, hγ]; ring
theorem deriv_resolventParticular {N : ℕ} (P : MASParams N) {γ : ℝ} (hγ : γ ≠ 0)
    {η : Fin N → ℝ → ℝ} (i : Fin N) (hη : Continuous (η i)) (x : ℝ) :
    deriv (resolventParticular P γ η i) x =
      -(1 / P.α) * ∫ ξ in (0 : ℝ)..x, Real.cosh (γ * (x - ξ)) * η i ξ :=
  (hasDerivAt_resolventParticular P hγ i hη x).deriv

/-- Second derivative of the particular solution: $\Phi_{p,i}''(x) = \gamma^2 \Phi_{p,i}(x) -
\frac{1}{\alpha} \eta_i(x)$. -/
theorem hasDerivAt_deriv_resolventParticular {N : ℕ} (P : MASParams N) {γ : ℝ} (hγ : γ ≠ 0)
    {η : Fin N → ℝ → ℝ} (i : Fin N) (hη : Continuous (η i)) (x : ℝ) :
    HasDerivAt (deriv (resolventParticular P γ η i))
      (γ ^ 2 * resolventParticular P γ η i x - (1 / P.α) * η i x) x := by
  have hfun : deriv (resolventParticular P γ η i) = fun y ↦ -(1 / P.α) *
      (Real.cosh (γ * y) * (∫ ξ in (0 : ℝ)..y, Real.cosh (γ * ξ) * η i ξ) -
        Real.sinh (γ * y) * (∫ ξ in (0 : ℝ)..y, Real.sinh (γ * ξ) * η i ξ)) := by
    ext y; rw [deriv_resolventParticular P hγ i hη y, integral_cosh_sub_eq hη y]
  rw [hfun, resolventParticular_def, integral_sinh_sub_eq hη x]
  refine ((((hasDerivAt_cosh_mul γ x).mul
      (hasDerivAt_integral_mul (continuous_cosh_mul γ) hη x)).sub
    ((hasDerivAt_sinh_mul γ x).mul
      (hasDerivAt_integral_mul (continuous_sinh_mul γ) hη x))).const_mul
    (-(1 / P.α))).congr_deriv ?_
  have hcs : Real.cosh (γ * x) ^ 2 - Real.sinh (γ * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (γ * x)
  have hγdiv : γ ^ 2 * -(1 / (P.α * γ)) = -(1 / P.α) * γ := by
    have hα : P.α ≠ 0 := P.α_pos.ne'; field_simp [hα, hγ]
  rw [← mul_assoc (γ ^ 2), hγdiv]; linear_combination -(1 / P.α) * η i x * hcs
theorem deriv_deriv_resolventParticular {N : ℕ} (P : MASParams N) {γ : ℝ} (hγ : γ ≠ 0)
    {η : Fin N → ℝ → ℝ} (i : Fin N) (hη : Continuous (η i)) (x : ℝ) :
    deriv (deriv (resolventParticular P γ η i)) x =
      γ ^ 2 * resolventParticular P γ η i x - (1 / P.α) * η i x :=
  (hasDerivAt_deriv_resolventParticular P hγ i hη x).deriv
theorem hasDerivAt_resolventHomogeneous {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : HasDerivAt (resolventHomogeneous P γ η i)
      (resolventBoundaryCoeff P γ η i * (Real.cosh (γ * x) * γ)) x :=
  (hasDerivAt_sinh_mul γ x).const_mul (resolventBoundaryCoeff P γ η i)
theorem deriv_resolventHomogeneous {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : deriv (resolventHomogeneous P γ η i) x =
      resolventBoundaryCoeff P γ η i * (Real.cosh (γ * x) * γ) :=
  (hasDerivAt_resolventHomogeneous P γ η i x).deriv
theorem hasDerivAt_deriv_resolventHomogeneous {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : HasDerivAt (deriv (resolventHomogeneous P γ η i))
      (γ ^ 2 * resolventHomogeneous P γ η i x) x := by
  have hfun : deriv (resolventHomogeneous P γ η i) =
      fun y ↦ (resolventBoundaryCoeff P γ η i * γ) * Real.cosh (γ * y) := by
    ext y; rw [deriv_resolventHomogeneous]; ring
  rw [hfun]
  refine ((hasDerivAt_cosh_mul γ x).const_mul (resolventBoundaryCoeff P γ η i * γ)).congr_deriv ?_
  rw [resolventHomogeneous_def]; ring
theorem deriv_deriv_resolventHomogeneous {N : ℕ} [NeZero N] (P : MASParams N) (γ : ℝ)
    (η : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    deriv (deriv (resolventHomogeneous P γ η i)) x = γ ^ 2 * resolventHomogeneous P γ η i x :=
  (hasDerivAt_deriv_resolventHomogeneous P γ η i x).deriv

/-- Variation-of-parameters resolvent BVP theorem (Proposition 4.2 Step 2): for every
$\lambda_0 \ge 0$ and continuous $\eta : \mathrm{Fin}\;N \to \mathbb{R} \to \mathbb{R}$, $\Phi
:= \text{`resolventSolution P lam0 η`}$ belongs to $D(\mathcal{A})$, satisfies the resolvent
equation $\lambda_0 \Phi_i(x) - (\mathcal{A}\Phi)_i(x) = \eta_i(x)$ for all $x \in \mathbb{R}$,
and is the unique solution in $D(\mathcal{A})$ on $[0, 1]$. -/
theorem resolvent_bvp_unique_solution {N : ℕ} [NeZero N] (P : MASParams N) {lam0 : ℝ}
    (hlam0 : 0 ≤ lam0) {η : Fin N → ℝ → ℝ} (hη : ∀ i : Fin N, Continuous (η i)) :
    InOperatorDomain P (resolventSolution P lam0 η) ∧
      (∀ i : Fin N, ∀ x : ℝ,
        lam0 * resolventSolution P lam0 η i x -
          operatorA P (resolventSolution P lam0 η) i x = η i x) ∧
      (∀ Ψ : Fin N → ℝ → ℝ, InOperatorDomain P Ψ →
        (∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, lam0 * Ψ i x - operatorA P Ψ i x = η i x) →
        ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, Ψ i x = resolventSolution P lam0 η i x) := by
  let γ := resolventGamma P lam0
  have hγ_pos : 0 < γ := resolventGamma_pos P hlam0; have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hdiff_p : ∀ i, Differentiable ℝ (resolventParticular P γ η i) :=
    fun i x ↦ (hasDerivAt_resolventParticular P hγ_ne i (hη i) x).differentiableAt
  have hdiff_h : ∀ i, Differentiable ℝ (resolventHomogeneous P γ η i) :=
    fun i x ↦ (hasDerivAt_resolventHomogeneous P γ η i x).differentiableAt
  have hdiff_dp : ∀ i, Differentiable ℝ (deriv (resolventParticular P γ η i)) :=
    fun i x ↦ (hasDerivAt_deriv_resolventParticular P hγ_ne i (hη i) x).differentiableAt
  have hdiff_dh : ∀ i, Differentiable ℝ (deriv (resolventHomogeneous P γ η i)) :=
    fun i x ↦ (hasDerivAt_deriv_resolventHomogeneous P γ η i x).differentiableAt
  have hderiv_sol : ∀ i, deriv (resolventSolution P lam0 η i) =
      fun x ↦ deriv (resolventParticular P γ η i) x + deriv (resolventHomogeneous P γ η i) x :=
    fun i ↦ funext fun x ↦ deriv_add (hdiff_p i x) (hdiff_h i x)
  have hderiv2_sol : ∀ i, deriv (deriv (resolventSolution P lam0 η i)) =
      fun x ↦ γ ^ 2 * resolventSolution P lam0 η i x - (1 / P.α) * η i x := fun i ↦ by
    ext x
    rw [hderiv_sol i, deriv_fun_add (hdiff_dp i x) (hdiff_dh i x),
      deriv_deriv_resolventParticular P hγ_ne i (hη i) x,
      deriv_deriv_resolventHomogeneous P γ η i x, resolventSolution_def]; ring
  have hdiff_sol : ∀ i, Differentiable ℝ (resolventSolution P lam0 η i) :=
    fun i ↦ (hdiff_p i).add (hdiff_h i)
  have hderivWithin_sol : ∀ i, Set.EqOn (derivWithin (resolventSolution P lam0 η i) (Icc 0 1))
      (deriv (resolventSolution P lam0 η i)) (Icc 0 1) := fun i x hx ↦
    (hdiff_sol i x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hdiff2_sol : ∀ i, Differentiable ℝ (deriv (resolventSolution P lam0 η i)) :=
    fun i ↦ by rw [hderiv_sol i]; exact (hdiff_dp i).add (hdiff_dh i)
  have hdom : InOperatorDomain P (resolventSolution P lam0 η) := by
    refine ⟨fun i ↦ (hdiff_sol i).differentiableOn,
      fun i ↦ (hdiff2_sol i).differentiableOn.congr (hderivWithin_sol i),
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h2_eq : ∀ x ∈ Icc (0 : ℝ) 1,
          derivWithin (derivWithin (resolventSolution P lam0 η i) (Icc 0 1)) (Icc 0 1) x =
            deriv (deriv (resolventSolution P lam0 η i)) x := fun x hx ↦ by
        rw [derivWithin_congr (hderivWithin_sol i) (hderivWithin_sol i hx)]
        exact (hdiff2_sol i x).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one x hx)
      rw [show (deriv (deriv (resolventSolution P lam0 η i))) = fun x ↦
          γ ^ 2 * resolventSolution P lam0 η i x - (1 / P.α) * η i x from
        hderiv2_sol i] at h2_eq
      exact (((continuous_const.mul (hdiff_sol i).continuous).sub
        (continuous_const.mul (hη i))).continuousOn).congr h2_eq
    · rw [resolventSolution_def, resolventParticular_zero, resolventHomogeneous_zero, add_zero]
    · have hM := congrFun (resolventMatrix_mulVec_inv_mulVec P hγ_pos
        (fun j ↦ (boundaryCouplingMatrix P).mulVec (fun k ↦ resolventParticular P γ η k 1) j -
          deriv (resolventParticular P γ η j) 1)) i
      change (resolventMatrix P γ).mulVec (resolventBoundaryCoeff P γ η) i = _ at hM
      rw [resolventMatrix_mulVec_apply, boundaryCouplingMatrix_mulVec_apply] at hM
      rw [hderivWithin_sol i ⟨zero_le_one, le_rfl⟩, congrFun (hderiv_sol i) 1,
        deriv_resolventHomogeneous, resolventSolution_def, resolventSolution_def,
        resolventHomogeneous_def, resolventHomogeneous_def, mul_one]
      linarith
  have heq : ∀ i : Fin N, ∀ x : ℝ, lam0 * resolventSolution P lam0 η i x -
      operatorA P (resolventSolution P lam0 η) i x = η i x := fun i x ↦ by
    rw [operatorA_def, hderiv2_sol i]
    have hα : P.α ≠ 0 := P.α_pos.ne'
    have hγ2 : P.α * γ ^ 2 = P.lam + lam0 := alpha_mul_resolventGamma_sq P hlam0
    field_simp [hα]; linear_combination -resolventSolution P lam0 η i x * hγ2
  refine ⟨hdom, heq, fun Ψ hΨ hΨeq i x hx ↦ ?_⟩
  let Δ : Fin N → ℝ → ℝ := fun j y ↦ Ψ j y - resolventSolution P lam0 η j y
  have hΔ_dom : InOperatorDomain P Δ := hΨ.sub hdom
  have hΔ_eq : ∀ j : Fin N, ∀ y ∈ Ioo (0 : ℝ) 1, operatorA P Δ j y = lam0 * Δ j y :=
    fun j y hy ↦ by
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
      have hd1 : deriv (Δ j) =ᶠ[𝓝 y]
          fun z ↦ deriv (Ψ j) z - deriv (resolventSolution P lam0 η j) z := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hΨz : DifferentiableAt ℝ (Ψ j) z :=
          (hΨ.differentiable_x j z (Ioo_subset_Icc_self hz)).differentiableAt
            (Icc_mem_nhds hz.1 hz.2)
        exact deriv_sub hΨz (hdiff_sol j z)
      have hΨ'_y : DifferentiableAt ℝ (deriv (Ψ j)) y := by
        have hev : deriv (Ψ j) =ᶠ[𝓝 y] derivWithin (Ψ j) (Icc 0 1) := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          exact deriv_eq_derivWithin_Ioo hz
        exact ((hΨ.differentiable_xx j y (Ioo_subset_Icc_self hy)).differentiableAt
          hnhds).congr_of_eventuallyEq hev
      have hd2 : deriv (deriv (Δ j)) y =
          deriv (deriv (Ψ j)) y - deriv (deriv (resolventSolution P lam0 η j)) y := by
        rw [hd1.deriv_eq]; exact deriv_sub hΨ'_y (hdiff2_sol j y)
      have h1 := hΨeq j y (Ioo_subset_Icc_self hy); have h2 := heq j y
      rw [operatorA_def] at h1 h2 ⊢; dsimp only [Δ]; rw [hd2]; linarith
  have hinner_nonneg : 0 ≤ ∑ j : Fin N, ∫ y in (0 : ℝ)..1, operatorA P Δ j y * Δ j y :=
    Finset.sum_nonneg fun j _ ↦ by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun y hy ↦ by
        rw [hΔ_eq j y hy]; nlinarith [sq_nonneg (Δ j y)]
  have hdiss := (operatorA_dissipative P hΔ_dom).1
  have h1 := sum_integral_sq_nonneg (fun j ↦ deriv (Δ j))
  have h2 := sum_integral_sq_nonneg Δ
  have hi_d := single_integral_sq_le_sum (fun j ↦ deriv (Δ j)) i
  have hi_v := single_integral_sq_le_sum Δ i
  have htot_d : (∑ j : Fin N, ∫ y in (0 : ℝ)..1, deriv (Δ j) y ^ 2) ≤ 0 := by
    nlinarith [P.α_pos, P.lam_pos]
  have htot_v : (∑ j : Fin N, ∫ y in (0 : ℝ)..1, Δ j y ^ 2) ≤ 0 := by
    nlinarith [P.α_pos, P.lam_pos]
  have hderiv_int : (∫ y in (0 : ℝ)..1, derivWithin (Δ i) (Icc 0 1) y ^ 2) =
      ∫ y in (0 : ℝ)..1, deriv (Δ i) y ^ 2 :=
    intervalIntegral_eq_of_eqOn_Ioo fun y hy ↦ by rw [deriv_eq_derivWithin_Ioo hy]
  have hagmon := agmon_ineq_pointwise (hΔ_dom.differentiable_x i)
    (hΔ_dom.continuous_deriv i) (hΔ_dom.bc_left i) hx
  rw [hderiv_int] at hagmon
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Proposition 4.2 (Section 4.1): the spatial operator $\mathcal{A}$ on
$D(\mathcal{A})$ is $m$-dissipative — it is strictly dissipative on $D(\mathcal{A})$ (Step 1)
and for every $\lambda_0 \ge 0$ (in particular $\lambda_0 = 1$) and continuous right-hand side
$\eta$, the resolvent boundary-value problem $(\lambda_0 I - \mathcal{A})\Phi = \eta$ admits a
unique classical solution $\Phi \in D(\mathcal{A})$ on $[0, 1]$ (Step 2). -/
theorem prop_4_1_m_dissipative_generator {N : ℕ} [NeZero N] (P : MASParams N) :
    (∀ Φ : Fin N → ℝ → ℝ, InOperatorDomain P Φ →
      (∑ i : Fin N, ∫ x in (0 : ℝ)..1, operatorA P Φ i x * Φ i x) ≤
        -P.α * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, deriv (Φ i) x ^ 2) -
          P.lam * (∑ i : Fin N, ∫ x in (0 : ℝ)..1, Φ i x ^ 2)) ∧
    (∀ lam0 : ℝ, 0 ≤ lam0 → ∀ η : Fin N → ℝ → ℝ, (∀ i : Fin N, Continuous (η i)) →
      InOperatorDomain P (resolventSolution P lam0 η) ∧
        (∀ i : Fin N, ∀ x : ℝ,
          lam0 * resolventSolution P lam0 η i x -
            operatorA P (resolventSolution P lam0 η) i x = η i x)) :=
  ⟨fun _ hΦ ↦ (operatorA_dissipative P hΦ).1,
    fun _ hlam0 _ hη ↦ ⟨(resolvent_bvp_unique_solution P hlam0 hη).1,
      (resolvent_bvp_unique_solution P hlam0 hη).2.1⟩⟩

attribute [nolint defsWithUnderscore]
  operatorA resolventGamma resolventMatrix resolventDetFormula
  resolventParticular resolventBoundaryCoeff resolventHomogeneous resolventSolution

end Papers.arxiv_2605_19992

end
