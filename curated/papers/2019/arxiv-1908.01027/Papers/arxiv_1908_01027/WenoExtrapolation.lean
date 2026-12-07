module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted Half-Grid Ghost Reconstruction and Tan–Shu WENO Extrapolation

This module formalizes the one-dimensional shifted uniform mesh, third-order boundary Taylor
ghost-point reconstruction, Lagrange sub-stencil extrapolation polynomials, and the Tan–Shu
nonlinear WENO boundary extrapolation operator used in Section 3 of Weifeng Zhao and Juntao Huang,
*Boundary treatment of implicit-explicit Runge-Kutta method for hyperbolic systems with source
terms* (`arXiv:1908.01027v1`).

1. **Shifted uniform mesh and ghost nodes**: `halfGridNode` defines the half-shifted nodes
   $x_j = (j + 1/2)\,\Delta x$ for $j \in \mathbb{Z}$, bridging to
   `NumericalAnalysis.FiniteVolume.cellRightEdge`, evaluating ghost nodes $x_{-1}, x_{-2}$ and
   interior stencil nodes $x_0, x_1, x_2$, and recovering $x_N = 1 - \Delta x / 2$ when
   $(N + 1)\,\Delta x = 1$.
2. **Third-order boundary Taylor ghost reconstruction**: `boundaryTaylorGhost` reconstructs
   $\mathbb{R}^M$-valued ghost states from boundary derivative approximations of orders $3, 2, 1$
   and achieves $\mathcal{O}(\Delta x^3)$ accuracy (`isBigO_boundaryTaylorGhost_sub` and
   `isBigO_boundaryTaylorGhost_zero_sub`) on $C^3$ vector profiles.
3. **Lagrange sub-stencil polynomials on $S_3 = \{x_0, x_1, x_2\}$**: `wenoExtrapStencilSet` and
   `wenoExtrapPoly` build $p_0, p_1, p_2$ via `Lagrange.interpolate`, proving nodal interpolation,
   degree bounds, explicit polynomial expansions, and closed-form boundary derivative evaluations
   $\frac{\mathrm{d}^k p_r}{\mathrm{d}x^k}(0)$ for $r \in \{0, 1, 2\}$ and $k \in \{0, 1, 2\}$.
4. **Tan–Shu WENO extrapolation weights, smoothness indicators, and $(3 - k)$-th order accuracy**:
   `wenoExtrapLinearWeight`, `wenoExtrapBeta` (defined via the interval integral over
   $[x_{-1}, x_0]$), `wenoExtrapAlpha`, `wenoExtrapWeight`, `linearExtrapDeriv`, and
   `wenoExtrapDeriv`, with closed-form smoothness indicators, partition of unity, asymptotic weight
   estimates $\omega_0 = \mathcal{O}(\Delta x^2)$ and $\omega_1 = \mathcal{O}(\Delta x)$,
   $(3 - k)$-th order derivative extrapolation accuracy (`isBigO_wenoExtrapDeriv_sub`), and
   non-oscillatory jump suppression on `![0, 0, 1]`.

## Main declarations

* `Papers.arxiv_1908_01027.halfGridNode`, `Papers.arxiv_1908_01027.halfGridNode_eq_cellRightEdge`,
  `halfGridNode_strictMono`, `halfGridNode_injective`,
  `Papers.arxiv_1908_01027.halfGridNode_eq_one_sub_half`,
  `Papers.arxiv_1908_01027.halfGridNode_nat_eq_one_sub_half`.
* `Papers.arxiv_1908_01027.boundaryTaylorGhost`,
  `Papers.arxiv_1908_01027.boundaryTaylorGhost_eq_taylorWithinEval`,
  `Papers.arxiv_1908_01027.isBigO_boundaryTaylorGhost_sub`,
  `Papers.arxiv_1908_01027.isBigO_boundaryTaylorGhost_zero_sub`.
* `Papers.arxiv_1908_01027.wenoExtrapStencilSet`, `Papers.arxiv_1908_01027.wenoExtrapPoly`,
  `Papers.arxiv_1908_01027.eval_wenoExtrapPoly_at_node`,
  `natDegree_wenoExtrapPoly_le`, `wenoExtrapPoly_zero`,
  `Papers.arxiv_1908_01027.wenoExtrapPoly_one`, `Papers.arxiv_1908_01027.wenoExtrapPoly_two`,
  `Papers.arxiv_1908_01027.eval_zero_wenoExtrapPoly_zero`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_one_wenoExtrapPoly_zero`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_two_wenoExtrapPoly_zero`,
  `Papers.arxiv_1908_01027.eval_zero_wenoExtrapPoly_one`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_one_wenoExtrapPoly_one`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_two_wenoExtrapPoly_one`,
  `Papers.arxiv_1908_01027.eval_zero_wenoExtrapPoly_two`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_one_wenoExtrapPoly_two`,
  `Papers.arxiv_1908_01027.eval_zero_deriv_two_wenoExtrapPoly_two`.
* `wenoExtrapLinearWeight`, `sum_wenoExtrapLinearWeight`,
  `Papers.arxiv_1908_01027.wenoExtrapLinearWeight_pos`, `Papers.arxiv_1908_01027.wenoExtrapBeta`,
  `Papers.arxiv_1908_01027.wenoExtrapBeta_zero`, `Papers.arxiv_1908_01027.wenoExtrapBeta_one`,
  `Papers.arxiv_1908_01027.wenoExtrapBeta_two`, `Papers.arxiv_1908_01027.wenoExtrapBeta_nonneg`,
  `Papers.arxiv_1908_01027.wenoExtrapAlpha`, `Papers.arxiv_1908_01027.wenoExtrapWeight`,
  `sum_wenoExtrapWeight`, `wenoExtrapWeight_two_eq_one_sub`,
  `Papers.arxiv_1908_01027.linearExtrapDeriv`, `Papers.arxiv_1908_01027.wenoExtrapDeriv`,
  `isBigO_wenoExtrapWeight_zero`, `isBigO_wenoExtrapWeight_one`,
  `Papers.arxiv_1908_01027.isBigO_linearExtrapDeriv_sub`,
  `Papers.arxiv_1908_01027.isBigO_linearExtrapDeriv_zero_sub`,
  `Papers.arxiv_1908_01027.isBigO_linearExtrapDeriv_one_sub`,
  `Papers.arxiv_1908_01027.isBigO_linearExtrapDeriv_two_sub`,
  `Papers.arxiv_1908_01027.isBigO_wenoExtrapDeriv_sub`,
  `Papers.arxiv_1908_01027.isBigO_wenoExtrapDeriv_zero_sub`,
  `Papers.arxiv_1908_01027.isBigO_wenoExtrapDeriv_one_sub`,
  `Papers.arxiv_1908_01027.isBigO_wenoExtrapDeriv_two_sub`,
  `Papers.arxiv_1908_01027.wenoExtrapWeight_step_two_lt`,
  `Papers.arxiv_1908_01027.wenoExtrapWeight_step_one_gt`,
  `Papers.arxiv_1908_01027.wenoExtrapDeriv_step_ne_linearExtrapDeriv`.

## Source correspondence

`BC_HRS.tex` (`arXiv:1908.01027v1`, Section 3):
* Subsection 3.1, mesh Eq. (3.1): `halfGridNode`,
  `halfGridNode_eq_cellRightEdge`, `halfGridNode_strictMono`, `halfGridNode_injective`,
  `halfGridNode_eq_one_sub_half`, `halfGridNode_nat_eq_one_sub_half`.
* Subsection 3.1, ghost Taylor expansions Eqs. (3.2) and (3.3):
  `boundaryTaylorGhost`, `boundaryTaylorGhost_zero`, `boundaryTaylorGhost_eq_taylorWithinEval`,
  `isBigO_boundaryTaylorGhost_sub`, `isBigO_boundaryTaylorGhost_zero_sub`.
* Subsection 3.3, Lagrange sub-stencils on $S_3 = \{x_0, x_1, x_2\}$ and WENO
  extrapolation Eq. (3.11): `wenoExtrapStencilSet`, `wenoExtrapPoly`,
  `wenoExtrapLinearWeight`, `wenoExtrapBeta`, `wenoExtrapAlpha`, `wenoExtrapWeight`,
  `linearExtrapDeriv`, `wenoExtrapDeriv`, `isBigO_wenoExtrapWeight_zero`,
  `isBigO_wenoExtrapWeight_one`, `isBigO_linearExtrapDeriv_sub`, `isBigO_wenoExtrapDeriv_sub`.
-/

public section

namespace Papers.arxiv_1908_01027

open Filter Set
open scoped Asymptotics Polynomial Topology

private lemma fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp

/-! ### 1. Shifted Uniform Half-Grid Mesh and Ghost Nodes -/

section HalfGridMesh

/-- Half-shifted uniform 1D grid node $x_j = (j + 1/2)\,\Delta x$ for integer index
$j \in \mathbb{Z}$ and mesh spacing `dx`. Indices $j \ge 0$ lie in $(0, \infty)$ when
$\Delta x > 0$, whereas $j = -1, -2$ index the left-boundary ghost points outside $x = 0$. -/
noncomputable def halfGridNode (dx : ℝ) (j : ℤ) : ℝ := ((j : ℝ) + 1 / 2) * dx

theorem halfGridNode_def (dx : ℝ) (j : ℤ) : halfGridNode dx j = ((j : ℝ) + 1 / 2) * dx := by rfl

@[grind =] theorem halfGridNode_apply (dx : ℝ) (j : ℤ) :
    halfGridNode dx j = ((j : ℝ) + 1 / 2) * dx := by rfl

@[simp, grind =] theorem halfGridNode_zero (dx : ℝ) : halfGridNode dx 0 = dx / 2 := by
  rw [halfGridNode_def]; ring

@[simp, grind =] theorem halfGridNode_neg_one (dx : ℝ) : halfGridNode dx (-1) = -(dx / 2) := by
  rw [halfGridNode_def]; push_cast; ring

@[simp, grind =] theorem halfGridNode_neg_two (dx : ℝ) :
    halfGridNode dx (-2) = -(3 / 2 * dx) := by
  rw [halfGridNode_def]; push_cast; ring

@[simp, grind =] theorem halfGridNode_one (dx : ℝ) : halfGridNode dx 1 = 3 / 2 * dx := by
  rw [halfGridNode_def]; push_cast; ring

@[simp, grind =] theorem halfGridNode_two (dx : ℝ) : halfGridNode dx 2 = 5 / 2 * dx := by
  rw [halfGridNode_def]; push_cast; ring

@[simp, grind =] theorem halfGridNode_zero_dx (j : ℤ) : halfGridNode 0 j = 0 := by
  rw [halfGridNode_def, mul_zero]

/-- Bridge identifying `halfGridNode` with `NumericalAnalysis.FiniteVolume.cellRightEdge`. -/
theorem halfGridNode_eq_cellRightEdge (dx : ℝ) (j : ℤ) :
    halfGridNode dx j = NumericalAnalysis.FiniteVolume.cellRightEdge dx j := by
  rw [halfGridNode_def, NumericalAnalysis.FiniteVolume.cellRightEdge_def]

/-- Shifting the grid index by $1$ advances `halfGridNode` by `dx`. -/
theorem halfGridNode_add_one (dx : ℝ) (j : ℤ) :
    halfGridNode dx (j + 1) = halfGridNode dx j + dx := by
  rw [halfGridNode_def, halfGridNode_def, Int.cast_add, Int.cast_one]; ring

/-- Difference formula $x_i - x_j = (i - j)\,\Delta x$ between two half-grid nodes. -/
theorem halfGridNode_sub (dx : ℝ) (i j : ℤ) :
    halfGridNode dx i - halfGridNode dx j = ((i : ℝ) - (j : ℝ)) * dx := by
  rw [halfGridNode_def, halfGridNode_def]; ring

/-- For positive mesh spacing $\Delta x > 0$, `halfGridNode dx` is strictly increasing on
$\mathbb{Z}$. -/
theorem halfGridNode_strictMono {dx : ℝ} (hdx : 0 < dx) : StrictMono (halfGridNode dx) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Int.cast_lt.mpr hij
  rw [halfGridNode_def, halfGridNode_def]
  exact mul_lt_mul_of_pos_right (by linarith) hdx

/-- For nonzero mesh spacing $\Delta x \neq 0$, `halfGridNode dx` is injective on $\mathbb{Z}$. -/
theorem halfGridNode_injective {dx : ℝ} (hdx : dx ≠ 0) : Function.Injective (halfGridNode dx) := by
  intro i j hij
  have hsub : ((i : ℝ) - (j : ℝ)) * dx = 0 := by rw [← halfGridNode_sub, hij, sub_self]
  exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdx))

/-- For $\Delta x > 0$ and $j \ge 0$, the interior node $x_j$ is strictly positive. -/
theorem halfGridNode_pos_of_nonneg {dx : ℝ} (hdx : 0 < dx) {j : ℤ} (hj : 0 ≤ j) :
    0 < halfGridNode dx j := by
  have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  rw [halfGridNode_def]; exact mul_pos (by linarith) hdx

/-- For $\Delta x > 0$ and $j < 0$, the ghost node $x_j$ lies strictly to the left of $0$. -/
theorem halfGridNode_neg_of_neg {dx : ℝ} (hdx : 0 < dx) {j : ℤ} (hj : j < 0) :
    halfGridNode dx j < 0 := by
  have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
  rw [halfGridNode_def]; exact mul_neg_of_neg_of_pos (by linarith) hdx

/-- Rightmost interior node identity on $\mathbb{Z}$: when $(N + 1)\,\Delta x = 1$,
$x_N = 1 - \Delta x / 2$. -/
theorem halfGridNode_eq_one_sub_half {dx : ℝ} {N : ℤ} (hN : ((N : ℝ) + 1) * dx = 1) :
    halfGridNode dx N = 1 - dx / 2 := by
  rw [halfGridNode_def]; linarith

/-- Rightmost interior node identity on $\mathbb{N}$: when $(N + 1)\,\Delta x = 1$, the $N$-th
half-grid node satisfies $x_N = 1 - \Delta x / 2$. -/
theorem halfGridNode_nat_eq_one_sub_half {dx : ℝ} {N : ℕ} (hN : ((N : ℝ) + 1) * dx = 1) :
    halfGridNode dx N = 1 - dx / 2 := by
  rw [halfGridNode_def, Int.cast_natCast]; linarith

end HalfGridMesh

/-! ### 2. Third-Order Boundary Taylor Ghost Reconstruction -/

section BoundaryTaylorGhost

/-- Quadratic Taylor ghost-point reconstruction around boundary location `xb` evaluated at `x`,
given approximations `d0`, `d1`, `d2` in $\mathbb{R}^M$ to the boundary value and its first two
spatial derivatives: $d_0 + (x - x_b)\,d_1 + \frac{(x - x_b)^2}{2}\,d_2$. -/
noncomputable def boundaryTaylorGhost {M : ℕ} (xb x : ℝ) (d0 d1 d2 : Fin M → ℝ) : Fin M → ℝ :=
  d0 + (x - xb) • d1 + ((x - xb) ^ 2 / 2) • d2

theorem boundaryTaylorGhost_def {M : ℕ} (xb x : ℝ) (d0 d1 d2 : Fin M → ℝ) :
    boundaryTaylorGhost xb x d0 d1 d2 = d0 + (x - xb) • d1 + ((x - xb) ^ 2 / 2) • d2 := by rfl

@[simp, grind =]
theorem boundaryTaylorGhost_apply {M : ℕ} (xb x : ℝ) (d0 d1 d2 : Fin M → ℝ) (m : Fin M) :
    boundaryTaylorGhost xb x d0 d1 d2 m =
      d0 m + (x - xb) * d1 m + (x - xb) ^ 2 / 2 * d2 m := by
  simp [boundaryTaylorGhost]

@[simp, grind =]
theorem boundaryTaylorGhost_self {M : ℕ} (xb : ℝ) (d0 d1 d2 : Fin M → ℝ) :
    boundaryTaylorGhost xb xb d0 d1 d2 = d0 := by ext m; simp

/-- Specialization of `boundaryTaylorGhost` to the left boundary $x_b = 0$:
$d_0 + x\,d_1 + \frac{x^2}{2}\,d_2$. -/
theorem boundaryTaylorGhost_zero {M : ℕ} (x : ℝ) (d0 d1 d2 : Fin M → ℝ) :
    boundaryTaylorGhost 0 x d0 d1 d2 = d0 + x • d1 + (x ^ 2 / 2) • d2 := by
  rw [boundaryTaylorGhost_def, sub_zero]

/-- Evaluating `boundaryTaylorGhost` on the exact boundary jet
`(U xb, deriv U xb, iteratedDeriv 2 U xb)` coincides with Mathlib's second-order Taylor polynomial
`taylorWithinEval U 2 Set.univ xb x`. -/
theorem boundaryTaylorGhost_eq_taylorWithinEval {M : ℕ} (U : ℝ → Fin M → ℝ) (xb x : ℝ) :
    boundaryTaylorGhost xb x (U xb) (deriv U xb) (iteratedDeriv 2 U xb) =
      taylorWithinEval U 2 Set.univ xb x := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ext m
  simp only [boundaryTaylorGhost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
  push_cast; ring

private lemma isBigO_smul_const_right {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {f g : α → ℝ} (hf : f =O[l] g) (v : E) :
    (fun a ↦ f a • v) =O[l] g := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound (C * ‖v‖) (hC.mono fun a ha ↦ ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg v)).trans_eq (by ring)

/-- Third-order accuracy of `boundaryTaylorGhost` around an arbitrary boundary location `xb`:
if $U : \mathbb{R} \to \mathbb{R}^M$ is $C^3$ and `U0`, `U1`, `U2` approximate $U(x_b)$,
$U'(x_b)$, $U''(x_b)$ to orders $\mathcal{O}(\Delta x^3)$, $\mathcal{O}(\Delta x^2)$,
$\mathcal{O}(\Delta x)$ as $\Delta x \to 0^+$, then reconstructing at $x_b + x_j$ achieves
$\mathcal{O}(\Delta x^3)$ accuracy. -/
theorem isBigO_boundaryTaylorGhost_sub {M : ℕ} {U : ℝ → Fin M → ℝ} (hU : ContDiff ℝ 3 U)
    (xb : ℝ) (j : ℤ) {U0 U1 U2 : ℝ → Fin M → ℝ}
    (hU0 : (fun dx ↦ U0 dx - U xb) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3))
    (hU1 : (fun dx ↦ U1 dx - deriv U xb) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2))
    (hU2 : (fun dx ↦ U2 dx - iteratedDeriv 2 U xb) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx)) :
    (fun dx ↦ boundaryTaylorGhost xb (xb + halfGridNode dx j) (U0 dx) (U1 dx) (U2 dx) -
        U (xb + halfGridNode dx j))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let c : ℝ := (j : ℝ) + 1 / 2
  have htay_x : (fun y : ℝ ↦ taylorWithinEval U 2 Set.univ xb y - U y) =O[𝓝 xb]
      (fun y : ℝ ↦ (y - xb) ^ 3) := by
    have hlo := (taylor_isLittleO_univ hU (x₀ := xb)).isBigO
    have hrem : (fun y : ℝ ↦ (((3 : ℕ).factorial : ℝ)⁻¹ * (y - xb) ^ 3) •
        iteratedDeriv 3 U xb) =O[𝓝 xb] (fun y : ℝ ↦ (y - xb) ^ 3) :=
      isBigO_smul_const_right ((Asymptotics.isBigO_refl _ _).const_mul_left _) _
    refine (hlo.add hrem).neg_left.congr_left fun y ↦ ?_
    rw [show (3 : ℕ) = 2 + 1 from rfl, taylorWithinEval_succ, iteratedDerivWithin_univ]
    ext m
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.factorial]
    push_cast; ring
  have htend : Tendsto (fun dx : ℝ ↦ xb + halfGridNode dx j) l (𝓝 xb) := by
    have hcont : Continuous (fun dx : ℝ ↦ xb + ((j : ℝ) + 1 / 2) * dx) := by fun_prop
    have ht0 : Tendsto (fun dx : ℝ ↦ xb + halfGridNode dx j) (𝓝 0) (𝓝 xb) := by
      simpa [halfGridNode_def] using hcont.tendsto 0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hpow3 : (fun dx : ℝ ↦ (xb + halfGridNode dx j - xb) ^ 3) =O[l] (fun dx : ℝ ↦ dx ^ 3) := by
    rw [show (fun dx : ℝ ↦ (xb + halfGridNode dx j - xb) ^ 3) = fun dx ↦ c ^ 3 * dx ^ 3 by
      ext dx; rw [add_sub_cancel_left, halfGridNode_def, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have hexact : (fun dx : ℝ ↦ boundaryTaylorGhost xb (xb + halfGridNode dx j)
      (U xb) (deriv U xb) (iteratedDeriv 2 U xb) - U (xb + halfGridNode dx j))
      =O[l] (fun dx : ℝ ↦ dx ^ 3) := by
    refine ((htay_x.comp_tendsto htend).trans hpow3).congr_left fun dx ↦ ?_
    dsimp only [Function.comp_apply]; rw [boundaryTaylorGhost_eq_taylorWithinEval]
  have hnode1 : (fun dx : ℝ ↦ halfGridNode dx j) =O[l] (fun dx : ℝ ↦ dx) := by
    change (fun dx : ℝ ↦ c * dx) =O[l] (fun dx : ℝ ↦ dx)
    exact (Asymptotics.isBigO_refl _ _).const_mul_left c
  have hnode2 : (fun dx : ℝ ↦ (halfGridNode dx j) ^ 2 / 2) =O[l] (fun dx : ℝ ↦ dx ^ 2) := by
    rw [show (fun dx : ℝ ↦ (halfGridNode dx j) ^ 2 / 2) = fun dx ↦ (c ^ 2 / 2) * dx ^ 2 by
      ext dx; rw [halfGridNode_def]; ring]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  have h1 := (hnode1.smul hU1).congr_right fun dx ↦ (by ring : dx * dx ^ 2 = dx ^ 3)
  have h2 := (hnode2.smul hU2).congr_right fun dx ↦ (by ring : dx ^ 2 * dx = dx ^ 3)
  refine (((hU0.add h1).add h2).add hexact).congr_left fun dx ↦ ?_
  ext m
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, boundaryTaylorGhost_apply,
    add_sub_cancel_left]
  ring

/-- Left-boundary ($x_b = 0$) specialization of `isBigO_boundaryTaylorGhost_sub`, directly covering
ghost nodes $j = -1$ and $j = -2$. -/
theorem isBigO_boundaryTaylorGhost_zero_sub {M : ℕ} {U : ℝ → Fin M → ℝ} (hU : ContDiff ℝ 3 U)
    (j : ℤ) {U0 U1 U2 : ℝ → Fin M → ℝ}
    (hU0 : (fun dx ↦ U0 dx - U 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3))
    (hU1 : (fun dx ↦ U1 dx - deriv U 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2))
    (hU2 : (fun dx ↦ U2 dx - iteratedDeriv 2 U 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx)) :
    (fun dx ↦ boundaryTaylorGhost 0 (halfGridNode dx j) (U0 dx) (U1 dx) (U2 dx) -
        U (halfGridNode dx j))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3) := by
  simpa only [zero_add] using isBigO_boundaryTaylorGhost_sub hU 0 j hU0 hU1 hU2

end BoundaryTaylorGhost

/-! ### 3. Lagrange Sub-Stencil Polynomials on $S_3 = \{x_0, x_1, x_2\}$ -/

section LagrangeSubStencils

/-- Index prefix $\{0, \dots, r\} \subseteq \mathrm{Fin}\,3$ defining the $r$-th sub-stencil of
$S_3 = \{x_0, x_1, x_2\}$ for $r \in \mathrm{Fin}\,3$. -/
def wenoExtrapStencilSet (r : Fin 3) : Finset (Fin 3) := Finset.univ.filter (· ≤ r)

theorem wenoExtrapStencilSet_def (r : Fin 3) :
    wenoExtrapStencilSet r = Finset.univ.filter (· ≤ r) := by rfl

@[simp, grind =] theorem mem_wenoExtrapStencilSet {r j : Fin 3} :
    j ∈ wenoExtrapStencilSet r ↔ j ≤ r := by simp [wenoExtrapStencilSet]

theorem wenoExtrapStencilSet_zero : wenoExtrapStencilSet 0 = {0} := by decide
theorem wenoExtrapStencilSet_one : wenoExtrapStencilSet 1 = {0, 1} := by decide
theorem wenoExtrapStencilSet_two : wenoExtrapStencilSet 2 = {0, 1, 2} := by decide

@[simp, grind =] theorem card_wenoExtrapStencilSet (r : Fin 3) :
    (wenoExtrapStencilSet r).card = r.1 + 1 := by fin_cases r <;> decide

/-- Lagrange interpolating polynomial $p_r(x)$ of degree at most $r$ constructed on the half-grid
nodes $\{x_0, \dots, x_r\} \subseteq S_3 = \{x_0, x_1, x_2\}$ from nodal values `v : Fin 3 → ℝ`. -/
noncomputable def wenoExtrapPoly (dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) : ℝ[X] :=
  Lagrange.interpolate (wenoExtrapStencilSet r) (fun i : Fin 3 ↦ halfGridNode dx i) v

theorem wenoExtrapPoly_def (dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    wenoExtrapPoly dx v r =
      Lagrange.interpolate (wenoExtrapStencilSet r) (fun i : Fin 3 ↦ halfGridNode dx i) v := by rfl

private lemma halfGridNode_fin_injective {dx : ℝ} (hdx : dx ≠ 0) :
    Function.Injective (fun i : Fin 3 ↦ halfGridNode dx i) := fun _ _ hij ↦
  Fin.ext (Int.ofNat.inj (halfGridNode_injective hdx hij))

/-- Nodal interpolation property: for $\Delta x \neq 0$ and $j \le r$, the sub-stencil polynomial
$p_r$ evaluates to $v_j$ at $x_j$. -/
theorem eval_wenoExtrapPoly_at_node {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) {r j : Fin 3}
    (hj : j ≤ r) :
    (wenoExtrapPoly dx v r).eval (halfGridNode dx j) = v j := by
  rw [wenoExtrapPoly_def]
  exact Lagrange.eval_interpolate_at_node v (halfGridNode_fin_injective hdx).injOn
    (mem_wenoExtrapStencilSet.mpr hj)

/-- Degree bound $\deg(p_r) \le r$ for every mesh width `dx`, nodal vector `v`, and stencil index
`r : Fin 3`. -/
theorem natDegree_wenoExtrapPoly_le (dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    (wenoExtrapPoly dx v r).natDegree ≤ r.1 := by
  by_cases hdx : dx = 0
  · subst hdx
    rw [wenoExtrapPoly_def, Lagrange.interpolate_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rcases eq_or_ne r 0 with rfl | hr
    · rw [wenoExtrapStencilSet_zero, Finset.mem_singleton] at hi; subst hi
      rw [wenoExtrapStencilSet_zero, Lagrange.basis_singleton, mul_one]
      exact (Polynomial.natDegree_C _).le
    · have hj_ex : ∃ j, j ∈ (wenoExtrapStencilSet r).erase i := by
        rcases fin3_cases r with rfl | rfl | rfl
        · exact absurd rfl hr
        · rcases fin3_cases i with rfl | rfl | rfl
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · simp at hi
        · rcases fin3_cases i with rfl | rfl | rfl
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
      obtain ⟨j, hj⟩ := hj_ex
      have hb0 : Lagrange.basis (wenoExtrapStencilSet r)
          (fun k : Fin 3 ↦ halfGridNode 0 k) i = 0 := by
        rw [Lagrange.basis, Finset.prod_eq_zero hj]; simp [Lagrange.basisDivisor]
      rw [hb0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · rw [wenoExtrapPoly_def]
    have hdeg := Lagrange.degree_interpolate_le v
      ((halfGridNode_fin_injective hdx).injOn (s := wenoExtrapStencilSet r))
    rw [card_wenoExtrapStencilSet, Nat.add_sub_cancel] at hdeg
    exact Polynomial.natDegree_le_of_degree_le hdeg

/-- Explicit constant polynomial $p_0(x) = v_0$. -/
theorem wenoExtrapPoly_zero (dx : ℝ) (v : Fin 3 → ℝ) :
    wenoExtrapPoly dx v 0 = Polynomial.C (v 0) := by
  rw [wenoExtrapPoly_def, wenoExtrapStencilSet_zero, Lagrange.interpolate_singleton]

/-- Explicit affine polynomial $p_1(x) = (\frac{3}{2} v_0 - \frac{1}{2} v_1) +
\frac{v_1 - v_0}{\Delta x}\,x$ for $\Delta x \neq 0$. -/
theorem wenoExtrapPoly_one {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    wenoExtrapPoly dx v 1 =
      Polynomial.C (3 / 2 * v 0 - 1 / 2 * v 1) +
        Polynomial.C ((v 1 - v 0) / dx) * Polynomial.X := by
  symm; rw [wenoExtrapPoly_def]
  refine Lagrange.eq_interpolate_of_eval_eq v (halfGridNode_fin_injective hdx).injOn ?_ ?_
  · rw [card_wenoExtrapStencilSet]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_of_le ?_))
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C _).trans_le (Nat.zero_le _)) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  · intro i hi
    rcases Finset.mem_insert.mp (wenoExtrapStencilSet_one ▸ hi) with rfl | hi'
    · simp only [Fin.val_zero, Nat.cast_zero, halfGridNode_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; ring
    · rw [Finset.mem_singleton.mp hi']
      simp only [Fin.val_one, Nat.cast_one, halfGridNode_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; ring

/-- Explicit quadratic polynomial
$p_2(x) = (\frac{15}{8} v_0 - \frac{5}{4} v_1 + \frac{3}{8} v_2) +
\frac{-2 v_0 + 3 v_1 - v_2}{\Delta x}\,x + \frac{v_0 - 2 v_1 + v_2}{2\,\Delta x^2}\,x^2$
for $\Delta x \neq 0$. -/
theorem wenoExtrapPoly_two {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    wenoExtrapPoly dx v 2 =
      Polynomial.C (15 / 8 * v 0 - 5 / 4 * v 1 + 3 / 8 * v 2) +
        Polynomial.C ((-2 * v 0 + 3 * v 1 - v 2) / dx) * Polynomial.X +
        Polynomial.C ((v 0 - 2 * v 1 + v 2) / (2 * dx ^ 2)) * Polynomial.X ^ 2 := by
  symm; rw [wenoExtrapPoly_def]
  refine Lagrange.eq_interpolate_of_eval_eq v (halfGridNode_fin_injective hdx).injOn ?_ ?_
  · rw [card_wenoExtrapStencilSet]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_of_le ?_))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C _).trans_le (Nat.zero_le _)) ?_)
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
    · exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2)
  · intro i _
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, halfGridNode_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; ring
    · simp only [Fin.val_one, Nat.cast_one, halfGridNode_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; ring
    · have h2 : (((2 : Fin 3) : ℕ) : ℤ) = 2 := by rfl
      simp only [h2, halfGridNode_two, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      field_simp; ring

private lemma derivative_wenoExtrapPoly_two {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    Polynomial.derivative (wenoExtrapPoly dx v 2) =
      Polynomial.C ((-2 * v 0 + 3 * v 1 - v 2) / dx) +
        Polynomial.C ((v 0 - 2 * v 1 + v 2) / dx ^ 2) * Polynomial.X := by
  rw [wenoExtrapPoly_two hdx]; ext n
  rcases n with _ | _ | n
  · simp
  · simp; field_simp; ring
  · simp [Polynomial.coeff_one]

/-- Boundary value $p_0(0) = v_0$. -/
@[grind =] theorem eval_zero_wenoExtrapPoly_zero (dx : ℝ) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[0] (wenoExtrapPoly dx v 0)).eval 0 = v 0 := by
  simp [wenoExtrapPoly_zero]

/-- First derivative $p_0'(0) = 0$. -/
@[grind =] theorem eval_zero_deriv_one_wenoExtrapPoly_zero (dx : ℝ) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[1] (wenoExtrapPoly dx v 0)).eval 0 = 0 := by
  simp [wenoExtrapPoly_zero]

/-- Second derivative $p_0''(0) = 0$. -/
@[grind =] theorem eval_zero_deriv_two_wenoExtrapPoly_zero (dx : ℝ) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[2] (wenoExtrapPoly dx v 0)).eval 0 = 0 := by
  simp [wenoExtrapPoly_zero]

/-- Boundary value $p_1(0) = \frac{3}{2} v_0 - \frac{1}{2} v_1$ for $\Delta x \neq 0$. -/
theorem eval_zero_wenoExtrapPoly_one {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[0] (wenoExtrapPoly dx v 1)).eval 0 =
      (3 / 2) * v 0 - (1 / 2) * v 1 := by
  simp [wenoExtrapPoly_one hdx]

/-- First derivative $p_1'(0) = \frac{v_1 - v_0}{\Delta x}$ for $\Delta x \neq 0$. -/
theorem eval_zero_deriv_one_wenoExtrapPoly_one {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[1] (wenoExtrapPoly dx v 1)).eval 0 = (v 1 - v 0) / dx := by
  simp [wenoExtrapPoly_one hdx]

/-- Second derivative $p_1''(0) = 0$. -/
@[grind =] theorem eval_zero_deriv_two_wenoExtrapPoly_one (dx : ℝ) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[2] (wenoExtrapPoly dx v 1)).eval 0 = 0 := by
  have hdeg : (wenoExtrapPoly dx v 1).natDegree < 2 :=
    Nat.lt_succ_of_le (natDegree_wenoExtrapPoly_le dx v 1)
  rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero]

/-- Boundary value $p_2(0) = \frac{15}{8} v_0 - \frac{5}{4} v_1 + \frac{3}{8} v_2$ for
$\Delta x \neq 0$. -/
theorem eval_zero_wenoExtrapPoly_two {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[0] (wenoExtrapPoly dx v 2)).eval 0 =
      (15 / 8) * v 0 - (5 / 4) * v 1 + (3 / 8) * v 2 := by
  simp [wenoExtrapPoly_two hdx]

/-- First derivative $p_2'(0) = \frac{-2 v_0 + 3 v_1 - v_2}{\Delta x}$ for $\Delta x \neq 0$. -/
theorem eval_zero_deriv_one_wenoExtrapPoly_two {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[1] (wenoExtrapPoly dx v 2)).eval 0 =
      (-2 * v 0 + 3 * v 1 - v 2) / dx := by
  simp [derivative_wenoExtrapPoly_two hdx]

/-- Second derivative $p_2''(0) = \frac{v_0 - 2 v_1 + v_2}{\Delta x^2}$ for $\Delta x \neq 0$. -/
theorem eval_zero_deriv_two_wenoExtrapPoly_two {dx : ℝ} (hdx : dx ≠ 0) (v : Fin 3 → ℝ) :
    (Polynomial.derivative^[2] (wenoExtrapPoly dx v 2)).eval 0 =
      (v 0 - 2 * v 1 + v 2) / dx ^ 2 := by
  simp [Function.iterate_succ, derivative_wenoExtrapPoly_two hdx]

end LagrangeSubStencils

/-! ### 4. Tan–Shu WENO Extrapolation Weights, Smoothness Indicators, and Accuracy -/

section TanShuWenoExtrapolation

/-- Tan–Shu linear sub-stencil weights $(d_0, d_1, d_2) = (\Delta x^2, \Delta x,
1 - \Delta x - \Delta x^2)$ for boundary extrapolation from $S_3 = \{x_0, x_1, x_2\}$. -/
def wenoExtrapLinearWeight (dx : ℝ) (r : Fin 3) : ℝ :=
  if r = 0 then dx ^ 2 else if r = 1 then dx else 1 - dx - dx ^ 2

theorem wenoExtrapLinearWeight_def (dx : ℝ) (r : Fin 3) :
    wenoExtrapLinearWeight dx r =
      if r = 0 then dx ^ 2 else if r = 1 then dx else 1 - dx - dx ^ 2 := by rfl

@[simp, grind =] theorem wenoExtrapLinearWeight_zero (dx : ℝ) :
    wenoExtrapLinearWeight dx 0 = dx ^ 2 := by rfl
@[simp, grind =] theorem wenoExtrapLinearWeight_one (dx : ℝ) :
    wenoExtrapLinearWeight dx 1 = dx := by rfl
@[simp, grind =] theorem wenoExtrapLinearWeight_two (dx : ℝ) :
    wenoExtrapLinearWeight dx 2 = 1 - dx - dx ^ 2 := by rfl

/-- Partition of unity $d_0 + d_1 + d_2 = 1$ for `wenoExtrapLinearWeight`. -/
@[simp, grind =] theorem sum_wenoExtrapLinearWeight (dx : ℝ) :
    ∑ r : Fin 3, wenoExtrapLinearWeight dx r = 1 := by
  rw [Fin.sum_univ_three]
  simp only [wenoExtrapLinearWeight_zero, wenoExtrapLinearWeight_one, wenoExtrapLinearWeight_two]
  ring

/-- For mesh spacing $\Delta x \in (0, 1/2]$, all three Tan–Shu linear weights are strictly
positive. -/
theorem wenoExtrapLinearWeight_pos {dx : ℝ} (hdx : dx ∈ Set.Ioc 0 (1 / 2)) (r : Fin 3) :
    0 < wenoExtrapLinearWeight dx r := by
  rcases hdx with ⟨hpos, hle⟩
  rcases fin3_cases r with rfl | rfl | rfl
  · exact sq_pos_of_pos hpos
  · exact hpos
  · rw [wenoExtrapLinearWeight_two]; nlinarith

/-- Tan–Shu smoothness indicator $\beta_r$ on $S_3 = \{x_0, x_1, x_2\}$: equal to $\Delta x^2$ for
$r = 0$, and given for $r \in \{1, 2\}$ by the scaled derivative $L^2$ integral
$\sum_{l=1}^{r} \int_{x_{-1}}^{x_0} \Delta x^{2l - 1}
\left(\frac{\mathrm{d}^l p_r}{\mathrm{d}x^l}(x)\right)^2 \mathrm{d}x$. -/
noncomputable def wenoExtrapBeta (dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) : ℝ :=
  if r = 0 then dx ^ 2
  else ∑ l ∈ Finset.Icc 1 r.1,
    ∫ x in halfGridNode dx (-1)..halfGridNode dx 0,
      dx ^ (2 * l - 1) * ((Polynomial.derivative^[l] (wenoExtrapPoly dx v r)).eval x) ^ 2

theorem wenoExtrapBeta_def (dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    wenoExtrapBeta dx v r =
      if r = 0 then dx ^ 2
      else ∑ l ∈ Finset.Icc 1 r.1,
        ∫ x in halfGridNode dx (-1)..halfGridNode dx 0,
          dx ^ (2 * l - 1) *
            ((Polynomial.derivative^[l] (wenoExtrapPoly dx v r)).eval x) ^ 2 := by rfl

/-- Exact smoothness indicator $\beta_0 = \Delta x^2$. -/
@[simp, grind =] theorem wenoExtrapBeta_zero (dx : ℝ) (v : Fin 3 → ℝ) :
    wenoExtrapBeta dx v 0 = dx ^ 2 := by rfl

/-- Integral representation of `wenoExtrapBeta` for $r \neq 0$. -/
theorem wenoExtrapBeta_of_ne_zero (dx : ℝ) (v : Fin 3 → ℝ) {r : Fin 3} (hr : r ≠ 0) :
    wenoExtrapBeta dx v r =
      ∑ l ∈ Finset.Icc 1 r.1,
        ∫ x in halfGridNode dx (-1)..halfGridNode dx 0,
          dx ^ (2 * l - 1) *
            ((Polynomial.derivative^[l] (wenoExtrapPoly dx v r)).eval x) ^ 2 := by
  simp [wenoExtrapBeta_def, hr]

/-- Closed-form smoothness indicator $\beta_1 = (v_1 - v_0)^2$ for $\Delta x > 0$. -/
theorem wenoExtrapBeta_one {dx : ℝ} (hdx : 0 < dx) (v : Fin 3 → ℝ) :
    wenoExtrapBeta dx v 1 = (v 1 - v 0) ^ 2 := by
  have hne : dx ≠ 0 := hdx.ne'
  rw [wenoExtrapBeta_of_ne_zero dx v (by decide : (1 : Fin 3) ≠ 0),
    show Finset.Icc 1 (1 : Fin 3).1 = {1} by decide, Finset.sum_singleton]
  have hderiv : ∀ x : ℝ,
      (Polynomial.derivative^[1] (wenoExtrapPoly dx v 1)).eval x = (v 1 - v 0) / dx := fun x ↦ by
    simp [wenoExtrapPoly_one hne]
  simp_rw [hderiv, show 2 * 1 - 1 = 1 from rfl, pow_one, intervalIntegral.integral_const,
    halfGridNode_zero, halfGridNode_neg_one, smul_eq_mul]
  field_simp; ring

/-- Closed-form smoothness indicator
$\beta_2 = (2 v_0 - 3 v_1 + v_2)^2 + \frac{13}{12} (v_0 - 2 v_1 + v_2)^2$ for $\Delta x > 0$. -/
theorem wenoExtrapBeta_two {dx : ℝ} (hdx : 0 < dx) (v : Fin 3 → ℝ) :
    wenoExtrapBeta dx v 2 =
      (2 * v 0 - 3 * v 1 + v 2) ^ 2 + (13 / 12) * (v 0 - 2 * v 1 + v 2) ^ 2 := by
  have hne : dx ≠ 0 := hdx.ne'
  rw [wenoExtrapBeta_of_ne_zero dx v (by decide : (2 : Fin 3) ≠ 0),
    show Finset.Icc 1 (2 : Fin 3).1 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  set A : ℝ := (-2 * v 0 + 3 * v 1 - v 2) / dx
  set B : ℝ := (v 0 - 2 * v 1 + v 2) / dx ^ 2
  have hd1 : ∀ x : ℝ, (Polynomial.derivative^[1] (wenoExtrapPoly dx v 2)).eval x = A + B * x :=
    fun x ↦ by simp [derivative_wenoExtrapPoly_two hne, A, B]
  have hd2 : ∀ x : ℝ, (Polynomial.derivative^[2] (wenoExtrapPoly dx v 2)).eval x = B :=
    fun x ↦ by simp [Function.iterate_succ, derivative_wenoExtrapPoly_two hne, B]
  simp_rw [hd1, hd2, show 2 * 1 - 1 = 1 from rfl, show 2 * 2 - 1 = 3 from rfl, pow_one]
  let F : ℝ → ℝ := fun x ↦ dx * A ^ 2 * x + dx * A * B * x ^ 2 + (dx * B ^ 2 / 3) * x ^ 3
  have hF_deriv : ∀ x ∈ uIcc (halfGridNode dx (-1)) (halfGridNode dx 0),
      HasDerivAt F (dx * (A + B * x) ^ 2) x := fun x _ ↦
    ((((hasDerivAt_id x).const_mul (dx * A ^ 2)).add
      (((hasDerivAt_id x).pow 2).const_mul (dx * A * B))).add
      (((hasDerivAt_id x).pow 3).const_mul (dx * B ^ 2 / 3))).congr_deriv
      (by dsimp only [id]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, halfGridNode_zero, halfGridNode_neg_one, smul_eq_mul]
  dsimp only [F, A, B]; field_simp; ring

/-- Nonnegativity $\beta_r \ge 0$ for all $\Delta x \ge 0$, nodal vectors `v`, and
$r \in \mathrm{Fin}\,3$. -/
theorem wenoExtrapBeta_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (v : Fin 3 → ℝ) (r : Fin 3) :
    0 ≤ wenoExtrapBeta dx v r := by
  rcases eq_or_lt_of_le hdx with rfl | hpos
  · rcases fin3_cases r with rfl | rfl | rfl <;> simp [wenoExtrapBeta_def]
  · rcases fin3_cases r with rfl | rfl | rfl
    · exact sq_nonneg dx
    · rw [wenoExtrapBeta_one hpos]; positivity
    · rw [wenoExtrapBeta_two hpos]; positivity

/-- Unnormalized Tan–Shu nonlinear weight $\alpha_r = d_r / (\varepsilon + \beta_r)^2$. -/
noncomputable def wenoExtrapAlpha (ε dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) : ℝ :=
  wenoExtrapLinearWeight dx r / (ε + wenoExtrapBeta dx v r) ^ 2

theorem wenoExtrapAlpha_def (ε dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    wenoExtrapAlpha ε dx v r =
      wenoExtrapLinearWeight dx r / (ε + wenoExtrapBeta dx v r) ^ 2 := by rfl

/-- Normalized Tan–Shu nonlinear weight $\omega_r = \alpha_r / \sum_{s=0}^2 \alpha_s$. -/
noncomputable def wenoExtrapWeight (ε dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) : ℝ :=
  wenoExtrapAlpha ε dx v r / ∑ s : Fin 3, wenoExtrapAlpha ε dx v s

theorem wenoExtrapWeight_def (ε dx : ℝ) (v : Fin 3 → ℝ) (r : Fin 3) :
    wenoExtrapWeight ε dx v r =
      wenoExtrapAlpha ε dx v r / ∑ s : Fin 3, wenoExtrapAlpha ε dx v s := by rfl

/-- Linear boundary derivative extrapolation
$V^{*(k)}_{\mathrm{lin}} = \sum_{r=0}^2 d_r \frac{\mathrm{d}^k p_r}{\mathrm{d}x^k}(0)$. -/
noncomputable def linearExtrapDeriv (dx : ℝ) (v : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  ∑ r : Fin 3, wenoExtrapLinearWeight dx r *
    (Polynomial.derivative^[k] (wenoExtrapPoly dx v r)).eval 0

theorem linearExtrapDeriv_def (dx : ℝ) (v : Fin 3 → ℝ) (k : ℕ) :
    linearExtrapDeriv dx v k =
      ∑ r : Fin 3, wenoExtrapLinearWeight dx r *
        (Polynomial.derivative^[k] (wenoExtrapPoly dx v r)).eval 0 := by rfl

/-- Tan–Shu nonlinear WENO boundary derivative extrapolation
$V^{*(k)} = \sum_{r=0}^2 \omega_r \frac{\mathrm{d}^k p_r}{\mathrm{d}x^k}(0)$. -/
noncomputable def wenoExtrapDeriv (ε dx : ℝ) (v : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  ∑ r : Fin 3, wenoExtrapWeight ε dx v r *
    (Polynomial.derivative^[k] (wenoExtrapPoly dx v r)).eval 0

theorem wenoExtrapDeriv_def (ε dx : ℝ) (v : Fin 3 → ℝ) (k : ℕ) :
    wenoExtrapDeriv ε dx v k =
      ∑ r : Fin 3, wenoExtrapWeight ε dx v r *
        (Polynomial.derivative^[k] (wenoExtrapPoly dx v r)).eval 0 := by rfl

/-- Strict positivity of $\varepsilon + \beta_r$ for $\varepsilon > 0$ and $\Delta x \ge 0$. -/
theorem add_wenoExtrapBeta_pos {ε dx : ℝ} (hε : 0 < ε) (hdx : 0 ≤ dx) (v : Fin 3 → ℝ)
    (r : Fin 3) : 0 < ε + wenoExtrapBeta dx v r :=
  add_pos_of_pos_of_nonneg hε (wenoExtrapBeta_nonneg hdx v r)

/-- Strict positivity of unnormalized weights $\alpha_r > 0$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem wenoExtrapAlpha_pos {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) (r : Fin 3) : 0 < wenoExtrapAlpha ε dx v r :=
  div_pos (wenoExtrapLinearWeight_pos hdx r)
    (sq_pos_of_pos (add_wenoExtrapBeta_pos hε hdx.1.le v r))

/-- Strict positivity of $\sum_{s=0}^2 \alpha_s > 0$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem sum_wenoExtrapAlpha_pos {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) : 0 < ∑ s : Fin 3, wenoExtrapAlpha ε dx v s :=
  Finset.sum_pos (fun s _ ↦ wenoExtrapAlpha_pos hε hdx v s) Finset.univ_nonempty

/-- Strict positivity of normalized nonlinear weights $\omega_r > 0$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem wenoExtrapWeight_pos {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) (r : Fin 3) : 0 < wenoExtrapWeight ε dx v r :=
  div_pos (wenoExtrapAlpha_pos hε hdx v r) (sum_wenoExtrapAlpha_pos hε hdx v)

/-- Partition of unity $\omega_0 + \omega_1 + \omega_2 = 1$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem sum_wenoExtrapWeight {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) : ∑ r : Fin 3, wenoExtrapWeight ε dx v r = 1 := by
  simp_rw [wenoExtrapWeight_def, ← Finset.sum_div]
  exact div_self (sum_wenoExtrapAlpha_pos hε hdx v).ne'

/-- Complement relation $\omega_2 = 1 - \omega_0 - \omega_1$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem wenoExtrapWeight_two_eq_one_sub {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) :
    wenoExtrapWeight ε dx v 2 = 1 - wenoExtrapWeight ε dx v 0 - wenoExtrapWeight ε dx v 1 := by
  have hsum := sum_wenoExtrapWeight hε hdx v
  rw [Fin.sum_univ_three] at hsum; linarith

/-- Each normalized weight satisfies $\omega_r \in (0, 1)$ for $\varepsilon > 0$ and
$\Delta x \in (0, 1/2]$. -/
theorem wenoExtrapWeight_mem_Ioo {ε dx : ℝ} (hε : 0 < ε) (hdx : dx ∈ Set.Ioc 0 (1 / 2))
    (v : Fin 3 → ℝ) (r : Fin 3) : wenoExtrapWeight ε dx v r ∈ Set.Ioo 0 1 := by
  refine ⟨wenoExtrapWeight_pos hε hdx v r, ?_⟩
  have hsum := sum_wenoExtrapWeight hε hdx v
  rw [Fin.sum_univ_three] at hsum
  have h0 := wenoExtrapWeight_pos hε hdx v 0
  have h1 := wenoExtrapWeight_pos hε hdx v 1
  have h2 := wenoExtrapWeight_pos hε hdx v 2
  rcases fin3_cases r with rfl | rfl | rfl <;> linarith

/-! ### 5. Asymptotic Weight Estimates and $(3 - k)$-th Order Extrapolation Accuracy -/

section AsymptoticAccuracy

private lemma tendsto_wenoExtrapBeta_two_zero {V : ℝ → ℝ} (hV : Continuous V) :
    Tendsto (fun dx : ℝ ↦ wenoExtrapBeta dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hnode : ∀ i : Fin 3, Tendsto (fun dx : ℝ ↦ V (halfGridNode dx i)) (𝓝 0) (𝓝 (V 0)) := by
    intro i
    have hc : Continuous (fun dx : ℝ ↦ V (((((i : ℕ) : ℤ) : ℝ) + 1 / 2) * dx)) :=
      hV.comp (by fun_prop)
    have ht0 := hc.tendsto 0
    rwa [mul_zero] at ht0
  let v (dx : ℝ) : Fin 3 → ℝ := fun i ↦ V (halfGridNode dx i)
  have hg0 : Tendsto (fun dx ↦ (2 * v dx 0 - 3 * v dx 1 + v dx 2) ^ 2 +
      (13 / 12) * (v dx 0 - 2 * v dx 1 + v dx 2) ^ 2) (𝓝 0) (𝓝 0) := by
    have hg' := ((((hnode 0).const_mul 2).sub ((hnode 1).const_mul 3)).add (hnode 2) |>.pow 2).add
      ((((hnode 0).sub ((hnode 1).const_mul 2)).add (hnode 2) |>.pow 2).const_mul (13 / 12))
    rwa [show (2 * V 0 - 3 * V 0 + V 0) ^ 2 + (13 / 12) * (V 0 - 2 * V 0 + V 0) ^ 2 = 0 by
      ring] at hg'
  refine (hg0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx hdx
  exact (wenoExtrapBeta_two hdx (v dx)).symm

private lemma eventually_wenoExtrapWeight_le_eight_mul_linear {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : Continuous V) (r : Fin 3) :
    ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      0 < wenoExtrapWeight ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) r ∧
        wenoExtrapWeight ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) r ≤
          8 * wenoExtrapLinearWeight dx r := by
  filter_upwards [(tendsto_wenoExtrapBeta_two_zero hV).eventually (gt_mem_nhds hε),
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with dx hβ2_lt hdx_mem
  let v : Fin 3 → ℝ := fun i ↦ V (halfGridNode dx i)
  have hdx_half : dx ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hdx_mem.1, hdx_mem.2.trans (by norm_num)⟩
  refine ⟨wenoExtrapWeight_pos hε hdx_half v r, ?_⟩
  have hα_num : wenoExtrapAlpha ε dx v r ≤ wenoExtrapLinearWeight dx r / ε ^ 2 := by
    rw [wenoExtrapAlpha_def]
    exact div_le_div_of_nonneg_left (wenoExtrapLinearWeight_pos hdx_half r).le (sq_pos_of_pos hε)
      (pow_le_pow_left₀ hε.le
        (le_add_of_nonneg_right (wenoExtrapBeta_nonneg hdx_mem.1.le v r)) 2)
  have hd2_ge : 1 / 2 ≤ wenoExtrapLinearWeight dx 2 := by
    rw [wenoExtrapLinearWeight_two]; nlinarith [hdx_mem.1, hdx_mem.2]
  have hden_le : (ε + wenoExtrapBeta dx v 2) ^ 2 ≤ 4 * ε ^ 2 :=
    (pow_le_pow_left₀ (add_wenoExtrapBeta_pos hε hdx_mem.1.le v 2).le
      (by linarith : ε + wenoExtrapBeta dx v 2 ≤ 2 * ε) 2).trans_eq (by ring)
  have hα2_ge : 1 / (8 * ε ^ 2) ≤ wenoExtrapAlpha ε dx v 2 := by
    rw [wenoExtrapAlpha_def, show 1 / (8 * ε ^ 2) = (1 / 2) / (4 * ε ^ 2) by ring]
    exact (div_le_div_of_nonneg_left (by norm_num)
      (sq_pos_of_pos (add_wenoExtrapBeta_pos hε hdx_mem.1.le v 2)) hden_le).trans
      (div_le_div_of_nonneg_right hd2_ge (sq_nonneg _))
  have hsum_ge : 1 / (8 * ε ^ 2) ≤ ∑ s : Fin 3, wenoExtrapAlpha ε dx v s := by
    rw [Fin.sum_univ_three]
    linarith [wenoExtrapAlpha_pos hε hdx_half v 0, wenoExtrapAlpha_pos hε hdx_half v 1]
  have hpos_low : (0 : ℝ) < 1 / (8 * ε ^ 2) := by positivity
  rw [wenoExtrapWeight_def]
  refine (div_le_div_of_nonneg_left (wenoExtrapAlpha_pos hε hdx_half v r).le hpos_low hsum_ge).trans
    ((div_le_div_of_nonneg_right hα_num hpos_low.le).trans_eq ?_)
  have hε_ne : ε ≠ 0 := hε.ne'; field_simp

/-- Tan–Shu asymptotic weight estimate $\omega_0 = \mathcal{O}(\Delta x^2)$ as $\Delta x \to 0^+$
for smooth $C^3$ data $V$. -/
theorem isBigO_wenoExtrapWeight_zero {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ wenoExtrapWeight ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_wenoExtrapWeight_le_eight_mul_linear hε hV.continuous 0] with
    dx ⟨hpos, hle⟩
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (sq_nonneg dx)]
  simpa only [wenoExtrapLinearWeight_zero] using hle

/-- Tan–Shu asymptotic weight estimate $\omega_1 = \mathcal{O}(\Delta x)$ as $\Delta x \to 0^+$
for smooth $C^3$ data $V$. -/
theorem isBigO_wenoExtrapWeight_one {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ wenoExtrapWeight ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_wenoExtrapWeight_le_eight_mul_linear hε hV.continuous 1,
    self_mem_nhdsWithin] with dx ⟨hpos, hle⟩ hdx
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (Set.mem_Ioi.mp hdx).le]
  simpa only [wenoExtrapLinearWeight_one] using hle

private lemma eval_halfGridNode_taylor_two_isBigO {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) (i : Fin 3) :
    (fun dx : ℝ ↦ V (halfGridNode dx i) -
        (V 0 + iteratedDeriv 1 V 0 * ((((i : ℕ) : ℝ) + 1 / 2) * dx) +
          (1 / 2) * iteratedDeriv 2 V 0 * ((((i : ℕ) : ℝ) + 1 / 2) * dx) ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ 3) := by
  let c : ℝ := ((i : ℕ) : ℝ) + 1 / 2
  have htay : (fun y : ℝ ↦ V y - taylorWithinEval V 2 Set.univ 0 y) =O[𝓝 0]
      (fun y : ℝ ↦ y ^ 3) := by
    have hlo := (taylor_isLittleO_univ hV (x₀ := 0)).isBigO
    have hrem : (fun y : ℝ ↦ (((3 : ℕ).factorial : ℝ)⁻¹ * (y - 0) ^ 3) *
        iteratedDeriv 3 V 0) =O[𝓝 0] (fun y : ℝ ↦ (y - 0) ^ 3) := by
      simpa only [mul_comm _ (iteratedDeriv 3 V 0), mul_assoc] using
        (Asymptotics.isBigO_refl (fun y : ℝ ↦ (y - 0) ^ 3) (𝓝 0)).const_mul_left
          (iteratedDeriv 3 V 0 * ((3 : ℕ).factorial : ℝ)⁻¹)
    refine (hlo.add hrem).congr (fun y ↦ ?_) fun y ↦ by rw [sub_zero]
    rw [show (3 : ℕ) = 2 + 1 from rfl, taylorWithinEval_succ, iteratedDerivWithin_univ,
      smul_eq_mul]; ring
  have htend : Tendsto (fun dx : ℝ ↦ halfGridNode dx i) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hc : Continuous (fun dx : ℝ ↦ halfGridNode dx i) := by
      simp only [halfGridNode_def]; fun_prop
    have ht0 := hc.tendsto 0; rw [halfGridNode_zero_dx] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hpow : (fun dx : ℝ ↦ (halfGridNode dx i) ^ 3) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun dx : ℝ ↦ dx ^ 3) := by
    rw [show (fun dx : ℝ ↦ (halfGridNode dx i) ^ 3) = fun dx ↦ c ^ 3 * dx ^ 3 by
      ext dx; simp only [halfGridNode_def, Int.cast_natCast, c]; ring]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay.comp_tendsto htend).trans hpow).congr_left fun dx ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, iteratedDerivWithin_univ, iteratedDeriv_zero, sub_zero, smul_eq_mul,
    Nat.factorial, halfGridNode_def, Int.cast_natCast]
  ring

private lemma isBigO_div_dx_of_isBigO_pow {f : ℝ → ℝ} {m : ℕ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ (m + 1))) :
    (fun dx : ℝ ↦ f dx / dx) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ m) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with dx hdx hpos
  have hpos' : 0 < dx := hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hpos', abs_of_pos (pow_pos hpos' m),
    div_le_iff₀ hpos']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hpos' (m + 1)), pow_succ] at hdx
  linarith

private lemma isBigO_pow_le_nhdsGT {a b : ℕ} (hab : a ≤ b) :
    (fun dx : ℝ ↦ dx ^ b) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ a) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with dx ⟨hpos, hle1⟩
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hpos.le b),
    Real.norm_of_nonneg (pow_nonneg hpos.le a)]
  exact pow_le_pow_of_le_one hpos.le hle1 hab

private lemma isBigO_sub_stencil_zero {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) {k : ℕ} (hk : k ≤ 2) :
    (fun dx : ℝ ↦ (Polynomial.derivative^[k]
        (wenoExtrapPoly dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 0)).eval 0 -
          iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ (1 - k)) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [eval_zero_wenoExtrapPoly_zero, iteratedDeriv_zero, Nat.sub_zero]
    have hR := eval_halfGridNode_taylor_two_isBigO hV 0
    rw [show (((0 : Fin 3) : ℕ) : ℝ) = 0 by norm_num, zero_add] at hR
    have h1 : (fun dx : ℝ ↦ iteratedDeriv 1 V 0 * (1 / 2 * dx)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun dx : ℝ ↦ dx ^ 1) := by
      rw [show (fun dx : ℝ ↦ iteratedDeriv 1 V 0 * (1 / 2 * dx)) =
          fun dx ↦ (iteratedDeriv 1 V 0 / 2) * dx ^ 1 by ext dx; ring]
      exact (Asymptotics.isBigO_refl _ _).const_mul_left _
    have h2 : (fun dx : ℝ ↦ 1 / 2 * iteratedDeriv 2 V 0 * (1 / 2 * dx) ^ 2)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ 1) := by
      rw [show (fun dx : ℝ ↦ 1 / 2 * iteratedDeriv 2 V 0 * (1 / 2 * dx) ^ 2) =
          fun dx ↦ (iteratedDeriv 2 V 0 / 8) * dx ^ 2 by ext dx; ring]
      exact (isBigO_pow_le_nhdsGT (by omega : 1 ≤ 2)).const_mul_left _
    exact (((hR.trans (isBigO_pow_le_nhdsGT (by omega : 1 ≤ 3))).add h1).add h2).congr_left
      fun dx ↦ by ring
  · simp only [eval_zero_deriv_one_wenoExtrapPoly_zero, zero_sub, Nat.sub_self, pow_zero]
    exact Asymptotics.isBigO_const_const (-iteratedDeriv 1 V 0) one_ne_zero _
  · simp only [eval_zero_deriv_two_wenoExtrapPoly_zero, zero_sub,
      show 1 - 2 = 0 by omega, pow_zero]
    exact Asymptotics.isBigO_const_const (-iteratedDeriv 2 V 0) one_ne_zero _

private lemma isBigO_sub_stencil_one {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) {k : ℕ} (hk : k ≤ 2) :
    (fun dx : ℝ ↦ (Polynomial.derivative^[k]
        (wenoExtrapPoly dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 1)).eval 0 -
          iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ (2 - k)) := by
  let v (dx : ℝ) : Fin 3 → ℝ := fun i ↦ V (halfGridNode dx i)
  have hR0 := eval_halfGridNode_taylor_two_isBigO hV 0
  have hR1 := eval_halfGridNode_taylor_two_isBigO hV 1
  rw [show (((0 : Fin 3) : ℕ) : ℝ) = 0 by norm_num, zero_add] at hR0
  rw [show (((1 : Fin 3) : ℕ) : ℝ) = 1 by norm_num] at hR1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [Nat.sub_zero]
    have hrem := ((hR0.const_mul_left (3 / 2)).sub (hR1.const_mul_left (1 / 2))).trans
      (isBigO_pow_le_nhdsGT (by omega : 2 ≤ 3))
    have hcomb := (hrem.add ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 2) _).const_mul_left
      (-3 / 8 * iteratedDeriv 2 V 0))).congr_left fun dx ↦
        (by dsimp only [v]; ring : _ = 3 / 2 * v dx 0 - 1 / 2 * v dx 1 - V 0)
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    rw [eval_zero_wenoExtrapPoly_one (Set.mem_Ioi.mp hdx).ne', iteratedDeriv_zero]
  · simp only [show 2 - 1 = 1 by omega]
    have hrem := (hR1.sub hR0).trans (isBigO_pow_le_nhdsGT (by omega : 2 ≤ 3))
    have hnum := (hrem.add ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 2) _).const_mul_left
      (iteratedDeriv 2 V 0))).congr_left fun dx ↦
        (by dsimp only [v]; ring : _ = v dx 1 - v dx 0 - iteratedDeriv 1 V 0 * dx)
    refine (isBigO_div_dx_of_isBigO_pow (m := 1) hnum).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    have hne : dx ≠ 0 := (Set.mem_Ioi.mp hdx).ne'
    rw [eval_zero_deriv_one_wenoExtrapPoly_one hne]; dsimp only [v]; field_simp
  · simp only [eval_zero_deriv_two_wenoExtrapPoly_one, zero_sub, Nat.sub_self, pow_zero]
    exact Asymptotics.isBigO_const_const (-iteratedDeriv 2 V 0) one_ne_zero _

private lemma isBigO_sub_stencil_two {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) {k : ℕ} (hk : k ≤ 2) :
    (fun dx : ℝ ↦ (Polynomial.derivative^[k]
        (wenoExtrapPoly dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 2)).eval 0 -
          iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx : ℝ ↦ dx ^ (3 - k)) := by
  let v (dx : ℝ) : Fin 3 → ℝ := fun i ↦ V (halfGridNode dx i)
  have hR0 := eval_halfGridNode_taylor_two_isBigO hV 0
  have hR1 := eval_halfGridNode_taylor_two_isBigO hV 1
  have hR2 := eval_halfGridNode_taylor_two_isBigO hV 2
  rw [show (((0 : Fin 3) : ℕ) : ℝ) = 0 by norm_num, zero_add] at hR0
  rw [show (((1 : Fin 3) : ℕ) : ℝ) = 1 by norm_num] at hR1
  rw [show (((2 : Fin 3) : ℕ) : ℝ) = 2 by norm_num] at hR2
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [Nat.sub_zero]
    have hcomb := (((hR0.const_mul_left (15 / 8)).sub (hR1.const_mul_left (5 / 4))).add
      (hR2.const_mul_left (3 / 8))).congr_left fun dx ↦
        (by dsimp only [v]; ring : _ = 15 / 8 * v dx 0 - 5 / 4 * v dx 1 + 3 / 8 * v dx 2 - V 0)
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    rw [eval_zero_wenoExtrapPoly_two (Set.mem_Ioi.mp hdx).ne', iteratedDeriv_zero]
  · simp only [show 3 - 1 = 2 by omega]
    have hnum := (((hR0.const_mul_left (-2)).add (hR1.const_mul_left 3)).sub hR2).congr_left
      fun dx ↦ (by dsimp only [v]; ring :
        _ = -2 * v dx 0 + 3 * v dx 1 - v dx 2 - iteratedDeriv 1 V 0 * dx)
    refine (isBigO_div_dx_of_isBigO_pow (m := 2) hnum).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    have hne : dx ≠ 0 := (Set.mem_Ioi.mp hdx).ne'
    rw [eval_zero_deriv_one_wenoExtrapPoly_two hne]; dsimp only [v]; field_simp
  · simp only [show 3 - 2 = 1 by omega]
    have hnum := ((hR0.sub (hR1.const_mul_left 2)).add hR2).congr_left fun dx ↦
      (by dsimp only [v]; ring : _ = v dx 0 - 2 * v dx 1 + v dx 2 - iteratedDeriv 2 V 0 * dx ^ 2)
    refine (isBigO_div_dx_of_isBigO_pow (m := 1)
      (isBigO_div_dx_of_isBigO_pow (m := 2) hnum)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    have hne : dx ≠ 0 := (Set.mem_Ioi.mp hdx).ne'
    rw [eval_zero_deriv_two_wenoExtrapPoly_two hne]; dsimp only [v]; field_simp

private lemma isBigO_weighted_extrapDeriv_sub {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V)
    {w : ℝ → Fin 3 → ℝ}
    (hsum : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0), ∑ r : Fin 3, w dx r = 1)
    (hw0 : (fun dx ↦ w dx 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2))
    (hw1 : (fun dx ↦ w dx 1) =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx))
    {k : ℕ} (hk : k ≤ 2) :
    (fun dx : ℝ ↦ (∑ r : Fin 3, w dx r *
        (Polynomial.derivative^[k]
          (wenoExtrapPoly dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) r)).eval 0) -
        iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ (3 - k)) := by
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let err (r : Fin 3) (dx : ℝ) : ℝ :=
    (Polynomial.derivative^[k]
      (wenoExtrapPoly dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) r)).eval 0 -
        iteratedDeriv k V 0
  have hw2 : (fun dx ↦ w dx 2) =O[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =O[l] (fun _ : ℝ ↦ (1 : ℝ)) := Asymptotics.isBigO_refl _ _
    have hw0' := hw0.trans (by simpa only [pow_zero] using isBigO_pow_le_nhdsGT (Nat.zero_le 2))
    have hw1' := hw1.trans
      (by simpa only [pow_one, pow_zero] using isBigO_pow_le_nhdsGT (Nat.zero_le 1))
    refine ((hconst.sub hw0').sub hw1').congr' ?_ EventuallyEq.rfl
    filter_upwards [hsum] with dx hdx_sum
    rw [Fin.sum_univ_three] at hdx_sum; linarith
  have ht0 := ((hw0.mul (isBigO_sub_stencil_zero hV hk)).congr_right fun dx ↦ by rw [← pow_add])
    |>.trans (isBigO_pow_le_nhdsGT (by omega : 3 - k ≤ 2 + (1 - k)))
  have ht1 := ((hw1.mul (isBigO_sub_stencil_one hV hk)).congr_right fun dx ↦ by rw [← pow_succ'])
    |>.trans (isBigO_pow_le_nhdsGT (by omega : 3 - k ≤ 2 - k + 1))
  have ht2 := (hw2.mul (isBigO_sub_stencil_two hV hk)).congr_right fun dx ↦ by rw [one_mul]
  refine ((ht0.add ht1).add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsum] with dx hdx_sum
  rw [Fin.sum_univ_three] at hdx_sum ⊢
  linear_combination -(iteratedDeriv k V 0) * hdx_sum

/-- $(3 - k)$-th order accuracy of the Tan–Shu linear boundary derivative extrapolation
`linearExtrapDeriv` on $C^3$ data $V$ for every derivative order $k \le 2$. -/
theorem isBigO_linearExtrapDeriv_sub {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) {k : ℕ} (hk : k ≤ 2) :
    (fun dx ↦ linearExtrapDeriv dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) k -
        iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ (3 - k)) :=
  isBigO_weighted_extrapDeriv_sub hV
    (Eventually.of_forall fun dx ↦ sum_wenoExtrapLinearWeight dx)
    (Asymptotics.isBigO_refl _ _) (Asymptotics.isBigO_refl _ _) hk

/-- Third-order linear boundary value extrapolation ($k = 0$). -/
theorem isBigO_linearExtrapDeriv_zero_sub {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ linearExtrapDeriv dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 0 - V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3) := by
  simpa only [iteratedDeriv_zero, Nat.sub_zero] using
    isBigO_linearExtrapDeriv_sub hV (Nat.zero_le 2)

/-- Second-order linear boundary first-derivative extrapolation ($k = 1$). -/
theorem isBigO_linearExtrapDeriv_one_sub {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ linearExtrapDeriv dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 1 - deriv V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2) := by
  simpa only [iteratedDeriv_one] using isBigO_linearExtrapDeriv_sub hV (by omega : 1 ≤ 2)

/-- First-order linear boundary second-derivative extrapolation ($k = 2$). -/
theorem isBigO_linearExtrapDeriv_two_sub {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ linearExtrapDeriv dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 2 -
        iteratedDeriv 2 V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx) := by
  simpa only [show 3 - 2 = 1 by omega, pow_one] using isBigO_linearExtrapDeriv_sub hV le_rfl

/-- **Tan–Shu $(3 - k)$-th order WENO boundary extrapolation accuracy**: for $\varepsilon > 0$,
any $C^3$ function $V : \mathbb{R} \to \mathbb{R}$, and every derivative order $k \le 2$, the
nonlinear WENO extrapolation `wenoExtrapDeriv` satisfies
$V^{*(k)} - \frac{\mathrm{d}^k V}{\mathrm{d}x^k}(0) = \mathcal{O}(\Delta x^{3 - k})$ as
$\Delta x \to 0^+$. -/
theorem isBigO_wenoExtrapDeriv_sub {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V)
    {k : ℕ} (hk : k ≤ 2) :
    (fun dx ↦ wenoExtrapDeriv ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) k -
        iteratedDeriv k V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ (3 - k)) := by
  have hsum : ∀ᶠ dx in nhdsWithin 0 (Set.Ioi 0),
      ∑ r : Fin 3, wenoExtrapWeight ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) r = 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with dx hdx
    exact sum_wenoExtrapWeight hε hdx _
  exact isBigO_weighted_extrapDeriv_sub hV hsum
    (isBigO_wenoExtrapWeight_zero hε hV) (isBigO_wenoExtrapWeight_one hε hV) hk

/-- Third-order boundary value extrapolation ($k = 0$):
$V^{*(0)} - V(0) = \mathcal{O}(\Delta x^3)$ as $\Delta x \to 0^+$. -/
theorem isBigO_wenoExtrapDeriv_zero_sub {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ wenoExtrapDeriv ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 0 - V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 3) := by
  simpa only [iteratedDeriv_zero, Nat.sub_zero] using
    isBigO_wenoExtrapDeriv_sub hε hV (Nat.zero_le 2)

/-- Second-order boundary first-derivative extrapolation ($k = 1$):
$V^{*(1)} - V'(0) = \mathcal{O}(\Delta x^2)$ as $\Delta x \to 0^+$. -/
theorem isBigO_wenoExtrapDeriv_one_sub {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ wenoExtrapDeriv ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 1 - deriv V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx ^ 2) := by
  simpa only [iteratedDeriv_one] using isBigO_wenoExtrapDeriv_sub hε hV (by omega : 1 ≤ 2)

/-- First-order boundary second-derivative extrapolation ($k = 2$):
$V^{*(2)} - V''(0) = \mathcal{O}(\Delta x)$ as $\Delta x \to 0^+$. -/
theorem isBigO_wenoExtrapDeriv_two_sub {ε : ℝ} (hε : 0 < ε) {V : ℝ → ℝ} (hV : ContDiff ℝ 3 V) :
    (fun dx ↦ wenoExtrapDeriv ε dx (fun i : Fin 3 ↦ V (halfGridNode dx i)) 2 -
        iteratedDeriv 2 V 0)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx) := by
  simpa only [show 3 - 2 = 1 by omega, pow_one] using isBigO_wenoExtrapDeriv_sub hε hV le_rfl

end AsymptoticAccuracy

/-! ### 6. Discontinuity Suppression Witnesses on `![0, 0, 1]` -/

section DiscontinuityWitness

/-- On the discontinuous stencil `![0, 0, 1]` (constant on $\{x_0, x_1\}$ with a unit jump at
$x_2$), the linear sub-stencil smoothness indicator $\beta_1$ vanishes identically for
$\Delta x > 0$. -/
theorem wenoExtrapBeta_step_one {dx : ℝ} (hdx : 0 < dx) :
    wenoExtrapBeta dx ![0, 0, 1] 1 = 0 := by rw [wenoExtrapBeta_one hdx]; norm_num

/-- On the discontinuous stencil `![0, 0, 1]`, the full quadratic smoothness indicator equals
$\beta_2 = 25 / 12$ for all $\Delta x > 0$. -/
theorem wenoExtrapBeta_step_two {dx : ℝ} (hdx : 0 < dx) :
    wenoExtrapBeta dx ![0, 0, 1] 2 = 25 / 12 := by rw [wenoExtrapBeta_two hdx]; norm_num

/-- Non-degenerate jump-suppression witness: at the paper parameter $\varepsilon = 10^{-6}$ and
$\Delta x = 1/10$ on `![0, 0, 1]`, the oscillatory 3-point stencil weight $\omega_2$ is suppressed
below $10^{-10}$. -/
theorem wenoExtrapWeight_step_two_lt :
    wenoExtrapWeight (1 / 1000000) (1 / 10) ![0, 0, 1] 2 < 1 / 10 ^ 10 := by
  have hdx : (0 : ℝ) < 1 / 10 := by norm_num
  rw [wenoExtrapWeight_def, Fin.sum_univ_three, wenoExtrapAlpha_def, wenoExtrapAlpha_def,
    wenoExtrapAlpha_def, wenoExtrapBeta_zero, wenoExtrapBeta_step_one hdx,
    wenoExtrapBeta_step_two hdx, wenoExtrapLinearWeight_zero, wenoExtrapLinearWeight_one,
    wenoExtrapLinearWeight_two]
  norm_num

/-- On `![0, 0, 1]` with $\varepsilon = 10^{-6}$ and $\Delta x = 1/10$, the smooth two-point
sub-stencil $\{x_0, x_1\}$ receives nonlinear weight $\omega_1 > 999999 / 1000000$. -/
theorem wenoExtrapWeight_step_one_gt :
    999999 / 1000000 < wenoExtrapWeight (1 / 1000000) (1 / 10) ![0, 0, 1] 1 := by
  have hdx : (0 : ℝ) < 1 / 10 := by norm_num
  rw [wenoExtrapWeight_def, Fin.sum_univ_three, wenoExtrapAlpha_def, wenoExtrapAlpha_def,
    wenoExtrapAlpha_def, wenoExtrapBeta_zero, wenoExtrapBeta_step_one hdx,
    wenoExtrapBeta_step_two hdx, wenoExtrapLinearWeight_zero, wenoExtrapLinearWeight_one,
    wenoExtrapLinearWeight_two]
  norm_num

/-- On `![0, 0, 1]` with $\varepsilon = 10^{-6}$ and $\Delta x = 1/10$, linear extrapolation
produces a $\mathcal{O}(1)$ Gibbs overshoot $267 / 800 = 0.33375$ at $x = 0$, whereas WENO
extrapolation suppresses the extrapolated value strictly into $(0, 10^{-10})$ and separates
strictly from `linearExtrapDeriv`. -/
theorem wenoExtrapDeriv_step_ne_linearExtrapDeriv :
    wenoExtrapDeriv (1 / 1000000) (1 / 10) ![0, 0, 1] 0 ≠
      linearExtrapDeriv (1 / 10) ![0, 0, 1] 0 := by
  have hdx_ne : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hlin : linearExtrapDeriv (1 / 10) ![0, 0, 1] 0 = 267 / 800 := by
    rw [linearExtrapDeriv_def, Fin.sum_univ_three, eval_zero_wenoExtrapPoly_zero,
      eval_zero_wenoExtrapPoly_one hdx_ne, eval_zero_wenoExtrapPoly_two hdx_ne,
      wenoExtrapLinearWeight_zero, wenoExtrapLinearWeight_one, wenoExtrapLinearWeight_two]
    norm_num
  have hweno_eq : wenoExtrapDeriv (1 / 1000000) (1 / 10) ![0, 0, 1] 0 =
      3 / 8 * wenoExtrapWeight (1 / 1000000) (1 / 10) ![0, 0, 1] 2 := by
    rw [wenoExtrapDeriv_def, Fin.sum_univ_three, eval_zero_wenoExtrapPoly_zero,
      eval_zero_wenoExtrapPoly_one hdx_ne, eval_zero_wenoExtrapPoly_two hdx_ne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  linarith [wenoExtrapWeight_step_two_lt]

end DiscontinuityWitness

end TanShuWenoExtrapolation

end Papers.arxiv_1908_01027
