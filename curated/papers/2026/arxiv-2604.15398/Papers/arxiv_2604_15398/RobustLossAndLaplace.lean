module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15398.DiscreteStokesSpaces
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Robust Variational Residual Loss, Discrete Laplace Formulation, and Analytical Benchmarks

This module formalizes the abstract robust variational residual loss and two-sided error bounds,
the discrete weak Dirichlet Laplace operator on $D_{0,h}$ together with its manufactured solution,
and the analytical manufactured solution and lid-driven cavity boundary datum for the 2D Stokes
problem:

1. **Robust variational residual loss** (`residualRep`, `robustLoss`): Riesz representative
   $R_u \in V$ of the dual residual $A u - f \in V^*$, the squared dual norm loss
   $\mathcal{L}(u) = \|A u - f\|_{V^*}^2 = \|R_u\|_V^2$, and the two-sided error equivalence
   $\mu^{-1}\sqrt{\mathcal{L}(u)} \le \|u - u_{\mathrm{exact}}\|_U \le
   \alpha^{-1}\sqrt{\mathcal{L}(u)}$.
2. **Discrete weak Laplace formulation and manufactured solution** (`laplaceBilinear`,
   `laplaceOperator`, `laplaceManufacturedExact`, `laplaceManufacturedRhs`): unit continuity and
   coercivity constants $\alpha = \mu = 1$ yielding exact equality
   $\sqrt{\mathcal{L}(u)} = \|u - u_{\mathrm{exact}}\|_{\nabla, h}$, together with boundary
   vanishing and $-\Delta u_{\mathrm{exact}} = f$ for
   $u_{\mathrm{exact}}(x, y) = \sin(\pi x)\sin(3\pi y)$.
3. **Stokes analytical manufactured solution and lid-driven cavity datum**
   (`stokesManufacturedUx`, `stokesManufacturedUy`, `stokesManufacturedP`,
   `stokesManufacturedFx`, `stokesManufacturedFy`, `cavityBoundaryUx`, `cavityBoundaryUy`):
   exact incompressibility $\nabla \cdot \bm{u} = 0$, homogeneous Dirichlet boundary conditions on
   $\partial(0, 1)^2$, exact momentum balance $-\Delta \bm{u} + \nabla p = \bm{f}$, and the
   lid-driven cavity boundary velocity $\bm{g} = (\mathbf{1}_{\{y = 1\}}, 0)$.

## Main declarations

* `Papers.arxiv_2604_15398.residualRep`, `Papers.arxiv_2604_15398.robustLoss`,
  `Papers.arxiv_2604_15398.robustLoss_eq_norm_residualRep_sq`,
  `Papers.arxiv_2604_15398.inner_residualRep`,
  `Papers.arxiv_2604_15398.robustLoss_eq_inner_residualRep`,
  `Papers.arxiv_2604_15398.robustLossGrad`,
  `Papers.arxiv_2604_15398.hasFDerivAt_robustLoss`,
  `Papers.arxiv_2604_15398.robustLoss_error_bounds`: abstract robust variational loss, its
  Fréchet derivative, and two-sided error bounds.
* `Papers.arxiv_2604_15398.laplaceBilinear`, `Papers.arxiv_2604_15398.laplaceOperator`,
  `Papers.arxiv_2604_15398.laplaceOperator_apply_apply`,
  `Papers.arxiv_2604_15398.norm_laplaceOperator_apply`,
  `Papers.arxiv_2604_15398.laplace_robustLoss_eq_true_error`: discrete weak Laplace operator and
  exact error identity.
* `Papers.arxiv_2604_15398.laplaceManufacturedExact`,
  `Papers.arxiv_2604_15398.laplaceManufacturedRhs`,
  `Papers.arxiv_2604_15398.laplaceManufacturedExact_boundary_zero`,
  `Papers.arxiv_2604_15398.laplaceManufacturedExact_grid_mem_D0h`,
  `Papers.arxiv_2604_15398.laplaceManufacturedExact_pde`: Laplace manufactured solution.
* `Papers.arxiv_2604_15398.stokesManufacturedUx`,
  `Papers.arxiv_2604_15398.stokesManufacturedUy`,
  `Papers.arxiv_2604_15398.stokesManufacturedP`,
  `Papers.arxiv_2604_15398.stokesManufacturedFx`,
  `Papers.arxiv_2604_15398.stokesManufacturedFy`,
  `Papers.arxiv_2604_15398.stokesManufactured_div_free`,
  `Papers.arxiv_2604_15398.stokesManufactured_boundary_zero`,
  `Papers.arxiv_2604_15398.stokesManufactured_momentum_x`,
  `Papers.arxiv_2604_15398.stokesManufactured_momentum_y`: 2D Stokes manufactured solution.
* `Papers.arxiv_2604_15398.cavityBoundaryUx`, `Papers.arxiv_2604_15398.cavityBoundaryUy`,
  `Papers.arxiv_2604_15398.cavityBoundaryUx_top`,
  `Papers.arxiv_2604_15398.cavityBoundaryUx_of_ne_one`: lid-driven cavity boundary datum.

## Source correspondence

Corresponds to Sections 1, 4.1, and 5 (`paper.tex`,
`arXiv:2604.15398v1`):
* Eqs. (1)–(2) and (62)–(63) (`paper.tex:136-156`, `1193-1240`): `residualRep`, `robustLoss`,
  `robustLoss_eq_norm_residualRep_sq`, `inner_residualRep`, `robustLoss_eq_inner_residualRep`,
  `robustLossGrad`, `hasFDerivAt_robustLoss`, `robustLoss_error_bounds`.
* Eq. (61) (`paper.tex:1128-1137`) and `paper.tex:1057-1058`: `laplaceBilinear`,
  `laplaceOperator`, `laplaceOperator_apply_apply`, `norm_laplaceOperator_apply`,
  `laplace_robustLoss_eq_true_error`, `laplaceManufacturedExact`, `laplaceManufacturedRhs`,
  `laplaceManufacturedExact_boundary_zero`, `laplaceManufacturedExact_grid_mem_D0h`,
  `laplaceManufacturedExact_pde`.
* Eq. (67) (`paper.tex:1481-1499`): `stokesManufacturedUx`, `stokesManufacturedUy`,
  `stokesManufacturedP`, `stokesManufacturedFx`, `stokesManufacturedFy`,
  `stokesManufactured_div_free`, `stokesManufactured_boundary_zero`,
  `stokesManufactured_momentum_x`, `stokesManufactured_momentum_y`.
* Eq. (68) (`paper.tex:1556-1564`): `cavityBoundaryUx`, `cavityBoundaryUy`,
  `cavityBoundaryUx_top`, `cavityBoundaryUx_of_ne_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2604_15398

/-! ### 1. Robust Variational Residual Loss and Two-Sided Error Equivalence -/

/-- Riesz representative $R_u \in V$ of the variational residual $A u - f \in V^*$, characterized
by $\langle R_u, v \rangle_V = (A u - f)(v)$ for all $v \in V$. -/
def residualRep {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) : V :=
  (InnerProductSpace.toDual ℝ V).symm (A u - f)

/-- Robust variational residual loss $\mathcal{L}(u) = \|A u - f\|_{V^*}^2$. -/
def robustLoss {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) : ℝ :=
  ‖A u - f‖ ^ 2

lemma robustLoss_nonneg {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    0 ≤ robustLoss A f u :=
  sq_nonneg _

/-- Identity $\mathcal{L}(u) = \|R_u\|_V^2$ expressing the robust loss in terms of the Riesz
representative $R_u$ of the residual (`paper.tex:138-140`, `paper.tex:1195-1197`, Eq. (62)). -/
theorem robustLoss_eq_norm_residualRep_sq {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    robustLoss A f u = ‖residualRep A f u‖ ^ 2 := by
  rw [robustLoss, residualRep, LinearIsometryEquiv.norm_map]

/-- Defining inner-product relation $\langle R_u, v \rangle_V = (A u - f)(v)$ for the Riesz
representative of the residual (`paper.tex:145-146`, `paper.tex:1201`). -/
@[simp]
theorem inner_residualRep {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) (v : V) :
    ⟪residualRep A f u, v⟫ = (A u - f) v :=
  InnerProductSpace.toDual_symm_apply

/-- Pairing representation $\mathcal{L}(u) = (A u - f)(R_u)$ (`paper.tex:1216`). -/
theorem robustLoss_eq_inner_residualRep {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    robustLoss A f u = (A u - f) (residualRep A f u) := by
  rw [robustLoss_eq_norm_residualRep_sq, ← real_inner_self_eq_norm_sq, inner_residualRep]

/-- Fréchet differential $h \mapsto 2 (A h)(R_u)$ of the robust variational residual loss
$\mathcal{L}(u) = \|A u - f\|_{V^*}^2$, corresponding in matrix form to
$2 A^T G^{-1}(A \bm{v} - \bm{f})$ (`paper.tex:1236-1240`, Eq. (63)). -/
def robustLossGrad {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) : StrongDual ℝ U :=
  (2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (residualRep A f u)).comp A)

@[simp]
theorem robustLossGrad_apply {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u h : U) :
    robustLossGrad A f u h = 2 * (A h) (residualRep A f u) :=
  rfl

/-- Inner-product expression `robustLossGrad A f u h = 2 * ⟪R_u, G⁻¹(A h)⟫_V` (`paper.tex:1239`,
Eq. (63)). -/
theorem robustLossGrad_apply_eq_inner {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u h : U) :
    robustLossGrad A f u h =
      2 * ⟪residualRep A f u, (InnerProductSpace.toDual ℝ V).symm (A h)⟫ := by
  rw [robustLossGrad_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Derivative identity for the robust variational residual loss (`paper.tex:1236-1240`, Eq. (63)):
$\mathcal{L}(u) = (A u - f)^T G^{-1} (A u - f)$ has Fréchet derivative
$h \mapsto 2 (A h)(R_u)$ (i.e., $2 A^T G^{-1}(A u - f)$) at every $u \in U$. -/
theorem hasFDerivAt_robustLoss {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    HasFDerivAt (robustLoss A f) (robustLossGrad A f u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (‖A‖ ^ 2 + 1), by positivity, fun h hh ↦ ?_⟩
  have hrep : residualRep A f (u + h) =
      residualRep A f u + (InnerProductSpace.toDual ℝ V).symm (A h) := by
    simp only [residualRep, map_add, add_sub_right_comm]
  have hdiff : robustLoss A f (u + h) - robustLoss A f u - robustLossGrad A f u h =
      ‖A h‖ ^ 2 := by
    rw [robustLoss_eq_norm_residualRep_sq, robustLoss_eq_norm_residualRep_sq,
      robustLossGrad_apply_eq_inner, hrep, norm_add_sq_real,
      LinearIsometryEquiv.norm_map]
    ring
  rw [hdiff, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_le : ‖A h‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 : ‖A h‖ ≤ ‖A‖ * ‖h‖ := A.le_opNorm h
    nlinarith [norm_nonneg (A h), norm_nonneg A, norm_nonneg h]
  have hdist : ‖h‖ < c / (‖A‖ ^ 2 + 1) := by
    simpa [dist_zero_right] using hh
  have hmul : (‖A‖ ^ 2 + 1) * ‖h‖ ≤ c := by
    have hpos : (0 : ℝ) < ‖A‖ ^ 2 + 1 := by positivity
    exact le_of_lt ((lt_div_iff₀' hpos).mp hdist)
  have hle : ‖A‖ ^ 2 * ‖h‖ ≤ c := by
    nlinarith [norm_nonneg h]
  calc ‖A h‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖h‖ ^ 2 := hnorm_le
    _ = (‖A‖ ^ 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

lemma sqrt_robustLoss_eq_norm {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) (u : U) :
    Real.sqrt (robustLoss A f u) = ‖A u - f‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- Two-sided error equivalence
$\mu^{-1} \sqrt{\mathcal{L}(u)} \le \|u - u_{\mathrm{exact}}\|_U \le
\alpha^{-1} \sqrt{\mathcal{L}(u)}$
between the robust variational residual loss and the true solution error (`paper.tex:150-156`). -/
theorem robustLoss_error_bounds {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ)
    (hcoer : ∀ w : U, α * ‖w‖ ≤ ‖A w‖)
    (hcont : ∀ w : U, ‖A w‖ ≤ μ * ‖w‖)
    {u_exact : U} (hexact : A u_exact = f) (u : U) :
    (1 / μ) * Real.sqrt (robustLoss A f u) ≤ ‖u - u_exact‖ ∧
      ‖u - u_exact‖ ≤ (1 / α) * Real.sqrt (robustLoss A f u) := by
  have hres : A u - f = A (u - u_exact) := by
    rw [map_sub, hexact]
  rw [sqrt_robustLoss_eq_norm, hres]
  refine ⟨?_, ?_⟩
  · have h1 := hcont (u - u_exact)
    rw [one_div, inv_mul_le_iff₀ hμ]
    linarith
  · have h2 := hcoer (u - u_exact)
    rw [one_div, le_inv_mul_iff₀ hα]
    linarith

/-- Under inf-sup stability ($\alpha > 0$), the robust loss vanishes if and only if
$u = u_{\mathrm{exact}}$. -/
theorem robustLoss_eq_zero_iff_eq_exact {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ w : U, α * ‖w‖ ≤ ‖A w‖)
    {u_exact : U} (hexact : A u_exact = f) (u : U) :
    robustLoss A f u = 0 ↔ u = u_exact := by
  constructor
  · intro h0
    have hsqrt : Real.sqrt (robustLoss A f u) = 0 := by rw [h0, Real.sqrt_zero]
    rw [sqrt_robustLoss_eq_norm, ← hexact, ← map_sub] at hsqrt
    have hle : α * ‖u - u_exact‖ ≤ 0 := by linarith [hcoer (u - u_exact)]
    have hnorm : ‖u - u_exact‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  · rintro rfl
    simp [robustLoss, hexact]

/-! ### 2. Discrete Weak Laplace Formulation and Manufactured Solution -/

/-- Discrete Laplace bilinear form
$b(u, v) = (\nabla_{x+} u, \nabla_{x+} v)_h + (\nabla_{y+} u, \nabla_{y+} v)_h$ on $D_{0,h}$
(`paper.tex:1137`). -/
def laplaceBilinear (N : ℕ) [NeZero N] : D0h N →ₗ[ℝ] D0h N →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ⟪diffXPos N u.val, diffXPos N v.val⟫ + ⟪diffYPos N u.val, diffYPos N v.val⟫
      map_add' := fun v w ↦ by
        simp only [D0h.val_add, map_add, inner_add_right]
        ring
      map_smul' := fun r v ↦ by
        simp only [D0h.val_smul, map_smul, inner_smul_right, RingHom.id_apply]
        ring }
  map_add' u v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, D0h.val_add, map_add,
      inner_add_left]
    ring
  map_smul' r u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, D0h.val_smul, map_smul,
      inner_smul_left, starRingEnd_apply, star_trivial, RingHom.id_apply, smul_eq_mul]
    ring

@[simp, grind =]
lemma laplaceBilinear_apply_apply (N : ℕ) [NeZero N] (u v : D0h N) :
    laplaceBilinear N u v =
      ⟪diffXPos N u.val, diffXPos N v.val⟫ + ⟪diffYPos N u.val, diffYPos N v.val⟫ :=
  rfl

/-- Discrete weak Laplace operator $A_h : D_{0,h} \to (D_{0,h})^*$ defined by the Riesz
representation map on $(D_{0,h}, (\cdot, \cdot)_{\nabla, h})$. -/
def laplaceOperator (N : ℕ) [NeZero N] : D0h N →L[ℝ] StrongDual ℝ (D0h N) :=
  (InnerProductSpace.toDual ℝ (D0h N)).toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `laplaceOperator N` reproduces `laplaceBilinear N`. -/
@[simp, grind =]
theorem laplaceOperator_apply_apply (N : ℕ) [NeZero N] (u v : D0h N) :
    laplaceOperator N u v = laplaceBilinear N u v :=
  rfl

/-- Isometry property $\|A_h u\|_{(D_{0,h})^*} = \|u\|_{\nabla, h}$ ($\alpha = \mu = 1$)
(`paper.tex:171-172`). -/
@[simp]
theorem norm_laplaceOperator_apply (N : ℕ) [NeZero N] (u : D0h N) :
    ‖laplaceOperator N u‖ = ‖u‖ :=
  (InnerProductSpace.toDual ℝ (D0h N)).norm_map u

/-- For the discrete weak Laplace problem ($\alpha = \mu = 1$), the square root of the robust
loss equals the true error $\|u - u_{\mathrm{exact}}\|_{\nabla, h}$ (`paper.tex:171-172`). -/
theorem laplace_robustLoss_eq_true_error (N : ℕ) [NeZero N]
    (f : StrongDual ℝ (D0h N)) {u_exact : D0h N}
    (hexact : laplaceOperator N u_exact = f) (u : D0h N) :
    Real.sqrt (robustLoss (laplaceOperator N) f u) = ‖u - u_exact‖ := by
  have hb := robustLoss_error_bounds (laplaceOperator N) f zero_lt_one zero_lt_one
    (fun w ↦ by simp) (fun w ↦ by simp) hexact u
  linarith [hb.1, hb.2]

/-- Manufactured exact solution $u_{\mathrm{exact}}(x, y) = \sin(\pi x)\sin(3\pi y)$ for the
2D Dirichlet Laplace benchmark (`paper.tex:1057`). -/
def laplaceManufacturedExact (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (3 * Real.pi * y)

/-- Manufactured forcing $f(x, y) = -\Delta u_{\mathrm{exact}}(x, y) =
10\pi^2 \sin(\pi x)\sin(3\pi y)$ (`paper.tex:1058`). -/
def laplaceManufacturedRhs (x y : ℝ) : ℝ :=
  10 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (3 * Real.pi * y)

/-- The manufactured Laplace solution vanishes on the boundary $\partial(0, 1)^2$. -/
theorem laplaceManufacturedExact_boundary_zero {x y : ℝ}
    (hb : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    laplaceManufacturedExact x y = 0 := by
  unfold laplaceManufacturedExact
  rcases hb with rfl | rfl | rfl | rfl
  · simp
  · simp [Real.sin_pi]
  · simp
  · exact mul_eq_zero_of_right _ (by simpa [Nat.cast_ofNat] using Real.sin_nat_mul_pi 3)

/-- Pointwise restriction of `laplaceManufacturedExact` to the uniform grid $\Omega_h$ belongs to
$D_{0,h}$ (`paper.tex:1060`). -/
theorem laplaceManufacturedExact_grid_mem_D0h (N : ℕ) [NeZero N] :
    (⟨fun p ↦ laplaceManufacturedExact ((p.1.1 : ℝ) * gridStep N)
      ((p.2.1 : ℝ) * gridStep N)⟩ : Dh N) ∈ D0hSubmodule N := by
  intro p hp
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine laplaceManufacturedExact_boundary_zero ?_
  rcases hp with hi0 | hiN | hj0 | hjN
  · left; simp [hi0]
  · right; left; simp [hiN, gridStep_def, mul_inv_cancel₀ hN]
  · right; right; left; simp [hj0]
  · right; right; right; simp [hjN, gridStep_def, mul_inv_cancel₀ hN]

private lemma hasDerivAt_laplaceManufacturedExact_x (s y : ℝ) :
    HasDerivAt (fun t ↦ laplaceManufacturedExact t y)
      (Real.pi * Real.cos (Real.pi * s) * Real.sin (3 * Real.pi * y)) s := by
  unfold laplaceManufacturedExact
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have h2 := ((Real.hasDerivAt_sin (Real.pi * s)).comp s h1).mul_const
    (Real.sin (3 * Real.pi * y))
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_laplaceManufacturedExact_y (x s : ℝ) :
    HasDerivAt (fun t ↦ laplaceManufacturedExact x t)
      (3 * Real.pi * Real.sin (Real.pi * x) * Real.cos (3 * Real.pi * s)) s := by
  unfold laplaceManufacturedExact
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t) (3 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (3 * Real.pi)
  have h2 := ((Real.hasDerivAt_sin (3 * Real.pi * s)).comp s h1).const_mul
    (Real.sin (Real.pi * x))
  exact h2.congr_deriv (by ring)

/-- Strong-form PDE identity $-\Delta u_{\mathrm{exact}}(x, y) = f(x, y)$ for the manufactured
Laplace solution (`paper.tex:1058`). -/
theorem laplaceManufacturedExact_pde (x y : ℝ) :
    -(deriv (fun s ↦ deriv (fun t ↦ laplaceManufacturedExact t y) s) x +
        deriv (fun s ↦ deriv (fun t ↦ laplaceManufacturedExact x t) s) y) =
      laplaceManufacturedRhs x y := by
  have hdx : (fun s ↦ deriv (fun t ↦ laplaceManufacturedExact t y) s) =
      fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.sin (3 * Real.pi * y) :=
    funext fun s ↦ (hasDerivAt_laplaceManufacturedExact_x s y).deriv
  have hdy : (fun s ↦ deriv (fun t ↦ laplaceManufacturedExact x t) s) =
      fun s ↦ 3 * Real.pi * Real.sin (Real.pi * x) * Real.cos (3 * Real.pi * s) :=
    funext fun s ↦ (hasDerivAt_laplaceManufacturedExact_y x s).deriv
  have h1x : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hdxx : HasDerivAt (fun s ↦ Real.pi * Real.cos (Real.pi * s) * Real.sin (3 * Real.pi * y))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (3 * Real.pi * y))) x :=
    (((Real.hasDerivAt_cos (Real.pi * x)).comp x h1x).const_mul Real.pi).mul_const
      (Real.sin (3 * Real.pi * y)) |>.congr_deriv (by ring)
  have h1y : HasDerivAt (fun s : ℝ ↦ 3 * Real.pi * s) (3 * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (3 * Real.pi)
  have hdyy : HasDerivAt
      (fun s ↦ 3 * Real.pi * Real.sin (Real.pi * x) * Real.cos (3 * Real.pi * s))
      (-(9 * Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (3 * Real.pi * y))) y :=
    (((Real.hasDerivAt_cos (3 * Real.pi * y)).comp y h1y).const_mul
      (3 * Real.pi * Real.sin (Real.pi * x))).congr_deriv (by ring)
  rw [hdx, hdy, hdxx.deriv, hdyy.deriv, laplaceManufacturedRhs]
  ring

/-! ### 3. Stokes Manufactured Solution and Lid-Driven Cavity Boundary Datum -/

/-- Horizontal velocity component $u_x(x, y)$ of the 2D Stokes manufactured solution
(`paper.tex:1485`). -/
def stokesManufacturedUx (x y : ℝ) : ℝ :=
  2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * y * (y - 1) * (2 * y - 1)

/-- Vertical velocity component $u_y(x, y)$ of the 2D Stokes manufactured solution
(`paper.tex:1486`). -/
def stokesManufacturedUy (x y : ℝ) : ℝ :=
  -Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (y - 1) ^ 2 * y ^ 2

/-- Pressure field $p(x, y)$ of the 2D Stokes manufactured solution (`paper.tex:1488-1497`). -/
def stokesManufacturedP (x y : ℝ) : ℝ :=
  -424 + 156 * Real.exp 1 +
    y * (y - 1) * (-456 + Real.exp x * (456 + x ^ 2 * (228 - 5 * y ^ 2 + 5 * y) +
      2 * x * (y ^ 2 - y - 228) + 2 * x ^ 3 * (y ^ 2 - y - 36) + x ^ 4 * (y ^ 2 - y + 12)))

/-- Horizontal body-force component $f_x = -\Delta u_x + \partial_x p$ of the 2D Stokes
manufactured solution (`paper.tex:428`, `paper.tex:1483-1498`). -/
def stokesManufacturedFx (x y : ℝ) : ℝ :=
  Real.exp x *
    (-4 * y + 14 * y ^ 2 - 12 * y ^ 3 + 2 * y ^ 4 +
      16 * x * y - 56 * x * y ^ 2 + 48 * x * y ^ 3 - 8 * x * y ^ 4 +
      12 * x ^ 2 - 38 * x ^ 2 * y + 19 * x ^ 2 * y ^ 2 - 6 * x ^ 2 * y ^ 3 + x ^ 2 * y ^ 4 -
      24 * x ^ 3 + 60 * x ^ 3 * y + 18 * x ^ 3 * y ^ 2 - 36 * x ^ 3 * y ^ 3 + 6 * x ^ 3 * y ^ 4 +
      12 * x ^ 4 - 38 * x ^ 4 * y + 19 * x ^ 4 * y ^ 2 - 6 * x ^ 4 * y ^ 3 + x ^ 4 * y ^ 4)

/-- Vertical body-force component $f_y = -\Delta u_y + \partial_y p$ of the 2D Stokes
manufactured solution (`paper.tex:428`, `paper.tex:1483-1498`). -/
def stokesManufacturedFy (x y : ℝ) : ℝ :=
  456 - 912 * y + Real.exp x *
    (-456 + 912 * y - 6 * y ^ 2 + 12 * y ^ 3 - 6 * y ^ 4 +
      460 * x - 932 * x * y + 6 * x * y ^ 2 + 20 * x * y ^ 3 - 6 * x * y ^ 4 -
      238 * x ^ 2 + 506 * x ^ 2 * y - 11 * x ^ 2 * y ^ 2 - 58 * x ^ 2 * y ^ 3 + 19 * x ^ 2 * y ^ 4 +
      76 * x ^ 3 - 164 * x ^ 3 * y + 22 * x ^ 3 * y ^ 2 - 12 * x ^ 3 * y ^ 3 + 10 * x ^ 3 * y ^ 4 -
      10 * x ^ 4 + 14 * x ^ 4 * y + 7 * x ^ 4 * y ^ 2 + 2 * x ^ 4 * y ^ 3 + x ^ 4 * y ^ 4)

/-- The Stokes manufactured velocity field vanishes identically on $\partial(0, 1)^2$. -/
theorem stokesManufactured_boundary_zero {x y : ℝ}
    (hb : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    stokesManufacturedUx x y = 0 ∧ stokesManufacturedUy x y = 0 := by
  unfold stokesManufacturedUx stokesManufacturedUy
  rcases hb with rfl | rfl | rfl | rfl <;> simp

private lemma hasDerivAt_exp_mul {P : ℝ → ℝ} {p' x : ℝ} (hP : HasDerivAt P p' x) :
    HasDerivAt (fun t ↦ Real.exp t * P t) (Real.exp x * (P x + p')) x := by
  convert (Real.hasDerivAt_exp x).mul hP using 1
  ring

private lemma hasDerivAt_stokesUx_x (s y : ℝ) :
    HasDerivAt (fun t ↦ stokesManufacturedUx t y)
      (Real.exp s * (2 * (s - 1) * s * (s ^ 2 + 3 * s - 2) * y * (y - 1) * (2 * y - 1))) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := hid.sub_const 1
  have hsq1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1) ^ 1 * 1) s := hsub.pow 2
  have hsq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s ^ 1 * 1) s := hid.pow 2
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ 2 * (t - 1) ^ 2 * t ^ 2 * y * (y - 1) * (2 * y - 1))
      ((2 * (2 * (s - 1) ^ 1 * 1) * s ^ 2 + 2 * (s - 1) ^ 2 * (2 * s ^ 1 * 1)) *
        y * (y - 1) * (2 * y - 1)) s :=
    ((((hsq1.const_mul 2).mul hsq2).mul_const y).mul_const (y - 1)).mul_const (2 * y - 1)
  have hfull := hasDerivAt_exp_mul hpoly
  convert hfull using 1
  · ext t; unfold stokesManufacturedUx; ring
  · ring

private lemma hasDerivAt_stokesUx_y (x s : ℝ) :
    HasDerivAt (fun t ↦ stokesManufacturedUx x t)
      (2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * (6 * s ^ 2 - 6 * s + 1)) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := hid.sub_const 1
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 s := by
    simpa using (hid.const_mul 2).sub_const 1
  have hpoly : HasDerivAt (fun t : ℝ ↦ t * (t - 1) * (2 * t - 1))
      ((1 * (s - 1) + s * 1) * (2 * s - 1) + s * (s - 1) * 2) s :=
    (hid.mul hsub).mul hlin
  have hfull := hpoly.const_mul (2 * Real.exp x * (x - 1) ^ 2 * x ^ 2)
  convert hfull using 1
  · ext t; unfold stokesManufacturedUx; ring
  · ring

private lemma hasDerivAt_stokesUy_x (s y : ℝ) :
    HasDerivAt (fun t ↦ stokesManufacturedUy t y)
      (Real.exp s * (-(s ^ 4 + 6 * s ^ 3 + s ^ 2 - 8 * s + 2) * (y - 1) ^ 2 * y ^ 2)) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := hid.sub_const 1
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s ^ 1 * 1) s := hid.pow 2
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 3 * t - 2) (2 * s ^ 1 * 1 + 3 * 1) s :=
    (hsq.add (hid.const_mul 3)).sub_const 2
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ -(t - 1) * t * (t ^ 2 + 3 * t - 2) * (y - 1) ^ 2 * y ^ 2)
      (((-(1 : ℝ) * s + -(s - 1) * 1) * (s ^ 2 + 3 * s - 2) +
        -(s - 1) * s * (2 * s ^ 1 * 1 + 3 * 1)) * (y - 1) ^ 2 * y ^ 2) s :=
    ((((hsub.neg.mul hid).mul hquad).mul_const ((y - 1) ^ 2)).mul_const (y ^ 2))
  have hfull := hasDerivAt_exp_mul hpoly
  convert hfull using 1
  · ext t; unfold stokesManufacturedUy; ring
  · ring

private lemma hasDerivAt_stokesUy_y (x s : ℝ) :
    HasDerivAt (fun t ↦ stokesManufacturedUy x t)
      (-Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (2 * s * (s - 1) * (2 * s - 1))) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := hid.sub_const 1
  have hsq1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1) ^ 1 * 1) s := hsub.pow 2
  have hsq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s ^ 1 * 1) s := hid.pow 2
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 * t ^ 2)
      ((2 * (s - 1) ^ 1 * 1) * s ^ 2 + (s - 1) ^ 2 * (2 * s ^ 1 * 1)) s :=
    hsq1.mul hsq2
  have hfull := hpoly.const_mul (-Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2))
  convert hfull using 1
  · ext t; unfold stokesManufacturedUy; ring
  · ring

/-- Exact divergence-free condition $\partial_x u_x + \partial_y u_y = 0$ for the Stokes
manufactured velocity field (`paper.tex:1483-1487`). -/
theorem stokesManufactured_div_free (x y : ℝ) :
    deriv (fun t ↦ stokesManufacturedUx t y) x +
      deriv (fun t ↦ stokesManufacturedUy x t) y = 0 := by
  rw [(hasDerivAt_stokesUx_x x y).deriv, (hasDerivAt_stokesUy_y x y).deriv]
  ring

/-- Horizontal Stokes momentum equation $-\Delta u_x + \partial_x p = f_x$ for the manufactured
solution (`paper.tex:428`, `paper.tex:1483-1498`). -/
theorem stokesManufactured_momentum_x (x y : ℝ) :
    -(deriv (fun s ↦ deriv (fun t ↦ stokesManufacturedUx t y) s) x +
        deriv (fun s ↦ deriv (fun t ↦ stokesManufacturedUx x t) s) y) +
      deriv (fun t ↦ stokesManufacturedP t y) x = stokesManufacturedFx x y := by
  have hdx : (fun s ↦ deriv (fun t ↦ stokesManufacturedUx t y) s) = fun s ↦
      Real.exp s * (2 * (s - 1) * s * (s ^ 2 + 3 * s - 2) * y * (y - 1) * (2 * y - 1)) :=
    funext fun s ↦ (hasDerivAt_stokesUx_x s y).deriv
  have hdy : (fun s ↦ deriv (fun t ↦ stokesManufacturedUx x t) s) = fun s ↦
      2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * (6 * s ^ 2 - 6 * s + 1) :=
    funext fun s ↦ (hasDerivAt_stokesUx_y x s).deriv
  have hid_x : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hpx1 : HasDerivAt
      (fun t : ℝ ↦ 2 * (t - 1) * t * (t ^ 2 + 3 * t - 2) * y * (y - 1) * (2 * y - 1))
      ((((2 * 1 * x + 2 * (x - 1) * 1) * (x ^ 2 + 3 * x - 2) +
          2 * (x - 1) * x * (2 * x ^ 1 * 1 + 3 * 1)) * y * (y - 1) * (2 * y - 1))) x :=
    ((((((hid_x.sub_const 1).const_mul 2).mul hid_x).mul
      (((hid_x.pow 2).add (hid_x.const_mul 3)).sub_const 2)).mul_const y).mul_const
        (y - 1)).mul_const (2 * y - 1)
  have hdxx := (hasDerivAt_exp_mul hpx1).congr_deriv
    (by ring : _ =
      Real.exp x * (2 * (x ^ 4 + 6 * x ^ 3 + x ^ 2 - 8 * x + 2) * y * (y - 1) * (2 * y - 1)))
  have hid_y : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hdyy : HasDerivAt
      (fun s ↦ 2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * (6 * s ^ 2 - 6 * s + 1))
      (2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * (12 * y - 6)) y := by
    have h0 := (((((hid_y.pow 2).const_mul 6).sub (hid_y.const_mul 6)).add_const 1).const_mul
      (2 * Real.exp x * (x - 1) ^ 2 * x ^ 2)).congr_deriv
      (by ring : _ = 2 * Real.exp x * (x - 1) ^ 2 * x ^ 2 * (12 * y - 6))
    convert h0 using 1
  have hpolyP : HasDerivAt
      (fun t : ℝ ↦ y * (y - 1) * (456 + t ^ 2 * (228 - 5 * y ^ 2 + 5 * y) +
        2 * t * (y ^ 2 - y - 228) + 2 * t ^ 3 * (y ^ 2 - y - 36) + t ^ 4 * (y ^ 2 - y + 12)))
      (y * (y - 1) * ((2 * x ^ 1 * 1) * (228 - 5 * y ^ 2 + 5 * y) +
        2 * 1 * (y ^ 2 - y - 228) + (2 * (3 * x ^ 2 * 1)) * (y ^ 2 - y - 36) +
        (4 * x ^ 3 * 1) * (y ^ 2 - y + 12))) x := by
    have h1 := ((hid_x.pow 2).mul_const (228 - 5 * y ^ 2 + 5 * y)).const_add 456
    have h2 := h1.add ((hid_x.const_mul 2).mul_const (y ^ 2 - y - 228))
    have h3 := h2.add (((hid_x.pow 3).const_mul 2).mul_const (y ^ 2 - y - 36))
    have h4 := h3.add ((hid_x.pow 4).mul_const (y ^ 2 - y + 12))
    exact h4.const_mul (y * (y - 1))
  have hdp_raw := (hasDerivAt_exp_mul hpolyP).const_add
    (-424 + 156 * Real.exp 1 + y * (y - 1) * (-456))
  have hdp_eq : (fun t ↦ -424 + 156 * Real.exp 1 + y * (y - 1) * (-456) +
      Real.exp t * (y * (y - 1) * (456 + t ^ 2 * (228 - 5 * y ^ 2 + 5 * y) +
        2 * t * (y ^ 2 - y - 228) + 2 * t ^ 3 * (y ^ 2 - y - 36) +
        t ^ 4 * (y ^ 2 - y + 12)))) = fun t ↦ stokesManufacturedP t y := by
    ext t; unfold stokesManufacturedP; ring
  rw [hdp_eq] at hdp_raw
  rw [hdx, hdy, hdxx.deriv, hdyy.deriv, hdp_raw.deriv, stokesManufacturedFx]
  ring

/-- Vertical Stokes momentum equation $-\Delta u_y + \partial_y p = f_y$ for the manufactured
solution (`paper.tex:428`, `paper.tex:1483-1498`). -/
theorem stokesManufactured_momentum_y (x y : ℝ) :
    -(deriv (fun s ↦ deriv (fun t ↦ stokesManufacturedUy t y) s) x +
        deriv (fun s ↦ deriv (fun t ↦ stokesManufacturedUy x t) s) y) +
      deriv (fun t ↦ stokesManufacturedP x t) y = stokesManufacturedFy x y := by
  have hdx : (fun s ↦ deriv (fun t ↦ stokesManufacturedUy t y) s) = fun s ↦
      Real.exp s * (-(s ^ 4 + 6 * s ^ 3 + s ^ 2 - 8 * s + 2) * (y - 1) ^ 2 * y ^ 2) :=
    funext fun s ↦ (hasDerivAt_stokesUy_x s y).deriv
  have hdy : (fun s ↦ deriv (fun t ↦ stokesManufacturedUy x t) s) = fun s ↦
      -Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (2 * s * (s - 1) * (2 * s - 1)) :=
    funext fun s ↦ (hasDerivAt_stokesUy_y x s).deriv
  have hid_x : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hpx1 : HasDerivAt
      (fun t : ℝ ↦ -(t ^ 4 + 6 * t ^ 3 + t ^ 2 - 8 * t + 2) * (y - 1) ^ 2 * y ^ 2)
      ((-(4 * x ^ 3 * 1 + 6 * (3 * x ^ 2 * 1) + 2 * x ^ 1 * 1 - 8 * 1)) *
        (y - 1) ^ 2 * y ^ 2) x := by
    have h1 := ((hid_x.pow 4).add ((hid_x.pow 3).const_mul 6)).add (hid_x.pow 2)
    have h2 := ((h1.sub (hid_x.const_mul 8)).add_const 2).neg
    exact (h2.mul_const ((y - 1) ^ 2)).mul_const (y ^ 2)
  have hdxx := (hasDerivAt_exp_mul hpx1).congr_deriv
    (by ring : _ = Real.exp x *
      (-(x ^ 4 + 10 * x ^ 3 + 19 * x ^ 2 - 6 * x - 6) * (y - 1) ^ 2 * y ^ 2))
  have hid_y : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hdyy : HasDerivAt
      (fun s ↦ -Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (2 * s * (s - 1) * (2 * s - 1)))
      (-Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (12 * y ^ 2 - 12 * y + 2)) y := by
    have h0 := ((((hid_y.const_mul 2).mul (hid_y.sub_const 1)).mul
      ((hid_y.const_mul 2).sub_const 1)).const_mul
      (-Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2))).congr_deriv
      (by dsimp only [Pi.mul_apply]; ring :
        _ = -Real.exp x * (x - 1) * x * (x ^ 2 + 3 * x - 2) * (12 * y ^ 2 - 12 * y + 2))
    convert h0 using 1
  have hpolyP : HasDerivAt
      (fun t : ℝ ↦ t * (t - 1) * (-456 + Real.exp x * (456 + x ^ 2 * (228 - 5 * t ^ 2 + 5 * t) +
        2 * x * (t ^ 2 - t - 228) + 2 * x ^ 3 * (t ^ 2 - t - 36) + x ^ 4 * (t ^ 2 - t + 12))))
      ((1 * (y - 1) + y * 1) *
          (-456 + Real.exp x * (456 + x ^ 2 * (228 - 5 * y ^ 2 + 5 * y) +
            2 * x * (y ^ 2 - y - 228) + 2 * x ^ 3 * (y ^ 2 - y - 36) +
            x ^ 4 * (y ^ 2 - y + 12))) +
        y * (y - 1) * (Real.exp x * (x ^ 2 * (-5 * (2 * y ^ 1 * 1) + 5 * 1) +
          2 * x * (2 * y ^ 1 * 1 - 1) + 2 * x ^ 3 * (2 * y ^ 1 * 1 - 1) +
          x ^ 4 * (2 * y ^ 1 * 1 - 1)))) y := by
    have ha := ((((hid_y.pow 2).const_mul (-5)).add (hid_y.const_mul 5)).const_add 228).const_mul
      (x ^ 2)
    have hb := (((hid_y.pow 2).sub hid_y).sub_const 228).const_mul (2 * x)
    have hc := (((hid_y.pow 2).sub hid_y).sub_const 36).const_mul (2 * x ^ 3)
    have hd := (((hid_y.pow 2).sub hid_y).add_const 12).const_mul (x ^ 4)
    have hinner := (((ha.const_add 456).add hb).add hc).add hd
    have hmid := (hinner.const_mul (Real.exp x)).const_add (-456)
    have hprod := (hid_y.mul (hid_y.sub_const 1)).mul hmid
    convert hprod using 1
    · ext t; dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; ring
    · dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; ring
  have hdp_raw := hpolyP.const_add (-424 + 156 * Real.exp 1)
  have hdp_eq : (fun t ↦ -424 + 156 * Real.exp 1 +
      t * (t - 1) * (-456 + Real.exp x * (456 + x ^ 2 * (228 - 5 * t ^ 2 + 5 * t) +
        2 * x * (t ^ 2 - t - 228) + 2 * x ^ 3 * (t ^ 2 - t - 36) +
        x ^ 4 * (t ^ 2 - t + 12)))) = fun t ↦ stokesManufacturedP x t := by
    ext t; unfold stokesManufacturedP; ring
  rw [hdp_eq] at hdp_raw
  rw [hdx, hdy, hdxx.deriv, hdyy.deriv, hdp_raw.deriv, stokesManufacturedFy]
  ring

/-- Horizontal velocity boundary datum $g_1(x, y) = \mathbf{1}_{\{y = 1\}}$ for the 2D
lid-driven cavity flow problem (`paper.tex:1557`). -/
def cavityBoundaryUx (_x y : ℝ) : ℝ :=
  if y = 1 then 1 else 0

/-- Vertical velocity boundary datum $g_2(x, y) = 0$ for the 2D lid-driven cavity flow problem
(`paper.tex:1563`). -/
def cavityBoundaryUy (_x _y : ℝ) : ℝ :=
  0

/-- On the top lid $y = 1$, `cavityBoundaryUx` equals `1`. -/
@[simp]
theorem cavityBoundaryUx_top (x : ℝ) : cavityBoundaryUx x 1 = 1 := by
  simp [cavityBoundaryUx]

/-- Away from $y = 1$, `cavityBoundaryUx` equals `0`. -/
@[simp]
theorem cavityBoundaryUx_of_ne_one (x : ℝ) {y : ℝ} (hy : y ≠ 1) :
    cavityBoundaryUx x y = 0 := by
  simp [cavityBoundaryUx, hy]

@[simp]
theorem cavityBoundaryUy_apply (x y : ℝ) : cavityBoundaryUy x y = 0 :=
  rfl

end Papers.arxiv_2604_15398
