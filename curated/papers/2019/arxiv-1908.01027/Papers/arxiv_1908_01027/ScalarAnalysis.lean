module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1908_01027.BoundaryIMEX1D
public import Papers.arxiv_1908_01027.WenoExtrapolation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boundary Treatment Analysis for One-Dimensional Scalar Conservation Laws

Equivalence between the boundary Runge–Kutta / inverse Lax–Wendroff (ILW) procedure of Zhao and
Huang and the classical intermediate-stage boundary conditions of Carpenter, Gottlieb, Abarbanel,
and Don when specialized to the explicit third-order strong-stability-preserving Runge–Kutta
method (SSP-RK3) on one-dimensional linear and nonlinear scalar conservation laws.

1. **Explicit SSP-RK3 and zero-implicit IMEX embedding**: `explicitIMEXTableau` embeds any
   explicit Butcher tableau into `IMEXButcherTableau`, bridging `shuOsherRK3Tableau` and
   `shuOsherStages` to `IsIMEXHyperbolicStage1D` and `imexHyperbolicStep1D`.
   `shuOsherRK3Stages_one`, `shuOsherRK3Stages_two`, and `shuOsherRK3Stages_three` recover the
   exact Shu–Osher stage equations over any real vector space.
2. **Linear scalar advection and WENO consistency**: `IsScalarConservationSolution1D` defines 1D
   scalar conservation solutions (identified with the 1-component specialization of
   `IsHyperbolicSourceSolution1D`). For smooth solutions of linear advection, differentiating the
   PDE and applying Schwarz symmetry yields the ILW boundary derivatives, Tan–Shu WENO second-
   derivative extrapolation accuracy, exact agreement with Carpenter–Gottlieb–Abarbanel–Don stage
   boundary conditions under exact ILW, and $\mathcal{O}(\Delta t^3)$ consistency under WENO
   extrapolation.
3. **Nonlinear scalar conservation laws**: `nonlinearILWFirst` and `nonlinearILWSecond` match the
   PDE-derived spatial derivatives under positive inflow (`nonlinear_ilw_derivs_of_solution`), and
   the boundary RK stages `nonlinearStage1Boundary`, `nonlinearStage1DerivBoundary`, and
   `nonlinearStage2Boundary` satisfy exact closed-form identities, linear-flux degeneration, and
   $\mathcal{O}(\Delta t^3)$ Taylor consistency against `carpenterStage2BC`.

## Main declarations

- `explicitIMEXTableau`, `explicitIMEXTableau_isDIRKExplicit`,
  `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_explicitIMEXTableau_iff`,
  `Papers.arxiv_1908_01027.imexHyperbolicStep1D_explicitIMEXTableau`,
  `Papers.arxiv_1908_01027.isIMEXHyperbolicStage1D_explicitIMEXTableau_shuOsherRK3`,
  `Papers.arxiv_1908_01027.imexHyperbolicStep1D_explicitIMEXTableau_shuOsherRK3`,
  `Papers.arxiv_1908_01027.shuOsherRK3Stages_one`, `Papers.arxiv_1908_01027.shuOsherRK3Stages_two`,
  `Papers.arxiv_1908_01027.shuOsherRK3Stages_three`.
- `Papers.arxiv_1908_01027.IsScalarConservationSolution1D`,
  `Papers.arxiv_1908_01027.isScalarConservationSolution1D_iff_isHyperbolicSourceSolution1D`,
  `Papers.arxiv_1908_01027.transportWave_isScalarConservationSolution1D`,
  `Papers.arxiv_1908_01027.linear_ilw_derivs_of_solution`,
  `Papers.arxiv_1908_01027.isBigO_wenoExtrapDeriv_two_sub_advection`.
- `linearStage1Boundary`, `linearStage1DerivBoundary`,
  `Papers.arxiv_1908_01027.linearStage2Boundary`, `Papers.arxiv_1908_01027.carpenterStage1BC`,
  `Papers.arxiv_1908_01027.carpenterStage2BC`,
  `Papers.arxiv_1908_01027.linearStage1Boundary_eq_carpenterStage1BC`,
  `deriv_linearStage1_eq`, `linearStage1DerivBoundary_eq`,
  `Papers.arxiv_1908_01027.shuOsherRK3Stages_linearAdvection_boundary`,
  `Papers.arxiv_1908_01027.linearStage2Boundary_eq`,
  `Papers.arxiv_1908_01027.linearStage2Boundary_ilw_eq_carpenterStage2BC`,
  `Papers.arxiv_1908_01027.isBigO_linearStage2Boundary_weno_sub`,
  `Papers.arxiv_1908_01027.isBigO_linearStage2Boundary_weno_cfl_sub`,
  `Papers.arxiv_1908_01027.linearAdvection_stage1_unscaled_counterexample`,
  `Papers.arxiv_1908_01027.linearAdvection_stage2_extra_dt_counterexample`.
- `Papers.arxiv_1908_01027.nonlinearILWFirst`, `Papers.arxiv_1908_01027.nonlinearILWSecond`,
  `Papers.arxiv_1908_01027.nonlinear_ilw_derivs_of_local_solution`,
  `Papers.arxiv_1908_01027.nonlinear_ilw_derivs_of_solution`,
  `nonlinearStage1Boundary`, `nonlinearStage1DerivBoundary`,
  `nonlinearStage2Boundary`, `nonlinearStage1Boundary_eq`,
  `Papers.arxiv_1908_01027.nonlinearStage1DerivBoundary_eq`,
  `Papers.arxiv_1908_01027.nonlinearStage2Boundary_eq`,
  `Papers.arxiv_1908_01027.nonlinearStage2Boundary_affine`,
  `Papers.arxiv_1908_01027.nonlinearStage2Boundary_id`,
  `Papers.arxiv_1908_01027.isBigO_nonlinearStage2Boundary_sub`,
  `Papers.arxiv_1908_01027.burgersCubic_ilw_witness`.

## Source correspondence

`BC_HRS.tex` (`arXiv:1908.01027v1`, Section 4):
- Equations Eq. (4.2), Eqs. (4.2a)–(4.2c): `explicitIMEXTableau`,
  `shuOsherRK3Stages_one`, `shuOsherRK3Stages_two`, `shuOsherRK3Stages_three`,
  `isIMEXHyperbolicStage1D_explicitIMEXTableau_shuOsherRK3`,
  `imexHyperbolicStep1D_explicitIMEXTableau_shuOsherRK3`.
- Subsection 4.1, Eq. (4.1) and Eqs. (4.3)–(4.6):
  `IsScalarConservationSolution1D`, `linear_ilw_derivs_of_solution`,
  `isBigO_wenoExtrapDeriv_two_sub_advection`.
- Subsection 4.1, Eqs. (4.7)–(4.11): `linearStage1Boundary`,
  `linearStage1DerivBoundary`, `linearStage2Boundary`, `carpenterStage1BC`, `carpenterStage2BC`,
  `linearStage1Boundary_eq_carpenterStage1BC`, `deriv_linearStage1_eq`,
  `linearStage1DerivBoundary_eq`, `linearStage2Boundary_eq`,
  `linearStage2Boundary_ilw_eq_carpenterStage2BC`, `isBigO_linearStage2Boundary_weno_sub`,
  `linearAdvection_stage1_unscaled_counterexample`,
  `linearAdvection_stage2_extra_dt_counterexample`.
- Subsection 4.2, Eqs. (4.12)–(4.15): `nonlinearILWFirst`, `nonlinearILWSecond`,
  `nonlinear_ilw_derivs_of_solution`, `nonlinearStage1Boundary`, `nonlinearStage1DerivBoundary`,
  `nonlinearStage2Boundary`, `nonlinearStage1Boundary_eq`, `nonlinearStage1DerivBoundary_eq`,
  `nonlinearStage2Boundary_eq`, `nonlinearStage2Boundary_affine`, `nonlinearStage2Boundary_id`,
  `isBigO_nonlinearStage2Boundary_sub`.

## Formalization Notes

Two typographical slips appear in intermediate displayed equations of Section 4.1 of
`arXiv:1908.01027v1`:
1. In Eq. (4.7) (line 510), the middle expression $u^n_b - \partial_x u^n_b$ omits the
   time-step factor $\Delta t$ present in Eq. (4.2a); the intended formula is
   $u^n_b - \Delta t\,\partial_x u^n_b$, which equals $g(t_n) + \Delta t\,g'(t_n)$
   (`linearStage1Boundary_eq_carpenterStage1BC`), whereas the unscaled middle expression fails
   on $u(t, x) = (t - x)^2$ at $t_n = 1$, $\Delta t = 1/2$
   (`linearAdvection_stage1_unscaled_counterexample`).
2. In Eq. (4.9) (line 527), the right-hand side contains a duplicated $\Delta t$ factor in
   $\frac{1}{4}\Delta t^2 \Delta t\,u^{n,(2)}_b$; the intended coefficient is
   $\frac{1}{4}\Delta t^2\,u^{n,(2)}_b$ (`linearStage2Boundary_eq`), and the duplicated factor
   fails on $u(t, x) = (t - x)^2$ at $t_n = 1$, $\Delta t = 1/2$
   (`linearAdvection_stage2_extra_dt_counterexample`).
-/

public section

namespace Papers.arxiv_1908_01027

open Asymptotics Filter Topology

/-! ### 1. Explicit Third-Order SSP-RK3 Scheme and Zero-Implicit IMEX Embedding -/

section ExplicitSSPRK3

/-- Embeds an `s`-stage Runge–Kutta Butcher tableau `T` as a composite IMEX Butcher tableau whose
implicit constituent `(0, 0, 0)` vanishes identically. -/
def explicitIMEXTableau {s : ℕ} (T : ButcherTableau s) : IMEXButcherTableau s := ⟨⟨0, 0, 0⟩, T⟩
lemma explicitIMEXTableau_def {s : ℕ} (T : ButcherTableau s) :
    explicitIMEXTableau T = ⟨⟨0, 0, 0⟩, T⟩ := by rfl
@[simp, grind =] lemma explicitIMEXTableau_implicit {s : ℕ} (T : ButcherTableau s) :
    (explicitIMEXTableau T).implicit = ⟨0, 0, 0⟩ := by rfl
@[simp, grind =] lemma explicitIMEXTableau_explicit {s : ℕ} (T : ButcherTableau s) :
    (explicitIMEXTableau T).explicit = T := by rfl

/-- If `T` is explicit, its zero-implicit embedding `explicitIMEXTableau T` is DIRK–explicit. -/
theorem explicitIMEXTableau_isDIRKExplicit {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit) :
    (explicitIMEXTableau T).IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff]
  exact ⟨fun _ _ _ ↦ rfl, hT⟩

/-- The semi-discrete IMEX stage system `IsIMEXHyperbolicStage1D` for `explicitIMEXTableau T` is
equivalent to the explicit Runge–Kutta stage equation `T.IsStageSolution` for the convection
operator `u ↦ -dxOp (F ∘ u)`. -/
theorem isIMEXHyperbolicStage1D_explicitIMEXTableau_iff {s M : ℕ} (T : ButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    IsIMEXHyperbolicStage1D (explicitIMEXTableau T) dxOp F Q dt Un Ustage ↔
      T.IsStageSolution (fun u x ↦ -dxOp (F ∘ u) x) dt Un Ustage := by
  simpa only [explicitIMEXTableau_explicit] using
    isIMEXHyperbolicStage1D_iff_of_implicit_matrix_zero (T := explicitIMEXTableau T)
      rfl dxOp F Q dt Un Ustage

/-- The semi-discrete IMEX step readout `imexHyperbolicStep1D` for `explicitIMEXTableau T`
coincides with `T.stageOut` for the convection operator `u ↦ -dxOp (F ∘ u)`. -/
theorem imexHyperbolicStep1D_explicitIMEXTableau {s M : ℕ} (T : ButcherTableau s)
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) (Ustage : Fin s → ℝ → (Fin M → ℝ)) :
    imexHyperbolicStep1D (explicitIMEXTableau T) dxOp F Q dt Un Ustage =
      T.stageOut (fun u x ↦ -dxOp (F ∘ u) x) dt Un Ustage := by
  simpa only [explicitIMEXTableau_explicit] using
    imexHyperbolicStep1D_eq_of_implicit_weights_zero (T := explicitIMEXTableau T)
      rfl dxOp F Q dt Un Ustage

section ShuOsherStages

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- First stage of the explicit third-order SSP-RK3 scheme: $u^{(1)} = u^n + \Delta t\,L(u^n)$. -/
theorem shuOsherRK3Stages_one (L : V → V) (dt : ℝ) (un : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 1 = un + dt • L un := by
  have h1 := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt un) 1).symm
  rw [Fin.sum_univ_three] at h1
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_matrix_one_zero,
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 1),
    shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
    one_smul, zero_smul, add_zero] using h1

/-- Second stage of the explicit third-order SSP-RK3 scheme:
$u^{(2)} = \frac{3}{4}u^n + \frac{1}{4}u^{(1)} + \frac{1}{4}\Delta t\,L(u^{(1)})$. -/
theorem shuOsherRK3Stages_two (L : V → V) (dt : ℝ) (un : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 2 =
      (3 / 4 : ℝ) • un + (1 / 4 : ℝ) • shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 1 +
        ((1 / 4 : ℝ) * dt) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 1) := by
  have h2 := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt un) 2).symm
  rw [Fin.sum_univ_three] at h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (by decide : (2 : Fin 3) ≤ 2),
    zero_smul, add_zero] at h2
  rw [h2, shuOsherRK3Stages_one]
  module

/-- Final readout of the explicit third-order SSP-RK3 scheme:
$u^{(3)} = \frac{1}{3}u^n + \frac{2}{3}u^{(2)} + \frac{2}{3}\Delta t\,L(u^{(2)})$. -/
theorem shuOsherRK3Stages_three (L : V → V) (dt : ℝ) (un : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 3 =
      (1 / 3 : ℝ) • un + (2 / 3 : ℝ) • shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 2 +
        ((2 / 3 : ℝ) * dt) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 2) := by
  have h3 := shuOsherStages_three_eq_stageOut L dt un
  rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at h3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two] at h3
  have h2 := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt un) 2).symm
  rw [Fin.sum_univ_three] at h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (by decide : (2 : Fin 3) ≤ 2),
    zero_smul, add_zero] at h2
  rw [h3, h2]
  module

end ShuOsherStages

/-- The first three Shu–Osher RK3 stages solve `IsIMEXHyperbolicStage1D` for the zero-implicit
embedding `explicitIMEXTableau shuOsherRK3Tableau` and spatial convection operator
`u ↦ -dxOp (F ∘ u)`. -/
theorem isIMEXHyperbolicStage1D_explicitIMEXTableau_shuOsherRK3 {M : ℕ}
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) :
    IsIMEXHyperbolicStage1D (explicitIMEXTableau shuOsherRK3Tableau) dxOp F Q dt Un
      (fun i : Fin 3 ↦
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u x ↦ -dxOp (F ∘ u) x) dt Un i) :=
  (isIMEXHyperbolicStage1D_explicitIMEXTableau_iff shuOsherRK3Tableau dxOp F Q dt Un _).mpr
    (shuOsherRK3Tableau_isStageSolution (fun u x ↦ -dxOp (F ∘ u) x) dt Un)

/-- The IMEX readout `imexHyperbolicStep1D` of `explicitIMEXTableau shuOsherRK3Tableau` evaluated
on the Shu–Osher RK3 stages coincides with the final stage `u^{(3)}`. -/
theorem imexHyperbolicStep1D_explicitIMEXTableau_shuOsherRK3 {M : ℕ}
    (dxOp : (ℝ → (Fin M → ℝ)) → (ℝ → (Fin M → ℝ))) (F Q : (Fin M → ℝ) → (Fin M → ℝ))
    (dt : ℝ) (Un : ℝ → (Fin M → ℝ)) :
    imexHyperbolicStep1D (explicitIMEXTableau shuOsherRK3Tableau) dxOp F Q dt Un
      (fun i : Fin 3 ↦
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u x ↦ -dxOp (F ∘ u) x) dt Un i) =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun u x ↦ -dxOp (F ∘ u) x) dt Un 3 := by
  rw [imexHyperbolicStep1D_explicitIMEXTableau]
  exact (shuOsherStages_three_eq_stageOut (fun u x ↦ -dxOp (F ∘ u) x) dt Un).symm

end ExplicitSSPRK3

/-! ### 2. Scalar Conservation Laws and Inverse Lax–Wendroff Derivatives -/

section ScalarConservationLaw

/-- A spacetime state `u : ℝ → ℝ → ℝ` solves the one-dimensional scalar conservation law
$\partial_t u + \partial_x f(u) = 0$ on a spatial set `Ω : Set ℝ`. -/
def IsScalarConservationSolution1D (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
      DifferentiableAt ℝ (fun ξ ↦ f (u t ξ)) x ∧
      deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0
lemma isScalarConservationSolution1D_def (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set ℝ) :
    IsScalarConservationSolution1D f u Ω =
      ∀ t : ℝ, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ f (u t ξ)) x ∧
          deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0 := by rfl
@[simp, grind =] lemma isScalarConservationSolution1D_iff {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω : Set ℝ} :
    IsScalarConservationSolution1D f u Ω ↔
      ∀ t : ℝ, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
          DifferentiableAt ℝ (fun ξ ↦ f (u t ξ)) x ∧
          deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0 := by rfl

private lemma differentiableAt_const_fin1 (φ : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun τ (_ : Fin 1) ↦ φ τ) t ↔ DifferentiableAt ℝ φ t := by
  let L₁ : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let L₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  exact ⟨fun h ↦ L₀.differentiableAt.comp t h, fun h ↦ L₁.differentiableAt.comp t h⟩

private lemma deriv_const_fin1 (φ : ℝ → ℝ) (t : ℝ) :
    deriv (fun τ (_ : Fin 1) ↦ φ τ) t = fun _ ↦ deriv φ t := by
  let L₁ : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  by_cases hφ : DifferentiableAt ℝ φ t
  · exact (L₁.hasFDerivAt.comp_hasDerivAt t hφ.hasDerivAt).deriv
  · have hφ' : ¬ DifferentiableAt ℝ (fun τ (_ : Fin 1) ↦ φ τ) t :=
      fun h ↦ hφ ((differentiableAt_const_fin1 φ t).mp h)
    rw [deriv_zero_of_not_differentiableAt hφ', deriv_zero_of_not_differentiableAt hφ]; rfl

/-- Exact bridge between `IsScalarConservationSolution1D` and the 1-component vector hyperbolic
balance law `IsHyperbolicSourceSolution1D` with zero source. -/
theorem isScalarConservationSolution1D_iff_isHyperbolicSourceSolution1D
    (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set ℝ) :
    IsScalarConservationSolution1D f u Ω ↔
      IsHyperbolicSourceSolution1D (fun v : Fin 1 → ℝ ↦ fun _ ↦ f (v 0)) 0
        (fun t x _ ↦ u t x) Ω := by
  rw [isScalarConservationSolution1D_iff, isHyperbolicSourceSolution1D_iff]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  rw [differentiableAt_const_fin1 (fun τ ↦ u τ x) t,
    differentiableAt_const_fin1 (fun ξ ↦ f (u t ξ)) x,
    deriv_const_fin1 (fun τ ↦ u τ x) t, deriv_const_fin1 (fun ξ ↦ f (u t ξ)) x]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by ext _; exact h, fun h ↦ congrFun h 0⟩

/-- Every differentiable profile `g : ℝ → ℝ` induces a transport-wave solution
`u(t, x) = g(t - x)` of linear advection $\partial_t u + \partial_x u = 0$ on any spatial set `Ω`
(in particular `Set.Icc 0 1` and `Set.univ`) with left-boundary trace `u(t, 0) = g(t)`. -/
theorem transportWave_isScalarConservationSolution1D {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, DifferentiableAt ℝ g x) (Ω : Set ℝ) :
    IsScalarConservationSolution1D id (fun t x ↦ g (t - x)) Ω ∧
      ∀ t : ℝ, g (t - 0) = g t := by
  refine ⟨fun t x _ ↦ ?_, fun t ↦ by rw [sub_zero]⟩
  have ht : HasDerivAt (fun τ ↦ g (τ - x)) (deriv g (t - x)) t := by
    have h := (hg (t - x)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const x)
    rw [mul_one] at h; exact h
  have hx : HasDerivAt (fun ξ ↦ g (t - ξ)) (-deriv g (t - x)) x := by
    have h := (hg (t - x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub t)
    rw [mul_neg, mul_one] at h; exact h
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
  rw [ht.deriv, show (fun ξ ↦ id (g (t - ξ))) = fun ξ ↦ g (t - ξ) from rfl, hx.deriv]; ring

end ScalarConservationLaw

section MixedPartialHelpers

private lemma contDiffAt_uncurry_pair {u : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} {t x : ℝ}
    (hu : ContDiffAt ℝ n (Function.uncurry u) (t, x)) :
    (ContDiffAt ℝ n (fun τ ↦ u τ x) t) ∧ (ContDiffAt ℝ n (u t) x) :=
  ⟨hu.comp t (contDiffAt_id.prodMk contDiffAt_const),
    hu.comp x (contDiffAt_const.prodMk contDiffAt_id)⟩

private lemma hasDerivAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hW_mem⟩
  have hd1 : ContDiffOn ℝ 1 (deriv f) W :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hW_open).mp (hU_cd.mono hWU)).2.2
  have hd := (hd1.contDiffAt (hW_open.mem_nhds hW_mem)).differentiableAt one_ne_zero
  rw [show iteratedDeriv 2 f x = deriv (deriv f) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hd.hasDerivAt

private lemma hasDerivAt_deriv_time_wrt_space {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun ξ ↦ deriv (fun τ ↦ u τ ξ) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (0, 1) (1, 0)) x := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hW_mem⟩
  have hf1 := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x
    (hf1.comp_hasDerivAt x (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id' x)))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [(hW_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hW_mem]
    with ξ hξ
  have hd := (((hU_cd.mono hWU) (t, ξ) hξ).contDiffAt
    (hW_open.mem_nhds hξ)).differentiableAt two_ne_zero
  exact (hd.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t ξ))).deriv

private lemma hasDerivAt_deriv_space_wrt_time {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun τ ↦ deriv (u τ) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (1, 0) (0, 1)) t := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hW_mem⟩
  have hf1 := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hf1.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x)))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [(hW_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hW_mem]
    with τ hτ
  have hd := (((hU_cd.mono hWU) (τ, x) hτ).contDiffAt
    (hW_open.mem_nhds hτ)).differentiableAt two_ne_zero
  exact (hd.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_const x τ) (hasDerivAt_id' x))).deriv

private lemma ilw_derivs_of_local_solution {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Ω : Set ℝ} {tn δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffAt ℝ 2 f (g tn)) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (tn, 0))
    (hSol : ∀ t ∈ Set.Ioo (tn - δ) (tn + δ), ∀ x ∈ Ω,
      deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t ∈ Set.Ioo (tn - δ) (tn + δ), u t 0 = g t) (hInflow : 0 < deriv f (g tn)) :
    deriv (u tn) 0 = -deriv g tn / deriv f (g tn) ∧
      iteratedDeriv 2 (u tn) 0 =
        (deriv f (g tn) * iteratedDeriv 2 g tn - 2 * iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) /
          deriv f (g tn) ^ 3 := by
  have htn_mem : tn ∈ Set.Ioo (tn - δ) (tn + δ) := ⟨by linarith, by linarith⟩
  have hIoo_nhds : Set.Ioo (tn - δ) (tn + δ) ∈ 𝓝 tn := isOpen_Ioo.mem_nhds htn_mem
  obtain ⟨U, hU_mem, hU_cd⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hW_mem⟩
  obtain ⟨V, hV_mem, hV_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hV_mem with ⟨Vf, hVf_sub, hVf_open, hVf_mem⟩
  have hbc_tn : u tn 0 = g tn := hBC tn htn_mem
  have hVf_mem' : Function.uncurry u (tn, 0) ∈ Vf := by
    simpa only [Function.uncurry_apply_pair, hbc_tn] using hVf_mem
  have hW_int : W ∩ (Function.uncurry u) ⁻¹' Vf ∈ 𝓝 (tn, 0) :=
    inter_mem (hW_open.mem_nhds hW_mem) (hu.continuousAt.preimage_mem_nhds
      (hVf_open.mem_nhds hVf_mem'))
  have hW_slice_t : {τ : ℝ | (τ, (0 : ℝ)) ∈ W ∩ (Function.uncurry u) ⁻¹' Vf} ∈ 𝓝 tn :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hW_int
  have hW_slice_x : {ξ : ℝ | (tn, ξ) ∈ W ∩ (Function.uncurry u) ⁻¹' Vf} ∈ 𝓝 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hW_int
  have hchain_all : ∀ t x, (t, x) ∈ W ∩ (Function.uncurry u) ⁻¹' Vf →
      deriv (fun ξ ↦ f (u t ξ)) x = deriv f (u t x) * deriv (u t) x := fun t x hx ↦ by
    have hux := (contDiffAt_uncurry_pair (((hU_cd.mono hWU) (t, x) hx.1).contDiffAt
      (hW_open.mem_nhds hx.1))).2.differentiableAt two_ne_zero
    have hfux := (((hV_cd.mono hVf_sub) (u t x) hx.2).contDiffAt
      (hVf_open.mem_nhds hx.2)).differentiableAt two_ne_zero
    exact (hfux.hasDerivAt.comp x hux.hasDerivAt).deriv
  have hdt_0 : deriv (fun τ ↦ u τ 0) tn = deriv g tn :=
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hIoo_nhds] with τ hτ; exact hBC τ hτ)
  have hux_eq : deriv (u tn) 0 = -deriv g tn / deriv f (g tn) := by
    have hpde := hSol tn htn_mem 0 h0
    rw [hdt_0, hchain_all tn 0 ⟨hW_mem, hVf_mem'⟩, hbc_tn] at hpde
    rw [eq_div_iff hInflow.ne']; linarith
  have hgt_cd : ContDiffAt ℝ 2 g tn :=
    (contDiffAt_uncurry_pair hu).1.congr_of_eventuallyEq
      (by filter_upwards [hIoo_nhds] with τ hτ; exact (hBC τ hτ).symm)
  have hdg_hasDeriv : HasDerivAt (fun τ ↦ deriv (fun s ↦ u s 0) τ) (iteratedDeriv 2 g tn) tn := by
    refine (hasDerivAt_deriv_of_contDiffAt hgt_cd).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.eventually_mem htn_mem] with τ hτ
    exact (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.eventually_mem hτ] with s hs; exact (hBC s hs).symm)).symm
  have hfd_f_u0 : HasDerivAt (deriv f) (iteratedDeriv 2 f (g tn)) (u tn 0) := by
    rw [hbc_tn]; exact hasDerivAt_deriv_of_contDiffAt hf
  have hut_hasDeriv : HasDerivAt (fun τ ↦ u τ 0) (deriv g tn) tn := by
    rw [← hdt_0]; exact ((contDiffAt_uncurry_pair hu).1.differentiableAt two_ne_zero).hasDerivAt
  have huxt_hasDeriv := hasDerivAt_deriv_space_wrt_time hu
  have huxt' : HasDerivAt (fun τ ↦ deriv (u τ) 0) (deriv (fun τ ↦ deriv (u τ) 0) tn) tn := by
    rwa [← huxt_hasDeriv.deriv] at huxt_hasDeriv
  have hprod_time := (hfd_f_u0.comp tn hut_hasDeriv).mul huxt'
  have hev_time : ∀ᶠ τ in 𝓝 tn,
      deriv (fun s ↦ u s 0) τ + deriv f (u τ 0) * deriv (u τ) 0 = 0 := by
    filter_upwards [hIoo_nhds, hW_slice_t] with τ hτ hWτ
    rw [← hchain_all τ 0 hWτ]; exact hSol τ hτ 0 h0
  have hsum_t : iteratedDeriv 2 g tn +
      (iteratedDeriv 2 f (g tn) * deriv g tn * deriv (u tn) 0 +
        deriv f (g tn) * deriv (fun τ ↦ deriv (u τ) 0) tn) = 0 := by
    have htot := (hdg_hasDeriv.add hprod_time).deriv
    rw [show ((fun τ ↦ deriv (fun s ↦ u s 0) τ) +
        (deriv f ∘ fun τ ↦ u τ 0) * fun τ ↦ deriv (u τ) 0) =
      fun τ ↦ deriv (fun s ↦ u s 0) τ + deriv f (u τ 0) * deriv (u τ) 0 from rfl,
      Filter.EventuallyEq.deriv_eq hev_time, deriv_const'] at htot
    dsimp only [Function.comp_apply] at htot; rw [hbc_tn] at htot; exact htot.symm
  have hux_hasDeriv : HasDerivAt (u tn) (deriv (u tn) 0) 0 :=
    ((contDiffAt_uncurry_pair hu).2.differentiableAt two_ne_zero).hasDerivAt
  have hutx_hasDeriv := hasDerivAt_deriv_time_wrt_space hu
  have huxx_hasDeriv := hasDerivAt_deriv_of_contDiffAt (contDiffAt_uncurry_pair hu).2
  have hprod_space := (hfd_f_u0.comp 0 hux_hasDeriv).mul huxx_hasDeriv
  have hutx' : HasDerivAt (fun ξ ↦ deriv (fun τ ↦ u τ ξ) tn)
      (deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) tn) 0) 0 := by
    rwa [← hutx_hasDeriv.deriv] at hutx_hasDeriv
  have hzero_within : HasDerivWithinAt
      ((fun ξ ↦ deriv (fun τ ↦ u τ ξ) tn) +
        (deriv f ∘ u tn) * fun ξ ↦ deriv (u tn) ξ) 0 Ω 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) Ω (0 : ℝ)).congr_of_eventuallyEq_of_mem ?_ h0
    filter_upwards [nhdsWithin_le_nhds hW_slice_x, self_mem_nhdsWithin] with ξ hWξ hxΩ
    have hsol_ξ := hSol tn htn_mem ξ hxΩ
    rw [hchain_all tn ξ hWξ] at hsol_ξ; exact hsol_ξ
  have hsum_x : deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) tn) 0 +
      (iteratedDeriv 2 f (g tn) * deriv (u tn) 0 * deriv (u tn) 0 +
        deriv f (g tn) * iteratedDeriv 2 (u tn) 0) = 0 := by
    have h := hΩ.eq_deriv _ (hutx'.add hprod_space).hasDerivWithinAt hzero_within
    dsimp only [Function.comp_apply] at h; rwa [hbc_tn] at h
  have hsym : deriv (fun ξ ↦ deriv (fun τ ↦ u τ ξ) tn) 0 = deriv (fun τ ↦ deriv (u τ) 0) tn := by
    rw [hutx_hasDeriv.deriv, huxt_hasDeriv.deriv]
    exact hu.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  have hf_ne : deriv f (g tn) ≠ 0 := hInflow.ne'
  rw [hsym, hux_eq] at hsum_x; rw [hux_eq] at hsum_t
  have hxt_val : deriv (fun τ ↦ deriv (u τ) 0) tn =
      (-iteratedDeriv 2 g tn -
        iteratedDeriv 2 f (g tn) * deriv g tn * (-deriv g tn / deriv f (g tn))) /
        deriv f (g tn) := by rw [eq_div_iff hf_ne]; linarith
  rw [hxt_val] at hsum_x
  refine ⟨hux_eq, ?_⟩
  rw [eq_div_iff (pow_ne_zero 3 hf_ne)]
  have hstep : deriv f (g tn) * iteratedDeriv 2 (u tn) 0 =
      -((-iteratedDeriv 2 g tn -
        iteratedDeriv 2 f (g tn) * deriv g tn * (-deriv g tn / deriv f (g tn))) /
        deriv f (g tn)) -
        iteratedDeriv 2 f (g tn) * (-deriv g tn / deriv f (g tn)) *
          (-deriv g tn / deriv f (g tn)) := by linarith
  rw [show iteratedDeriv 2 (u tn) 0 * deriv f (g tn) ^ 3 =
    (deriv f (g tn) * iteratedDeriv 2 (u tn) 0) * deriv f (g tn) ^ 2 by ring, hstep]
  field_simp; ring

end MixedPartialHelpers

section LinearILW

/-- **Exact PDE-to-ILW derivation for linear advection**: any $C^2$ solution $u$ of
$\partial_t u + \partial_x u = 0$ on $\Omega$ (`0 ∈ Ω`, `UniqueDiffWithinAt ℝ Ω 0`) satisfying
$u(t, 0) = g(t)$ satisfies $u(t_n, 0) = g(t_n)$, $\partial_x u(t_n, 0) = -g'(t_n)$, and
$\partial_{xx} u(t_n, 0) = g''(t_n)$. -/
theorem linear_ilw_derivs_of_solution {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Ω : Set ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hSol : IsScalarConservationSolution1D id u Ω)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t : ℝ, u t 0 = g t) (tn : ℝ) :
    u tn 0 = g tn ∧
      deriv (u tn) 0 = -deriv g tn ∧
      iteratedDeriv 2 (u tn) 0 = iteratedDeriv 2 g tn := by
  have hdf : deriv (id : ℝ → ℝ) (g tn) = 1 := by simp
  have hd2f : iteratedDeriv 2 (id : ℝ → ℝ) (g tn) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from
      funext fun _ ↦ by simp, deriv_const']
  have hilw := ilw_derivs_of_local_solution zero_lt_one contDiff_id.contDiffAt hu.contDiffAt
    (fun t _ x hx ↦ (isScalarConservationSolution1D_iff.mp hSol t x hx).2.2) h0 hΩ
    (fun t _ ↦ hBC t) (by linarith [hdf])
  rw [hdf, hd2f] at hilw
  refine ⟨hBC tn, ?_, ?_⟩
  · simpa only [div_one] using hilw.1
  · simpa only [one_mul, zero_mul, mul_zero, sub_zero, one_pow, div_one] using hilw.2

/-- First-order $\mathcal{O}(\Delta x)$ accuracy of the Tan–Shu WENO second-derivative
extrapolation `wenoExtrapDeriv ... 2` relative to $g''(t_n)$ for smooth solutions of linear
advection. -/
theorem isBigO_wenoExtrapDeriv_two_sub_advection {ε : ℝ} (hε : 0 < ε)
    {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Ω : Set ℝ} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hSol : IsScalarConservationSolution1D id u Ω)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t : ℝ, u t 0 = g t) (tn : ℝ) :
    (fun dx ↦ wenoExtrapDeriv ε dx (fun i : Fin 3 ↦ u tn (halfGridNode dx i)) 2 -
        iteratedDeriv 2 g tn)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dx ↦ dx) := by
  have hu_tn : ContDiff ℝ 3 (u tn) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hilw := (linear_ilw_derivs_of_solution (hu.of_le (by norm_num)) hSol h0 hΩ hBC tn).2.2
  simpa only [hilw] using isBigO_wenoExtrapDeriv_two_sub hε hu_tn

end LinearILW

/-! ### 3. Linear Stage Boundary Consistency, WENO Accuracy, and Errata Counterexamples -/

section LinearStageBoundaries

/-- First-stage boundary value formula for linear advection: $u^n_b - \Delta t\,u^{n,(1)}_b$. -/
noncomputable def linearStage1Boundary (ub0 ub1 dt : ℝ) : ℝ := ub0 - dt * ub1
lemma linearStage1Boundary_def (ub0 ub1 dt : ℝ) :
    linearStage1Boundary ub0 ub1 dt = ub0 - dt * ub1 := by rfl
@[simp, grind =] lemma linearStage1Boundary_apply (ub0 ub1 dt : ℝ) :
    linearStage1Boundary ub0 ub1 dt = ub0 - dt * ub1 := by rfl

/-- First-stage boundary spatial derivative formula for linear advection:
$u^{n,(1)}_b - \Delta t\,u^{n,(2)}_b$. -/
noncomputable def linearStage1DerivBoundary (ub1 ub2 dt : ℝ) : ℝ := ub1 - dt * ub2
lemma linearStage1DerivBoundary_def (ub1 ub2 dt : ℝ) :
    linearStage1DerivBoundary ub1 ub2 dt = ub1 - dt * ub2 := by rfl
@[simp, grind =] lemma linearStage1DerivBoundary_apply (ub1 ub2 dt : ℝ) :
    linearStage1DerivBoundary ub1 ub2 dt = ub1 - dt * ub2 := by rfl

/-- Second-stage boundary value formula for linear advection:
$\frac{3}{4} u^n_b + \frac{1}{4} u^{(1)}_b - \frac{1}{4} \Delta t\,u^{(1),(1)}_b$. -/
noncomputable def linearStage2Boundary (ub0 ub1Stage ub1StageDeriv dt : ℝ) : ℝ :=
  (3 / 4) * ub0 + (1 / 4) * ub1Stage - (1 / 4) * dt * ub1StageDeriv
lemma linearStage2Boundary_def (ub0 ub1Stage ub1StageDeriv dt : ℝ) :
    linearStage2Boundary ub0 ub1Stage ub1StageDeriv dt =
      (3 / 4) * ub0 + (1 / 4) * ub1Stage - (1 / 4) * dt * ub1StageDeriv := by rfl
@[simp, grind =] lemma linearStage2Boundary_apply (ub0 ub1Stage ub1StageDeriv dt : ℝ) :
    linearStage2Boundary ub0 ub1Stage ub1StageDeriv dt =
      (3 / 4) * ub0 + (1 / 4) * ub1Stage - (1 / 4) * dt * ub1StageDeriv := by rfl

/-- First intermediate-stage boundary condition of Carpenter–Gottlieb–Abarbanel–Don:
$g(t_n) + \Delta t\,g'(t_n)$. -/
noncomputable def carpenterStage1BC (g : ℝ → ℝ) (tn dt : ℝ) : ℝ := g tn + dt * deriv g tn
lemma carpenterStage1BC_def (g : ℝ → ℝ) (tn dt : ℝ) :
    carpenterStage1BC g tn dt = g tn + dt * deriv g tn := by rfl
@[simp, grind =] lemma carpenterStage1BC_apply (g : ℝ → ℝ) (tn dt : ℝ) :
    carpenterStage1BC g tn dt = g tn + dt * deriv g tn := by rfl

/-- Second intermediate-stage boundary condition of Carpenter–Gottlieb–Abarbanel–Don:
$g(t_n) + \frac{1}{2}\Delta t\,g'(t_n) + \frac{1}{4}\Delta t^2\,g''(t_n)$. -/
noncomputable def carpenterStage2BC (g : ℝ → ℝ) (tn dt : ℝ) : ℝ :=
  g tn + (1 / 2) * dt * deriv g tn + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g tn
lemma carpenterStage2BC_def (g : ℝ → ℝ) (tn dt : ℝ) :
    carpenterStage2BC g tn dt =
      g tn + (1 / 2) * dt * deriv g tn + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g tn := by rfl
@[simp, grind =] lemma carpenterStage2BC_apply (g : ℝ → ℝ) (tn dt : ℝ) :
    carpenterStage2BC g tn dt =
      g tn + (1 / 2) * dt * deriv g tn + (1 / 4) * dt ^ 2 * iteratedDeriv 2 g tn := by rfl

/-- First-stage boundary identity: substituting $u^n_b = g(t_n)$ and $u^{n,(1)}_b = -g'(t_n)$
into `linearStage1Boundary` yields `carpenterStage1BC g tn dt`. -/
theorem linearStage1Boundary_eq_carpenterStage1BC (g : ℝ → ℝ) (tn dt : ℝ) :
    linearStage1Boundary (g tn) (-deriv g tn) dt = carpenterStage1BC g tn dt := by
  rw [linearStage1Boundary_apply, carpenterStage1BC_apply]; ring

/-- Exact spatial differentiation of the first linear stage $u^{(1)} = u^n - \Delta t\,u^n_x$
at $x = 0$ for any $C^2$ profile `un`. -/
theorem deriv_linearStage1_eq {un : ℝ → ℝ} (hun : ContDiff ℝ 2 un) (dt : ℝ) :
    deriv (fun x ↦ un x - dt * deriv un x) 0 = deriv un 0 - dt * iteratedDeriv 2 un 0 := by
  have h1 : DifferentiableAt ℝ un 0 :=
    (hun.of_le (m := 1) (by norm_num)).differentiable one_ne_zero 0
  exact (h1.hasDerivAt.sub ((hasDerivAt_deriv_of_contDiffAt hun.contDiffAt).const_mul dt)).deriv

/-- Differentiated first-stage boundary derivative identity for linear advection. -/
theorem linearStage1DerivBoundary_eq (g : ℝ → ℝ) (tn ub2 dt : ℝ) :
    linearStage1DerivBoundary (-deriv g tn) ub2 dt = -deriv g tn - dt * ub2 := by
  rw [linearStage1DerivBoundary_apply]

/-- Evaluation of the exact Shu–Osher RK3 stages for linear advection $L(v) = -\partial_x v$ at the
boundary $x = 0$ reproduces `linearStage1Boundary`, `linearStage1DerivBoundary`, and
`linearStage2Boundary`. -/
theorem shuOsherRK3Stages_linearAdvection_boundary {un : ℝ → ℝ} (hun : ContDiff ℝ 2 un)
    (dt : ℝ) :
    let L : (ℝ → ℝ) → (ℝ → ℝ) := fun v x ↦ -deriv v x
    let u1 := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 1
    let u2 := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 2
    u1 0 = linearStage1Boundary (un 0) (deriv un 0) dt ∧
      deriv u1 0 = linearStage1DerivBoundary (deriv un 0) (iteratedDeriv 2 un 0) dt ∧
      u2 0 = linearStage2Boundary (un 0) (u1 0) (deriv u1 0) dt := by
  intro L u1 u2
  have hu1_eq : u1 = fun x ↦ un x - dt * deriv un x := by
    ext x
    change shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 1 x = _
    rw [shuOsherRK3Stages_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L]; ring
  have hu2_0 : u2 0 = linearStage2Boundary (un 0) (u1 0) (deriv u1 0) dt := by
    change shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt un 2 0 = _
    rw [shuOsherRK3Stages_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L, linearStage2Boundary_apply]
    change (3 / 4 : ℝ) * un 0 + (1 / 4 : ℝ) * u1 0 + ((1 / 4 : ℝ) * dt) * (-deriv u1 0) = _
    ring
  exact ⟨by rw [hu1_eq, linearStage1Boundary_apply],
    by rw [hu1_eq, deriv_linearStage1_eq hun dt, linearStage1DerivBoundary_apply], hu2_0⟩

/-- Second-stage boundary algebraic formula in terms of any second-derivative approximation
`ub2`. -/
theorem linearStage2Boundary_eq (g : ℝ → ℝ) (tn ub2 dt : ℝ) :
    linearStage2Boundary (g tn) (carpenterStage1BC g tn dt) (-deriv g tn - dt * ub2) dt =
      g tn + (1 / 2) * dt * deriv g tn + (1 / 4) * dt ^ 2 * ub2 := by
  rw [linearStage2Boundary_apply, carpenterStage1BC_apply]; ring

/-- **Exact Carpenter–Gottlieb–Abarbanel–Don equivalence**: using the ILW second derivative
$u^{n,(2)}_b = g''(t_n)$ makes `linearStage2Boundary` coincide identically with
`carpenterStage2BC g tn dt`. -/
theorem linearStage2Boundary_ilw_eq_carpenterStage2BC (g : ℝ → ℝ) (tn dt : ℝ) :
    linearStage2Boundary (g tn) (carpenterStage1BC g tn dt)
        (-deriv g tn - dt * iteratedDeriv 2 g tn) dt =
      carpenterStage2BC g tn dt := by
  rw [linearStage2Boundary_eq, carpenterStage2BC_apply]

/-- **WENO third-order boundary consistency**: under any mesh-step schedule `dx : ℝ → ℝ` with
`dx → 0+` and `dx = O(dt)` as `dt → 0+`, evaluating `linearStage2Boundary` with the Tan–Shu WENO
extrapolation `wenoExtrapDeriv ε (dx dt) ... 2` agrees with `carpenterStage2BC g tn dt` to
$\mathcal{O}(\Delta t^3)$. -/
theorem isBigO_linearStage2Boundary_weno_sub {ε : ℝ} (hε : 0 < ε)
    {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Ω : Set ℝ} {dx : ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hSol : IsScalarConservationSolution1D id u Ω)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t : ℝ, u t 0 = g t)
    (hTend : Tendsto dx (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)))
    (hdx : dx =O[nhdsWithin 0 (Set.Ioi 0)] id) (tn : ℝ) :
    let ub2 : ℝ → ℝ := fun dt ↦
      wenoExtrapDeriv ε (dx dt) (fun i : Fin 3 ↦ u tn (halfGridNode (dx dt) i)) 2
    (fun dt ↦
        linearStage2Boundary (g tn) (carpenterStage1BC g tn dt) (-deriv g tn - dt * ub2 dt) dt -
          carpenterStage2BC g tn dt)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ 3) := by
  intro ub2
  have hub2 : (fun dt ↦ ub2 dt - iteratedDeriv 2 g tn) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun dt ↦ dt) :=
    ((isBigO_wenoExtrapDeriv_two_sub_advection hε hu hSol h0 hΩ hBC tn).comp_tendsto hTend).trans
      hdx
  have hdt2 : (fun dt : ℝ ↦ (1 / 4 : ℝ) * dt ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun dt ↦ dt ^ 2) := (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine (hdt2.mul hub2).congr (fun dt ↦ ?_) (fun dt ↦ by ring)
  rw [linearStage2Boundary_eq, carpenterStage2BC_apply]; ring

/-- Constant-CFL specialization of `isBigO_linearStage2Boundary_weno_sub` with `dx(dt) = c * dt`
for any fixed positive ratio `0 < c`. -/
theorem isBigO_linearStage2Boundary_weno_cfl_sub {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Ω : Set ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hSol : IsScalarConservationSolution1D id u Ω)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t : ℝ, u t 0 = g t) (tn : ℝ) :
    let ub2 : ℝ → ℝ := fun dt ↦
      wenoExtrapDeriv ε (c * dt) (fun i : Fin 3 ↦ u tn (halfGridNode (c * dt) i)) 2
    (fun dt ↦
        linearStage2Boundary (g tn) (carpenterStage1BC g tn dt) (-deriv g tn - dt * ub2 dt) dt -
          carpenterStage2BC g tn dt)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun dt ↦ dt ^ 3) := by
  have ht0 : Tendsto (fun dt : ℝ ↦ c * dt) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun dt : ℝ ↦ c * dt) := by fun_prop
    simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hTend : Tendsto (fun dt : ℝ ↦ c * dt) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      (by filter_upwards [self_mem_nhdsWithin] with dt hdt; exact mul_pos hc (Set.mem_Ioi.mp hdt))
  exact isBigO_linearStage2Boundary_weno_sub hε hu hSol h0 hΩ hBC hTend
    ((Asymptotics.isBigO_refl id _).const_mul_left c) tn

end LinearStageBoundaries

section ErrataCounterexamples

private lemma quadTransport_props :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (t - x) ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    ContDiff ℝ 3 (Function.uncurry u) ∧ IsScalarConservationSolution1D id u (Set.Icc 0 1) ∧
      (∀ t : ℝ, u t 0 = g t) ∧ deriv (u 1) 0 = -2 ∧ iteratedDeriv 2 (u 1) 0 = 2 ∧
      deriv g 1 = 2 ∧ iteratedDeriv 2 g 1 = 2 := by
  intro u g
  have hcd : ContDiff ℝ 3 (Function.uncurry u) := by
    simpa only [Function.uncurry_def] using (contDiff_fst.sub contDiff_snd).pow 2
  have hsol : IsScalarConservationSolution1D id u (Set.Icc 0 1) :=
    (transportWave_isScalarConservationSolution1D (fun x ↦ differentiableAt_id.pow 2) _).1
  have hbc : ∀ t : ℝ, u t 0 = g t := fun t ↦ by simp [u, g]
  have hilw := linear_ilw_derivs_of_solution (hcd.of_le (by norm_num)) hsol
    (Set.left_mem_Icc.mpr zero_le_one)
    (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one)) hbc 1
  have hdg1 : deriv g 1 = 2 := by
    have hd : HasDerivAt g (2 * 1) 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
    simpa using hd.deriv
  have hd2g1 : iteratedDeriv 2 g 1 = 2 := by
    have hdg : deriv g = fun t : ℝ ↦ 2 * t := funext fun t ↦
      (by simpa using hasDerivAt_pow 2 t : HasDerivAt g (2 * t) t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdg]
    exact (by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2 :
      HasDerivAt (fun t : ℝ ↦ 2 * t) 2 1).deriv
  exact ⟨hcd, hsol, hbc, by linarith [hilw.2.1, hdg1], by linarith [hilw.2.2, hd2g1],
    hdg1, hd2g1⟩

/-- Counterexample on the smooth advection solution $u(t, x) = (t - x)^2$, $g(t) = t^2$, $t_n = 1$,
$\Delta t = 1/2$ demonstrating that the unscaled difference $u^n_b - \partial_x u^n_b$ fails to
equal $g(t_n) + \Delta t\,g'(t_n)$ (giving $3 \neq 2$). -/
theorem linearAdvection_stage1_unscaled_counterexample :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (t - x) ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    let tn : ℝ := 1
    let dt : ℝ := 1 / 2
    ContDiff ℝ 3 (Function.uncurry u) ∧
      IsScalarConservationSolution1D id u (Set.Icc 0 1) ∧
      (∀ t : ℝ, u t 0 = g t) ∧ 0 < tn ∧ 0 < dt ∧
      u tn 0 - deriv (u tn) 0 ≠ g tn + dt * deriv g tn := by
  intro u g tn dt
  obtain ⟨hcd, hsol, hbc, hdu1, _, hdg1, _⟩ := quadTransport_props
  refine ⟨hcd, hsol, hbc, by norm_num, by norm_num, ?_⟩
  rw [show u tn 0 = 1 by simp [u, tn], hdu1, show g tn = 1 by simp [g, tn], hdg1]
  norm_num [dt]

/-- Counterexample on the smooth advection solution $u(t, x) = (t - x)^2$, $g(t) = t^2$, $t_n = 1$,
$\Delta t = 1/2$ demonstrating that a duplicated $\Delta t$ factor in
$g(t_n) + \frac{1}{2}\Delta t\,g'(t_n) + \frac{1}{4}\Delta t^2 \Delta t\,u^{n,(2)}_b$ fails to
equal the second-stage boundary value (giving $13/8 \neq 25/16$). -/
theorem linearAdvection_stage2_extra_dt_counterexample :
    let u : ℝ → ℝ → ℝ := fun t x ↦ (t - x) ^ 2
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    let tn : ℝ := 1
    let dt : ℝ := 1 / 2
    ContDiff ℝ 3 (Function.uncurry u) ∧
      IsScalarConservationSolution1D id u (Set.Icc 0 1) ∧
      (∀ t : ℝ, u t 0 = g t) ∧ 0 < tn ∧ 0 < dt ∧
      linearStage2Boundary (g tn) (carpenterStage1BC g tn dt)
          (-deriv g tn - dt * iteratedDeriv 2 (u tn) 0) dt ≠
        g tn + (1 / 2) * dt * deriv g tn +
          (1 / 4) * dt ^ 2 * dt * iteratedDeriv 2 (u tn) 0 := by
  intro u g tn dt
  obtain ⟨hcd, hsol, hbc, _, hd2u1, hdg1, _⟩ := quadTransport_props
  refine ⟨hcd, hsol, hbc, by norm_num, by norm_num, ?_⟩
  rw [linearStage2Boundary_eq, show g tn = 1 by simp [g, tn], hdg1, hd2u1]
  norm_num [dt]

end ErrataCounterexamples

/-! ### 4. Nonlinear Scalar Conservation Laws (Eqs. (4.12)–(4.15)) -/

section NonlinearScalarLaw

/-- First-order ILW spatial derivative formula at $x_b = 0$ for $\partial_t u + \partial_x f(u) = 0$
with $u(t, 0) = g(t)$: $-\frac{g'(t_n)}{f'(g(t_n))}$. -/
noncomputable def nonlinearILWFirst (f g : ℝ → ℝ) (tn : ℝ) : ℝ := -deriv g tn / deriv f (g tn)
lemma nonlinearILWFirst_def (f g : ℝ → ℝ) (tn : ℝ) :
    nonlinearILWFirst f g tn = -deriv g tn / deriv f (g tn) := by rfl
@[simp, grind =] lemma nonlinearILWFirst_apply (f g : ℝ → ℝ) (tn : ℝ) :
    nonlinearILWFirst f g tn = -deriv g tn / deriv f (g tn) := by rfl

/-- Second-order ILW spatial derivative formula at $x_b = 0$ for
$\partial_t u + \partial_x f(u) = 0$ with $u(t, 0) = g(t)$:
$\frac{f'(g(t_n)) g''(t_n) - 2 f''(g(t_n)) g'(t_n)^2}{f'(g(t_n))^3}$. -/
noncomputable def nonlinearILWSecond (f g : ℝ → ℝ) (tn : ℝ) : ℝ :=
  (deriv f (g tn) * iteratedDeriv 2 g tn - 2 * iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) /
    deriv f (g tn) ^ 3
lemma nonlinearILWSecond_def (f g : ℝ → ℝ) (tn : ℝ) :
    nonlinearILWSecond f g tn =
      (deriv f (g tn) * iteratedDeriv 2 g tn - 2 * iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) /
        deriv f (g tn) ^ 3 := by rfl
@[simp, grind =] lemma nonlinearILWSecond_apply (f g : ℝ → ℝ) (tn : ℝ) :
    nonlinearILWSecond f g tn =
      (deriv f (g tn) * iteratedDeriv 2 g tn - 2 * iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) /
        deriv f (g tn) ^ 3 := by rfl

/-- Local PDE-to-ILW theorem around `(tn, 0)`: if `f` is $C^2$ at `g tn`, `u` is $C^2$ at
`(tn, 0)`, `u` solves $\partial_t u + \partial_x f(u) = 0$ on `(Ioo (tn - δ) (tn + δ)) × Ω`
(`0 < δ`, `0 ∈ Ω`, `UniqueDiffWithinAt ℝ Ω 0`), `u t 0 = g t` near `tn`, and `0 < deriv f (g tn)`,
then $\partial_x u(t_n, 0) = \mathrm{nonlinearILWFirst}(f, g, t_n)$ and
$\partial_{xx} u(t_n, 0) = \mathrm{nonlinearILWSecond}(f, g, t_n)$. -/
theorem nonlinear_ilw_derivs_of_local_solution {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {Ω : Set ℝ} {tn δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffAt ℝ 2 f (g tn)) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (tn, 0))
    (hSol : ∀ t ∈ Set.Ioo (tn - δ) (tn + δ), ∀ x ∈ Ω,
      deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t ∈ Set.Ioo (tn - δ) (tn + δ), u t 0 = g t) (hInflow : 0 < deriv f (g tn)) :
    deriv (u tn) 0 = nonlinearILWFirst f g tn ∧
      iteratedDeriv 2 (u tn) 0 = nonlinearILWSecond f g tn :=
  ilw_derivs_of_local_solution hδ hf hu hSol h0 hΩ hBC hInflow

/-- **Exact PDE-to-ILW derivation for nonlinear scalar conservation laws**:
for any $C^2$ flux `f` and $C^2$ solution `u` of `IsScalarConservationSolution1D f u Ω` with
`0 ∈ Ω`, `UniqueDiffWithinAt ℝ Ω 0`, boundary trace `u t 0 = g t`, and positive inflow
`0 < deriv f (g tn)`, the spatial derivatives $\partial_x u(t_n, 0)$ and
$\partial_{xx} u(t_n, 0)$ agree with `nonlinearILWFirst` and `nonlinearILWSecond`. -/
theorem nonlinear_ilw_derivs_of_solution {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {Ω : Set ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hSol : IsScalarConservationSolution1D f u Ω)
    (h0 : (0 : ℝ) ∈ Ω) (hΩ : UniqueDiffWithinAt ℝ Ω 0)
    (hBC : ∀ t : ℝ, u t 0 = g t) {tn : ℝ} (hInflow : 0 < deriv f (g tn)) :
    deriv (u tn) 0 = nonlinearILWFirst f g tn ∧
      iteratedDeriv 2 (u tn) 0 = nonlinearILWSecond f g tn :=
  nonlinear_ilw_derivs_of_local_solution zero_lt_one hf.contDiffAt hu.contDiffAt
    (fun t _ x hx ↦ (isScalarConservationSolution1D_iff.mp hSol t x hx).2.2) h0 hΩ
    (fun t _ ↦ hBC t) hInflow

/-- First-stage boundary value for the nonlinear scalar conservation law:
$g(t_n) - \Delta t\,f'(g(t_n))\,u^{n,(1)}_b$. -/
noncomputable def nonlinearStage1Boundary (f g : ℝ → ℝ) (tn dt : ℝ) : ℝ :=
  g tn - dt * deriv f (g tn) * nonlinearILWFirst f g tn
lemma nonlinearStage1Boundary_def (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage1Boundary f g tn dt =
      g tn - dt * deriv f (g tn) * nonlinearILWFirst f g tn := by rfl
@[simp, grind =] lemma nonlinearStage1Boundary_apply (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage1Boundary f g tn dt =
      g tn - dt * deriv f (g tn) * nonlinearILWFirst f g tn := by rfl

/-- First-stage boundary spatial derivative for the nonlinear scalar conservation law:
$u^{n,(1)}_b - \Delta t\bigl(f''(g(t_n))\,(u^{n,(1)}_b)^2 + f'(g(t_n))\,u^{n,(2)}_b\bigr)$. -/
noncomputable def nonlinearStage1DerivBoundary (f g : ℝ → ℝ) (tn dt : ℝ) : ℝ :=
  nonlinearILWFirst f g tn -
    dt * (iteratedDeriv 2 f (g tn) * nonlinearILWFirst f g tn ^ 2 +
      deriv f (g tn) * nonlinearILWSecond f g tn)
lemma nonlinearStage1DerivBoundary_def (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage1DerivBoundary f g tn dt =
      nonlinearILWFirst f g tn -
        dt * (iteratedDeriv 2 f (g tn) * nonlinearILWFirst f g tn ^ 2 +
          deriv f (g tn) * nonlinearILWSecond f g tn) := by rfl
@[simp, grind =] lemma nonlinearStage1DerivBoundary_apply (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage1DerivBoundary f g tn dt =
      nonlinearILWFirst f g tn -
        dt * (iteratedDeriv 2 f (g tn) * nonlinearILWFirst f g tn ^ 2 +
          deriv f (g tn) * nonlinearILWSecond f g tn) := by rfl

/-- Second-stage boundary value for the nonlinear scalar conservation law:
$\frac{3}{4} g(t_n) + \frac{1}{4} u^{(1)}_b - \frac{1}{4}\Delta t\,f'(u^{(1)}_b)\,u^{(1),(1)}_b$. -/
noncomputable def nonlinearStage2Boundary (f g : ℝ → ℝ) (tn dt : ℝ) : ℝ :=
  (3 / 4) * g tn + (1 / 4) * nonlinearStage1Boundary f g tn dt -
    (1 / 4) * dt * deriv f (nonlinearStage1Boundary f g tn dt) *
      nonlinearStage1DerivBoundary f g tn dt
lemma nonlinearStage2Boundary_def (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage2Boundary f g tn dt =
      (3 / 4) * g tn + (1 / 4) * nonlinearStage1Boundary f g tn dt -
        (1 / 4) * dt * deriv f (nonlinearStage1Boundary f g tn dt) *
          nonlinearStage1DerivBoundary f g tn dt := by rfl
@[simp, grind =] lemma nonlinearStage2Boundary_apply (f g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage2Boundary f g tn dt =
      (3 / 4) * g tn + (1 / 4) * nonlinearStage1Boundary f g tn dt -
        (1 / 4) * dt * deriv f (nonlinearStage1Boundary f g tn dt) *
          nonlinearStage1DerivBoundary f g tn dt := by rfl

/-- Bridge connecting `IsFirstBoundaryStageVal` and `IsFirstBoundaryStageDeriv` from
`BoundaryIMEX1D` (with `ã = 1`, `a_imp = 0`, `M = 1`, and scalar flux `F(v) = f(v₀)`) to
`nonlinearStage1Boundary` and `nonlinearStage1DerivBoundary`. -/
theorem isFirstBoundaryStage_nonlinear_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (g : ℝ → ℝ)
    (tn dt : ℝ) :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ f (v 0)
    IsFirstBoundaryStageVal 1 0 dt F 0 (fun _ ↦ g tn) (fun _ ↦ nonlinearILWFirst f g tn)
        (fun _ ↦ nonlinearStage1Boundary f g tn dt) ∧
      IsFirstBoundaryStageDeriv 1 0 dt F 0 (fun _ ↦ g tn) (fun _ ↦ nonlinearILWFirst f g tn)
        (fun _ ↦ nonlinearILWSecond f g tn) (fun _ ↦ nonlinearStage1Boundary f g tn dt)
        (fun _ ↦ nonlinearStage1DerivBoundary f g tn dt) := by
  intro F
  let e0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  let k1 : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hf1 : ∀ z, DifferentiableAt ℝ f z := fun z ↦
    (hf.of_le (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hF_fderiv : ∀ v : Fin 1 → ℝ,
      fderiv ℝ F v = (deriv f (v 0)) • (k1.comp e0) := fun v ↦ by
    have h1 : HasFDerivAt (f ∘ e0) ((deriv f (v 0)) • e0) v :=
      (hf1 (v 0)).hasDerivAt.comp_hasFDerivAt v e0.hasFDerivAt
    have h2 : HasFDerivAt F (k1.comp ((deriv f (v 0)) • e0)) v := k1.hasFDerivAt.comp v h1
    rw [h2.fderiv]; ext w _; simp [k1, e0]
  have hF_snd : fderiv ℝ (fderiv ℝ F) (fun _ ↦ g tn) =
      (iteratedDeriv 2 f (g tn)) • (e0.smulRight (k1.comp e0)) := by
    have hfun : fderiv ℝ F = fun v ↦ (deriv f (e0 v)) • (k1.comp e0) := funext hF_fderiv
    have hcomp : HasFDerivAt ((deriv f) ∘ e0)
        ((iteratedDeriv 2 f (g tn)) • e0) (fun _ ↦ g tn) :=
      (hasDerivAt_deriv_of_contDiffAt hf.contDiffAt).comp_hasFDerivAt
        (fun _ ↦ g tn) e0.hasFDerivAt
    have hsm_fd : fderiv ℝ (fun v ↦ (deriv f (e0 v)) • (k1.comp e0)) (fun _ ↦ g tn) =
        ((iteratedDeriv 2 f (g tn)) • e0).smulRight (k1.comp e0) :=
      (hcomp.smul_const (k1.comp e0)).fderiv
    rw [hfun, hsm_fd]; ext v w _; simp [e0, k1]; ring
  refine ⟨?_, ?_⟩
  · rw [isFirstBoundaryStageVal_iff, hF_fderiv]; ext _
    simp only [nonlinearStage1Boundary_apply, one_mul, mul_zero, zero_smul, Pi.zero_apply,
      add_zero, Pi.sub_apply, Pi.smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      e0, k1, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
    ring
  · rw [isFirstBoundaryStageDeriv_iff, hF_snd, hF_fderiv]; ext _
    simp only [nonlinearStage1DerivBoundary_apply, one_mul, mul_zero, zero_smul, Pi.add_apply,
      Pi.zero_apply, add_zero, Pi.sub_apply, Pi.smul_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, e0, k1,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
    ring

/-- First-stage boundary identity for nonlinear scalar conservation laws: under
`0 < deriv f (g tn)`, `nonlinearStage1Boundary f g tn dt = carpenterStage1BC g tn dt`. -/
theorem nonlinearStage1Boundary_eq {f : ℝ → ℝ} (g : ℝ → ℝ) {tn : ℝ}
    (hInflow : 0 < deriv f (g tn)) (dt : ℝ) :
    nonlinearStage1Boundary f g tn dt = carpenterStage1BC g tn dt := by
  have hf_ne : deriv f (g tn) ≠ 0 := hInflow.ne'
  rw [nonlinearStage1Boundary_apply, nonlinearILWFirst_apply, carpenterStage1BC_apply]
  field_simp; ring

/-- Differentiated first-stage boundary identity for nonlinear scalar conservation laws: under
`0 < deriv f (g tn)`,
$u^{(1),(1)}_b = -\frac{g'(t_n)}{f'(g(t_n))} - \Delta t\,\frac{f'(g(t_n))\,g''(t_n) -
f''(g(t_n))\,g'(t_n)^2}{f'(g(t_n))^2}$. -/
theorem nonlinearStage1DerivBoundary_eq {f : ℝ → ℝ} (g : ℝ → ℝ) {tn : ℝ}
    (hInflow : 0 < deriv f (g tn)) (dt : ℝ) :
    nonlinearStage1DerivBoundary f g tn dt =
      -deriv g tn / deriv f (g tn) -
        dt * ((deriv f (g tn) * iteratedDeriv 2 g tn -
          iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) / deriv f (g tn) ^ 2) := by
  have hf_ne : deriv f (g tn) ≠ 0 := hInflow.ne'
  rw [nonlinearStage1DerivBoundary_apply, nonlinearILWFirst_apply, nonlinearILWSecond_apply]
  field_simp; ring

/-- Second-stage boundary algebraic identity for nonlinear scalar conservation laws under
`0 < deriv f (g tn)`. -/
theorem nonlinearStage2Boundary_eq {f : ℝ → ℝ} (g : ℝ → ℝ) {tn : ℝ}
    (hInflow : 0 < deriv f (g tn)) (dt : ℝ) :
    nonlinearStage2Boundary f g tn dt =
      g tn + (1 / 4) * dt * (1 + deriv f (g tn + dt * deriv g tn) / deriv f (g tn)) * deriv g tn +
        (1 / 4) * dt ^ 2 *
          (deriv f (g tn + dt * deriv g tn) *
            (deriv f (g tn) * iteratedDeriv 2 g tn - iteratedDeriv 2 f (g tn) * deriv g tn ^ 2) /
            deriv f (g tn) ^ 2) := by
  have hf_ne : deriv f (g tn) ≠ 0 := hInflow.ne'
  rw [nonlinearStage2Boundary_apply, nonlinearStage1Boundary_eq g hInflow dt,
    carpenterStage1BC_apply, nonlinearStage1DerivBoundary_eq g hInflow dt]
  field_simp; ring

/-- Linear-flux degeneration: for an affine flux $f(z) = a z + b$ with $a > 0$,
`nonlinearStage2Boundary` coincides identically with `carpenterStage2BC g tn dt`. -/
theorem nonlinearStage2Boundary_affine {a b : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage2Boundary (fun z ↦ a * z + b) g tn dt = carpenterStage2BC g tn dt := by
  let f : ℝ → ℝ := fun z ↦ a * z + b
  have hdf : ∀ z : ℝ, deriv f z = a := fun z ↦
    (by simpa only [mul_one, add_zero] using
      ((hasDerivAt_id' z).const_mul a).add_const b : HasDerivAt f a z).deriv
  have hd2f : iteratedDeriv 2 f (g tn) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun _ : ℝ ↦ a from funext hdf,
      deriv_const']
  have hInflow : 0 < deriv f (g tn) := by simpa only [hdf] using ha
  rw [nonlinearStage2Boundary_eq g hInflow dt, hdf, hdf, hd2f, carpenterStage2BC_apply]
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp; ring

/-- Identity-flux specialization (`f = id`) of `nonlinearStage2Boundary_affine`. -/
theorem nonlinearStage2Boundary_id (g : ℝ → ℝ) (tn dt : ℝ) :
    nonlinearStage2Boundary id g tn dt = carpenterStage2BC g tn dt := by
  have h := nonlinearStage2Boundary_affine (a := 1) (b := 0) zero_lt_one g tn dt
  rwa [show (fun z : ℝ ↦ 1 * z + 0) = id by funext z; simp] at h

/-- **Nonlinear $\mathcal{O}(\Delta t^3)$ boundary consistency**: for any $C^3$ flux `f`, any
profile `g : ℝ → ℝ`, and any $t_n$ satisfying positive inflow $f'(g(t_n)) > 0$,
`nonlinearStage2Boundary f g tn dt` differs from `carpenterStage2BC g tn dt` by
$\mathcal{O}(\Delta t^3)$ as $\Delta t \to 0$. -/
theorem isBigO_nonlinearStage2Boundary_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (g : ℝ → ℝ)
    {tn : ℝ} (hInflow : 0 < deriv f (g tn)) :
    (fun dt ↦ nonlinearStage2Boundary f g tn dt - carpenterStage2BC g tn dt)
      =O[nhds 0] (fun dt ↦ dt ^ 3) := by
  let x₀ : ℝ := g tn
  let v₁ : ℝ := deriv g tn
  let v₂ : ℝ := iteratedDeriv 2 g tn
  let f' : ℝ := deriv f x₀
  let f'' : ℝ := iteratedDeriv 2 f x₀
  have hf'_ne : f' ≠ 0 := hInflow.ne'
  have htay_y : (fun y : ℝ ↦ deriv f y - (f' + f'' * (y - x₀))) =O[𝓝 x₀]
      (fun y : ℝ ↦ (y - x₀) ^ 2) := by
    have hlo := (taylor_isLittleO_univ (n := 2) (contDiff_succ_iff_deriv.mp hf).2.2
      (x₀ := x₀)).isBigO
    have hrem : (fun y : ℝ ↦ (((2 : ℕ).factorial : ℝ)⁻¹ * (y - x₀) ^ 2) *
        iteratedDeriv 2 (deriv f) x₀) =O[𝓝 x₀] (fun y : ℝ ↦ (y - x₀) ^ 2) := by
      simpa only [mul_comm _ (iteratedDeriv 2 (deriv f) x₀), mul_assoc] using
        (Asymptotics.isBigO_refl (fun y : ℝ ↦ (y - x₀) ^ 2) (𝓝 x₀)).const_mul_left
          (iteratedDeriv 2 (deriv f) x₀ * ((2 : ℕ).factorial : ℝ)⁻¹)
    have hf'' : iteratedDeriv 1 (deriv f) x₀ = f'' := by
      change iteratedDeriv 1 (deriv f) x₀ = iteratedDeriv 2 f x₀
      rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    refine (hlo.add hrem).congr_left fun y ↦ ?_
    rw [show (2 : ℕ) = 1 + 1 from rfl, taylorWithinEval_succ, iteratedDerivWithin_univ,
      taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
      smul_eq_mul, smul_eq_mul, hf'']
    simp only [Nat.factorial, Nat.cast_one, Nat.cast_zero, Nat.mul_one, one_mul, zero_add]
    ring
  have htend : Tendsto (fun dt : ℝ ↦ x₀ + dt * v₁) (𝓝 0) (𝓝 x₀) := by
    have hcont : Continuous (fun dt : ℝ ↦ x₀ + dt * v₁) := by fun_prop
    simpa only [zero_mul, add_zero] using hcont.tendsto 0
  have hpow2 : (fun dt : ℝ ↦ ((x₀ + dt * v₁) - x₀) ^ 2) =O[𝓝 0] (fun dt ↦ dt ^ 2) := by
    rw [show (fun dt : ℝ ↦ ((x₀ + dt * v₁) - x₀) ^ 2) = fun dt ↦ v₁ ^ 2 * dt ^ 2 by ext dt; ring]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  let R : ℝ → ℝ := fun dt ↦ deriv f (x₀ + dt * v₁) - (f' + dt * v₁ * f'')
  have hR : R =O[𝓝 0] (fun dt ↦ dt ^ 2) :=
    ((htay_y.comp_tendsto htend).trans hpow2).congr_left fun dt ↦ by
      simp only [Function.comp_apply, R]; ring
  have h1 : (fun dt ↦ (1 / 4 : ℝ) * (v₁ / f') * dt * R dt) =O[𝓝 0] (fun dt ↦ dt ^ 3) :=
    (((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).const_mul_left
      ((1 / 4 : ℝ) * (v₁ / f'))).mul hR).congr (fun dt ↦ by ring) (fun dt ↦ by ring)
  have h2 : (fun dt ↦ (1 / 4 : ℝ) * (v₁ * f'' * (f' * v₂ - f'' * v₁ ^ 2) / f' ^ 2) * dt ^ 3)
      =O[𝓝 0] (fun dt ↦ dt ^ 3) := (Asymptotics.isBigO_refl _ _).const_mul_left _
  have hdt4_3 : (fun dt : ℝ ↦ dt ^ 4) =O[𝓝 0] (fun dt ↦ dt ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
      dt ⟨hgt, hlt⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg dt) 3) (abs_le.mpr ⟨hgt.le, hlt.le⟩)
  have h3 : (fun dt ↦ (1 / 4 : ℝ) * ((f' * v₂ - f'' * v₁ ^ 2) / f' ^ 2) * dt ^ 2 * R dt)
      =O[𝓝 0] (fun dt ↦ dt ^ 3) :=
    (((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt ^ 2) (𝓝 0)).const_mul_left
      ((1 / 4 : ℝ) * ((f' * v₂ - f'' * v₁ ^ 2) / f' ^ 2))).mul hR).trans
      (hdt4_3.congr_left fun dt ↦ by ring)
  refine ((h1.add h2).add h3).congr_left fun dt ↦ ?_
  rw [nonlinearStage2Boundary_eq g hInflow dt, carpenterStage2BC_apply]
  simp only [R, x₀, v₁, v₂, f', f'']; field_simp; ring

/-- Non-vacuity witness on the cubic conservation law $\partial_t u + \partial_x (u^3 / 3) = 0$:
the similarity solution $u(t, x) = \sqrt{(x + 1)/(t + 1)}$ on $t > -1/2$, $x \in [0, 1]$ has
positive inflow at $t_n = 0$ with $g(t) = (t + 1)^{-1/2}$, $f'(1) = 1$, $f''(1) = 2$, and matches
`nonlinearILWFirst f g 0 = 1/2` and `nonlinearILWSecond f g 0 = -1/4`, while
`nonlinearStage2Boundary` achieves $\mathcal{O}(\Delta t^3)$ consistency. -/
theorem burgersCubic_ilw_witness :
    let f : ℝ → ℝ := fun z ↦ z ^ 3 / 3
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sqrt ((x + 1) / (t + 1))
    let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 / (t + 1))
    deriv f (g 0) = 1 ∧ iteratedDeriv 2 f (g 0) = 2 ∧
      deriv (u 0) 0 = nonlinearILWFirst f g 0 ∧
      iteratedDeriv 2 (u 0) 0 = nonlinearILWSecond f g 0 ∧
      nonlinearILWFirst f g 0 = 1 / 2 ∧ nonlinearILWSecond f g 0 = -(1 / 4) ∧
      ((fun dt ↦ nonlinearStage2Boundary f g 0 dt - carpenterStage2BC g 0 dt)
        =O[nhds 0] (fun dt ↦ dt ^ 3)) := by
  intro f u g
  have hf_cd : ContDiff ℝ 3 f := (contDiff_id.pow 3).div_const 3
  have hgt_0 : g 0 = 1 := by simp [g]
  have hdf_fun : deriv f = fun z : ℝ ↦ z ^ 2 := funext fun z ↦ by
    have hd : HasDerivAt f (3 * z ^ 2 / 3) z := (hasDerivAt_pow 3 z).div_const 3
    rw [show (3 * z ^ 2 / 3 : ℝ) = z ^ 2 by ring] at hd; exact hd.deriv
  have hdf_0 : deriv f (g 0) = 1 := by rw [hdf_fun, hgt_0]; norm_num
  have hd2f_0 : iteratedDeriv 2 f (g 0) = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdf_fun, hgt_0]
    exact (by simpa using hasDerivAt_pow 2 (1 : ℝ) : HasDerivAt (fun z : ℝ ↦ z ^ 2) 2 1).deriv
  have hu_pos : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ∀ x ∈ Set.Ioo (-(1 / 2 : ℝ)) 2,
      0 < (x + 1) / (t + 1) := fun t ht x hx ↦ div_pos (by linarith [hx.1]) (by linarith [ht.1])
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (0, 0) := by
    have hquot : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.2 + 1) / (p.1 + 1))
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) 2) :=
      (contDiffOn_snd.add contDiffOn_const).div (contDiffOn_fst.add contDiffOn_const)
        fun p hp ↦ by linarith [hp.1.1]
    have hsqrt : ContDiffOn ℝ 2 (Function.uncurry u)
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) 2) := by
      simpa only [Function.uncurry_def] using
        ContDiffOn.sqrt hquot fun p hp ↦ (hu_pos p.1 hp.1 p.2 hp.2).ne'
    exact hsqrt.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  have hsol : ∀ t ∈ Set.Ioo (0 - (1 / 2 : ℝ)) (0 + 1 / 2), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x = 0 := by
    intro t ht x hx
    have ht' : t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by simpa using ht
    have hpos : 0 < (x + 1) / (t + 1) := hu_pos t ht' x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hqt : HasDerivAt (fun τ ↦ (x + 1) / (τ + 1)) (-(x + 1) / (t + 1) ^ 2) t := by
      have h := (hasDerivAt_const t (x + 1)).div ((hasDerivAt_id' t).add_const 1)
        (by linarith [ht'.1])
      change HasDerivAt (fun τ ↦ (x + 1) / (τ + 1)) _ t at h; exact h.congr_deriv (by ring)
    have hqx : HasDerivAt (fun ξ ↦ (ξ + 1) / (t + 1)) (1 / (t + 1)) x := by
      simpa only [div_eq_mul_inv] using ((hasDerivAt_id' x).add_const 1).div_const (t + 1)
    have hf_at : HasDerivAt f ((u t x) ^ 2) (u t x) := by
      have hd := (hasDerivAt_pow 3 (u t x)).div_const 3
      change HasDerivAt f _ (u t x) at hd; exact hd.congr_deriv (by ring)
    have hdx_fu := (hf_at.comp x (hqx.sqrt hpos.ne')).deriv
    change deriv (fun ξ ↦ f (u t ξ)) x = _ at hdx_fu
    rw [(hqt.sqrt hpos.ne').deriv, hdx_fu, Real.sq_sqrt hpos.le]
    have ht1_ne : t + 1 ≠ 0 := by linarith [ht'.1]
    have hsqrt_ne : Real.sqrt ((x + 1) / (t + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp; ring
  have hilw := nonlinear_ilw_derivs_of_local_solution (g := g) (by norm_num : (0 : ℝ) < 1 / 2)
    (hf_cd.of_le (by norm_num)).contDiffAt hu_at hsol (Set.left_mem_Icc.mpr zero_le_one)
    (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one))
    (fun t _ ↦ by simp [u, g]) (by linarith [hdf_0])
  have hsqrt_g : ∀ t : ℝ, -(1 / 2 : ℝ) < t →
      HasDerivAt g (-1 / (2 * (t + 1) ^ 2 * Real.sqrt (1 / (t + 1)))) t := fun t ht ↦ by
    have hq := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).add_const 1) (by linarith)
    have hq' : HasDerivAt (fun τ ↦ 1 / (τ + 1)) (-1 / (t + 1) ^ 2) t := by
      change HasDerivAt (fun τ ↦ 1 / (τ + 1)) _ t at hq; exact hq.congr_deriv (by ring)
    have hs := hq'.sqrt (div_pos one_pos (by linarith)).ne'
    have ht1_ne : t + 1 ≠ 0 := by linarith
    have hsq_ne : Real.sqrt (1 / (t + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos one_pos (by linarith))).ne'
    exact hs.congr_deriv (by field_simp)
  have hdg_0 : deriv g 0 = -(1 / 2) := by rw [(hsqrt_g 0 (by norm_num)).deriv]; norm_num
  have hd2g_0 : iteratedDeriv 2 g 0 = 3 / 4 := by
    have hdg_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv g t = -(1 / (2 * (t + 1) ^ 2 * Real.sqrt (1 / (t + 1)))) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)] with t ⟨ht1, _⟩
      rw [(hsqrt_g t (by linarith)).deriv]; ring
    have hden_at0 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1) ^ 2 * g t) 3 0 := by
      have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1) ^ 2) 4 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).add_const 1).pow 2).const_mul 2).congr_deriv (by norm_num)
      have hm := hp1.mul (hsqrt_g 0 (by norm_num))
      change HasDerivAt (fun t : ℝ ↦ 2 * (t + 1) ^ 2 * g t) _ 0 at hm
      exact hm.congr_deriv (by simp [g]; norm_num)
    have hinv_at0 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * (t + 1) ^ 2 * Real.sqrt (1 / (t + 1)))))
        (3 / 4) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden_at0 (by simp [g])).neg
      change HasDerivAt (fun t : ℝ ↦ -(1 / (2 * (t + 1) ^ 2 * Real.sqrt (1 / (t + 1))))) _ 0 at h
      exact h.congr_deriv (by simp [g]; norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hdg_eq, hinv_at0.deriv]
  exact ⟨hdf_0, hd2f_0, hilw.1, hilw.2,
    by rw [nonlinearILWFirst_apply, hdf_0, hdg_0]; norm_num,
    by rw [nonlinearILWSecond_apply, hdf_0, hd2f_0, hdg_0, hd2g_0]; norm_num,
    isBigO_nonlinearStage2Boundary_sub hf_cd g (by linarith [hdf_0])⟩

end NonlinearScalarLaw

end Papers.arxiv_1908_01027
