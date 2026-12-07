module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_1908_01027.ReactiveEuler2D

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor

/-!
# Local Normal–Tangent 2D IMEX-RK Boundary Treatment and Taylor Ghost Reconstruction

Formalization of the 2D IMEX-RK semi-discretization, normal-ray Taylor ghost reconstruction, and
first-stage boundary value and derivative equations from Section 5 (Eqs. (5.2),
(5.5), (5.7), lines 702–766) of Weifeng Zhao and Juntao Huang,
*Boundary treatment of implicit-explicit Runge-Kutta method for hyperbolic systems with source
terms* (`arXiv:1908.01027v1`).

## Main declarations

- Two-dimensional IMEX-RK stage and step schemes and rotational invariance (Eqs. (5.2),
  (5.5)):
  `Papers.arxiv_1908_01027.IsIMEXReactiveEulerStage2D`,
  `Papers.arxiv_1908_01027.isIMEXReactiveEulerStage2D_iff_of_isDIRKExplicit`,
  `Papers.arxiv_1908_01027.imexReactiveEulerStep2D`,
  `Papers.arxiv_1908_01027.imexReactiveEulerStep2D_rotatedSpatialField`,
  `Papers.arxiv_1908_01027.isIMEXReactiveEulerStage2D_univ_rotatedSpatialField_iff`,
  `Papers.arxiv_1908_01027.isIMEXReactiveEulerStage2D_rotatedSpatialField_image_iff`.
- Third-order normal-ray Taylor ghost-point reconstruction (Eq. (5.7)):
  `Papers.arxiv_1908_01027.normalTaylorGhost2D`,
  `Papers.arxiv_1908_01027.normalTaylorGhost2D_isBigO_localX`,
  `Papers.arxiv_1908_01027.normalTaylorGhost2D_isBigO_normalRay`,
  `Papers.arxiv_1908_01027.invRot_normalTaylorGhost2D_isBigO_normalRay`.
- 2D boundary first-stage value and coupled normal/tangential spatial derivative solvers:
  `Papers.arxiv_1908_01027.IsBoundaryStage2DVal`, `Papers.arxiv_1908_01027.IsBoundaryStage2DDerivX`,
  `Papers.arxiv_1908_01027.IsBoundaryStage2DDerivY`,
  `Papers.arxiv_1908_01027.isBoundaryStage2DVal_of_isIMEXReactiveEulerStage2D`,
  `Papers.arxiv_1908_01027.isBoundaryStage2DDerivX_of_eventually_val`,
  `Papers.arxiv_1908_01027.isBoundaryStage2DDerivY_of_eventually_val`,
  `Papers.arxiv_1908_01027.existsUnique_isBoundaryStage2DDerivX`,
  `Papers.arxiv_1908_01027.existsUnique_isBoundaryStage2DDerivY`,
  `Papers.arxiv_1908_01027.existsUnique_isBoundaryStage2DDerivXY`.

## Source correspondence

- `BC_HRS.tex`, Section 5 (`arXiv:1908.01027v1`):
  - Eqs. (5.2), (5.2a), (5.2b), (5.5),
    (5.5a), (5.5b) (lines 643–654, 702–712):
    `IsIMEXReactiveEulerStage2D`, `imexReactiveEulerStep2D`,
    `isIMEXReactiveEulerStage2D_iff_of_isDIRKExplicit`,
    `imexReactiveEulerStep2D_rotatedSpatialField`,
    `isIMEXReactiveEulerStage2D_univ_rotatedSpatialField_iff`,
    `isIMEXReactiveEulerStage2D_rotatedSpatialField_image_iff`.
  - Eq. (5.7) and boundary first-stage / derivative equations (lines 718–766):
    `normalTaylorGhost2D`, `normalTaylorGhost2D_isBigO_normalRay`,
    `normalTaylorGhost2D_isBigO_localX`, `invRot_normalTaylorGhost2D_isBigO_normalRay`,
    `IsBoundaryStage2DVal`, `IsBoundaryStage2DDerivX`, `IsBoundaryStage2DDerivY`,
    `isBoundaryStage2DVal_of_isIMEXReactiveEulerStage2D`,
    `isBoundaryStage2DDerivX_of_eventually_val`, `isBoundaryStage2DDerivY_of_eventually_val`,
    `existsUnique_isBoundaryStage2DDerivX`, `existsUnique_isBoundaryStage2DDerivY`,
    `existsUnique_isBoundaryStage2DDerivXY`.
-/

public section

namespace Papers.arxiv_1908_01027

open scoped Asymptotics Matrix Topology

/-! ### 1. Two-Dimensional IMEX-RK Stage and Step Schemes with Rotational Covariance -/

section IMEX2D

/-- Semi-discrete IMEX-RK stage equations for the 2D reactive Euler equations on a spatial
domain `Ω`. -/
noncomputable def IsIMEXReactiveEulerStage2D {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (Ω : Set (Fin 2 → ℝ)) : Prop :=
  γ ≠ 1 ∧ ∀ i : Fin s, ∀ xy ∈ Ω,
    U_stage i xy 0 ≠ 0 ∧
      eulerTemperature γ q (U_stage i xy) ≠ 0 ∧
      DifferentiableAt ℝ (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) ∧
      DifferentiableAt ℝ (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1) ∧
      U_stage i xy = U_n xy -
        dt • ∑ j : Fin s, T.explicit.matrix i j •
          (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
            deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) +
        dt • ∑ j : Fin s, T.implicit.matrix i j •
          eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy)

lemma isIMEXReactiveEulerStage2D_def {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (Ω : Set (Fin 2 → ℝ)) :
    IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Ω =
      (γ ≠ 1 ∧ ∀ i : Fin s, ∀ xy ∈ Ω,
        U_stage i xy 0 ≠ 0 ∧
          eulerTemperature γ q (U_stage i xy) ≠ 0 ∧
          DifferentiableAt ℝ (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) ∧
          DifferentiableAt ℝ (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1) ∧
          U_stage i xy = U_n xy -
            dt • ∑ j : Fin s, T.explicit.matrix i j •
              (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
                deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) +
            dt • ∑ j : Fin s, T.implicit.matrix i j •
              eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy)) := by rfl

@[simp, grind =] lemma isIMEXReactiveEulerStage2D_iff {s : ℕ} {T : IMEXButcherTableau s}
    {γ q Ktilde Ttilde dt : ℝ} {U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)} {Ω : Set (Fin 2 → ℝ)} :
    IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Ω ↔
      γ ≠ 1 ∧ ∀ i : Fin s, ∀ xy ∈ Ω,
        U_stage i xy 0 ≠ 0 ∧
          eulerTemperature γ q (U_stage i xy) ≠ 0 ∧
          DifferentiableAt ℝ (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) ∧
          DifferentiableAt ℝ (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1) ∧
          U_stage i xy = U_n xy -
            dt • ∑ j : Fin s, T.explicit.matrix i j •
              (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
                deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) +
            dt • ∑ j : Fin s, T.implicit.matrix i j •
              eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy) := by rfl

/-- Explicit reduction of `IsIMEXReactiveEulerStage2D` when `T` is DIRK–explicit, with sums
restricted to `j < i` for the flux divergence and `j ≤ i` for the Arrhenius source. -/
theorem isIMEXReactiveEulerStage2D_iff_of_isDIRKExplicit {s : ℕ} {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (γ q Ktilde Ttilde dt : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (Ω : Set (Fin 2 → ℝ)) :
    IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Ω ↔
      γ ≠ 1 ∧ ∀ i : Fin s, ∀ xy ∈ Ω,
        U_stage i xy 0 ≠ 0 ∧
          eulerTemperature γ q (U_stage i xy) ≠ 0 ∧
          DifferentiableAt ℝ (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) ∧
          DifferentiableAt ℝ (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1) ∧
          U_stage i xy = U_n xy -
            dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j •
              (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
                deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) +
            dt • ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j •
              eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy) := by
  rw [isIMEXReactiveEulerStage2D_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall₂_congr fun xy _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hE : (∑ j : Fin s, T.explicit.matrix i j •
      (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
        deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1))) =
      ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j •
        (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
          deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    rw [hDIRK.2 i j (le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)),
      zero_smul]
  have hI : (∑ j : Fin s, T.implicit.matrix i j •
      eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy)) =
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j •
        eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    rw [hDIRK.1 i j (lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)),
      zero_smul]
  rw [hE, hI]

/-- Time-level IMEX-RK readout update `U^{n+1}` for the 2D reactive Euler equations. -/
noncomputable def imexReactiveEulerStep2D {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (xy : Fin 2 → ℝ) : Fin 5 → ℝ :=
  U_n xy -
    dt • ∑ i : Fin s, T.explicit.weights i •
      (deriv (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) +
        deriv (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1)) +
    dt • ∑ i : Fin s, T.implicit.weights i •
      eulerArrheniusSource Ktilde Ttilde γ q (U_stage i xy)

lemma imexReactiveEulerStep2D_def {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (xy : Fin 2 → ℝ) :
    imexReactiveEulerStep2D T γ q Ktilde Ttilde dt U_n U_stage xy =
      U_n xy -
        dt • ∑ i : Fin s, T.explicit.weights i •
          (deriv (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) +
            deriv (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1)) +
        dt • ∑ i : Fin s, T.implicit.weights i •
          eulerArrheniusSource Ktilde Ttilde γ q (U_stage i xy) := by rfl

@[simp, grind =] lemma imexReactiveEulerStep2D_apply {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (xy : Fin 2 → ℝ) :
    imexReactiveEulerStep2D T γ q Ktilde Ttilde dt U_n U_stage xy =
      U_n xy -
        dt • ∑ i : Fin s, T.explicit.weights i •
          (deriv (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) +
            deriv (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1)) +
        dt • ∑ i : Fin s, T.implicit.weights i •
          eulerArrheniusSource Ktilde Ttilde γ q (U_stage i xy) := by rfl

private lemma mulVec_sum_smul {n : Type*} [Fintype n] {ι : Type*} (s : Finset ι)
    (M : Matrix n n ℝ) (w : ι → ℝ) (v : ι → (n → ℝ)) :
    M *ᵥ (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i • (M *ᵥ v i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Matrix.mulVec_add, Matrix.mulVec_smul, ih, Finset.sum_cons]

/-- **Rotational equivariance of the 2D IMEX-RK time-step update**: transforming `U_n` and stage
fields `U_stage i` by `rotatedSpatialField θ` commutes with `imexReactiveEulerStep2D` whenever
each `U_stage i` is differentiable at `coordRotMatrix (-θ) *ᵥ xyHat` with nonzero density. -/
theorem imexReactiveEulerStep2D_rotatedSpatialField {s : ℕ} (T : IMEXButcherTableau s)
    (γ q Ktilde Ttilde dt θ : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ)) {xyHat : Fin 2 → ℝ}
    (hdiff : ∀ i : Fin s, DifferentiableAt ℝ (U_stage i) (coordRotMatrix (-θ) *ᵥ xyHat))
    (hρ : ∀ i : Fin s, U_stage i (coordRotMatrix (-θ) *ᵥ xyHat) 0 ≠ 0) :
    imexReactiveEulerStep2D T γ q Ktilde Ttilde dt
        (rotatedSpatialField θ U_n) (fun i ↦ rotatedSpatialField θ (U_stage i)) xyHat =
      stateRotMatrix θ *ᵥ
        imexReactiveEulerStep2D T γ q Ktilde Ttilde dt U_n U_stage
          (coordRotMatrix (-θ) *ᵥ xyHat) := by
  let xy : Fin 2 → ℝ := coordRotMatrix (-θ) *ᵥ xyHat
  have hdiv : ∀ i : Fin s,
      deriv (fun ξ ↦ eulerFluxX γ q (rotatedSpatialField θ (U_stage i) ![ξ, xyHat 1])) (xyHat 0) +
        deriv (fun η ↦ eulerFluxY γ q (rotatedSpatialField θ (U_stage i) ![xyHat 0, η]))
          (xyHat 1) =
      stateRotMatrix θ *ᵥ
        (deriv (fun ξ ↦ eulerFluxX γ q (U_stage i ![ξ, xy 1])) (xy 0) +
          deriv (fun η ↦ eulerFluxY γ q (U_stage i ![xy 0, η])) (xy 1)) :=
    fun i ↦ eulerFluxDiv_rotatedSpatialField γ q θ (hdiff i) (hρ i)
  have hsrc : ∀ i : Fin s,
      eulerArrheniusSource Ktilde Ttilde γ q (rotatedSpatialField θ (U_stage i) xyHat) =
        stateRotMatrix θ *ᵥ eulerArrheniusSource Ktilde Ttilde γ q (U_stage i xy) := by
    intro i; rw [rotatedSpatialField_apply]
    exact eulerArrheniusSource_stateRotMatrix Ktilde Ttilde γ q θ (U_stage i xy)
  rw [imexReactiveEulerStep2D_apply, imexReactiveEulerStep2D_apply, rotatedSpatialField_apply]
  simp_rw [hdiv, hsrc, ← mulVec_sum_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_add]
  rfl

private lemma differentiableAt_rotatedSpatialField (θ : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xyHat : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V (coordRotMatrix (-θ) *ᵥ xyHat)) :
    DifferentiableAt ℝ (rotatedSpatialField θ V) xyHat := by
  rw [rotatedSpatialField_def]
  exact (((stateRotMatrix θ).mulVecLin.toContinuousLinearMap.differentiableAt.comp
    (coordRotMatrix (-θ) *ᵥ xyHat) hV).comp xyHat
    (coordRotMatrix (-θ)).mulVecLin.toContinuousLinearMap.differentiableAt)

private lemma differentiableAt_eulerFluxX_xSlice (γ q : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xy : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V xy) (hρ : V xy 0 ≠ 0) :
    DifferentiableAt ℝ (fun ξ ↦ eulerFluxX γ q (V ![ξ, xy 1])) (xy 0) := by
  have hxy : ![xy 0, xy 1] = xy := by ext i; fin_cases i <;> rfl
  have hx : DifferentiableAt ℝ (fun ξ : ℝ ↦ (![ξ, xy 1] : Fin 2 → ℝ)) (xy 0) :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> [exact differentiableAt_id; exact differentiableAt_const _]
  exact (differentiableAt_eulerFluxX γ q (by simpa [hxy] using hρ)).comp (xy 0)
    ((hxy ▸ hV).comp (xy 0) hx)

private lemma differentiableAt_eulerFluxY_ySlice (γ q : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xy : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V xy) (hρ : V xy 0 ≠ 0) :
    DifferentiableAt ℝ (fun η ↦ eulerFluxY γ q (V ![xy 0, η])) (xy 1) := by
  have hxy : ![xy 0, xy 1] = xy := by ext i; fin_cases i <;> rfl
  have hy : DifferentiableAt ℝ (fun η : ℝ ↦ (![xy 0, η] : Fin 2 → ℝ)) (xy 1) :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> [exact differentiableAt_const _; exact differentiableAt_id]
  exact (differentiableAt_eulerFluxY γ q (by simpa [hxy] using hρ)).comp (xy 1)
    ((hxy ▸ hV).comp (xy 1) hy)

/-- **Global rotational invariance of 2D IMEX-RK stages**: `U_stage` satisfies
`IsIMEXReactiveEulerStage2D` on `ℝ^2` if and only if `fun i ↦ rotatedSpatialField θ (U_stage i)`
satisfies `IsIMEXReactiveEulerStage2D` on `ℝ^2`. -/
theorem isIMEXReactiveEulerStage2D_univ_rotatedSpatialField_iff {s : ℕ}
    (T : IMEXButcherTableau s) (γ q Ktilde Ttilde dt θ : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (hdiff : ∀ i : Fin s, ∀ xy, DifferentiableAt ℝ (U_stage i) xy)
    (hρ : ∀ i : Fin s, ∀ xy, U_stage i xy 0 ≠ 0) :
    IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Set.univ ↔
      IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt
        (rotatedSpatialField θ U_n) (fun i ↦ rotatedSpatialField θ (U_stage i)) Set.univ := by
  have heq : ∀ i xyHat,
      (rotatedSpatialField θ (U_stage i) xyHat =
        rotatedSpatialField θ U_n xyHat -
          dt • ∑ j : Fin s, T.explicit.matrix i j •
            (deriv (fun ξ ↦ eulerFluxX γ q (rotatedSpatialField θ (U_stage j) ![ξ, xyHat 1]))
                (xyHat 0) +
              deriv (fun η ↦ eulerFluxY γ q (rotatedSpatialField θ (U_stage j) ![xyHat 0, η]))
                (xyHat 1)) +
          dt • ∑ j : Fin s, T.implicit.matrix i j •
            eulerArrheniusSource Ktilde Ttilde γ q (rotatedSpatialField θ (U_stage j) xyHat)) ↔
      (U_stage i (coordRotMatrix (-θ) *ᵥ xyHat) =
        U_n (coordRotMatrix (-θ) *ᵥ xyHat) -
          dt • ∑ j : Fin s, T.explicit.matrix i j •
            (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, (coordRotMatrix (-θ) *ᵥ xyHat) 1]))
                ((coordRotMatrix (-θ) *ᵥ xyHat) 0) +
              deriv (fun η ↦ eulerFluxY γ q (U_stage j ![(coordRotMatrix (-θ) *ᵥ xyHat) 0, η]))
                ((coordRotMatrix (-θ) *ᵥ xyHat) 1)) +
          dt • ∑ j : Fin s, T.implicit.matrix i j •
            eulerArrheniusSource Ktilde Ttilde γ q
              (U_stage j (coordRotMatrix (-θ) *ᵥ xyHat))) := by
    intro i xyHat
    let xy : Fin 2 → ℝ := coordRotMatrix (-θ) *ᵥ xyHat
    have hdiv : ∀ j : Fin s,
        deriv (fun ξ ↦ eulerFluxX γ q (rotatedSpatialField θ (U_stage j) ![ξ, xyHat 1]))
            (xyHat 0) +
          deriv (fun η ↦ eulerFluxY γ q (rotatedSpatialField θ (U_stage j) ![xyHat 0, η]))
            (xyHat 1) =
        stateRotMatrix θ *ᵥ
          (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
            deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) :=
      fun j ↦ eulerFluxDiv_rotatedSpatialField γ q θ (hdiff j xy) (hρ j xy)
    have hsrc : ∀ j : Fin s,
        eulerArrheniusSource Ktilde Ttilde γ q (rotatedSpatialField θ (U_stage j) xyHat) =
          stateRotMatrix θ *ᵥ eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy) := by
      intro j; rw [rotatedSpatialField_apply]
      exact eulerArrheniusSource_stateRotMatrix Ktilde Ttilde γ q θ (U_stage j xy)
    rw [rotatedSpatialField_apply θ (U_stage i), rotatedSpatialField_apply θ U_n]
    simp_rw [hdiv, hsrc, ← mulVec_sum_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_add]
    constructor
    · intro h
      have h' := congrArg (stateRotMatrix (-θ) *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec] at h'
    · intro h; exact congrArg (stateRotMatrix θ *ᵥ ·) h
  constructor
  · intro h
    refine ⟨h.1, fun i xyHat _ ↦ ?_⟩
    let xy : Fin 2 → ℝ := coordRotMatrix (-θ) *ᵥ xyHat
    have hmem := h.2 i xy (Set.mem_univ _)
    have hdiff_rot : DifferentiableAt ℝ (rotatedSpatialField θ (U_stage i)) xyHat :=
      differentiableAt_rotatedSpatialField θ (hdiff i xy)
    have hρ_rot : rotatedSpatialField θ (U_stage i) xyHat 0 ≠ 0 := by
      simpa [rotatedSpatialField_apply, xy] using hρ i xy
    have hT_rot : eulerTemperature γ q (rotatedSpatialField θ (U_stage i) xyHat) ≠ 0 := by
      simpa [rotatedSpatialField_apply, xy] using hmem.2.1
    exact ⟨hρ_rot, hT_rot,
      differentiableAt_eulerFluxX_xSlice γ q hdiff_rot hρ_rot,
      differentiableAt_eulerFluxY_ySlice γ q hdiff_rot hρ_rot,
      (heq i xyHat).mpr hmem.2.2.2.2⟩
  · intro h
    refine ⟨h.1, fun i xy _ ↦ ?_⟩
    have hback : coordRotMatrix (-θ) *ᵥ (coordRotMatrix θ *ᵥ xy) = xy := by
      rw [Matrix.mulVec_mulVec, coordRotMatrix_neg_mul, Matrix.one_mulVec]
    have hmem := h.2 i (coordRotMatrix θ *ᵥ xy) (Set.mem_univ _)
    have hT : eulerTemperature γ q (U_stage i xy) ≠ 0 := by
      simpa [rotatedSpatialField_apply, hback] using hmem.2.1
    have h1 := (heq i (coordRotMatrix θ *ᵥ xy)).mp hmem.2.2.2.2
    rw [hback] at h1
    exact ⟨hρ i xy, hT,
      differentiableAt_eulerFluxX_xSlice γ q (hdiff i xy) (hρ i xy),
      differentiableAt_eulerFluxY_ySlice γ q (hdiff i xy) (hρ i xy),
      h1⟩

/-- **Domain-local rotational invariance of 2D IMEX-RK stages**: `U_stage` satisfies
`IsIMEXReactiveEulerStage2D` on `Ω` iff `fun i ↦ rotatedSpatialField θ (U_stage i)` satisfies
`IsIMEXReactiveEulerStage2D` on `(coordRotMatrix θ *ᵥ ·) '' Ω`. -/
theorem isIMEXReactiveEulerStage2D_rotatedSpatialField_image_iff {s : ℕ}
    (T : IMEXButcherTableau s) (γ q Ktilde Ttilde dt θ : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U_stage : Fin s → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    {Ω : Set (Fin 2 → ℝ)}
    (hdiff : ∀ i : Fin s, ∀ xy ∈ Ω, DifferentiableAt ℝ (U_stage i) xy)
    (hρ : ∀ i : Fin s, ∀ xy ∈ Ω, U_stage i xy 0 ≠ 0) :
    IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Ω ↔
      IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt
        (rotatedSpatialField θ U_n) (fun i ↦ rotatedSpatialField θ (U_stage i))
        ((fun xy ↦ coordRotMatrix θ *ᵥ xy) '' Ω) := by
  have hback : ∀ xy : Fin 2 → ℝ, coordRotMatrix (-θ) *ᵥ (coordRotMatrix θ *ᵥ xy) = xy :=
    fun xy ↦ by rw [Matrix.mulVec_mulVec, coordRotMatrix_neg_mul, Matrix.one_mulVec]
  have hdiv : ∀ j : Fin s, ∀ xy ∈ Ω,
      deriv (fun ξ ↦ eulerFluxX γ q
          (rotatedSpatialField θ (U_stage j) ![ξ, (coordRotMatrix θ *ᵥ xy) 1]))
          ((coordRotMatrix θ *ᵥ xy) 0) +
        deriv (fun η ↦ eulerFluxY γ q
          (rotatedSpatialField θ (U_stage j) ![(coordRotMatrix θ *ᵥ xy) 0, η]))
          ((coordRotMatrix θ *ᵥ xy) 1) =
      stateRotMatrix θ *ᵥ
        (deriv (fun ξ ↦ eulerFluxX γ q (U_stage j ![ξ, xy 1])) (xy 0) +
          deriv (fun η ↦ eulerFluxY γ q (U_stage j ![xy 0, η])) (xy 1)) := by
    intro j xy hxy_mem
    have hd := eulerFluxDiv_rotatedSpatialField γ q θ
      (by rw [hback]; exact hdiff j xy hxy_mem)
      (by rw [hback]; exact hρ j xy hxy_mem)
    rwa [hback] at hd
  have hsrc : ∀ j : Fin s, ∀ xy ∈ Ω,
      eulerArrheniusSource Ktilde Ttilde γ q
          (rotatedSpatialField θ (U_stage j) (coordRotMatrix θ *ᵥ xy)) =
        stateRotMatrix θ *ᵥ eulerArrheniusSource Ktilde Ttilde γ q (U_stage j xy) := by
    intro j xy _
    rw [rotatedSpatialField_apply, hback]
    exact eulerArrheniusSource_stateRotMatrix Ktilde Ttilde γ q θ (U_stage j xy)
  constructor
  · intro h
    refine ⟨h.1, fun i xyHat hmem ↦ ?_⟩
    rcases hmem with ⟨xy, hxy_mem, rfl⟩
    have hmem0 := h.2 i xy hxy_mem
    have hdiff_rot : DifferentiableAt ℝ (rotatedSpatialField θ (U_stage i))
        (coordRotMatrix θ *ᵥ xy) :=
      differentiableAt_rotatedSpatialField θ (by rw [hback]; exact hdiff i xy hxy_mem)
    have hρ_rot : rotatedSpatialField θ (U_stage i) (coordRotMatrix θ *ᵥ xy) 0 ≠ 0 := by
      simpa [rotatedSpatialField_apply, hback] using hρ i xy hxy_mem
    have hT_rot :
        eulerTemperature γ q (rotatedSpatialField θ (U_stage i) (coordRotMatrix θ *ᵥ xy)) ≠ 0 := by
      simpa [rotatedSpatialField_apply, hback] using hmem0.2.1
    refine ⟨hρ_rot, hT_rot,
      differentiableAt_eulerFluxX_xSlice γ q hdiff_rot hρ_rot,
      differentiableAt_eulerFluxY_ySlice γ q hdiff_rot hρ_rot, ?_⟩
    have hUstage : rotatedSpatialField θ (U_stage i) (coordRotMatrix θ *ᵥ xy) =
        stateRotMatrix θ *ᵥ U_stage i xy := by rw [rotatedSpatialField_apply, hback]
    have hUn : rotatedSpatialField θ U_n (coordRotMatrix θ *ᵥ xy) =
        stateRotMatrix θ *ᵥ U_n xy := by rw [rotatedSpatialField_apply, hback]
    dsimp only
    rw [hUstage, hUn]
    simp_rw [fun j ↦ hdiv j xy hxy_mem, fun j ↦ hsrc j xy hxy_mem, ← mulVec_sum_smul,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_add]
    exact congrArg (stateRotMatrix θ *ᵥ ·) hmem0.2.2.2.2
  · intro h
    refine ⟨h.1, fun i xy hxy_mem ↦ ?_⟩
    have hrot_mem := h.2 i (coordRotMatrix θ *ᵥ xy) ⟨xy, hxy_mem, rfl⟩
    have hT : eulerTemperature γ q (U_stage i xy) ≠ 0 := by
      simpa [rotatedSpatialField_apply, hback] using hrot_mem.2.1
    refine ⟨hρ i xy hxy_mem, hT,
      differentiableAt_eulerFluxX_xSlice γ q (hdiff i xy hxy_mem) (hρ i xy hxy_mem),
      differentiableAt_eulerFluxY_ySlice γ q (hdiff i xy hxy_mem) (hρ i xy hxy_mem), ?_⟩
    have hrot := hrot_mem.2.2.2.2
    have hUstage : rotatedSpatialField θ (U_stage i) (coordRotMatrix θ *ᵥ xy) =
        stateRotMatrix θ *ᵥ U_stage i xy := by rw [rotatedSpatialField_apply, hback]
    have hUn : rotatedSpatialField θ U_n (coordRotMatrix θ *ᵥ xy) =
        stateRotMatrix θ *ᵥ U_n xy := by rw [rotatedSpatialField_apply, hback]
    change rotatedSpatialField θ (U_stage i) (coordRotMatrix θ *ᵥ xy) =
      rotatedSpatialField θ U_n (coordRotMatrix θ *ᵥ xy) -
        dt • ∑ j : Fin s, T.explicit.matrix i j •
          (deriv (fun ξ ↦ eulerFluxX γ q
              (rotatedSpatialField θ (U_stage j) ![ξ, (coordRotMatrix θ *ᵥ xy) 1]))
              ((coordRotMatrix θ *ᵥ xy) 0) +
            deriv (fun η ↦ eulerFluxY γ q
              (rotatedSpatialField θ (U_stage j) ![(coordRotMatrix θ *ᵥ xy) 0, η]))
              ((coordRotMatrix θ *ᵥ xy) 1)) +
        dt • ∑ j : Fin s, T.implicit.matrix i j •
          eulerArrheniusSource Ktilde Ttilde γ q
            (rotatedSpatialField θ (U_stage j) (coordRotMatrix θ *ᵥ xy)) at hrot
    rw [hUstage, hUn] at hrot
    simp_rw [fun j ↦ hdiv j xy hxy_mem, fun j ↦ hsrc j xy hxy_mem, ← mulVec_sum_smul,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_add] at hrot
    have h' := congrArg (stateRotMatrix (-θ) *ᵥ ·) hrot
    rwa [Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec] at h'

end IMEX2D

/-! ### 2. Third-Order Normal-Ray Taylor Ghost Reconstruction (Eq. (5.7)) -/

section NormalTaylorGhost2D

/-- Quadratic Taylor ghost-point reconstruction along the outward normal coordinate `Δ`:
`d_0 + Δ • d_1 + (Δ^2 / 2) • d_2`. -/
noncomputable def normalTaylorGhost2D (Δ : ℝ) (d0 d1 d2 : Fin 5 → ℝ) : Fin 5 → ℝ :=
  d0 + Δ • d1 + (Δ ^ 2 / 2) • d2

lemma normalTaylorGhost2D_def (Δ : ℝ) (d0 d1 d2 : Fin 5 → ℝ) :
    normalTaylorGhost2D Δ d0 d1 d2 = d0 + Δ • d1 + (Δ ^ 2 / 2) • d2 := by rfl

@[grind =] lemma normalTaylorGhost2D_apply (Δ : ℝ) (d0 d1 d2 : Fin 5 → ℝ) :
    normalTaylorGhost2D Δ d0 d1 d2 = d0 + Δ • d1 + (Δ ^ 2 / 2) • d2 := by rfl

@[simp, grind =] lemma normalTaylorGhost2D_zero (d0 d1 d2 : Fin 5 → ℝ) :
    normalTaylorGhost2D 0 d0 d1 d2 = d0 := by simp [normalTaylorGhost2D]

private lemma taylorWithinEval_two_eq (g : ℝ → (Fin 5 → ℝ)) (Δ : ℝ) :
    taylorWithinEval g 2 Set.univ 0 Δ =
      g 0 + Δ • deriv g 0 + (Δ ^ 2 / 2) • deriv (deriv g) 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ, Nat.factorial,
    sub_zero, pow_zero, pow_one, Nat.cast_one, mul_one, inv_one, one_smul]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring

private lemma bigO_pow_three_of_taylor_approx {g : ℝ → (Fin 5 → ℝ)} (hg : ContDiff ℝ 3 g)
    {d0 d1 d2 : ℝ → (Fin 5 → ℝ)}
    (hd0 : (fun Δ ↦ d0 Δ - g 0) =O[𝓝 0] (fun Δ ↦ Δ ^ 3))
    (hd1 : (fun Δ ↦ d1 Δ - deriv g 0) =O[𝓝 0] (fun Δ ↦ Δ ^ 2))
    (hd2 : (fun Δ ↦ d2 Δ - deriv (deriv g) 0) =O[𝓝 0] (fun Δ ↦ Δ)) :
    (fun Δ ↦ normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ) - g Δ) =O[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
  have ht3 : (fun Δ ↦ taylorWithinEval g 3 Set.univ 0 Δ - g Δ) =o[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
    have h0 := (taylor_isLittleO_univ (f := g) (x₀ := 0) (n := 3) hg).neg_left
    simpa [sub_zero, neg_sub] using h0
  have hcubic : (fun Δ : ℝ ↦ (((2 + 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ * Δ ^ 3) •
      iteratedDerivWithin 3 g Set.univ 0) =O[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
    have hsc : (fun Δ : ℝ ↦ ((2 + 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ * Δ ^ 3) =O[𝓝 0]
        (fun Δ ↦ Δ ^ 3) :=
      (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ ^ 3) (𝓝 0)).const_mul_left _
    have hc1 : (fun _ : ℝ ↦ iteratedDerivWithin 3 g Set.univ 0) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_one ℝ (iteratedDerivWithin 3 g Set.univ 0) (𝓝 0)
    simpa [smul_smul] using hsc.smul hc1
  have htay2 : (fun Δ ↦ taylorWithinEval g 2 Set.univ 0 Δ - g Δ) =O[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
    have heq : (fun Δ ↦ taylorWithinEval g 2 Set.univ 0 Δ - g Δ) =
        fun Δ ↦ (taylorWithinEval g 3 Set.univ 0 Δ - g Δ) -
          (((2 + 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ * Δ ^ 3) •
            iteratedDerivWithin 3 g Set.univ 0 := by
      ext Δ k
      have hsucc := congrFun (taylorWithinEval_succ g 2 Set.univ 0 Δ) k
      simp only [sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hsucc ⊢
      change taylorWithinEval g 2 Set.univ 0 Δ k - g Δ k =
        taylorWithinEval g (2 + 1) Set.univ 0 Δ k - g Δ k -
          (((2 : ℝ) + 1) * (Nat.factorial 2 : ℝ))⁻¹ * Δ ^ (2 + 1) *
            iteratedDerivWithin (2 + 1) g Set.univ 0 k
      rw [hsucc]; ring
    rw [heq]
    exact ht3.isBigO.sub hcubic
  have h1 : (fun Δ ↦ Δ • (d1 Δ - deriv g 0)) =O[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
    have hpow : (fun Δ : ℝ ↦ Δ * Δ ^ 2) = fun Δ ↦ Δ ^ 3 := by ext Δ; ring
    simpa [hpow] using (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ) (𝓝 0)).smul hd1
  have h2 : (fun Δ ↦ (Δ ^ 2 / 2) • (d2 Δ - deriv (deriv g) 0)) =O[𝓝 0] (fun Δ ↦ Δ ^ 3) := by
    have hleft : (fun Δ : ℝ ↦ Δ ^ 2 / 2) =O[𝓝 0] (fun Δ ↦ Δ ^ 2) := by
      have heq : (fun Δ : ℝ ↦ Δ ^ 2 / 2) = fun Δ ↦ (1 / 2 : ℝ) * Δ ^ 2 := by ext Δ; ring
      rw [heq]; exact (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ ^ 2) (𝓝 0)).const_mul_left _
    simpa [show (fun Δ : ℝ ↦ Δ ^ 2 * Δ) = fun Δ ↦ Δ ^ 3 by ext Δ; ring] using hleft.smul hd2
  refine (((hd0.add h1).add h2).add htay2).congr_left fun Δ ↦ ?_
  rw [taylorWithinEval_two_eq]
  simp only [normalTaylorGhost2D_def, smul_sub]
  abel

/-- **Third-order normal-ray Taylor ghost accuracy**: for any `C^3` spatial field `V` in local
coordinates `(x̂, ŷ)`, if `(d0 Δ, d1 Δ, d2 Δ)` approximate
`(V (x̂₀, ŷ₀), ∂_{x̂} V (x̂₀, ŷ₀), ∂_{x̂x̂} V (x̂₀, ŷ₀))` to orders `(3, 2, 1)` as `Δ → 0`, then
`normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ)` approximates `V (x̂₀ + Δ, ŷ₀)` to order `O(Δ^3)`. -/
theorem normalTaylorGhost2D_isBigO_localX {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    (hV : ContDiff ℝ 3 V) (xy0 : Fin 2 → ℝ) {d0 d1 d2 : ℝ → (Fin 5 → ℝ)}
    (hd0 : (fun Δ ↦ d0 Δ - V xy0) =O[𝓝 0] (fun Δ ↦ Δ ^ 3))
    (hd1 : (fun Δ ↦ d1 Δ - deriv (fun ξ ↦ V ![ξ, xy0 1]) (xy0 0)) =O[𝓝 0] (fun Δ ↦ Δ ^ 2))
    (hd2 : (fun Δ ↦ d2 Δ - deriv (deriv (fun ξ ↦ V ![ξ, xy0 1])) (xy0 0)) =O[𝓝 0]
      (fun Δ ↦ Δ)) :
    (fun Δ ↦ normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ) - V ![xy0 0 + Δ, xy0 1]) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 3) := by
  let g : ℝ → (Fin 5 → ℝ) := fun Δ ↦ V ![xy0 0 + Δ, xy0 1]
  have hline : ContDiff ℝ 3 (fun Δ : ℝ ↦ (![xy0 0 + Δ, xy0 1] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.add contDiff_id
    · exact contDiff_const
  have hg : ContDiff ℝ 3 g := hV.comp hline
  have hg0 : g 0 = V xy0 := by simp only [g, add_zero]; congr 1; ext i; fin_cases i <;> rfl
  have hg1 : deriv g 0 = deriv (fun ξ ↦ V ![ξ, xy0 1]) (xy0 0) := by
    let φ : ℝ → (Fin 5 → ℝ) := fun ξ ↦ V ![ξ, xy0 1]
    change deriv (fun Δ ↦ φ (xy0 0 + Δ)) 0 = deriv φ (xy0 0)
    rw [deriv_comp_const_add]; simp
  have hg2 : deriv (deriv g) 0 = deriv (deriv (fun ξ ↦ V ![ξ, xy0 1])) (xy0 0) := by
    let φ : ℝ → (Fin 5 → ℝ) := fun ξ ↦ V ![ξ, xy0 1]
    have hderiv : deriv g = fun Δ ↦ deriv φ (xy0 0 + Δ) := by
      ext Δ; exact congrFun (deriv_comp_const_add φ (xy0 0) Δ) _
    rw [hderiv]; simpa using deriv_comp_const_add (deriv φ) (xy0 0) 0
  rw [← hg0] at hd0; rw [← hg1] at hd1; rw [← hg2] at hd2
  exact bigO_pow_three_of_taylor_approx hg hd0 hd1 hd2

/-- **Third-order normal-ray Taylor ghost accuracy in physical coordinates**: along the outward
normal ray `P_0 + Δ • ![cos θ, sin θ]` for a `C^3` spatial field `U`, if `(d0 Δ, d1 Δ, d2 Δ)`
approximate the boundary value and normal directional derivatives of `rotatedSpatialField θ U` at
`P_0_hat = coordRotMatrix θ *ᵥ P_0` to orders `(3, 2, 1)`, then
`normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ)` approximates
`stateRotMatrix θ *ᵥ U (P_0 + Δ • ![cos θ, sin θ])` to order `O(Δ^3)`. -/
theorem normalTaylorGhost2D_isBigO_normalRay (θ : ℝ) {U : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    (hU : ContDiff ℝ 3 U) (P0 : Fin 2 → ℝ) {d0 d1 d2 : ℝ → (Fin 5 → ℝ)}
    (hd0 : (fun Δ ↦ d0 Δ - rotatedSpatialField θ U (coordRotMatrix θ *ᵥ P0)) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 3))
    (hd1 : (fun Δ ↦ d1 Δ -
        deriv (fun ξ ↦ rotatedSpatialField θ U ![ξ, (coordRotMatrix θ *ᵥ P0) 1])
          ((coordRotMatrix θ *ᵥ P0) 0)) =O[𝓝 0] (fun Δ ↦ Δ ^ 2))
    (hd2 : (fun Δ ↦ d2 Δ -
        deriv (deriv (fun ξ ↦ rotatedSpatialField θ U ![ξ, (coordRotMatrix θ *ᵥ P0) 1]))
          ((coordRotMatrix θ *ᵥ P0) 0)) =O[𝓝 0] (fun Δ ↦ Δ)) :
    (fun Δ ↦ normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ) -
        stateRotMatrix θ *ᵥ U (P0 + Δ • ![Real.cos θ, Real.sin θ])) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 3) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := coordRotMatrix (-θ)
  let N : Matrix (Fin 5) (Fin 5) ℝ := stateRotMatrix θ
  have hUhat : ContDiff ℝ 3 (rotatedSpatialField θ U) := by
    have hrot : rotatedSpatialField θ U =
        fun z ↦ N.mulVecLin.toContinuousLinearMap (U (M.mulVecLin.toContinuousLinearMap z)) := by
      ext z k; simp [rotatedSpatialField_apply, M, N]
    rw [hrot]
    exact (N.mulVecLin.toContinuousLinearMap.contDiff.comp hU).comp
      M.mulVecLin.toContinuousLinearMap.contDiff
  have hray : ∀ Δ : ℝ,
      rotatedSpatialField θ U ![(coordRotMatrix θ *ᵥ P0) 0 + Δ, (coordRotMatrix θ *ᵥ P0) 1] =
        stateRotMatrix θ *ᵥ U (P0 + Δ • ![Real.cos θ, Real.sin θ]) := by
    intro Δ; rw [rotatedSpatialField_apply]; congr 1
    have hpt : (![(coordRotMatrix θ *ᵥ P0) 0 + Δ, (coordRotMatrix θ *ᵥ P0) 1] : Fin 2 → ℝ) =
        coordRotMatrix θ *ᵥ P0 + Δ • ![1, 0] := by ext i; fin_cases i <;> simp
    rw [hpt, Matrix.mulVec_add, Matrix.mulVec_mulVec, coordRotMatrix_neg_mul, Matrix.one_mulVec,
      Matrix.mulVec_smul]
    congr 2; ext i; fin_cases i <;> simp
  exact (normalTaylorGhost2D_isBigO_localX hUhat (coordRotMatrix θ *ᵥ P0) hd0 hd1 hd2).congr_left
    fun Δ ↦ by rw [hray]

/-- **Inverse-rotated physical-space ghost reconstruction accuracy**: pulling `normalTaylorGhost2D`
back via `(stateRotMatrix θ)⁻¹ = stateRotMatrix (-θ)` yields an `O(Δ^3)` approximation to
`U (P_0 + Δ • ![cos θ, sin θ])`. -/
theorem invRot_normalTaylorGhost2D_isBigO_normalRay (θ : ℝ) {U : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    (hU : ContDiff ℝ 3 U) (P0 : Fin 2 → ℝ) {d0 d1 d2 : ℝ → (Fin 5 → ℝ)}
    (hd0 : (fun Δ ↦ d0 Δ - rotatedSpatialField θ U (coordRotMatrix θ *ᵥ P0)) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 3))
    (hd1 : (fun Δ ↦ d1 Δ -
        deriv (fun ξ ↦ rotatedSpatialField θ U ![ξ, (coordRotMatrix θ *ᵥ P0) 1])
          ((coordRotMatrix θ *ᵥ P0) 0)) =O[𝓝 0] (fun Δ ↦ Δ ^ 2))
    (hd2 : (fun Δ ↦ d2 Δ -
        deriv (deriv (fun ξ ↦ rotatedSpatialField θ U ![ξ, (coordRotMatrix θ *ᵥ P0) 1]))
          ((coordRotMatrix θ *ᵥ P0) 0)) =O[𝓝 0] (fun Δ ↦ Δ)) :
    (fun Δ ↦ (stateRotMatrix θ)⁻¹ *ᵥ normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ) -
        U (P0 + Δ • ![Real.cos θ, Real.sin θ])) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 3) := by
  let Ninv : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := (stateRotMatrix (-θ)).mulVecLin.toContinuousLinearMap
  let f : ℝ → (Fin 5 → ℝ) := fun Δ ↦ normalTaylorGhost2D Δ (d0 Δ) (d1 Δ) (d2 Δ) -
    stateRotMatrix θ *ᵥ U (P0 + Δ • ![Real.cos θ, Real.sin θ])
  have h2 := (Ninv.isBigO_comp f (𝓝 0)).trans
    (normalTaylorGhost2D_isBigO_normalRay θ hU P0 hd0 hd1 hd2)
  refine h2.congr_left fun Δ ↦ ?_
  simp only [Ninv, f, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec,
    stateRotMatrix_inv]

end NormalTaylorGhost2D

/-! ### 3. 2D Boundary First-Stage Value and Coupled Spatial Derivative Equations -/

section BoundaryStageSolver2D

/-- Boundary first-stage algebraic equation at `xyHat` in local normal–tangent coordinates:
`U1_P0 = U_n(xyHat) - dt * ahat11 • ∂_{x̂} F(U_n)(xyHat) - dt * ahat11 • ∂_{ŷ} G(U_n)(xyHat)
  + dt * a11 • S(U1_P0)`. -/
noncomputable def IsBoundaryStage2DVal (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) : Prop :=
  U1_P0 = U_n xyHat -
    (dt * ahat11) • deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1])) (xyHat 0) -
    (dt * ahat11) • deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η])) (xyHat 1) +
    (dt * a11) • eulerArrheniusSource Ktilde Ttilde γ q U1_P0

lemma isBoundaryStage2DVal_def (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) :
    IsBoundaryStage2DVal γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 xyHat =
      (U1_P0 = U_n xyHat -
        (dt * ahat11) • deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1])) (xyHat 0) -
        (dt * ahat11) • deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η])) (xyHat 1) +
        (dt * a11) • eulerArrheniusSource Ktilde Ttilde γ q U1_P0) := by rfl

@[simp, grind =] lemma isBoundaryStage2DVal_iff {γ q Ktilde Ttilde dt ahat11 a11 : ℝ}
    {U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)} {U1_P0 : Fin 5 → ℝ} {xyHat : Fin 2 → ℝ} :
    IsBoundaryStage2DVal γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 xyHat ↔
      U1_P0 = U_n xyHat -
        (dt * ahat11) • deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1])) (xyHat 0) -
        (dt * ahat11) • deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η])) (xyHat 1) +
        (dt * a11) • eulerArrheniusSource Ktilde Ttilde γ q U1_P0 := by rfl

/-- Boundary normal derivative equation for `dUx1 = ∂_{x̂} Û^(1)(P_0)` in local normal–tangent
coordinates. -/
noncomputable def IsBoundaryStage2DDerivX (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 dUx1 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) : Prop :=
  dUx1 = deriv (fun ξ ↦ U_n ![ξ, xyHat 1]) (xyHat 0) -
    (dt * ahat11) • deriv (deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1]))) (xyHat 0) -
    (dt * ahat11) •
      deriv (fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)) (xyHat 0) +
    (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUx1

lemma isBoundaryStage2DDerivX_def (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 dUx1 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) :
    IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUx1 xyHat =
      (dUx1 = deriv (fun ξ ↦ U_n ![ξ, xyHat 1]) (xyHat 0) -
        (dt * ahat11) • deriv (deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1]))) (xyHat 0) -
        (dt * ahat11) •
          deriv (fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)) (xyHat 0) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUx1) := by rfl

@[simp, grind =] lemma isBoundaryStage2DDerivX_iff {γ q Ktilde Ttilde dt ahat11 a11 : ℝ}
    {U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)} {U1_P0 dUx1 : Fin 5 → ℝ} {xyHat : Fin 2 → ℝ} :
    IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUx1 xyHat ↔
      dUx1 = deriv (fun ξ ↦ U_n ![ξ, xyHat 1]) (xyHat 0) -
        (dt * ahat11) • deriv (deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1]))) (xyHat 0) -
        (dt * ahat11) •
          deriv (fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)) (xyHat 0) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUx1 := by rfl

/-- Boundary tangential derivative equation for `dUy1 = ∂_{ŷ} Û^(1)(P_0)` in local normal–tangent
coordinates. -/
noncomputable def IsBoundaryStage2DDerivY (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 dUy1 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) : Prop :=
  dUy1 = deriv (fun η ↦ U_n ![xyHat 0, η]) (xyHat 1) -
    (dt * ahat11) •
      deriv (fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)) (xyHat 1) -
    (dt * ahat11) • deriv (deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η]))) (xyHat 1) +
    (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUy1

lemma isBoundaryStage2DDerivY_def (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 dUy1 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ) :
    IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUy1 xyHat =
      (dUy1 = deriv (fun η ↦ U_n ![xyHat 0, η]) (xyHat 1) -
        (dt * ahat11) •
          deriv (fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)) (xyHat 1) -
        (dt * ahat11) • deriv (deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η]))) (xyHat 1) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUy1) := by rfl

@[simp, grind =] lemma isBoundaryStage2DDerivY_iff {γ q Ktilde Ttilde dt ahat11 a11 : ℝ}
    {U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)} {U1_P0 dUy1 : Fin 5 → ℝ} {xyHat : Fin 2 → ℝ} :
    IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUy1 xyHat ↔
      dUy1 = deriv (fun η ↦ U_n ![xyHat 0, η]) (xyHat 1) -
        (dt * ahat11) •
          deriv (fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)) (xyHat 1) -
        (dt * ahat11) • deriv (deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η]))) (xyHat 1) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0 dUy1 := by rfl

/-- For a DIRK–explicit IMEX tableau with `U_stage 0 = U_n` and `a_{1,0} = 0` (such as
`ars111Tableau` or `ars443Tableau`), stage `1` satisfies `IsBoundaryStage2DVal` at every point of
`Ω`. -/
theorem isBoundaryStage2DVal_of_isIMEXReactiveEulerStage2D {s : ℕ}
    (T : IMEXButcherTableau (s + 2)) (hDIRK : T.IsDIRKExplicit)
    (γ q Ktilde Ttilde dt : ℝ) (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (U_stage : Fin (s + 2) → (Fin 2 → ℝ) → (Fin 5 → ℝ)) {Ω : Set (Fin 2 → ℝ)}
    (h0 : U_stage 0 = U_n) (hcol0 : T.implicit.matrix 1 0 = 0)
    (hstage : IsIMEXReactiveEulerStage2D T γ q Ktilde Ttilde dt U_n U_stage Ω)
    {xyHat : Fin 2 → ℝ} (hxy : xyHat ∈ Ω) :
    IsBoundaryStage2DVal γ q Ktilde Ttilde dt (T.explicit.matrix 1 0) (T.implicit.matrix 1 1)
      U_n (U_stage 1 xyHat) xyHat := by
  have h1 := ((isIMEXReactiveEulerStage2D_iff_of_isDIRKExplicit hDIRK γ q Ktilde Ttilde dt
    U_n U_stage Ω).mp hstage).2 1 xyHat hxy
  have h1_val : (1 : Fin (s + 2)).1 = 1 := by simp
  have hf_lt : Finset.univ.filter (· < (1 : Fin (s + 2))) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      have hjv : j.1 < 1 := by simpa [h1_val] using (Fin.lt_def.mp hj)
      ext; exact Nat.lt_one_iff.mp hjv
    · intro hj; rw [hj]; exact Fin.lt_def.mpr (by simp)
  have hf_le : Finset.univ.filter (· ≤ (1 : Fin (s + 2))) = {0, 1} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hj
      have hjv : j.1 ≤ 1 := by simpa [h1_val] using (Fin.le_def.mp hj)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hjv with h0j | h1j
      · exact Or.inl (Fin.ext h0j)
      · exact Or.inr (Fin.ext (by rw [h1_val]; exact h1j))
    · intro hj
      rcases hj with hj | hj
      · rw [hj]; exact Fin.zero_le 1
      · rw [hj]
  have h1_eq := h1.2.2.2.2
  rw [hf_lt, hf_le] at h1_eq
  have hne : (0 : Fin (s + 2)) ∉ ({1} : Finset (Fin (s + 2))) := by
    intro hmem
    have h01 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
    rw [Fin.val_zero, h1_val] at h01
    exact Nat.zero_ne_one h01
  rw [Finset.sum_singleton, Finset.sum_insert hne, Finset.sum_singleton, h0, hcol0, zero_smul,
    zero_add] at h1_eq
  rw [IsBoundaryStage2DVal]
  conv_lhs => rw [h1_eq]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, sub_add_eq_sub_sub]

private lemma hasDerivAt_xSlice2 (y : ℝ) (s : ℝ) : HasDerivAt (fun ξ ↦ ![ξ, y]) ![1, 0] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_id s
  · exact hasDerivAt_const s y

private lemma hasDerivAt_ySlice2 (x : ℝ) (s : ℝ) : HasDerivAt (fun η ↦ ![x, η]) ![0, 1] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_const s x
  · exact hasDerivAt_id s

/-- **Normal differentiation of the 2D boundary first-stage equation**:
if `U1` satisfies `IsBoundaryStage2DVal` in a neighborhood of `P_0`, with `U_n` `C^2` in a
neighborhood of `P_0`, `U1` differentiable at `P_0`, and `eulerTemperature γ q (U1 P_0) ≠ 0`, then
`∂_{x̂} U1(P_0)` satisfies `IsBoundaryStage2DDerivX`. -/
theorem isBoundaryStage2DDerivX_of_eventually_val (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    {U_n U1 : (Fin 2 → ℝ) → (Fin 5 → ℝ)} {xyHat : Fin 2 → ℝ}
    (hUn : ContDiffAt ℝ (2 : ℕ∞) U_n xyHat)
    (hρn : U_n xyHat 0 ≠ 0)
    (hU1 : DifferentiableAt ℝ U1 xyHat)
    (hT1 : eulerTemperature γ q (U1 xyHat) ≠ 0)
    (hval : ∀ᶠ ξ in 𝓝 (xyHat 0),
      IsBoundaryStage2DVal γ q Ktilde Ttilde dt ahat11 a11 U_n (U1 ![ξ, xyHat 1]) ![ξ, xyHat 1]) :
    IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n (U1 xyHat)
      (deriv (fun ξ ↦ U1 ![ξ, xyHat 1]) (xyHat 0)) xyHat := by
  have hxy : ![xyHat 0, xyHat 1] = xyHat := by ext i; fin_cases i <;> rfl
  let g1 : ℝ → (Fin 5 → ℝ) := fun ξ ↦ U1 ![ξ, xyHat 1]
  let gn : ℝ → (Fin 5 → ℝ) := fun ξ ↦ U_n ![ξ, xyHat 1]
  let fx : ℝ → (Fin 5 → ℝ) := fun ξ ↦ deriv (fun s ↦ eulerFluxX γ q (U_n ![s, xyHat 1])) ξ
  let gy : ℝ → (Fin 5 → ℝ) := fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)
  let src : ℝ → (Fin 5 → ℝ) := fun ξ ↦ eulerArrheniusSource Ktilde Ttilde γ q (g1 ξ)
  have hU1' : DifferentiableAt ℝ U1 ![xyHat 0, xyHat 1] := by rwa [hxy]
  have hUn' : ContDiffAt ℝ (2 : ℕ∞) U_n ![xyHat 0, xyHat 1] := by rwa [hxy]
  have hg1_diff : DifferentiableAt ℝ g1 (xyHat 0) :=
    hU1'.comp (xyHat 0) (hasDerivAt_xSlice2 (xyHat 1) (xyHat 0)).differentiableAt
  have hgn_cd : ContDiffAt ℝ (2 : ℕ∞) gn (xyHat 0) := by
    have hline : ContDiff ℝ (2 : ℕ∞) (fun ξ : ℝ ↦ (![ξ, xyHat 1] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_id
      · exact contDiff_const
    exact hUn'.comp (xyHat 0) hline.contDiffAt
  have hgn_diff : DifferentiableAt ℝ gn (xyHat 0) := hgn_cd.differentiableAt (by simp)
  have hfx_diff : DifferentiableAt ℝ fx (xyHat 0) := by
    have hF : ContDiffAt ℝ (2 : ℕ∞) (eulerFluxX γ q) (gn (xyHat 0)) := by
      have hρgn : gn (xyHat 0) 0 ≠ 0 := by simpa [gn, hxy] using hρn
      exact (contDiffAt_eulerFluxX γ q hρgn).of_le (by simp)
    have hcomp : ContDiffAt ℝ (2 : ℕ∞) (fun s ↦ eulerFluxX γ q (U_n ![s, xyHat 1])) (xyHat 0) :=
      hF.comp (xyHat 0) hgn_cd
    exact (hcomp.derivWithin (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
  have hgy_diff : DifferentiableAt ℝ gy (xyHat 0) := by
    have hG : ContDiffAt ℝ (2 : ℕ∞) (eulerFluxY γ q) (U_n xyHat) :=
      (contDiffAt_eulerFluxY γ q hρn).of_le (by simp)
    have hcomp2 : ContDiffAt ℝ (2 : ℕ∞) (fun z : Fin 2 → ℝ ↦ eulerFluxY γ q (U_n z)) xyHat :=
      hG.comp xyHat hUn
    have h_fderiv : ContDiffAt ℝ (1 : ℕ∞)
        (fderiv ℝ (fun z : Fin 2 → ℝ ↦ eulerFluxY γ q (U_n z))) xyHat :=
      hcomp2.fderiv_right (by norm_num)
    have h_line : ContDiff ℝ (1 : ℕ∞) (fun ξ : ℝ ↦ (![ξ, xyHat 1] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_id
      · exact contDiff_const
    obtain ⟨U, hU_mem, hU_on⟩ := hcomp2.contDiffOn (m := (1 : ℕ∞)) (by norm_num) (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hxy_W⟩
    have hxy_W' : ![xyHat 0, xyHat 1] ∈ W := by rwa [hxy]
    have h_ev : (fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)) =ᶠ[𝓝 (xyHat 0)]
        fun ξ ↦ fderiv ℝ (fun z ↦ eulerFluxY γ q (U_n z)) ![ξ, xyHat 1] ![0, 1] := by
      filter_upwards [(hasDerivAt_xSlice2 (xyHat 1) (xyHat 0)).continuousAt.eventually_mem
        (hW_open.mem_nhds hxy_W')] with ξ hξ
      have hdiff_pt : DifferentiableAt ℝ (fun z ↦ eulerFluxY γ q (U_n z)) ![ξ, xyHat 1] :=
        (hU_on.differentiableOn (by simp)).differentiableAt (Filter.mem_of_superset
          (hW_open.mem_nhds hξ) hWU)
      exact (hdiff_pt.hasFDerivAt.comp_hasDerivAt (xyHat 1) (hasDerivAt_ySlice2 ξ (xyHat 1))).deriv
    have h_fderiv' : ContDiffAt ℝ (1 : ℕ∞)
        (fderiv ℝ (fun z : Fin 2 → ℝ ↦ eulerFluxY γ q (U_n z))) ![xyHat 0, xyHat 1] := by
      rwa [hxy]
    have h_clm : DifferentiableAt ℝ
        (fun ξ ↦ fderiv ℝ (fun z ↦ eulerFluxY γ q (U_n z)) ![ξ, xyHat 1] ![0, 1]) (xyHat 0) :=
      ((h_fderiv'.comp (xyHat 0) h_line.contDiffAt).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    exact h_clm.congr_of_eventuallyEq h_ev
  have hsrc_hasDeriv : HasDerivAt src
      (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (U1 xyHat) (deriv g1 (xyHat 0)))
      (xyHat 0) := by
    have hS : DifferentiableAt ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (g1 (xyHat 0)) := by
      simpa [g1, hxy] using differentiableAt_eulerArrheniusSource Ktilde Ttilde γ q hT1
    have hcomp := hS.hasFDerivAt.comp_hasDerivAt (xyHat 0) hg1_diff.hasDerivAt
    have hcomp' : HasDerivAt (fun ξ ↦ eulerArrheniusSource Ktilde Ttilde γ q (g1 ξ))
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (g1 (xyHat 0)) (deriv g1 (xyHat 0)))
        (xyHat 0) := by
      rw [hasDerivAt_pi]
      intro k
      exact (hasDerivAt_pi.mp hcomp) k
    simpa [src, g1, hxy] using hcomp'
  have h_rhs : HasDerivAt
      (fun ξ ↦ gn ξ - (dt * ahat11) • fx ξ - (dt * ahat11) • gy ξ + (dt * a11) • src ξ)
      (deriv gn (xyHat 0) - (dt * ahat11) • deriv fx (xyHat 0) -
        (dt * ahat11) • deriv gy (xyHat 0) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (U1 xyHat)
          (deriv g1 (xyHat 0))) (xyHat 0) :=
    (((hgn_diff.hasDerivAt.sub (hfx_diff.hasDerivAt.const_smul (dt * ahat11))).sub
      (hgy_diff.hasDerivAt.const_smul (dt * ahat11))).add
        (hsrc_hasDeriv.const_smul (dt * a11)))
  have h_eq : g1 =ᶠ[𝓝 (xyHat 0)]
      fun ξ ↦ gn ξ - (dt * ahat11) • fx ξ - (dt * ahat11) • gy ξ + (dt * a11) • src ξ := by
    filter_upwards [hval] with ξ hξ; exact hξ
  exact (h_rhs.congr_of_eventuallyEq h_eq).deriv

/-- **Tangential differentiation of the 2D boundary first-stage equation**:
if `U1` satisfies `IsBoundaryStage2DVal` in a neighborhood of `P_0`, with `U_n` `C^2`, `U1`
differentiable at `P_0`, and `eulerTemperature γ q (U1 P_0) ≠ 0`, then `∂_{ŷ} U1(P_0)` satisfies
`IsBoundaryStage2DDerivY`. -/
theorem isBoundaryStage2DDerivY_of_eventually_val (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    {U_n U1 : (Fin 2 → ℝ) → (Fin 5 → ℝ)} {xyHat : Fin 2 → ℝ}
    (hUn : ContDiffAt ℝ (2 : ℕ∞) U_n xyHat)
    (hρn : U_n xyHat 0 ≠ 0)
    (hU1 : DifferentiableAt ℝ U1 xyHat)
    (hT1 : eulerTemperature γ q (U1 xyHat) ≠ 0)
    (hval : ∀ᶠ η in 𝓝 (xyHat 1),
      IsBoundaryStage2DVal γ q Ktilde Ttilde dt ahat11 a11 U_n (U1 ![xyHat 0, η]) ![xyHat 0, η]) :
    IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n (U1 xyHat)
      (deriv (fun η ↦ U1 ![xyHat 0, η]) (xyHat 1)) xyHat := by
  have hxy : ![xyHat 0, xyHat 1] = xyHat := by ext i; fin_cases i <;> rfl
  let g1 : ℝ → (Fin 5 → ℝ) := fun η ↦ U1 ![xyHat 0, η]
  let gn : ℝ → (Fin 5 → ℝ) := fun η ↦ U_n ![xyHat 0, η]
  let fx : ℝ → (Fin 5 → ℝ) := fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)
  let gy : ℝ → (Fin 5 → ℝ) := fun η ↦ deriv (fun s ↦ eulerFluxY γ q (U_n ![xyHat 0, s])) η
  let src : ℝ → (Fin 5 → ℝ) := fun η ↦ eulerArrheniusSource Ktilde Ttilde γ q (g1 η)
  have hU1' : DifferentiableAt ℝ U1 ![xyHat 0, xyHat 1] := by rwa [hxy]
  have hUn' : ContDiffAt ℝ (2 : ℕ∞) U_n ![xyHat 0, xyHat 1] := by rwa [hxy]
  have hg1_diff : DifferentiableAt ℝ g1 (xyHat 1) :=
    hU1'.comp (xyHat 1) (hasDerivAt_ySlice2 (xyHat 0) (xyHat 1)).differentiableAt
  have hgn_cd : ContDiffAt ℝ (2 : ℕ∞) gn (xyHat 1) := by
    have hline : ContDiff ℝ (2 : ℕ∞) (fun η : ℝ ↦ (![xyHat 0, η] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_id
    exact hUn'.comp (xyHat 1) hline.contDiffAt
  have hgn_diff : DifferentiableAt ℝ gn (xyHat 1) := hgn_cd.differentiableAt (by simp)
  have hgy_diff : DifferentiableAt ℝ gy (xyHat 1) := by
    have hG : ContDiffAt ℝ (2 : ℕ∞) (eulerFluxY γ q) (gn (xyHat 1)) := by
      have hρgn : gn (xyHat 1) 0 ≠ 0 := by simpa [gn, hxy] using hρn
      exact (contDiffAt_eulerFluxY γ q hρgn).of_le (by simp)
    have hcomp : ContDiffAt ℝ (2 : ℕ∞) (fun s ↦ eulerFluxY γ q (U_n ![xyHat 0, s])) (xyHat 1) :=
      hG.comp (xyHat 1) hgn_cd
    exact (hcomp.derivWithin (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
  have hfx_diff : DifferentiableAt ℝ fx (xyHat 1) := by
    have hF : ContDiffAt ℝ (2 : ℕ∞) (eulerFluxX γ q) (U_n xyHat) :=
      (contDiffAt_eulerFluxX γ q hρn).of_le (by simp)
    have hcomp2 : ContDiffAt ℝ (2 : ℕ∞) (fun z : Fin 2 → ℝ ↦ eulerFluxX γ q (U_n z)) xyHat :=
      hF.comp xyHat hUn
    have h_fderiv : ContDiffAt ℝ (1 : ℕ∞)
        (fderiv ℝ (fun z : Fin 2 → ℝ ↦ eulerFluxX γ q (U_n z))) xyHat :=
      hcomp2.fderiv_right (by norm_num)
    have h_line : ContDiff ℝ (1 : ℕ∞) (fun η : ℝ ↦ (![xyHat 0, η] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_id
    obtain ⟨U, hU_mem, hU_on⟩ := hcomp2.contDiffOn (m := (1 : ℕ∞)) (by norm_num) (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨W, hWU, hW_open, hxy_W⟩
    have hxy_W' : ![xyHat 0, xyHat 1] ∈ W := by rwa [hxy]
    have h_ev : (fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)) =ᶠ[𝓝 (xyHat 1)]
        fun η ↦ fderiv ℝ (fun z ↦ eulerFluxX γ q (U_n z)) ![xyHat 0, η] ![1, 0] := by
      filter_upwards [(hasDerivAt_ySlice2 (xyHat 0) (xyHat 1)).continuousAt.eventually_mem
        (hW_open.mem_nhds hxy_W')] with η hη
      have hdiff_pt : DifferentiableAt ℝ (fun z ↦ eulerFluxX γ q (U_n z)) ![xyHat 0, η] :=
        (hU_on.differentiableOn (by simp)).differentiableAt (Filter.mem_of_superset
          (hW_open.mem_nhds hη) hWU)
      exact (hdiff_pt.hasFDerivAt.comp_hasDerivAt (xyHat 0) (hasDerivAt_xSlice2 η (xyHat 0))).deriv
    have h_fderiv' : ContDiffAt ℝ (1 : ℕ∞)
        (fderiv ℝ (fun z : Fin 2 → ℝ ↦ eulerFluxX γ q (U_n z))) ![xyHat 0, xyHat 1] := by
      rwa [hxy]
    have h_clm : DifferentiableAt ℝ
        (fun η ↦ fderiv ℝ (fun z ↦ eulerFluxX γ q (U_n z)) ![xyHat 0, η] ![1, 0]) (xyHat 1) :=
      ((h_fderiv'.comp (xyHat 1) h_line.contDiffAt).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    exact h_clm.congr_of_eventuallyEq h_ev
  have hsrc_hasDeriv : HasDerivAt src
      (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (U1 xyHat) (deriv g1 (xyHat 1)))
      (xyHat 1) := by
    have hS : DifferentiableAt ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (g1 (xyHat 1)) := by
      simpa [g1, hxy] using differentiableAt_eulerArrheniusSource Ktilde Ttilde γ q hT1
    have hcomp := hS.hasFDerivAt.comp_hasDerivAt (xyHat 1) hg1_diff.hasDerivAt
    have hcomp' : HasDerivAt (fun η ↦ eulerArrheniusSource Ktilde Ttilde γ q (g1 η))
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (g1 (xyHat 1)) (deriv g1 (xyHat 1)))
        (xyHat 1) := by
      rw [hasDerivAt_pi]
      intro k
      exact (hasDerivAt_pi.mp hcomp) k
    simpa [src, g1, hxy] using hcomp'
  have h_rhs : HasDerivAt
      (fun η ↦ gn η - (dt * ahat11) • fx η - (dt * ahat11) • gy η + (dt * a11) • src η)
      (deriv gn (xyHat 1) - (dt * ahat11) • deriv fx (xyHat 1) -
        (dt * ahat11) • deriv gy (xyHat 1) +
        (dt * a11) • fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) (U1 xyHat)
          (deriv g1 (xyHat 1))) (xyHat 1) :=
    (((hgn_diff.hasDerivAt.sub (hfx_diff.hasDerivAt.const_smul (dt * ahat11))).sub
      (hgy_diff.hasDerivAt.const_smul (dt * ahat11))).add
        (hsrc_hasDeriv.const_smul (dt * a11)))
  have h_eq : g1 =ᶠ[𝓝 (xyHat 1)]
      fun η ↦ gn η - (dt * ahat11) • fx η - (dt * ahat11) • gy η + (dt * a11) • src η := by
    filter_upwards [hval] with η hη; exact hη
  exact (h_rhs.congr_of_eventuallyEq h_eq).deriv

/-- **Unique solvability of `∂_{x̂} Û^(1)(P_0)`**: whenever the shifted source-Jacobian pencil
`I - (dt * a11) • S_U(U1_P0)` is bijective, `IsBoundaryStage2DDerivX` has a unique solution. -/
theorem existsUnique_isBoundaryStage2DDerivX (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ)
    (hbij : Function.Bijective
      ((LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0).toLinearMap)) :
    ∃! dUx1 : Fin 5 → ℝ,
      IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUx1 xyHat := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    (LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
      (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0).toLinearMap
  let rhs : Fin 5 → ℝ :=
    deriv (fun ξ ↦ U_n ![ξ, xyHat 1]) (xyHat 0) -
      (dt * ahat11) •
        deriv (deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, xyHat 1]))) (xyHat 0) -
      (dt * ahat11) •
        deriv (fun ξ ↦ deriv (fun η ↦ eulerFluxY γ q (U_n ![ξ, η])) (xyHat 1)) (xyHat 0)
  have hiff : ∀ d : Fin 5 → ℝ,
      IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 d xyHat ↔ L d = rhs := by
    intro d
    simp only [IsBoundaryStage2DDerivX, L, rhs, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    rw [sub_eq_iff_eq_add, add_comm, eq_comm]
  obtain ⟨d, hd, huniq⟩ := hbij.existsUnique rhs
  exact ⟨d, (hiff d).mpr hd, fun d' hd' ↦ huniq d' ((hiff d').mp hd')⟩

/-- **Unique solvability of `∂_{ŷ} Û^(1)(P_0)`**: whenever `I - (dt * a11) • S_U(U1_P0)` is
bijective, `IsBoundaryStage2DDerivY` has a unique solution. -/
theorem existsUnique_isBoundaryStage2DDerivY (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ)
    (hbij : Function.Bijective
      ((LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0).toLinearMap)) :
    ∃! dUy1 : Fin 5 → ℝ,
      IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 dUy1 xyHat := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    (LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
      (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0).toLinearMap
  let rhs : Fin 5 → ℝ :=
    deriv (fun η ↦ U_n ![xyHat 0, η]) (xyHat 1) -
      (dt * ahat11) •
        deriv (fun η ↦ deriv (fun ξ ↦ eulerFluxX γ q (U_n ![ξ, η])) (xyHat 0)) (xyHat 1) -
      (dt * ahat11) •
        deriv (deriv (fun η ↦ eulerFluxY γ q (U_n ![xyHat 0, η]))) (xyHat 1)
  have hiff : ∀ d : Fin 5 → ℝ,
      IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 d xyHat ↔ L d = rhs := by
    intro d
    simp only [IsBoundaryStage2DDerivY, L, rhs, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    rw [sub_eq_iff_eq_add, add_comm, eq_comm]
  obtain ⟨d, hd, huniq⟩ := hbij.existsUnique rhs
  exact ⟨d, (hiff d).mpr hd, fun d' hd' ↦ huniq d' ((hiff d').mp hd')⟩

/-- **Joint unique solvability of `(∂_{x̂} Û^(1)(P_0), ∂_{ŷ} Û^(1)(P_0))`**: whenever the shifted
source-Jacobian pencil `I - (dt * a11) • S_U(U1_P0)` is bijective, both first-order boundary
derivatives at `P_0` are uniquely determined simultaneously. -/
theorem existsUnique_isBoundaryStage2DDerivXY (γ q Ktilde Ttilde dt ahat11 a11 : ℝ)
    (U_n : (Fin 2 → ℝ) → (Fin 5 → ℝ)) (U1_P0 : Fin 5 → ℝ) (xyHat : Fin 2 → ℝ)
    (hbij : Function.Bijective
      ((LinearMap.id : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) - (dt * a11) •
        (fderiv ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U1_P0).toLinearMap)) :
    ∃! p : (Fin 5 → ℝ) × (Fin 5 → ℝ),
      IsBoundaryStage2DDerivX γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 p.1 xyHat ∧
      IsBoundaryStage2DDerivY γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 p.2 xyHat := by
  obtain ⟨dx, hdx, hux⟩ := existsUnique_isBoundaryStage2DDerivX
    γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 xyHat hbij
  obtain ⟨dy, hdy, huy⟩ := existsUnique_isBoundaryStage2DDerivY
    γ q Ktilde Ttilde dt ahat11 a11 U_n U1_P0 xyHat hbij
  exact ⟨(dx, dy), ⟨hdx, hdy⟩, fun p ⟨hp1, hp2⟩ ↦ Prod.ext (hux p.1 hp1) (huy p.2 hp2)⟩

end BoundaryStageSolver2D

end Papers.arxiv_1908_01027
