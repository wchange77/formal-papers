module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Handi Zhang, Adrienne M. Propp, Brooks
   Kinch, Houman Owhadi, Nathaniel Trask, "Structure-Preserving Neural Surrogates with Tractable
   Uncertainty Quantification", arXiv:2606.11650 (v1), https://arxiv.org/abs/2606.11650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11650.DivergenceSurjectivity
public import Papers.arxiv_2606_11650.GeometricEmbedding
public import Papers.arxiv_2606_11650.GraphOptimalRecovery
public import Papers.arxiv_2606_11650.PosteriorErrorBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5 Analytic PDE Solutions, Diode Conservation, and End-to-End Pipeline Synthesis

This module formalizes the analytical PDE solutions, nonlinear constitutive laws, advective flux
divergences, and cross-sectional `p-n` diode current conservation from Section 5 of
`arXiv:2606.11650v1`, together with an end-to-end joint non-vacuity synthesis on the concrete
three-cell 1D `HDiv` mesh `(0, 3)` linking `Defs`, `CoarseOperators`, `DivergenceSurjectivity`,
`GeometricEmbedding`, `GraphOptimalRecovery`, and `PosteriorErrorBound`.

## Main declarations

* `Papers.arxiv_2606_11650.poisson1DSolution`, `Papers.arxiv_2606_11650.poisson1DFlux`,
  `Papers.arxiv_2606_11650.unitIntervalDomain`, `Papers.arxiv_2606_11650.poisson1DW1p`,
  `Papers.arxiv_2606_11650.poisson1DHDiv`,
  `Papers.arxiv_2606_11650.isMixedWeakEllipticSolution_poisson1D`: 1D linear Poisson mixed BVP
  analytic solution, Dirichlet boundary values, mixed ODE laws, coarse 1-form counts, and canonical
  `HDiv`--`L^2` mixed variational instantiation on `(0, 1)`.
* `Papers.arxiv_2606_11650.nonlinearDiffusivity`,
  `Papers.arxiv_2606_11650.manufacturedNonlinearSol`,
  `Papers.arxiv_2606_11650.manufacturedNonlinearFlux`,
  `Papers.arxiv_2606_11650.manufacturedNonlinearSource`,
  `Papers.arxiv_2606_11650.hasDerivAt_manufacturedNonlinearFlux`: piecewise nonlinear diffusivity
  and manufactured solution, transition-point characterization, constitutive law, continuity for
  `0 < q`, piecewise differentiability off the threshold, and global differentiability for `1 < q`.
* `Papers.arxiv_2606_11650.advectionDir2D`, `Papers.arxiv_2606_11650.advectiveFluxHDiv`,
  `Papers.arxiv_2606_11650.div_advectiveFluxHDiv_ae`,
  `Papers.arxiv_2606_11650.diodeCrossPotential`, `Papers.arxiv_2606_11650.diodeAxialCurrent`,
  `Papers.arxiv_2606_11650.hasDerivAt_diodeAxialCurrent_eq_zero`,
  `Papers.arxiv_2606_11650.diodeAxialCurrent_eq_of_charge_conservation`,
  `Papers.arxiv_2606_11650.diodeRecirculating_nonvacuity`: 2D advection unit vector and `HDiv`
  advective flux divergence, 2D-to-1D `p-n` diode cross-sectional reduction, axial current
  conservation, and recirculating 2D current witness.
* `Papers.arxiv_2606_11650.threeCellSingleBdryGroup`,
  `Papers.arxiv_2606_11650.posDef_coarseMassOne_threeCell_single`,
  `Papers.arxiv_2606_11650.threeCell_endToEnd_pipeline_synthesis`: end-to-end joint pipeline
  synthesis across all modules on `threeCellDomain`.

## Source correspondence

* `main.tex` (`arXiv:2606.11650v1`):
  * `\label{subsec:1d_linear}`, `\label{eq:1d_poisson}` (`main.tex:1044-1062`): Section 1.
  * `\label{subsec:1d_nonlinear}`, `\label{eq:k_of_u}`
    (`main.tex:1078-1104`): Section 2.
  * `\label{subsec:bell}`, `\label{eq:2d_advdiff}` (`main.tex:1118-1126`) and
    `\label{subsec:diode}`, `\label{eq:diode_current_conservation}`
    (`main.tex:1176-1194`): Section 3.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_11650

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open SobolevDiv TauCeti TauCeti.PDE Matrix
open scoped ENNReal Gradient InnerProductSpace Interval Topology

/-! ### 1. Section 5.1: 1D Linear Poisson Mixed BVP on `(0, 1)` -/

section LinearPoisson1D

/-- Analytic scalar solution `u(x) = -x^2 / 2 + (1 / 2 - α) x + α` of the 1D mixed Poisson BVP on
`(0, 1)` with `u(0) = α`, `u(1) = 0`, and unit source `f ≡ 1`. -/
noncomputable def poisson1DSolution (α x : ℝ) : ℝ :=
  -x ^ 2 / 2 + (1 / 2 - α) * x + α

theorem poisson1DSolution_def (α : ℝ) :
    poisson1DSolution α = fun x ↦ -x ^ 2 / 2 + (1 / 2 - α) * x + α := by rfl

@[simp, grind =]
theorem poisson1DSolution_apply (α x : ℝ) :
    poisson1DSolution α x = -x ^ 2 / 2 + (1 / 2 - α) * x + α := by rfl

/-- Analytic flux `F(x) = x + α - 1 / 2` of the 1D mixed Poisson BVP on `(0, 1)`. -/
noncomputable def poisson1DFlux (α x : ℝ) : ℝ :=
  x + α - 1 / 2

theorem poisson1DFlux_def (α : ℝ) :
    poisson1DFlux α = fun x ↦ x + α - 1 / 2 := by rfl

@[simp, grind =]
theorem poisson1DFlux_apply (α x : ℝ) :
    poisson1DFlux α x = x + α - 1 / 2 := by rfl

/-- Left Dirichlet boundary value `u(0) = α`. -/
theorem poisson1DSolution_zero (α : ℝ) : poisson1DSolution α 0 = α := by
  simp

/-- Right Dirichlet boundary value `u(1) = 0`. -/
theorem poisson1DSolution_one (α : ℝ) : poisson1DSolution α 1 = 0 := by
  simp only [poisson1DSolution_apply]
  ring

/-- Pointwise constitutive ODE relation `u'(x) = -F(x)` (`F = -∇u`). -/
theorem hasDerivAt_poisson1DSolution (α x : ℝ) :
    HasDerivAt (poisson1DSolution α) (-poisson1DFlux α x) x := by
  rw [poisson1DSolution_def, poisson1DFlux_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-(2 * x ^ (2 - 1)) / 2) x :=
    ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 - α) * t + α) ((1 / 2 - α) * 1) x :=
    ((hasDerivAt_id x).const_mul (1 / 2 - α)).add_const α
  have hsum :
      HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2 + ((1 / 2 - α) * t + α))
        (-(2 * x ^ (2 - 1)) / 2 + (1 / 2 - α) * 1) x := h1.add h2
  have heq_fn : (fun t : ℝ ↦ -t ^ 2 / 2 + ((1 / 2 - α) * t + α)) =
      fun t : ℝ ↦ -t ^ 2 / 2 + (1 / 2 - α) * t + α := by ext t; ring
  have heq_d : -(2 * x ^ (2 - 1)) / 2 + (1 / 2 - α) * 1 = -(x + α - 1 / 2) := by ring
  rwa [heq_fn, heq_d] at hsum

/-- Classical derivative form `deriv (poisson1DSolution α) x = -poisson1DFlux α x`. -/
theorem deriv_poisson1DSolution (α x : ℝ) :
    deriv (poisson1DSolution α) x = -poisson1DFlux α x :=
  (hasDerivAt_poisson1DSolution α x).deriv

/-- Pointwise conservation ODE relation `F'(x) = 1` (`∇ · F = 1`). -/
theorem hasDerivAt_poisson1DFlux (α x : ℝ) :
    HasDerivAt (poisson1DFlux α) 1 x := by
  rw [poisson1DFlux_def]
  simpa using ((hasDerivAt_id x).add_const α).sub_const (1 / 2 : ℝ)

/-- Classical derivative form `deriv (poisson1DFlux α) x = 1`. -/
theorem deriv_poisson1DFlux (α x : ℝ) : deriv (poisson1DFlux α) x = 1 :=
  (hasDerivAt_poisson1DFlux α x).deriv

/-- Affine dependence of the left-boundary flux `F(0) = α - 1 / 2` on the boundary parameter `α`. -/
theorem poisson1DFlux_zero (α : ℝ) : poisson1DFlux α 0 = α - 1 / 2 := by
  simp

/-- Coarse 1-form degree-of-freedom count `N_1 = N_0.choose 2 + N_0` for a single boundary group
(`r = 1`). -/
theorem card_coarseEdgeIdx_one (N₀ : ℕ) :
    Fintype.card (CoarseEdgeIdx N₀ 1) = N₀.choose 2 + N₀ := by
  rw [card_coarseEdgeIdx, one_mul]

/-- Index type `CoarseIntIdx N₀ ⊕ Fin 2` for the 1D reduced space with interior Whitney 1-forms and
two explicit endpoint boundary 1-forms `ψ_1^{left}` and `ψ_1^{right}` (`main.tex:1060`). -/
abbrev Coarse1DEdgeIdx (N₀ : ℕ) : Type := CoarseIntIdx N₀ ⊕ Fin 2

/-- Total 1D coarse 1-form degree-of-freedom count `N_1 = N_0.choose 2 + 2` with two explicit
endpoint boundary 1-forms (`main.tex:1060`). -/
theorem card_coarse1DEdgeIdx (N₀ : ℕ) :
    Fintype.card (Coarse1DEdgeIdx N₀) = N₀.choose 2 + 2 := by
  rw [Fintype.card_sum, card_coarseIntIdx, Fintype.card_fin]

/-- The open 1D unit interval `(0, 1) ⊆ EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Set.Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)⟩

theorem unitIntervalDomain_def :
    (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitIntervalDomain_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalDomain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev μ1 : Measure E1 := volume.restrict (unitIntervalDomain : Set E1)

private lemma isBounded_unitIntervalDomain : IsBounded (unitIntervalDomain : Set E1) := by
  refine (Metric.isBounded_ball (x := (0 : E1)) (r := 2)).subset fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp hsq
  rw [hnorm]
  exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Restricted Lebesgue measure on `unitIntervalDomain` is finite. -/
scoped instance instIsFiniteMeasureUnitIntervalDomain :
    IsFiniteMeasure (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ⟨by simpa using isBounded_unitIntervalDomain.measure_lt_top⟩

private noncomputable def coord1Dual : E1 →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ E1 (EuclideanSpace.single 0 (1 : ℝ))

private lemma coord1Dual_apply (x : E1) : coord1Dual x = x 0 := by
  rw [coord1Dual, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  simp

private lemma exists_w1p_unitInterval_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    ∃ U : W1p volume unitIntervalDomain 2,
      (∀ᵐ x ∂μ1, W1p.value U x = g (x 0)) ∧
      (∀ᵐ x ∂μ1, W1p.gradient U x = g' (x 0) • EuclideanSpace.single 0 (1 : ℝ)) := by
  have hu_cd : ContDiff ℝ 1 (fun x : E1 ↦ g (coord1Dual x)) := hg.comp coord1Dual.contDiff
  have hgrad : ∇ (fun x : E1 ↦ g (coord1Dual x)) =
      fun x : E1 ↦ g' (x 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    refine gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hf : HasFDerivAt (fun y : E1 ↦ g (coord1Dual y)) (g' (coord1Dual x) • coord1Dual) x :=
      (hderiv (coord1Dual x)).comp_hasFDerivAt x coord1Dual.hasFDerivAt
    have hdual : InnerProductSpace.toDual ℝ E1 (g' (x 0) • EuclideanSpace.single 0 (1 : ℝ)) =
        g' (coord1Dual x) • coord1Dual := by
      rw [map_smul, coord1Dual_apply, coord1Dual]
    rwa [hdual]
  obtain ⟨U, hv, hgr⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitIntervalDomain) (p := 2) isOpen_univ hu_cd.contDiffOn
    isBounded_unitIntervalDomain.isCompact_closure subset_closure (Set.subset_univ _)
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [hv] with x hx
    simpa [coord1Dual_apply] using hx
  · rw [hgrad] at hgr
    exact hgr

private lemma poisson1DW1p_exists (α : ℝ) :
    ∃ U : W1p volume unitIntervalDomain 2,
      (∀ᵐ x ∂μ1, W1p.value U x = poisson1DSolution α (x 0)) ∧
      (∀ᵐ x ∂μ1, W1p.gradient U x =
        (-poisson1DFlux α (x 0)) • EuclideanSpace.single 0 (1 : ℝ)) := by
  refine exists_w1p_unitInterval_of_hasDerivAt ?_ (hasDerivAt_poisson1DSolution α)
  rw [poisson1DSolution_def]
  fun_prop

/-- Canonical `W^{1,2}(0, 1)` lift of the 1D Poisson analytic solution `poisson1DSolution α`. -/
noncomputable def poisson1DW1p (α : ℝ) : W1p volume unitIntervalDomain 2 :=
  (poisson1DW1p_exists α).choose

/-- Almost-everywhere pointwise value of `poisson1DW1p α` on `(0, 1)`. -/
theorem value_poisson1DW1p_ae (α : ℝ) :
    ∀ᵐ x ∂volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (poisson1DW1p α) x = poisson1DSolution α (x 0) :=
  (poisson1DW1p_exists α).choose_spec.1

/-- Almost-everywhere weak gradient of `poisson1DW1p α` on `(0, 1)`. -/
theorem gradient_poisson1DW1p_ae (α : ℝ) :
    ∀ᵐ x ∂volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.gradient (poisson1DW1p α) x =
        (-poisson1DFlux α (x 0)) • EuclideanSpace.single 0 (1 : ℝ) :=
  (poisson1DW1p_exists α).choose_spec.2

private lemma poisson1DFluxW1p_exists (α : ℝ) :
    ∃ V : W1p volume unitIntervalDomain 2,
      (∀ᵐ x ∂μ1, W1p.value V x = poisson1DFlux α (x 0)) ∧
      (∀ᵐ x ∂μ1, W1p.gradient V x = (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
  refine exists_w1p_unitInterval_of_hasDerivAt ?_ (hasDerivAt_poisson1DFlux α)
  rw [poisson1DFlux_def]
  fun_prop

/-- Canonical `H(div, (0, 1))` lift of the 1D Poisson analytic flux `poisson1DFlux α`. -/
noncomputable def poisson1DHDiv (α : ℝ) : HDiv volume unitIntervalDomain :=
  sobolevH1VecToHDivL (WithLp.toLp 2 fun _ : Fin 1 ↦ (poisson1DFluxW1p_exists α).choose)

/-- Exact `L^2` constitutive identity
`HDiv.field (poisson1DHDiv α) = -W1p.gradient (poisson1DW1p α)` on `(0, 1)`. -/
theorem field_poisson1DHDiv (α : ℝ) :
    HDiv.field (poisson1DHDiv α) = -W1p.gradient (poisson1DW1p α) := by
  apply Lp.ext
  filter_upwards [
    field_sobolevH1VecToHDivL_ae
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (poisson1DFluxW1p_exists α).choose),
    (poisson1DFluxW1p_exists α).choose_spec.1,
    Lp.coeFn_neg (W1p.gradient (poisson1DW1p α)),
    gradient_poisson1DW1p_ae α] with x hf hv hneg hg
  change HDiv.field (sobolevH1VecToHDivL _) x = (-W1p.gradient (poisson1DW1p α)) x
  rw [hf, hneg, Pi.neg_apply, hg]
  ext i
  fin_cases i
  dsimp
  rw [hv]
  simp

/-- Exact `L^2` conservation identity `HDiv.div (poisson1DHDiv α) = 1` on `(0, 1)`. -/
theorem div_poisson1DHDiv (α : ℝ) :
    HDiv.div (poisson1DHDiv α) =
      Lp.const 2
        (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ) := by
  rw [poisson1DHDiv, div_sobolevH1VecToHDivL, sobolevDivL_apply, Fin.sum_univ_one]
  apply Lp.ext
  filter_upwards [
    w1pPartialDerivL_apply_ae 0 (poisson1DFluxW1p_exists α).choose,
    (poisson1DFluxW1p_exists α).choose_spec.2,
    Lp.coeFn_const 2 μ1 (1 : ℝ)] with x hp hg hc
  rw [hp, hg, one_smul, hc, Function.const_apply, EuclideanSpace.inner_single_right]
  simp

/-- The lifted pair `(poisson1DHDiv α, W1p.value (poisson1DW1p α))` solves the canonical mixed weak
elliptic system (`IsMixedWeakEllipticSolution`) on `unitIntervalDomain` with unit diffusivity,
weak Dirichlet trace functional `hDivBoundaryPairingL volume unitIntervalDomain (poisson1DW1p α)`,
and constant unit source `1`. -/
theorem isMixedWeakEllipticSolution_poisson1D (α : ℝ) :
    IsMixedWeakEllipticSolution
      (ContinuousLinearMap.id ℝ (DomainVecL2 unitIntervalDomain))
      (hDivBoundaryPairingL volume unitIntervalDomain (poisson1DW1p α))
      (Lp.const 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ))
      (poisson1DHDiv α)
      (W1p.value (poisson1DW1p α)) := by
  rw [isMixedWeakEllipticSolution_iff]
  refine ⟨fun v ↦ ?_, fun q ↦ by rw [div_poisson1DHDiv]⟩
  rw [ContinuousLinearMap.id_apply, field_poisson1DHDiv, inner_neg_left,
    hDivBoundaryPairingL_apply, real_inner_comm (W1p.gradient (poisson1DW1p α)) (HDiv.field v),
    real_inner_comm (W1p.value (poisson1DW1p α)) (HDiv.div v)]
  ring

end LinearPoisson1D

/-! ### 2. Section 5.2: 1D Nonlinear Diffusion with Manufactured Solution -/

section NonlinearDiffusion1D

/-- Piecewise nonlinear diffusivity `k(u) = k_0` for `u ≤ u_0` and `β (u - u_0)^q + k_0` for
`u > u_0`. -/
noncomputable def nonlinearDiffusivity (k₀ β u₀ q u : ℝ) : ℝ :=
  if u ≤ u₀ then k₀ else β * (u - u₀) ^ q + k₀

theorem nonlinearDiffusivity_def (k₀ β u₀ q u : ℝ) :
    nonlinearDiffusivity k₀ β u₀ q u = if u ≤ u₀ then k₀ else β * (u - u₀) ^ q + k₀ := by rfl

theorem nonlinearDiffusivity_of_le (k₀ β u₀ q : ℝ) {u : ℝ} (hu : u ≤ u₀) :
    nonlinearDiffusivity k₀ β u₀ q u = k₀ := by
  simp [nonlinearDiffusivity_def, hu]

theorem nonlinearDiffusivity_of_gt (k₀ β u₀ q : ℝ) {u : ℝ} (hu : u₀ < u) :
    nonlinearDiffusivity k₀ β u₀ q u = β * (u - u₀) ^ q + k₀ := by
  simp [nonlinearDiffusivity_def, not_le.mpr hu]

/-- Manufactured affine scalar solution `u(x) = α (1 - x)` (`main.tex:1093`). -/
def manufacturedNonlinearSol (α x : ℝ) : ℝ :=
  α * (1 - x)

theorem manufacturedNonlinearSol_def (α : ℝ) :
    manufacturedNonlinearSol α = fun x ↦ α * (1 - x) := by rfl

@[simp, grind =]
theorem manufacturedNonlinearSol_apply (α x : ℝ) :
    manufacturedNonlinearSol α x = α * (1 - x) := by rfl

/-- Manufactured nonlinear flux `F(x) = α k(α (1 - x))` (`main.tex:1093`). -/
noncomputable def manufacturedNonlinearFlux (k₀ β u₀ q α x : ℝ) : ℝ :=
  α * nonlinearDiffusivity k₀ β u₀ q (manufacturedNonlinearSol α x)

theorem manufacturedNonlinearFlux_def (k₀ β u₀ q α x : ℝ) :
    manufacturedNonlinearFlux k₀ β u₀ q α x =
      α * nonlinearDiffusivity k₀ β u₀ q (manufacturedNonlinearSol α x) := by rfl

/-- Manufactured piecewise source `f(x) = 0` if `α(1 - x) ≤ u_0` and
`-β q α^2 (α(1 - x) - u_0)^{q - 1}` if `α(1 - x) > u_0` (`main.tex:1095-1099`). -/
noncomputable def manufacturedNonlinearSource (β u₀ q α x : ℝ) : ℝ :=
  if manufacturedNonlinearSol α x ≤ u₀ then 0
  else -β * q * α ^ 2 * (manufacturedNonlinearSol α x - u₀) ^ (q - 1)

theorem manufacturedNonlinearSource_def (β u₀ q α x : ℝ) :
    manufacturedNonlinearSource β u₀ q α x =
      if manufacturedNonlinearSol α x ≤ u₀ then 0
      else -β * q * α ^ 2 * (manufacturedNonlinearSol α x - u₀) ^ (q - 1) := by rfl

/-- Left Dirichlet boundary value `u(0) = α`. -/
theorem manufacturedNonlinearSol_zero (α : ℝ) : manufacturedNonlinearSol α 0 = α := by
  simp

/-- Right Dirichlet boundary value `u(1) = 0`. -/
theorem manufacturedNonlinearSol_one (α : ℝ) : manufacturedNonlinearSol α 1 = 0 := by
  simp

/-- Transition-point characterization (`main.tex:1104`): for `0 < α`, `u(x) > u_0` holds if and
only if `x < 1 - u_0 / α`. -/
theorem lt_manufacturedNonlinearSol_iff {α u₀ x : ℝ} (hα : 0 < α) :
    u₀ < manufacturedNonlinearSol α x ↔ x < 1 - u₀ / α := by
  rw [manufacturedNonlinearSol_apply, show α * (1 - x) = (1 - x) * α by ring, ← div_lt_iff₀ hα]
  constructor <;> intro h <;> linarith

/-- For `0 < q`, `nonlinearDiffusivity k₀ β u₀ q` is continuous across the threshold `u = u_0`. -/
theorem continuous_nonlinearDiffusivity (k₀ β u₀ : ℝ) {q : ℝ} (hq : 0 < q) :
    Continuous (nonlinearDiffusivity k₀ β u₀ q) := by
  have heq : nonlinearDiffusivity k₀ β u₀ q = fun u ↦ β * (max (u - u₀) 0) ^ q + k₀ := by
    ext u
    rw [nonlinearDiffusivity_def]
    split_ifs with hle
    · rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow hq.ne', mul_zero, zero_add]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hle))]
  rw [heq]
  have hc_max : Continuous (fun u : ℝ ↦ max (u - u₀) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact (continuous_const.mul (hc_max.rpow_const fun _ ↦ Or.inr hq.le)).add continuous_const

/-- For `0 < q`, `manufacturedNonlinearFlux k₀ β u₀ q α` is continuous on `ℝ`. -/
theorem continuous_manufacturedNonlinearFlux (k₀ β u₀ : ℝ) {q : ℝ} (hq : 0 < q) (α : ℝ) :
    Continuous (manufacturedNonlinearFlux k₀ β u₀ q α) := by
  have hsol : Continuous (manufacturedNonlinearSol α) := by
    rw [manufacturedNonlinearSol_def]
    fun_prop
  exact continuous_const.mul ((continuous_nonlinearDiffusivity k₀ β u₀ hq).comp hsol)

/-- Exact derivative `u'(x) = -α` of `manufacturedNonlinearSol α`. -/
theorem hasDerivAt_manufacturedNonlinearSol (α x : ℝ) :
    HasDerivAt (manufacturedNonlinearSol α) (-α) x := by
  rw [manufacturedNonlinearSol_def]
  simpa using ((hasDerivAt_id x).const_sub 1).const_mul α

/-- Unconditional pointwise constitutive law `-k(u(x)) u'(x) = F(x)`. -/
theorem manufacturedNonlinearFlux_eq_neg_diffusivity_mul_deriv (k₀ β u₀ q α x : ℝ) :
    -nonlinearDiffusivity k₀ β u₀ q (manufacturedNonlinearSol α x) *
        deriv (manufacturedNonlinearSol α) x =
      manufacturedNonlinearFlux k₀ β u₀ q α x := by
  rw [(hasDerivAt_manufacturedNonlinearSol α x).deriv, manufacturedNonlinearFlux_def]
  ring

/-- Below the threshold (`u(x) < u_0`), `manufacturedNonlinearFlux` has derivative equal to
`manufacturedNonlinearSource` (`= 0`) for any exponent `q : ℝ`. -/
theorem hasDerivAt_manufacturedNonlinearFlux_of_lt (k₀ β u₀ q α : ℝ) {x : ℝ}
    (hx : manufacturedNonlinearSol α x < u₀) :
    HasDerivAt (manufacturedNonlinearFlux k₀ β u₀ q α)
      (manufacturedNonlinearSource β u₀ q α x) x := by
  have hsol_cont : Continuous (manufacturedNonlinearSol α) := by
    rw [manufacturedNonlinearSol_def]
    fun_prop
  have hev : manufacturedNonlinearFlux k₀ β u₀ q α =ᶠ[𝓝 x] fun _ ↦ α * k₀ := by
    filter_upwards [(isOpen_Iio.preimage hsol_cont).mem_nhds hx] with y hy
    rw [manufacturedNonlinearFlux_def, nonlinearDiffusivity_of_le _ _ _ _ (le_of_lt hy)]
  have hsrc : manufacturedNonlinearSource β u₀ q α x = 0 := by
    rw [manufacturedNonlinearSource_def]
    split_ifs with h
    · rfl
    · exact absurd hx.le h
  rw [hsrc]
  exact (hasDerivAt_const x (α * k₀)).congr_of_eventuallyEq hev

/-- Above the threshold (`u_0 < u(x)`), `manufacturedNonlinearFlux` has derivative equal to
`manufacturedNonlinearSource` for any exponent `q : ℝ`. -/
theorem hasDerivAt_manufacturedNonlinearFlux_of_gt (k₀ β u₀ q α : ℝ) {x : ℝ}
    (hx : u₀ < manufacturedNonlinearSol α x) :
    HasDerivAt (manufacturedNonlinearFlux k₀ β u₀ q α)
      (manufacturedNonlinearSource β u₀ q α x) x := by
  have hsol_cont : Continuous (manufacturedNonlinearSol α) := by
    rw [manufacturedNonlinearSol_def]
    fun_prop
  have hev : manufacturedNonlinearFlux k₀ β u₀ q α =ᶠ[𝓝 x]
      fun y ↦ α * (β * (manufacturedNonlinearSol α y - u₀) ^ q + k₀) := by
    filter_upwards [(isOpen_Ioi.preimage hsol_cont).mem_nhds hx] with y hy
    rw [manufacturedNonlinearFlux_def, nonlinearDiffusivity_of_gt _ _ _ _ hy]
  have hbase : HasDerivAt (fun y ↦ manufacturedNonlinearSol α y - u₀) (-α) x :=
    (hasDerivAt_manufacturedNonlinearSol α x).sub_const u₀
  have hrpow : HasDerivAt (fun y ↦ (manufacturedNonlinearSol α y - u₀) ^ q)
      ((-α) * q * (manufacturedNonlinearSol α x - u₀) ^ (q - 1)) x :=
    hbase.rpow_const (p := q) (Or.inl (sub_pos.mpr hx).ne')
  have hcomb : HasDerivAt (fun y ↦ α * (β * (manufacturedNonlinearSol α y - u₀) ^ q + k₀))
      (α * (β * ((-α) * q * (manufacturedNonlinearSol α x - u₀) ^ (q - 1)))) x := by
    simpa using ((hrpow.const_mul β).add_const k₀).const_mul α
  have hsrc : manufacturedNonlinearSource β u₀ q α x =
      -β * q * α ^ 2 * (manufacturedNonlinearSol α x - u₀) ^ (q - 1) := by
    rw [manufacturedNonlinearSource_def]
    split_ifs with h
    · exact absurd h (not_le.mpr hx)
    · rfl
  rw [hsrc]
  convert hcomb.congr_of_eventuallyEq hev using 1
  ring

/-- Global conservation law for `1 < q`: `manufacturedNonlinearFlux` is differentiable at every
`x : ℝ` (including the threshold `α(1 - x) = u_0`) with derivative `manufacturedNonlinearSource`. -/
theorem hasDerivAt_manufacturedNonlinearFlux (k₀ β u₀ : ℝ) {q : ℝ} (hq : 1 < q) (α x : ℝ) :
    HasDerivAt (manufacturedNonlinearFlux k₀ β u₀ q α)
      (manufacturedNonlinearSource β u₀ q α x) x := by
  rcases lt_trichotomy (manufacturedNonlinearSol α x) u₀ with hlt | heq | hgt
  · exact hasDerivAt_manufacturedNonlinearFlux_of_lt k₀ β u₀ q α hlt
  · have hsrc : manufacturedNonlinearSource β u₀ q α x = 0 := by
      rw [manufacturedNonlinearSource_def]
      split_ifs with h
      · rfl
      · exact absurd heq.le h
    rw [hsrc, hasDerivAt_iff_tendsto]
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    set C : ℝ := |α| * |β| * |α| ^ q
    have hbound : ∀ y : ℝ,
        ‖y - x‖⁻¹ * ‖manufacturedNonlinearFlux k₀ β u₀ q α y -
            manufacturedNonlinearFlux k₀ β u₀ q α x - (y - x) • (0 : ℝ)‖ ≤
          C * |y - x| ^ (q - 1) := fun y ↦ by
      simp only [smul_zero, sub_zero, Real.norm_eq_abs]
      have hfx : manufacturedNonlinearFlux k₀ β u₀ q α x = α * k₀ := by
        rw [manufacturedNonlinearFlux_def, nonlinearDiffusivity_of_le _ _ _ _ heq.le]
      rw [hfx, manufacturedNonlinearFlux_def, nonlinearDiffusivity_def]
      split_ifs with hle
      · rw [sub_self, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
      · have hgt_y : u₀ < manufacturedNonlinearSol α y := not_le.mp hle
        have hdiff_u : manufacturedNonlinearSol α y - u₀ = -α * (y - x) := by
          rw [← heq, manufacturedNonlinearSol_apply, manufacturedNonlinearSol_apply]
          ring
        have hpos_u : 0 < -α * (y - x) := by rwa [← hdiff_u, sub_pos]
        have hyx_ne : |y - x| ≠ 0 := abs_ne_zero.mpr fun h0 ↦ by
          rw [h0, mul_zero] at hpos_u
          exact lt_irrefl 0 hpos_u
        have hsub_f : α * (β * (manufacturedNonlinearSol α y - u₀) ^ q + k₀) - α * k₀ =
            α * β * (-α * (y - x)) ^ q := by
          rw [hdiff_u]
          ring
        have hrpow_abs : (-α * (y - x)) ^ q = |α| ^ q * |y - x| ^ q := by
          have habs_eq : -α * (y - x) = |α| * |y - x| := by
            calc -α * (y - x) = |-α * (y - x)| := (abs_of_pos hpos_u).symm
              _ = |-α| * |y - x| := abs_mul (-α) (y - x)
              _ = |α| * |y - x| := by rw [abs_neg]
          rw [habs_eq, Real.mul_rpow (abs_nonneg α) (abs_nonneg (y - x))]
        have hrpow_split : |y - x| ^ q = |y - x| * |y - x| ^ (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by ring]
          rw [Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) hyx_ne.symm), Real.rpow_one]
        rw [hsub_f, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos_u q), hrpow_abs,
          hrpow_split]
        apply le_of_eq
        dsimp only [C]
        field_simp [hyx_ne]
    have htend : Tendsto (fun y : ℝ ↦ C * |y - x| ^ (q - 1)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ C * |y - x| ^ (q - 1)) :=
        continuous_const.mul
          (((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hq1.le)
      simpa [Real.zero_rpow hq1.ne'] using hc.tendsto x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound
  · exact hasDerivAt_manufacturedNonlinearFlux_of_gt k₀ β u₀ q α hgt

/-- Left-boundary flux in the linear regime `α ≤ u_0`: `F(0) = α k_0`. -/
theorem manufacturedNonlinearFlux_zero_of_le (k₀ β u₀ q : ℝ) {α : ℝ} (hα : α ≤ u₀) :
    manufacturedNonlinearFlux k₀ β u₀ q α 0 = α * k₀ := by
  rw [manufacturedNonlinearFlux_def, manufacturedNonlinearSol_zero,
    nonlinearDiffusivity_of_le _ _ _ _ hα]

/-- Left-boundary flux in the nonlinear regime `u_0 < α`: `F(0) = α k_0 + β α (α - u_0)^q`. -/
theorem manufacturedNonlinearFlux_zero_of_gt (k₀ β u₀ q : ℝ) {α : ℝ} (hα : u₀ < α) :
    manufacturedNonlinearFlux k₀ β u₀ q α 0 = α * k₀ + β * α * (α - u₀) ^ q := by
  rw [manufacturedNonlinearFlux_def, manufacturedNonlinearSol_zero,
    nonlinearDiffusivity_of_gt _ _ _ _ hα]
  ring

end NonlinearDiffusion1D

/-! ### 3. Sections 5.3--5.4: 2D Advection-Diffusion Flux & `p-n` Diode Current Conservation -/

section AdvectionAndDiode

/-- Unit 2D advection direction vector `β(θ) = (cos θ, sin θ) ∈ EuclideanSpace ℝ (Fin 2)`
(`\label{eq:2d_advdiff}`, `main.tex:1125`). -/
noncomputable def advectionDir2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem advectionDir2D_def (θ : ℝ) :
    advectionDir2D θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =]
theorem advectionDir2D_zero (θ : ℝ) : advectionDir2D θ 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem advectionDir2D_one (θ : ℝ) : advectionDir2D θ 1 = Real.sin θ := by rfl

/-- `advectionDir2D θ` has unit Euclidean norm for every angle `θ : ℝ`. -/
theorem norm_advectionDir2D (θ : ℝ) : ‖advectionDir2D θ‖ = 1 := by
  have hsq : ‖advectionDir2D θ‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, advectionDir2D_zero, advectionDir2D_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Canonical `H(div, Ω)` advective flux `u • advectionDir2D θ` for any `U ∈ W^{1,2}(Ω)` on a 2D
open domain `Ω`. -/
noncomputable def advectiveFluxHDiv {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ)
    (U : W1p volume Ω 2) : HDiv volume Ω :=
  sobolevH1VecToHDivL (WithLp.toLp 2 fun i : Fin 2 ↦ advectionDir2D θ i • U)

theorem advectiveFluxHDiv_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ)
    (U : W1p volume Ω 2) :
    advectiveFluxHDiv θ U =
      sobolevH1VecToHDivL (WithLp.toLp 2 fun i : Fin 2 ↦ advectionDir2D θ i • U) := by rfl

/-- Almost everywhere on `Ω`, the vector field of `advectiveFluxHDiv θ U` equals
`W1p.value U x • advectionDir2D θ`. -/
theorem field_advectiveFluxHDiv_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ)
    (U : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      HDiv.field (advectiveFluxHDiv θ U) x = W1p.value U x • advectionDir2D θ := by
  filter_upwards [
    field_sobolevH1VecToHDivL_ae (WithLp.toLp 2 fun i : Fin 2 ↦ advectionDir2D θ i • U),
    W1p.value_smul_ae (advectionDir2D θ 0) U,
    W1p.value_smul_ae (advectionDir2D θ 1) U] with x hf h0 h1
  rw [advectiveFluxHDiv_def, hf]
  ext i
  fin_cases i
  · simpa [mul_comm] using h0
  · simpa [mul_comm] using h1

/-- Almost everywhere on `Ω`, the weak divergence of `advectiveFluxHDiv θ U` equals the directional
advective transport `⟪advectionDir2D θ, W1p.gradient U x⟫_ℝ` (`\boldsymbol{\beta} \cdot \nabla u`
in `\label{eq:2d_advdiff}`, matching `\mathcal{N}[u] = u \boldsymbol{\beta}` in
`\label{eq:flux-ansatz}`). -/
theorem div_advectiveFluxHDiv_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ)
    (U : W1p volume Ω 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      HDiv.div (advectiveFluxHDiv θ U) x = ⟪advectionDir2D θ, W1p.gradient U x⟫_ℝ := by
  have hdiv : HDiv.div (advectiveFluxHDiv θ U) =
      advectionDir2D θ 0 • w1pPartialDerivL 0 U + advectionDir2D θ 1 • w1pPartialDerivL 1 U := by
    rw [advectiveFluxHDiv_def, div_sobolevH1VecToHDivL, sobolevDivL_apply]
    have hsmul : ∀ i : Fin 2,
        w1pPartialDerivL i ((WithLp.toLp 2 fun j : Fin 2 ↦ advectionDir2D θ j • U) i) =
          advectionDir2D θ i • w1pPartialDerivL i U :=
      fun i ↦ ContinuousLinearMap.map_smul (w1pPartialDerivL i) (advectionDir2D θ i) U
    rw [Finset.sum_congr rfl fun i _ ↦ hsmul i, Fin.sum_univ_two]
  rw [hdiv]
  filter_upwards [
    Lp.coeFn_add (advectionDir2D θ 0 • w1pPartialDerivL 0 U)
      (advectionDir2D θ 1 • w1pPartialDerivL 1 U),
    Lp.coeFn_smul (advectionDir2D θ 0) (w1pPartialDerivL 0 U),
    Lp.coeFn_smul (advectionDir2D θ 1) (w1pPartialDerivL 1 U),
    w1pPartialDerivL_apply_ae 0 U,
    w1pPartialDerivL_apply_ae 1 U] with x hadd hs0 hs1 hp0 hp1
  have h0x : (advectionDir2D θ 0 • w1pPartialDerivL 0 U) x =
      advectionDir2D θ 0 * ⟪W1p.gradient U x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
    rw [hs0, Pi.smul_apply, hp0, smul_eq_mul]
  have h1x : (advectionDir2D θ 1 • w1pPartialDerivL 1 U) x =
      advectionDir2D θ 1 * ⟪W1p.gradient U x, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ := by
    rw [hs1, Pi.smul_apply, hp1, smul_eq_mul]
  calc (advectionDir2D θ 0 • w1pPartialDerivL 0 U +
          advectionDir2D θ 1 • w1pPartialDerivL 1 U) x
      = (advectionDir2D θ 0 • w1pPartialDerivL 0 U) x +
          (advectionDir2D θ 1 • w1pPartialDerivL 1 U) x := hadd
    _ = advectionDir2D θ 0 * ⟪W1p.gradient U x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ +
          advectionDir2D θ 1 * ⟪W1p.gradient U x, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ :=
        congrArg₂ (· + ·) h0x h1x
    _ = ⟪advectionDir2D θ, W1p.gradient U x⟫_ℝ := by
        have hinner : ∀ g : EuclideanSpace ℝ (Fin 2),
            advectionDir2D θ 0 * ⟪g, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ +
              advectionDir2D θ 1 * ⟪g, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ =
              ⟪advectionDir2D θ, g⟫_ℝ := fun g ↦ by
          rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
            PiLp.inner_apply, Fin.sum_univ_two]
          simp [mul_comm]
        exact hinner (W1p.gradient U x)

/-- Cross-sectionally averaged 1D electrostatic potential
`u(x) = L_y⁻¹ ∫_0^{L_y} φ(x, y) dy`. -/
noncomputable def diodeCrossPotential (L_y : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  L_y⁻¹ * ∫ y in (0 : ℝ)..L_y, φ x y

theorem diodeCrossPotential_def (L_y : ℝ) (φ : ℝ → ℝ → ℝ) :
    diodeCrossPotential L_y φ = fun x ↦ L_y⁻¹ * ∫ y in (0 : ℝ)..L_y, φ x y := by rfl

@[simp, grind =]
theorem diodeCrossPotential_apply (L_y : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    diodeCrossPotential L_y φ x = L_y⁻¹ * ∫ y in (0 : ℝ)..L_y, φ x y := by rfl

/-- For `L_y ≠ 0`, `diodeCrossPotential` reproduces constant potentials identically. -/
theorem diodeCrossPotential_const {L_y : ℝ} (hLy : L_y ≠ 0) (c x : ℝ) :
    diodeCrossPotential L_y (fun _ _ ↦ c) x = c := by
  rw [diodeCrossPotential_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hLy, one_mul]

/-- Cross-sectionally integrated 1D axial diode current
`J(x) = ∫_0^{L_y} j_x(x, y) dy`. -/
noncomputable def diodeAxialCurrent (L_y : ℝ) (j_x : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..L_y, j_x x y

theorem diodeAxialCurrent_def (L_y : ℝ) (j_x : ℝ → ℝ → ℝ) :
    diodeAxialCurrent L_y j_x = fun x ↦ ∫ y in (0 : ℝ)..L_y, j_x x y := by rfl

@[simp, grind =]
theorem diodeAxialCurrent_apply (L_y : ℝ) (j_x : ℝ → ℝ → ℝ) (x : ℝ) :
    diodeAxialCurrent L_y j_x x = ∫ y in (0 : ℝ)..L_y, j_x x y := by rfl

/-- **Cross-Sectional Diode Current Conservation**:
under steady 2D charge conservation `∂_x j_x(x₀, y) + ∂_y j_y(x₀, y) = 0` for `y ∈ [[0, L_y]]` and
insulating top/bottom boundaries `j_y(x₀, 0) = 0 = j_y(x₀, L_y)`, the integrated axial current
`J(x) = diodeAxialCurrent L_y j_x x` satisfies `HasDerivAt J 0 x₀`. -/
theorem hasDerivAt_diodeAxialCurrent_eq_zero (L_y : ℝ) {j_x j_y : ℝ → ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs : s ∈ 𝓝 x₀)
    (hjx_cont : ContinuousOn j_x.uncurry (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjx_diff : ∀ x ∈ s, ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (fun x' ↦ j_x x' y) x)
    (hdjx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ j_x x' p.2) p.1) (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjy_diff : ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (j_y x₀) y)
    (hdiv : ∀ y ∈ [[(0 : ℝ), L_y]], deriv (fun x' ↦ j_x x' y) x₀ + deriv (j_y x₀) y = 0)
    (hbot : j_y x₀ 0 = 0) (htop : j_y x₀ L_y = 0) :
    HasDerivAt (diodeAxialCurrent L_y j_x) 0 x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  set Kx : Set ℝ := Metric.closedBall x₀ (ε / 2)
  have hKx_sub : Kx ⊆ s := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hKx_nhds : Kx ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ (half_pos hε)
  have hx₀_Kx : x₀ ∈ Kx := Metric.mem_closedBall_self (half_pos hε).le
  have hK_prod : Kx ×ˢ [[(0 : ℝ), L_y]] ⊆ s ×ˢ [[(0 : ℝ), L_y]] :=
    Set.prod_mono_left hKx_sub
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x₀ (ε / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
      (hdjx_cont.mono hK_prod)
  have hslice_cont : ∀ x ∈ Kx, ContinuousOn (j_x x) [[(0 : ℝ), L_y]] := fun x hx ↦
    hjx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hKx_sub hx, hy⟩)
  have hdx_cont : ContinuousOn (fun y ↦ deriv (fun x' ↦ j_x x' y) x₀) [[(0 : ℝ), L_y]] :=
    hdjx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hKx_sub hx₀_Kx, hy⟩)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (j_x x) (volume.restrict (Ι (0 : ℝ) L_y)) := by
    filter_upwards [hKx_nhds] with x hx
    exact ((hslice_cont x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := j_x) (F' := fun x y ↦ deriv (fun x' ↦ j_x x' y) x) (bound := fun _ ↦ M)
    hKx_nhds hF_meas (hslice_cont x₀ hx₀_Kx).intervalIntegrable
    ((hdx_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun y hy x hx ↦ hM (x, y) ⟨hx, uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y hy x hx ↦
      (hjx_diff x (hKx_sub hx) y (uIoc_subset_uIcc hy)).hasDerivAt)
  have hcongr : ∫ y in (0 : ℝ)..L_y, deriv (fun x' ↦ j_x x' y) x₀ =
      -∫ y in (0 : ℝ)..L_y, deriv (j_y x₀) y := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    linarith [hdiv y hy]
  have hdy_cont : ContinuousOn (deriv (j_y x₀)) [[(0 : ℝ), L_y]] :=
    hdx_cont.neg.congr fun y hy ↦ by
      simp only [Pi.neg_apply]
      linarith [hdiv y hy]
  have hftc : ∫ y in (0 : ℝ)..L_y, deriv (j_y x₀) y = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub hjy_diff hdy_cont.intervalIntegrable, htop, hbot,
      sub_self]
  rw [hcongr, hftc, neg_zero] at hleib
  exact hleib.2

/-- Classical derivative corollary `dJ / dx = 0` for `diodeAxialCurrent`. -/
theorem deriv_diodeAxialCurrent_eq_zero (L_y : ℝ) {j_x j_y : ℝ → ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs : s ∈ 𝓝 x₀)
    (hjx_cont : ContinuousOn j_x.uncurry (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjx_diff : ∀ x ∈ s, ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (fun x' ↦ j_x x' y) x)
    (hdjx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ j_x x' p.2) p.1) (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjy_diff : ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (j_y x₀) y)
    (hdiv : ∀ y ∈ [[(0 : ℝ), L_y]], deriv (fun x' ↦ j_x x' y) x₀ + deriv (j_y x₀) y = 0)
    (hbot : j_y x₀ 0 = 0) (htop : j_y x₀ L_y = 0) :
    deriv (diodeAxialCurrent L_y j_x) x₀ = 0 :=
  (hasDerivAt_diodeAxialCurrent_eq_zero L_y hs hjx_cont hjx_diff hdjx_cont hjy_diff hdiv hbot
    htop).deriv

/-- Spatial constancy `J(x₁) = J(x₂)` of the integrated diode current across any interval
`[a, b] ⊆ s` (`s` open) under steady 2D charge conservation and insulating top/bottom boundaries. -/
theorem diodeAxialCurrent_eq_of_charge_conservation (L_y : ℝ) {j_x j_y : ℝ → ℝ → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) {a b : ℝ} (hab : Set.Icc a b ⊆ s)
    (hjx_cont : ContinuousOn j_x.uncurry (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjx_diff : ∀ x ∈ s, ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (fun x' ↦ j_x x' y) x)
    (hdjx_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ j_x x' p.2) p.1) (s ×ˢ [[(0 : ℝ), L_y]]))
    (hjy_diff : ∀ x ∈ s, ∀ y ∈ [[(0 : ℝ), L_y]], DifferentiableAt ℝ (j_y x) y)
    (hdiv : ∀ x ∈ s, ∀ y ∈ [[(0 : ℝ), L_y]], deriv (fun x' ↦ j_x x' y) x + deriv (j_y x) y = 0)
    (hbot : ∀ x ∈ s, j_y x 0 = 0) (htop : ∀ x ∈ s, j_y x L_y = 0)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) :
    diodeAxialCurrent L_y j_x x₁ = diodeAxialCurrent L_y j_x x₂ := by
  rcases lt_or_ge a b with hlt | hge
  · have hzero : ∀ x ∈ Set.Icc a b, HasDerivAt (diodeAxialCurrent L_y j_x) 0 x := fun x hx ↦
      hasDerivAt_diodeAxialCurrent_eq_zero L_y (hs_open.mem_nhds (hab hx)) hjx_cont hjx_diff
        hdjx_cont (hjy_diff x (hab hx)) (hdiv x (hab hx)) (hbot x (hab hx)) (htop x (hab hx))
    have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
      (fun x hx ↦ (hzero x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_) hx₁ hx₂
    have hfderiv :
        HasFDerivWithinAt (diodeAxialCurrent L_y j_x) (0 : ℝ →L[ℝ] ℝ) (Set.Icc a b) x := by
      simpa using (hzero x hx).hasFDerivAt.hasFDerivWithinAt
    exact hfderiv.fderivWithin (hud x hx)
  · have heq : x₁ = x₂ := by linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
    rw [heq]

/-- Concrete 2D recirculating axial current density
`j_x(x, y) = I_a + cos x (1 - 2 y / L_y)`. -/
noncomputable def diodeRecirculatingJx (I_a L_y x y : ℝ) : ℝ :=
  I_a + Real.cos x * (1 - 2 * y / L_y)

theorem diodeRecirculatingJx_def (I_a L_y x y : ℝ) :
    diodeRecirculatingJx I_a L_y x y = I_a + Real.cos x * (1 - 2 * y / L_y) := by rfl

/-- Concrete 2D recirculating transverse current density
`j_y(x, y) = sin x (y - y^2 / L_y)` vanishing on `y = 0` and `y = L_y`. -/
noncomputable def diodeRecirculatingJy (L_y x y : ℝ) : ℝ :=
  Real.sin x * (y - y ^ 2 / L_y)

theorem diodeRecirculatingJy_def (L_y x y : ℝ) :
    diodeRecirculatingJy L_y x y = Real.sin x * (y - y ^ 2 / L_y) := by rfl

/-- Intended-domain non-vacuity check for `diodeAxialCurrent`: for `0 < L_y`, the non-constant 2D
recirculating current field `(diodeRecirculatingJx I_a L_y, diodeRecirculatingJy L_y)` satisfies
insulating top/bottom boundaries, exact 2D divergence-free charge conservation everywhere,
strictly positive interior vertical current `j_y(π / 2, L_y / 2) = L_y / 4 > 0`, and constant
cross-sectional axial current
`diodeAxialCurrent L_y (diodeRecirculatingJx I_a L_y) x = I_a * L_y`. -/
theorem diodeRecirculating_nonvacuity {L_y : ℝ} (hLy : 0 < L_y) (I_a : ℝ) :
    (∀ x : ℝ, diodeRecirculatingJy L_y x 0 = 0 ∧ diodeRecirculatingJy L_y x L_y = 0) ∧
    (∀ x y : ℝ, deriv (fun x' ↦ diodeRecirculatingJx I_a L_y x' y) x +
      deriv (diodeRecirculatingJy L_y x) y = 0) ∧
    0 < diodeRecirculatingJy L_y (Real.pi / 2) (L_y / 2) ∧
    ∀ x : ℝ, diodeAxialCurrent L_y (diodeRecirculatingJx I_a L_y) x = I_a * L_y := by
  have hLy_ne : L_y ≠ 0 := hLy.ne'
  have hp_quad : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / L_y) (1 - 2 * y / L_y) y := fun y ↦ by
    have h1 := hasDerivAt_id y
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / L_y) (2 * y ^ (2 - 1) / L_y) y :=
      (hasDerivAt_pow 2 y).div_const L_y
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / L_y) (1 - 2 * y ^ (2 - 1) / L_y) y :=
      h1.sub h2
    have hd : 1 - (2 : ℝ) * y ^ (2 - 1) / L_y = 1 - 2 * y / L_y := by ring
    rwa [hd] at hsub
  have hdx : ∀ x y : ℝ, HasDerivAt (fun x' ↦ diodeRecirculatingJx I_a L_y x' y)
      (-Real.sin x * (1 - 2 * y / L_y)) x := fun x y ↦ by
    simp only [diodeRecirculatingJx_def]
    simpa using ((Real.hasDerivAt_cos x).mul_const (1 - 2 * y / L_y)).const_add I_a
  have hdy : ∀ x y : ℝ, HasDerivAt (diodeRecirculatingJy L_y x)
      (Real.sin x * (1 - 2 * y / L_y)) y := fun x y ↦ by
    rw [show diodeRecirculatingJy L_y x = fun t ↦ Real.sin x * (t - t ^ 2 / L_y) from rfl]
    simpa using (hp_quad y).const_mul (Real.sin x)
  refine ⟨fun x ↦ ⟨by simp [diodeRecirculatingJy_def], ?_⟩, fun x y ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [diodeRecirculatingJy_def]
    have h0 : L_y - L_y ^ 2 / L_y = 0 := by
      field_simp [hLy_ne]
      ring
    rw [h0, mul_zero]
  · rw [(hdx x y).deriv, (hdy x y).deriv]
    ring
  · rw [diodeRecirculatingJy_def, Real.sin_pi_div_two, one_mul]
    have hq : L_y / 2 - (L_y / 2) ^ 2 / L_y = L_y / 4 := by
      field_simp [hLy_ne]
      ring
    rw [hq]
    linarith
  · rw [diodeAxialCurrent_apply]
    set G : ℝ → ℝ := fun y ↦ I_a * y + Real.cos x * (y - y ^ 2 / L_y)
    have hG_deriv : ∀ y ∈ [[(0 : ℝ), L_y]],
        HasDerivAt G (diodeRecirculatingJx I_a L_y x y) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ I_a * t) I_a y := by
        simpa using (hasDerivAt_id y).const_mul I_a
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos x * (t - t ^ 2 / L_y))
          (Real.cos x * (1 - 2 * y / L_y)) y := (hp_quad y).const_mul (Real.cos x)
      exact h1.add h2
    have hcont : Continuous (diodeRecirculatingJx I_a L_y x) := by
      rw [show diodeRecirculatingJx I_a L_y x = fun y ↦ I_a + Real.cos x * (1 - 2 * y / L_y)
        from rfl]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable 0 L_y)]
    dsimp only [G]
    field_simp [hLy_ne]
    ring

end AdvectionAndDiode

/-! ### 4. End-to-End Joint Pipeline Non-Vacuity Synthesis on `threeCellDomain` -/

section EndToEndSynthesis

/-- Single boundary-group map `Fin 2 → Fin 1` grouping both boundary endpoints of `threeCellDomain`
(`N₀ = 2`, `r = 1`, `N₁ = 3`). -/
def threeCellSingleBdryGroup : Fin 2 → Fin 1 := fun _ ↦ 0

theorem threeCellSingleBdryGroup_def : threeCellSingleBdryGroup = fun _ ↦ 0 := by rfl

private lemma boundary_support_threeCell_single (γ : Fin 1) :
    ∀ e ∈ bdryEdgeGroup threeCellSingleBdryGroup γ, ∀ a : Fin 3, a ≠ threeCellBdryCell e →
      ⟪HDiv.div (threeCellFineBdry e), threeCellFineZero a⟫_ℝ = 0 := by
  rw [Fin.forall_fin_two]
  refine ⟨fun _ a hne ↦ ?_, fun _ a hne ↦ ?_⟩
  · rw [div_threeCellFineBdry_zero, inner_threeCellFineZero]
    have ha : (0 : Fin 3) ≠ a := fun h ↦ by
      rw [threeCellBdryCell_def] at hne
      exact hne h.symm
    simp [ha]
  · rw [div_threeCellFineBdry_one, inner_threeCellFineZero]
    have ha : (2 : Fin 3) ≠ a := fun h ↦ by
      rw [threeCellBdryCell_def] at hne
      exact hne h.symm
    simp [ha]

private lemma boundaryAggregateGram_threeCell_single_eq :
    boundaryAggregateGram threeCellWeightMatrix threeCellSingleBdryGroup threeCellBdryCell
      threeCellFineZero threeCellFineBdry =
    boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell
      threeCellFineZero threeCellFineBdry := by
  have h1 : boundaryAggregateGram threeCellWeightMatrix threeCellSingleBdryGroup threeCellBdryCell
      threeCellFineZero threeCellFineBdry =
      coarseBoundaryDivBlock threeCellWeightMatrix threeCellCellL threeCellCellR
        threeCellSingleBdryGroup threeCellBdryCell threeCellFineZero threeCellFineInt
        threeCellFineBdry 0 := by
    rw [boundaryAggregateGram_def, Fin.sum_univ_one]
    exact (coarseBoundaryDivBlock_eq_mul_diag_mul_transpose threeCellWeightMatrix threeCellCellL
      threeCellCellR threeCellSingleBdryGroup threeCellBdryCell threeCellFineZero
      threeCellFineInt threeCellFineBdry (boundary_support_threeCell_single 0)).symm
  have h2 : boundaryAggregateGram threeCellWeightMatrix id threeCellBdryCell
      threeCellFineZero threeCellFineBdry =
      ∑ γ : Fin 2, coarseBoundaryDivBlock threeCellWeightMatrix threeCellCellL threeCellCellR
        id threeCellBdryCell threeCellFineZero threeCellFineInt threeCellFineBdry γ := by
    rw [boundaryAggregateGram_def]
    exact Finset.sum_congr rfl fun γ _ ↦
      (coarseBoundaryDivBlock_eq_mul_diag_mul_transpose threeCellWeightMatrix threeCellCellL
        threeCellCellR id threeCellBdryCell threeCellFineZero threeCellFineInt threeCellFineBdry
        (boundary_support_threeCell γ)).symm
  rw [h1, h2]
  ext i α
  rw [Matrix.sum_apply, Fin.sum_univ_two,
    coarseBoundaryDivBlock_apply_eq_sum _ _ _ _ _ _ _ _ (boundary_support_threeCell_single 0),
    coarseBoundaryDivBlock_apply_eq_sum _ _ _ _ _ _ _ _ (boundary_support_threeCell 0),
    coarseBoundaryDivBlock_apply_eq_sum _ _ _ _ _ _ _ _ (boundary_support_threeCell 1)]
  have hg_all : bdryEdgeGroup threeCellSingleBdryGroup 0 = Finset.univ := by
    ext e
    simp [threeCellSingleBdryGroup_def]
  have hg0 : bdryEdgeGroup (id : Fin 2 → Fin 2) 0 = {0} := by ext e; fin_cases e <;> simp
  have hg1 : bdryEdgeGroup (id : Fin 2 → Fin 2) 1 = {1} := by ext e; fin_cases e <;> simp
  rw [hg_all, Fin.sum_univ_two, hg0, hg1, Finset.sum_singleton, Finset.sum_singleton]

/-- Positive definiteness of `boundaryAggregateGram` on `threeCellDomain` with
`threeCellSingleBdryGroup`. -/
theorem posDef_boundaryAggregateGram_threeCell_single :
    (boundaryAggregateGram threeCellWeightMatrix threeCellSingleBdryGroup threeCellBdryCell
      threeCellFineZero threeCellFineBdry).PosDef := by
  rw [boundaryAggregateGram_threeCell_single_eq]
  exact posDef_boundaryAggregateGram_threeCell

private lemma div_coarseOneForm_threeCell_int :
    let p₀₁ : CoarseIntIdx 2 := ⟨(0, 1), by decide⟩
    HDiv.div (coarseOneForm threeCellWeightMatrix threeCellCellL threeCellCellR
        threeCellSingleBdryGroup threeCellBdryCell threeCellFineInt threeCellFineBdry
        (Sum.inl p₀₁)) =
      (5 / 12 : ℝ) • threeCellFineZero 0 - (1 / 3 : ℝ) • threeCellFineZero 1 -
        (1 / 12 : ℝ) • threeCellFineZero 2 := by
  dsimp only
  rw [coarseOneForm_inl, coarseInteriorOneForm_apply, Fin.sum_univ_two]
  change (HDiv.divL (mu := volume) (Ω := threeCellDomain)) (_ + _) = _
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  change _ • HDiv.div (threeCellFineInt 0) + _ • HDiv.div (threeCellFineInt 1) = _
  rw [div_threeCellFineInt_zero, div_threeCellFineInt_one]
  have hw0 : threeCellWeightMatrix 0 (threeCellCellL 0) *
        threeCellWeightMatrix 1 (threeCellCellR 0) -
        threeCellWeightMatrix 1 (threeCellCellL 0) *
          threeCellWeightMatrix 0 (threeCellCellR 0) = 5 / 12 := by
    norm_num [threeCellWeightMatrix_def, threeCellCellL_def, threeCellCellR_def]
  have hw1 : threeCellWeightMatrix 0 (threeCellCellL 1) *
        threeCellWeightMatrix 1 (threeCellCellR 1) -
        threeCellWeightMatrix 1 (threeCellCellL 1) *
          threeCellWeightMatrix 0 (threeCellCellR 1) = 1 / 12 := by
    norm_num [threeCellWeightMatrix_def, threeCellCellL_def, threeCellCellR_def]
  rw [hw0, hw1]
  module

private lemma div_coarseOneForm_threeCell_bc (i : Fin 2) :
    HDiv.div (coarseOneForm threeCellWeightMatrix threeCellCellL threeCellCellR
        threeCellSingleBdryGroup threeCellBdryCell threeCellFineInt threeCellFineBdry
        (Sum.inr (i, 0))) =
      threeCellWeightMatrix i (threeCellBdryCell 0) • threeCellFineZero 0 +
        threeCellWeightMatrix i (threeCellBdryCell 1) • threeCellFineZero 2 := by
  have hg_all : bdryEdgeGroup threeCellSingleBdryGroup 0 = Finset.univ := by
    ext e
    simp [threeCellSingleBdryGroup_def]
  rw [coarseOneForm_inr, coarseBoundaryOneForm_apply, hg_all, Fin.sum_univ_two]
  change (HDiv.divL (mu := volume) (Ω := threeCellDomain)) (_ + _) = _
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  change _ • HDiv.div (threeCellFineBdry 0) + _ • HDiv.div (threeCellFineBdry 1) = _
  rw [div_threeCellFineBdry_zero, div_threeCellFineBdry_one]

/-- Positive definiteness of the `3 × 3` coarse 1-form mass matrix `M_1` on `threeCellDomain` with
`threeCellSingleBdryGroup`, proved via linear independence of the weak divergences of the 3 coarse
1-forms in `DomainL2 threeCellDomain`. -/
theorem posDef_coarseMassOne_threeCell_single :
    (coarseMassOne threeCellWeightMatrix threeCellCellL threeCellCellR threeCellSingleBdryGroup
      threeCellBdryCell threeCellFineInt threeCellFineBdry).PosDef := by
  rw [posDef_coarseMassOne_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc
  set ψ := coarseOneForm threeCellWeightMatrix threeCellCellL threeCellCellR
    threeCellSingleBdryGroup threeCellBdryCell threeCellFineInt threeCellFineBdry
  have hsum_zero : ∑ α : CoarseEdgeIdx 2 1, c α • ψ α = 0 := by
    apply HDiv.ext_field
    simpa [map_sum, map_smul] using hc
  have hdiv_zero : ∑ α : CoarseEdgeIdx 2 1, c α • HDiv.div (ψ α) = 0 := by
    simpa [map_sum, map_smul] using
      congrArg (HDiv.divL (mu := volume) (Ω := threeCellDomain)) hsum_zero
  let p₀₁ : CoarseIntIdx 2 := ⟨(0, 1), by decide⟩
  have hsub_int : ∀ q : CoarseIntIdx 2, q = p₀₁ := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    apply Subtype.ext
    fin_cases i <;> fin_cases j <;> simp [p₀₁] at hij ⊢
  have huniv_int : (Finset.univ : Finset (CoarseIntIdx 2)) = {p₀₁} := by
    ext q
    simp [hsub_int q]
  rw [Fintype.sum_sum_type, huniv_int, Finset.sum_singleton, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at hdiv_zero
  have hdiv_bc0 : HDiv.div (ψ (Sum.inr (0, 0))) =
      (3 / 4 : ℝ) • threeCellFineZero 0 + (1 / 4 : ℝ) • threeCellFineZero 2 := by
    dsimp only [ψ]
    rw [div_coarseOneForm_threeCell_bc 0]
    have hw : threeCellWeightMatrix 0 (threeCellBdryCell 0) = 3 / 4 ∧
        threeCellWeightMatrix 0 (threeCellBdryCell 1) = 1 / 4 := by
      norm_num [threeCellWeightMatrix_def, threeCellBdryCell_def]
    rw [hw.1, hw.2]
  have hdiv_bc1 : HDiv.div (ψ (Sum.inr (1, 0))) =
      (1 / 4 : ℝ) • threeCellFineZero 0 + (3 / 4 : ℝ) • threeCellFineZero 2 := by
    dsimp only [ψ]
    rw [div_coarseOneForm_threeCell_bc 1]
    have hw : threeCellWeightMatrix 1 (threeCellBdryCell 0) = 1 / 4 ∧
        threeCellWeightMatrix 1 (threeCellBdryCell 1) = 3 / 4 := by
      norm_num [threeCellWeightMatrix_def, threeCellBdryCell_def]
    rw [hw.1, hw.2]
  rw [show HDiv.div (ψ (Sum.inl p₀₁)) = _ from div_coarseOneForm_threeCell_int,
    hdiv_bc0, hdiv_bc1] at hdiv_zero
  have ht0 := congrArg (⟪·, threeCellFineZero 0⟫_ℝ) hdiv_zero
  have ht1 := congrArg (⟪·, threeCellFineZero 1⟫_ℝ) hdiv_zero
  have ht2 := congrArg (⟪·, threeCellFineZero 2⟫_ℝ) hdiv_zero
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left,
    inner_threeCellFineZero] at ht0 ht1 ht2
  norm_num at ht0 ht1 ht2
  intro α
  rcases α with q | ⟨i, γ⟩
  · rw [hsub_int q]
    linarith
  · have hγ : γ = 0 := Subsingleton.elim γ 0
    subst hγ
    fin_cases i
    · change c (Sum.inr (0, 0)) = 0
      linarith
    · change c (Sum.inr (1, 0)) = 0
      linarith

private lemma integral_threeCellFineZero (a : Fin 3) :
    ∫ x, threeCellFineZero a x
      ∂volume.restrict (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  set μ₃ := volume.restrict (threeCellDomain : Set (EuclideanSpace ℝ (Fin 1)))
  have hinner : ⟪threeCellFineZero a, Lp.const 2 μ₃ (1 : ℝ)⟫_ℝ =
      ∫ x, threeCellFineZero a x ∂μ₃ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ₃ (1 : ℝ)] with x hc
    change ⟪threeCellFineZero a x, (Lp.const 2 μ₃ (1 : ℝ)) x⟫_ℝ = threeCellFineZero a x
    rw [hc, Function.const_apply]
    simp
  rw [← hinner, ← sum_threeCellFineZero_eq_const_one, inner_sum]
  simp [inner_threeCellFineZero]

/-- Strict positivity and domain-measure conservation (`∑_i s_i = 3`) of the coarse `P_0` scalar
geometric embeddings on `threeCellDomain`. -/
theorem coarseScalarGeomEmbedding_threeCell_pos_and_sum :
    (∀ i : Fin 2, 0 < coarseScalarGeomEmbedding threeCellWeightMatrix threeCellFineZero i) ∧
      ∑ i : Fin 2, coarseScalarGeomEmbedding threeCellWeightMatrix threeCellFineZero i = 3 := by
  refine ⟨fun i ↦ coarseScalarGeomEmbedding_pos isPoUWeightMatrix_threeCellWeightMatrix
    (fun b ↦ by rw [integral_threeCellFineZero]; norm_num) (a := 0)
    (by fin_cases i <;> norm_num [threeCellWeightMatrix_def])
    (by rw [integral_threeCellFineZero]; norm_num), ?_⟩
  rw [sum_coarseScalarGeomEmbedding isPoUWeightMatrix_threeCellWeightMatrix]
  simp [integral_threeCellFineZero]

/-- Canonical `Fact` witness that `rbfEdgeKernel (m := 2) 1` induces a positive-semidefinite
operator kernel via `RKHS.toOpKernel`. -/
scoped instance instFactPosSemidefToOpKernelRbf2 :
    Fact (RKHS.toOpKernel (rbfEdgeKernel (m := 2) 1)).PosSemidef :=
  ⟨(isPsdKernel_rbfEdgeKernel (m := 2) 1).posSemidef_toOpKernel⟩

/-- Reproducing kernel Hilbert space `RKHS.OfKernel (RKHS.toOpKernel (rbfEdgeKernel 1))` on
`EuclideanSpace ℝ (Fin 2)`. -/
abbrev RbfUnit2RKHS : Type :=
  RKHS.OfKernel (RKHS.toOpKernel (rbfEdgeKernel (m := 2) 1))

/-- **End-to-End Joint Pipeline Non-Vacuity Theorem**: on `threeCellDomain` (`(0, 3)`) with
`threeCellWeightMatrix` and `threeCellSingleBdryGroup`, all FEEC PoU/rank/mass-positivity
hypotheses hold simultaneously (`M_0 ≻ 0`, `M_1 ≻ 0`, `rank(D) = 2`), the coarse scalar geometric
embeddings are strictly positive and sum to `3`, feeding the induced `(M_1, D)` and shared RBF edge
kernel (`0 < σ_ε`) into `GraphOptimalRecovery` yields positive-definite inner Hessian, outer normal
matrix, unique KKT saddle-point solvability, and strict constrained global optimality of
`schurOptimalFlux`, and feeding `RbfUnit2RKHS` on `ℝ²` with canonical multivariate Gaussian noise
`ε = id` under `multivariateGaussian 0 (σ_ε^2 • 1)` into `PosteriorErrorBound` yields the posterior
covariance and diagonal MSE bounds. -/
theorem threeCell_endToEnd_pipeline_synthesis {ΓIdx : Type*} [Fintype ΓIdx] {M N : ℕ}
    (X_feat : CoarseEdgeIdx 2 1 × Fin 1 → EuclideanSpace ℝ (Fin 2))
    (R_Γ : Matrix ΓIdx (CoarseEdgeIdx 2 1) ℝ)
    (g_D : CoarseEdgeIdx 2 1 → ℝ) (F_data : ΓIdx → ℝ) (f_src u : Fin 2 → ℝ)
    (X_pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (Z : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin M → ℝ) {σ_ε : ℝ} (hσ : 0 < σ_ε) :
    let M₀ := coarseMassZero threeCellWeightMatrix threeCellFineZero
    let M₁ := coarseMassOne threeCellWeightMatrix threeCellCellL threeCellCellR
      threeCellSingleBdryGroup threeCellBdryCell threeCellFineInt threeCellFineBdry
    let D := coarseDivMatrix threeCellWeightMatrix threeCellCellL threeCellCellR
      threeCellSingleBdryGroup threeCellBdryCell threeCellFineZero threeCellFineInt
      threeCellFineBdry
    let K_c := (sharedEdgeKernel (rbfEdgeKernel (m := 2) 1) X_feat).submatrix
      (fun e ↦ (e, 0)) (fun e ↦ (e, 0))
    let K_tilde := regKernel K_c σ_ε
    let H := innerRecoveryHessian K_tilde R_Γ
    let r_t := kktRhsTop R_Γ M₁ D g_D F_data u
    let r_b := kktRhsBot M₁ D (reducedConservationRhs M₁ D f_src g_D) u
    let F_star := schurOptimalFlux H D r_t r_b
    let P_gauss := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
      (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
    IsPoUWeightMatrix threeCellWeightMatrix ∧
      (boundaryAggregateGram threeCellWeightMatrix threeCellSingleBdryGroup threeCellBdryCell
        threeCellFineZero threeCellFineBdry).PosDef ∧
      D.rank = 2 ∧ Function.Surjective D.mulVec ∧ M₀.PosDef ∧ M₁.PosDef ∧
      (∀ i : Fin 2, 0 < coarseScalarGeomEmbedding threeCellWeightMatrix threeCellFineZero i) ∧
      (∑ i : Fin 2, coarseScalarGeomEmbedding threeCellWeightMatrix threeCellFineZero i = 3) ∧
      H.PosDef ∧ (D * M₁⁻¹ * Dᵀ).PosDef ∧
      (∃! z : CoarseEdgeIdx 2 1 ⊕ Fin 2 → ℝ, kktMatrix H D *ᵥ z = Sum.elim r_t r_b) ∧
      (∀ F_gp : CoarseEdgeIdx 2 1 → ℝ, D *ᵥ F_gp = r_b →
        innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_star ≤
          innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp ∧
        (innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_gp =
          innerRecoveryObjective K_tilde R_Γ M₁ D g_D F_data u F_star ↔ F_gp = F_star)) ∧
      (∀ f : RbfUnit2RKHS,
        (∫ ω, (boundaryFluxError RbfUnit2RKHS X_pts Z σ_ε v f
            (fun i ↦ f (X_pts i) + ω i)) ^ 2 ∂P_gauss) ≤
          ‖f‖ ^ 2 * (v ⬝ᵥ (posteriorCovMatrix RbfUnit2RKHS X_pts Z σ_ε *ᵥ v)) + σ_ε ^ 2 *
            ‖WithLp.toLp 2 (v ᵥ* (rkhsCrossMatrix RbfUnit2RKHS Z X_pts *
              (rkhsRegMatrix RbfUnit2RKHS X_pts σ_ε)⁻¹))‖ ^ 2 ∧
        (∫ ω, (boundaryFluxError RbfUnit2RKHS X_pts Z σ_ε v f
            (fun i ↦ f (X_pts i) + ω i)) ^ 2 ∂P_gauss) ≤
          ‖f‖ ^ 2 * (∑ m : Fin M, |v m| * posteriorPointwiseStd RbfUnit2RKHS X_pts Z σ_ε m) ^ 2 +
            σ_ε ^ 2 * ‖WithLp.toLp 2 (∑ m : Fin M, v m • fun j : Fin N ↦
              (rkhsCrossMatrix RbfUnit2RKHS Z X_pts *
                (rkhsRegMatrix RbfUnit2RKHS X_pts σ_ε)⁻¹) m j)‖ ^ 2) := by
  dsimp only
  have hsurj := surjective_coarseDivMatrix_of_posDef_sum_boundary threeCellWeightMatrix
    threeCellCellL threeCellCellR threeCellSingleBdryGroup threeCellBdryCell threeCellFineZero
    threeCellFineInt threeCellFineBdry boundary_support_threeCell_single
    posDef_boundaryAggregateGram_threeCell_single
  have hrank := rank_coarseDivMatrix_eq_of_posDef_sum_boundary threeCellWeightMatrix
    threeCellCellL threeCellCellR threeCellSingleBdryGroup threeCellBdryCell threeCellFineZero
    threeCellFineInt threeCellFineBdry boundary_support_threeCell_single
    posDef_boundaryAggregateGram_threeCell_single
  have hM0 := posDef_coarseMassZero_of_surjective_coarseDivMatrix hsurj
  have hM1 := posDef_coarseMassOne_threeCell_single
  have hKc : ((sharedEdgeKernel (rbfEdgeKernel (m := 2) 1) X_feat).submatrix
      (fun e : CoarseEdgeIdx 2 1 ↦ (e, (0 : Fin 1))) (fun e ↦ (e, 0))).PosSemidef :=
    (posSemidef_sharedEdgeKernel (isPsdKernel_rbfEdgeKernel (m := 2) 1) X_feat).submatrix _
  have hKt := posDef_regKernel hKc hσ
  have hH := posDef_innerRecoveryHessian hKc hσ R_Γ
  have hgeom := coarseScalarGeomEmbedding_threeCell_pos_and_sum
  have hLaw : HasLaw (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)))
      (multivariateGaussian 0 (σ_ε ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨isPoUWeightMatrix_threeCellWeightMatrix, posDef_boundaryAggregateGram_threeCell_single,
    hrank, hsurj, hM0, hM1, hgeom.1, hgeom.2, hH, posDef_outerNormalMatrix hM1 hsurj,
    existsUnique_kktMatrix_mulVec hH hsurj _ _, fun F_gp hfeas ↦
      ⟨innerRecoveryObjective_schurOptimalFlux_le hKt R_Γ _ hsurj g_D F_data u _ hfeas,
       innerRecoveryObjective_eq_iff_eq_schurOptimalFlux hKt R_Γ _ hsurj g_D F_data u _ hfeas⟩,
    fun f ↦ ⟨integral_sq_boundaryFluxError_le_posteriorCov RbfUnit2RKHS X_pts Z hσ v f hLaw,
      integral_sq_boundaryFluxError_le_diagStd RbfUnit2RKHS X_pts Z hσ v f hLaw⟩⟩

end EndToEndSynthesis

end Papers.arxiv_2606_11650
