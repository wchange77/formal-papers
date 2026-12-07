module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roua Rouatbi, Juan-Esteban Suarez Cardona,
   Ivo F. Sbalzarini, "The Push-Forward Transform for Continuous and Robust Comparison of
   Dynamic Shapes", arXiv:2608.02306 (v1), https://arxiv.org/abs/2608.02306. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Foundational Carriers and Definitions for the Push-Forward Transform

This module formalizes the geometric domains, level-set shape representations, push-forward
transform, boundary deformation maps, and radial and harmonic deformation map extensions from
Section 3 of Rouatbi, Suarez Cardona, and Sbalzarini, *The Push-Forward Transform for Continuous
and Robust Comparison of Dynamic Shapes* (`arXiv:2608.02306v1`).

## Main declarations

* `Papers.arxiv_2608_02306.openHypercube`, `refBall`, `refClosedBall`, `refSphere`:
  canonical ambient cube $(-1, 1)^d$ and unit reference ball/sphere in $\mathbb{R}^d$.
* `Papers.arxiv_2608_02306.IsLevelSetFunction`, `shapeInterior`, `shapeExterior`,
  `closure_shapeInterior_eq`: level-set representation of a codimension-one shape boundary
  $\partial S \subseteq \Omega$ and topological closure identity $\overline{S} = S \cup \partial S$.
* `Papers.arxiv_2608_02306.IsC1DiffeomorphOn`, `IsOrientationPreservingC1DiffeomorphOn`,
  `pushForwardTransform`: $C^1$-diffeomorphisms between shape closures and the Push-Forward
  Transform $f_{S^*}(x) = f_S(\Psi(x))$.
* `Papers.arxiv_2608_02306.boundaryDeformationLoss`, `boundaryDeformationInfLoss`:
  closest-point Hausdorff-measure functional for boundary deformation maps.
* `Papers.arxiv_2608_02306.radialBoundaryMap`, `radialExtension`, `radialExtension2DPolar`,
  `radialExtension3DSpherical`: radial deformation map extensions in Cartesian, 2D polar, and 3D
  spherical coordinates.
* `Papers.arxiv_2608_02306.IsHarmonicExtension`, `eqOn_refClosedBall_of_isHarmonicExtension`:
  componentwise harmonic extension $\Delta \Psi_h = 0$ on $B_r$ with Dirichlet trace $\psi_S$ on
  $\partial B_r$, and uniqueness on $\overline{B_r}$ via the maximum principle.

## Source correspondence

* Definition 1 (`main.tex:106-120`): `IsLevelSetFunction`, `shapeInterior`,
  `shapeExterior`, `closure_shapeInterior_eq`.
* Definition 2 (`main.tex:124-131`): `IsC1DiffeomorphOn`, `pushForwardTransform`.
* Definition 3, Equation (1) (`main.tex:135-142`): `boundaryDeformationLoss`,
  `boundaryDeformationInfLoss`, `IsBoundaryDeformationMap`.
* Definition 4 (`main.tex:155-168`): `angularDomain2D`, `angularDomain3D`,
  `radialBoundaryMap`, `radialExtension`, `radialExtension2DPolar`,
  `radialExtension3DSpherical`.
* Definition 5, Equation (2) (`main.tex:181-192`): `IsHarmonicExtension`,
  `laplacian_euclidean_apply`, `eqOn_refClosedBall_of_isHarmonicExtension`.
-/

public section

namespace Papers.arxiv_2608_02306

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped Laplacian

/-! ### Ambient Euclidean domains and reference shapes -/

/-- Canonical $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the $\ell^2$ norm. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The open ambient hypercube $\Omega = (-1, 1)^d \subseteq \mathbb{R}^d$. -/
def openHypercube (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (-1 : ℝ) 1}

theorem openHypercube_def (d : ℕ) :
    openHypercube d = {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (-1 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_openHypercube_iff {d : ℕ} {x : Euc d} :
    x ∈ openHypercube d ↔ ∀ i : Fin d, -1 < x i ∧ x i < 1 := by rfl

/-- The open hypercube $(-1, 1)^d$ is open in $\mathbb{R}^d$. -/
theorem isOpen_openHypercube (d : ℕ) : IsOpen (openHypercube d) := by
  have heq : openHypercube d = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp [openHypercube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Boundedness of the open hypercube $(-1, 1)^d$. -/
theorem isBounded_openHypercube (d : ℕ) : Bornology.IsBounded (openHypercube d) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := mem_openHypercube_iff.mp hx i
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hxi.1, hxi.2]
    _ = d := by simp

/-- The open unit reference ball $B_r = \{x \in \mathbb{R}^d : \|x\|_2 < 1\}$. -/
noncomputable def refBall (d : ℕ) : Set (Euc d) := Metric.ball 0 1

theorem refBall_def (d : ℕ) : refBall d = Metric.ball 0 1 := by rfl

@[simp, grind =]
theorem mem_refBall_iff {d : ℕ} {x : Euc d} : x ∈ refBall d ↔ ‖x‖ < 1 := by
  rw [refBall_def, mem_ball_zero_iff]

/-- The closed unit reference ball $\overline{B_r} = \{x \in \mathbb{R}^d : \|x\|_2 \le 1\}$. -/
noncomputable def refClosedBall (d : ℕ) : Set (Euc d) := Metric.closedBall 0 1

theorem refClosedBall_def (d : ℕ) : refClosedBall d = Metric.closedBall 0 1 := by rfl

@[simp, grind =]
theorem mem_refClosedBall_iff {d : ℕ} {x : Euc d} : x ∈ refClosedBall d ↔ ‖x‖ ≤ 1 := by
  rw [refClosedBall_def, mem_closedBall_zero_iff]

/-- The unit reference sphere $\partial B_r = \{x \in \mathbb{R}^d : \|x\|_2 = 1\}$. -/
noncomputable def refSphere (d : ℕ) : Set (Euc d) := Metric.sphere 0 1

theorem refSphere_def (d : ℕ) : refSphere d = Metric.sphere 0 1 := by rfl

@[simp, grind =]
theorem mem_refSphere_iff {d : ℕ} {x : Euc d} : x ∈ refSphere d ↔ ‖x‖ = 1 := by
  rw [refSphere_def, mem_sphere_zero_iff_norm]

/-- The open unit ball $B_r$ is contained in the open hypercube $(-1, 1)^d$. -/
theorem refBall_subset_openHypercube (d : ℕ) : refBall d ⊆ openHypercube d := by
  intro x hx
  rw [mem_openHypercube_iff]
  intro i
  have hlt : |x i| < 1 := by
    calc
      |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ < 1 := mem_refBall_iff.mp hx
  exact abs_lt.mp hlt

/-- The 2D angular parameter domain $\Theta_2 = [0, 2\pi)$. -/
noncomputable def angularDomain2D : Set ℝ := Set.Ico 0 (2 * Real.pi)

theorem angularDomain2D_def : angularDomain2D = Set.Ico 0 (2 * Real.pi) := by rfl

@[simp, grind =]
theorem mem_angularDomain2D_iff {θ : ℝ} :
    θ ∈ angularDomain2D ↔ 0 ≤ θ ∧ θ < 2 * Real.pi := by rfl

/-- The 3D angular parameter domain $\Theta_3 = [0, \pi] \times [0, 2\pi)$. -/
noncomputable def angularDomain3D : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)

theorem angularDomain3D_def :
    angularDomain3D = Set.Icc 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi) := by rfl

@[simp, grind =]
theorem mem_angularDomain3D_iff {p : ℝ × ℝ} :
    p ∈ angularDomain3D ↔ (0 ≤ p.1 ∧ p.1 ≤ Real.pi) ∧ (0 ≤ p.2 ∧ p.2 < 2 * Real.pi) := by rfl

/-! ### Level-set functions and shape domains -/

/-- A function $L_S : \mathbb{R}^d \to \mathbb{R}$ is a level-set function on $\Omega$ for the
shape boundary $\partial S \subseteq \Omega$ if $L_S \in C^1(\Omega)$, $\nabla L_S \neq 0$ on
$\partial S$, and $\partial S = \{x \in \Omega : L_S(x) = 0\}$. -/
def IsLevelSetFunction {d : ℕ} (Ω bdyS : Set (Euc d)) (L : Euc d → ℝ) : Prop :=
  bdyS ⊆ Ω ∧ ContDiffOn ℝ 1 L Ω ∧ (∀ x ∈ bdyS, gradient L x ≠ 0) ∧
    bdyS = {x ∈ Ω | L x = 0}

theorem isLevelSetFunction_def {d : ℕ} (Ω bdyS : Set (Euc d)) (L : Euc d → ℝ) :
    IsLevelSetFunction Ω bdyS L =
      (bdyS ⊆ Ω ∧ ContDiffOn ℝ 1 L Ω ∧ (∀ x ∈ bdyS, gradient L x ≠ 0) ∧
        bdyS = {x ∈ Ω | L x = 0}) := by rfl

@[simp, grind =]
theorem isLevelSetFunction_iff {d : ℕ} {Ω bdyS : Set (Euc d)} {L : Euc d → ℝ} :
    IsLevelSetFunction Ω bdyS L ↔
      bdyS ⊆ Ω ∧ ContDiffOn ℝ 1 L Ω ∧ (∀ x ∈ bdyS, gradient L x ≠ 0) ∧
        bdyS = {x ∈ Ω | L x = 0} := by rfl

/-- Interior shape domain $S := \{x \in \Omega : L_S(x) > 0\}$ associated with a level-set
function $L_S$. -/
def shapeInterior {d : ℕ} (Ω : Set (Euc d)) (L : Euc d → ℝ) : Set (Euc d) :=
  {x ∈ Ω | 0 < L x}

theorem shapeInterior_def {d : ℕ} (Ω : Set (Euc d)) (L : Euc d → ℝ) :
    shapeInterior Ω L = {x ∈ Ω | 0 < L x} := by rfl

@[simp, grind =]
theorem mem_shapeInterior_iff {d : ℕ} {Ω : Set (Euc d)} {L : Euc d → ℝ} {x : Euc d} :
    x ∈ shapeInterior Ω L ↔ x ∈ Ω ∧ 0 < L x := by rfl

/-- Exterior domain $S^c := \{x \in \Omega : L_S(x) < 0\}$ inside $\Omega$ associated with a
level-set function $L_S$. -/
def shapeExterior {d : ℕ} (Ω : Set (Euc d)) (L : Euc d → ℝ) : Set (Euc d) :=
  {x ∈ Ω | L x < 0}

theorem shapeExterior_def {d : ℕ} (Ω : Set (Euc d)) (L : Euc d → ℝ) :
    shapeExterior Ω L = {x ∈ Ω | L x < 0} := by rfl

@[simp, grind =]
theorem mem_shapeExterior_iff {d : ℕ} {Ω : Set (Euc d)} {L : Euc d → ℝ} {x : Euc d} :
    x ∈ shapeExterior Ω L ↔ x ∈ Ω ∧ L x < 0 := by rfl

/-- For an open ambient domain $\Omega$ and level-set function $L_S$, the shape interior $S$ is
open. -/
theorem isOpen_shapeInterior {d : ℕ} {Ω : Set (Euc d)} {bdyS : Set (Euc d)} {L : Euc d → ℝ}
    (hΩ : IsOpen Ω) (hL : IsLevelSetFunction Ω bdyS L) :
    IsOpen (shapeInterior Ω L) :=
  hL.2.1.continuousOn.isOpen_inter_preimage hΩ isOpen_Ioi

/-- The interior $S$, boundary $\partial S$, and exterior $S^c$ are pairwise disjoint and
partition $\Omega$. -/
theorem shape_partition_ambient {d : ℕ} {Ω bdyS : Set (Euc d)} {L : Euc d → ℝ}
    (hL : IsLevelSetFunction Ω bdyS L) :
    Disjoint (shapeInterior Ω L) bdyS ∧
      Disjoint (shapeInterior Ω L) (shapeExterior Ω L) ∧
      Disjoint bdyS (shapeExterior Ω L) ∧
      Ω = shapeInterior Ω L ∪ bdyS ∪ shapeExterior Ω L := by
  rcases hL with ⟨_, _, _, hbdy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxS hxb
    rw [hbdy] at hxb
    linarith [hxS.2, hxb.2]
  · rw [Set.disjoint_left]
    intro x hxS hxE
    linarith [hxS.2, hxE.2]
  · rw [Set.disjoint_left]
    intro x hxb hxE
    rw [hbdy] at hxb
    linarith [hxb.2, hxE.2]
  · ext x
    simp only [Set.mem_union, mem_shapeInterior_iff, mem_shapeExterior_iff, hbdy,
      Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_trichotomy (L x) 0 with hlt | heq | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl (Or.inr ⟨hx, heq⟩)
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- When $S = \{x \in \Omega : L_S(x) > 0\}$ has closure contained in the open domain $\Omega$,
nonvanishing of $\nabla L_S$ on $\partial S$ implies the exact topological closure identity
$\overline{S} = S \cup \partial S$ from Definition 1. -/
theorem closure_shapeInterior_eq {d : ℕ} {Ω bdyS : Set (Euc d)} {L : Euc d → ℝ}
    (hΩ : IsOpen Ω) (hL : IsLevelSetFunction Ω bdyS L)
    (hcl : closure (shapeInterior Ω L) ⊆ Ω) :
    closure (shapeInterior Ω L) = shapeInterior Ω L ∪ bdyS := by
  rcases hL with ⟨hbdyΩ, hC1, hgrad, hbdy⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hxΩ : x ∈ Ω := hcl hx
    have hnonneg : 0 ≤ L x := by
      by_contra hneg
      push Not at hneg
      have hopen : IsOpen {y ∈ Ω | L y < 0} :=
        hC1.continuousOn.isOpen_inter_preimage hΩ isOpen_Iio
      obtain ⟨y, hy_neg, hy_pos⟩ := mem_closure_iff.mp hx {y ∈ Ω | L y < 0} hopen ⟨hxΩ, hneg⟩
      linarith [hy_neg.2, hy_pos.2]
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact Or.inl ⟨hxΩ, hpos⟩
    · rw [hbdy]
      exact Or.inr ⟨hxΩ, hzero.symm⟩
  · rintro x (hxS | hxb)
    · exact subset_closure hxS
    · have hxΩ : x ∈ Ω := hbdyΩ hxb
      have hzero : L x = 0 := by
        rw [hbdy] at hxb
        exact hxb.2
      have hdiff : DifferentiableAt ℝ L x :=
        (hC1.differentiableOn one_ne_zero x hxΩ).differentiableAt (hΩ.mem_nhds hxΩ)
      set g : Euc d := gradient L x
      have hg_ne : g ≠ 0 := hgrad x hxb
      have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
      have hderiv : HasDerivAt (fun t : ℝ ↦ L (x + t • g)) (‖g‖ ^ 2) 0 := by
        have hstep : HasDerivAt (fun t : ℝ ↦ x + t • g) g 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
        have hAt : HasFDerivAt L (fderiv ℝ L x) (x + (0 : ℝ) • g) := by
          simpa using hdiff.hasFDerivAt
        have hval : (fderiv ℝ L x) g = ‖g‖ ^ 2 := by
          rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
        simpa only [Function.comp_def, hval] using hAt.comp_hasDerivAt (0 : ℝ) hstep
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hhalf_pos : 0 < ‖g‖ ^ 2 / 2 := half_pos hg_pos
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < L (x + t • g) := by
        have hslope := hderiv.tendsto_slope_zero_right
        have hev := hslope.eventually (lt_mem_nhds (half_lt_self hg_pos))
        filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
        rw [Set.mem_Ioi] at ht0
        have ht' : ‖g‖ ^ 2 / 2 < t⁻¹ * (L (x + t • g) - L x) := by
          simpa [zero_add, smul_eq_mul] using ht
        rw [hzero, sub_zero] at ht'
        have hmul : 0 < t * (t⁻¹ * L (x + t • g)) := mul_pos ht0 (lt_trans hhalf_pos ht')
        rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
      have hΩ_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • g ∈ Ω := by
        have hcont : Continuous fun t : ℝ ↦ x + t • g := by fun_prop
        have hnhds : ∀ᶠ t : ℝ in 𝓝 0, x + t • g ∈ Ω :=
          hcont.tendsto' 0 x (by simp) (hΩ.mem_nhds hxΩ)
        exact hnhds.filter_mono nhdsWithin_le_nhds
      have hball_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, dist x (x + t • g) < ε := by
        have hcont : Continuous fun t : ℝ ↦ dist x (x + t • g) := by fun_prop
        have hnhds : ∀ᶠ t : ℝ in 𝓝 0, dist x (x + t • g) < ε :=
          hcont.tendsto' 0 0 (by simp) (Iio_mem_nhds hε)
        exact hnhds.filter_mono nhdsWithin_le_nhds
      have hall := (hpos_ev.and hΩ_ev).and hball_ev
      obtain ⟨t, ⟨ht_pos, htΩ⟩, ht_dist⟩ := hall.exists
      exact ⟨x + t • g, ⟨htΩ, ht_pos⟩, ht_dist⟩

/-! ### Diffeomorphisms and the Push-Forward Transform -/

/-- A map $\Psi : E \to F$ is a $C^1$-diffeomorphism from $U$ onto $V$ if $\Psi$ maps $U$
bijectively onto $V$, $\Psi \in C^1(U)$, and its inverse on $U$ satisfies $\Psi^{-1} \in C^1(V)$. -/
def IsC1DiffeomorphOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : E → F) (U : Set E) (V : Set F) : Prop :=
  Set.BijOn Ψ U V ∧ ContDiffOn ℝ 1 Ψ U ∧ ContDiffOn ℝ 1 (Function.invFunOn Ψ U) V

theorem isC1DiffeomorphOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : E → F) (U : Set E) (V : Set F) :
    IsC1DiffeomorphOn Ψ U V =
      (Set.BijOn Ψ U V ∧ ContDiffOn ℝ 1 Ψ U ∧ ContDiffOn ℝ 1 (Function.invFunOn Ψ U) V) := by
  rfl

@[simp, grind =]
theorem isC1DiffeomorphOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : E → F} {U : Set E} {V : Set F} :
    IsC1DiffeomorphOn Ψ U V ↔
      Set.BijOn Ψ U V ∧ ContDiffOn ℝ 1 Ψ U ∧ ContDiffOn ℝ 1 (Function.invFunOn Ψ U) V := by
  rfl

/-- An orientation-preserving $C^1$-diffeomorphism on subsets of $\mathbb{R}^d$ additionally has
strictly positive Jacobian determinant on `U`. -/
def IsOrientationPreservingC1DiffeomorphOn {d : ℕ} (Ψ : Euc d → Euc d)
    (U V : Set (Euc d)) : Prop :=
  IsC1DiffeomorphOn Ψ U V ∧
    ∀ x ∈ U, 0 < LinearMap.det (fderivWithin ℝ Ψ U x).toLinearMap

theorem isOrientationPreservingC1DiffeomorphOn_def {d : ℕ} (Ψ : Euc d → Euc d)
    (U V : Set (Euc d)) :
    IsOrientationPreservingC1DiffeomorphOn Ψ U V =
      (IsC1DiffeomorphOn Ψ U V ∧
        ∀ x ∈ U, 0 < LinearMap.det (fderivWithin ℝ Ψ U x).toLinearMap) := by
  rfl

@[simp, grind =]
theorem isOrientationPreservingC1DiffeomorphOn_iff {d : ℕ} {Ψ : Euc d → Euc d}
    {U V : Set (Euc d)} :
    IsOrientationPreservingC1DiffeomorphOn Ψ U V ↔
      IsC1DiffeomorphOn Ψ U V ∧
        ∀ x ∈ U, 0 < LinearMap.det (fderivWithin ℝ Ψ U x).toLinearMap := by
  rfl

/-- The identity map is a $C^1$-diffeomorphism from any set onto itself. -/
theorem isC1DiffeomorphOn_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) :
    IsC1DiffeomorphOn id U U := by
  refine ⟨Set.bijOn_id U, contDiffOn_id, ?_⟩
  refine contDiffOn_id.congr fun x hx ↦ ?_
  exact (Set.bijOn_id U).invOn_invFunOn.1 hx

/-- Symmetry of $C^1$-diffeomorphisms via `Function.invFunOn`. -/
theorem IsC1DiffeomorphOn.symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F} {U : Set E} {V : Set F}
    (h : IsC1DiffeomorphOn Ψ U V) :
    IsC1DiffeomorphOn (Function.invFunOn Ψ U) V U := by
  rcases h with ⟨hbij, hΨ, hinv⟩
  have hleft : Set.LeftInvOn (Function.invFunOn Ψ U) Ψ U := hbij.invOn_invFunOn.1
  have hright : Set.RightInvOn (Function.invFunOn Ψ U) Ψ V := hbij.invOn_invFunOn.2
  have hmaps : Set.MapsTo (Function.invFunOn Ψ U) V U := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    simpa [hleft hx] using hx
  have hbij_symm : Set.BijOn (Function.invFunOn Ψ U) V U := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := hright hy₁
      have h2 := hright hy₂
      simpa [h1, h2] using congrArg Ψ heq
    · intro x hx
      exact ⟨Ψ x, hbij.mapsTo hx, hleft hx⟩
  refine ⟨hbij_symm, hinv, ?_⟩
  refine hΨ.congr fun x hx ↦ ?_
  have hright_symm : Set.RightInvOn (Function.invFunOn (Function.invFunOn Ψ U) V)
      (Function.invFunOn Ψ U) U := hbij_symm.invOn_invFunOn.2
  have hmemV : Function.invFunOn (Function.invFunOn Ψ U) V x ∈ V := by
    obtain ⟨y, hy, rfl⟩ := hbij_symm.surjOn hx
    simpa [hbij_symm.invOn_invFunOn.1 hy] using hy
  have happ : Function.invFunOn Ψ U (Function.invFunOn (Function.invFunOn Ψ U) V x) = x :=
    hright_symm hx
  exact (hright hmemV).symm.trans (congrArg Ψ happ)

/-- **Definition 2 (Push-Forward Transform)**: given a deformation map
$\Psi$ from the reference domain to the target shape domain and a scalar field $f_S$, the
Push-Forward Transform $f_{S^*}$ evaluates $f_S \circ \Psi$. -/
def pushForwardTransform {X Y α : Type*} (Ψ : X → Y) (f : Y → α) : X → α :=
  fun x ↦ f (Ψ x)

theorem pushForwardTransform_def {X Y α : Type*} (Ψ : X → Y) (f : Y → α) :
    pushForwardTransform Ψ f = fun x ↦ f (Ψ x) := by rfl

@[simp, grind =]
theorem pushForwardTransform_apply {X Y α : Type*} (Ψ : X → Y) (f : Y → α) (x : X) :
    pushForwardTransform Ψ f x = f (Ψ x) := by rfl

@[simp]
theorem pushForwardTransform_id {X α : Type*} (f : X → α) :
    pushForwardTransform id f = f := by rfl

@[simp]
theorem pushForwardTransform_comp {X Y Z α : Type*} (Ψ₁ : X → Y) (Ψ₂ : Y → Z) (f : Z → α) :
    pushForwardTransform (Ψ₂ ∘ Ψ₁) f =
      pushForwardTransform Ψ₁ (pushForwardTransform Ψ₂ f) := by rfl

@[simp]
theorem pushForwardTransform_add {X Y : Type*} (Ψ : X → Y) (f g : Y → ℝ) :
    pushForwardTransform Ψ (f + g) = pushForwardTransform Ψ f + pushForwardTransform Ψ g := by rfl

@[simp]
theorem pushForwardTransform_smul {X Y : Type*} (Ψ : X → Y) (c : ℝ) (f : Y → ℝ) :
    pushForwardTransform Ψ (c • f) = c • pushForwardTransform Ψ f := by rfl

/-- The Push-Forward Transform preserves $C^k$ regularity across diffeomorphic shape domains. -/
theorem contDiffOn_pushForwardTransform {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {Ψ : E → F} {f : F → ℝ} {Sr : Set E} {S : Set F}
    (hf : ContDiffOn ℝ n f S) (hΨ : ContDiffOn ℝ n Ψ Sr) (hmaps : Set.MapsTo Ψ Sr S) :
    ContDiffOn ℝ n (pushForwardTransform Ψ f) Sr :=
  hf.comp hΨ hmaps

/-- Recovery of the original scalar field on $S$ via the inverse deformation map. -/
theorem pushForwardTransform_invFunOn_eqOn {X Y α : Type*} [Nonempty X] {Ψ : X → Y}
    {Sr : Set X} {S : Set Y} (hbij : Set.BijOn Ψ Sr S) (f : Y → α) :
    Set.EqOn (pushForwardTransform (Function.invFunOn Ψ Sr) (pushForwardTransform Ψ f)) f S :=
  fun _ hy ↦ congrArg f (hbij.invOn_invFunOn.2 hy)

/-! ### Boundary deformation map and Hausdorff closest-point functional -/

/-- Closest-point squared-$L^2$ Hausdorff-measure objective functional on the reference boundary
$\partial S_r$:
$\int_{\partial S_r} \|\psi_S(x) - x_S(x)\|_2^2 \, \mathrm{d}\mathcal{H}^{d-1}(x)$. -/
noncomputable def boundaryDeformationLoss {d : ℕ} (bdySr bdyS : Set (Euc d))
    (ψ : Euc d → Euc d) : ℝ :=
  ∫ x in bdySr, ‖ψ x - Metric.nearestPointProj bdyS x‖ ^ 2
    ∂MeasureTheory.Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)

theorem boundaryDeformationLoss_def {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) :
    boundaryDeformationLoss bdySr bdyS ψ =
      ∫ x in bdySr, ‖ψ x - Metric.nearestPointProj bdyS x‖ ^ 2
        ∂MeasureTheory.Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) := by rfl

/-- Admissible $C^1$ boundary maps from $\partial S_r$ into $\partial S$. -/
def IsC1BoundaryMap {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) : Prop :=
  ContDiffOn ℝ 1 ψ bdySr ∧ Set.MapsTo ψ bdySr bdyS

theorem isC1BoundaryMap_def {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) :
    IsC1BoundaryMap bdySr bdyS ψ = (ContDiffOn ℝ 1 ψ bdySr ∧ Set.MapsTo ψ bdySr bdyS) := by rfl

@[simp, grind =]
theorem isC1BoundaryMap_iff {d : ℕ} {bdySr bdyS : Set (Euc d)} {ψ : Euc d → Euc d} :
    IsC1BoundaryMap bdySr bdyS ψ ↔ ContDiffOn ℝ 1 ψ bdySr ∧ Set.MapsTo ψ bdySr bdyS := by rfl

/-- A boundary deformation map $\psi_S : \partial S_r \to \partial S$ is a $C^1$-diffeomorphism
between the reference and target boundaries (`Definition 3`). -/
def IsBoundaryDeformationMap {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) : Prop :=
  IsC1DiffeomorphOn ψ bdySr bdyS

theorem isBoundaryDeformationMap_def {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) :
    IsBoundaryDeformationMap bdySr bdyS ψ = IsC1DiffeomorphOn ψ bdySr bdyS := by rfl

@[simp, grind =]
theorem isBoundaryDeformationMap_iff {d : ℕ} {bdySr bdyS : Set (Euc d)} {ψ : Euc d → Euc d} :
    IsBoundaryDeformationMap bdySr bdyS ψ ↔ IsC1DiffeomorphOn ψ bdySr bdyS := by rfl

/-- Infimum of the closest-point Hausdorff objective over $C^1(\partial S_r, \partial S)$
(`Eq. (1)`). -/
noncomputable def boundaryDeformationInfLoss {d : ℕ} (bdySr bdyS : Set (Euc d)) : ℝ :=
  sInf (boundaryDeformationLoss bdySr bdyS '' {ψ | IsC1BoundaryMap bdySr bdyS ψ})

theorem boundaryDeformationInfLoss_def {d : ℕ} (bdySr bdyS : Set (Euc d)) :
    boundaryDeformationInfLoss bdySr bdyS =
      sInf (boundaryDeformationLoss bdySr bdyS '' {ψ | IsC1BoundaryMap bdySr bdyS ψ}) := by rfl

/-- Nonnegativity of `boundaryDeformationLoss`. -/
theorem boundaryDeformationLoss_nonneg {d : ℕ} (bdySr bdyS : Set (Euc d)) (ψ : Euc d → Euc d) :
    0 ≤ boundaryDeformationLoss bdySr bdyS ψ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- When the target boundary equals the reference boundary, the identity map achieves zero
boundary deformation loss and realizes the global infimum `0`. -/
theorem boundaryDeformationLoss_id_self {d : ℕ} (bdyS : Set (Euc d)) :
    boundaryDeformationLoss bdyS bdyS id = 0 ∧ boundaryDeformationInfLoss bdyS bdyS = 0 := by
  have hid_loss : boundaryDeformationLoss bdyS bdyS id = 0 := by
    rw [boundaryDeformationLoss_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [id_eq, Metric.nearestPointProj_of_mem hx, sub_self, norm_zero, sq, zero_mul]
  refine ⟨hid_loss, ?_⟩
  rw [boundaryDeformationInfLoss_def]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨id, ⟨contDiffOn_id, Set.mapsTo_id bdyS⟩, hid_loss⟩
    rintro _ ⟨ψ, _, rfl⟩
    exact boundaryDeformationLoss_nonneg bdyS bdyS ψ
  · exact le_csInf ⟨0, id, ⟨contDiffOn_id, Set.mapsTo_id bdyS⟩, hid_loss⟩
      fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ boundaryDeformationLoss_nonneg bdyS bdyS ψ

/-! ### Radial deformation map extension -/

/-- Radial boundary deformation map $\psi_S(u) = \nu(u)\,u$ scaling each unit direction
$u \in \partial B_r$ by radial profile $\nu(u)$. -/
def radialBoundaryMap {d : ℕ} (ν : Euc d → ℝ) (u : Euc d) : Euc d :=
  ν u • u

theorem radialBoundaryMap_def {d : ℕ} (ν : Euc d → ℝ) :
    radialBoundaryMap ν = fun u ↦ ν u • u := by rfl

@[simp, grind =]
theorem radialBoundaryMap_apply {d : ℕ} (ν : Euc d → ℝ) (u : Euc d) :
    radialBoundaryMap ν u = ν u • u := by rfl

/-- **Definition 4 (Radial Extension)**: Cartesian realization of
$\Psi_r(r, \theta) = r\,\nu(\theta)\,\omega(\theta)$ on $\mathbb{R}^d$, sending $0 \mapsto 0$ and
$x \neq 0$ to $\nu(x / \|x\|_2)\,x$. -/
noncomputable def radialExtension {d : ℕ} (ν : Euc d → ℝ) (x : Euc d) : Euc d :=
  if x = 0 then 0 else ν (‖x‖⁻¹ • x) • x

theorem radialExtension_def {d : ℕ} (ν : Euc d → ℝ) (x : Euc d) :
    radialExtension ν x = if x = 0 then 0 else ν (‖x‖⁻¹ • x) • x := by rfl

@[simp, grind =]
theorem radialExtension_zero {d : ℕ} (ν : Euc d → ℝ) :
    radialExtension ν (0 : Euc d) = 0 := by
  simp [radialExtension]

theorem radialExtension_of_ne_zero {d : ℕ} (ν : Euc d → ℝ) {x : Euc d} (hx : x ≠ 0) :
    radialExtension ν x = ν (‖x‖⁻¹ • x) • x := by
  simp [radialExtension, hx]

/-- Along any ray $x = r \cdot u$ with $r \ge 0$ and $\|u\|_2 = 1$, `radialExtension` equals
$(r\,\nu(u))\,u$. -/
@[simp, grind =]
theorem radialExtension_smul_unit {d : ℕ} (ν : Euc d → ℝ) {r : ℝ} (hr : 0 ≤ r) {u : Euc d}
    (hu : u ∈ refSphere d) :
    radialExtension ν (r • u) = (r * ν u) • u := by
  have hnorm : ‖u‖ = 1 := mem_refSphere_iff.mp hu
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hne : r • u ≠ 0 := smul_ne_zero hr_pos.ne' (by intro h0; simp [h0] at hnorm)
    rw [radialExtension_of_ne_zero ν hne, norm_smul, Real.norm_of_nonneg hr, hnorm, mul_one,
      inv_smul_smul₀ hr_pos.ne', smul_smul, mul_comm]

/-- On the unit sphere $\partial B_r$, `radialExtension ν` agrees with `radialBoundaryMap ν`. -/
@[simp]
theorem radialExtension_of_mem_refSphere {d : ℕ} (ν : Euc d → ℝ) {u : Euc d}
    (hu : u ∈ refSphere d) :
    radialExtension ν u = radialBoundaryMap ν u := by
  simpa using radialExtension_smul_unit ν zero_le_one hu

/-- 2D polar coordinate form $\Psi_r(r, \theta) = r\,\nu_{\mathrm{ang}}(\theta)\,(\cos\theta,
\sin\theta)$ on $[0, 1] \times \Theta_2$. -/
noncomputable def radialExtension2DPolar (νAng : ℝ → ℝ) (r θ : ℝ) : Euc 2 :=
  (r * νAng θ) • SphericalHarmonic.circleParam θ

theorem radialExtension2DPolar_def (νAng : ℝ → ℝ) (r θ : ℝ) :
    radialExtension2DPolar νAng r θ = (r * νAng θ) • SphericalHarmonic.circleParam θ := by rfl

theorem radialExtension_circleParam (ν : Euc 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    radialExtension ν (r • SphericalHarmonic.circleParam θ) =
      radialExtension2DPolar (fun t ↦ ν (SphericalHarmonic.circleParam t)) r θ :=
  radialExtension_smul_unit ν hr (SphericalHarmonic.circleParam_mem_sphere θ)

/-- 3D spherical coordinate form $\Psi_r(r, \theta, \varphi) =
r\,\nu_{\mathrm{ang}}(\theta, \varphi)\,\omega(\theta, \varphi)$ on $[0, 1] \times \Theta_3$. -/
noncomputable def radialExtension3DSpherical (νAng : ℝ × ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : Euc 3 :=
  SphericalHarmonic.polarPoint3D (r * νAng p) p.1 p.2

theorem radialExtension3DSpherical_def (νAng : ℝ × ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    radialExtension3DSpherical νAng r p =
      SphericalHarmonic.polarPoint3D (r * νAng p) p.1 p.2 := by rfl

@[simp]
theorem radialExtension_polarPoint3D (ν : Euc 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) :
    radialExtension ν (r • SphericalHarmonic.polarPoint3D 1 p.1 p.2) =
      radialExtension3DSpherical
        (fun q ↦ ν (SphericalHarmonic.polarPoint3D 1 q.1 q.2)) r p := by
  have hmem : SphericalHarmonic.polarPoint3D 1 p.1 p.2 ∈ refSphere 3 := by
    rw [refSphere_def, ← SphericalHarmonic.coe_colatSpherePoint]
    exact (SphericalHarmonic.colatSpherePoint p.1 p.2).2
  rw [radialExtension_smul_unit ν hr hmem, radialExtension3DSpherical_def,
    ← SphericalHarmonic.coe_colatSpherePoint,
    SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint]

/-! ### Harmonic deformation map extension -/

/-- Componentwise evaluation of the vector-valued Laplacian $\Delta \Psi(x) \in \mathbb{R}^d$
agrees with the scalar Laplacian of each coordinate component $\Psi_i$. -/
theorem laplacian_euclidean_apply {d : ℕ} {Ψ : Euc d → Euc d} {x : Euc d}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (i : Fin d) :
    (Δ Ψ x) i = Δ (fun y ↦ Ψ y i) x := by
  exact (hΨ.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm

/-- **Definition 5 (Harmonic Extension)**: $\Psi_h$ is a harmonic
extension of the boundary map $\psi_S : \partial B_r \to \partial S$ if $\Psi_h \in
C^2(B_r; \mathbb{R}^d) \cap C^0(\overline{B_r}; \mathbb{R}^d)$ satisfies $\Delta \Psi_h(x) = 0$
for all $x \in B_r$ and $\Psi_h(x) = \psi_S(x)$ for all $x \in \partial B_r$. -/
def IsHarmonicExtension {d : ℕ} (ψ Ψ : Euc d → Euc d) : Prop :=
  ContDiffOn ℝ 2 Ψ (refBall d) ∧ ContinuousOn Ψ (refClosedBall d) ∧
    (∀ x ∈ refBall d, Δ Ψ x = 0) ∧ Set.EqOn Ψ ψ (refSphere d)

theorem isHarmonicExtension_def {d : ℕ} (ψ Ψ : Euc d → Euc d) :
    IsHarmonicExtension ψ Ψ =
      (ContDiffOn ℝ 2 Ψ (refBall d) ∧ ContinuousOn Ψ (refClosedBall d) ∧
        (∀ x ∈ refBall d, Δ Ψ x = 0) ∧ Set.EqOn Ψ ψ (refSphere d)) := by rfl

@[simp, grind =]
theorem isHarmonicExtension_iff {d : ℕ} {ψ Ψ : Euc d → Euc d} :
    IsHarmonicExtension ψ Ψ ↔
      ContDiffOn ℝ 2 Ψ (refBall d) ∧ ContinuousOn Ψ (refClosedBall d) ∧
        (∀ x ∈ refBall d, Δ Ψ x = 0) ∧ Set.EqOn Ψ ψ (refSphere d) := by rfl

/-- Equivalence of `IsHarmonicExtension` with `InnerProductSpace.HarmonicOnNhd` on $B_r$ and
componentwise vanishing Laplacian $\Delta \Psi_i = 0$. -/
theorem IsHarmonicExtension.harmonicOnNhd {d : ℕ} {ψ Ψ : Euc d → Euc d}
    (h : IsHarmonicExtension ψ Ψ) :
    HarmonicOnNhd Ψ (refBall d) := by
  intro x hx
  have hopen : IsOpen (refBall d) := isOpen_ball
  refine ⟨h.1.contDiffAt (hopen.mem_nhds hx), ?_⟩
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact h.2.2.1 y hy

theorem IsHarmonicExtension.coord_laplacian_eq_zero {d : ℕ} {ψ Ψ : Euc d → Euc d}
    (h : IsHarmonicExtension ψ Ψ) {x : Euc d} (hx : x ∈ refBall d) (i : Fin d) :
    Δ (fun y ↦ Ψ y i) x = 0 := by
  have hC2 : ContDiffAt ℝ 2 Ψ x := h.1.contDiffAt (isOpen_ball.mem_nhds hx)
  rw [← laplacian_euclidean_apply hC2 i, h.2.2.1 x hx, PiLp.zero_apply]

private lemma harmonic_nonpos_on_refClosedBall {d : ℕ} (hd : 1 ≤ d) {u : Euc d → ℝ}
    (hC2 : ContDiffOn ℝ 2 u (refBall d)) (hcont : ContinuousOn u (refClosedBall d))
    (hΔ : ∀ x ∈ refBall d, Δ u x = 0) (hbdy : ∀ x ∈ refSphere d, u x ≤ 0) :
    ∀ x ∈ refClosedBall d, u x ≤ 0 := by
  intro x hx
  by_contra hpos
  push Not at hpos
  set ε : ℝ := u x / 2
  have hε : 0 < ε := half_pos hpos
  let q : Euc d → ℝ := fun y ↦ ε * ‖y‖ ^ 2
  let w : Euc d → ℝ := fun y ↦ u y + q y
  have hw_cont : ContinuousOn w (refClosedBall d) :=
    hcont.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    (isCompact_closedBall (0 : Euc d) 1).exists_isMaxOn ⟨x, hx⟩ hw_cont
  have hx₀_ge : ε < w x₀ := by
    have hle : w x ≤ w x₀ := hx₀_max hx
    have hwx : u x ≤ w x := le_add_of_nonneg_right (by dsimp [q]; positivity)
    have hux : 2 * ε = u x := by ring
    linarith
  have hx₀_ball : x₀ ∈ refBall d := by
    rcases eq_or_lt_of_le (mem_refClosedBall_iff.mp hx₀_mem) with hnorm | hlt
    · exfalso
      have hsph : x₀ ∈ refSphere d := mem_refSphere_iff.mpr hnorm
      have hux₀ : u x₀ ≤ 0 := hbdy x₀ hsph
      have hwx₀ : w x₀ = u x₀ + ε := by
        dsimp [w, q]
        rw [hnorm, one_pow, mul_one]
      linarith
    · exact mem_refBall_iff.mpr hlt
  have hloc_max : IsLocalMax w x₀ :=
    hx₀_max.isLocalMax (closedBall_mem_nhds_of_mem hx₀_ball)
  have hu_c2 : ContDiffAt ℝ 2 u x₀ := hC2.contDiffAt (isOpen_ball.mem_nhds hx₀_ball)
  have hnorm_c2 : ContDiff ℝ 2 (fun y : Euc d ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).of_le le_top
  have hq_c2 : ContDiffAt ℝ 2 q x₀ := (contDiffAt_const (c := ε)).mul hnorm_c2.contDiffAt
  have hw_c2 : ContDiffAt ℝ 2 w x₀ := hu_c2.add hq_c2
  have hΔw_pos : 0 < Δ w x₀ := by
    have hadd : Δ (u + q) x₀ = Δ u x₀ + Δ q x₀ := hu_c2.laplacian_add hq_c2
    have hsmul : Δ q x₀ = ε * Δ (fun y : Euc d ↦ ‖y‖ ^ 2) x₀ :=
      InnerProductSpace.laplacian_smul ε hnorm_c2.contDiffAt
    change Δ (u + q) x₀ > 0
    rw [hadd, hΔ x₀ hx₀_ball, zero_add, hsmul, TauCeti.laplacian_norm_sq, finrank_euclideanSpace,
      Fintype.card_fin]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hΔw_le : Δ w x₀ ≤ 0 := TauCeti.laplacian_nonpos_of_isLocalMax hw_c2 hloc_max
  linarith

/-- **Uniqueness of the harmonic extension**: for $d \ge 1$, any two
harmonic extensions of the same boundary deformation map $\psi_S$ coincide everywhere on
$\overline{B_r}$. -/
theorem eqOn_refClosedBall_of_isHarmonicExtension {d : ℕ} (hd : 1 ≤ d)
    {ψ Ψ₁ Ψ₂ : Euc d → Euc d} (h₁ : IsHarmonicExtension ψ Ψ₁)
    (h₂ : IsHarmonicExtension ψ Ψ₂) :
    Set.EqOn Ψ₁ Ψ₂ (refClosedBall d) := by
  intro x hx
  ext i
  have hsub_le (A B : Euc d → Euc d) (hA : IsHarmonicExtension ψ A)
      (hB : IsHarmonicExtension ψ B) : (A x - B x) i ≤ 0 := by
    let u : Euc d → ℝ := fun y ↦ A y i - B y i
    have hAi_c2 : ContDiffOn ℝ 2 (fun z ↦ A z i) (refBall d) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hA.1
    have hBi_c2 : ContDiffOn ℝ 2 (fun z ↦ B z i) (refBall d) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hB.1
    have hu_c2 : ContDiffOn ℝ 2 u (refBall d) := hAi_c2.sub hBi_c2
    have hu_cont : ContinuousOn u (refClosedBall d) := by
      refine ContinuousOn.sub ?_ ?_
      · simpa [Function.comp_def] using
          (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp_continuousOn hA.2.1
      · simpa [Function.comp_def] using
          (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous.comp_continuousOn hB.2.1
    have hu_Δ : ∀ y ∈ refBall d, Δ u y = 0 := fun y hy ↦ by
      have hAi : ContDiffAt ℝ 2 (fun z ↦ A z i) y := hAi_c2.contDiffAt (isOpen_ball.mem_nhds hy)
      have hBi : ContDiffAt ℝ 2 (fun z ↦ B z i) y := hBi_c2.contDiffAt (isOpen_ball.mem_nhds hy)
      change Δ ((fun z ↦ A z i) - (fun z ↦ B z i)) y = 0
      rw [hAi.laplacian_sub hBi, hA.coord_laplacian_eq_zero hy i,
        hB.coord_laplacian_eq_zero hy i, sub_zero]
    have hu_bdy : ∀ y ∈ refSphere d, u y ≤ 0 := fun y hy ↦ by
      have hAy : A y = ψ y := hA.2.2.2 hy
      have hBy : B y = ψ y := hB.2.2.2 hy
      simp [u, hAy, hBy]
    exact harmonic_nonpos_on_refClosedBall hd hu_c2 hu_cont hu_Δ hu_bdy x hx
  have h12 := hsub_le Ψ₁ Ψ₂ h₁ h₂
  have h21 := hsub_le Ψ₂ Ψ₁ h₂ h₁
  simp only [PiLp.sub_apply] at h12 h21
  linarith

end Papers.arxiv_2608_02306
