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

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Papers.arxiv_2608_02306.Defs
public import Papers.arxiv_2608_02306.FiniteDimensional
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Signed Distance Functions, Viscous Eikonal Variational Problem, and Medial-Axis Singularities

Formalizes Section 4, Section 4.1, and Appendix C of Rouatbi, Suarez Cardona, and Sbalzarini,
*The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes*
(`arXiv:2608.02306v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_02306.shapeSign`, `signedDistance`, `signedDistance_zero_levelSet`,
  `signedDistance_pos_superlevelSet`, `signedDistance_neg_sublevelSet`.
* `Papers.arxiv_2608_02306.IsViscousEikonalSolution`, `H2Space`, `h2WeakGradient`,
  `h2WeakLaplacian`, `variationalViscousEikonalLossENNReal`, `coleHopfSlabProfile`,
  `isViscousEikonalSolution_coleHopfSlabProfile`.
* `Papers.arxiv_2608_02306.polySDFLoss`, `IsPolynomialSDF`, `fdPushForwardSDF`,
  `contDiff_fdPushForwardSDF_of_vecPolySpace` (`\label{def:polySDF}`, Def. 15).
* `Papers.arxiv_2608_02306.shapeMedialAxis`, `medialRayPoint`, `norm_medialRayPoint_sub_lt`,
  `gradient_signedDistance_medialRayPoint`,
  `not_differentiableAt_signedDistance_of_mem_shapeMedialAxis`,
  `zero_mem_shapeMedialAxis_rectShape2D` (Def. 16).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02306

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ENNReal Laplacian

/-! ### Definition 12: Signed-Distance Function (`\label{def:SDF}`, `main.tex:481-491`) -/

/-- Inside-outside sign indicator $\sigma_S(x) \in \{+1, -1\}$ ($+1$ on $S$, $-1$ on $S^c$). -/
noncomputable def shapeSign {d : ℕ} (S : Set (Euc d)) (x : Euc d) : ℝ :=
  by classical exact if x ∈ S then 1 else -1
theorem shapeSign_def {d : ℕ} (S : Set (Euc d)) (x : Euc d) :
    shapeSign S x = by classical exact if x ∈ S then 1 else -1 := by rfl
@[simp, grind =] theorem shapeSign_of_mem {d : ℕ} {S : Set (Euc d)} {x : Euc d} (hx : x ∈ S) :
    shapeSign S x = 1 := by classical simp [shapeSign, hx]
@[simp, grind =] theorem shapeSign_of_notMem {d : ℕ} {S : Set (Euc d)} {x : Euc d} (hx : x ∉ S) :
    shapeSign S x = -1 := by classical simp [shapeSign, hx]
@[simp] theorem abs_shapeSign {d : ℕ} (S : Set (Euc d)) (x : Euc d) : |shapeSign S x| = 1 := by
  classical by_cases hx : x ∈ S <;> simp [shapeSign, hx]
theorem shapeSign_ne_zero {d : ℕ} (S : Set (Euc d)) (x : Euc d) : shapeSign S x ≠ 0 := by
  classical by_cases hx : x ∈ S <;> simp [shapeSign, hx]

/-- Signed distance function $\phi_S(x) = \sigma_S(x)\,\mathrm{dist}(x, \partial S)$. -/
noncomputable def signedDistance {d : ℕ} (S bdyS : Set (Euc d)) (x : Euc d) : ℝ :=
  shapeSign S x * Metric.infDist x bdyS
theorem signedDistance_def {d : ℕ} (S bdyS : Set (Euc d)) (x : Euc d) :
    signedDistance S bdyS x = shapeSign S x * Metric.infDist x bdyS := by rfl
@[simp] theorem signedDistance_of_mem {d : ℕ} {S : Set (Euc d)} (bdyS : Set (Euc d)) {x : Euc d}
    (hx : x ∈ S) : signedDistance S bdyS x = Metric.infDist x bdyS := by simp [signedDistance, hx]
@[simp] theorem signedDistance_of_notMem {d : ℕ} {S : Set (Euc d)} (bdyS : Set (Euc d)) {x : Euc d}
    (hx : x ∉ S) : signedDistance S bdyS x = -Metric.infDist x bdyS := by simp [signedDistance, hx]
@[simp] theorem abs_signedDistance {d : ℕ} (S bdyS : Set (Euc d)) (x : Euc d) :
    |signedDistance S bdyS x| = Metric.infDist x bdyS := by
  rw [signedDistance_def, abs_mul, abs_shapeSign, one_mul, abs_of_nonneg Metric.infDist_nonneg]

/-- Closest-point attainment $\phi_S(x) = \sigma_S(x)\,\min_{y \in \partial S} \|x - y\|_2$. -/
theorem exists_mem_bdy_dist_eq_abs_signedDistance {d : ℕ} (S : Set (Euc d)) {bdyS : Set (Euc d)}
    (hbdy_comp : IsCompact bdyS) (hbdy_ne : bdyS.Nonempty) (x : Euc d) :
    ∃ y ∈ bdyS, ‖x - y‖ = Metric.infDist x bdyS ∧ (∀ z ∈ bdyS, ‖x - y‖ ≤ ‖x - z‖) ∧
      signedDistance S bdyS x = shapeSign S x * ‖x - y‖ := by
  obtain ⟨y, hy, h⟩ := hbdy_comp.exists_infDist_eq_dist hbdy_ne x; rw [dist_eq_norm] at h
  exact ⟨y, hy, h.symm, fun z hz ↦ by
    rw [← h, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz,
    by rw [signedDistance_def, h]⟩
/-- Zero level-set characterization $\{x \in \Omega : \phi_S(x) = 0\} = \partial S$. -/
theorem signedDistance_zero_levelSet {d : ℕ} {Ω S bdyS : Set (Euc d)}
    (hbdy_closed : IsClosed bdyS) (hbdy_ne : bdyS.Nonempty) (hbdyΩ : bdyS ⊆ Ω) :
    {x ∈ Ω | signedDistance S bdyS x = 0} = bdyS := by
  ext x; simp only [Set.mem_sep_iff, signedDistance_def, mul_eq_zero, shapeSign_ne_zero, false_or]
  exact ⟨fun ⟨_, hzero⟩ ↦ by_contra fun hx ↦
    ((hbdy_closed.notMem_iff_infDist_pos hbdy_ne).mp hx).ne' hzero,
    fun hx ↦ ⟨hbdyΩ hx, Metric.infDist_zero_of_mem hx⟩⟩
/-- Positive superlevel-set characterization $\{x \in \Omega : \phi_S(x) > 0\} = S$. -/
theorem signedDistance_pos_superlevelSet {d : ℕ} {Ω S bdyS : Set (Euc d)}
    (hbdy_closed : IsClosed bdyS) (hbdy_ne : bdyS.Nonempty) (hSΩ : S ⊆ Ω)
    (hdisj : Disjoint S bdyS) : {x ∈ Ω | 0 < signedDistance S bdyS x} = S := by
  ext x; simp only [Set.mem_sep_iff]; refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hxS ↦ ⟨hSΩ hxS, ?_⟩⟩
  · by_contra hxS; rw [signedDistance_of_notMem bdyS hxS] at hpos
    linarith [Metric.infDist_nonneg (s := bdyS) (x := x)]
  · rw [signedDistance_of_mem bdyS hxS]
    exact (hbdy_closed.notMem_iff_infDist_pos hbdy_ne).mp (Set.disjoint_left.mp hdisj hxS)
/-- Sublevel-set $\{x \in \Omega : \phi_S(x) < 0\} = \Omega \setminus (S \cup \partial S)$. -/
theorem signedDistance_neg_sublevelSet {d : ℕ} (Ω S : Set (Euc d)) {bdyS : Set (Euc d)}
    (hbdy_closed : IsClosed bdyS) (hbdy_ne : bdyS.Nonempty) :
    {x ∈ Ω | signedDistance S bdyS x < 0} = Ω \ (S ∪ bdyS) := by
  ext x; simp only [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_union, not_or]; constructor
  · rintro ⟨hxΩ, hneg⟩
    have hxS : x ∉ S := fun hx ↦ by
      linarith [signedDistance_of_mem bdyS hx ▸ hneg, Metric.infDist_nonneg (s := bdyS) (x := x)]
    rw [signedDistance_of_notMem bdyS hxS] at hneg
    exact ⟨hxΩ, hxS, (hbdy_closed.notMem_iff_infDist_pos hbdy_ne).mpr (by linarith)⟩
  · rintro ⟨hxΩ, hxS, hxbdy⟩; rw [signedDistance_of_notMem bdyS hxS]
    exact ⟨hxΩ, by linarith [(hbdy_closed.notMem_iff_infDist_pos hbdy_ne).mp hxbdy]⟩
/-- Identification of `shapeInterior` and `shapeExterior` for `signedDistance` (`main.tex:490`). -/
theorem shapeInterior_and_exterior_signedDistance {d : ℕ} {Ω S bdyS : Set (Euc d)}
    (hbdy_closed : IsClosed bdyS) (hbdy_ne : bdyS.Nonempty) (hSΩ : S ⊆ Ω)
    (hdisj : Disjoint S bdyS) : shapeInterior Ω (signedDistance S bdyS) = S ∧
      shapeExterior Ω (signedDistance S bdyS) = Ω \ (S ∪ bdyS) := by
  rw [shapeInterior_def, shapeExterior_def]; exact
    ⟨signedDistance_pos_superlevelSet hbdy_closed hbdy_ne hSΩ hdisj,
      signedDistance_neg_sublevelSet Ω S hbdy_closed hbdy_ne⟩
/-- On the shape interior $S$, $\phi_S$ is $1$-Lipschitz continuous. -/
theorem lipschitzOnWith_one_signedDistance_interior {d : ℕ} (S bdyS : Set (Euc d)) :
    LipschitzOnWith 1 (signedDistance S bdyS) S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [signedDistance_of_mem bdyS hx, signedDistance_of_mem bdyS hy, one_mul] using
      (Metric.lipschitz_infDist_pt bdyS).dist_le_mul x y
/-- On the complement $S^c$, $\phi_S$ is $1$-Lipschitz continuous. -/
theorem lipschitzOnWith_one_signedDistance_compl {d : ℕ} (S bdyS : Set (Euc d)) :
    LipschitzOnWith 1 (signedDistance S bdyS) Sᶜ :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [signedDistance_of_notMem bdyS hx, signedDistance_of_notMem bdyS hy, dist_neg_neg,
      one_mul] using (Metric.lipschitz_infDist_pt bdyS).dist_le_mul x y

/-! ### Definition 13: Viscous Eikonal Equation & Variational Problem -/

/-- Classical $C^2(\Omega)$ viscous Eikonal solution ($|\nabla \phi|^2 - \mu \Delta \phi = 1$). -/
def IsViscousEikonalSolution {d : ℕ} (Ω bdyS : Set (Euc d)) (μ : ℝ) (φ : Euc d → ℝ) : Prop :=
  0 < μ ∧ ContDiffOn ℝ 2 φ Ω ∧ (∀ x ∈ Ω, ‖gradient φ x‖ ^ 2 - μ * Δ φ x = 1) ∧ ∀ x ∈ bdyS, φ x = 0
theorem isViscousEikonalSolution_def {d : ℕ} (Ω bdyS : Set (Euc d)) (μ : ℝ) (φ : Euc d → ℝ) :
    IsViscousEikonalSolution Ω bdyS μ φ = (0 < μ ∧ ContDiffOn ℝ 2 φ Ω ∧
      (∀ x ∈ Ω, ‖gradient φ x‖ ^ 2 - μ * Δ φ x = 1) ∧ ∀ x ∈ bdyS, φ x = 0) := by rfl
@[simp, grind =] theorem isViscousEikonalSolution_iff {d : ℕ} {Ω bdyS : Set (Euc d)} {μ : ℝ}
    {φ : Euc d → ℝ} : IsViscousEikonalSolution Ω bdyS μ φ ↔ 0 < μ ∧ ContDiffOn ℝ 2 φ Ω ∧
      (∀ x ∈ Ω, ‖gradient φ x‖ ^ 2 - μ * Δ φ x = 1) ∧ ∀ x ∈ bdyS, φ x = 0 := by rfl

/-- Canonical Hilbert–Sobolev space $H^2(\Omega) = W^{2,2}(\Omega)$. -/
abbrev H2Space {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d)) : Type :=
  TauCeti.Wkp (volume : Measure (Euc d)) Ω 2 2
/-- Weak gradient $\nabla u \in L^2(\Omega; \mathbb{R}^d)$ of $u \in H^2(\Omega)$. -/
noncomputable def h2WeakGradient {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω) :
    Lp (Euc d) 2 (volume.restrict (Ω : Set (Euc d))) :=
  TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)
theorem h2WeakGradient_def {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω) :
    h2WeakGradient u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) := by rfl
/-- Pointwise weak Laplacian $\Delta u(x) = \mathrm{tr}(D^2 u(x))$ of $u \in H^2(\Omega)$. -/
noncomputable def h2WeakLaplacian {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω)
    (x : Euc d) : ℝ :=
  LinearMap.trace ℝ (Euc d) (TauCeti.Wkp.iteratedGradient 1 u x : Euc d →ₗ[ℝ] Euc d)
theorem h2WeakLaplacian_def {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω) :
    h2WeakLaplacian u = fun x ↦
      LinearMap.trace ℝ (Euc d) (TauCeti.Wkp.iteratedGradient 1 u x : Euc d →ₗ[ℝ] Euc d) := by rfl
@[simp] theorem h2WeakLaplacian_apply {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω)
    (x : Euc d) : h2WeakLaplacian u x =
      LinearMap.trace ℝ (Euc d) (TauCeti.Wkp.iteratedGradient 1 u x : Euc d →ₗ[ℝ] Euc d) := by rfl
/-- Continuous representative $\phi$ on $\Omega$ of $u \in H^2(\Omega)$ for boundary trace. -/
def IsH2ContinuousRep {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d)) (u : H2Space Ω)
    (φ : Euc d → ℝ) : Prop :=
  ContinuousOn φ Ω ∧ (TauCeti.Wkp.value 2 u : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] φ
theorem isH2ContinuousRep_def {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d)) (u : H2Space Ω)
    (φ : Euc d → ℝ) : IsH2ContinuousRep Ω u φ = (ContinuousOn φ Ω ∧
      (TauCeti.Wkp.value 2 u : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] φ) := by rfl
@[simp, grind =] theorem isH2ContinuousRep_iff {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)}
    {u : H2Space Ω} {φ : Euc d → ℝ} : IsH2ContinuousRep Ω u φ ↔ ContinuousOn φ Ω ∧
      (TauCeti.Wkp.value 2 u : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] φ := by rfl

/-- Continuous representatives on $\Omega$ of $u \in H^2(\Omega)$ agree pointwise on $\Omega$. -/
theorem eqOn_of_isH2ContinuousRep {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)} {u : H2Space Ω}
    {φ₁ φ₂ : Euc d → ℝ} (h₁ : IsH2ContinuousRep Ω u φ₁) (h₂ : IsH2ContinuousRep Ω u φ₂) :
    Set.EqOn φ₁ φ₂ Ω := fun x hx ↦ by
  by_contra hne
  have hopen : IsOpen {y ∈ (Ω : Set (Euc d)) | φ₁ y - φ₂ y ≠ 0} :=
    (h₁.1.sub h₂.1).isOpen_inter_preimage Ω.isOpen isOpen_ne
  have hpos := hopen.measure_ne_zero (volume : Measure (Euc d)) ⟨x, hx, sub_ne_zero.mpr hne⟩
  have hres : (volume.restrict (Ω : Set (Euc d))) {y | φ₁ y ≠ φ₂ y} = 0 :=
    ae_iff.mp (h₁.2.symm.trans h₂.2)
  rw [Measure.restrict_apply' Ω.isOpen.measurableSet] at hres
  exact hpos (measure_mono_null (fun y hy ↦ Set.mem_inter (sub_ne_zero.mp hy.2) hy.1) hres)

/-- Uniqueness of the boundary trace $\phi|_{\partial S}$ on $\partial S \subseteq \Omega$. -/
theorem eqOn_bdy_of_isH2ContinuousRep {d : ℕ} {Ω : TopologicalSpace.Opens (Euc d)}
    {bdyS : Set (Euc d)} (hbdy : bdyS ⊆ Ω) {u : H2Space Ω} {φ₁ φ₂ : Euc d → ℝ}
    (h₁ : IsH2ContinuousRep Ω u φ₁) (h₂ : IsH2ContinuousRep Ω u φ₂) :
    Set.EqOn φ₁ φ₂ bdyS := (eqOn_of_isH2ContinuousRep h₁ h₂).mono hbdy

/-- Variational viscous Eikonal functional on $H^2(\Omega)$. -/
noncomputable def variationalViscousEikonalLossENNReal {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d))
    (bdyS : Set (Euc d)) (μ : ℝ) (u : H2Space Ω) (φ : Euc d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in (Ω : Set (Euc d)),
      ENNReal.ofReal ((‖h2WeakGradient u x‖ ^ 2 - μ * h2WeakLaplacian u x - 1) ^ 2)) +
    ∫⁻ x in bdyS, ENNReal.ofReal (φ x ^ 2) ∂Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
theorem variationalViscousEikonalLossENNReal_def {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d))
    (bdyS : Set (Euc d)) (μ : ℝ) (u : H2Space Ω) (φ : Euc d → ℝ) :
    variationalViscousEikonalLossENNReal Ω bdyS μ u φ = (∫⁻ x in (Ω : Set (Euc d)),
        ENNReal.ofReal ((‖h2WeakGradient u x‖ ^ 2 - μ * h2WeakLaplacian u x - 1) ^ 2)) +
      ∫⁻ x in bdyS, ENNReal.ofReal (φ x ^ 2) ∂Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) := by rfl
/-- Infimum over $H^2(\Omega)$ of `variationalViscousEikonalLossENNReal`. -/
noncomputable def variationalViscousEikonalInfENNReal {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d))
    (bdyS : Set (Euc d)) (μ : ℝ) : ℝ≥0∞ :=
  ⨅ (u : H2Space Ω) (φ : Euc d → ℝ) (_ : IsH2ContinuousRep Ω u φ),
    variationalViscousEikonalLossENNReal Ω bdyS μ u φ
theorem variationalViscousEikonalInfENNReal_def {d : ℕ} (Ω : TopologicalSpace.Opens (Euc d))
    (bdyS : Set (Euc d)) (μ : ℝ) : variationalViscousEikonalInfENNReal Ω bdyS μ =
      ⨅ (u : H2Space Ω) (φ : Euc d → ℝ) (_ : IsH2ContinuousRep Ω u φ),
        variationalViscousEikonalLossENNReal Ω bdyS μ u φ := by rfl
/-- Real-valued classical variational viscous Eikonal functional on $C^2(\Omega)$. -/
noncomputable def variationalViscousEikonalLoss {d : ℕ} (Ω bdyS : Set (Euc d)) (μ : ℝ)
    (φ : Euc d → ℝ) : ℝ :=
  (∫ x in Ω, (‖gradient φ x‖ ^ 2 - μ * Δ φ x - 1) ^ 2) +
    ∫ x in bdyS, φ x ^ 2 ∂Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
theorem variationalViscousEikonalLoss_def {d : ℕ} (Ω bdyS : Set (Euc d)) (μ : ℝ) (φ : Euc d → ℝ) :
    variationalViscousEikonalLoss Ω bdyS μ φ =
      (∫ x in Ω, (‖gradient φ x‖ ^ 2 - μ * Δ φ x - 1) ^ 2) +
        ∫ x in bdyS, φ x ^ 2 ∂Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ) := by rfl
theorem variationalViscousEikonalLoss_nonneg {d : ℕ} (Ω bdyS : Set (Euc d)) (μ : ℝ)
    (φ : Euc d → ℝ) : 0 ≤ variationalViscousEikonalLoss Ω bdyS μ φ :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Almost-everywhere agreement of weak and classical derivatives on $C^2(\Omega)$. -/
theorem h2WeakGradient_and_laplacian_ae_eq_of_contDiffOn {d : ℕ}
    {Ω : TopologicalSpace.Opens (Euc d)} (u : H2Space Ω) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hu : (TauCeti.Wkp.value 2 u : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set (Euc d))] φ) :
    ((h2WeakGradient u : Euc d → Euc d) =ᵐ[volume.restrict (Ω : Set (Euc d))] gradient φ) ∧
      (h2WeakLaplacian u =ᵐ[volume.restrict (Ω : Set (Euc d))] Δ φ) := by
  have hu1 : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) : Euc d → ℝ) =ᵐ[
      volume.restrict (Ω : Set (Euc d))] φ := by simpa only [TauCeti.Wkp.value_succ] using hu
  refine ⟨?_, ?_⟩
  · filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0
      (TauCeti.Wkp.lowerOrder 1 u) (hφ.of_le (by norm_num)) hu1] with x hx
    simpa [h2WeakGradient_def, TauCeti.iteratedGradientChain_zero] using hx
  · filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hφ hu] with x hx
    rw [h2WeakLaplacian_apply, hx, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one]

/-- Classical $C^2(\Omega)$ viscous Eikonal solutions in $H^2(\Omega)$ attain global infimum `0`. -/
theorem variationalViscousEikonalLossENNReal_eq_zero_of_solution {d : ℕ}
    {Ω : TopologicalSpace.Opens (Euc d)} {bdyS : Set (Euc d)} (hbdy_meas : MeasurableSet bdyS)
    {μ : ℝ} {u : H2Space Ω} {φ : Euc d → ℝ} (hsol : IsViscousEikonalSolution Ω bdyS μ φ)
    (hrep : IsH2ContinuousRep Ω u φ) :
    variationalViscousEikonalLossENNReal Ω bdyS μ u φ = 0 ∧
      variationalViscousEikonalInfENNReal Ω bdyS μ = 0 ∧
      variationalViscousEikonalLoss Ω bdyS μ φ = 0 := by
  rcases hsol with ⟨_, hC2, hpde, hbdy⟩
  obtain ⟨hgrad_ae, hlap_ae⟩ := h2WeakGradient_and_laplacian_ae_eq_of_contDiffOn u hC2 hrep.2
  have hloss_enn : variationalViscousEikonalLossENNReal Ω bdyS μ u φ = 0 := by
    rw [variationalViscousEikonalLossENNReal_def, setLIntegral_eq_zero hbdy_meas fun x hx ↦ by
      change ENNReal.ofReal (φ x ^ 2) = 0; rw [hbdy x hx, sq, mul_zero, ENNReal.ofReal_zero],
      add_zero]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hgrad_ae, hlap_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hg hl hxΩ
    change ENNReal.ofReal ((‖h2WeakGradient u x‖ ^ 2 - μ * h2WeakLaplacian u x - 1) ^ 2) = 0
    rw [hg, hl, hpde x hxΩ, sub_self, sq, mul_zero, ENNReal.ofReal_zero]
  refine ⟨hloss_enn, le_antisymm (by
    rw [variationalViscousEikonalInfENNReal_def]
    exact iInf_le_of_le u (iInf_le_of_le φ (iInf_le_of_le hrep hloss_enn.le))) zero_le, ?_⟩
  rw [variationalViscousEikonalLoss_def,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, sub_self, sq, mul_zero],
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbdy x hx, sq, mul_zero], add_zero]

private lemma norm_euclideanSingle_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))])

private lemma coord_grad_and_laplacian {d : ℕ} (i : Fin d) (x : Euc d) :
    gradient (fun y : Euc d ↦ y i) x = EuclideanSpace.single i (1 : ℝ) ∧
      Δ (fun y : Euc d ↦ y i) x = 0 := by
  let L : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hfd : fderiv ℝ (fun y : Euc d ↦ y i) = fun _ ↦ L := funext fun _ ↦ L.hasFDerivAt.fderiv
  refine ⟨(InnerProductSpace.toDual ℝ (Euc d)).injective (by
    ext v; rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, congrFun hfd x]
    change v i = ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]),
    by rw [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero]⟩

/-- Smooth Cole–Hopf viscous Eikonal profile $\mu \log \cosh(r_0/\mu) - \mu \log \cosh(x_i/\mu)$. -/
noncomputable def coleHopfSlabProfile {d : ℕ} (i : Fin d) (r₀ μ : ℝ) (x : Euc d) : ℝ :=
  μ * Real.log (Real.cosh (r₀ / μ)) - μ * Real.log (Real.cosh (x i / μ))
theorem coleHopfSlabProfile_def {d : ℕ} (i : Fin d) (r₀ μ : ℝ) (x : Euc d) :
    coleHopfSlabProfile i r₀ μ x =
      μ * Real.log (Real.cosh (r₀ / μ)) - μ * Real.log (Real.cosh (x i / μ)) := by rfl

private noncomputable def coleHopf1D (r₀ μ s : ℝ) : ℝ :=
  μ * Real.log (Real.cosh (r₀ / μ)) - μ * Real.log (Real.cosh (s / μ))
private lemma hasDerivAt_coleHopf1D (r₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (coleHopf1D r₀ μ) (-Real.tanh (t / μ)) t := by
  have hscale : HasDerivAt (fun s : ℝ ↦ s / μ) μ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const μ⁻¹
  have hlog : HasDerivAt (fun s : ℝ ↦ μ * Real.log (Real.cosh (s / μ))) (Real.tanh (t / μ)) t := by
    simpa only [Function.comp_def, show μ * (Real.tanh (t / μ) * μ⁻¹) = Real.tanh (t / μ) by
      field_simp [hμ.ne']] using ((Real.hasDerivAt_log_cosh (t / μ)).comp t hscale).const_mul μ
  have hsub := (hasDerivAt_const t (μ * Real.log (Real.cosh (r₀ / μ)))).sub hlog
  rwa [zero_sub] at hsub

/-- `coleHopfSlabProfile` solves the viscous Eikonal problem on $(-1, 1)^d$. -/
theorem isViscousEikonalSolution_coleHopfSlabProfile {d : ℕ} (i : Fin d) {r₀ μ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hμ : 0 < μ) :
    let Ω : TopologicalSpace.Opens (Euc d) := ⟨openHypercube d, isOpen_openHypercube d⟩
    let bdyS : Set (Euc d) := {x ∈ openHypercube d | |x i| = r₀}
    bdyS.Nonempty ∧ 0 < coleHopfSlabProfile i r₀ μ 0 ∧
      IsViscousEikonalSolution (openHypercube d) bdyS μ (coleHopfSlabProfile i r₀ μ) ∧
      ∃ u : H2Space Ω, IsH2ContinuousRep Ω u (coleHopfSlabProfile i r₀ μ) ∧
        variationalViscousEikonalLossENNReal Ω bdyS μ u (coleHopfSlabProfile i r₀ μ) = 0 := by
  intro Ω bdyS; let L : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hf_eq : coleHopfSlabProfile i r₀ μ = coleHopf1D r₀ μ ∘ L := rfl
  have hf'_deriv (t : ℝ) :
      deriv (deriv (coleHopf1D r₀ μ)) t = -(1 / Real.cosh (t / μ) ^ 2) * μ⁻¹ := by
    rw [show deriv (coleHopf1D r₀ μ) = fun s ↦ -Real.tanh (s / μ) from
      funext fun s ↦ (hasDerivAt_coleHopf1D r₀ hμ s).deriv]
    have hscale : HasDerivAt (fun s : ℝ ↦ s / μ) μ⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const μ⁻¹
    have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh (s / μ))
        (1 / Real.cosh (t / μ) ^ 2 * μ⁻¹) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (t / μ)).comp t hscale
    have hneg : HasDerivAt (fun s : ℝ ↦ -Real.tanh (s / μ))
        (-(1 / Real.cosh (t / μ) ^ 2 * μ⁻¹)) t := htanh.neg
    rw [hneg.deriv]; ring
  have hf_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (coleHopf1D r₀ μ) := contDiff_const.sub
    (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_id.div_const μ)).log
      fun _ ↦ (Real.cosh_pos _).ne'))
  have hφ_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (coleHopfSlabProfile i r₀ μ) :=
    hf_smooth.comp L.contDiff
  have hpde (x : Euc d) :
      ‖gradient (coleHopfSlabProfile i r₀ μ) x‖ ^ 2 - μ * Δ (coleHopfSlabProfile i r₀ μ) x = 1 := by
    have hgrad_x : gradient (coleHopfSlabProfile i r₀ μ) x =
        (-Real.tanh (x i / μ)) • EuclideanSpace.single i (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ (Euc d)).injective; ext v
      have hfd := (hasDerivAt_coleHopf1D r₀ hμ (L x)).comp_hasFDerivAt x L.hasFDerivAt
      simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hf_eq, hfd.fderiv,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, one_mul]; rfl
    obtain ⟨hL_grad, hL_lap⟩ := coord_grad_and_laplacian i x
    rw [hgrad_x, norm_smul, norm_euclideanSingle_one i, mul_one, Real.norm_eq_abs, sq_abs, neg_sq,
      hf_eq, ContDiffAt.laplacian_comp ((hf_smooth.of_le le_top).contDiffAt)
        ((L.contDiff.of_le le_top).contDiffAt),
      show gradient (L : Euc d → ℝ) x = EuclideanSpace.single i (1 : ℝ) from hL_grad,
      show Δ (L : Euc d → ℝ) x = 0 from hL_lap, mul_zero, add_zero, norm_euclideanSingle_one i,
      one_pow, mul_one, show L x = x i from rfl, hf'_deriv (x i), ← Real.one_sub_tanh_sq]
    field_simp [hμ.ne']; ring
  have hbdy_meas : MeasurableSet bdyS := (isOpen_openHypercube d).measurableSet.inter
    (isClosed_eq (continuous_abs.comp L.continuous) continuous_const).measurableSet
  have hbdy_ne : bdyS.Nonempty := ⟨r₀ • EuclideanSpace.single i (1 : ℝ),
    mem_openHypercube_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [hr₀.2]; linarith [hr₀.1]
      · simp [hji], by simp [abs_of_pos hr₀.1]⟩
  have hpos0 : 0 < coleHopfSlabProfile i r₀ μ 0 := by
    rw [coleHopfSlabProfile_def]; simp only [PiLp.zero_apply, zero_div, Real.cosh_zero,
      Real.log_one, mul_zero, sub_zero]
    exact mul_pos hμ (Real.log_pos ((Real.one_lt_cosh).mpr (div_ne_zero hr₀.1.ne' hμ.ne')))
  have hsol : IsViscousEikonalSolution (openHypercube d) bdyS μ (coleHopfSlabProfile i r₀ μ) :=
    ⟨hμ, (hφ_smooth.of_le le_top).contDiffOn, fun x _ ↦ hpde x, fun x hx ↦ by
      rw [coleHopfSlabProfile_def, ← Real.cosh_abs (x i / μ), abs_div, abs_of_pos hμ, hx.2,
        sub_self]⟩
  obtain ⟨hR, hsub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp
    (isBounded_openHypercube d)
  obtain ⟨u, hu_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (Euc d))) (Omega := Ω) (p := 2) 2 isOpen_univ
    ((hφ_smooth.of_le le_top).contDiffOn) (isCompact_closedBall (0 : Euc d) hR) hsub (subset_univ _)
  exact ⟨hbdy_ne, hpos0, hsol, u, ⟨hφ_smooth.continuous.continuousOn, hu_ae⟩,
    (variationalViscousEikonalLossENNReal_eq_zero_of_solution hbdy_meas hsol
      ⟨hφ_smooth.continuous.continuousOn, hu_ae⟩).1⟩

/-! ### Definitions 14 & 15: Polynomial SDF & Finite-Dimensional PF-SDF -/

/-- Discrete collocation and boundary-sample objective for $\phi_\xi \in \Pi_n(\Omega)$. -/
noncomputable def polySDFLoss {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ)
    (xBdy : Fin NS → Euc d) (φξ : Euc d → ℝ) : ℝ :=
  (∑ α : Fin d → Fin (n + 1), (‖polyDiffGrad g (fun β ↦ φξ (g.gridPt β)) α‖ ^ 2 - 1 -
      μ * polyDiffLaplacian g (fun β ↦ φξ (g.gridPt β)) α) ^ 2 * g.gridWeight α) +
    (1 / (NS : ℝ)) * ∑ i : Fin NS, φξ (xBdy i) ^ 2
theorem polySDFLoss_def {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ) (xBdy : Fin NS → Euc d)
    (φξ : Euc d → ℝ) : polySDFLoss g μ xBdy φξ =
      (∑ α : Fin d → Fin (n + 1), (‖polyDiffGrad g (fun β ↦ φξ (g.gridPt β)) α‖ ^ 2 - 1 -
          μ * polyDiffLaplacian g (fun β ↦ φξ (g.gridPt β)) α) ^ 2 * g.gridWeight α) +
        (1 / (NS : ℝ)) * ∑ i : Fin NS, φξ (xBdy i) ^ 2 := by rfl
theorem polySDFLoss_nonneg {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ)
    (xBdy : Fin NS → Euc d) (φξ : Euc d → ℝ) : 0 ≤ polySDFLoss g μ xBdy φξ :=
  add_nonneg (Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (g.gridWeight_pos α).le)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- Exact derivative evaluation of `polySDFLoss` on $\Pi_n$. -/
theorem polySDFLoss_eq_exact_derivs {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ)
    (xBdy : Fin NS → Euc d) {φξ : Euc d → ℝ} (hφ : φξ ∈ polySpace n d) :
    polySDFLoss g μ xBdy φξ = (∑ α : Fin d → Fin (n + 1),
        (‖gradient φξ (g.gridPt α)‖ ^ 2 - 1 - μ * Δ φξ (g.gridPt α)) ^ 2 * g.gridWeight α) +
      (1 / (NS : ℝ)) * ∑ i : Fin NS, φξ (xBdy i) ^ 2 := by
  rw [polySDFLoss_def]; congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [polyDiffGrad_eq_gradient g hφ α, polyDiffLaplacian_eq_laplacian g hφ α]
/-- Polynomial SDF surrogate $\phi_\xi \in \Pi_n$ solving the discrete viscous Eikonal problem for
$\mu > 0$ by minimizing `polySDFLoss` over $\Pi_n$. -/
def IsPolynomialSDF {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ) (xBdy : Fin NS → Euc d)
    (φξ : Euc d → ℝ) : Prop :=
  0 < μ ∧ φξ ∈ polySpace n d ∧
    ∀ ψ ∈ polySpace n d, polySDFLoss g μ xBdy φξ ≤ polySDFLoss g μ xBdy ψ
theorem isPolynomialSDF_def {n d NS : ℕ} (g : CollocationGrid n d) (μ : ℝ)
    (xBdy : Fin NS → Euc d) (φξ : Euc d → ℝ) : IsPolynomialSDF g μ xBdy φξ =
      (0 < μ ∧ φξ ∈ polySpace n d ∧
        ∀ ψ ∈ polySpace n d, polySDFLoss g μ xBdy φξ ≤ polySDFLoss g μ xBdy ψ) := by rfl
@[simp, grind =] theorem isPolynomialSDF_iff {n d NS : ℕ} {g : CollocationGrid n d} {μ : ℝ}
    {xBdy : Fin NS → Euc d} {φξ : Euc d → ℝ} : IsPolynomialSDF g μ xBdy φξ ↔ 0 < μ ∧
      φξ ∈ polySpace n d ∧ ∀ ψ ∈ polySpace n d, polySDFLoss g μ xBdy φξ ≤ polySDFLoss g μ xBdy ψ :=
  by rfl
/-- Exact polynomial SDF minimizer $x \mapsto x_i \in \Pi_n$ on $\{x_i = 0\}$ for any $\mu > 0$. -/
theorem isPolynomialSDF_coord_of_hyperplane {n d NS : ℕ} (hn : 1 ≤ n) (g : CollocationGrid n d)
    {μ : ℝ} (hμ : 0 < μ) (i : Fin d) {xBdy : Fin NS → Euc d} (hbdy : ∀ k : Fin NS, xBdy k i = 0) :
    polySDFLoss g μ xBdy (fun x ↦ x i) = 0 ∧ IsPolynomialSDF g μ xBdy (fun x ↦ x i) := by
  have hmem : (fun x : Euc d ↦ x i) ∈ polySpace n d := coord_mem_polySpace hn i
  have hzero : polySDFLoss g μ xBdy (fun x ↦ x i) = 0 := by
    rw [polySDFLoss_eq_exact_derivs g μ xBdy hmem, Finset.sum_eq_zero fun α _ ↦ ?_,
      Finset.sum_eq_zero fun k _ ↦ by rw [hbdy k, sq, zero_mul], mul_zero, add_zero]
    obtain ⟨hgrad, hlap⟩ := coord_grad_and_laplacian i (g.gridPt α)
    rw [hgrad, hlap, norm_euclideanSingle_one i, one_pow, sub_self, mul_zero, sub_zero, sq,
      zero_mul, zero_mul]
  exact ⟨hzero, hμ, hmem, fun ψ _ ↦ hzero ▸ polySDFLoss_nonneg g μ xBdy ψ⟩
/-- Finite-dimensional Push-Forward SDF $\phi_{\xi^*}(x) = \phi_\xi(\Psi_\xi(x))$. -/
def fdPushForwardSDF {d : ℕ} (Ψξ : Euc d → Euc d) (φξ : Euc d → ℝ) : Euc d → ℝ :=
  pushForwardTransform Ψξ φξ
theorem fdPushForwardSDF_def {d : ℕ} (Ψξ : Euc d → Euc d) (φξ : Euc d → ℝ) :
    fdPushForwardSDF Ψξ φξ = pushForwardTransform Ψξ φξ := by rfl
@[simp, grind =] theorem fdPushForwardSDF_apply {d : ℕ} (Ψξ : Euc d → Euc d) (φξ : Euc d → ℝ)
    (x : Euc d) : fdPushForwardSDF Ψξ φξ x = φξ (Ψξ x) := by
  rw [fdPushForwardSDF_def, pushForwardTransform_apply]
/-- Global $C^\infty$ smoothness of `fdPushForwardSDF` on polynomial surrogates. -/
theorem contDiff_fdPushForwardSDF_of_vecPolySpace {n m d : ℕ} {Ψξ : Euc d → Euc d} {φξ : Euc d → ℝ}
    (hΨ : Ψξ ∈ vecPolySpace m d) (hφ : φξ ∈ polySpace n d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fdPushForwardSDF Ψξ φξ) :=
  fdPushForwardSDF_def Ψξ φξ ▸ pushForwardTransform_def Ψξ φξ ▸
    (contDiff_of_mem_polySpace hφ).comp (contDiff_of_mem_vecPolySpace hΨ)
/-- Regularity transfer on $B_r$ for $\phi_\xi \in \Pi_n$ composed with $\Psi_\xi \in C^k(B_r)$. -/
theorem contDiffOn_fdPushForwardSDF {n d : ℕ} {k : WithTop ℕ∞} {Ψξ : Euc d → Euc d}
    {φξ : Euc d → ℝ} (hΨ : ContDiffOn ℝ k Ψξ (refBall d)) (hφ : φξ ∈ polySpace n d) :
    ContDiffOn ℝ k (fdPushForwardSDF Ψξ φξ) (refBall d) :=
  fdPushForwardSDF_def Ψξ φξ ▸ pushForwardTransform_def Ψξ φξ ▸
    ((contDiff_of_mem_polySpace hφ).of_le le_top).comp_contDiffOn hΨ

/-! ### Definition 16, Lemma 1, and Appendix C -/

/-- Medial axis $M_S$: interior points equidistant to at least two distinct boundary points. -/
def shapeMedialAxis {d : ℕ} (S bdyS : Set (Euc d)) : Set (Euc d) := {x ∈ S | ∃ xl ∈ bdyS,
  ∃ xr ∈ bdyS, xl ≠ xr ∧ ‖x - xl‖ = signedDistance S bdyS x ∧ ‖x - xr‖ = signedDistance S bdyS x}
theorem shapeMedialAxis_def {d : ℕ} (S bdyS : Set (Euc d)) :
    shapeMedialAxis S bdyS = {x ∈ S | ∃ xl ∈ bdyS, ∃ xr ∈ bdyS,
      xl ≠ xr ∧ ‖x - xl‖ = signedDistance S bdyS x ∧ ‖x - xr‖ = signedDistance S bdyS x} := by rfl
@[simp, grind =] theorem mem_shapeMedialAxis_iff {d : ℕ} {S bdyS : Set (Euc d)} {x : Euc d} :
    x ∈ shapeMedialAxis S bdyS ↔ x ∈ S ∧ ∃ xl ∈ bdyS, ∃ xr ∈ bdyS,
      xl ≠ xr ∧ ‖x - xl‖ = signedDistance S bdyS x ∧ ‖x - xr‖ = signedDistance S bdyS x := by rfl

/-- Exact equality `shapeMedialAxis S bdyS = S ∩ Metric.medialAxisCore bdyS`. -/
theorem shapeMedialAxis_eq_inter_medialAxisCore {d : ℕ} (S bdyS : Set (Euc d)) :
    shapeMedialAxis S bdyS = S ∩ Metric.medialAxisCore bdyS := by
  ext x; simp only [mem_shapeMedialAxis_iff, Set.mem_inter_iff, Metric.mem_medialAxisCore_iff,
    Metric.mem_metricProjSet_iff_dist_eq_infDist, dist_eq_norm]
  refine ⟨fun ⟨hxS, xl, hxl, xr, hxr, hne, hdl, hdr⟩ ↦ ?_,
    fun ⟨hxS, xl, ⟨hxl, hdl⟩, xr, ⟨hxr, hdr⟩, hne⟩ ↦ ?_⟩
  · rw [signedDistance_of_mem bdyS hxS] at hdl hdr; exact ⟨hxS, xl, ⟨hxl, hdl⟩, xr, ⟨hxr, hdr⟩, hne⟩
  · rw [← signedDistance_of_mem bdyS hxS] at hdl hdr; exact ⟨hxS, xl, hxl, xr, hxr, hne, hdl, hdr⟩

/-- Strict positivity $\phi_S(c) > 0$ for every medial-axis point $c \in M_S$. -/
theorem signedDistance_pos_of_mem_shapeMedialAxis {d : ℕ} {S bdyS : Set (Euc d)} {c : Euc d}
    (hc : c ∈ shapeMedialAxis S bdyS) : 0 < signedDistance S bdyS c := by
  rcases mem_shapeMedialAxis_iff.mp hc with ⟨_, xl, _, xr, _, hne, hdl, hdr⟩
  refine (eq_or_lt_of_le (hdl ▸ norm_nonneg (c - xl))).resolve_left fun hzero ↦ hne ?_
  exact (sub_eq_zero.mp (norm_eq_zero.mp (hdl.trans hzero.symm))).symm.trans
    (sub_eq_zero.mp (norm_eq_zero.mp (hdr.trans hzero.symm)))

/-- Ray perturbation $z_l^\delta = c - \delta \frac{c - x_l}{\|c - x_l\|_2}$ toward $x_l$. -/
noncomputable def medialRayPoint {d : ℕ} (c xl : Euc d) (δ : ℝ) : Euc d :=
  c - (δ / ‖c - xl‖) • (c - xl)
theorem medialRayPoint_def {d : ℕ} (c xl : Euc d) (δ : ℝ) :
    medialRayPoint c xl δ = c - (δ / ‖c - xl‖) • (c - xl) := by rfl
@[simp] theorem medialRayPoint_zero {d : ℕ} (c xl : Euc d) : medialRayPoint c xl 0 = c := by
  simp [medialRayPoint]
private lemma medialRayPoint_sub_target {d : ℕ} (c xl : Euc d) (δ : ℝ) :
    medialRayPoint c xl δ - xl = (1 - δ / ‖c - xl‖) • (c - xl) := by
  rw [medialRayPoint_def, sub_smul, one_smul]; abel
/-- Continuity limit $z_l^\delta \to c$ as $\delta \to 0$. -/
theorem tendsto_medialRayPoint_nhds {d : ℕ} (c xl : Euc d) :
    Tendsto (medialRayPoint c xl) (𝓝 0) (𝓝 c) := by
  have hcont : Continuous (medialRayPoint c xl) := by
    rw [funext (medialRayPoint_def c xl)]; fun_prop
  simpa using hcont.tendsto 0
/-- Convex-combination identity $z_l^\delta = (1 - t)\,x_l + t\,c$. -/
theorem medialRayPoint_eq_combo {d : ℕ} {c xl : Euc d} (δ : ℝ) :
    medialRayPoint c xl δ = (1 - (1 - δ / ‖c - xl‖)) • xl + (1 - δ / ‖c - xl‖) • c := by
  rw [medialRayPoint_def, sub_sub_cancel, sub_smul, one_smul, smul_sub]; abel
/-- Squared distance identity for $\|z_l^\delta - x_l\|_2^2$ (`main.tex:996`). -/
theorem norm_medialRayPoint_sub_self_sq {d : ℕ} {c xl : Euc d} (hne : c ≠ xl) (δ : ℝ) :
    ‖medialRayPoint c xl δ - xl‖ ^ 2 = ‖c - xl‖ ^ 2 - 2 * δ * ‖c - xl‖ + δ ^ 2 := by
  rw [medialRayPoint_sub_target, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)]; ring
/-- Squared distance identity for $\|z_l^\delta - x\|_2^2$ (`main.tex:1000`). -/
theorem norm_medialRayPoint_sub_sq {d : ℕ} {c xl : Euc d} (hne : c ≠ xl) (x : Euc d) (δ : ℝ) :
    ‖medialRayPoint c xl δ - x‖ ^ 2 =
      ‖c - x‖ ^ 2 - 2 * (δ / ‖c - xl‖) * inner ℝ (c - x) (c - xl) + δ ^ 2 := by
  have hnorm_ne : ‖c - xl‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [show medialRayPoint c xl δ - x = (c - x) - (δ / ‖c - xl‖) • (c - xl) by
    rw [medialRayPoint_def]; abel, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, show (δ / ‖c - xl‖) ^ 2 * ‖c - xl‖ ^ 2 = δ ^ 2 by
      field_simp [hnorm_ne]]; ring
/-- Strict Cauchy–Schwarz sphere-uniqueness (`main.tex:992-1011`). -/
theorem norm_medialRayPoint_sub_lt {d : ℕ} {c xl x : Euc d} {δ : ℝ} (hδ : 0 < δ)
    (heq : ‖c - x‖ = ‖c - xl‖) (hx : x ≠ xl) :
    ‖medialRayPoint c xl δ - xl‖ < ‖medialRayPoint c xl δ - x‖ := by
  have hc_ne : c ≠ xl := fun h0 ↦ by
    subst h0; rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at heq; exact hx heq.symm
  have hnorm_pos : 0 < ‖c - xl‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc_ne)
  have hcs : inner ℝ (c - x) (c - xl) < ‖c - xl‖ ^ 2 := by
    have hp : 0 < ‖(c - x) - (c - xl)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      (by rw [sub_sub_sub_cancel_left]; exact sub_ne_zero.mpr hx.symm))
    rw [norm_sub_sq_real, heq] at hp; linarith
  have hsq : ‖medialRayPoint c xl δ - xl‖ ^ 2 < ‖medialRayPoint c xl δ - x‖ ^ 2 := by
    rw [norm_medialRayPoint_sub_self_sq hc_ne δ, norm_medialRayPoint_sub_sq hc_ne x δ, heq]
    have hm := mul_lt_mul_of_pos_left hcs (by positivity : 0 < 2 * (δ / ‖c - xl‖))
    have hc : 2 * (δ / ‖c - xl‖) * ‖c - xl‖ ^ 2 = 2 * δ * ‖c - xl‖ := by field_simp [hnorm_pos.ne']
    linarith
  nlinarith [norm_nonneg (medialRayPoint c xl δ - xl), norm_nonneg (medialRayPoint c xl δ - x)]
private lemma medialRayPoint_coef_pos {d : ℕ} {c xl : Euc d} {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ < ‖c - xl‖) : 0 < ‖c - xl‖ ∧ 0 < 1 - δ / ‖c - xl‖ :=
  ⟨lt_trans h0 h1, sub_pos.mpr ((div_lt_one (lt_trans h0 h1)).mpr h1)⟩
/-- Unique nearest boundary point `metricProjSet bdyS (medialRayPoint c xl δ) = {xl}`. -/
theorem metricProjSet_medialRayPoint_eq_singleton {d : ℕ} {bdyS : Set (Euc d)} {c xl : Euc d}
    (hxl : xl ∈ Metric.metricProjSet bdyS c) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < ‖c - xl‖) :
    Metric.metricProjSet bdyS (medialRayPoint c xl δ) = {xl} ∧
      Metric.nearestPointProj bdyS (medialRayPoint c xl δ) = xl ∧
      medialRayPoint c xl δ ∈ Metric.unpSet bdyS := by
  obtain ⟨hnorm_pos, hcoef_pos⟩ := medialRayPoint_coef_pos hδ_pos hδ_lt
  have ht : 1 - δ / ‖c - xl‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨hcoef_pos.le, by
    linarith [div_pos hδ_pos hnorm_pos]⟩
  rw [medialRayPoint_eq_combo δ]
  exact ⟨Metric.metricProjSet_combo_eq_singleton hxl ht, Metric.nearestPointProj_combo_eq hxl ht,
    (Metric.combo_mem_unpSet_diff_medialAxisCore hxl ht).1⟩
/-- Convergence $x_l^\delta \to x_l$ as $\delta \to 0^+$ for closest points on $\partial S$. -/
theorem tendsto_closestPoint_along_medialRay {d : ℕ} {bdyS : Set (Euc d)} {c xl : Euc d}
    (hxl : xl ∈ Metric.metricProjSet bdyS c) (hpos : 0 < ‖c - xl‖) {xδ : ℝ → Euc d}
    (hxδ : ∀ δ ∈ Set.Ioo (0 : ℝ) ‖c - xl‖,
      xδ δ ∈ Metric.metricProjSet bdyS (medialRayPoint c xl δ)) :
    Tendsto xδ (𝓝[>] 0) (𝓝 xl) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have hmem := hxδ δ hδ
  rw [(metricProjSet_medialRayPoint_eq_singleton hxl hδ.1 hδ.2).1, Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- Fréchet derivative of $\phi_S$ at any interior ray point $z_l^\delta \in S$. -/
theorem hasFDerivAt_signedDistance_medialRayPoint {d : ℕ} {S bdyS : Set (Euc d)}
    (hS : IsOpen S) (hbdy : IsClosed bdyS) {c xl : Euc d}
    (hxl : xl ∈ Metric.metricProjSet bdyS c) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < ‖c - xl‖)
    (hzS : medialRayPoint c xl δ ∈ S) :
    HasFDerivAt (signedDistance S bdyS)
      (innerSL ℝ (‖medialRayPoint c xl δ - xl‖⁻¹ • (medialRayPoint c xl δ - xl)))
      (medialRayPoint c xl δ) := by
  obtain ⟨_, hproj_eq, hz_unp⟩ := metricProjSet_medialRayPoint_eq_singleton hxl hδ_pos hδ_lt
  obtain ⟨hnorm_pos, hcoef_pos⟩ := medialRayPoint_coef_pos hδ_pos hδ_lt
  have hdist_eq : Metric.infDist (medialRayPoint c xl δ) bdyS = ‖medialRayPoint c xl δ - xl‖ := by
    rw [← Metric.dist_nearestPointProj_of_mem_unpSet hz_unp, hproj_eq, dist_eq_norm]
  have hz_pos : 0 < ‖medialRayPoint c xl δ - xl‖ := by
    rw [medialRayPoint_sub_target, norm_smul, Real.norm_of_nonneg hcoef_pos.le]
    exact mul_pos hcoef_pos hnorm_pos
  have hsq_fderiv := Metric.hasFDerivAt_infDist_sq ⟨xl, Metric.metricProjSet_subset bdyS c hxl⟩
    hbdy hz_unp
  rw [hproj_eq] at hsq_fderiv
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖medialRayPoint c xl δ - xl‖))
      (Metric.infDist (medialRayPoint c xl δ) bdyS ^ 2) := by
    have hval : 1 / (2 * Real.sqrt (Metric.infDist (medialRayPoint c xl δ) bdyS ^ 2)) =
        1 / (2 * ‖medialRayPoint c xl δ - xl‖) := by rw [hdist_eq, Real.sqrt_sq hz_pos.le]
    exact hval ▸ Real.hasDerivAt_sqrt (hdist_eq ▸ (sq_pos_of_pos hz_pos).ne')
  have hcomp := hsqrt.comp_hasFDerivAt (medialRayPoint c xl δ) hsq_fderiv
  rw [show (Real.sqrt ∘ fun y : Euc d ↦ Metric.infDist y bdyS ^ 2) = fun y ↦ Metric.infDist y bdyS
      from funext fun y ↦ Real.sqrt_sq Metric.infDist_nonneg,
    show ((1 / (2 * ‖medialRayPoint c xl δ - xl‖)) •
      (2 : ℝ) • innerSL ℝ (medialRayPoint c xl δ - xl)) =
      innerSL ℝ (‖medialRayPoint c xl δ - xl‖⁻¹ • (medialRayPoint c xl δ - xl)) by
        ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
          inner_smul_left, RCLike.conj_to_real]; field_simp [hz_pos.ne']] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hzS] with y hy; exact signedDistance_of_mem bdyS hy

/-- Gradient formula $\nabla \phi_S(z_l^\delta) = (c - x_l) / \|c - x_l\|_2$ (`main.tex:1015`). -/
theorem gradient_signedDistance_medialRayPoint {d : ℕ} {S bdyS : Set (Euc d)}
    (hS : IsOpen S) (hbdy : IsClosed bdyS) {c xl : Euc d}
    (hxl : xl ∈ Metric.metricProjSet bdyS c) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < ‖c - xl‖)
    (hzS : medialRayPoint c xl δ ∈ S) :
    gradient (signedDistance S bdyS) (medialRayPoint c xl δ) =
      ‖medialRayPoint c xl δ - xl‖⁻¹ • (medialRayPoint c xl δ - xl) ∧
    ‖medialRayPoint c xl δ - xl‖⁻¹ • (medialRayPoint c xl δ - xl) = ‖c - xl‖⁻¹ • (c - xl) := by
  have hfd := hasFDerivAt_signedDistance_medialRayPoint hS hbdy hxl hδ_pos hδ_lt hzS
  obtain ⟨hnorm_pos, hcoef_pos⟩ := medialRayPoint_coef_pos hδ_pos hδ_lt
  refine ⟨(InnerProductSpace.toDual ℝ (Euc d)).injective (by
    ext v; simp only [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfd.fderiv,
      innerSL_apply_apply]), ?_⟩
  rw [medialRayPoint_sub_target, norm_smul, Real.norm_of_nonneg hcoef_pos.le, mul_inv_rev,
    smul_smul]; congr 1; field_simp [hcoef_pos.ne', hnorm_pos.ne']

/-- Ray-gradient limits and distinctness of limiting unit vectors (`main.tex:1020-1027`). -/
theorem tendsto_gradient_signedDistance_medialRayPoint {d : ℕ} {S bdyS : Set (Euc d)}
    (hS : IsOpen S) (hbdy : IsClosed bdyS) {c xl xr : Euc d} (hc : c ∈ S)
    (hxl : xl ∈ Metric.metricProjSet bdyS c) (hxr : xr ∈ Metric.metricProjSet bdyS c)
    (hne : xl ≠ xr) :
    Tendsto (fun δ ↦ gradient (signedDistance S bdyS) (medialRayPoint c xl δ))
      (𝓝[>] 0) (𝓝 (‖c - xl‖⁻¹ • (c - xl))) ∧
    Tendsto (fun δ ↦ gradient (signedDistance S bdyS) (medialRayPoint c xr δ))
      (𝓝[>] 0) (𝓝 (‖c - xr‖⁻¹ • (c - xr))) ∧
    ‖c - xl‖⁻¹ • (c - xl) ≠ ‖c - xr‖⁻¹ • (c - xr) := by
  have heq_norm : ‖c - xl‖ = ‖c - xr‖ := by
    simpa [dist_eq_norm] using Metric.dist_eq_of_mem_metricProjSet hxl hxr
  have hc_med : c ∈ shapeMedialAxis S bdyS := by
    rw [shapeMedialAxis_eq_inter_medialAxisCore]
    exact ⟨hc, Metric.mem_medialAxisCore_iff.mpr ⟨xl, hxl, xr, hxr, hne⟩⟩
  have hpos_l : 0 < ‖c - xl‖ := by
    have hp := signedDistance_pos_of_mem_shapeMedialAxis hc_med
    rwa [signedDistance_of_mem bdyS hc, ← (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hxl).2,
      dist_eq_norm] at hp
  have hlim (p : Euc d) (hp : p ∈ Metric.metricProjSet bdyS c) (hp_pos : 0 < ‖c - p‖) :
      Tendsto (fun δ ↦ gradient (signedDistance S bdyS) (medialRayPoint c p δ))
        (𝓝[>] 0) (𝓝 (‖c - p‖⁻¹ • (c - p))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hp_pos,
      ((tendsto_medialRayPoint_nhds c p).eventually (hS.mem_nhds hc)).filter_mono
        nhdsWithin_le_nhds] with δ hδ hzS
    exact ((gradient_signedDistance_medialRayPoint hS hbdy hp hδ.1 hδ.2 hzS).1.trans
      (gradient_signedDistance_medialRayPoint hS hbdy hp hδ.1 hδ.2 hzS).2).symm
  refine ⟨hlim xl hxl hpos_l, hlim xr hxr (heq_norm ▸ hpos_l), fun hunit ↦ hne ?_⟩
  rw [← heq_norm] at hunit
  have hsub := smul_right_injective (Euc d) (inv_ne_zero hpos_l.ne') hunit
  simpa [sub_sub_cancel] using congrArg (fun v ↦ c - v) hsub

/-- **Lemma 1**: $\phi_S$ is not differentiable at any $c \in M_S$. -/
theorem not_differentiableAt_signedDistance_of_mem_shapeMedialAxis {d : ℕ}
    {S bdyS : Set (Euc d)} {c : Euc d} (hc : c ∈ shapeMedialAxis S bdyS) :
    ¬ DifferentiableAt ℝ (signedDistance S bdyS) c := by
  intro hdiff
  have hr_pos : 0 < signedDistance S bdyS c := signedDistance_pos_of_mem_shapeMedialAxis hc
  rcases mem_shapeMedialAxis_iff.mp hc with ⟨hcS, xl, hxl, xr, hxr, hne, hdl, hdr⟩
  set r := signedDistance S bdyS c; set g : Euc d := gradient (signedDistance S bdyS) c
  have hS_nhds : S ∈ 𝓝 c := Filter.mem_of_superset
    (hdiff.continuousAt.eventually (lt_mem_nhds hr_pos)) fun y hy ↦ by
      change 0 < signedDistance S bdyS y at hy; by_contra hyS
      rw [signedDistance_of_notMem bdyS hyS] at hy
      linarith [Metric.infDist_nonneg (s := bdyS) (x := y)]
  have hg_eq_unit (p : Euc d) (hp : p ∈ bdyS) (hdp : ‖c - p‖ = r) : g = r⁻¹ • (c - p) := by
    set u : Euc d := r⁻¹ • (c - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hdp,
        inv_mul_cancel₀ hr_pos.ne']
    have h1 : HasDerivAt (fun δ : ℝ ↦ c + δ • (-u)) ((1 : ℝ) • (-u)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add c
    have hline : HasDerivAt (fun δ : ℝ ↦ c - δ • u) (-u) 0 := by
      simpa only [one_smul, smul_neg, ← sub_eq_add_neg] using h1
    have hfd : HasFDerivAt (signedDistance S bdyS) (fderiv ℝ (signedDistance S bdyS) c)
        (c - (0 : ℝ) • u) := by simpa using hdiff.hasFDerivAt
    have hderiv_g : HasDerivAt (fun δ : ℝ ↦ signedDistance S bdyS (c - δ • u))
        (-inner ℝ g u) 0 := by
      have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
      rwa [map_neg, ← inner_gradient_left] at hcomp
    have hval_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, signedDistance S bdyS (c - δ • u) = r - δ := by
      have hcont : Continuous fun δ : ℝ ↦ c - δ • u := by fun_prop
      filter_upwards [Ioo_mem_nhdsGT hr_pos, nhdsWithin_le_nhds
        (hcont.continuousAt.preimage_mem_nhds (by simpa using hS_nhds))] with δ hδ hzS
      rw [signedDistance_of_mem bdyS hzS]; apply le_antisymm
      · refine (Metric.infDist_le_dist_of_mem hp).trans_eq ?_
        rw [dist_eq_norm, show c - δ • u - p = (c - p) - δ • u by abel,
          show c - p = r • u by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne'], ← sub_smul,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ.2.le), hu_norm, mul_one]
      · have htri := Metric.infDist_le_infDist_add_dist (x := c) (y := c - δ • u) (s := bdyS)
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ.1.le, hu_norm,
          mul_one] at htri
        linarith [signedDistance_of_mem bdyS hcS]
    have hclm := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hderiv_g.hasDerivWithinAt
      (((hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).const_sub r).congr_of_eventuallyEq
        hval_ev (by simp [r]))
    have heq_slope : -inner ℝ g u = -1 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
    have hg_le_one : ‖g‖ ≤ 1 := by
      simpa [g, gradient] using norm_fderiv_le_of_lipschitzOn ℝ hS_nhds
        (lipschitzOnWith_one_signedDistance_interior S bdyS)
    have hsq : ‖g - u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu_norm]; nlinarith [hg_le_one, norm_nonneg g, heq_slope]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  have hsub := smul_right_injective (Euc d) (inv_ne_zero hr_pos.ne')
    ((hg_eq_unit xl hxl hdl).symm.trans (hg_eq_unit xr hxr hdr))
  exact hne (by simpa [sub_sub_cancel] using congrArg (fun v ↦ c - v) hsub)

/-! ### Non-vacuous 2D intended-domain medial-axis witness in $\Omega = (-1, 1)^2$ -/

/-- Open planar rectangular shape $S = (-1/2, 1/2) \times (-1/4, 1/4) \subseteq (-1, 1)^2$. -/
def rectShape2D : Set (Euc 2) := {x : Euc 2 | |x 0| < 1 / 2 ∧ |x 1| < 1 / 4}
theorem rectShape2D_def : rectShape2D = {x : Euc 2 | |x 0| < 1 / 2 ∧ |x 1| < 1 / 4} := by rfl
/-- Compact topological boundary $\partial S = \mathrm{frontier}(S) \subseteq (-1, 1)^2$. -/
def rectShapeBdy2D : Set (Euc 2) := frontier rectShape2D
theorem rectShapeBdy2D_def : rectShapeBdy2D = frontier rectShape2D := by rfl

/-- 2D witness in $(-1, 1)^2$: $0 \in M_S$ and $\phi_S$ is not differentiable at $0$. -/
theorem zero_mem_shapeMedialAxis_rectShape2D :
    IsOpen rectShape2D ∧ IsCompact rectShapeBdy2D ∧ rectShapeBdy2D ⊆ openHypercube 2 ∧
      signedDistance rectShape2D rectShapeBdy2D 0 = 1 / 4 ∧
      (0 : Euc 2) ∈ shapeMedialAxis rectShape2D rectShapeBdy2D ∧
      ¬ DifferentiableAt ℝ (signedDistance rectShape2D rectShapeBdy2D) 0 := by
  have hc0 : Continuous fun x : Euc 2 ↦ |x 0| :=
    continuous_abs.comp (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun x : Euc 2 ↦ |x 1| :=
    continuous_abs.comp (EuclideanSpace.proj 1).continuous
  have hopen : IsOpen rectShape2D :=
    (isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)
  let boxClosed : Set (Euc 2) := {x : Euc 2 | |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 4}
  have hbox_closed : IsClosed boxClosed :=
    (isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)
  have hcl_sub : closure rectShape2D ⊆ boxClosed :=
    closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) hbox_closed
  have hbdy_sub_Ω : rectShapeBdy2D ⊆ openHypercube 2 := frontier_subset_closure.trans
    (hcl_sub.trans fun x hx ↦ mem_openHypercube_iff.mpr fun i ↦ by
      fin_cases i <;> [exact abs_lt.mp (lt_of_le_of_lt hx.1 (by norm_num));
        exact abs_lt.mp (lt_of_le_of_lt hx.2 (by norm_num))])
  have hbdy_comp : IsCompact rectShapeBdy2D := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier ((isBounded_openHypercube 2).subset hbdy_sub_Ω)
  let e1 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
  have hp (sgn : ℝ) (hsgn : |sgn| = 1) :
      (sgn / 4) • e1 ∈ rectShapeBdy2D ∧ ‖(0 : Euc 2) - (sgn / 4) • e1‖ = 1 / 4 := by
    refine ⟨show (sgn / 4) • e1 ∈ closure rectShape2D ∧ (sgn / 4) • e1 ∉ interior rectShape2D from
      ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩, ?_⟩
    · set t : ℝ := min (ε / 2) (1 / 8)
      have ht : 0 < t ∧ t ≤ 1 / 8 := ⟨lt_min (half_pos hε) (by norm_num), min_le_right _ _⟩
      have hin : (sgn * (1 / 4 - t)) • e1 ∈ rectShape2D := by
        change |((sgn * (1 / 4 - t)) • e1) 0| < 1 / 2 ∧ |((sgn * (1 / 4 - t)) • e1) 1| < 1 / 4
        refine ⟨by simp [e1], ?_⟩
        have h1 : |((sgn * (1 / 4 - t)) • e1) 1| = |1 / 4 - t| := by simp [e1, abs_mul, hsgn]
        rw [abs_of_pos (by linarith : 0 < 1 / 4 - t)] at h1; linarith
      refine ⟨(sgn * (1 / 4 - t)) • e1, hin, ?_⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_euclideanSingle_one, mul_one,
        Real.norm_eq_abs, show sgn / 4 - sgn * (1 / 4 - t) = sgn * t by ring, abs_mul, hsgn,
        one_mul, abs_of_pos ht.1]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · rw [hopen.interior_eq]; intro hmem; have h1 := hmem.2
      have habs : |((sgn / 4) • e1) 1| = 1 / 4 := by simp [e1, abs_div, hsgn]
      linarith
    · rw [zero_sub, norm_neg, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs,
        abs_div, hsgn]; norm_num
  obtain ⟨hpTop_mem, hpTop_norm⟩ := hp 1 (by norm_num)
  obtain ⟨hpBot_mem, hpBot_norm⟩ := hp (-1) (by norm_num)
  have hlb : ∀ y ∈ rectShapeBdy2D, (1 / 4 : ℝ) ≤ dist (0 : Euc 2) y := fun y hy ↦ by
    rw [dist_zero_left]
    have hnot_in : y ∉ rectShape2D := by have h := hy.2; rwa [hopen.interior_eq] at h
    rcases (by by_contra hlt; push Not at hlt; exact hnot_in hlt : 1 / 2 ≤ |y 0| ∨ 1 / 4 ≤ |y 1|)
      with h0 | h1
    · exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans
        (h0.trans ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le y 0))
    · exact h1.trans ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le y 1)
  have h0S : (0 : Euc 2) ∈ rectShape2D := by simp [rectShape2D]
  have hsdf0 : signedDistance rectShape2D rectShapeBdy2D 0 = 1 / 4 := by
    rw [signedDistance_of_mem rectShapeBdy2D h0S]
    exact le_antisymm ((Metric.infDist_le_dist_of_mem hpTop_mem).trans
      (by rw [dist_eq_norm, hpTop_norm])) ((Metric.le_infDist ⟨_, hpTop_mem⟩).mpr hlb)
  have hp_ne : ((1 : ℝ) / 4) • e1 ≠ ((-1 : ℝ) / 4) • e1 := fun heq ↦ by
    have h1 := congrArg (fun v : Euc 2 ↦ v 1) heq; simp [e1] at h1; norm_num at h1
  have h0_med : (0 : Euc 2) ∈ shapeMedialAxis rectShape2D rectShapeBdy2D :=
    mem_shapeMedialAxis_iff.mpr ⟨h0S, _, hpTop_mem, _, hpBot_mem, hp_ne,
      hpTop_norm.trans hsdf0.symm, hpBot_norm.trans hsdf0.symm⟩
  exact ⟨hopen, hbdy_comp, hbdy_sub_Ω, hsdf0, h0_med,
    not_differentiableAt_signedDistance_of_mem_shapeMedialAxis h0_med⟩

end Papers.arxiv_2608_02306
