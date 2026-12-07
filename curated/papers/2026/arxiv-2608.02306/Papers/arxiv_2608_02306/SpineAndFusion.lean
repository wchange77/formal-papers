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

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Papers.arxiv_2608_02306.Defs
public import Papers.arxiv_2608_02306.FiniteDimensional

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Skeleton Channel, Multi-Channel Descriptor Fusion, and Parametric Medial-Axis Extraction

Formalizes Section 4.1 (normalized SDF gradient and skeleton channel), Section 5.2 (multi-channel
descriptor late fusion), and Appendix D Algorithm A1 (parametric medial-axis extraction) of
Rouatbi, Suarez Cardona, and Sbalzarini, *The Push-Forward Transform for Continuous and Robust
Comparison of Dynamic Shapes* (`arXiv:2608.02306v1`).

## Main declarations

* `Papers.arxiv_2608_02306.normalizedGradient`, `norm_normalizedGradient_eq_one`,
  `skeletonChannel`, `skeletonChannel_eq_laplacian_of_eikonal`: normalized SDF gradient
  $\eta = \nabla \phi_\xi / \|\nabla \phi_\xi\|_2$, skeleton divergence channel $\nabla \cdot \eta$,
  collocation evaluation on $\Pi_n$, and Laplacian identity on Eikonal regions.
* `Papers.arxiv_2608_02306.DescriptorChannel`, `IsFusionWeight`, `lateFusionProb`,
  `lateFusionProb_nonneg`, `sum_lateFusionProb_eq_one`, `lateFusionProb_singleton`,
  `uniformFusionWeight`, `fusionUniformDeviation`, `fusionUniformDeviation_eq_zero_iff`: PF-SDM
  late fusion, simplex preservation, single-channel reduction, and uniform tie-breaking.
* `Papers.arxiv_2608_02306.IsEmpiricalQuantile`, `exists_isEmpiricalQuantile`,
  `skeletonPointCloud`, `skeletonPointCloud_nonempty`, `pointCloudCentroid`,
  `pcaDirectionalVariance`, `pcaCovarianceMap`, `IsFirstPrincipalAxis`,
  `exists_isFirstPrincipalAxis`, `pcaScalarCoord`, `exists_pcaOrderedEnumeration`: skeleton point
  cloud extraction, centroid, empirical covariance, principal axis existence, and PCA ordering.
* `Papers.arxiv_2608_02306.endpointUnitTangent`, `rayExtendLeft`, `rayExtendRight`,
  `exists_rayExtend_nonpos`, `rayExtendSteps`, `rayExtendSteps_spec`, `cumChordLength`,
  `chordLengthParam`, `bsplineCurve`, `bsplineCurve_const`, `bsplineCurve_mem_convexHull`,
  `bsplineFitLoss`, `IsBSplineLeastSquaresFit`, `exists_bsplineLeastSquaresControlPoints`: endpoint
  ray-extension loop termination, chord-length parameterization, and clamped B-spline fitting.

## Source correspondence

* `\label{eq:normgrad}` (`main.tex:587-594`, `706-711`): `normalizedGradient`,
  `norm_normalizedGradient_eq_one`, `skeletonChannel`, `skeletonChannel_eq_laplacian_of_eikonal`.
* `\label{eq:late_fusion}` (`main.tex:704-729`): `DescriptorChannel`, `IsFusionWeight`,
  `lateFusionProb`, `lateFusionProb_nonneg`, `sum_lateFusionProb_eq_one`,
  `lateFusionProb_singleton`, `uniformFusionWeight`, `fusionUniformDeviation`.
* `\label{alg:spine}`, `\label{alg:pca}` (`main.tex:1030-1060`): `IsEmpiricalQuantile`,
  `skeletonPointCloud`, `pointCloudCentroid`, `pcaDirectionalVariance`, `pcaCovarianceMap`,
  `IsFirstPrincipalAxis`, `exists_isFirstPrincipalAxis`, `pcaScalarCoord`, `endpointUnitTangent`,
  `rayExtendLeft`, `rayExtendRight`, `exists_rayExtend_nonpos`, `cumChordLength`,
  `chordLengthParam`, `bsplineCurve`, `bsplineFitLoss`, `exists_bsplineLeastSquaresControlPoints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02306

open Filter InnerProductSpace Metric Real Set Topology
open scoped Laplacian

/-! ### Normalized SDF gradient and skeleton channel -/

/-- Normalized gradient field $\eta(x) = \nabla \phi(x) / \|\nabla \phi(x)\|_2$. -/
noncomputable def normalizedGradient {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) : Euc d :=
  ‖gradient φ x‖⁻¹ • gradient φ x
theorem normalizedGradient_def {d : ℕ} (φ : Euc d → ℝ) :
    normalizedGradient φ = fun x ↦ ‖gradient φ x‖⁻¹ • gradient φ x := by rfl
@[simp, grind =] theorem normalizedGradient_apply {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) :
    normalizedGradient φ x = ‖gradient φ x‖⁻¹ • gradient φ x := by rfl

/-- Wherever $\nabla \phi(x) \neq 0$, the normalized gradient $\eta(x)$ has unit Euclidean norm. -/
theorem norm_normalizedGradient_eq_one {d : ℕ} {φ : Euc d → ℝ} {x : Euc d}
    (hgrad : gradient φ x ≠ 0) : ‖normalizedGradient φ x‖ = 1 := by
  rw [normalizedGradient_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

/-- Wherever $\nabla \phi(x) \neq 0$, $\eta(x)$ lies on the unit sphere $\partial B_r$. -/
theorem normalizedGradient_mem_refSphere {d : ℕ} {φ : Euc d → ℝ} {x : Euc d}
    (hgrad : gradient φ x ≠ 0) : normalizedGradient φ x ∈ refSphere d :=
  mem_refSphere_iff.mpr (norm_normalizedGradient_eq_one hgrad)

/-- For $\phi_\xi \in \Pi_n$, evaluating `normalizedGradient` at a collocation node coincides with
normalizing `polyDiffGrad`. -/
theorem normalizedGradient_gridPt_eq_polyDiffGrad {n d : ℕ} (g : CollocationGrid n d)
    {φξ : Euc d → ℝ} (hφ : φξ ∈ polySpace n d) (α : Fin d → Fin (n + 1)) :
    normalizedGradient φξ (g.gridPt α) = ‖polyDiffGrad g (fun β ↦ φξ (g.gridPt β)) α‖⁻¹ •
      polyDiffGrad g (fun β ↦ φξ (g.gridPt β)) α := by
  rw [normalizedGradient_apply, polyDiffGrad_eq_gradient g hφ α]

/-- Smoothness of $\eta = \nabla \phi_\xi / \|\nabla \phi_\xi\|_2$ at every non-critical point of a
polynomial surrogate $\phi_\xi \in \Pi_n$. -/
theorem contDiffAt_normalizedGradient_of_mem_polySpace {n d : ℕ} {φξ : Euc d → ℝ}
    (hφ : φξ ∈ polySpace n d) {x : Euc d} (hgrad : gradient φξ x ≠ 0) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (normalizedGradient φξ) x := by
  have hg : ContDiff ℝ (⊤ : WithTop ℕ∞) (gradient φξ) :=
    ((InnerProductSpace.toDual ℝ (Euc d)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      ((contDiff_of_mem_polySpace hφ).fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp))
  rw [normalizedGradient_def]
  exact ((hg.contDiffAt.norm ℝ hgrad).inv (norm_ne_zero_iff.mpr hgrad)).smul hg.contDiffAt

/-- Skeleton channel $(\nabla \cdot \eta)(x)$ defined as the Euclidean divergence of $\eta$. -/
noncomputable def skeletonChannel {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  EuclideanGeometry.euclideanDiv (normalizedGradient φ) x
theorem skeletonChannel_def {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) :
    skeletonChannel φ x = EuclideanGeometry.euclideanDiv (normalizedGradient φ) x := by rfl

/-- On any open Eikonal region $U$ where $\phi \in C^2(U)$ satisfies $\|\nabla \phi(y)\|_2 = 1$ for
all $y \in U$, the skeleton channel $(\nabla \cdot \eta)(x)$ equals $\Delta \phi(x)$. -/
theorem skeletonChannel_eq_laplacian_of_eikonal {d : ℕ} {φ : Euc d → ℝ} {U : Set (Euc d)}
    {x : Euc d} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : ∀ y ∈ U, ‖gradient φ y‖ = 1) (hx : x ∈ U) : skeletonChannel φ x = Δ φ x := by
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hC2.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [skeletonChannel_def, EuclideanGeometry.euclideanDiv_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfderiv_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ normalizedGradient φ y i) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [normalizedGradient_apply, heik y hy, inv_one, one_smul, ← inner_gradient_left,
      EuclideanSpace.basisFun_apply]
    simpa using (EuclideanSpace.inner_single_right i (1 : ℝ) (gradient φ y)).symm
  rw [hev.fderiv_eq, ← EuclideanGeometry.stdBasisVec_def,
    EuclideanGeometry.stdBasisVec_eq_basisFun]

/-- Concrete polynomial SDF witness: the hyperplane signed distance $\phi(x) = x_0$ on
$\mathbb{R}^{d+1}$ belongs to $\Pi_1$, is Eikonal on $\Omega$, and has zero skeleton channel. -/
theorem skeletonChannel_coordSignedDist_eq_zero (d : ℕ) {x : Euc (d + 1)}
    (hx : x ∈ openHypercube (d + 1)) :
    EuclideanGeometry.coordSignedDist d ∈ polySpace 1 (d + 1) ∧
      skeletonChannel (EuclideanGeometry.coordSignedDist d) x = 0 := by
  have hmem : EuclideanGeometry.coordSignedDist d ∈ polySpace 1 (d + 1) := by
    simpa [funext (EuclideanGeometry.coordSignedDist_apply d)] using
      coord_mem_polySpace (le_rfl : 1 ≤ 1) (0 : Fin (d + 1))
  refine ⟨hmem, ?_⟩
  rw [skeletonChannel_eq_laplacian_of_eikonal (isOpen_openHypercube (d + 1))
    ((contDiff_of_mem_polySpace hmem).of_le le_top).contDiffOn
    (fun y _ ↦ (EuclideanGeometry.isEikonalOn_coordSignedDist d Set.univ).2 y (Set.mem_univ y)) hx]
  have hfderiv : fderiv ℝ (EuclideanGeometry.coordSignedDist d) =
      fun _ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0 :=
    funext fun y ↦ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
    (by rw [hfderiv]; exact differentiableAt_const _)]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [hfderiv]; simp

/-! ### Multi-channel descriptor late fusion -/

/-- Active scalar-field channels of a Push-Forward Shape Distance Morphometric (PF-SDM). -/
inductive DescriptorChannel : Type
  /-- Polynomial signed-distance shape channel $\phi_\xi$. -/
  | sdf
  /-- Skeleton divergence channel $\nabla \cdot \eta$. -/
  | skel
  /-- Auxiliary scalar signal / pixel intensity channel $I_S$. -/
  | int
  deriving DecidableEq, Repr

/-- Finite enumeration of the three PF-SDM descriptor channels. -/
instance instFintypeDescriptorChannel : Fintype DescriptorChannel where
  elems := {.sdf, .skel, .int}
  complete c := by cases c <;> simp

@[simp] theorem card_descriptorChannel : Fintype.card DescriptorChannel = 3 := by rfl

/-- Convex-combination weight vector $\alpha$ on active channel subset $\mathcal{C}$. -/
def IsFusionWeight (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ) : Prop :=
  (∀ c ∈ C, 0 ≤ α c) ∧ ∑ c ∈ C, α c = 1
theorem isFusionWeight_def (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ) :
    IsFusionWeight C α = ((∀ c ∈ C, 0 ≤ α c) ∧ ∑ c ∈ C, α c = 1) := by rfl
@[simp, grind =] theorem isFusionWeight_iff {C : Finset DescriptorChannel}
    {α : DescriptorChannel → ℝ} : IsFusionWeight C α ↔ (∀ c ∈ C, 0 ≤ α c) ∧ ∑ c ∈ C, α c = 1 :=
  by rfl

/-- For a single active channel $\{c_0\}$, fusion weights satisfy $\alpha_{c_0} = 1$. -/
theorem isFusionWeight_singleton_iff {c₀ : DescriptorChannel} {α : DescriptorChannel → ℝ} :
    IsFusionWeight {c₀} α ↔ α c₀ = 1 := by
  rw [isFusionWeight_iff, Finset.sum_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun c hc ↦ by rw [Finset.mem_singleton.mp hc, h]; norm_num, h⟩⟩

/-- Late-fusion class-probability prediction $\sum_{c \in \mathcal{C}} \alpha_c P_c(y \mid x)$. -/
def lateFusionProb {κ : Type*} (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ)
    (P : DescriptorChannel → κ → ℝ) (y : κ) : ℝ := ∑ c ∈ C, α c * P c y
theorem lateFusionProb_def {κ : Type*} (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ)
    (P : DescriptorChannel → κ → ℝ) (y : κ) : lateFusionProb C α P y = ∑ c ∈ C, α c * P c y :=
  by rfl
@[simp, grind =] theorem lateFusionProb_apply {κ : Type*} (C : Finset DescriptorChannel)
    (α : DescriptorChannel → ℝ) (P : DescriptorChannel → κ → ℝ) (y : κ) :
    lateFusionProb C α P y = ∑ c ∈ C, α c * P c y := by rfl

/-- Nonnegativity of `lateFusionProb` for fusion weights and nonnegative channel probabilities. -/
theorem lateFusionProb_nonneg {κ : Type*} {C : Finset DescriptorChannel}
    {α : DescriptorChannel → ℝ} {P : DescriptorChannel → κ → ℝ} (hα : IsFusionWeight C α)
    {y : κ} (hP : ∀ c ∈ C, 0 ≤ P c y) : 0 ≤ lateFusionProb C α P y :=
  Finset.sum_nonneg fun c hc ↦ mul_nonneg (hα.1 c hc) (hP c hc)

/-- Normalization of `lateFusionProb` over a finite class set $\kappa$: a convex combination of
per-channel probability distributions sums to $1$. -/
theorem sum_lateFusionProb_eq_one {κ : Type*} [Fintype κ] {C : Finset DescriptorChannel}
    {α : DescriptorChannel → ℝ} {P : DescriptorChannel → κ → ℝ} (hα : IsFusionWeight C α)
    (hP : ∀ c ∈ C, ∑ y : κ, P c y = 1) : ∑ y : κ, lateFusionProb C α P y = 1 := by
  simp_rw [lateFusionProb_apply]; rw [Finset.sum_comm]
  calc ∑ c ∈ C, ∑ y : κ, α c * P c y
      = ∑ c ∈ C, α c * ∑ y : κ, P c y :=
        Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum Finset.univ (P c) (α c)).symm
    _ = ∑ c ∈ C, α c := Finset.sum_congr rfl fun c hc ↦ by rw [hP c hc, mul_one]
    _ = 1 := hα.2

/-- Single-channel reduction: when $\mathcal{C} = \{c_0\}$ and `IsFusionWeight {c₀} α` holds,
`α c₀ = 1` and `lateFusionProb {c₀} α P = P c₀`. -/
theorem lateFusionProb_singleton {κ : Type*} {c₀ : DescriptorChannel} {α : DescriptorChannel → ℝ}
    (hα : IsFusionWeight {c₀} α) (P : DescriptorChannel → κ → ℝ) :
    α c₀ = 1 ∧ lateFusionProb {c₀} α P = P c₀ := by
  have hc₀ : α c₀ = 1 := isFusionWeight_singleton_iff.mp hα
  exact ⟨hc₀, funext fun y ↦ by rw [lateFusionProb_apply, Finset.sum_singleton, hc₀, one_mul]⟩

/-- Uniform channel-fusion weight $\alpha_c = 1 / |\mathcal{C}|$. -/
noncomputable def uniformFusionWeight (C : Finset DescriptorChannel) (_ : DescriptorChannel) : ℝ :=
  1 / (C.card : ℝ)
theorem uniformFusionWeight_def (C : Finset DescriptorChannel) (c : DescriptorChannel) :
    uniformFusionWeight C c = 1 / (C.card : ℝ) := by rfl
@[simp, grind =] theorem uniformFusionWeight_apply (C : Finset DescriptorChannel)
    (c : DescriptorChannel) : uniformFusionWeight C c = 1 / (C.card : ℝ) := by rfl

/-- On any nonempty active channel set $\mathcal{C}$, `uniformFusionWeight C` is a fusion weight. -/
theorem isFusionWeight_uniformFusionWeight {C : Finset DescriptorChannel} (hC : C.Nonempty) :
    IsFusionWeight C (uniformFusionWeight C) := by
  refine ⟨fun _ _ ↦ by rw [uniformFusionWeight_apply]; positivity, ?_⟩
  rw [Finset.sum_congr rfl fun c _ ↦ uniformFusionWeight_apply C c, Finset.sum_const,
    nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne')]

/-- Squared $\ell^2$ deviation $\sum_{c \in \mathcal{C}} (\alpha_c - 1 / |\mathcal{C}|)^2$ from
uniform weighting used for deterministic tie-breaking. -/
noncomputable def fusionUniformDeviation (C : Finset DescriptorChannel)
    (α : DescriptorChannel → ℝ) : ℝ := ∑ c ∈ C, (α c - 1 / (C.card : ℝ)) ^ 2
theorem fusionUniformDeviation_def (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ) :
    fusionUniformDeviation C α = ∑ c ∈ C, (α c - 1 / (C.card : ℝ)) ^ 2 := by rfl

/-- Nonnegativity of `fusionUniformDeviation`. -/
theorem fusionUniformDeviation_nonneg (C : Finset DescriptorChannel) (α : DescriptorChannel → ℝ) :
    0 ≤ fusionUniformDeviation C α := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Unique global minimum `0` of `fusionUniformDeviation` at uniform weights on $\mathcal{C}$. -/
@[simp] theorem fusionUniformDeviation_eq_zero_iff (C : Finset DescriptorChannel)
    (α : DescriptorChannel → ℝ) :
    fusionUniformDeviation C α = 0 ↔ ∀ c ∈ C, α c = 1 / (C.card : ℝ) := by
  rw [fusionUniformDeviation_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h c hc ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h c hc)),
    fun h c hc ↦ by rw [h c hc, sub_self, sq, zero_mul]⟩

/-- Channel-permutation invariance of `lateFusionProb` and `fusionUniformDeviation`. -/
theorem lateFusionProb_and_deviation_perm_invariant {κ : Type*}
    (σ : Equiv.Perm DescriptorChannel) (C : Finset DescriptorChannel)
    (α : DescriptorChannel → ℝ) (P : DescriptorChannel → κ → ℝ) :
    lateFusionProb (C.map σ.toEmbedding) (α ∘ σ.symm) (P ∘ σ.symm) = lateFusionProb C α P ∧
      fusionUniformDeviation (C.map σ.toEmbedding) (α ∘ σ.symm) = fusionUniformDeviation C α :=
  ⟨funext fun _ ↦ by simp [lateFusionProb_apply], by simp [fusionUniformDeviation_def]⟩

/-! ### Appendix D — Algorithm A1, Steps 1–3: Empirical quantile and skeleton point cloud -/

/-- Empirical $\alpha$-quantile $q_\alpha = \min\{q \in \mathbb{R} : |\{x \in G : f(x) \le q\}|
\ge \alpha |G|\}$ of $f$ over a finite sample set $G$. -/
def IsEmpiricalQuantile {X : Type*} (G : Finset X) (f : X → ℝ) (α qα : ℝ) : Prop :=
  α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ qα).card : ℝ) ∧
    ∀ q : ℝ, α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ q).card : ℝ) → qα ≤ q
theorem isEmpiricalQuantile_def {X : Type*} (G : Finset X) (f : X → ℝ) (α qα : ℝ) :
    IsEmpiricalQuantile G f α qα = (α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ qα).card : ℝ) ∧
      ∀ q : ℝ, α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ q).card : ℝ) → qα ≤ q) := by rfl
@[simp, grind =] theorem isEmpiricalQuantile_iff {X : Type*} {G : Finset X} {f : X → ℝ}
    {α qα : ℝ} : IsEmpiricalQuantile G f α qα ↔
      α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ qα).card : ℝ) ∧
        ∀ q : ℝ, α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ q).card : ℝ) → qα ≤ q := by rfl

/-- Uniqueness of the empirical $\alpha$-quantile $q_\alpha$. -/
theorem IsEmpiricalQuantile.unique {X : Type*} {G : Finset X} {f : X → ℝ} {α q₁ q₂ : ℝ}
    (h₁ : IsEmpiricalQuantile G f α q₁) (h₂ : IsEmpiricalQuantile G f α q₂) : q₁ = q₂ :=
  le_antisymm (h₁.2 q₂ h₂.1) (h₂.2 q₁ h₁.1)

/-- Existence of an empirical $\alpha$-quantile $q_\alpha$ for every nonempty finite grid $G$ and
quantile level $\alpha \in (0, 1)$. -/
theorem exists_isEmpiricalQuantile {X : Type*} {G : Finset X} (hG : G.Nonempty) (f : X → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ∃ qα : ℝ, IsEmpiricalQuantile G f α qα := by
  classical
  let V : Finset ℝ := G.image f
  have hV : V.Nonempty := hG.image f
  let Vge : Finset ℝ :=
    V.filter fun v ↦ α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ v).card : ℝ)
  have hVge : Vge.Nonempty := by
    refine ⟨V.max' hV, Finset.mem_filter.mpr ⟨Finset.max'_mem V hV, ?_⟩⟩
    rw [Finset.filter_eq_self.mpr fun x hx ↦
      Finset.le_max' V (f x) (Finset.mem_image_of_mem f hx)]
    nlinarith [hα.2, show (0 : ℝ) ≤ G.card by positivity]
  refine ⟨Vge.min' hVge, (Finset.mem_filter.mp (Finset.min'_mem Vge hVge)).2, fun q hq ↦ ?_⟩
  let Sq : Finset X := G.filter fun x ↦ f x ≤ q
  have hSq : Sq.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos hα.1 (Nat.cast_pos.mpr hG.card_pos)) hq))
  let v₀ : ℝ := (Sq.image f).max' (hSq.image f)
  have hv₀_le_q : v₀ ≤ q := Finset.max'_le (Sq.image f) (hSq.image f) q fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
  have hv₀_mem_V : v₀ ∈ V :=
    Finset.image_subset_image (Finset.filter_subset _ G) (Finset.max'_mem _ (hSq.image f))
  have hv₀_ge : α * (G.card : ℝ) ≤ ((G.filter fun x ↦ f x ≤ v₀).card : ℝ) :=
    hq.trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1,
        Finset.le_max' (Sq.image f) (f x) (Finset.mem_image_of_mem f hx)⟩))
  exact (Finset.min'_le Vge v₀ (Finset.mem_filter.mpr ⟨hv₀_mem_V, hv₀_ge⟩)).trans hv₀_le_q

/-- Discrete skeleton point cloud $\mathcal{P}_{\mathrm{skel}} = \{x \in \mathcal{G}_S :
(\nabla \cdot \eta)(x) \le q_\alpha\}$. -/
noncomputable def skeletonPointCloud {d : ℕ} (G : Finset (Euc d)) (φξ : Euc d → ℝ)
    (qα : ℝ) : Finset (Euc d) := G.filter fun x ↦ skeletonChannel φξ x ≤ qα
theorem skeletonPointCloud_def {d : ℕ} (G : Finset (Euc d)) (φξ : Euc d → ℝ) (qα : ℝ) :
    skeletonPointCloud G φξ qα = G.filter fun x ↦ skeletonChannel φξ x ≤ qα := by rfl
@[simp, grind =] theorem mem_skeletonPointCloud_iff {d : ℕ} {G : Finset (Euc d)} {φξ : Euc d → ℝ}
    {qα : ℝ} {x : Euc d} : x ∈ skeletonPointCloud G φξ qα ↔ x ∈ G ∧ skeletonChannel φξ x ≤ qα :=
  Finset.mem_filter

/-- Every point of `skeletonPointCloud G φξ qα` belongs to the sample grid `G`. -/
theorem skeletonPointCloud_subset {d : ℕ} (G : Finset (Euc d)) (φξ : Euc d → ℝ) (qα : ℝ) :
    skeletonPointCloud G φξ qα ⊆ G := Finset.filter_subset _ G

/-- Nonemptiness of $\mathcal{P}_{\mathrm{skel}}$ whenever $G$ is nonempty, $\alpha \in (0, 1)$,
and $q_\alpha$ is an empirical $\alpha$-quantile. -/
theorem skeletonPointCloud_nonempty {d : ℕ} {G : Finset (Euc d)} (hG : G.Nonempty)
    {φξ : Euc d → ℝ} {α qα : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : IsEmpiricalQuantile G (skeletonChannel φξ) α qα) :
    (skeletonPointCloud G φξ qα).Nonempty := by
  rw [skeletonPointCloud_def, Finset.nonempty_iff_ne_empty]; intro hemp
  have hpos : 0 < α * (G.card : ℝ) := mul_pos hα.1 (Nat.cast_pos.mpr hG.card_pos)
  have hle := hq.1; rw [hemp, Finset.card_empty, Nat.cast_zero] at hle; linarith

/-! ### Appendix D — Algorithm A1, Step 4: Centroid and PCA axis -/

/-- Sample centroid $\bar{x} = \frac{1}{|P|} \sum_{x \in P} x$ of a finite point cloud $P$. -/
noncomputable def pointCloudCentroid {d : ℕ} (P : Finset (Euc d)) : Euc d :=
  (P.card : ℝ)⁻¹ • ∑ x ∈ P, x
theorem pointCloudCentroid_def {d : ℕ} (P : Finset (Euc d)) :
    pointCloudCentroid P = (P.card : ℝ)⁻¹ • ∑ x ∈ P, x := by rfl

/-- Centered displacements $x - \bar{x}$ of a nonempty finite point cloud sum to zero. -/
theorem sum_sub_pointCloudCentroid_eq_zero {d : ℕ} {P : Finset (Euc d)} (hP : P.Nonempty) :
    ∑ x ∈ P, (x - pointCloudCentroid P) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, pointCloudCentroid_def,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP.card_pos.ne'), one_smul, sub_self]

/-- Empirical directional variance $\sum_{x \in P} \langle x - \bar{x}, v \rangle^2$. -/
noncomputable def pcaDirectionalVariance {d : ℕ} (P : Finset (Euc d)) (v : Euc d) : ℝ :=
  ∑ x ∈ P, ⟪x - pointCloudCentroid P, v⟫_ℝ ^ 2
theorem pcaDirectionalVariance_def {d : ℕ} (P : Finset (Euc d)) (v : Euc d) :
    pcaDirectionalVariance P v = ∑ x ∈ P, ⟪x - pointCloudCentroid P, v⟫_ℝ ^ 2 := by rfl
@[simp, grind =] theorem pcaDirectionalVariance_apply {d : ℕ} (P : Finset (Euc d)) (v : Euc d) :
    pcaDirectionalVariance P v = ∑ x ∈ P, ⟪x - pointCloudCentroid P, v⟫_ℝ ^ 2 := by rfl

/-- Nonnegativity of `pcaDirectionalVariance`. -/
theorem pcaDirectionalVariance_nonneg {d : ℕ} (P : Finset (Euc d)) (v : Euc d) :
    0 ≤ pcaDirectionalVariance P v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Unnormalized empirical covariance operator
$\Sigma_P(v) = \sum_{x \in P} \langle x - \bar{x}, v \rangle (x - \bar{x})$. -/
noncomputable def pcaCovarianceMap {d : ℕ} (P : Finset (Euc d)) : Euc d →L[ℝ] Euc d :=
  ∑ x ∈ P, ContinuousLinearMap.smulRight (innerSL ℝ (x - pointCloudCentroid P))
    (x - pointCloudCentroid P)
theorem pcaCovarianceMap_def {d : ℕ} (P : Finset (Euc d)) :
    pcaCovarianceMap P = ∑ x ∈ P, ContinuousLinearMap.smulRight
      (innerSL ℝ (x - pointCloudCentroid P)) (x - pointCloudCentroid P) := by rfl
@[simp] theorem pcaCovarianceMap_apply {d : ℕ} (P : Finset (Euc d)) (v : Euc d) :
    pcaCovarianceMap P v =
      ∑ x ∈ P, ⟪x - pointCloudCentroid P, v⟫_ℝ • (x - pointCloudCentroid P) := by
  rw [pcaCovarianceMap_def, sum_apply]; rfl

/-- Symmetry of `pcaCovarianceMap P` and quadratic-form identity
$\langle \Sigma_P v, v \rangle = \mathrm{pcaDirectionalVariance}(P, v)$. -/
theorem inner_pcaCovarianceMap {d : ℕ} (P : Finset (Euc d)) (u v : Euc d) :
    ⟪pcaCovarianceMap P u, v⟫_ℝ = ⟪u, pcaCovarianceMap P v⟫_ℝ ∧
      ⟪pcaCovarianceMap P v, v⟫_ℝ = pcaDirectionalVariance P v := by
  refine ⟨?_, ?_⟩
  · rw [pcaCovarianceMap_apply, pcaCovarianceMap_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u (x - pointCloudCentroid P), mul_comm]
  · rw [pcaCovarianceMap_apply, sum_inner, pcaDirectionalVariance_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, sq]

/-- First principal axis predicate: $v_1 \in \partial B_r$ maximizes `pcaDirectionalVariance P`. -/
def IsFirstPrincipalAxis {d : ℕ} (P : Finset (Euc d)) (v₁ : Euc d) : Prop :=
  v₁ ∈ refSphere d ∧ ∀ v ∈ refSphere d, pcaDirectionalVariance P v ≤ pcaDirectionalVariance P v₁
theorem isFirstPrincipalAxis_def {d : ℕ} (P : Finset (Euc d)) (v₁ : Euc d) :
    IsFirstPrincipalAxis P v₁ = (v₁ ∈ refSphere d ∧
      ∀ v ∈ refSphere d, pcaDirectionalVariance P v ≤ pcaDirectionalVariance P v₁) := by rfl
@[simp, grind =] theorem isFirstPrincipalAxis_iff {d : ℕ} {P : Finset (Euc d)} {v₁ : Euc d} :
    IsFirstPrincipalAxis P v₁ ↔ v₁ ∈ refSphere d ∧
      ∀ v ∈ refSphere d, pcaDirectionalVariance P v ≤ pcaDirectionalVariance P v₁ := by rfl

/-- Existence of a unit first principal axis $v_1 \in \partial B_r$ for $d \ge 1$. -/
theorem exists_isFirstPrincipalAxis {d : ℕ} (hd : 1 ≤ d) (P : Finset (Euc d)) :
    ∃ v₁ : Euc d, IsFirstPrincipalAxis P v₁ := by
  have hne : (refSphere d).Nonempty := ⟨EuclideanGeometry.stdBasisVec ⟨0, hd⟩,
    mem_refSphere_iff.mpr (EuclideanGeometry.norm_stdBasisVec ⟨0, hd⟩)⟩
  have hcomp : IsCompact (refSphere d) := refSphere_def d ▸ isCompact_sphere (0 : Euc d) 1
  have hcont : Continuous (pcaDirectionalVariance P) := by
    rw [funext (pcaDirectionalVariance_apply P)]; fun_prop
  obtain ⟨v₁, hv₁_mem, hv₁_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨v₁, hv₁_mem, fun v hv ↦ hv₁_max hv⟩

/-- Centered scalar projection coordinate $t(x) = \langle x - \bar{x}, v_1 \rangle$. -/
noncomputable def pcaScalarCoord {d : ℕ} (P : Finset (Euc d)) (v₁ x : Euc d) : ℝ :=
  ⟪x - pointCloudCentroid P, v₁⟫_ℝ
theorem pcaScalarCoord_def {d : ℕ} (P : Finset (Euc d)) (v₁ x : Euc d) :
    pcaScalarCoord P v₁ x = ⟪x - pointCloudCentroid P, v₁⟫_ℝ := by rfl
@[simp, grind =] theorem pcaScalarCoord_apply {d : ℕ} (P : Finset (Euc d)) (v₁ x : Euc d) :
    pcaScalarCoord P v₁ x = ⟪x - pointCloudCentroid P, v₁⟫_ℝ := by rfl

/-- Centered scalar coordinates sum to zero and their squares sum to `pcaDirectionalVariance`. -/
theorem sum_pcaScalarCoord_and_sq {d : ℕ} {P : Finset (Euc d)} (hP : P.Nonempty) (v₁ : Euc d) :
    ∑ x ∈ P, pcaScalarCoord P v₁ x = 0 ∧
      ∑ x ∈ P, (pcaScalarCoord P v₁ x) ^ 2 = pcaDirectionalVariance P v₁ := by
  refine ⟨?_, by rfl⟩
  simp_rw [pcaScalarCoord_apply]; rw [← sum_inner, sum_sub_pointCloudCentroid_eq_zero hP,
    inner_zero_left]

/-- Every finite skeleton point cloud $P$ admits an enumeration ordered monotonically by
`pcaScalarCoord P v₁`. -/
theorem exists_pcaOrderedEnumeration {d : ℕ} (P : Finset (Euc d)) (v₁ : Euc d) :
    ∃ xOrd : Fin P.card ≃ P, Monotone fun i : Fin P.card ↦ pcaScalarCoord P v₁ (xOrd i).1 := by
  let e₀ : Fin P.card ≃ P := P.equivFin.symm
  exact ⟨(Tuple.sort fun i ↦ pcaScalarCoord P v₁ (e₀ i).1).trans e₀,
    Tuple.monotone_sort fun i ↦ pcaScalarCoord P v₁ (e₀ i).1⟩

/-! ### Appendix D — Algorithm A1, Steps 5–13: Endpoint tangents and ray extension -/

/-- Unit secant tangent $\tau = (q - p) / \|q - p\|_2$ between consecutive centerline points. -/
noncomputable def endpointUnitTangent {d : ℕ} (p q : Euc d) : Euc d := ‖q - p‖⁻¹ • (q - p)
theorem endpointUnitTangent_def {d : ℕ} (p q : Euc d) :
    endpointUnitTangent p q = ‖q - p‖⁻¹ • (q - p) := by rfl
@[simp, grind =] theorem endpointUnitTangent_apply {d : ℕ} (p q : Euc d) :
    endpointUnitTangent p q = ‖q - p‖⁻¹ • (q - p) := by rfl

/-- For distinct points $p \neq q$, `endpointUnitTangent p q` has unit Euclidean norm. -/
theorem norm_endpointUnitTangent_eq_one {d : ℕ} {p q : Euc d} (hpq : p ≠ q) :
    ‖endpointUnitTangent p q‖ = 1 := by
  rw [endpointUnitTangent_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))]

/-- Left endpoint ray-extension iterate $\hat{x}_1^{(k)} = \hat{x}_1 - k h \tau_1$. -/
def rayExtendLeft {d : ℕ} (x₁ τ₁ : Euc d) (h : ℝ) (k : ℕ) : Euc d := x₁ - ((k : ℝ) * h) • τ₁
theorem rayExtendLeft_def {d : ℕ} (x₁ τ₁ : Euc d) (h : ℝ) (k : ℕ) :
    rayExtendLeft x₁ τ₁ h k = x₁ - ((k : ℝ) * h) • τ₁ := by rfl
@[simp, grind =] theorem rayExtendLeft_zero {d : ℕ} (x₁ τ₁ : Euc d) (h : ℝ) :
    rayExtendLeft x₁ τ₁ h 0 = x₁ := by simp [rayExtendLeft_def]

/-- Single-step update $\hat{x}_1^{(k+1)} = \hat{x}_1^{(k)} - h \tau_1$ of the left `while` loop. -/
theorem rayExtendLeft_succ {d : ℕ} (x₁ τ₁ : Euc d) (h : ℝ) (k : ℕ) :
    rayExtendLeft x₁ τ₁ h (k + 1) = rayExtendLeft x₁ τ₁ h k - h • τ₁ := by
  rw [rayExtendLeft_def, rayExtendLeft_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul,
    sub_sub]

/-- Right endpoint ray-extension iterate $\hat{x}_m^{(k)} = \hat{x}_m + k h \tau_m$. -/
def rayExtendRight {d : ℕ} (xm τm : Euc d) (h : ℝ) (k : ℕ) : Euc d := xm + ((k : ℝ) * h) • τm
theorem rayExtendRight_def {d : ℕ} (xm τm : Euc d) (h : ℝ) (k : ℕ) :
    rayExtendRight xm τm h k = xm + ((k : ℝ) * h) • τm := by rfl
@[simp, grind =] theorem rayExtendRight_zero {d : ℕ} (xm τm : Euc d) (h : ℝ) :
    rayExtendRight xm τm h 0 = xm := by simp [rayExtendRight_def]

/-- Single-step update $\hat{x}_m^{(k+1)} = \hat{x}_m^{(k)} + h \tau_m$ of the right `while`
loop. -/
theorem rayExtendRight_succ {d : ℕ} (xm τm : Euc d) (h : ℝ) (k : ℕ) :
    rayExtendRight xm τm h (k + 1) = rayExtendRight xm τm h k + h • τm := by
  rw [rayExtendRight_def, rayExtendRight_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_smul, add_assoc]

/-- Left ray extension along $\tau_1$ coincides with right ray extension along $-\tau_1$. -/
theorem rayExtendLeft_eq_rayExtendRight_neg {d : ℕ} (x₁ τ₁ : Euc d) (h : ℝ) (k : ℕ) :
    rayExtendLeft x₁ τ₁ h k = rayExtendRight x₁ (-τ₁) h k := by
  rw [rayExtendLeft_def, rayExtendRight_def, smul_neg, sub_eq_add_neg]

/-- **Termination of the boundary ray-extension loop**: if $\{x \in \mathbb{R}^d : \phi_\xi(x) >
0\}$ is bounded, $h > 0$, and $\tau \neq 0$, then $x_0 + k h \tau$ exits $\{\phi_\xi > 0\}$ in
finitely many steps $k \in \mathbb{N}$. -/
theorem exists_rayExtend_nonpos {d : ℕ} {φξ : Euc d → ℝ}
    (hbdd : Bornology.IsBounded {x : Euc d | 0 < φξ x}) (x₀ : Euc d) {τ : Euc d} (hτ : τ ≠ 0)
    {h : ℝ} (hh : 0 < h) : ∃ k : ℕ, φξ (x₀ + ((k : ℝ) * h) • τ) ≤ 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp hbdd
  have hhτ_pos : 0 < h * ‖τ‖ := mul_pos hh (norm_pos_iff.mpr hτ)
  obtain ⟨k, hk⟩ := exists_nat_gt ((max R 0 + ‖x₀‖) / (h * ‖τ‖))
  refine ⟨k, ?_⟩; by_contra hpos; push Not at hpos
  have hmem : ‖x₀ + ((k : ℝ) * h) • τ‖ ≤ R := mem_closedBall_zero_iff.mp (hR hpos)
  have hmul_gt : max R 0 + ‖x₀‖ < (k : ℝ) * (h * ‖τ‖) := (div_lt_iff₀ hhτ_pos).mp hk
  have hstep_norm : ‖((k : ℝ) * h) • τ‖ = (k : ℝ) * (h * ‖τ‖) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh.le), mul_assoc]
  have htri : ‖((k : ℝ) * h) • τ‖ ≤ ‖x₀ + ((k : ℝ) * h) • τ‖ + ‖x₀‖ := by
    simpa using norm_sub_le (x₀ + ((k : ℝ) * h) • τ) x₀
  linarith [le_max_left R 0]

/-- Exact minimal `while \phi_\xi > 0` stopping step via `Nat.find` along ray $x_0 + k h \tau$. -/
noncomputable def rayExtendSteps {d : ℕ} {φξ : Euc d → ℝ}
    (hbdd : Bornology.IsBounded {x : Euc d | 0 < φξ x}) (x₀ : Euc d) {τ : Euc d} (hτ : τ ≠ 0)
    {h : ℝ} (hh : 0 < h) : ℕ := by
  classical exact Nat.find (exists_rayExtend_nonpos hbdd x₀ hτ hh)

/-- `rayExtendSteps` satisfies $\phi_\xi \le 0$ at termination and $\phi_\xi > 0$ at every earlier
step, governing both `rayExtendRight` ($\tau = \tau_m$) and `rayExtendLeft` ($\tau = -\tau_1$). -/
theorem rayExtendSteps_spec {d : ℕ} {φξ : Euc d → ℝ}
    (hbdd : Bornology.IsBounded {x : Euc d | 0 < φξ x}) (x₀ : Euc d) {τ : Euc d} (hτ : τ ≠ 0)
    {h : ℝ} (hh : 0 < h) :
    φξ (x₀ + ((rayExtendSteps hbdd x₀ hτ hh : ℝ) * h) • τ) ≤ 0 ∧
      ∀ j < rayExtendSteps hbdd x₀ hτ hh, 0 < φξ (x₀ + ((j : ℝ) * h) • τ) := by
  classical
  have hex := exists_rayExtend_nonpos hbdd x₀ hτ hh
  exact ⟨by simpa only [rayExtendSteps] using Nat.find_spec hex,
    fun j hj ↦ not_le.mp (Nat.find_min hex hj)⟩

/-! ### Appendix D — Algorithm A1, Steps 14–15: Chord-length parameters and B-spline fitting -/

/-- Cumulative polygonal chord length $\sum_{j < i} \|\hat{x}_{j+1} - \hat{x}_j\|_2$. -/
noncomputable def cumChordLength {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) : ℝ :=
  ∑ j : Fin m, if j.1 < i.1 then ‖xHat j.succ - xHat j.castSucc‖ else 0
theorem cumChordLength_def {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) :
    cumChordLength xHat i =
      ∑ j : Fin m, if j.1 < i.1 then ‖xHat j.succ - xHat j.castSucc‖ else 0 := by rfl
@[simp] theorem cumChordLength_zero {d m : ℕ} (xHat : Fin (m + 1) → Euc d) :
    cumChordLength xHat 0 = 0 := by simp [cumChordLength_def]

/-- Incremental chord-length step identity along the centerline. -/
theorem cumChordLength_succ {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (j : Fin m) :
    cumChordLength xHat j.succ =
      cumChordLength xHat j.castSucc + ‖xHat j.succ - xHat j.castSucc‖ := by
  rw [cumChordLength_def, cumChordLength_def, ← Finset.sum_erase_add Finset.univ _
    (Finset.mem_univ j), ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∑ k ∈ Finset.univ.erase j,
        (if k.1 < j.succ.1 then ‖xHat k.succ - xHat k.castSucc‖ else 0) =
      ∑ k ∈ Finset.univ.erase j,
        (if k.1 < (j.castSucc).1 then ‖xHat k.succ - xHat k.castSucc‖ else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hne : k.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
      simp [Fin.val_succ, Fin.val_castSucc, show (k.1 < j.1 + 1 ↔ k.1 < j.1) by omega]
  rw [hrest]
  simp only [Fin.val_succ, Fin.val_castSucc, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
    lt_irrefl, add_zero]

/-- Nonnegativity of `cumChordLength`. -/
theorem cumChordLength_nonneg {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) :
    0 ≤ cumChordLength xHat i := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Monotonicity of cumulative chord length along the centerline index `i`. -/
theorem monotone_cumChordLength {d m : ℕ} (xHat : Fin (m + 1) → Euc d) :
    Monotone (cumChordLength xHat) := by
  intro i₁ i₂ hle; rw [cumChordLength_def, cumChordLength_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j.1 < i₁.1
  · have hj₂ : j.1 < i₂.1 := lt_of_lt_of_le hj hle; simp [hj, hj₂]
  · simp only [hj, ↓reduceIte]; split_ifs <;> positivity

/-- Total chord length is strictly positive iff at least one adjacent segment is non-degenerate. -/
theorem cumChordLength_last_pos_iff {d m : ℕ} (xHat : Fin (m + 1) → Euc d) :
    0 < cumChordLength xHat (Fin.last m) ↔ ∃ j : Fin m, xHat j.succ ≠ xHat j.castSucc := by
  have hall : cumChordLength xHat (Fin.last m) =
      ∑ j : Fin m, ‖xHat j.succ - xHat j.castSucc‖ := by
    rw [cumChordLength_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hall, Finset.sum_pos_iff_of_nonneg fun _ _ ↦ norm_nonneg _]; simp [sub_ne_zero]

/-- Normalized chord-length parameter $s_i \in [0, 1]$ of an extended discrete centerline. -/
noncomputable def chordLengthParam {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) : ℝ :=
  cumChordLength xHat i / cumChordLength xHat (Fin.last m)
theorem chordLengthParam_def {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) :
    chordLengthParam xHat i = cumChordLength xHat i / cumChordLength xHat (Fin.last m) := by rfl
@[simp] theorem chordLengthParam_zero {d m : ℕ} (xHat : Fin (m + 1) → Euc d) :
    chordLengthParam xHat 0 = 0 := by rw [chordLengthParam_def, cumChordLength_zero, zero_div]

/-- When total chord length is strictly positive, the terminal chord-length parameter equals $1$. -/
theorem chordLengthParam_last {d m : ℕ} {xHat : Fin (m + 1) → Euc d}
    (hlen : 0 < cumChordLength xHat (Fin.last m)) :
    chordLengthParam xHat (Fin.last m) = 1 := by rw [chordLengthParam_def, div_self hlen.ne']

/-- Monotonicity of the normalized chord-length parameter `chordLengthParam xHat`. -/
theorem monotone_chordLengthParam {d m : ℕ} (xHat : Fin (m + 1) → Euc d) :
    Monotone (chordLengthParam xHat) :=
  fun _ _ hle ↦ div_le_div_of_nonneg_right (monotone_cumChordLength xHat hle)
    (cumChordLength_nonneg xHat (Fin.last m))

/-- Every chord-length parameter $s_i$ lies in the unit parameter interval $[0, 1]$. -/
theorem chordLengthParam_mem_Icc {d m : ℕ} (xHat : Fin (m + 1) → Euc d) (i : Fin (m + 1)) :
    chordLengthParam xHat i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [chordLengthParam_def, Set.mem_Icc]
  have hlast_nonneg := cumChordLength_nonneg xHat (Fin.last m)
  refine ⟨div_nonneg (cumChordLength_nonneg xHat i) hlast_nonneg, ?_⟩
  rcases eq_or_lt_of_le hlast_nonneg with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (monotone_cumChordLength xHat (Fin.le_last i))

/-- Clamped uniform B-spline curve $\gamma(s) = \sum_{j=0}^K B_{j,p}(s) P_j$ of degree $p$ with
$K + 1$ control points on $[0, 1]$. -/
noncomputable def bsplineCurve {d : ℕ} (K p : ℕ) (ctrl : Fin (K + 1) → Euc d) (s : ℝ) : Euc d :=
  ∑ j : Fin (K + 1),
    BSpline.clampedBasis (BSpline.clampedUniformKnot K p 0 1) p K j.1 s • ctrl j
theorem bsplineCurve_def {d : ℕ} (K p : ℕ) (ctrl : Fin (K + 1) → Euc d) (s : ℝ) :
    bsplineCurve K p ctrl s = ∑ j : Fin (K + 1),
      BSpline.clampedBasis (BSpline.clampedUniformKnot K p 0 1) p K j.1 s • ctrl j := by rfl
@[simp, grind =] theorem bsplineCurve_apply {d : ℕ} (K p : ℕ) (ctrl : Fin (K + 1) → Euc d) (s : ℝ) :
    bsplineCurve K p ctrl s = ∑ j : Fin (K + 1),
      BSpline.clampedBasis (BSpline.clampedUniformKnot K p 0 1) p K j.1 s • ctrl j := by rfl

/-- Partition-of-unity reproduction of constant control points on $[0, 1]$ whenever $p \le K$. -/
theorem bsplineCurve_const {d : ℕ} {K p : ℕ} (hpK : p ≤ K) (c : Euc d) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : bsplineCurve K p (fun _ ↦ c) s = c := by
  rw [bsplineCurve_apply, ← Finset.sum_smul,
    BSpline.sum_clampedBasis_clampedUniformKnot_eq_one hpK zero_lt_one hs, one_smul]

/-- Strong convex-hull property: for $p \le K$ and $s \in [0, 1]$, `bsplineCurve K p ctrl s` lies
in the convex hull of its control points. -/
theorem bsplineCurve_mem_convexHull {d : ℕ} {K p : ℕ} (hpK : p ≤ K)
    (ctrl : Fin (K + 1) → Euc d) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    bsplineCurve K p ctrl s ∈ convexHull ℝ (Set.range ctrl) := by
  rw [bsplineCurve_apply]
  refine (convex_convexHull ℝ (Set.range ctrl)).sum_mem
    (fun j _ ↦ BSpline.clampedBasis_nonneg
      (BSpline.monotone_clampedUniformKnot K p zero_le_one) p K j.1 s)
    (BSpline.sum_clampedBasis_clampedUniformKnot_eq_one hpK zero_lt_one hs)
    fun j _ ↦ subset_convexHull ℝ (Set.range ctrl) ⟨j, rfl⟩

/-- Least-squares B-spline centerline fitting objective
$\sum_{i=0}^m \|\hat{x}_i - \gamma(s_i)\|_2^2$. -/
noncomputable def bsplineFitLoss {d m : ℕ} (K p : ℕ) (xHat : Fin (m + 1) → Euc d)
    (s : Fin (m + 1) → ℝ) (ctrl : Fin (K + 1) → Euc d) : ℝ :=
  ∑ i : Fin (m + 1), ‖xHat i - bsplineCurve K p ctrl (s i)‖ ^ 2
theorem bsplineFitLoss_def {d m : ℕ} (K p : ℕ) (xHat : Fin (m + 1) → Euc d)
    (s : Fin (m + 1) → ℝ) (ctrl : Fin (K + 1) → Euc d) :
    bsplineFitLoss K p xHat s ctrl =
      ∑ i : Fin (m + 1), ‖xHat i - bsplineCurve K p ctrl (s i)‖ ^ 2 := by rfl

/-- Nonnegativity of `bsplineFitLoss`. -/
theorem bsplineFitLoss_nonneg {d m : ℕ} (K p : ℕ) (xHat : Fin (m + 1) → Euc d)
    (s : Fin (m + 1) → ℝ) (ctrl : Fin (K + 1) → Euc d) :
    0 ≤ bsplineFitLoss K p xHat s ctrl := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Global least-squares optimality predicate for clamped B-spline control points. -/
def IsBSplineLeastSquaresFit {d m : ℕ} (K p : ℕ) (xHat : Fin (m + 1) → Euc d)
    (s : Fin (m + 1) → ℝ) (ctrlOpt : Fin (K + 1) → Euc d) : Prop :=
  ∀ ctrl : Fin (K + 1) → Euc d,
    bsplineFitLoss K p xHat s ctrlOpt ≤ bsplineFitLoss K p xHat s ctrl
theorem isBSplineLeastSquaresFit_def {d m : ℕ} (K p : ℕ) (xHat : Fin (m + 1) → Euc d)
    (s : Fin (m + 1) → ℝ) (ctrlOpt : Fin (K + 1) → Euc d) :
    IsBSplineLeastSquaresFit K p xHat s ctrlOpt = ∀ ctrl : Fin (K + 1) → Euc d,
      bsplineFitLoss K p xHat s ctrlOpt ≤ bsplineFitLoss K p xHat s ctrl := by rfl
@[simp, grind =] theorem isBSplineLeastSquaresFit_iff {d m : ℕ} {K p : ℕ}
    {xHat : Fin (m + 1) → Euc d} {s : Fin (m + 1) → ℝ} {ctrlOpt : Fin (K + 1) → Euc d} :
    IsBSplineLeastSquaresFit K p xHat s ctrlOpt ↔ ∀ ctrl : Fin (K + 1) → Euc d,
      bsplineFitLoss K p xHat s ctrlOpt ≤ bsplineFitLoss K p xHat s ctrl := by rfl

/-- Existence of globally optimal least-squares B-spline control points $(P_0, \dots, P_K)$
minimizing $\sum_{i=0}^m \|\hat{x}_i - \sum_{j=0}^K B_{j,p}(s_i) P_j\|_2^2$. -/
theorem exists_bsplineLeastSquaresControlPoints {d m : ℕ} (K p : ℕ)
    (xHat : Fin (m + 1) → Euc d) (s : Fin (m + 1) → ℝ) :
    ∃ ctrlOpt : Fin (K + 1) → Euc d, IsBSplineLeastSquaresFit K p xHat s ctrlOpt := by
  let H := EuclideanSpace ℝ (Fin (m + 1) × Fin d)
  let ev : (Fin (K + 1) → Euc d) →ₗ[ℝ] H :=
    { toFun := fun ctrl ↦ WithLp.toLp 2 fun q : Fin (m + 1) × Fin d ↦
        bsplineCurve K p ctrl (s q.1) q.2
      map_add' := fun ctrl₁ ctrl₂ ↦ by
        ext q
        change bsplineCurve K p (ctrl₁ + ctrl₂) (s q.1) q.2 =
          bsplineCurve K p ctrl₁ (s q.1) q.2 + bsplineCurve K p ctrl₂ (s q.1) q.2
        simp [bsplineCurve_apply, Finset.sum_add_distrib]
      map_smul' := fun c ctrl ↦ by
        ext q
        change bsplineCurve K p (c • ctrl) (s q.1) q.2 = c * bsplineCurve K p ctrl (s q.1) q.2
        simp [bsplineCurve_apply, mul_left_comm, Finset.mul_sum] }
  let y : H := WithLp.toLp 2 fun q : Fin (m + 1) × Fin d ↦ xHat q.1 q.2
  have hloss : ∀ ctrl : Fin (K + 1) → Euc d, bsplineFitLoss K p xHat s ctrl = ‖y - ev ctrl‖ ^ 2 :=
    fun ctrl ↦ by
      rw [bsplineFitLoss_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun l _ ↦ by rfl
  let W : Submodule ℝ H := LinearMap.range ev
  have hfin : FiniteDimensional ℝ W := Module.Finite.range ev
  obtain ⟨_, ⟨ctrlOpt, rfl⟩, hmin⟩ :=
    W.isClosed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, W.zero_mem⟩ y
  refine ⟨ctrlOpt, fun ctrl ↦ ?_⟩
  rw [hloss ctrlOpt, hloss ctrl]
  have hdist : dist y (ev ctrlOpt) ≤ dist y (ev ctrl) :=
    hmin ▸ Metric.infDist_le_dist_of_mem ⟨ctrl, rfl⟩
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact sq_le_sq' (by linarith [norm_nonneg (y - ev ctrlOpt)]) hdist

end Papers.arxiv_2608_02306
