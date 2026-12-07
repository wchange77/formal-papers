module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13453.FunctionalMaps
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Orientation-Reversing Self-Symmetries, Spectral Eigenbases, and Wave Kernel Signature

This module formalizes orientation-reversing Riemannian self-symmetries, finite `L²`-orthonormal
Laplace–Beltrami eigenbases on compact boundaryless smooth Riemannian manifolds, their orthogonal
equivariance under Riemannian self-isometries, least-squares spectral functional map estimation
between manifold pairs, and the intrinsic symmetry invariance of the Wave Kernel Signature (WKS)
descriptor from Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling
Symmetry Issues in Shape Matching*, `arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.IsOrientationReversingSymmetry`,
  `Papers.arxiv_2204_13453.isOrientationReversingSymmetry_def`,
  `Papers.arxiv_2204_13453.isOrientationReversingSymmetry_iff`,
  `Papers.arxiv_2204_13453.IsOrientationReversingSymmetry.ne_id`,
  `Papers.arxiv_2204_13453.IsOrientationReversingSymmetry.exists_ne`,
  `Papers.arxiv_2204_13453.IsOrientationReversingSymmetry.exists_smoothFun_comp_ne`:
  pointwise orientation-reversing Riemannian self-isometries of an oriented smooth Riemannian
  manifold, non-triviality (`T ≠ id`, existence of a moved point), and existence of a smooth
  real-valued function not invariant under precomposition by `T`.
* `Papers.arxiv_2204_13453.SpectralEigenbasis`,
  `Papers.arxiv_2204_13453.SpectralEigenbasis.compIsometry`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix_mul_transpose`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix_transpose_mul`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix_comm_laplacian`,
  `Papers.arxiv_2204_13453.isometryEigenMatrix_comm_heatKernel`:
  finite `L²`-orthonormal Laplace–Beltrami eigenbases whose span exhausts each represented
  eigenspace, pullback transport along Riemannian isometries, and the orthogonal spectral
  representation matrix of a Riemannian self-isometry commuting with Laplacian and heat-kernel
  eigenvalue matrices.
* `Papers.arxiv_2204_13453.spectralProj`, `Papers.arxiv_2204_13453.spectralProj_comp_isometry`,
  `Papers.arxiv_2204_13453.spectralMulMat`,
  `Papers.arxiv_2204_13453.spectralMulMat_comp_isometry`,
  `Papers.arxiv_2204_13453.fmapBetween`, `Papers.arxiv_2204_13453.fmapBetween_comp_isometry`:
  spectral feature projections, descriptor multiplication operators, least-squares functional map
  estimation via `estimatedFunctionalMap`, and exact orthogonal conjugation equivariance under
  pulling back smooth features along Riemannian self-isometries.
* `Papers.arxiv_2204_13453.wksDescriptor`, `Papers.arxiv_2204_13453.wksDescriptor_of_pos`,
  `Papers.arxiv_2204_13453.wksDescriptor_nonneg`,
  `Papers.arxiv_2204_13453.wksDescriptor_le_sum_sq`,
  `Papers.arxiv_2204_13453.wksDescriptor_pos_of_exists_pos_eigval`,
  `Papers.arxiv_2204_13453.wksDescriptor_comp_isometry`:
  Wave Kernel Signature point descriptor summing over strictly positive Laplace–Beltrami
  eigenvalues `λ_a > 0` for positive bandwidth `σ > 0`, with nonnegativity, Gaussian envelope
  bound, strict positivity in the presence of an active positive mode, and exact invariance under
  Riemannian self-isometries.

## Source correspondence

* `2backg.tex` (Section 3.1, Theorem `\ref{thm:main}` setup):
  `IsOrientationReversingSymmetry`, `SpectralEigenbasis`, `spectralProj`, `spectralMulMat`,
  `fmapBetween`, `fmapBetween_comp_isometry` (together with geodesic distance preservation directly
  from `TauCeti.RiemannianIsometry.riemannianEDist_eq`).
* `7sup_theorems.tex` (Appendix A, proof of Theorem `\ref{thm:main}`
  equivariance mechanism): `isometryEigenMatrix`, `spectralProj_comp_isometry`,
  `spectralMulMat_comp_isometry`, `fmapBetween_comp_isometry`.
* `8sup_ablation.tex` (Appendix B.1, WKS descriptors as intrinsic
  input features): `wksDescriptor`, `wksDescriptor_nonneg`, `wksDescriptor_comp_isometry`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Real Topology

/-! ### 1. Orientation-Reversing Isometric Self-Symmetries -/

section OrientationSymmetry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]

/-- A Riemannian self-isometry `T` of an oriented Riemannian manifold `(M, g, o)` is an
orientation-reversing self-symmetry when `T` reverses `o` at every point of `M`. -/
def IsOrientationReversingSymmetry (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (T : TauCeti.RiemannianIsometry I I M M) : Prop :=
  ∀ x : M, o.IsOrientationReversingAt o T x

/-- Definitional unfolding of `IsOrientationReversingSymmetry`. -/
theorem isOrientationReversingSymmetry_def (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (T : TauCeti.RiemannianIsometry I I M M) :
    IsOrientationReversingSymmetry o T ↔ ∀ x : M, o.IsOrientationReversingAt o T x := by
  rfl

/-- Pointwise characterization of `IsOrientationReversingSymmetry`. -/
@[simp]
theorem isOrientationReversingSymmetry_iff (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (T : TauCeti.RiemannianIsometry I I M M) :
    IsOrientationReversingSymmetry o T ↔ ∀ x : M, o.IsOrientationReversingAt o T x := by
  rfl

/-- An orientation-reversing isometric self-symmetry on a nonempty manifold cannot be `id`. -/
theorem IsOrientationReversingSymmetry.ne_id [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin 2)} {T : TauCeti.RiemannianIsometry I I M M}
    (hT : IsOrientationReversingSymmetry o T) : (T : M → M) ≠ id := by
  intro hid
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [isOrientationReversingSymmetry_iff] at hT
  exact TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
    o o id x ⟨TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x, hid ▸ hT x⟩

/-- On a nonempty manifold, any orientation-reversing isometric self-symmetry moves at least one
point. -/
theorem IsOrientationReversingSymmetry.exists_ne [Nonempty M]
    {o : TauCeti.Manifold.Orientation I M (Fin 2)} {T : TauCeti.RiemannianIsometry I I M M}
    (hT : IsOrientationReversingSymmetry o T) : ∃ x : M, T x ≠ x := by
  by_contra hall
  push Not at hall
  exact hT.ne_id (funext hall)

/-- On a nonempty Hausdorff smooth manifold, any orientation-reversing isometric self-symmetry
fails to preserve at least one global smooth real-valued function. -/
theorem IsOrientationReversingSymmetry.exists_smoothFun_comp_ne [Nonempty M] [T2Space M]
    {o : TauCeti.Manifold.Orientation I M (Fin 2)} {T : TauCeti.RiemannianIsometry I I M M}
    (hT : IsOrientationReversingSymmetry o T) : ∃ f : C^∞⟮I, M; ℝ⟯, (f : M → ℝ) ∘ T ≠ f := by
  obtain ⟨x₀, hx₀⟩ := hT.exists_ne
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds hx₀.symm)
  refine ⟨⟨b, b.contMDiff⟩, fun hcomp ↦ ?_⟩
  have hval := congrFun hcomp x₀
  have hzero : b (T x₀) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hb hmem rfl
  have hone : b x₀ = 1 := b.one_of_dist_le (mem_chart_source H x₀) (by simp [b.rIn_pos.le])
  simp only [Function.comp_apply, ContMDiffMap.coeFn_mk, hzero, hone] at hval
  exact zero_ne_one hval

end OrientationSymmetry

/-! ### 2. Laplace–Beltrami Spectral Basis and Functional Map Operators -/

section SpectralBasis

/-- A finite `L²`-orthonormal Laplace–Beltrami eigenbasis of size `k` on a compact boundaryless
smooth Riemannian manifold `(M, g)` whose span exhausts each represented eigenspace. -/
structure SpectralEigenbasis {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] (k : ℕ) where
  /-- Laplace–Beltrami eigenvalues `λ_a` of the `k` basis modes. -/
  eigval : Fin k → ℝ
  /-- Nonnegativity `0 ≤ λ_a` of each Laplace–Beltrami eigenvalue. -/
  eigval_nonneg : ∀ a, 0 ≤ eigval a
  /-- Smooth Laplace–Beltrami eigenfunctions `φ_a` on `M`. -/
  eigfun : Fin k → C^∞⟮I, M; ℝ⟯
  /-- Pointwise Laplace–Beltrami eigenfunction equation `-Δ_g φ_a = λ_a φ_a`. -/
  isEigenfunction : ∀ a x,
    -TauCeti.Manifold.laplaceBeltrami I (eigfun a : M → ℝ) x = eigval a * eigfun a x
  /-- `L²` orthonormality with respect to `TauCeti.riemannianVolume I M`. -/
  orthonormal : ∀ a b,
    ∫ x, eigfun a x * eigfun b x ∂TauCeti.riemannianVolume I M = if a = b then 1 else 0
  /-- Completeness of the basis within each represented Laplace–Beltrami eigenspace. -/
  eigenspaceSpan : ∀ a (u : C^∞⟮I, M; ℝ⟯),
    (∀ x, -TauCeti.Manifold.laplaceBeltrami I (u : M → ℝ) x = eigval a * u x) →
    ∃ c : Fin k → ℝ, (∀ b, eigval b ≠ eigval a → c b = 0) ∧
      ∀ x, u x = ∑ b, c b * eigfun b x

section SingleManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] {k : ℕ}

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private lemma integrable_smooth_mul (f g : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x ↦ f x * g x) (TauCeti.riemannianVolume I M) :=
  ((map_continuous f).mul (map_continuous g)).integrable_of_compactSpace

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private lemma integrable_smooth_mul_three (f g h : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun x ↦ f x * (g x * h x)) (TauCeti.riemannianVolume I M) :=
  ((map_continuous f).mul ((map_continuous g).mul (map_continuous h))).integrable_of_compactSpace

/-- Transport a `SpectralEigenbasis` along a Riemannian isometry `Φ : M ≃ N`. -/
def SpectralEigenbasis.compIsometry (B : SpectralEigenbasis I M k)
    {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [J.Boundaryless] [T2Space N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
    [Bundle.RiemannianBundle (TangentSpace J : N → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace J : N → Type _)]
    [IsContMDiffRiemannianBundle J ∞ E (TangentSpace J : N → Type _)]
    (Φ : TauCeti.RiemannianIsometry I J M N) : SpectralEigenbasis J N k where
  eigval := B.eigval
  eigval_nonneg := B.eigval_nonneg
  eigfun a := (B.eigfun a).comp Φ.symm.toContMDiffMap
  isEigenfunction a y := by
    have hcomp : ((B.eigfun a).comp Φ.symm.toContMDiffMap : N → ℝ) =
        (B.eigfun a : M → ℝ) ∘ Φ.symm := rfl
    rw [hcomp, Φ.symm.laplaceBeltrami_comp ((B.eigfun a).contMDiff.of_le (by simp) |>.contMDiffAt)]
    exact B.isEigenfunction a (Φ.symm y)
  orthonormal a b :=
    (Φ.symm.measurePreserving_riemannianVolume.integral_comp
      Φ.symm.toDiffeomorph.toHomeomorph.measurableEmbedding
      (fun y ↦ B.eigfun a y * B.eigfun b y)).trans (B.orthonormal a b)
  eigenspaceSpan a u hu := by
    let uM : C^∞⟮I, M; ℝ⟯ := u.comp Φ.toContMDiffMap
    have huM : ∀ x, -TauCeti.Manifold.laplaceBeltrami I (uM : M → ℝ) x = B.eigval a * uM x :=
      fun x ↦ by
        have hcomp : (uM : M → ℝ) = (u : N → ℝ) ∘ Φ := rfl
        rw [hcomp, Φ.laplaceBeltrami_comp (u.contMDiff.of_le (by simp) |>.contMDiffAt)]
        exact hu (Φ x)
    obtain ⟨c, hc0, hcexp⟩ := B.eigenspaceSpan a uM huM
    refine ⟨c, hc0, fun y ↦ ?_⟩
    have hy := hcexp (Φ.symm y)
    have hval : uM (Φ.symm y) = u y := by
      change u (Φ (Φ.symm y)) = u y
      rw [Φ.apply_symm_apply]
    rwa [hval] at hy

/-- Eigenvalues of `B.compIsometry Φ` coincide with those of `B`. -/
@[simp]
theorem SpectralEigenbasis.compIsometry_eigval (B : SpectralEigenbasis I M k)
    {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [J.Boundaryless] [T2Space N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
    [Bundle.RiemannianBundle (TangentSpace J : N → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace J : N → Type _)]
    [IsContMDiffRiemannianBundle J ∞ E (TangentSpace J : N → Type _)]
    (Φ : TauCeti.RiemannianIsometry I J M N) (a : Fin k) :
    (B.compIsometry Φ).eigval a = B.eigval a := by
  rfl

/-- Eigenfunctions of `B.compIsometry Φ` evaluate by precomposition with `Φ.symm`. -/
@[simp]
theorem SpectralEigenbasis.compIsometry_eigfun_apply (B : SpectralEigenbasis I M k)
    {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [J.Boundaryless] [T2Space N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
    [Bundle.RiemannianBundle (TangentSpace J : N → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace J : N → Type _)]
    [IsContMDiffRiemannianBundle J ∞ E (TangentSpace J : N → Type _)]
    (Φ : TauCeti.RiemannianIsometry I J M N) (a : Fin k) (y : N) :
    (B.compIsometry Φ).eigfun a y = B.eigfun a (Φ.symm y) := by
  rfl

/-- Orthogonal matrix representing the pullback action of a self-isometry `T` on `B`. -/
def isometryEigenMatrix (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ ∫ x, B.eigfun a (T x) * B.eigfun b x ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `isometryEigenMatrix`. -/
theorem isometryEigenMatrix_def (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) :
    isometryEigenMatrix B T =
      Matrix.of fun a b ↦ ∫ x, B.eigfun a (T x) * B.eigfun b x ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Entrywise evaluation of `isometryEigenMatrix`. -/
@[simp]
theorem isometryEigenMatrix_apply (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (a b : Fin k) :
    isometryEigenMatrix B T a b =
      ∫ x, B.eigfun a (T x) * B.eigfun b x ∂TauCeti.riemannianVolume I M := by
  rfl

private lemma eigfun_comp_isometry_expansion (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (a : Fin k) :
    (∀ b, B.eigval b ≠ B.eigval a → isometryEigenMatrix B T a b = 0) ∧
      ∀ x, B.eigfun a (T x) = ∑ b, isometryEigenMatrix B T a b * B.eigfun b x := by
  let u : C^∞⟮I, M; ℝ⟯ := (B.eigfun a).comp T.toContMDiffMap
  have hu : ∀ x, -TauCeti.Manifold.laplaceBeltrami I (u : M → ℝ) x = B.eigval a * u x := fun x ↦ by
    have hcomp : (u : M → ℝ) = (B.eigfun a : M → ℝ) ∘ T := rfl
    rw [hcomp, T.laplaceBeltrami_comp ((B.eigfun a).contMDiff.of_le (by simp) |>.contMDiffAt)]
    exact B.isEigenfunction a (T x)
  obtain ⟨c, hc0, hcexp⟩ := B.eigenspaceSpan a u hu
  have hc_eq : ∀ b, isometryEigenMatrix B T a b = c b := fun b ↦ by
    rw [isometryEigenMatrix_apply]
    have hpt : ∀ x, B.eigfun a (T x) * B.eigfun b x =
        ∑ d, c d * (B.eigfun d x * B.eigfun b x) := fun x ↦ by
      rw [show B.eigfun a (T x) = ∑ d, c d * B.eigfun d x from hcexp x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ fun d _ ↦ (integrable_smooth_mul (B.eigfun d) (B.eigfun b)).const_mul _]
    simp_rw [integral_const_mul, B.orthonormal, mul_ite, mul_one, mul_zero]
    simp
  refine ⟨fun b hb ↦ (hc_eq b).trans (hc0 b hb), fun x ↦ ?_⟩
  change u x = _
  rw [hcexp x]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hc_eq b]

/-- Entry `(a, b)` of `isometryEigenMatrix B T` vanishes whenever `B.eigval b ≠ B.eigval a`. -/
theorem isometryEigenMatrix_eq_zero_of_eigval_ne (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) {a b : Fin k} (h : B.eigval b ≠ B.eigval a) :
    isometryEigenMatrix B T a b = 0 :=
  (eigfun_comp_isometry_expansion B T a).1 b h

/-- Expansion of `B.eigfun a ∘ T` in the eigenbasis `B.eigfun`. -/
theorem eigfun_comp_isometry_eq_sum (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (a : Fin k) (x : M) :
    B.eigfun a (T x) = ∑ b, isometryEigenMatrix B T a b * B.eigfun b x :=
  (eigfun_comp_isometry_expansion B T a).2 x

/-- The matrix `isometryEigenMatrix B T` satisfies `O * Oᵀ = 1`. -/
theorem isometryEigenMatrix_mul_transpose (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) :
    isometryEigenMatrix B T * (isometryEigenMatrix B T)ᵀ = 1 := by
  have hmp := T.measurePreserving_riemannianVolume
  have hemb := T.toDiffeomorph.toHomeomorph.measurableEmbedding
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 := (hmp.integral_comp hemb (fun y ↦ B.eigfun a y * B.eigfun b y)).trans
    (B.orthonormal a b)
  have hpt : ∀ x, B.eigfun a (T x) * B.eigfun b (T x) =
      ∑ d, ∑ e, (isometryEigenMatrix B T a d * isometryEigenMatrix B T b e) *
        (B.eigfun d x * B.eigfun e x) := fun x ↦ by
    rw [eigfun_comp_isometry_eq_sum B T a x, eigfun_comp_isometry_eq_sum B T b x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [← h1, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun d _ ↦ integrable_finsetSum _ fun e _ ↦
      (integrable_smooth_mul (B.eigfun d) (B.eigfun e)).const_mul _]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_finsetSum _ fun e _ ↦
    (integrable_smooth_mul (B.eigfun d) (B.eigfun e)).const_mul _]
  simp_rw [integral_const_mul, B.orthonormal, mul_ite, mul_one, mul_zero]
  simp

/-- The matrix `isometryEigenMatrix B T` satisfies `Oᵀ * O = 1`. -/
theorem isometryEigenMatrix_transpose_mul (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) :
    (isometryEigenMatrix B T)ᵀ * isometryEigenMatrix B T = 1 :=
  mul_eq_one_comm.mp (isometryEigenMatrix_mul_transpose B T)

/-- `isometryEigenMatrix B T` belongs to the orthogonal group `Matrix.orthogonalGroup (Fin k) ℝ`. -/
theorem isometryEigenMatrix_mem_orthogonalGroup (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) :
    isometryEigenMatrix B T ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isometryEigenMatrix_mul_transpose B T

/-- Inverse expansion expressing `B.eigfun b` in terms of `B.eigfun a ∘ T`. -/
theorem eigfun_eq_sum_isometryEigenMatrix (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (b : Fin k) (x : M) :
    B.eigfun b x = ∑ a, isometryEigenMatrix B T a b * B.eigfun a (T x) := by
  have hO := isometryEigenMatrix_transpose_mul B T
  calc B.eigfun b x
      = ∑ d, ((isometryEigenMatrix B T)ᵀ * isometryEigenMatrix B T) b d * B.eigfun d x := by
        simp [hO, Matrix.one_apply]
    _ = ∑ a, ∑ d, isometryEigenMatrix B T a b * (isometryEigenMatrix B T a d * B.eigfun d x) := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ a, isometryEigenMatrix B T a b * B.eigfun a (T x) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.mul_sum, ← eigfun_comp_isometry_eq_sum B T a x]

/-- `isometryEigenMatrix B T` commutes with the diagonal Laplacian eigenvalue matrix. -/
theorem isometryEigenMatrix_comm_laplacian (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) :
    isometryEigenMatrix B T * Matrix.diagonal B.eigval =
      Matrix.diagonal B.eigval * isometryEigenMatrix B T := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne (B.eigval b) (B.eigval a) with h | h
  · rw [h, mul_comm]
  · rw [isometryEigenMatrix_eq_zero_of_eigval_ne B T h, zero_mul, mul_zero]

/-- `isometryEigenMatrix B T` commutes with the diagonal heat kernel matrix `exp(-t λ)`. -/
theorem isometryEigenMatrix_comm_heatKernel (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (t : ℝ) :
    isometryEigenMatrix B T * Matrix.diagonal (fun a ↦ Real.exp (-t * B.eigval a)) =
      Matrix.diagonal (fun a ↦ Real.exp (-t * B.eigval a)) * isometryEigenMatrix B T := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne (B.eigval b) (B.eigval a) with h | h
  · rw [h, mul_comm]
  · rw [isometryEigenMatrix_eq_zero_of_eigval_ne B T h, zero_mul, mul_zero]

/-- Spectral projection matrix of `d` smooth functions `F : Fin d → C^∞⟮I, M; ℝ⟯` onto `B`. -/
def spectralProj (B : SpectralEigenbasis I M k) {d : ℕ}
    (F : Fin d → C^∞⟮I, M; ℝ⟯) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun a j ↦ ∫ x, B.eigfun a x * F j x ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `spectralProj`. -/
theorem spectralProj_def (B : SpectralEigenbasis I M k) {d : ℕ} (F : Fin d → C^∞⟮I, M; ℝ⟯) :
    spectralProj B F =
      Matrix.of fun a j ↦ ∫ x, B.eigfun a x * F j x ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Entrywise evaluation of `spectralProj`. -/
@[simp]
theorem spectralProj_apply (B : SpectralEigenbasis I M k) {d : ℕ}
    (F : Fin d → C^∞⟮I, M; ℝ⟯) (a : Fin k) (j : Fin d) :
    spectralProj B F a j = ∫ x, B.eigfun a x * F j x ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Equivariance of `spectralProj` under pulling back features by a Riemannian self-isometry. -/
theorem spectralProj_comp_isometry (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) {d : ℕ} (F : Fin d → C^∞⟮I, M; ℝ⟯) :
    spectralProj B (fun j ↦ (F j).comp T.toContMDiffMap) =
      (isometryEigenMatrix B T)ᵀ * spectralProj B F := by
  have hmp := T.measurePreserving_riemannianVolume
  have hemb := T.toDiffeomorph.toHomeomorph.measurableEmbedding
  ext a j
  rw [spectralProj_apply, Matrix.mul_apply]
  have hpt : ∀ x, B.eigfun a x * ((F j).comp T.toContMDiffMap) x =
      ∑ b, isometryEigenMatrix B T b a * ((fun y ↦ B.eigfun b y * F j y) ∘ T) x := fun x ↦ by
    have hcomp : ((F j).comp T.toContMDiffMap) x = F j (T x) := rfl
    rw [hcomp, eigfun_eq_sum_isometryEigenMatrix B T a x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Function.comp_apply]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _ fun b _ ↦
    ((hmp.integrable_comp_emb hemb).mpr (integrable_smooth_mul (B.eigfun b) (F j))).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul]
  exact congrArg (isometryEigenMatrix B T b a * ·)
    (hmp.integral_comp hemb (fun y ↦ B.eigfun b y * F j y))

/-- Spectral multiplication matrix `M(f)` of a smooth descriptor `f : C^∞⟮I, M; ℝ⟯` in `B`. -/
def spectralMulMat (B : SpectralEigenbasis I M k) (f : C^∞⟮I, M; ℝ⟯) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b ↦ ∫ x, B.eigfun a x * (f x * B.eigfun b x) ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `spectralMulMat`. -/
theorem spectralMulMat_def (B : SpectralEigenbasis I M k) (f : C^∞⟮I, M; ℝ⟯) :
    spectralMulMat B f =
      Matrix.of fun a b ↦
        ∫ x, B.eigfun a x * (f x * B.eigfun b x) ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Entrywise evaluation of `spectralMulMat`. -/
@[simp]
theorem spectralMulMat_apply (B : SpectralEigenbasis I M k) (f : C^∞⟮I, M; ℝ⟯) (a b : Fin k) :
    spectralMulMat B f a b =
      ∫ x, B.eigfun a x * (f x * B.eigfun b x) ∂TauCeti.riemannianVolume I M := by
  rfl

/-- Conjugation equivariance of `spectralMulMat` under a Riemannian self-isometry. -/
theorem spectralMulMat_comp_isometry (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) (f : C^∞⟮I, M; ℝ⟯) :
    spectralMulMat B (f.comp T.toContMDiffMap) =
      (isometryEigenMatrix B T)ᵀ * spectralMulMat B f * isometryEigenMatrix B T := by
  have hmp := T.measurePreserving_riemannianVolume
  have hemb := T.toDiffeomorph.toHomeomorph.measurableEmbedding
  ext a b
  rw [spectralMulMat_apply, Matrix.mul_apply]
  have hpt : ∀ x, B.eigfun a x * ((f.comp T.toContMDiffMap) x * B.eigfun b x) =
      ∑ c, ∑ d, (isometryEigenMatrix B T c a * isometryEigenMatrix B T d b) *
        ((fun y ↦ B.eigfun c y * (f y * B.eigfun d y)) ∘ T) x := fun x ↦ by
    have hcomp : (f.comp T.toContMDiffMap) x = f (T x) := rfl
    rw [hcomp, eigfun_eq_sum_isometryEigenMatrix B T a x, eigfun_eq_sum_isometryEigenMatrix B T b x,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by simp only [Function.comp_apply]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      ((hmp.integrable_comp_emb hemb).mpr
        (integrable_smooth_mul_three (B.eigfun c) f (B.eigfun d))).const_mul _]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_finsetSum _ fun d _ ↦ ((hmp.integrable_comp_emb hemb).mpr
    (integrable_smooth_mul_three (B.eigfun c) f (B.eigfun d))).const_mul _]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, spectralMulMat_apply]
  have hint := hmp.integral_comp hemb (fun y ↦ B.eigfun c y * (f y * B.eigfun d y))
  change isometryEigenMatrix B T c a * isometryEigenMatrix B T d b *
      ∫ x, B.eigfun c (T x) * (f (T x) * B.eigfun d (T x)) ∂TauCeti.riemannianVolume I M = _
  rw [hint]
  ring

end SingleManifold

section TwoManifolds

variable {Eᵢ Hᵢ : Type*} [NormedAddCommGroup Eᵢ] [NormedSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
  [TopologicalSpace Hᵢ] {Iᵢ : ModelWithCorners ℝ Eᵢ Hᵢ} {Mᵢ : Type*} [TopologicalSpace Mᵢ]
  [ChartedSpace Hᵢ Mᵢ] [CompactSpace Mᵢ] [Iᵢ.Boundaryless] [T2Space Mᵢ] [IsManifold Iᵢ ∞ Mᵢ]
  [MeasurableSpace Mᵢ] [BorelSpace Mᵢ] [Bundle.RiemannianBundle (TangentSpace Iᵢ : Mᵢ → Type _)]
  [IsContinuousRiemannianBundle Eᵢ (TangentSpace Iᵢ : Mᵢ → Type _)]
  [IsContMDiffRiemannianBundle Iᵢ ∞ Eᵢ (TangentSpace Iᵢ : Mᵢ → Type _)]
  {Eⱼ Hⱼ : Type*} [NormedAddCommGroup Eⱼ] [NormedSpace ℝ Eⱼ] [FiniteDimensional ℝ Eⱼ]
  [TopologicalSpace Hⱼ] {Iⱼ : ModelWithCorners ℝ Eⱼ Hⱼ} {Mⱼ : Type*} [TopologicalSpace Mⱼ]
  [ChartedSpace Hⱼ Mⱼ] [CompactSpace Mⱼ] [Iⱼ.Boundaryless] [T2Space Mⱼ] [IsManifold Iⱼ ∞ Mⱼ]
  [MeasurableSpace Mⱼ] [BorelSpace Mⱼ] [Bundle.RiemannianBundle (TangentSpace Iⱼ : Mⱼ → Type _)]
  [IsContinuousRiemannianBundle Eⱼ (TangentSpace Iⱼ : Mⱼ → Type _)]
  [IsContMDiffRiemannianBundle Iⱼ ∞ Eⱼ (TangentSpace Iⱼ : Mⱼ → Type _)]

/-- Least-squares functional map `C_{ij} = (Φ_jᵀ F_j) (Φ_iᵀ F_i)⁺` estimated from smooth feature
families `Fᵢ` and `Fⱼ` via `estimatedFunctionalMap`. -/
def fmapBetween {k d : ℕ}
    (Bᵢ : SpectralEigenbasis Iᵢ Mᵢ k) (Bⱼ : SpectralEigenbasis Iⱼ Mⱼ k)
    (Fᵢ : Fin d → C^∞⟮Iᵢ, Mᵢ; ℝ⟯) (Fⱼ : Fin d → C^∞⟮Iⱼ, Mⱼ; ℝ⟯) :
    Matrix (Fin k) (Fin k) ℝ :=
  estimatedFunctionalMap (spectralProj Bⱼ Fⱼ) (spectralProj Bᵢ Fᵢ)

/-- Definitional unfolding of `fmapBetween` in terms of `estimatedFunctionalMap`. -/
theorem fmapBetween_def {k d : ℕ}
    (Bᵢ : SpectralEigenbasis Iᵢ Mᵢ k) (Bⱼ : SpectralEigenbasis Iⱼ Mⱼ k)
    (Fᵢ : Fin d → C^∞⟮Iᵢ, Mᵢ; ℝ⟯) (Fⱼ : Fin d → C^∞⟮Iⱼ, Mⱼ; ℝ⟯) :
    fmapBetween Bᵢ Bⱼ Fᵢ Fⱼ =
      estimatedFunctionalMap (spectralProj Bⱼ Fⱼ) (spectralProj Bᵢ Fᵢ) := by
  rfl

/-- Explicit Moore–Penrose product formula `fmapBetween Bᵢ Bⱼ Fᵢ Fⱼ = A_j * A_i.pinv` via
`Matrix.pinv`. -/
theorem fmapBetween_eq_mul_pinv {k d : ℕ}
    (Bᵢ : SpectralEigenbasis Iᵢ Mᵢ k) (Bⱼ : SpectralEigenbasis Iⱼ Mⱼ k)
    (Fᵢ : Fin d → C^∞⟮Iᵢ, Mᵢ; ℝ⟯) (Fⱼ : Fin d → C^∞⟮Iⱼ, Mⱼ; ℝ⟯) :
    fmapBetween Bᵢ Bⱼ Fᵢ Fⱼ =
      spectralProj Bⱼ Fⱼ * (spectralProj Bᵢ Fᵢ).pinv := by
  rw [fmapBetween_def, estimatedFunctionalMap_def]

/-- Equivariance of `fmapBetween` under pulling back features on both shapes by Riemannian
self-isometries `Tᵢ` and `Tⱼ`. -/
theorem fmapBetween_comp_isometry {k d : ℕ}
    (Bᵢ : SpectralEigenbasis Iᵢ Mᵢ k) (Bⱼ : SpectralEigenbasis Iⱼ Mⱼ k)
    (Tᵢ : TauCeti.RiemannianIsometry Iᵢ Iᵢ Mᵢ Mᵢ) (Tⱼ : TauCeti.RiemannianIsometry Iⱼ Iⱼ Mⱼ Mⱼ)
    (Fᵢ : Fin d → C^∞⟮Iᵢ, Mᵢ; ℝ⟯) (Fⱼ : Fin d → C^∞⟮Iⱼ, Mⱼ; ℝ⟯) :
    fmapBetween Bᵢ Bⱼ
        (fun r ↦ (Fᵢ r).comp Tᵢ.toContMDiffMap) (fun r ↦ (Fⱼ r).comp Tⱼ.toContMDiffMap) =
      (isometryEigenMatrix Bⱼ Tⱼ)ᵀ * fmapBetween Bᵢ Bⱼ Fᵢ Fⱼ * isometryEigenMatrix Bᵢ Tᵢ := by
  rw [fmapBetween_def, fmapBetween_def, spectralProj_comp_isometry, spectralProj_comp_isometry,
    estimatedFunctionalMap_orth_mul _
      (Matrix.transpose_mem_unitaryGroup_iff.mpr (isometryEigenMatrix_mem_orthogonalGroup Bᵢ Tᵢ)),
    Matrix.transpose_transpose]

end TwoManifolds

end SpectralBasis

/-! ### 3. Wave Kernel Signature (WKS) Intrinsic Symmetry Invariance -/

section WaveKernelSignature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [Bundle.RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] {k : ℕ}

/-- Wave Kernel Signature (WKS) intrinsic point descriptor at logarithmic energy scale `t` and
positive band width `σ > 0`, summing over strictly positive Laplace–Beltrami eigenvalues
`0 < B.eigval a` so neither `Real.log` at nonpositive eigenvalues nor division by zero at `σ ≤ 0`
is ever evaluated:
`WKS(t, x) = ∑_{λ_a > 0} exp(-(t - log λ_a)² / (2σ²)) φ_a(x)²` for `0 < σ`, and `0` otherwise. -/
def wksDescriptor (B : SpectralEigenbasis I M k) (σ : ℝ) (t : ℝ) (x : M) : ℝ :=
  if 0 < σ then
    ∑ a : Fin k,
      if 0 < B.eigval a then
        Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2)) * (B.eigfun a x) ^ 2
      else 0
  else 0

/-- Definitional unfolding of `wksDescriptor`. -/
theorem wksDescriptor_def (B : SpectralEigenbasis I M k) (σ : ℝ) (t : ℝ) (x : M) :
    wksDescriptor B σ t x =
      if 0 < σ then
        ∑ a : Fin k,
          if 0 < B.eigval a then
            Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2)) * (B.eigfun a x) ^ 2
          else 0
      else 0 := by
  rfl

/-- Evaluation of `wksDescriptor` for positive band width `0 < σ`. -/
@[simp]
theorem wksDescriptor_of_pos (B : SpectralEigenbasis I M k) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) (x : M) :
    wksDescriptor B σ t x =
      ∑ a : Fin k,
        if 0 < B.eigval a then
          Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2)) * (B.eigfun a x) ^ 2
        else 0 := by
  rw [wksDescriptor_def, ite_eq_left_iff.mpr fun h ↦ absurd hσ h]

/-- Nonnegativity of `wksDescriptor` for positive band width `0 < σ`. -/
theorem wksDescriptor_nonneg (B : SpectralEigenbasis I M k) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) (x : M) :
    0 ≤ wksDescriptor B σ t x := by
  rw [wksDescriptor_of_pos B hσ]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact le_rfl

/-- Gaussian envelope upper bound on `wksDescriptor` for positive band width `0 < σ`. -/
theorem wksDescriptor_le_sum_sq (B : SpectralEigenbasis I M k) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) (x : M) :
    wksDescriptor B σ t x ≤
      ∑ a : Fin k, if 0 < B.eigval a then (B.eigfun a x) ^ 2 else 0 := by
  rw [wksDescriptor_of_pos B hσ]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs
  · have hexp : Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact mul_le_of_le_one_left (sq_nonneg _) hexp
  · exact le_rfl

/-- Strict positivity of `wksDescriptor` at `x` whenever `0 < σ` and at least one strictly
positive Laplace–Beltrami mode in `B` does not vanish at `x`. -/
theorem wksDescriptor_pos_of_exists_pos_eigval (B : SpectralEigenbasis I M k) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) (x : M) (hex : ∃ a : Fin k, 0 < B.eigval a ∧ B.eigfun a x ≠ 0) :
    0 < wksDescriptor B σ t x := by
  obtain ⟨a₀, ha₀, hφ₀⟩ := hex
  rw [wksDescriptor_of_pos B hσ]
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  · split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · exact le_rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₀ h]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hφ₀)

/-- Intrinsic symmetry invariance of the Wave Kernel Signature: for any Riemannian self-isometry
`T` of `(M, g)` and positive band width `0 < σ`, `wksDescriptor B σ t (T x) = wksDescriptor B σ t x`
at every point `x : M`. -/
theorem wksDescriptor_comp_isometry (B : SpectralEigenbasis I M k)
    (T : TauCeti.RiemannianIsometry I I M M) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) (x : M) :
    wksDescriptor B σ t (T x) = wksDescriptor B σ t x := by
  rw [wksDescriptor_of_pos B hσ, wksDescriptor_of_pos B hσ]
  let w : Fin k → ℝ := fun a ↦
    if 0 < B.eigval a then
      Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2))
    else 0
  have hterm : ∀ y : M, ∀ a : Fin k,
      (if 0 < B.eigval a then
        Real.exp (-((t - Real.log (B.eigval a)) ^ 2) / (2 * σ ^ 2)) * (B.eigfun a y) ^ 2
      else 0) = w a * (B.eigfun a y) ^ 2 := fun y a ↦ by
    dsimp only [w]
    split_ifs <;> ring
  simp_rw [hterm]
  let O := isometryEigenMatrix B T
  have hO : Oᵀ * O = 1 := isometryEigenMatrix_transpose_mul B T
  have hw_comm : ∀ a d : Fin k, w a * O a d = w d * O a d := fun a d ↦ by
    rcases eq_or_ne (B.eigval d) (B.eigval a) with h | h
    · simp only [w, h]
    · dsimp only [O]
      rw [isometryEigenMatrix_eq_zero_of_eigval_ne B T h, mul_zero, mul_zero]
  calc ∑ a : Fin k, w a * (B.eigfun a (T x)) ^ 2
      = ∑ a : Fin k, w a *
          ((∑ b : Fin k, O a b * B.eigfun b x) * (∑ d : Fin k, O a d * B.eigfun d x)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [eigfun_comp_isometry_eq_sum B T a x, sq]
    _ = ∑ b : Fin k, ∑ d : Fin k,
          (∑ a : Fin k, O a b * (w a * O a d)) * B.eigfun b x * B.eigfun d x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ b : Fin k, ∑ d : Fin k, w d * ((Oᵀ * O) b d) * B.eigfun b x * B.eigfun d x := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        have hsum : ∑ a : Fin k, O a b * (w a * O a d) = w d * ((Oᵀ * O) b d) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hw_comm a d, Matrix.transpose_apply]; ring
        rw [hsum]
    _ = ∑ b : Fin k, w b * (B.eigfun b x) ^ 2 := by
        simp only [hO, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, sq]

end WaveKernelSignature

end Papers.arxiv_2204_13453

end

end
