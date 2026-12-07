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

public import Papers.arxiv_2204_13453.SpectralSymmetry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Unsupervised Functional Map Losses and Isometry Invariance

This module formalizes the unsupervised and weakly supervised functional map training losses
analyzed in Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling
Symmetry Issues in Shape Matching*, `arXiv:2204.13453v1`), together with their nonnegativity and
exact invariance under pulling back smooth features along Riemannian self-isometries, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.geodesicDistortionLoss`,
  `Papers.arxiv_2204_13453.geodesicDistortionLoss_def`,
  `Papers.arxiv_2204_13453.geodesicDistortionLoss_nonneg`,
  `Papers.arxiv_2204_13453.geodesicDistortionLoss_comp_isometry`,
  `Papers.arxiv_2204_13453.geodesicDistortionLoss_conj_isometry`,
  `Papers.arxiv_2204_13453.geodesicDistortionLoss_isometry_comp`: pointwise geodesic distance
  distortion loss and its exact invariance under Riemannian self-isometries.
* `Papers.arxiv_2204_13453.surfmnetLoss`, `Papers.arxiv_2204_13453.surfmnetLoss_def`,
  `Papers.arxiv_2204_13453.surfmnetLoss_nonneg`,
  `Papers.arxiv_2204_13453.surfmnetLoss_comp_isometry`: unsupervised SURFMNet spectral loss and
  its isometry invariance.
* `Papers.arxiv_2204_13453.spectralMapKernel`, `Papers.arxiv_2204_13453.spectralMapKernel_def`,
  `Papers.arxiv_2204_13453.spectralMapKernel_apply`,
  `Papers.arxiv_2204_13453.softGeodesicDistortionLoss`,
  `Papers.arxiv_2204_13453.softGeodesicDistortionLoss_def`,
  `Papers.arxiv_2204_13453.softGeodesicDistortionLoss_nonneg`,
  `Papers.arxiv_2204_13453.softGeodesicDistortionLoss_comp_isometry`: spectral kernel and soft
  geodesic distance distortion loss with isometry invariance.
* `Papers.arxiv_2204_13453.cyclicFMLoss`, `Papers.arxiv_2204_13453.cyclicFMLoss_def`,
  `Papers.arxiv_2204_13453.cyclicFMLoss_nonneg`,
  `Papers.arxiv_2204_13453.cyclicFMLoss_comp_isometry`: cyclic consistency spectral loss and its
  isometry invariance.
* `Papers.arxiv_2204_13453.weaklySupervisedFMLoss`,
  `Papers.arxiv_2204_13453.weaklySupervisedFMLoss_def`,
  `Papers.arxiv_2204_13453.weaklySupervisedFMLoss_nonneg`,
  `Papers.arxiv_2204_13453.weaklySupervisedFMLoss_comp_isometry`: weakly supervised functional map
  regularization loss and its isometry invariance.
* `Papers.arxiv_2204_13453.heatKernelMat`, `Papers.arxiv_2204_13453.heatKernelMat_def`,
  `Papers.arxiv_2204_13453.heatKernelFMLoss`, `Papers.arxiv_2204_13453.heatKernelFMLoss_def`,
  `Papers.arxiv_2204_13453.heatKernelFMLoss_nonneg`,
  `Papers.arxiv_2204_13453.heatKernelFMLoss_comp_isometry`: multi-scale heat kernel spectral loss
  and its isometry invariance.

## Source correspondence

* `2backg.tex` (Section 3.1, Theorem `\ref{thm:main}`):
  `geodesicDistortionLoss`, `surfmnetLoss`, `softGeodesicDistortionLoss`, `cyclicFMLoss`,
  `weaklySupervisedFMLoss`, `heatKernelFMLoss`.
* `7sup_theorems.tex` (Appendix A, proof of Theorem `\ref{thm:main}`
  via intrinsic loss invariance `L ∘ Tᵢ = L`):
  `geodesicDistortionLoss_comp_isometry`, `surfmnetLoss_comp_isometry`,
  `softGeodesicDistortionLoss_comp_isometry`, `cyclicFMLoss_comp_isometry`,
  `weaklySupervisedFMLoss_comp_isometry`, `heatKernelFMLoss_comp_isometry`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius Real Topology

/-! ### 1. Orthogonal Conjugation Invariance Helpers -/

section ConjugationHelpers

private lemma frobenius_norm_sq_orthogonal_mul {k : ℕ} {O₁ O₂ : Matrix (Fin k) (Fin k) ℝ}
    (hO₁ : O₁ * O₁ᵀ = 1) (hO₂ : O₂ * O₂ᵀ = 1) (A : Matrix (Fin k) (Fin k) ℝ) :
    ‖O₁ᵀ * A * O₂‖ ^ 2 = ‖A‖ ^ 2 := by
  have hnorm : ∀ M : Matrix (Fin k) (Fin k) ℝ, ‖M‖ ^ 2 = (Mᵀ * M).trace := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [hnorm, hnorm]
  have hprod : (O₁ᵀ * A * O₂)ᵀ * (O₁ᵀ * A * O₂) = O₂ᵀ * (Aᵀ * A) * O₂ := by
    calc (O₁ᵀ * A * O₂)ᵀ * (O₁ᵀ * A * O₂)
        = O₂ᵀ * Aᵀ * (O₁ * O₁ᵀ) * A * O₂ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = O₂ᵀ * (Aᵀ * A) * O₂ := by
          rw [hO₁, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hO₂, Matrix.one_mul]

private lemma norm_sq_orth_conj {k : ℕ} {Oᵢ Oⱼ : Matrix (Fin k) (Fin k) ℝ}
    (hOᵢ₁ : Oᵢ * Oᵢᵀ = 1) (hOᵢ₂ : Oᵢᵀ * Oᵢ = 1) (hOⱼ : Oⱼ * Oⱼᵀ = 1)
    {C : Matrix (Fin k) (Fin k) ℝ} :
    ‖(Oⱼᵀ * C * Oᵢ)ᵀ * (Oⱼᵀ * C * Oᵢ) - 1‖ ^ 2 = ‖Cᵀ * C - 1‖ ^ 2 := by
  have h : (Oⱼᵀ * C * Oᵢ)ᵀ * (Oⱼᵀ * C * Oᵢ) - 1 = Oᵢᵀ * (Cᵀ * C - 1) * Oᵢ := by
    calc (Oⱼᵀ * C * Oᵢ)ᵀ * (Oⱼᵀ * C * Oᵢ) - 1
        = Oᵢᵀ * Cᵀ * (Oⱼ * Oⱼᵀ) * C * Oᵢ - Oᵢᵀ * 1 * Oᵢ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_one, hOᵢ₂]
          simp only [Matrix.mul_assoc]
      _ = Oᵢᵀ * (Cᵀ * C - 1) * Oᵢ := by
          rw [hOⱼ, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [h, frobenius_norm_sq_orthogonal_mul hOᵢ₁ hOᵢ₁]

private lemma norm_sq_bij_conj {k : ℕ} {Oᵢ Oⱼ : Matrix (Fin k) (Fin k) ℝ}
    (hOᵢ : Oᵢ * Oᵢᵀ = 1) (hOⱼ₁ : Oⱼ * Oⱼᵀ = 1) (hOⱼ₂ : Oⱼᵀ * Oⱼ = 1)
    {C D : Matrix (Fin k) (Fin k) ℝ} :
    ‖(Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * D * Oⱼ) - 1‖ ^ 2 = ‖C * D - 1‖ ^ 2 := by
  have h : (Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * D * Oⱼ) - 1 = Oⱼᵀ * (C * D - 1) * Oⱼ := by
    calc (Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * D * Oⱼ) - 1
        = Oⱼᵀ * C * (Oᵢ * Oᵢᵀ) * D * Oⱼ - Oⱼᵀ * 1 * Oⱼ := by
          rw [Matrix.mul_one, hOⱼ₂]
          simp only [Matrix.mul_assoc]
      _ = Oⱼᵀ * (C * D - 1) * Oⱼ := by
          rw [hOᵢ, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [h, frobenius_norm_sq_orthogonal_mul hOⱼ₁ hOⱼ₁]

private lemma norm_sq_comm_conj {k : ℕ} {Oᵢ Oⱼ : Matrix (Fin k) (Fin k) ℝ}
    (hOᵢ₁ : Oᵢ * Oᵢᵀ = 1) (hOⱼ₁ : Oⱼ * Oⱼᵀ = 1) (hOⱼ₂ : Oⱼᵀ * Oⱼ = 1)
    {Aᵢ Aⱼ : Matrix (Fin k) (Fin k) ℝ} (hAᵢ : Oᵢ * Aᵢ = Aᵢ * Oᵢ) (hAⱼ : Oⱼ * Aⱼ = Aⱼ * Oⱼ)
    {C : Matrix (Fin k) (Fin k) ℝ} :
    ‖(Oⱼᵀ * C * Oᵢ) * Aᵢ - Aⱼ * (Oⱼᵀ * C * Oᵢ)‖ ^ 2 = ‖C * Aᵢ - Aⱼ * C‖ ^ 2 := by
  have hAⱼT : Aⱼ * Oⱼᵀ = Oⱼᵀ * Aⱼ := by
    calc Aⱼ * Oⱼᵀ = (Oⱼᵀ * Oⱼ) * Aⱼ * Oⱼᵀ := by rw [hOⱼ₂, Matrix.one_mul]
      _ = Oⱼᵀ * (Oⱼ * Aⱼ) * Oⱼᵀ := by simp only [Matrix.mul_assoc]
      _ = Oⱼᵀ * Aⱼ * (Oⱼ * Oⱼᵀ) := by rw [hAⱼ]; simp only [Matrix.mul_assoc]
      _ = Oⱼᵀ * Aⱼ := by rw [hOⱼ₁, Matrix.mul_one]
  have h : (Oⱼᵀ * C * Oᵢ) * Aᵢ - Aⱼ * (Oⱼᵀ * C * Oᵢ) = Oⱼᵀ * (C * Aᵢ - Aⱼ * C) * Oᵢ := by
    calc (Oⱼᵀ * C * Oᵢ) * Aᵢ - Aⱼ * (Oⱼᵀ * C * Oᵢ)
        = Oⱼᵀ * C * (Oᵢ * Aᵢ) - (Aⱼ * Oⱼᵀ) * C * Oᵢ := by simp only [Matrix.mul_assoc]
      _ = Oⱼᵀ * (C * Aᵢ - Aⱼ * C) * Oᵢ := by
          rw [hAᵢ, hAⱼT, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [h, frobenius_norm_sq_orthogonal_mul hOⱼ₁ hOᵢ₁]

private lemma norm_sq_mul_comm_conj {k : ℕ} {Oᵢ Oⱼ : Matrix (Fin k) (Fin k) ℝ}
    (hOᵢ : Oᵢ * Oᵢᵀ = 1) (hOⱼ : Oⱼ * Oⱼᵀ = 1) {C Mᵢ Mⱼ : Matrix (Fin k) (Fin k) ℝ} :
    ‖(Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * Mᵢ * Oᵢ) - (Oⱼᵀ * Mⱼ * Oⱼ) * (Oⱼᵀ * C * Oᵢ)‖ ^ 2 =
      ‖C * Mᵢ - Mⱼ * C‖ ^ 2 := by
  have h : (Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * Mᵢ * Oᵢ) - (Oⱼᵀ * Mⱼ * Oⱼ) * (Oⱼᵀ * C * Oᵢ) =
      Oⱼᵀ * (C * Mᵢ - Mⱼ * C) * Oᵢ := by
    calc (Oⱼᵀ * C * Oᵢ) * (Oᵢᵀ * Mᵢ * Oᵢ) - (Oⱼᵀ * Mⱼ * Oⱼ) * (Oⱼᵀ * C * Oᵢ)
        = Oⱼᵀ * C * (Oᵢ * Oᵢᵀ) * Mᵢ * Oᵢ - Oⱼᵀ * Mⱼ * (Oⱼ * Oⱼᵀ) * C * Oᵢ := by
          simp only [Matrix.mul_assoc]
      _ = Oⱼᵀ * (C * Mᵢ - Mⱼ * C) * Oᵢ := by
          rw [hOᵢ, hOⱼ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [h, frobenius_norm_sq_orthogonal_mul hOⱼ hOᵢ]

private lemma norm_sq_cyclic_conj {k : ℕ} {Oᵢ Oⱼ Oₗ : Matrix (Fin k) (Fin k) ℝ}
    (hOᵢ₁ : Oᵢ * Oᵢᵀ = 1) (hOᵢ₂ : Oᵢᵀ * Oᵢ = 1) (hOⱼ : Oⱼ * Oⱼᵀ = 1) (hOₗ : Oₗ * Oₗᵀ = 1)
    {Cₗᵢ Cⱼₗ Cᵢⱼ : Matrix (Fin k) (Fin k) ℝ} :
    ‖(Oᵢᵀ * Cₗᵢ * Oₗ) * (Oₗᵀ * Cⱼₗ * Oⱼ) * (Oⱼᵀ * Cᵢⱼ * Oᵢ) - 1‖ ^ 2 =
      ‖Cₗᵢ * Cⱼₗ * Cᵢⱼ - 1‖ ^ 2 := by
  have h : (Oᵢᵀ * Cₗᵢ * Oₗ) * (Oₗᵀ * Cⱼₗ * Oⱼ) * (Oⱼᵀ * Cᵢⱼ * Oᵢ) - 1 =
      Oᵢᵀ * (Cₗᵢ * Cⱼₗ * Cᵢⱼ - 1) * Oᵢ := by
    calc (Oᵢᵀ * Cₗᵢ * Oₗ) * (Oₗᵀ * Cⱼₗ * Oⱼ) * (Oⱼᵀ * Cᵢⱼ * Oᵢ) - 1
        = Oᵢᵀ * Cₗᵢ * (Oₗ * Oₗᵀ) * Cⱼₗ * (Oⱼ * Oⱼᵀ) * Cᵢⱼ * Oᵢ - Oᵢᵀ * 1 * Oᵢ := by
          rw [Matrix.mul_one, hOᵢ₂]
          simp only [Matrix.mul_assoc]
      _ = Oᵢᵀ * (Cₗᵢ * Cⱼₗ * Cᵢⱼ - 1) * Oᵢ := by
          rw [hOₗ, hOⱼ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
  rw [h, frobenius_norm_sq_orthogonal_mul hOᵢ₁ hOᵢ₁]

end ConjugationHelpers

/-! ### 2. Pointwise Geodesic Distortion Loss and Isometry Invariance -/

section GeodesicDistortion

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners ℝ (E i) (H i)) (M : Fin (m + 1) → Type*)
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) 1 (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, LindelofSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle (E i) (TangentSpace (I i) : M i → Type _)]

/-- Pointwise geodesic distance distortion loss over all shape pairs `(i, j)`. -/
def geodesicDistortionLoss (φ : ∀ i j, M i → M j) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x : M i, ∫ y : M i,
    (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) (φ i j x) (φ i j y)) -
      ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x y)) ^ 2
    ∂TauCeti.riemannianVolume (I i) (M i) ∂TauCeti.riemannianVolume (I i) (M i)

/-- Definitional unfolding of `geodesicDistortionLoss`. -/
theorem geodesicDistortionLoss_def (φ : ∀ i j, M i → M j) :
    geodesicDistortionLoss I M φ =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x : M i, ∫ y : M i,
        (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) (φ i j x) (φ i j y)) -
          ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x y)) ^ 2
        ∂TauCeti.riemannianVolume (I i) (M i) ∂TauCeti.riemannianVolume (I i) (M i) := by
  rfl

/-- Nonnegativity of `geodesicDistortionLoss`. -/
theorem geodesicDistortionLoss_nonneg (φ : ∀ i j, M i → M j) :
    0 ≤ geodesicDistortionLoss I M φ := by
  rw [geodesicDistortionLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

end GeodesicDistortion

section GeodesicInvariance

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, LindelofSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle (E i) (TangentSpace (I i) : M i → Type _)]

/-- Precomposing correspondences `φ i j ∘ T i` with Riemannian self-isometries preserves
`geodesicDistortionLoss`. -/
theorem geodesicDistortionLoss_comp_isometry
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i)) (φ : ∀ i j, M i → M j) :
    geodesicDistortionLoss I M (fun i j ↦ φ i j ∘ T i) = geodesicDistortionLoss I M φ := by
  rw [geodesicDistortionLoss_def, geodesicDistortionLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmp := (T i).measurePreserving_riemannianVolume
  have hemb := (T i).toDiffeomorph.toHomeomorph.measurableEmbedding
  let G : M i → M i → ℝ := fun x y ↦
    (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) (φ i j x) (φ i j y)) -
      ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x y)) ^ 2
  have hpt : ∀ x y : M i,
      (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j)
          ((φ i j ∘ T i) x) ((φ i j ∘ T i) y)) -
        ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x y)) ^ 2 = G (T i x) (T i y) :=
    fun x y ↦ by simp only [G, Function.comp_apply, (T i).riemannianEDist_eq]
  simp_rw [hpt, fun x : M i ↦ hmp.integral_comp hemb (G (T i x))]
  exact hmp.integral_comp hemb (fun x ↦ ∫ y : M i, G x y ∂TauCeti.riemannianVolume (I i) (M i))

/-- Conjugating correspondences `(T j)⁻¹ ∘ φ i j ∘ T i` by Riemannian self-isometries preserves
`geodesicDistortionLoss`. -/
theorem geodesicDistortionLoss_conj_isometry
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i)) (φ : ∀ i j, M i → M j) :
    geodesicDistortionLoss I M (fun i j ↦ (T j).symm ∘ φ i j ∘ T i) =
      geodesicDistortionLoss I M φ := by
  have hpost : geodesicDistortionLoss I M (fun i j ↦ (T j).symm ∘ (φ i j ∘ T i)) =
      geodesicDistortionLoss I M (fun i j ↦ φ i j ∘ T i) := by
    rw [geodesicDistortionLoss_def, geodesicDistortionLoss_def]
    simp only [Function.comp_apply, RiemannianIsometry.riemannianEDist_eq]
  exact hpost.trans (geodesicDistortionLoss_comp_isometry T φ)

/-- Postcomposing correspondences `T j ∘ φ i j` with Riemannian self-isometries preserves
`geodesicDistortionLoss`. -/
theorem geodesicDistortionLoss_isometry_comp
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i)) (φ : ∀ i j, M i → M j) :
    geodesicDistortionLoss I M (fun i j ↦ T j ∘ φ i j) = geodesicDistortionLoss I M φ := by
  rw [geodesicDistortionLoss_def, geodesicDistortionLoss_def]
  simp only [Function.comp_apply, RiemannianIsometry.riemannianEDist_eq]

end GeodesicInvariance

/-! ### 3. Unsupervised Spectral Functional Map Losses and Pullback Invariance -/

section MultiManifold

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {H : Fin (m + 1) → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : Fin (m + 1) → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, CompactSpace (M i)]
  [∀ i, (I i).Boundaryless] [∀ i, T2Space (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, Bundle.RiemannianBundle (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContinuousRiemannianBundle (E i) (TangentSpace (I i) : M i → Type _)]
  [∀ i, IsContMDiffRiemannianBundle (I i) ∞ (E i) (TangentSpace (I i) : M i → Type _)]

private lemma fmap_orth_and_laplacian_comp_isometry {k d : ℕ}
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) (i j : Fin (m + 1)) :
    ‖(fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap))ᵀ *
        fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) - 1‖ ^ 2 +
      ‖fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) * Matrix.diagonal (B i).eigval -
        Matrix.diagonal (B j).eigval *
          fmapBetween (B i) (B j)
            (fun r ↦ (F i r).comp (T i).toContMDiffMap)
            (fun r ↦ (F j r).comp (T j).toContMDiffMap)‖ ^ 2 =
      ‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
        ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
          Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2 := by
  rw [fmapBetween_comp_isometry (B i) (B j) (T i) (T j),
    norm_sq_orth_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
      (isometryEigenMatrix_transpose_mul (B i) (T i))
      (isometryEigenMatrix_mul_transpose (B j) (T j)),
    norm_sq_comm_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
      (isometryEigenMatrix_mul_transpose (B j) (T j))
      (isometryEigenMatrix_transpose_mul (B j) (T j))
      (isometryEigenMatrix_comm_laplacian (B i) (T i))
      (isometryEigenMatrix_comm_laplacian (B j) (T j))]

private lemma fmap_orth_bij_laplacian_comp_isometry {k d : ℕ}
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) (i j : Fin (m + 1)) :
    ‖(fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap))ᵀ *
        fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) - 1‖ ^ 2 +
      ‖fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) *
        fmapBetween (B j) (B i)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap) - 1‖ ^ 2 +
      ‖fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) * Matrix.diagonal (B i).eigval -
        Matrix.diagonal (B j).eigval *
          fmapBetween (B i) (B j)
            (fun r ↦ (F i r).comp (T i).toContMDiffMap)
            (fun r ↦ (F j r).comp (T j).toContMDiffMap)‖ ^ 2 =
      ‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
        ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 +
        ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
          Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2 := by
  have hbij :
      ‖fmapBetween (B i) (B j)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap) *
        fmapBetween (B j) (B i)
          (fun r ↦ (F j r).comp (T j).toContMDiffMap)
          (fun r ↦ (F i r).comp (T i).toContMDiffMap) - 1‖ ^ 2 =
        ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 := by
    rw [fmapBetween_comp_isometry (B i) (B j) (T i) (T j),
      fmapBetween_comp_isometry (B j) (B i) (T j) (T i),
      norm_sq_bij_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
        (isometryEigenMatrix_mul_transpose (B j) (T j))
        (isometryEigenMatrix_transpose_mul (B j) (T j))]
  have hol := fmap_orth_and_laplacian_comp_isometry B T F i j
  linarith

/-- Unsupervised SURFMNet spectral loss summing orthogonality, pairwise bijectivity, Laplacian
commutativity, and spectral descriptor multiplication commutativity over all shape pairs
`(i, j)`. -/
def surfmnetLoss {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
     ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 +
     ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
       Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2 +
     ∑ r : Fin d,
       ‖fmapBetween (B i) (B j) (F i) (F j) * spectralMulMat (B i) (F i r) -
         spectralMulMat (B j) (F j r) * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2)

/-- Definitional unfolding of `surfmnetLoss`. -/
theorem surfmnetLoss_def {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    surfmnetLoss B F =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
         ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 +
         ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
           Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2 +
         ∑ r : Fin d,
           ‖fmapBetween (B i) (B j) (F i) (F j) * spectralMulMat (B i) (F i r) -
             spectralMulMat (B j) (F j r) * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `surfmnetLoss`. -/
theorem surfmnetLoss_nonneg {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : 0 ≤ surfmnetLoss B F := by
  rw [surfmnetLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact invariance of `surfmnetLoss` under pulling back features on each shape along any
Riemannian self-isometry `T i`. -/
theorem surfmnetLoss_comp_isometry {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    surfmnetLoss B (fun i r ↦ (F i r).comp (T i).toContMDiffMap) = surfmnetLoss B F := by
  rw [surfmnetLoss_def, surfmnetLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg₂ (· + ·) (fmap_orth_bij_laplacian_comp_isometry B T F i j)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [fmapBetween_comp_isometry (B i) (B j) (T i) (T j),
    spectralMulMat_comp_isometry, spectralMulMat_comp_isometry]
  exact norm_sq_mul_comm_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
    (isometryEigenMatrix_mul_transpose (B j) (T j))

/-- Spectral kernel `K(x, y) = ∑_{b,a} φ_b^{(j)}(y) C_{ba} φ_a^{(i)}(x)` associated with a
functional map matrix `C`. -/
def spectralMapKernel {k : ℕ} {i j : Fin (m + 1)}
    (Bᵢ : SpectralEigenbasis (I i) (M i) k) (Bⱼ : SpectralEigenbasis (I j) (M j) k)
    (C : Matrix (Fin k) (Fin k) ℝ) (x : M i) (y : M j) : ℝ :=
  ∑ b : Fin k, ∑ a : Fin k, Bⱼ.eigfun b y * C b a * Bᵢ.eigfun a x

/-- Definitional unfolding of `spectralMapKernel`. -/
theorem spectralMapKernel_def {k : ℕ} {i j : Fin (m + 1)}
    (Bᵢ : SpectralEigenbasis (I i) (M i) k) (Bⱼ : SpectralEigenbasis (I j) (M j) k)
    (C : Matrix (Fin k) (Fin k) ℝ) :
    spectralMapKernel Bᵢ Bⱼ C =
      fun x y ↦ ∑ b : Fin k, ∑ a : Fin k, Bⱼ.eigfun b y * C b a * Bᵢ.eigfun a x := by
  rfl

/-- Pointwise evaluation of `spectralMapKernel`. -/
@[simp]
theorem spectralMapKernel_apply {k : ℕ} {i j : Fin (m + 1)}
    (Bᵢ : SpectralEigenbasis (I i) (M i) k) (Bⱼ : SpectralEigenbasis (I j) (M j) k)
    (C : Matrix (Fin k) (Fin k) ℝ) (x : M i) (y : M j) :
    spectralMapKernel Bᵢ Bⱼ C x y =
      ∑ b : Fin k, ∑ a : Fin k, Bⱼ.eigfun b y * C b a * Bᵢ.eigfun a x := by
  rfl

private lemma spectralMapKernel_conj {k : ℕ} {i j : Fin (m + 1)}
    (Bᵢ : SpectralEigenbasis (I i) (M i) k) (Bⱼ : SpectralEigenbasis (I j) (M j) k)
    (Tᵢ : TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (Tⱼ : TauCeti.RiemannianIsometry (I j) (I j) (M j) (M j))
    (C : Matrix (Fin k) (Fin k) ℝ) (x : M i) (y : M j) :
    spectralMapKernel Bᵢ Bⱼ
        ((isometryEigenMatrix Bⱼ Tⱼ)ᵀ * C * isometryEigenMatrix Bᵢ Tᵢ) x y =
      spectralMapKernel Bᵢ Bⱼ C (Tᵢ x) (Tⱼ y) := by
  let Oᵢ := isometryEigenMatrix Bᵢ Tᵢ
  let Oⱼ := isometryEigenMatrix Bⱼ Tⱼ
  rw [spectralMapKernel_apply, spectralMapKernel_apply]
  have h1 : ∀ b a : Fin k,
      Bⱼ.eigfun b y * (((isometryEigenMatrix Bⱼ Tⱼ)ᵀ * C * isometryEigenMatrix Bᵢ Tᵢ) b a) *
        Bᵢ.eigfun a x =
        ∑ d : Fin k, ∑ c : Fin k,
          (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) := fun b a ↦ by
    change Bⱼ.eigfun b y * ((Oⱼᵀ * C * Oᵢ) b a) * Bᵢ.eigfun a x = _
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Matrix.transpose_apply]; ring
  calc ∑ b, ∑ a, Bⱼ.eigfun b y *
          (((isometryEigenMatrix Bⱼ Tⱼ)ᵀ * C * isometryEigenMatrix Bᵢ Tᵢ) b a) * Bᵢ.eigfun a x
      = ∑ b, ∑ a, ∑ d, ∑ c, (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ h1 b a
    _ = ∑ b, ∑ d, ∑ a, ∑ c, (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) :=
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) :=
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, (Oⱼ c b * Bⱼ.eigfun b y) * C c d * (Oᵢ d a * Bᵢ.eigfun a x) :=
        Finset.sum_comm
    _ = ∑ c, ∑ d, (∑ b, Oⱼ c b * Bⱼ.eigfun b y) * C c d * (∑ a, Oᵢ d a * Bᵢ.eigfun a x) :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ c, ∑ d, Bⱼ.eigfun c (Tⱼ y) * C c d * Bᵢ.eigfun d (Tᵢ x) :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
          dsimp only [Oⱼ, Oᵢ]
          rw [← eigfun_comp_isometry_eq_sum Bⱼ Tⱼ c y, ← eigfun_comp_isometry_eq_sum Bᵢ Tᵢ d x]

/-- Spectral soft geodesic distance distortion loss weighted by the squared spectral kernel
induced by the estimated functional maps `C_{ij}`. -/
def softGeodesicDistortionLoss {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x₁ : M i, ∫ x₂ : M i, ∫ y₁ : M j, ∫ y₂ : M j,
    (spectralMapKernel (B i) (B j) (fmapBetween (B i) (B j) (F i) (F j)) x₁ y₁) ^ 2 *
    (spectralMapKernel (B i) (B j) (fmapBetween (B i) (B j) (F i) (F j)) x₂ y₂) ^ 2 *
    (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) y₁ y₂) -
      ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x₁ x₂)) ^ 2
    ∂TauCeti.riemannianVolume (I j) (M j) ∂TauCeti.riemannianVolume (I j) (M j)
    ∂TauCeti.riemannianVolume (I i) (M i) ∂TauCeti.riemannianVolume (I i) (M i)

/-- Definitional unfolding of `softGeodesicDistortionLoss`. -/
theorem softGeodesicDistortionLoss_def {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    softGeodesicDistortionLoss B F =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x₁ : M i, ∫ x₂ : M i, ∫ y₁ : M j, ∫ y₂ : M j,
        (spectralMapKernel (B i) (B j) (fmapBetween (B i) (B j) (F i) (F j)) x₁ y₁) ^ 2 *
        (spectralMapKernel (B i) (B j) (fmapBetween (B i) (B j) (F i) (F j)) x₂ y₂) ^ 2 *
        (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) y₁ y₂) -
          ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x₁ x₂)) ^ 2
        ∂TauCeti.riemannianVolume (I j) (M j) ∂TauCeti.riemannianVolume (I j) (M j)
        ∂TauCeti.riemannianVolume (I i) (M i) ∂TauCeti.riemannianVolume (I i) (M i) := by
  rfl

/-- Nonnegativity of `softGeodesicDistortionLoss`. -/
theorem softGeodesicDistortionLoss_nonneg {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : 0 ≤ softGeodesicDistortionLoss B F := by
  rw [softGeodesicDistortionLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Exact invariance of `softGeodesicDistortionLoss` under Riemannian self-isometries. -/
theorem softGeodesicDistortionLoss_comp_isometry {k d : ℕ}
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    softGeodesicDistortionLoss B (fun i r ↦ (F i r).comp (T i).toContMDiffMap) =
      softGeodesicDistortionLoss B F := by
  rw [softGeodesicDistortionLoss_def, softGeodesicDistortionLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmpᵢ := (T i).measurePreserving_riemannianVolume
  have hembᵢ := (T i).toDiffeomorph.toHomeomorph.measurableEmbedding
  have hmpⱼ := (T j).measurePreserving_riemannianVolume
  have hembⱼ := (T j).toDiffeomorph.toHomeomorph.measurableEmbedding
  let C := fmapBetween (B i) (B j) (F i) (F j)
  let G : M i → M i → M j → M j → ℝ := fun x₁ x₂ y₁ y₂ ↦
    (spectralMapKernel (B i) (B j) C x₁ y₁) ^ 2 *
    (spectralMapKernel (B i) (B j) C x₂ y₂) ^ 2 *
    (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) y₁ y₂) -
      ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x₁ x₂)) ^ 2
  have hpt : ∀ x₁ x₂ y₁ y₂,
      (spectralMapKernel (B i) (B j)
          (fmapBetween (B i) (B j) (fun r ↦ (F i r).comp (T i).toContMDiffMap)
            (fun r ↦ (F j r).comp (T j).toContMDiffMap)) x₁ y₁) ^ 2 *
        (spectralMapKernel (B i) (B j)
          (fmapBetween (B i) (B j) (fun r ↦ (F i r).comp (T i).toContMDiffMap)
            (fun r ↦ (F j r).comp (T j).toContMDiffMap)) x₂ y₂) ^ 2 *
        (ENNReal.toReal (_root_.Manifold.riemannianEDist (I j) y₁ y₂) -
          ENNReal.toReal (_root_.Manifold.riemannianEDist (I i) x₁ x₂)) ^ 2 =
      G (T i x₁) (T i x₂) (T j y₁) (T j y₂) := fun x₁ x₂ y₁ y₂ ↦ by
    simp only [G, C, fmapBetween_comp_isometry, spectralMapKernel_conj,
      (T j).riemannianEDist_eq, (T i).riemannianEDist_eq]
  simp_rw [hpt, fun x₁ x₂ y₁ ↦ hmpⱼ.integral_comp hembⱼ (G (T i x₁) (T i x₂) (T j y₁)),
    fun x₁ x₂ ↦ hmpⱼ.integral_comp hembⱼ
      (fun y₁ ↦ ∫ y₂ : M j, G (T i x₁) (T i x₂) y₁ y₂ ∂TauCeti.riemannianVolume (I j) (M j)),
    fun x₁ ↦ hmpᵢ.integral_comp hembᵢ (fun x₂ ↦ ∫ y₁ : M j, ∫ y₂ : M j,
      G (T i x₁) x₂ y₁ y₂ ∂TauCeti.riemannianVolume (I j) (M j)
      ∂TauCeti.riemannianVolume (I j) (M j))]
  exact hmpᵢ.integral_comp hembᵢ (fun x₁ ↦ ∫ x₂ : M i, ∫ y₁ : M j, ∫ y₂ : M j,
    G x₁ x₂ y₁ y₂ ∂TauCeti.riemannianVolume (I j) (M j) ∂TauCeti.riemannianVolume (I j) (M j)
    ∂TauCeti.riemannianVolume (I i) (M i))

/-- Cyclic consistency unsupervised spectral loss combining triple cycle consistency
`‖C_{li} C_{jl} C_{ij} - I‖_F^2` with pairwise orthogonality and Laplacian commutativity. -/
def cyclicFMLoss {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : ℝ :=
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
    ‖fmapBetween (B l) (B i) (F l) (F i) * fmapBetween (B j) (B l) (F j) (F l) *
      fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2) +
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
     ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
       Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2)

/-- Definitional unfolding of `cyclicFMLoss`. -/
theorem cyclicFMLoss_def {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    cyclicFMLoss B F =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        ‖fmapBetween (B l) (B i) (F l) (F i) * fmapBetween (B j) (B l) (F j) (F l) *
          fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2) +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
         ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
           Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `cyclicFMLoss`. -/
theorem cyclicFMLoss_nonneg {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : 0 ≤ cyclicFMLoss B F := by
  rw [cyclicFMLoss_def]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Exact invariance of `cyclicFMLoss` under Riemannian self-isometries. -/
theorem cyclicFMLoss_comp_isometry {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    cyclicFMLoss B (fun i r ↦ (F i r).comp (T i).toContMDiffMap) = cyclicFMLoss B F := by
  rw [cyclicFMLoss_def, cyclicFMLoss_def]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      fmap_orth_and_laplacian_comp_isometry B T F i j)
  rw [fmapBetween_comp_isometry (B l) (B i) (T l) (T i),
    fmapBetween_comp_isometry (B j) (B l) (T j) (T l),
    fmapBetween_comp_isometry (B i) (B j) (T i) (T j),
    norm_sq_cyclic_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
      (isometryEigenMatrix_transpose_mul (B i) (T i))
      (isometryEigenMatrix_mul_transpose (B j) (T j))
      (isometryEigenMatrix_mul_transpose (B l) (T l))]

/-- Intrinsic spectral regularization loss for weakly supervised functional map pipelines
combining orthogonality, pairwise bijectivity, and Laplacian commutativity. -/
def weaklySupervisedFMLoss {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
     ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 +
     ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
       Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2)

/-- Definitional unfolding of `weaklySupervisedFMLoss`. -/
theorem weaklySupervisedFMLoss_def {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    weaklySupervisedFMLoss B F =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2 +
         ‖fmapBetween (B i) (B j) (F i) (F j) * fmapBetween (B j) (B i) (F j) (F i) - 1‖ ^ 2 +
         ‖fmapBetween (B i) (B j) (F i) (F j) * Matrix.diagonal (B i).eigval -
           Matrix.diagonal (B j).eigval * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `weaklySupervisedFMLoss`. -/
theorem weaklySupervisedFMLoss_nonneg {k d : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : 0 ≤ weaklySupervisedFMLoss B F := by
  rw [weaklySupervisedFMLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Exact invariance of `weaklySupervisedFMLoss` under Riemannian self-isometries. -/
theorem weaklySupervisedFMLoss_comp_isometry {k d : ℕ}
    (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    weaklySupervisedFMLoss B (fun i r ↦ (F i r).comp (T i).toContMDiffMap) =
      weaklySupervisedFMLoss B F := by
  rw [weaklySupervisedFMLoss_def, weaklySupervisedFMLoss_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    fmap_orth_bij_laplacian_comp_isometry B T F i j

/-- Spectral heat kernel diagonal matrix `H_τ = diag(exp(-τ λ_a))` at diffusion scale `τ`. -/
def heatKernelMat {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [CompactSpace M'] [I'.Boundaryless] [T2Space M']
    [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M']
    [Bundle.RiemannianBundle (TangentSpace I' : M' → Type _)]
    [IsContinuousRiemannianBundle E' (TangentSpace I' : M' → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : M' → Type _)]
    {k : ℕ} (B : SpectralEigenbasis I' M' k) (τ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun a ↦ Real.exp (-τ * B.eigval a)

/-- Definitional unfolding of `heatKernelMat`. -/
theorem heatKernelMat_def {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [CompactSpace M'] [I'.Boundaryless] [T2Space M']
    [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M']
    [Bundle.RiemannianBundle (TangentSpace I' : M' → Type _)]
    [IsContinuousRiemannianBundle E' (TangentSpace I' : M' → Type _)]
    [IsContMDiffRiemannianBundle I' ∞ E' (TangentSpace I' : M' → Type _)]
    {k : ℕ} (B : SpectralEigenbasis I' M' k) (τ : ℝ) :
    heatKernelMat B τ = Matrix.diagonal fun a ↦ Real.exp (-τ * B.eigval a) := by
  rfl

/-- Multi-scale heat kernel unsupervised spectral loss summing heat-kernel commutativity across
diffusion scales `t : Fin s → ℝ` together with functional map orthogonality. -/
def heatKernelFMLoss {k d s : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (t : Fin s → ℝ) (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ((∑ q : Fin s,
      ‖fmapBetween (B i) (B j) (F i) (F j) * heatKernelMat (B i) (t q) -
        heatKernelMat (B j) (t q) * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2) +
     ‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ * fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2)

/-- Definitional unfolding of `heatKernelFMLoss`. -/
theorem heatKernelFMLoss_def {k d s : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (t : Fin s → ℝ) (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    heatKernelFMLoss B t F =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((∑ q : Fin s,
          ‖fmapBetween (B i) (B j) (F i) (F j) * heatKernelMat (B i) (t q) -
            heatKernelMat (B j) (t q) * fmapBetween (B i) (B j) (F i) (F j)‖ ^ 2) +
         ‖(fmapBetween (B i) (B j) (F i) (F j))ᵀ *
             fmapBetween (B i) (B j) (F i) (F j) - 1‖ ^ 2) := by
  rfl

/-- Nonnegativity of `heatKernelFMLoss`. -/
theorem heatKernelFMLoss_nonneg {k d s : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (t : Fin s → ℝ) (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) : 0 ≤ heatKernelFMLoss B t F := by
  rw [heatKernelFMLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Exact invariance of `heatKernelFMLoss` under Riemannian self-isometries. -/
theorem heatKernelFMLoss_comp_isometry {k d s : ℕ} (B : ∀ i, SpectralEigenbasis (I i) (M i) k)
    (T : ∀ i, TauCeti.RiemannianIsometry (I i) (I i) (M i) (M i))
    (t : Fin s → ℝ) (F : ∀ i, Fin d → C^∞⟮I i, M i; ℝ⟯) :
    heatKernelFMLoss B t (fun i r ↦ (F i r).comp (T i).toContMDiffMap) =
      heatKernelFMLoss B t F := by
  rw [heatKernelFMLoss_def, heatKernelFMLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fmapBetween_comp_isometry (B i) (B j) (T i) (T j)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) ?_
  · rw [heatKernelMat_def, heatKernelMat_def,
      norm_sq_comm_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
        (isometryEigenMatrix_mul_transpose (B j) (T j))
        (isometryEigenMatrix_transpose_mul (B j) (T j))
        (isometryEigenMatrix_comm_heatKernel (B i) (T i) (t q))
        (isometryEigenMatrix_comm_heatKernel (B j) (T j) (t q))]
  · rw [norm_sq_orth_conj (isometryEigenMatrix_mul_transpose (B i) (T i))
      (isometryEigenMatrix_transpose_mul (B i) (T i))
      (isometryEigenMatrix_mul_transpose (B j) (T j))]

end MultiManifold

end Papers.arxiv_2204_13453

end

end
