module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v1),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02214.CNNArchitecture
public import Papers.arxiv_2302_02214.UnsupervisedLoss
public import Papers.arxiv_2302_02214.VariationalModel
public import Papers.arxiv_2302_02214.VariationalExistence

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.BoundedVariation.TotalVariation

/-!
# End-to-End Unsupervised CNN Lifting and Variational Segmentation Pipeline

This module unifies the convolutional decomposition-reconstruction architecture (`CNNArchitecture`),
the unsupervised lifting loss and unit-interval feature-map normalization (`UnsupervisedLoss`),
and the multichannel multiphase bounded-variation segmentation theory (`VariationalModel` and
`VariationalExistence`) of Gruber, Schwab, Court, Gizewski, and Haltmeier (`arXiv:2302.02214v1`)
under standard Lean axioms.

## Main declarations

- **Discrete-to-Hilbert bridge and CNN loss evaluation**:
  `gridToDiscreteImageSpace`, `gridToDiscreteImageSpace_apply`, `gridToDiscreteImageSpace_inner`,
  `gridToDiscreteImageSpace_norm_sq`, `SegmentationCNN.evalLoss`,
  `SegmentationCNN.evalLossEReal`, `SegmentationCNN.evalLoss_nonneg_of_nonneg`,
  `SegmentationCNN.evalLoss_eq_zero_iff`,
  `SegmentationCNN.evalLoss_eq_zero_of_balanced_orthogonal_recon`.
- **Unit-interval `[0, 1]` normalization and positive affine rescaling invariance**:
  `constLpInf`, `normalizeLpFeatureMap`, `coeFn_normalizeLpFeatureMap`,
  `ae_mem_Icc_normalizeLpFeatureMap`, `fidelityInf_affine_rescale`,
  `reducedEnergy_affine_rescale`, `cnnNormalizedFeatureMaps`,
  `ae_mem_Icc_cnnNormalizedFeatureMaps`, `cnnNormalizedFeatureMaps_eq_normalizeLpFeatureMap`.
- **End-to-end CNN variational segmentation existence**:
  `exists_cnn_segmentation_minimizer` and `fidelityInf_cnnNormalizedFeatureMaps_canonical`.
- **Intended-domain joint non-vacuity witness**:
  `exists_intended_domain_threeClass_witness` constructing a concrete `paperThreeClassCNN` with
  `NeuralNetwork.relu` activations and a non-zero `3 × 3` input image achieving zero unsupervised
  CNN loss, exact row-indicator `[0, 1]`-normalized feature maps on `(0, 3) × (0, 3)`, and a
  non-zero global minimizer of the `λ = 1 / 5` reduced segmentation energy with attained fidelity
  infimum and pairwise disjoint partition regions.

## Source correspondence

Formalizes the complete unsupervised CNN lifting, `[0, 1]` feature-map normalization, and
variational multichannel multiphase segmentation workflow from Section 2 and the three-phase
segmentation setting of Section 3 (`arXiv:2302.02214v1`).

## Formalization Notes

None.

## References

* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *Variational multichannel multiclass
  segmentation using unsupervised lifting with CNNs*, arXiv:2302.02214v1 (2023).
* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *A Joint Variational Multichannel
  Multiphase Segmentation Framework*, arXiv:2202.04680 (2022).
-/

@[expose] public section

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set Function
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace RealInnerProductSpace Pointwise

/-! ### Discrete-to-Hilbert Bridge and CNN Loss Evaluation -/

/-- Embed a discrete two-dimensional real grid `g : Fin H → Fin W → ℝ` into the Hilbert space
`DiscreteImageSpace H W` via `WithLp.equiv 2 (Fin H × Fin W → ℝ)`. -/
def gridToDiscreteImageSpace {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    DiscreteImageSpace H W :=
  (WithLp.equiv 2 (Fin H × Fin W → ℝ)).symm fun p ↦ g p.1 p.2

/-- Unfolding lemma for `gridToDiscreteImageSpace`. -/
lemma gridToDiscreteImageSpace_def {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    gridToDiscreteImageSpace g =
      (WithLp.equiv 2 (Fin H × Fin W → ℝ)).symm fun p ↦ g p.1 p.2 :=
  rfl

/-- Coordinate evaluation of `gridToDiscreteImageSpace g` at pixel `(i, j)`. -/
@[simp, grind =]
theorem gridToDiscreteImageSpace_apply {H W : ℕ} (g : Fin H → Fin W → ℝ)
    (i : Fin H) (j : Fin W) :
    gridToDiscreteImageSpace g (i, j) = g i j :=
  rfl

/-- `gridToDiscreteImageSpace` maps the zero grid to `0` in `DiscreteImageSpace H W`. -/
@[simp]
theorem gridToDiscreteImageSpace_zero {H W : ℕ} :
    gridToDiscreteImageSpace (0 : Fin H → Fin W → ℝ) = 0 := by
  ext ⟨i, j⟩; simp

/-- `gridToDiscreteImageSpace` preserves pointwise grid addition. -/
theorem gridToDiscreteImageSpace_add {H W : ℕ} (g₁ g₂ : Fin H → Fin W → ℝ) :
    gridToDiscreteImageSpace (g₁ + g₂) =
      gridToDiscreteImageSpace g₁ + gridToDiscreteImageSpace g₂ := by
  ext ⟨i, j⟩; simp

/-- `gridToDiscreteImageSpace` preserves scalar multiplication. -/
theorem gridToDiscreteImageSpace_smul {H W : ℕ} (c : ℝ) (g : Fin H → Fin W → ℝ) :
    gridToDiscreteImageSpace (c • g) = c • gridToDiscreteImageSpace g := by
  ext ⟨i, j⟩; simp

/-- `gridToDiscreteImageSpace` is injective. -/
theorem gridToDiscreteImageSpace_injective {H W : ℕ} :
    Function.Injective (gridToDiscreteImageSpace (H := H) (W := W)) := by
  intro g₁ g₂ h; ext i j; exact PiLp.ext_iff.mp h (i, j)

/-- Inner product of two embedded grids in `DiscreteImageSpace H W`. -/
theorem gridToDiscreteImageSpace_inner {H W : ℕ} (g₁ g₂ : Fin H → Fin W → ℝ) :
    ⟪gridToDiscreteImageSpace g₁, gridToDiscreteImageSpace g₂⟫_ℝ =
      ∑ i : Fin H, ∑ j : Fin W, g₁ i j * g₂ i j := by
  rw [DiscreteImageSpace.inner_eq]; simp

/-- Squared Euclidean norm of an embedded grid in `DiscreteImageSpace H W`. -/
theorem gridToDiscreteImageSpace_norm_sq {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    ‖gridToDiscreteImageSpace g‖ ^ 2 = ∑ i : Fin H, ∑ j : Fin W, g i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gridToDiscreteImageSpace_inner]; simp [sq]

private lemma singleChannel_eq_iff {H W : ℕ} (f₁ f₂ : Fin H → Fin W → Fin 1 → ℝ) :
    (gridToDiscreteImageSpace fun r s ↦ f₁ r s 0) =
        (gridToDiscreteImageSpace fun r s ↦ f₂ r s 0) ↔
      f₁ = f₂ := by
  constructor
  · intro h; ext r s c; rw [Fin.eq_zero c]
    exact congrFun (congrFun (gridToDiscreteImageSpace_injective h) r) s
  · intro h; rw [h]

namespace SegmentationCNN

/-- Evaluate the real-valued unsupervised CNN lifting loss `cnnLoss` on a single-channel input
image `f`, the extracted feature maps `S.decomp.extractFeatureMaps f`, and the reconstructed
image `S.reconstruct f`. -/
noncomputable def evalLoss {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (α₁ α₂ : ℝ) (f : Fin H → Fin W → Fin 1 → ℝ) : ℝ :=
  cnnLoss α₁ α₂
    (gridToDiscreteImageSpace fun r s ↦ f r s 0)
    (fun k ↦ gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k))
    (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0)

/-- Unfolding lemma for `SegmentationCNN.evalLoss`. -/
lemma evalLoss_def {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (α₁ α₂ : ℝ) (f : Fin H → Fin W → Fin 1 → ℝ) :
    S.evalLoss α₁ α₂ f =
      cnnLoss α₁ α₂
        (gridToDiscreteImageSpace fun r s ↦ f r s 0)
        (fun k ↦ gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k))
        (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0) :=
  rfl

/-- Evaluate the extended-real guarded unsupervised CNN lifting loss `cnnLossEReal` on a
single-channel input image `f`, its extracted feature maps, and its reconstruction. -/
noncomputable def evalLossEReal {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (α₁ α₂ : ℝ) (f : Fin H → Fin W → Fin 1 → ℝ) : EReal :=
  cnnLossEReal α₁ α₂
    (gridToDiscreteImageSpace fun r s ↦ f r s 0)
    (fun k ↦ gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k))
    (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0)

/-- Unfolding lemma for `SegmentationCNN.evalLossEReal`. -/
lemma evalLossEReal_def {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (α₁ α₂ : ℝ) (f : Fin H → Fin W → Fin 1 → ℝ) :
    S.evalLossEReal α₁ α₂ f =
      cnnLossEReal α₁ α₂
        (gridToDiscreteImageSpace fun r s ↦ f r s 0)
        (fun k ↦ gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k))
        (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0) :=
  rfl

/-- `S.evalLoss α₁ α₂ f` is nonnegative when `0 ≤ α₁`, `0 ≤ α₂`, `α₁ + α₂ ≤ 1`, every
extracted feature map is non-zero, and all extracted feature maps are entrywise nonnegative. -/
theorem evalLoss_nonneg_of_nonneg {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₁₂ : α₁ + α₂ ≤ 1)
    (f : Fin H → Fin W → Fin 1 → ℝ)
    (hne : ∀ k : Fin K, S.decomp.extractFeatureMaps f k ≠ 0)
    (hnonneg : ∀ k : Fin K, ∀ r : Fin H, ∀ s : Fin W,
      0 ≤ S.decomp.extractFeatureMaps f k r s) :
    0 ≤ S.evalLoss α₁ α₂ f := by
  refine cnnLoss_nonneg_of_inner_nonneg hα₁ hα₂ hα₁₂ _ _ (fun k hk ↦ ?_) (fun k j _ ↦ ?_) _
  · exact hne k (gridToDiscreteImageSpace_injective (hk.trans gridToDiscreteImageSpace_zero.symm))
  · rw [gridToDiscreteImageSpace_inner]
    exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hnonneg k r s) (hnonneg j r s)

/-- Characterization of zero unsupervised CNN loss `S.evalLoss α₁ α₂ f = 0` under positive weights
`0 < α₁`, `0 < α₂`, `α₁ + α₂ < 1` and non-zero, non-collinear, nonnegative-inner-product
feature maps. -/
theorem evalLoss_eq_zero_iff {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ < 1)
    (f : Fin H → Fin W → Fin 1 → ℝ)
    (hne : ∀ k : Fin K, S.decomp.extractFeatureMaps f k ≠ 0)
    (hinner : ∀ k j : Fin K, k ≠ j →
      0 ≤ ∑ r : Fin H, ∑ s : Fin W,
        S.decomp.extractFeatureMaps f k r s * S.decomp.extractFeatureMaps f j r s)
    (hcol : ∀ k j : Fin K, k ≠ j →
      ⟪gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k),
        gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f j)⟫_ℝ <
      ‖gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k)‖ *
        ‖gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f j)‖) :
    S.evalLoss α₁ α₂ f = 0 ↔
      (∀ k : Fin K,
        ‖gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k)‖ =
          (1 / (K : ℝ)) * ‖gridToDiscreteImageSpace fun r s ↦ f r s 0‖) ∧
      (∀ k j : Fin K, k ≠ j →
        ∑ r : Fin H, ∑ s : Fin W,
          S.decomp.extractFeatureMaps f k r s * S.decomp.extractFeatureMaps f j r s = 0) ∧
      S.reconstruct f = f := by
  have hne' : ∀ k : Fin K, gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k) ≠ 0 :=
    fun k hk ↦
      hne k (gridToDiscreteImageSpace_injective (hk.trans gridToDiscreteImageSpace_zero.symm))
  have hinner' : ∀ k j : Fin K, k ≠ j →
      0 ≤ ⟪gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k),
        gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f j)⟫_ℝ := fun k j hkj ↦ by
    rw [gridToDiscreteImageSpace_inner]; exact hinner k j hkj
  rw [evalLoss_def, cnnLoss_eq_zero_iff hα₁ hα₂ hα₁₂ _ _ hne' hinner' hcol]
  simp_rw [gridToDiscreteImageSpace_inner, singleChannel_eq_iff]

/-- If the extracted feature maps of `S` on `f` have balanced norms `(1 / K) * ‖f‖`, are pairwise
orthogonal, and `S.reconstruct f = f`, then both `S.evalLoss α₁ α₂ f` and `S.evalLossEReal α₁ α₂ f`
vanish (for `0 < K` and `f ≠ 0`). -/
theorem evalLoss_eq_zero_of_balanced_orthogonal_recon {hiddenCh K H W : ℕ} (hK : 0 < K)
    (S : SegmentationCNN hiddenCh K) (α₁ α₂ : ℝ) (f : Fin H → Fin W → Fin 1 → ℝ)
    (hf : f ≠ 0)
    (hnorm : ∀ k : Fin K,
      ‖gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k)‖ =
        (1 / (K : ℝ)) * ‖gridToDiscreteImageSpace fun r s ↦ f r s 0‖)
    (horth : ∀ k j : Fin K, k ≠ j →
      ∑ r : Fin H, ∑ s : Fin W,
        S.decomp.extractFeatureMaps f k r s * S.decomp.extractFeatureMaps f j r s = 0)
    (hrecon : S.reconstruct f = f) :
    S.evalLoss α₁ α₂ f = 0 ∧ S.evalLossEReal α₁ α₂ f = 0 := by
  let f₀ : DiscreteImageSpace H W := gridToDiscreteImageSpace fun r s ↦ f r s 0
  let ψ : Fin K → DiscreteImageSpace H W :=
    fun k ↦ gridToDiscreteImageSpace (S.decomp.extractFeatureMaps f k)
  have hf₀ : f₀ ≠ 0 := fun h ↦
    hf ((singleChannel_eq_iff f 0).mp (h.trans gridToDiscreteImageSpace_zero.symm))
  have hψne : ∀ k : Fin K, ψ k ≠ 0 := by
    intro k hk
    have hk0 : ‖ψ k‖ = 0 := by rw [hk, norm_zero]
    rw [hnorm k, mul_eq_zero] at hk0
    rcases hk0 with hK0 | hf0
    · linarith [one_div_pos.mpr (Nat.cast_pos.mpr hK : (0 : ℝ) < K)]
    · exact hf₀ (norm_eq_zero.mp hf0)
  have horth' : ∀ k j : Fin K, k ≠ j → ⟪ψ k, ψ j⟫_ℝ = 0 := fun k j hkj ↦ by
    rw [gridToDiscreteImageSpace_inner]; exact horth k j hkj
  have hnorm' : ∀ k : Fin K, ‖ψ k‖ = (K : ℝ)⁻¹ * ‖f₀‖ := fun k ↦ by
    simpa [one_div] using hnorm k
  have h1 : normBalanceLoss α₁ f₀ ψ = 0 := by simp [normBalanceLoss_def, hnorm']
  have h2 : incoherenceLoss α₂ ψ = 0 := by
    rw [incoherenceLoss_def]
    have hterm : ∀ k j : Fin K,
        (if k = j then (0 : ℝ) else pairIncoherenceTerm (ψ k) (ψ j)) = 0 := fun k j ↦ by
      split_ifs with hkj
      · rfl
      · simp [pairIncoherenceTerm_def, horth' k j hkj]
    simp_rw [hterm]; simp
  have h3 : reconstructionLoss α₁ α₂ f₀
      (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0) = 0 := by
    have hrec : (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0) = f₀ :=
      (singleChannel_eq_iff (S.reconstruct f) f).mpr hrecon
    simp [reconstructionLoss_def, hrec]
  have hloss : S.evalLoss α₁ α₂ f = 0 := by
    change cnnLoss α₁ α₂ f₀ ψ (gridToDiscreteImageSpace fun r s ↦ S.reconstruct f r s 0) = 0
    rw [cnnLoss_def, h1, h2, h3]; ring
  refine ⟨hloss, ?_⟩
  have hcoe : S.evalLossEReal α₁ α₂ f = (S.evalLoss α₁ α₂ f : EReal) := by
    refine (cnnLossEReal_eq_coe_iff α₁ α₂ f₀ ψ _).mpr ⟨hψne, fun k j hkj ↦ ?_⟩
    rw [horth' k j hkj]
    exact (mul_pos (norm_pos_iff.mpr (hψne k)) (norm_pos_iff.mpr (hψne j))).ne'.symm
  rw [hcoe, hloss, EReal.coe_zero]

end SegmentationCNN

/-! ### Unit-Interval `[0, 1]` Normalization and Affine Rescaling Invariance -/

section NormalizationAndScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]

/-- Constant function in `L^\infty(\Omega)` on a finite-volume open domain `Ω`. -/
noncomputable def constLpInf {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    (c : ℝ) : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)) :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ.lt_top⟩
  MeasureTheory.Lp.const ⊤ (volume.restrict (Ω : Set E)) c

omit [OpensMeasurableSpace E] in
/-- Almost-everywhere evaluation of `constLpInf hΩ c` on `Ω`. -/
theorem coeFn_constLpInf {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    (c : ℝ) :
    (constLpInf hΩ c : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ.lt_top⟩
  exact MeasureTheory.Lp.coeFn_const ⊤ (volume.restrict (Ω : Set E)) c

/-- Affine `[0, 1]` normalization of an `L^\infty(\Omega)` feature map `ψ` with respect to bounds
`m` and `M`, mapping `ψ` to `(M - m)⁻¹ • (ψ - m)` when `m < M` and `0` otherwise. -/
noncomputable def normalizeLpFeatureMap {Ω : TopologicalSpace.Opens E}
    (hΩ : volume (Ω : Set E) ≠ ⊤) (m M : ℝ)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)) :=
  if m < M then
    (M - m)⁻¹ • (ψ - constLpInf hΩ m)
  else
    0

omit [OpensMeasurableSpace E] in
/-- Unfolding lemma for `normalizeLpFeatureMap`. -/
lemma normalizeLpFeatureMap_def {Ω : TopologicalSpace.Opens E}
    (hΩ : volume (Ω : Set E) ≠ ⊤) (m M : ℝ)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    normalizeLpFeatureMap hΩ m M ψ =
      if m < M then (M - m)⁻¹ • (ψ - constLpInf hΩ m) else 0 :=
  rfl

omit [OpensMeasurableSpace E] in
/-- Almost-everywhere pointwise formula for `normalizeLpFeatureMap hΩ m M ψ`. -/
theorem coeFn_normalizeLpFeatureMap {Ω : TopologicalSpace.Opens E}
    (hΩ : volume (Ω : Set E) ≠ ⊤) (m M : ℝ)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    (normalizeLpFeatureMap hΩ m M ψ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ normalizeUnitInterval m M (ψ x) := by
  rw [normalizeLpFeatureMap_def]
  split_ifs with hlt
  · filter_upwards [MeasureTheory.Lp.coeFn_smul (M - m)⁻¹ (ψ - constLpInf hΩ m),
      MeasureTheory.Lp.coeFn_sub ψ (constLpInf hΩ m),
      coeFn_constLpInf hΩ m] with x hsm hsub hconst
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hconst, smul_eq_mul, normalizeUnitInterval_def]
    simp only [hlt, ↓reduceIte, div_eq_inv_mul]
  · filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (Ω : Set E))] with x hzero
    rw [hzero, Pi.zero_apply, normalizeUnitInterval_def]
    simp only [hlt, ↓reduceIte]

omit [OpensMeasurableSpace E] in
/-- If `m ≤ ψ x ≤ M` almost everywhere on `Ω`, then `normalizeLpFeatureMap hΩ m M ψ x` lies in
`[0, 1]` almost everywhere on `Ω`. -/
theorem ae_mem_Icc_normalizeLpFeatureMap {Ω : TopologicalSpace.Opens E}
    (hΩ : volume (Ω : Set E) ≠ ⊤) {m M : ℝ}
    {ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))}
    (hm : (fun _ ↦ m) ≤ᵐ[volume.restrict (Ω : Set E)] ψ)
    (hM : ψ ≤ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      normalizeLpFeatureMap hΩ m M ψ x ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [coeFn_normalizeLpFeatureMap hΩ m M ψ, hm, hM] with x hx hmx hxM
  rw [hx]
  exact normalizeUnitInterval_mem_Icc hmx hxM

/-- Positive affine rescaling of `fidelityTerm` when `φ'_k = s * φ_k + t_k` almost everywhere on
`Ω`. -/
theorem fidelityTerm_affine_rescale_of_ae {Ω : TopologicalSpace.Opens E} {K : ℕ}
    (s : ℝ) (t : Fin K → ℝ) (φ φ' : FeatureMaps E Ω K)
    (hφ' : ∀ k : Fin K, (φ' k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ s * φ k x + t k)
    (u : Fin K → TauCeti.BV volume Ω) (a b : Fin K → ℝ) :
    fidelityTerm Ω φ' u (fun k ↦ s * a k + t k) (fun k ↦ s * b k + t k) =
      s ^ 2 * fidelityTerm Ω φ u a b := by
  rw [fidelityTerm_def, fidelityTerm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hae :
      (fun x ↦ ((s * a k + t k - φ' k x) ^ 2 * u k x +
          (s * b k + t k - φ' k x) ^ 2 * (1 - u k x))) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ s ^ 2 * ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) := by
    filter_upwards [hφ' k] with x hx
    rw [hx]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- Positive affine rescaling invariance of `fidelityInf` when `φ'_k = s * φ_k + t_k` almost
everywhere on `Ω` for `0 < s`. -/
theorem fidelityInf_affine_rescale_of_ae {Ω : TopologicalSpace.Opens E} {K : ℕ}
    {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ φ' : FeatureMaps E Ω K)
    (hφ' : ∀ k : Fin K, (φ' k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ s * φ k x + t k)
    (u : Fin K → TauCeti.BV volume Ω) :
    fidelityInf Ω φ' u = s ^ 2 * fidelityInf Ω φ u := by
  rw [fidelityInf_def, fidelityInf_def]
  let S : Set ℝ :=
    Set.range fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ u p.1 p.2
  let S' : Set ℝ :=
    Set.range fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ fidelityTerm Ω φ' u p.1 p.2
  have hrange : S' = s ^ 2 • S := by
    ext y
    simp only [S', S, Set.mem_smul_set, Set.mem_range, smul_eq_mul, Prod.exists]
    constructor
    · rintro ⟨a', b', rfl⟩
      refine ⟨fidelityTerm Ω φ u (fun k ↦ (a' k - t k) / s) (fun k ↦ (b' k - t k) / s),
        ⟨_, _, rfl⟩, ?_⟩
      have ha' : (fun k ↦ s * ((a' k - t k) / s) + t k) = a' := by
        ext k
        field_simp [hs.ne']
        ring
      have hb' : (fun k ↦ s * ((b' k - t k) / s) + t k) = b' := by
        ext k
        field_simp [hs.ne']
        ring
      have hterm := fidelityTerm_affine_rescale_of_ae s t φ φ' hφ' u
        (fun k ↦ (a' k - t k) / s) (fun k ↦ (b' k - t k) / s)
      rw [ha', hb'] at hterm
      exact hterm.symm
    · rintro ⟨z, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨fun k ↦ s * a k + t k, fun k ↦ s * b k + t k,
        fidelityTerm_affine_rescale_of_ae s t φ φ' hφ' u a b⟩
  change sInf S' = s ^ 2 * sInf S
  rw [hrange, Real.sInf_smul_of_nonneg (sq_nonneg s), smul_eq_mul]

/-- Positive affine rescaling invariance of `fidelityInf` when
`φ'_k = s • φ_k + constLpInf hΩ (t_k)` with `0 < s`. -/
theorem fidelityInf_affine_rescale {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    {K : ℕ} {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) :
    fidelityInf Ω (fun k ↦ s • φ k + constLpInf hΩ (t k)) u =
      s ^ 2 * fidelityInf Ω φ u := by
  refine fidelityInf_affine_rescale_of_ae hs t φ _ (fun k ↦ ?_) u
  filter_upwards [MeasureTheory.Lp.coeFn_add (s • φ k) (constLpInf hΩ (t k)),
    MeasureTheory.Lp.coeFn_smul s (φ k), coeFn_constLpInf hΩ (t k)] with x hadd hsm hc
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hc, smul_eq_mul]

/-- Positive affine rescaling invariance of `fidelityInf` with `MeasureTheory.Lp.const` when
`[IsFiniteMeasure (volume.restrict (Ω : Set E))]`. -/
theorem fidelityInf_affine_rescale_const {Ω : TopologicalSpace.Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {K : ℕ}
    {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ : FeatureMaps E Ω K)
    (u : Fin K → TauCeti.BV volume Ω) :
    fidelityInf Ω
      (fun k ↦ s • φ k + MeasureTheory.Lp.const ⊤ (volume.restrict (Ω : Set E)) (t k)) u =
      s ^ 2 * fidelityInf Ω φ u := by
  have hΩ : volume (Ω : Set E) ≠ ⊤ := by
    simpa using measure_ne_top (volume.restrict (Ω : Set E)) Set.univ
  exact fidelityInf_affine_rescale hΩ hs t φ u

/-- Positive affine rescaling invariance of `reducedEnergy` when `φ'_k = s * φ_k + t_k` almost
everywhere on `Ω` (`0 < s`) and `lam' = s ^ 2 * lam`. -/
theorem reducedEnergy_affine_rescale_of_ae {Ω : TopologicalSpace.Opens E} {K : ℕ}
    {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ φ' : FeatureMaps E Ω K)
    (hφ' : ∀ k : Fin K, (φ' k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ s * φ k x + t k)
    (lam : ℝ) (u : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω φ' (s ^ 2 * lam) u =
      ((s ^ 2 : ℝ) : EReal) * reducedEnergy Ω φ lam u := by
  by_cases hu : u ∈ admissibleSet Ω K
  · rw [reducedEnergy_of_mem Ω φ' (s ^ 2 * lam) hu, reducedEnergy_of_mem Ω φ lam hu,
      fidelityInf_affine_rescale_of_ae hs t φ φ' hφ' u, ← EReal.coe_mul]
    congr 1
    ring
  · rw [reducedEnergy_of_notMem Ω φ' (s ^ 2 * lam) hu, reducedEnergy_of_notMem Ω φ lam hu,
      EReal.coe_mul_top_of_pos (sq_pos_of_pos hs)]

/-- Positive affine rescaling invariance of `reducedEnergy` when
`φ'_k = s • φ_k + constLpInf hΩ (t_k)` (`0 < s`) and `lam' = s ^ 2 * lam`. -/
theorem reducedEnergy_affine_rescale {Ω : TopologicalSpace.Opens E} (hΩ : volume (Ω : Set E) ≠ ⊤)
    {K : ℕ} {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω (fun k ↦ s • φ k + constLpInf hΩ (t k)) (s ^ 2 * lam) u =
      ((s ^ 2 : ℝ) : EReal) * reducedEnergy Ω φ lam u := by
  refine reducedEnergy_affine_rescale_of_ae hs t φ _ (fun k ↦ ?_) lam u
  filter_upwards [MeasureTheory.Lp.coeFn_add (s • φ k) (constLpInf hΩ (t k)),
    MeasureTheory.Lp.coeFn_smul s (φ k), coeFn_constLpInf hΩ (t k)] with x hadd hsm hc
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hc, smul_eq_mul]

/-- Positive affine rescaling invariance of `reducedEnergy` with `MeasureTheory.Lp.const` when
`[IsFiniteMeasure (volume.restrict (Ω : Set E))]`. -/
theorem reducedEnergy_affine_rescale_const {Ω : TopologicalSpace.Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {K : ℕ}
    {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ) (φ : FeatureMaps E Ω K) (lam : ℝ)
    (u : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω
      (fun k ↦ s • φ k + MeasureTheory.Lp.const ⊤ (volume.restrict (Ω : Set E)) (t k))
      (s ^ 2 * lam) u =
      ((s ^ 2 : ℝ) : EReal) * reducedEnergy Ω φ lam u := by
  have hΩ : volume (Ω : Set E) ≠ ⊤ := by
    simpa using measure_ne_top (volume.restrict (Ω : Set E)) Set.univ
  exact reducedEnergy_affine_rescale hΩ hs t φ lam u

/-- Positive affine rescaling of feature maps together with quadratic rescaling `s ^ 2 * lam` of
the regularisation weight preserves the order of `reducedEnergy` across all `BV(\Omega)^K`
tuples, and hence preserves global minimizers. -/
theorem reducedEnergy_affine_rescale_le_iff {Ω : TopologicalSpace.Opens E}
    (hΩ : volume (Ω : Set E) ≠ ⊤) {K : ℕ} {s : ℝ} (hs : 0 < s) (t : Fin K → ℝ)
    (φ : FeatureMaps E Ω K) (lam : ℝ) (u v : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω (fun k ↦ s • φ k + constLpInf hΩ (t k)) (s ^ 2 * lam) u ≤
        reducedEnergy Ω (fun k ↦ s • φ k + constLpInf hΩ (t k)) (s ^ 2 * lam) v ↔
      reducedEnergy Ω φ lam u ≤ reducedEnergy Ω φ lam v := by
  let φ' : FeatureMaps E Ω K := fun k ↦ s • φ k + constLpInf hΩ (t k)
  change reducedEnergy Ω φ' (s ^ 2 * lam) u ≤ reducedEnergy Ω φ' (s ^ 2 * lam) v ↔
    reducedEnergy Ω φ lam u ≤ reducedEnergy Ω φ lam v
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  by_cases hv : v ∈ admissibleSet Ω K
  · by_cases hu : u ∈ admissibleSet Ω K
    · rw [reducedEnergy_of_mem Ω φ' (s ^ 2 * lam) hu, reducedEnergy_of_mem Ω φ' (s ^ 2 * lam) hv,
        reducedEnergy_of_mem Ω φ lam hu, reducedEnergy_of_mem Ω φ lam hv,
        fidelityInf_affine_rescale hΩ hs t φ u, fidelityInf_affine_rescale hΩ hs t φ v,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      have h1 : (s ^ 2 * lam) * tvRegularizerReal Ω u + s ^ 2 * fidelityInf Ω φ u =
          s ^ 2 * (lam * tvRegularizerReal Ω u + fidelityInf Ω φ u) := by ring
      have h2 : (s ^ 2 * lam) * tvRegularizerReal Ω v + s ^ 2 * fidelityInf Ω φ v =
          s ^ 2 * (lam * tvRegularizerReal Ω v + fidelityInf Ω φ v) := by ring
      rw [h1, h2, mul_le_mul_iff_right₀ hs2]
    · have h1 := reducedEnergy_of_mem Ω φ' (s ^ 2 * lam) hv
      have h2 := reducedEnergy_of_mem Ω φ lam hv
      rw [reducedEnergy_of_notMem Ω φ' (s ^ 2 * lam) hu,
        reducedEnergy_of_notMem Ω φ lam hu, h1, h2]
      simp only [top_le_iff, EReal.coe_ne_top]
  · rw [reducedEnergy_of_notMem Ω φ' (s ^ 2 * lam) hv, reducedEnergy_of_notMem Ω φ lam hv]
    simp

end NormalizationAndScaling

/-! ### Normalized CNN Feature Maps and End-to-End Variational Pipeline -/

/-- Apply `[0, 1]` min-max normalization `normalizeGridFeatureMap hH hW` to every channel of
`S.decomp.extractFeatureMaps f` and embed the normalized feature maps into
`L^\infty(\mathrm{rectDomain2D}\, H\, W)`. -/
noncomputable def cnnNormalizedFeatureMaps {hiddenCh K H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (S : SegmentationCNN hiddenCh K) (f : Fin H → Fin W → Fin 1 → ℝ) :
    FeatureMaps (EuclideanSpace ℝ (Fin 2)) (rectDomain2D H W) K :=
  fun k ↦ gridToLpInf (normalizeGridFeatureMap hH hW (S.decomp.extractFeatureMaps f k))

/-- Unfolding lemma for `cnnNormalizedFeatureMaps`. -/
lemma cnnNormalizedFeatureMaps_def {hiddenCh K H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (S : SegmentationCNN hiddenCh K) (f : Fin H → Fin W → Fin 1 → ℝ) :
    cnnNormalizedFeatureMaps hH hW S f =
      fun k ↦ gridToLpInf (normalizeGridFeatureMap hH hW (S.decomp.extractFeatureMaps f k)) :=
  rfl

/-- Channelwise evaluation formula for `cnnNormalizedFeatureMaps`. -/
@[simp, grind =]
lemma cnnNormalizedFeatureMaps_apply {hiddenCh K H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (S : SegmentationCNN hiddenCh K) (f : Fin H → Fin W → Fin 1 → ℝ) (k : Fin K) :
    cnnNormalizedFeatureMaps hH hW S f k =
      gridToLpInf (normalizeGridFeatureMap hH hW (S.decomp.extractFeatureMaps f k)) :=
  rfl

/-- Every channel of `cnnNormalizedFeatureMaps hH hW S f` takes values in `[0, 1]` almost
everywhere on `rectDomain2D H W`. -/
theorem ae_mem_Icc_cnnNormalizedFeatureMaps {hiddenCh K H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (S : SegmentationCNN hiddenCh K) (f : Fin H → Fin W → Fin 1 → ℝ) (k : Fin K) :
    ∀ᵐ x ∂volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))),
      cnnNormalizedFeatureMaps hH hW S f k x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := gridToLpInf_nonneg
    (fun i j ↦ (normalizeGridFeatureMap_mem_Icc hH hW (S.decomp.extractFeatureMaps f k) i j).1)
  have h1 := gridToLpInf_le_one
    (fun i j ↦ (normalizeGridFeatureMap_mem_Icc hH hW (S.decomp.extractFeatureMaps f k) i j).2)
  filter_upwards [h0, h1] with x hx0 hx1
  exact ⟨hx0, hx1⟩

/-- Channel `k` of `cnnNormalizedFeatureMaps hH hW S f` coincides in `L^\infty(\Omega)` with
`normalizeLpFeatureMap` applied to `S.featureMaps f k` using the channel's grid minimum and
maximum. -/
theorem cnnNormalizedFeatureMaps_eq_normalizeLpFeatureMap {hiddenCh K H W : ℕ}
    (hH : 0 < H) (hW : 0 < W) (S : SegmentationCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) (k : Fin K) :
    let ψ := S.decomp.extractFeatureMaps f k
    let vals : Finset ℝ := Finset.univ.image (fun p : Fin H × Fin W ↦ ψ p.1 p.2)
    let hvals : vals.Nonempty :=
      ⟨ψ ⟨0, hH⟩ ⟨0, hW⟩, Finset.mem_image.mpr ⟨(⟨0, hH⟩, ⟨0, hW⟩), Finset.mem_univ _, rfl⟩⟩
    cnnNormalizedFeatureMaps hH hW S f k =
      normalizeLpFeatureMap (volume_rectDomain2D_ne_top H W)
        (vals.min' hvals) (vals.max' hvals) (S.featureMaps f k) := by
  intro ψ vals hvals
  set m := vals.min' hvals
  set M := vals.max' hvals
  ext1
  have hnorm_ae :
      (cnnNormalizedFeatureMaps hH hW S f k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))]
        gridToEuclideanFun (normalizeGridFeatureMap hH hW ψ) :=
    gridToLpInf_ae_eq (normalizeGridFeatureMap hH hW ψ)
  have hlp_ae :
      (normalizeLpFeatureMap (volume_rectDomain2D_ne_top H W) m M (S.featureMaps f k) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ normalizeUnitInterval m M (gridToEuclideanFun ψ x) := by
    filter_upwards [coeFn_normalizeLpFeatureMap (volume_rectDomain2D_ne_top H W) m M
        (S.featureMaps f k),
      gridToLpInf_ae_eq ψ] with x hx1 hx2
    rw [hx1]
    congr 1
  filter_upwards [hnorm_ae, hlp_ae,
    ae_restrict_mem (rectDomain2D H W).isOpen.measurableSet] with x hx1 hx2 hxΩ
  rw [hx1, hx2]
  rcases (mem_rectDomain2D_iff H W x).mp hxΩ with ⟨hx0_pos, hx0_lt, hx1_pos, hx1_lt⟩
  let i : Fin H := ⟨Nat.floor (x 0), Nat.floor_lt hx0_pos.le |>.mpr hx0_lt⟩
  let j : Fin W := ⟨Nat.floor (x 1), Nat.floor_lt hx1_pos.le |>.mpr hx1_lt⟩
  have hi0 : (i : ℝ) ≤ x 0 := Nat.floor_le hx0_pos.le
  have hi1 : x 0 < (i + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 0)
  have hj0 : (j : ℝ) ≤ x 1 := Nat.floor_le hx1_pos.le
  have hj1 : x 1 < (j + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 1)
  rw [gridToEuclideanFun_pixel (normalizeGridFeatureMap hH hW ψ) hi0 hi1 hj0 hj1,
    gridToEuclideanFun_pixel ψ hi0 hi1 hj0 hj1]
  rfl

/-- For any admissible BV tuple `u` on `rectDomain2D H W`, the canonical fidelity minimizer
attains `fidelityInf` at the `[0, 1]`-normalized CNN feature maps. -/
theorem fidelityInf_cnnNormalizedFeatureMaps_canonical {hiddenCh K H W : ℕ}
    (hH : 0 < H) (hW : 0 < W) (S : SegmentationCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) {u : Fin K → TauCeti.BV volume (rectDomain2D H W)}
    (hu : u ∈ admissibleSet (rectDomain2D H W) K) :
    fidelityInf (rectDomain2D H W) (cnnNormalizedFeatureMaps hH hW S f) u =
      fidelityTerm (rectDomain2D H W) (cnnNormalizedFeatureMaps hH hW S f) u
        (canonicalFidelityMinimizer (volume_rectDomain2D_ne_top H W) u
          (cnnNormalizedFeatureMaps hH hW S f)).1
        (canonicalFidelityMinimizer (volume_rectDomain2D_ne_top H W) u
          (cnnNormalizedFeatureMaps hH hW S f)).2 :=
  fidelityInf_eq_fidelityTerm_canonical (volume_rectDomain2D_ne_top H W)
    (cnnNormalizedFeatureMaps hH hW S f) hu

/-- **End-to-End CNN Variational Segmentation Theorem.** Given any `H × W` single-channel input
image `f` (`0 < H`, `0 < W`), any `SegmentationCNN hiddenCh K`, and any regularisation weight
`0 < lam`:
1. Every channel of `cnnNormalizedFeatureMaps hH hW S f` takes values in `[0, 1]` almost everywhere
   on `rectDomain2D H W`;
2. There exists a global minimizer `u_star ∈ admissibleSet (rectDomain2D H W) K` of the reduced
   segmentation energy `reducedEnergy (rectDomain2D H W) (cnnNormalizedFeatureMaps hH hW S f) lam`;
3. `canonicalFidelityMinimizer` belongs to `fidelityMinimizerSet` and attains `fidelityInf` at
   `u_star`;
4. The induced `(K + 1)`-phase partition regions `partitionRegion (rectDomain2D H W) u_star` are
   pairwise disjoint subsets of `rectDomain2D H W`. -/
theorem exists_cnn_segmentation_minimizer {H W hiddenCh K : ℕ}
    (hH : 0 < H) (hW : 0 < W) (S : SegmentationCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ k : Fin K,
      ∀ᵐ x ∂volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))),
        cnnNormalizedFeatureMaps hH hW S f k x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ u_star ∈ admissibleSet (rectDomain2D H W) K,
      (∀ u : Fin K → TauCeti.BV volume (rectDomain2D H W),
        reducedEnergy (rectDomain2D H W) (cnnNormalizedFeatureMaps hH hW S f) lam u_star ≤
          reducedEnergy (rectDomain2D H W) (cnnNormalizedFeatureMaps hH hW S f) lam u) ∧
      canonicalFidelityMinimizer (volume_rectDomain2D_ne_top H W) u_star
        (cnnNormalizedFeatureMaps hH hW S f) ∈
        fidelityMinimizerSet (volume_rectDomain2D_ne_top H W) u_star
          (cnnNormalizedFeatureMaps hH hW S f) ∧
      Pairwise (Disjoint on partitionRegion (rectDomain2D H W) u_star) ∧
      ∀ k : Fin (K + 1),
        partitionRegion (rectDomain2D H W) u_star k ⊆
          (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨ae_mem_Icc_cnnNormalizedFeatureMaps hH hW S f, ?_⟩
  obtain ⟨u_star, hu_star, hmin⟩ :=
    exists_global_minimizer_reducedEnergy (isBounded_rectDomain2D H W)
      (cnnNormalizedFeatureMaps hH hW S f) hlam
  exact ⟨u_star, hu_star, hmin,
    canonicalFidelityMinimizer_mem (volume_rectDomain2D_ne_top H W) u_star
      (cnnNormalizedFeatureMaps hH hW S f),
    pairwise_disjoint_partitionRegion (rectDomain2D H W) u_star,
    partitionRegion_subset (rectDomain2D H W) u_star⟩

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witness on `(0, 3) × (0, 3)` -/

private lemma add_one_lt_samePadTotal3 {n : ℕ} (r : Fin n) :
    r.1 + 1 < n + NeuralNetwork.samePadTotal 3 := by
  rw [NeuralNetwork.samePadTotal_def]
  omega

private lemma validOutDim_add_lt_samePad3 {n : ℕ}
    (r : Fin (NeuralNetwork.validOutDim (n + NeuralNetwork.samePadTotal 3) 3)) (k : Fin 3) :
    r.1 + k.1 < n + NeuralNetwork.samePadTotal 3 := by
  have hr : r.1 < n := by
    simpa [NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)] using r.2
  change r.1 + k.1 < n + (3 - 1)
  omega

private lemma eval_center_kernel_3x3 {inCh outCh inH inW : ℕ} (B : ConvBlock2D inCh outCh 3 3)
    (hcenter : ∀ c (kh kw : Fin 3) i, ¬ (kh.1 = 1 ∧ kw.1 = 1) → B.layer.kernel c kh kw i = 0)
    (x : Fin inH → Fin inW → Fin inCh → ℝ) (r : Fin inH) (s : Fin inW) (c : Fin outCh) :
    B.eval (by decide) (by decide) x r s c =
      B.act ((∑ i : Fin inCh, B.layer.kernel c 1 1 i * x r s i) + B.layer.bias c) := by
  rw [ConvBlock2D.eval_apply, NeuralNetwork.Conv2DLayer.sameEval_apply,
    NeuralNetwork.Conv2DLayer.validEval_apply]
  congr 2
  have hkh : ∀ kh : Fin 3, kh ≠ 1 →
      (∑ kw : Fin 3, ∑ i : Fin inCh, B.layer.kernel c kh kw i *
        NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
          (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
          ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kh.1,
            validOutDim_add_lt_samePad3 _ kh⟩
          ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
            validOutDim_add_lt_samePad3 _ kw⟩ i) = 0 := fun kh hne ↦
    Finset.sum_eq_zero fun kw _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [hcenter c kh kw i (fun h ↦ hne (Fin.ext h.1)), zero_mul]
  rw [Finset.sum_eq_single (1 : Fin 3) (fun kh _ hne ↦ hkh kh hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hkw : ∀ kw : Fin 3, kw ≠ 1 →
      (∑ i : Fin inCh, B.layer.kernel c 1 kw i *
        NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
          (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
          ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
            (1 : Fin 3).1, validOutDim_add_lt_samePad3 _ 1⟩
          ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
            validOutDim_add_lt_samePad3 _ kw⟩ i) = 0 := fun kw hne ↦
    Finset.sum_eq_zero fun i _ ↦ by rw [hcenter c 1 kw i (fun h ↦ hne (Fin.ext h.2)), zero_mul]
  rw [Finset.sum_eq_single (1 : Fin 3) (fun kw _ hne ↦ hkw kw hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : NeuralNetwork.samePadBefore 3 = 1 := NeuralNetwork.samePadBefore_two_mul_add_one 1
  have hz :
      NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
        (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
        ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
          (1 : Fin 3).1, validOutDim_add_lt_samePad3 _ 1⟩
        ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
          (1 : Fin 3).1, validOutDim_add_lt_samePad3 _ 1⟩ i = x r s i := by
    rw [NeuralNetwork.zeroPad2D_of_mem x (by dsimp; omega) (by dsimp; have := r.2; omega)
      (by dsimp; omega) (by dsimp; have := s.2; omega) i]
    simp [hp]
  rw [hz]

private lemma sum_fin32_tail_zero {f : Fin 32 → ℝ} (hf : ∀ i : Fin 32, 3 ≤ i.1 → f i = 0) :
    ∑ i : Fin 32, f i = f 0 + f 1 + f 2 := by
  have hsplit : (∑ i : Fin 32, f i) = ∑ i ∈ ({0, 1, 2} : Finset (Fin 32)), f i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i (by omega)).symm
  rw [hsplit]; simp [add_assoc]

private def pipelineInput3x3 : Fin 3 → Fin 3 → Fin 1 → ℝ :=
  fun r _ _ ↦ if r.1 = 0 then 1 else if r.1 = 1 then 4 else 8

private def pipelineBlock1 : ConvBlock2D 1 32 3 3 where
  layer :=
    { kernel := fun c kh kw _ ↦ if kh.1 = 1 ∧ kw.1 = 1 ∧ c.1 < 3 then 1 else 0
      bias := fun c ↦ if c.1 = 1 then -1 else if c.1 = 2 then -4 else 0 }
  act := NeuralNetwork.relu

private noncomputable def pipelineBlock2 : ConvBlock2D 32 32 3 3 where
  layer :=
    { kernel := fun c kh kw i ↦
        if kh.1 = 1 ∧ kw.1 = 1 then
          if c.1 = 0 then if i.1 = 0 then 3 else if i.1 = 1 then -4 else 0
          else if c.1 = 1 then if i.1 = 1 then 1 else if i.1 = 2 then -(7 / 4) else 0
          else if c.1 = 2 then if i.1 = 2 then 3 / 4 else 0
          else 0
        else 0
      bias := 0 }
  act := NeuralNetwork.relu

private def pipelineBlock3 : ConvBlock2D 32 3 3 3 where
  layer :=
    { kernel := fun k kh kw i ↦ if kh.1 = 1 ∧ kw.1 = 1 ∧ i.1 = k.1 then 1 else 0
      bias := 0 }
  act := NeuralNetwork.relu

private noncomputable def pipelineRecon : ReconstructionCNN where
  layer :=
    { kernel := fun _ kh kw _ ↦
        if kw.1 = 1 then
          if kh.1 = 0 then 1 else if kh.1 = 1 then 5 / 3 else -(4 / 3)
        else 0
      bias := 0 }
  act := NeuralNetwork.relu

private noncomputable def pipelineCNN : paperThreeClassCNN where
  decomp := { block1 := pipelineBlock1, block2 := pipelineBlock2, block3 := pipelineBlock3 }
  recon := pipelineRecon

private lemma pipelineBlock1_eval_eq (r s : Fin 3) (c : Fin 32) :
    pipelineBlock1.eval (by decide) (by decide) pipelineInput3x3 r s c =
      if c.1 < 3 then
        NeuralNetwork.relu ((if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then 4 else 8) +
          (if c.1 = 1 then -1 else if c.1 = 2 then -4 else 0))
      else 0 := by
  have hc0 : ∀ c' kh kw i, ¬ (kh.1 = 1 ∧ kw.1 = 1) →
      pipelineBlock1.layer.kernel c' kh kw i = 0 := fun c' kh kw _ h ↦ by
    dsimp [pipelineBlock1]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl
  rw [eval_center_kernel_3x3 pipelineBlock1 hc0]
  simp only [pipelineBlock1, Fin.sum_univ_one, Fin.isValue, pipelineInput3x3]
  by_cases hc : c.1 < 3
  · simp [hc]
  · simp [hc, show c.1 ≠ 1 by omega, show c.1 ≠ 2 by omega, NeuralNetwork.relu_zero]

private lemma pipelineBlock2_eval_eq (r s : Fin 3) (c : Fin 32) :
    pipelineBlock2.eval (by decide) (by decide)
      (pipelineBlock1.eval (by decide) (by decide) pipelineInput3x3) r s c =
      if c.1 = r.1 then 3 else 0 := by
  rw [eval_center_kernel_3x3 pipelineBlock2 (fun c kh kw _ h ↦ by simp [pipelineBlock2, h])]
  let h1 := pipelineBlock1.eval (by decide) (by decide) pipelineInput3x3
  change NeuralNetwork.relu
    ((∑ i : Fin 32, pipelineBlock2.layer.kernel c 1 1 i * h1 r s i) +
      pipelineBlock2.layer.bias c) = if c.1 = r.1 then 3 else 0
  have hsum : (∑ i : Fin 32, pipelineBlock2.layer.kernel c 1 1 i * h1 r s i) =
      pipelineBlock2.layer.kernel c 1 1 0 * h1 r s 0 +
      pipelineBlock2.layer.kernel c 1 1 1 * h1 r s 1 +
      pipelineBlock2.layer.kernel c 1 1 2 * h1 r s 2 :=
    sum_fin32_tail_zero fun i hi ↦ by
      dsimp [pipelineBlock2]
      split_ifs <;> simp <;> omega
  rw [hsum, show pipelineBlock2.layer.bias c = 0 from rfl, add_zero]
  have e0 : h1 r s 0 =
      NeuralNetwork.relu (if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then 4 else 8) := by
    simpa [h1] using pipelineBlock1_eval_eq r s 0
  have e1 : h1 r s 1 =
      NeuralNetwork.relu ((if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then 4 else 8) + -1) := by
    simpa [h1] using pipelineBlock1_eval_eq r s 1
  have e2 : h1 r s 2 =
      NeuralNetwork.relu ((if r.1 = 0 then (1 : ℝ) else if r.1 = 1 then 4 else 8) + -4) := by
    simpa [h1] using pipelineBlock1_eval_eq r s 2
  rw [e0, e1, e2]; simp only [pipelineBlock2, Fin.isValue]
  by_cases hc0 : c.1 = 0
  · fin_cases r <;> simp only [hc0, NeuralNetwork.relu_def] <;> norm_num
  · by_cases hc1 : c.1 = 1
    · fin_cases r <;> simp only [hc1, NeuralNetwork.relu_def] <;> norm_num
    · by_cases hc2 : c.1 = 2
      · fin_cases r <;> simp only [hc2, NeuralNetwork.relu_def] <;> norm_num
      · simp [hc0, hc1, hc2, show c.1 ≠ r.1 by omega, NeuralNetwork.relu_zero]

private lemma pipeline_extractFeatureMaps_eq (k r s : Fin 3) :
    pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k r s =
      if k = r then 3 else 0 := by
  rw [DecompositionCNN.extractFeatureMaps_apply]
  let h1 := pipelineBlock1.eval (by decide) (by decide) pipelineInput3x3
  let h2 := pipelineBlock2.eval (by decide) (by decide) h1
  change pipelineBlock3.eval (by decide) (by decide) h2 r s k = if k = r then 3 else 0
  have hc0 : ∀ k' kh kw i, ¬ (kh.1 = 1 ∧ kw.1 = 1) →
      pipelineBlock3.layer.kernel k' kh kw i = 0 := fun k' kh kw _ h ↦ by
    dsimp [pipelineBlock3]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl
  rw [eval_center_kernel_3x3 pipelineBlock3 hc0]
  change NeuralNetwork.relu
    ((∑ i : Fin 32, pipelineBlock3.layer.kernel k 1 1 i * h2 r s i) +
      pipelineBlock3.layer.bias k) = if k = r then 3 else 0
  have hsum : (∑ i : Fin 32, pipelineBlock3.layer.kernel k 1 1 i * h2 r s i) =
      pipelineBlock3.layer.kernel k 1 1 0 * h2 r s 0 +
      pipelineBlock3.layer.kernel k 1 1 1 * h2 r s 1 +
      pipelineBlock3.layer.kernel k 1 1 2 * h2 r s 2 :=
    sum_fin32_tail_zero fun i hi ↦ by simp [pipelineBlock3, show i.1 ≠ k.1 by omega]
  rw [hsum, show pipelineBlock3.layer.bias k = 0 from rfl, add_zero]
  have e0 : h2 r s 0 = if (0 : ℕ) = r.1 then 3 else 0 := by
    simpa [h2, h1] using pipelineBlock2_eval_eq r s 0
  have e1 : h2 r s 1 = if (1 : ℕ) = r.1 then 3 else 0 := by
    simpa [h2, h1] using pipelineBlock2_eval_eq r s 1
  have e2 : h2 r s 2 = if (2 : ℕ) = r.1 then 3 else 0 := by
    simpa [h2, h1] using pipelineBlock2_eval_eq r s 2
  rw [e0, e1, e2]; simp only [pipelineBlock3, Fin.isValue]
  fin_cases k <;> fin_cases r <;> simp [NeuralNetwork.relu_def]

private lemma pipeline_reconstruct_eq :
    pipelineCNN.reconstruct pipelineInput3x3 = pipelineInput3x3 := by
  ext r s c
  rw [Fin.eq_zero c, SegmentationCNN.reconstruct_def, ConvBlock2D.eval_apply,
    NeuralNetwork.Conv2DLayer.sameEval_apply, NeuralNetwork.Conv2DLayer.validEval_apply]
  have hsm : pipelineCNN.decomp.summedMaps pipelineInput3x3 = fun _ _ _ ↦ (3 : ℝ) := by
    ext r' s' _
    rw [DecompositionCNN.summedMaps_apply, Fin.sum_univ_three,
      pipeline_extractFeatureMaps_eq 0 r' s', pipeline_extractFeatureMaps_eq 1 r' s',
      pipeline_extractFeatureMaps_eq 2 r' s']
    fin_cases r' <;> norm_num
  have hpb : NeuralNetwork.samePadBefore 3 = 1 := NeuralNetwork.samePadBefore_two_mul_add_one 1
  have hpt : NeuralNetwork.samePadTotal 3 = 2 := by rw [NeuralNetwork.samePadTotal_def]
  change pipelineRecon.act
    ((∑ kh : Fin 3, ∑ kw : Fin 3, ∑ i : Fin 1,
      pipelineRecon.layer.kernel 0 kh kw i *
        NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
          (3 + NeuralNetwork.samePadTotal 3) (3 + NeuralNetwork.samePadTotal 3)
          (pipelineCNN.decomp.summedMaps pipelineInput3x3)
          ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kh.1,
            validOutDim_add_lt_samePad3 _ kh⟩
          ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
            validOutDim_add_lt_samePad3 _ kw⟩ i) + pipelineRecon.layer.bias 0) =
      pipelineInput3x3 r s 0
  rw [hsm]; simp only [pipelineRecon, Fin.sum_univ_one, Fin.sum_univ_three, Pi.zero_apply, add_zero]
  fin_cases r <;> fin_cases s <;>
    simp [hpb, hpt, NeuralNetwork.zeroPad2D_apply, NeuralNetwork.relu_def, pipelineInput3x3] <;>
    norm_num

private lemma pipeline_evalLoss_eq_zero :
    pipelineCNN.evalLoss (1 / 4) (1 / 4) pipelineInput3x3 = 0 ∧
      pipelineCNN.evalLossEReal (1 / 4) (1 / 4) pipelineInput3x3 = 0 := by
  refine pipelineCNN.evalLoss_eq_zero_of_balanced_orthogonal_recon (by decide)
    (1 / 4) (1 / 4) pipelineInput3x3 ?_ ?_ ?_ pipeline_reconstruct_eq
  · intro hf
    have h0 : pipelineInput3x3 0 0 0 = 0 := congrFun (congrFun (congrFun hf 0) 0) 0
    simp [pipelineInput3x3] at h0
  · intro k
    have hfnorm_sq : ‖gridToDiscreteImageSpace fun r s ↦ pipelineInput3x3 r s 0‖ ^ 2 = 243 := by
      rw [gridToDiscreteImageSpace_norm_sq, Fin.sum_univ_three]; simp [pipelineInput3x3]; norm_num
    have hψ_sq :
        ‖gridToDiscreteImageSpace (pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k)‖ ^ 2 =
          27 := by
      rw [gridToDiscreteImageSpace_norm_sq]; simp_rw [pipeline_extractFeatureMaps_eq]
      fin_cases k <;> simp <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hψ_sq, ← Real.sqrt_sq (norm_nonneg _), hfnorm_sq]
    have h243 : Real.sqrt 243 = 3 * Real.sqrt 27 :=
      (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        (by rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    rw [h243]; ring
  · intro k j hkj
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rw [pipeline_extractFeatureMaps_eq k r s, pipeline_extractFeatureMaps_eq j r s]
    by_cases hkr : k = r
    · subst hkr; simp [hkj.symm]
    · simp [hkr]

private lemma pipeline_normalizeGrid_eq (k r s : Fin 3) :
    normalizeGridFeatureMap (by decide) (by decide)
      (pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k) r s =
      if k = r then 1 else 0 := by
  let ψ := pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k
  have hvals : ∀ i j : Fin 3, ψ i j = 0 ∨ ψ i j = 3 := fun i j ↦ by
    dsimp [ψ]; rw [pipeline_extractFeatureMaps_eq]; split_ifs <;> simp
  have ha : ∃ i j : Fin 3, ψ i j = 0 := by
    let i₀ : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hki : k ≠ i₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega
    refine ⟨i₀, 0, ?_⟩
    dsimp [ψ]; rw [pipeline_extractFeatureMaps_eq]; simp only [hki, ↓reduceIte]
  have hb : ∃ i j : Fin 3, ψ i j = 3 := ⟨k, 0, by simp [ψ, pipeline_extractFeatureMaps_eq]⟩
  rw [normalizeGridFeatureMap_eq_ite_of_two_values (by decide) (by decide) ψ
    (by norm_num : (0 : ℝ) < 3) hvals ha hb r s]
  by_cases hkr : k = r <;> simp [ψ, pipeline_extractFeatureMaps_eq, hkr]

private lemma pipeline_gridToEuclidean_eq (k : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2)))) :
    gridToEuclideanFun
      (normalizeGridFeatureMap (by decide) (by decide)
        (pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k)) x =
      if (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) then 1 else 0 := by
  rcases (mem_rectDomain2D_iff 3 3 x).mp hx with ⟨hx0_pos, hx0_lt, hx1_pos, hx1_lt⟩
  let r : Fin 3 := ⟨Nat.floor (x 0), Nat.floor_lt hx0_pos.le |>.mpr hx0_lt⟩
  let s : Fin 3 := ⟨Nat.floor (x 1), Nat.floor_lt hx1_pos.le |>.mpr hx1_lt⟩
  have hr0 : (r : ℝ) ≤ x 0 := Nat.floor_le hx0_pos.le
  have hr1 : x 0 < (r + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 0)
  have hs0 : (s : ℝ) ≤ x 1 := Nat.floor_le hx1_pos.le
  have hs1 : x 1 < (s + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 1)
  rw [gridToEuclideanFun_pixel _ hr0 hr1 hs0 hs1, pipeline_normalizeGrid_eq k r s]
  have hiff : k = r ↔ (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) := by
    constructor
    · rintro rfl; exact ⟨hr0, hr1⟩
    · rintro ⟨hk0, hk1⟩
      ext
      have h1 : k.1 < r.1 + 1 := by exact_mod_cast lt_of_le_of_lt hk0 hr1
      have h2 : r.1 < k.1 + 1 := by exact_mod_cast lt_of_le_of_lt hr0 hk1
      omega
  by_cases hkr : k = r
  · subst hkr
    simp only [↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd ⟨hr0, hr1⟩ h
  · simp only [hkr, ↓reduceIte]
    split_ifs with h
    · exact absurd (hiff.mpr h) hkr
    · rfl

private lemma pipeline_normalizedLp_ae_eq (k : Fin 3) :
    (cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3 k :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ if (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) then 1 else 0 := by
  rw [cnnNormalizedFeatureMaps_apply]
  filter_upwards [gridToLpInf_ae_eq (normalizeGridFeatureMap (by decide) (by decide)
      (pipelineCNN.decomp.extractFeatureMaps pipelineInput3x3 k)),
    ae_restrict_mem (rectDomain2D 3 3).isOpen.measurableSet] with x hx1 hxΩ
  rw [hx1, pipeline_gridToEuclidean_eq k hxΩ]

private def strip2D (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a < x 0 ∧ x 0 < b ∧ 0 < x 1 ∧ x 1 < 3}

private lemma measurableSet_strip2D (a b : ℝ) : MeasurableSet (strip2D a b) :=
  ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).and
    ((isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).and
    ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).and
    (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))))).measurableSet

private lemma strip2D_subset_rectDomain2D {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 3) :
    strip2D a b ⊆ (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx; rw [mem_rectDomain2D_iff]
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]; exact ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2.1 hb, hx.2.2.1, hx.2.2.2⟩

private lemma volume_strip2D (a b : ℝ) :
    volume (strip2D a b) = ENNReal.ofReal (b - a) * 3 := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Ioo a b else Set.Ioo (0 : ℝ) 3
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  have hpre : strip2D a b = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box := by
    ext x
    simp only [strip2D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, Set.mem_Ioo, box]
    tauto
  rw [hpre, hmp.measure_preimage hbox_meas.nullMeasurableSet]
  have hvol : (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 ↦ volume) := rfl
  rw [hvol, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Real.volume_Ioo]
  rw [show ENNReal.ofReal ((3 : ℝ) - 0) = 3 by norm_num]

private lemma ae_mem_three_strips {a₀ a₁ a₂ a₃ : ℝ}
    (ha₀ : 0 ≤ a₀) (h₀₁ : a₀ ≤ a₁) (h₁₂ : a₁ ≤ a₂) (h₂₃ : a₂ ≤ a₃) (ha₃ : a₃ ≤ 3)
    (hsum : (a₁ - a₀) + (a₂ - a₁) + (a₃ - a₂) = 3) :
    ∀ᵐ x ∂volume.restrict (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))),
      x ∈ strip2D a₀ a₁ ∪ strip2D a₁ a₂ ∪ strip2D a₂ a₃ := by
  let Ω := rectDomain2D 3 3
  let S₁ := strip2D a₀ a₁; let S₂ := strip2D a₁ a₂; let S₃ := strip2D a₂ a₃
  have hS₁ : S₁ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D ha₀ (by linarith)
  have hS₂ : S₂ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D (by linarith) (by linarith)
  have hS₃ : S₃ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D (by linarith) ha₃
  have h12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2.1, h2.1]
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun x h12' h3 ↦ by
    rcases h12' with h1 | h2
    · linarith [h1.2.1, h3.1]
    · linarith [h2.2.1, h3.1]
  have hvol_U : volume (S₁ ∪ S₂ ∪ S₃) = 9 := by
    rw [measure_union h123 (measurableSet_strip2D _ _),
      measure_union h12 (measurableSet_strip2D _ _),
      volume_strip2D a₀ a₁, volume_strip2D a₁ a₂, volume_strip2D a₂ a₃, ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h₀₁) (sub_nonneg.mpr h₁₂),
      ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr h₂₃), hsum]
    norm_num
  have hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ (S₁ ∪ S₂ ∪ S₃)) = 0 := by
    rw [measure_sdiff (Set.union_subset (Set.union_subset hS₁ hS₂) hS₃)
      (((measurableSet_strip2D _ _).union (measurableSet_strip2D _ _)).union
        (measurableSet_strip2D _ _)).nullMeasurableSet
      (by rw [hvol_U]; exact ENNReal.ofNat_ne_top)]
    rw [show volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) = 9 by rw [volume_rectDomain2D]; norm_num,
      hvol_U, tsub_self]
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ (x ∈ S₁ ∪ S₂ ∪ S₃)} ∩
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ (S₁ ∪ S₂ ∪ S₃) := by ext x; simp [and_comm]
  rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet, hset]; exact hnull

private lemma strip_row_ite_eq {a b : ℝ} (k : Fin 3)
    (hk_in : (k : ℝ) ≤ a ∧ b ≤ (k : ℝ) + 1 ∨ b ≤ (k : ℝ) ∨ (k : ℝ) + 1 ≤ a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ strip2D a b) :
    (if (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) then (1 : ℝ) else 0) =
      if (k : ℝ) ≤ a ∧ b ≤ (k : ℝ) + 1 then 1 else 0 := by
  rcases hk_in with ⟨hka, hbk⟩ | hbk | hka <;>
    by_cases h1 : (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) <;>
    by_cases h2 : (k : ℝ) ≤ a ∧ b ≤ (k : ℝ) + 1
  · simp only [h1, h2]
  · exact absurd ⟨hka, hbk⟩ h2
  · exact absurd ⟨by linarith [hx.1], by linarith [hx.2.1]⟩ h1
  · simp only [h1, h2]
  · simp only [h1, h2]
  · exfalso; linarith [hx.1, hx.2.1, h1.1, hbk]
  · exfalso; linarith [hx.1, hx.2.1, h2.2, hbk]
  · simp only [h1, h2]
  · simp only [h1, h2]
  · exfalso; linarith [hx.1, hx.2.1, h1.2, hka]
  · exfalso; linarith [hx.1, hx.2.1, h2.1, hka]
  · simp only [h1, h2]

private lemma integral_sub_sq_normalized_eq (k : Fin 3) (c : ℝ) :
    (∫ x in (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))),
      (c - cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3 k x) ^ 2) =
      3 * (c - 1) ^ 2 + 6 * c ^ 2 := by
  let Ω := rectDomain2D 3 3
  let φ := cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3
  have hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := volume_rectDomain2D_ne_top 3 3
  let R0 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D 0 1
  let R1 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D 1 2
  let R2 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D 2 3
  have hR0_sub : R0 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D (by norm_num) (by norm_num)
  have hR1_sub : R1 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D (by norm_num) (by norm_num)
  have hR2_sub : R2 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    strip2D_subset_rectDomain2D (by norm_num) (by norm_num)
  have hcompl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), x ∈ R0 ∪ R1 ∪ R2 :=
    ae_mem_three_strips (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    R0.indicator fun _ ↦ (c - if (k : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ (k : ℝ) + 1 then 1 else 0) ^ 2
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    R1.indicator fun _ ↦ (c - if (k : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ (k : ℝ) + 1 then 1 else 0) ^ 2
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    R2.indicator fun _ ↦ (c - if (k : ℝ) ≤ 2 ∧ (3 : ℝ) ≤ (k : ℝ) + 1 then 1 else 0) ^ 2
  have hae_step :
      (fun x ↦ (c - φ k x) ^ 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ (f0 x + f1 x) + f2 x := by
    filter_upwards [pipeline_normalizedLp_ae_eq k, hcompl] with x hxφ hmem
    rw [hxφ]
    rcases hmem with (hx0 | hx1) | hx2
    · have hn1 : x ∉ R1 := fun h ↦ by linarith [hx0.2.1, h.1]
      have hn2 : x ∉ R2 := fun h ↦ by linarith [hx0.2.1, h.1]
      dsimp [f0, f1, f2]
      rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hn1,
        Set.indicator_of_notMem hn2, add_zero, add_zero,
        strip_row_ite_eq k (by fin_cases k <;> norm_num) hx0]
    · have hn0 : x ∉ R0 := fun h ↦ by linarith [hx1.1, h.2.1]
      have hn2 : x ∉ R2 := fun h ↦ by linarith [hx1.2.1, h.1]
      dsimp [f0, f1, f2]
      rw [Set.indicator_of_notMem hn0, Set.indicator_of_mem hx1,
        Set.indicator_of_notMem hn2, zero_add, add_zero,
        strip_row_ite_eq k (by fin_cases k <;> norm_num) hx1]
    · have hn0 : x ∉ R0 := fun h ↦ by linarith [hx2.1, h.2.1]
      have hn1 : x ∉ R1 := fun h ↦ by linarith [hx2.1, h.2.1]
      dsimp [f0, f1, f2]
      rw [Set.indicator_of_notMem hn0, Set.indicator_of_notMem hn1,
        Set.indicator_of_mem hx2, zero_add, zero_add,
        strip_row_ite_eq k (by fin_cases k <;> norm_num) hx2]
  have hint0 : Integrable f0 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (integrableOn_const (hs := hΩ)).indicator (measurableSet_strip2D _ _)
  have hint1 : Integrable f1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (integrableOn_const (hs := hΩ)).indicator (measurableSet_strip2D _ _)
  have hint2 : Integrable f2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (integrableOn_const (hs := hΩ)).indicator (measurableSet_strip2D _ _)
  have hint01 : Integrable (fun x ↦ f0 x + f1 x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := hint0.add hint1
  rw [integral_congr_ae hae_step, integral_add hint01 hint2, integral_add hint0 hint1]
  dsimp [f0, f1, f2]
  rw [integral_indicator (measurableSet_strip2D _ _),
    integral_indicator (measurableSet_strip2D _ _),
    integral_indicator (measurableSet_strip2D _ _), integral_const, integral_const, integral_const,
    Measure.real_def, Measure.real_def, Measure.real_def, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply' Ω.isOpen.measurableSet, Measure.restrict_apply' Ω.isOpen.measurableSet,
    Measure.restrict_apply' Ω.isOpen.measurableSet,
    Set.inter_eq_left.mpr hR0_sub, Set.inter_eq_left.mpr hR1_sub, Set.inter_eq_left.mpr hR2_sub]
  dsimp [R0, R1, R2]
  rw [volume_strip2D, volume_strip2D, volume_strip2D]
  fin_cases k <;> norm_num <;> ring

private lemma pipeline_fidelity_zero_ge :
    6 ≤ fidelityInf (rectDomain2D 3 3)
      (cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3) 0 := by
  let Ω := rectDomain2D 3 3
  let φ := cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3
  refine le_csInf ⟨_, ⟨(0, 0), rfl⟩⟩ ?_
  rintro y ⟨⟨a, b⟩, rfl⟩
  have hterm : ∀ k : Fin 3,
      (2 : ℝ) ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ((a k - φ k x) ^ 2 * ((0 : Fin 3 → TauCeti.BV volume Ω) k :
          EuclideanSpace ℝ (Fin 2) → ℝ) x +
         (b k - φ k x) ^ 2 * (1 - ((0 : Fin 3 → TauCeti.BV volume Ω) k :
          EuclideanSpace ℝ (Fin 2) → ℝ) x)) := by
    intro k
    have hae0 :
        (fun x ↦ ((a k - φ k x) ^ 2 * ((0 : Fin 3 → TauCeti.BV volume Ω) k :
            EuclideanSpace ℝ (Fin 2) → ℝ) x +
          (b k - φ k x) ^ 2 * (1 - ((0 : Fin 3 → TauCeti.BV volume Ω) k :
            EuclideanSpace ℝ (Fin 2) → ℝ) x))) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ (b k - φ k x) ^ 2 := by
      filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
      change (a k - φ k x) ^ 2 * (0 : TauCeti.BV volume Ω) x +
        (b k - φ k x) ^ 2 * (1 - (0 : TauCeti.BV volume Ω) x) = (b k - φ k x) ^ 2
      rw [hx, Pi.zero_apply]; ring
    rw [integral_congr_ae hae0, integral_sub_sq_normalized_eq k (b k)]
    have hsq : (0 : ℝ) ≤ (3 * b k - 1) ^ 2 := sq_nonneg _
    linarith
  change (6 : ℝ) ≤ fidelityTerm Ω φ 0 a b
  rw [fidelityTerm_def, Fin.sum_univ_three]
  linarith [hterm 0, hterm 1, hterm 2]

private lemma pipeline_competitor_energy_lt :
    ∃ v ∈ admissibleSet (rectDomain2D 3 3) 3,
      reducedEnergy (rectDomain2D 3 3)
        (cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3)
        (1 / 5) v <
      reducedEnergy (rectDomain2D 3 3)
        (cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3)
        (1 / 5) 0 := by
  let Ω := rectDomain2D 3 3
  let φ := cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3
  have hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := volume_rectDomain2D_ne_top 3 3
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using hΩ.lt_top⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max 0 (min 1 (4 - 4 * x 0))
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ le_max_left _ _
  have hg1 : ∀ x, g x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hlip : LipschitzWith 4 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hmin_lip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [ha, hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [ha, hb]
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · simp [ha, hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · simp [ha, hb]
    have hlin : |(4 - 4 * x 0) - (4 - 4 * y 0)| ≤ 4 * dist x y := by
      have hsub : (4 - 4 * x 0) - (4 - 4 * y 0) = 4 * (y 0 - x 0) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
      have h0 : |x 0 - y 0| ≤ dist x y := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
        exact PiLp.norm_apply_le (x - y) 0
      exact mul_le_mul_of_nonneg_left h0 (by norm_num)
    exact (hmax_lip _ _).trans ((hmin_lip _ _).trans hlin)
  have htv_g : TauCeti.totalVariationOn volume Ω g ≤ ENNReal.ofReal (9 / 2) := by
    rw [hlip.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    let U : Set (EuclideanSpace ℝ (Fin 2)) := strip2D (11 / 16) (17 / 16)
    have hbound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖fderiv ℝ g x‖ₑ ≤ U.indicator (fun _ ↦ (4 : ℝ≥0∞)) x := by
      intro x hxΩ
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (norm_fderiv_le_of_lipschitz ℝ hlip))
      · rw [Set.indicator_of_notMem hxU]
        have hcases : x 0 ≤ 11 / 16 ∨ 17 / 16 ≤ x 0 := by
          by_contra hnot; push Not at hnot
          exact hxU ⟨hnot.1, hnot.2, hxΩ.2.2.1, hxΩ.2.2.2⟩
        have hfderiv0 : fderiv ℝ g x = 0 := by
          rcases hcases with hle | hge
          · have hev : g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
              have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 < 3 / 4} :=
                isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
              refine Filter.eventually_of_mem (hopen.mem_nhds (by dsimp; linarith)) fun y hy ↦ ?_
              dsimp [g]
              rw [min_eq_left (by dsimp at hy; linarith : 1 ≤ 4 - 4 * y 0),
                max_eq_right zero_le_one]
            rw [hev.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
          · have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
              have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) < y 0} :=
                isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
              refine Filter.eventually_of_mem (hopen.mem_nhds (by dsimp; linarith)) fun y hy ↦ ?_
              have hy0 : 4 - 4 * y 0 ≤ 0 := by dsimp at hy; linarith
              dsimp [g]
              rw [min_eq_right (by linarith), max_eq_left hy0]
            rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
        rw [hfderiv0, eNorm_zero]
    calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖fderiv ℝ g x‖ₑ ∂volume
        ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            U.indicator (fun _ ↦ (4 : ℝ≥0∞)) x ∂volume :=
          lintegral_mono_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
            (Eventually.of_forall hbound))
      _ ≤ ∫⁻ x, U.indicator (fun _ ↦ (4 : ℝ≥0∞)) x ∂volume := setLIntegral_le_lintegral _ _
      _ = 4 * volume U := by
          dsimp [U]; rw [lintegral_indicator_const (measurableSet_strip2D _ _)]
      _ = ENNReal.ofReal (9 / 2) := by
          dsimp [U]
          rw [volume_strip2D, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
  have hg_mem : TauCeti.MemBV volume Ω g :=
    TauCeti.memBV_iff.mpr ⟨Integrable.of_bound hlip.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x),
      htv_g.trans_lt ENNReal.ofReal_lt_top⟩
  let v₀ : TauCeti.BV volume Ω := TauCeti.BV.ofFunction g hg_mem
  let v : Fin 3 → TauCeti.BV volume Ω := fun k ↦ if k = 0 then v₀ else 0
  have hv_adm : v ∈ admissibleSet Ω 3 := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · filter_upwards [TauCeti.BV.coeFn_ofFunction g hg_mem] with x hx
        change 0 ≤ v₀ x; rw [hx]; exact hg0 x
      · filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
        change 0 ≤ (0 : TauCeti.BV volume Ω) x; rw [hx, Pi.zero_apply]
      · filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
        change 0 ≤ (0 : TauCeti.BV volume Ω) x; rw [hx, Pi.zero_apply]
    · filter_upwards [TauCeti.BV.coeFn_ofFunction g hg_mem,
        TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx0 hxz
      rw [Fin.sum_univ_three]
      change v₀ x + (0 : TauCeti.BV volume Ω) x + (0 : TauCeti.BV volume Ω) x ≤ 1
      rw [hx0, hxz, Pi.zero_apply, add_zero, add_zero]; exact hg1 x
  have htv_v : tvRegularizerReal Ω v ≤ 9 / 2 := by
    rw [tvRegularizerReal_def, tvRegularizer_def, Fin.sum_univ_three]
    have h0 : TauCeti.totalVariationOn volume Ω (v 0) = TauCeti.totalVariationOn volume Ω g :=
      TauCeti.BV.totalVariationOn_ofFunction g hg_mem
    have h1 : TauCeti.totalVariationOn volume Ω (v 1) = 0 := by
      change TauCeti.totalVariationOn volume Ω ((0 : TauCeti.BV volume Ω) :
        EuclideanSpace ℝ (Fin 2) → ℝ) = 0
      rw [TauCeti.totalVariationOn_congr_ae TauCeti.BV.coeFn_zero, TauCeti.totalVariationOn_zero]
    rw [h0, h1, show TauCeti.totalVariationOn volume Ω (v 2) = 0 from h1, add_zero, add_zero]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) htv_g
  let a : Fin 3 → ℝ := fun k ↦ if k = 0 then 1 else 0
  let b : Fin 3 → ℝ := fun k ↦ if k = 0 then 0 else 1 / 3
  have hfid_v : fidelityInf Ω φ v ≤ 19 / 4 := by
    have hle_term : fidelityInf Ω φ v ≤ fidelityTerm Ω φ v a b :=
      csInf_le ⟨0, by rintro y ⟨p, rfl⟩; exact fidelityTerm_nonneg φ hv_adm p.1 p.2⟩ ⟨(a, b), rfl⟩
    have hk0 :
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((a 0 - φ 0 x) ^ 2 * v 0 x + (b 0 - φ 0 x) ^ 2 * (1 - v 0 x))) ≤ 3 / 4 := by
      have hae_v :
          (fun x ↦ (a 0 - φ 0 x) ^ 2 * v 0 x + (b 0 - φ 0 x) ^ 2 * (1 - v 0 x)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
            fun x ↦ (1 - φ 0 x) ^ 2 * g x + (φ 0 x) ^ 2 * (1 - g x) := by
        filter_upwards [TauCeti.BV.coeFn_ofFunction g hg_mem] with x hx
        change (1 - φ 0 x) ^ 2 * v₀ x + (0 - φ 0 x) ^ 2 * (1 - v₀ x) =
          (1 - φ 0 x) ^ 2 * g x + (φ 0 x) ^ 2 * (1 - g x)
        rw [hx]; ring
      rw [integral_congr_ae hae_v]
      let T1 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D 0 (3 / 4)
      let T2 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D (3 / 4) 1
      let T3 : Set (EuclideanSpace ℝ (Fin 2)) := strip2D 1 3
      have hT2_sub : T2 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
        strip2D_subset_rectDomain2D (by norm_num) (by norm_num)
      have hcompl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))), x ∈ T1 ∪ T2 ∪ T3 :=
        ae_mem_three_strips (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
      have hae_T2 :
          (fun x ↦ (1 - φ 0 x) ^ 2 * g x + (φ 0 x) ^ 2 * (1 - g x)) ≤ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
            T2.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [pipeline_normalizedLp_ae_eq 0, hcompl] with x hxφ hmem
        rw [hxφ]
        rcases hmem with (hx1 | hx2) | hx3
        · have hg_eq : g x = 1 := by
            dsimp [g]
            rw [min_eq_left (by linarith [hx1.2.1] : 1 ≤ 4 - 4 * x 0), max_eq_right zero_le_one]
          have hnot2 : x ∉ T2 := fun h ↦ by linarith [hx1.2.1, h.1]
          rw [Set.indicator_of_notMem hnot2, hg_eq]
          split_ifs with h
          · norm_num
          · exfalso; apply h; norm_num; exact ⟨hx1.1.le, by linarith [hx1.2.1]⟩
        · rw [Set.indicator_of_mem hx2]
          split_ifs with h
          · linarith [hg0 x]
          · exfalso; apply h; norm_num; exact ⟨by linarith [hx2.1], hx2.2.1⟩
        · have hy0 : 4 - 4 * x 0 ≤ 0 := by linarith [hx3.1]
          have hg_eq : g x = 0 := by dsimp [g]; rw [min_eq_right (by linarith), max_eq_left hy0]
          have hnot2 : x ∉ T2 := fun h ↦ by linarith [hx3.1, h.2.1]
          rw [Set.indicator_of_notMem hnot2, hg_eq]
          split_ifs with h
          · exfalso; norm_num at h; linarith [hx3.1, h.1]
          · norm_num
      have hint_lhs :
          Integrable (fun x ↦ (1 - φ 0 x) ^ 2 * g x + (φ 0 x) ^ 2 * (1 - g x))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
        refine Integrable.of_bound
          ((((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable (φ 0))).pow 2).mul
            hlip.continuous.aestronglyMeasurable).add
            (((Lp.aestronglyMeasurable (φ 0)).pow 2).mul
              (aestronglyMeasurable_const.sub hlip.continuous.aestronglyMeasurable))) 2 ?_
        filter_upwards [ae_mem_Icc_cnnNormalizedFeatureMaps (by decide) (by decide)
          pipelineCNN pipelineInput3x3 0] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · nlinarith [hx.1, hx.2, hg0 x, hg1 x]
        · exact add_nonneg (mul_nonneg (sq_nonneg _) (hg0 x))
            (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hg1 x)))
      have hint_T2 : Integrable (T2.indicator (fun _ ↦ (1 : ℝ)))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (integrableOn_const (hs := hΩ)).indicator (measurableSet_strip2D _ _)
      have hle1 :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ((1 - φ 0 x) ^ 2 * g x + (φ 0 x) ^ 2 * (1 - g x))) ≤
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), T2.indicator (fun _ ↦ (1 : ℝ)) x :=
        integral_mono_ae hint_lhs hint_T2 hae_T2
      have heq2 :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), T2.indicator (fun _ ↦ (1 : ℝ)) x) =
            3 / 4 := by
        rw [integral_indicator (measurableSet_strip2D _ _), integral_const, Measure.real_def,
          Measure.restrict_apply_univ, Measure.restrict_apply' Ω.isOpen.measurableSet,
          Set.inter_eq_left.mpr hT2_sub, smul_eq_mul, mul_one]
        dsimp [T2]; rw [volume_strip2D]; norm_num
      exact hle1.trans_eq heq2
    have hk_tail : ∀ k : Fin 3, k ≠ 0 →
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x))) = 2 := by
      intro k hk0
      have hae :
          (fun x ↦ ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x))) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
            fun x ↦ (1 / 3 - φ k x) ^ 2 := by
        filter_upwards [TauCeti.BV.coeFn_zero (μ := volume) (Ω := Ω)] with x hx
        have hvk : v k = 0 := by simp [v, hk0]
        have hbk : b k = 1 / 3 := by simp [b, hk0]
        rw [hvk, hbk]
        change (a k - φ k x) ^ 2 * (0 : TauCeti.BV volume Ω) x +
          (1 / 3 - φ k x) ^ 2 * (1 - (0 : TauCeti.BV volume Ω) x) = (1 / 3 - φ k x) ^ 2
        rw [hx, Pi.zero_apply]; ring
      rw [integral_congr_ae hae, integral_sub_sq_normalized_eq k (1 / 3)]
      norm_num
    have hterm_le : fidelityTerm Ω φ v a b ≤ 19 / 4 := by
      rw [fidelityTerm_def, Fin.sum_univ_three, hk_tail 1 (by decide), hk_tail 2 (by decide)]
      linarith
    exact hle_term.trans hterm_le
  have htv_0 : tvRegularizerReal Ω (0 : Fin 3 → TauCeti.BV volume Ω) = 0 := by
    rw [tvRegularizerReal_def, tvRegularizer_def]
    have hc : ∀ k : Fin 3,
        TauCeti.totalVariationOn volume Ω ((0 : Fin 3 → TauCeti.BV volume Ω) k) = 0 := fun _ ↦ by
      change TauCeti.totalVariationOn volume Ω ((0 : TauCeti.BV volume Ω) :
        EuclideanSpace ℝ (Fin 2) → ℝ) = 0
      rw [TauCeti.totalVariationOn_congr_ae TauCeti.BV.coeFn_zero, TauCeti.totalVariationOn_zero]
    rw [Finset.sum_eq_zero fun k _ ↦ hc k, ENNReal.toReal_zero]
  refine ⟨v, hv_adm, ?_⟩
  rw [reducedEnergy_of_mem Ω φ (1 / 5) hv_adm,
    reducedEnergy_of_mem Ω φ (1 / 5) (zero_mem_admissibleSet Ω 3), EReal.coe_lt_coe_iff,
    htv_0, mul_zero, zero_add]
  linarith [pipeline_fidelity_zero_ge]

/-- **Intended-Domain Joint Non-Vacuity Witness.** On the planar domain
`\Omega = \mathrm{rectDomain2D}\, 3\, 3 = (0, 3) \times (0, 3)` with `K = 3`, regularisation
weight `lam = 1 / 5`, and loss weights `α₁ = 1 / 4, α₂ = 1 / 4`, there exist a concrete
`paperThreeClassCNN` `S` with `NeuralNetwork.relu` activations in all four convolutional blocks
and a non-zero `3 × 3` input image `f` such that simultaneously:
1. `S.evalLoss (1 / 4) (1 / 4) f = 0` and `S.evalLossEReal (1 / 4) (1 / 4) f = 0`;
2. Every normalized feature map `cnnNormalizedFeatureMaps (by decide) (by decide) S f k` takes
   values in `[0, 1]` and matches the indicator of row `k` on `(0, 3) × (0, 3)`;
3. There exists a non-zero global minimizer `u_star ∈ admissibleSet (rectDomain2D 3 3) 3` of
   `reducedEnergy (rectDomain2D 3 3) (cnnNormalizedFeatureMaps (by decide) (by decide) S f)`
   at regularisation weight `1 / 5`;
4. At `u_star`, `canonicalFidelityMinimizer` belongs to `fidelityMinimizerSet` and attains
   `fidelityInf`, and `partitionRegion (rectDomain2D 3 3) u_star` forms a pairwise disjoint
   4-tuple of regions in `rectDomain2D 3 3`. -/
theorem exists_intended_domain_threeClass_witness :
    ∃ (S : paperThreeClassCNN) (f : Fin 3 → Fin 3 → Fin 1 → ℝ),
      S.decomp.block1.act = NeuralNetwork.relu ∧
      S.decomp.block2.act = NeuralNetwork.relu ∧
      S.decomp.block3.act = NeuralNetwork.relu ∧
      S.recon.act = NeuralNetwork.relu ∧
      S.paramCount = 10445 ∧
      f ≠ 0 ∧
      S.evalLoss (1 / 4) (1 / 4) f = 0 ∧
      S.evalLossEReal (1 / 4) (1 / 4) f = 0 ∧
      (∀ k : Fin 3,
        ∀ᵐ x ∂volume.restrict (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))),
          cnnNormalizedFeatureMaps (by decide) (by decide) S f k x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin 3,
        ∀ x ∈ (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))),
          gridToEuclideanFun
            (normalizeGridFeatureMap (by decide) (by decide)
              (S.decomp.extractFeatureMaps f k)) x =
            if (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) then 1 else 0) ∧
      (∀ k : Fin 3,
        (cnnNormalizedFeatureMaps (by decide) (by decide) S f k :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ if (k : ℝ) ≤ x 0 ∧ x 0 < (k + 1 : ℝ) then 1 else 0) ∧
      ∃ u_star ∈ admissibleSet (rectDomain2D 3 3) 3,
        u_star ≠ 0 ∧
        (∀ u : Fin 3 → TauCeti.BV volume (rectDomain2D 3 3),
          reducedEnergy (rectDomain2D 3 3)
            (cnnNormalizedFeatureMaps (by decide) (by decide) S f) (1 / 5) u_star ≤
          reducedEnergy (rectDomain2D 3 3)
            (cnnNormalizedFeatureMaps (by decide) (by decide) S f) (1 / 5) u) ∧
        canonicalFidelityMinimizer (volume_rectDomain2D_ne_top 3 3) u_star
          (cnnNormalizedFeatureMaps (by decide) (by decide) S f) ∈
          fidelityMinimizerSet (volume_rectDomain2D_ne_top 3 3) u_star
            (cnnNormalizedFeatureMaps (by decide) (by decide) S f) ∧
        fidelityInf (rectDomain2D 3 3)
          (cnnNormalizedFeatureMaps (by decide) (by decide) S f) u_star =
          fidelityTerm (rectDomain2D 3 3)
            (cnnNormalizedFeatureMaps (by decide) (by decide) S f) u_star
            (canonicalFidelityMinimizer (volume_rectDomain2D_ne_top 3 3) u_star
              (cnnNormalizedFeatureMaps (by decide) (by decide) S f)).1
            (canonicalFidelityMinimizer (volume_rectDomain2D_ne_top 3 3) u_star
              (cnnNormalizedFeatureMaps (by decide) (by decide) S f)).2 ∧
        Pairwise (Disjoint on partitionRegion (rectDomain2D 3 3) u_star) ∧
        ∀ k : Fin 4,
          partitionRegion (rectDomain2D 3 3) u_star k ⊆
            (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨pipelineCNN, pipelineInput3x3, rfl, rfl, rfl, rfl,
    paramCount_paperThreeClassCNN pipelineCNN, ?_,
    pipeline_evalLoss_eq_zero.1, pipeline_evalLoss_eq_zero.2,
    ae_mem_Icc_cnnNormalizedFeatureMaps (by decide) (by decide) pipelineCNN pipelineInput3x3,
    pipeline_gridToEuclidean_eq, pipeline_normalizedLp_ae_eq, ?_⟩
  · intro hf
    have h0 : pipelineInput3x3 0 0 0 = 0 := congrFun (congrFun (congrFun hf 0) 0) 0
    simp [pipelineInput3x3] at h0
  · obtain ⟨_, u_star, hu_star, hmin, hcan, hdisj, hsub⟩ :=
      exists_cnn_segmentation_minimizer (by decide : 0 < 3) (by decide : 0 < 3)
        pipelineCNN pipelineInput3x3 (by norm_num : (0 : ℝ) < 1 / 5)
    have hu_ne : u_star ≠ 0 := by
      rintro rfl
      obtain ⟨v, _, hv_lt⟩ := pipeline_competitor_energy_lt
      exact absurd (hmin v) (not_le_of_gt hv_lt)
    exact ⟨u_star, hu_star, hu_ne, hmin, hcan,
      fidelityInf_cnnNormalizedFeatureMaps_canonical (by decide) (by decide)
        pipelineCNN pipelineInput3x3 hu_star,
      hdisj, hsub⟩

end Papers.arxiv_2302_02214
