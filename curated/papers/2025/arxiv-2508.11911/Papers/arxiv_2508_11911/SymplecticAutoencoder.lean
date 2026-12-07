module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11911.CompositeUniversal

import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Reduced-Order Modeling Autoencoder and Latent Dynamics

Formalization of Sections 4.1 (`\label{sec:composition}`, lines 1253–1284) and 4.2 (lines
1286–1313) of Yongsheng Chen, Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of
Hamiltonian Dynamics Based on Symplectic Neural Networks* (`arXiv:2508.11911`,
`ex_article.tex`) under standard Lean axioms, built on
`Papers.arxiv_2508_11911.CompositeUniversal`, `Papers.arxiv_2508_11911.LinearReflectors`,
`PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonNet`, and
`PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticStiefel`.

## Main declarations

- **Truncation & `G`-reflector Lipschitz bounds**:
  `Papers.arxiv_2508_11911.phaseTruncation`,
  `Papers.arxiv_2508_11911.phaseTruncationCLM`,
  `Papers.arxiv_2508_11911.phaseTruncation_eq_symplecticPseudoInv`,
  `Papers.arxiv_2508_11911.phaseTruncation_comp_symplecticStiefelInclusion`,
  `Papers.arxiv_2508_11911.euclidJacobian_phaseTruncation_mul_poissonMatrix_mul_transpose`,
  `Papers.arxiv_2508_11911.lipschitzWith_phaseTruncation`,
  `Papers.arxiv_2508_11911.toEuclideanLin_gReflectorMatrix_eq_canonicalSymplecticForm`,
  `Papers.arxiv_2508_11911.lipschitzWith_toEuclideanLin_gReflectorMatrix`,
  `Papers.arxiv_2508_11911.reflectorListLipschitzBound`,
  `Papers.arxiv_2508_11911.lipschitzWith_toEuclideanLin_gReflectorProd`.
- **Symplectic autoencoder & reconstruction loss**:
  `Papers.arxiv_2508_11911.symplecticEncoder`,
  `Papers.arxiv_2508_11911.symplecticDecoder`,
  `Papers.arxiv_2508_11911.symplecticDecoder_isSymplecticMap`,
  `Papers.arxiv_2508_11911.symplecticDecoder_injective`,
  `Papers.arxiv_2508_11911.symplecticEncoder_symplecticDecoder`,
  `Papers.arxiv_2508_11911.symplecticDecoder_symplecticEncoder_eq_self_iff`,
  `Papers.arxiv_2508_11911.symplecticDecoder_symplecticEncoder_self`,
  `Papers.arxiv_2508_11911.euclidJacobian_symplecticEncoder_mul_poissonMatrix_mul_transpose`,
  `Papers.arxiv_2508_11911.autoencoderReconstructionLoss`,
  `Papers.arxiv_2508_11911.autoencoderReconstructionLoss_nonneg`,
  `Papers.arxiv_2508_11911.autoencoderReconstructionLoss_eq_zero_iff`.
- **Latent dynamics, multi-step conjugacy & neural `HenonNet` / Section 3.4 bridge**:
  `Papers.arxiv_2508_11911.latentFlowRollout`,
  `Papers.arxiv_2508_11911.symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.isSymplecticMap_symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.isSymplecticMap_symplecticDecoder_comp_symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.latentFlowPredictionLoss`,
  `Papers.arxiv_2508_11911.latentFlowPredictionLoss_nonneg`,
  `Papers.arxiv_2508_11911.latentFlowPredictionLoss_eq_zero_iff`,
  `Papers.arxiv_2508_11911.fullRollout_decoder_eq_decoder_latentRollout`,
  `Papers.arxiv_2508_11911.symplecticRollout_eq_decoder_latentFlow`,
  `Papers.arxiv_2508_11911.henonNetLayerPairs`,
  `Papers.arxiv_2508_11911.neuralSymplecticEncoder`,
  `Papers.arxiv_2508_11911.neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.neuralSymplecticLatentFlow`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse_eq_phaseTruncation`,
  `Papers.arxiv_2508_11911.neuralSymplecticEncoder_neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.isSymplecticMap_neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.euclidJacobian_neuralSymplecticEncoder_poissonMatrix`,
  `Papers.arxiv_2508_11911.isSymplecticMap_neuralSymplecticLatentFlow`,
  `Papers.arxiv_2508_11911.neuralSymplecticRollout_eq_decoder_latentFlow`.

## Source correspondence

- Section 4.1 (`\label{sec:composition}`, lines 1253–1284):
  `Papers.arxiv_2508_11911.phaseTruncation`,
  `Papers.arxiv_2508_11911.phaseTruncation_eq_symplecticPseudoInv`,
  `Papers.arxiv_2508_11911.lipschitzWith_toEuclideanLin_gReflectorProd`,
  `Papers.arxiv_2508_11911.symplecticEncoder`,
  `Papers.arxiv_2508_11911.symplecticDecoder`,
  `Papers.arxiv_2508_11911.neuralSymplecticEncoder`,
  `Papers.arxiv_2508_11911.neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse_eq_phaseTruncation`,
  `Papers.arxiv_2508_11911.symplecticEncoder_symplecticDecoder`,
  `Papers.arxiv_2508_11911.neuralSymplecticEncoder_neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.symplecticDecoder_isSymplecticMap`,
  `Papers.arxiv_2508_11911.isSymplecticMap_neuralSymplecticDecoder`,
  `Papers.arxiv_2508_11911.autoencoderReconstructionLoss`.
- Section 4.2 (lines 1286–1313):
  `Papers.arxiv_2508_11911.latentFlowRollout`,
  `Papers.arxiv_2508_11911.symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.neuralSymplecticLatentFlow`,
  `Papers.arxiv_2508_11911.latentFlowPredictionLoss`,
  `Papers.arxiv_2508_11911.isSymplecticMap_symplecticLatentFlow`,
  `Papers.arxiv_2508_11911.isSymplecticMap_neuralSymplecticLatentFlow`,
  `Papers.arxiv_2508_11911.symplecticRollout_eq_decoder_latentFlow`,
  `Papers.arxiv_2508_11911.neuralSymplecticRollout_eq_decoder_latentFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Phase-space truncation operator `τ` -/

section PhaseTruncation
/-- Phase-space coordinate truncation `τ(z) = [z_{1:k}, z_{n+1:n+k}]` from
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` to `EuclideanSpace ℝ (Fin k ⊕ Fin k)` for `k ≤ n`. -/
def phaseTruncation (k n : ℕ) (hkn : k ≤ n) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.map (Fin.castLE hkn) (Fin.castLE hkn))
theorem phaseTruncation_def (k n : ℕ) (hkn : k ≤ n) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncation k n hkn z =
      WithLp.toLp 2 (z.ofLp ∘ Sum.map (Fin.castLE hkn) (Fin.castLE hkn)) := by rfl
section TruncationAPI
variable {k n : ℕ} (hkn : k ≤ n)
@[simp, grind =] theorem phaseTruncation_inl (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin k) :
    (phaseTruncation k n hkn z).ofLp (Sum.inl i) = z.ofLp (Sum.inl (Fin.castLE hkn i)) := by rfl
@[simp, grind =] theorem phaseTruncation_inr (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin k) :
    (phaseTruncation k n hkn z).ofLp (Sum.inr i) = z.ofLp (Sum.inr (Fin.castLE hkn i)) := by rfl
@[simp, grind =] theorem phaseQ_phaseTruncation (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ (phaseTruncation k n hkn z) = WithLp.toLp 2 ((phaseQ z).ofLp ∘ Fin.castLE hkn) := by
  ext i; rw [phaseQ_apply, phaseQ_apply]; exact phaseTruncation_inl hkn z i
@[simp, grind =] theorem phaseP_phaseTruncation (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP (phaseTruncation k n hkn z) = WithLp.toLp 2 ((phaseP z).ofLp ∘ Fin.castLE hkn) := by
  ext i; rw [phaseP_apply, phaseP_apply]; exact phaseTruncation_inr hkn z i
@[simp, grind =] theorem phaseTruncation_phasePair (q p : EuclideanSpace ℝ (Fin n)) :
    phaseTruncation k n hkn (phasePair q p) = phasePair (WithLp.toLp 2 (q.ofLp ∘ Fin.castLE hkn))
      (WithLp.toLp 2 (p.ofLp ∘ Fin.castLE hkn)) := by ext (i | i) <;> simp [phasePair_def]
@[simp, grind =] theorem phaseTruncation_zero : phaseTruncation k n hkn 0 = 0 := by
  ext (i | i) <;> simp
@[simp, grind =] theorem phaseTruncation_add (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncation k n hkn (z₁ + z₂) =
      phaseTruncation k n hkn z₁ + phaseTruncation k n hkn z₂ := by ext (i | i) <;> simp
@[simp, grind =] theorem phaseTruncation_sub (z₁ z₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncation k n hkn (z₁ - z₂) =
      phaseTruncation k n hkn z₁ - phaseTruncation k n hkn z₂ := by ext (i | i) <;> simp
@[simp, grind =] theorem phaseTruncation_neg (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncation k n hkn (-z) = -phaseTruncation k n hkn z := by ext (i | i) <;> simp
@[simp, grind =] theorem phaseTruncation_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncation k n hkn (c • z) = c • phaseTruncation k n hkn z := by ext (i | i) <;> simp
/-- `phaseTruncation` is non-expansive: `‖τ(z)‖ ≤ ‖z‖`. -/
theorem norm_phaseTruncation_le (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖phaseTruncation k n hkn z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hle : ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) →
      ∑ i : Fin k, f (Fin.castLE hkn i) ≤ ∑ j : Fin n, f j := fun f hf ↦ by
    let emb : Fin k ↪ Fin n := ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
    exact (Finset.sum_map Finset.univ emb f).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hf j)
  exact add_le_add (hle (fun j ↦ ‖z.ofLp (Sum.inl j)‖ ^ 2) fun _ ↦ sq_nonneg _)
    (hle (fun j ↦ ‖z.ofLp (Sum.inr j)‖ ^ 2) fun _ ↦ sq_nonneg _)
/-- `phaseTruncation k n hkn` is `1`-Lipschitz globally. -/
theorem lipschitzWith_phaseTruncation : LipschitzWith 1 (phaseTruncation k n hkn) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← phaseTruncation_sub]
    exact norm_phaseTruncation_le hkn (z₁ - z₂)
end TruncationAPI
/-- Bundled continuous linear map realizing `phaseTruncation k n hkn`. -/
noncomputable def phaseTruncationCLM (k n : ℕ) (hkn : k ≤ n) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  LinearMap.mkContinuous
    { toFun := phaseTruncation k n hkn
      map_add' := phaseTruncation_add hkn
      map_smul' := phaseTruncation_smul hkn }
    1 fun z ↦ by rw [one_mul]; exact norm_phaseTruncation_le hkn z
@[simp, grind =] theorem phaseTruncationCLM_apply (k n : ℕ) (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseTruncationCLM k n hkn z = phaseTruncation k n hkn z := by rfl
theorem hasFDerivAt_phaseTruncation {k n : ℕ} (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    HasFDerivAt (phaseTruncation k n hkn) (phaseTruncationCLM k n hkn) z :=
  (phaseTruncationCLM k n hkn).hasFDerivAt
theorem differentiable_phaseTruncation {k n : ℕ} (hkn : k ≤ n) :
    Differentiable ℝ (phaseTruncation k n hkn) := (phaseTruncationCLM k n hkn).differentiable
theorem continuous_phaseTruncation {k n : ℕ} (hkn : k ≤ n) :
    Continuous (phaseTruncation k n hkn) := (phaseTruncationCLM k n hkn).continuous
theorem contDiff_phaseTruncation {k n : ℕ} (hkn : k ≤ n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (phaseTruncation k n hkn) := (phaseTruncationCLM k n hkn).contDiff
/-- `phaseTruncation` equals `(Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv`. -/
theorem phaseTruncation_eq_symplecticPseudoInv (k n : ℕ) (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : phaseTruncation k n hkn z =
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv z := by
  rw [Matrix.symplecticPseudoInv_symplecticStiefelInclusion]
  ext (i | i) <;> · simp only [Matrix.toLpLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
                    simp [Matrix.symplecticStiefelInclusion_apply]
@[simp] theorem euclidJacobian_phaseTruncation {k n : ℕ} (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : euclidJacobian (phaseTruncation k n hkn) z =
      (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv := by
  rw [show phaseTruncation k n hkn = fun w ↦ Matrix.toEuclideanLin
    (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv w from
    funext (phaseTruncation_eq_symplecticPseudoInv k n hkn), euclidJacobian_toEuclideanLin]
/-- Co-symplecticity of `phaseTruncation`: `τ J_{2n} τᵀ = J_{2k}`. -/
theorem euclidJacobian_phaseTruncation_mul_poissonMatrix_mul_transpose {k n : ℕ} (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : euclidJacobian (phaseTruncation k n hkn) z *
      poissonMatrix n * (euclidJacobian (phaseTruncation k n hkn) z)ᵀ = poissonMatrix k := by
  rw [euclidJacobian_phaseTruncation, poissonMatrix_def, poissonMatrix_def]
  exact Matrix.symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem
    (Matrix.symplecticStiefelInclusion_mem hkn)
/-- `phaseTruncation k n hkn` is a left inverse to `Matrix.symplecticStiefelInclusion hkn`. -/
@[simp, grind =] theorem phaseTruncation_comp_symplecticStiefelInclusion {k n : ℕ} (hkn : k ≤ n)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : phaseTruncation k n hkn
      (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y) = y := by
  rw [phaseTruncation_eq_symplecticPseudoInv]
  change (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv ∘ₗ
    Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn)) y = y
  rw [← Matrix.toLpLin_mul,
    Matrix.symplecticPseudoInv_mul_self_of_mem (Matrix.symplecticStiefelInclusion_mem hkn),
    Matrix.toLpLin_one, LinearMap.id_apply]
@[simp, grind =] theorem phaseTruncation_self {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : phaseTruncation n n le_rfl z = z := by
  ext (i | i) <;> simp
theorem toEuclideanLin_symplecticStiefelInclusion_phaseTruncation_self {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Matrix.toEuclideanLin
      (Matrix.symplecticStiefelInclusion le_rfl) (phaseTruncation n n le_rfl z) = z := by
  rw [phaseTruncation_self]; ext (i | i) <;> simp [Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.symplecticStiefelInclusion_apply, eq_comm]
/-- The canonical Stiefel inclusion `Matrix.toEuclideanLin (symplecticStiefelInclusion hkn)` is
isometric on Euclidean phase space. -/
theorem norm_toEuclideanLin_symplecticStiefelInclusion {k n : ℕ} (hkn : k ≤ n)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    ‖Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y‖ = ‖y‖ := by
  set ι : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ := Matrix.symplecticStiefelInclusion hkn
  have hι : ιᵀ * ι = 1 := by
    ext (i | i) (j | j) <;> simp [ι, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.symplecticStiefelInclusion_apply, Matrix.one_apply,
      (Fin.castLE_injective hkn).eq_iff, eq_comm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change (ι *ᵥ y.ofLp) ⬝ᵥ (ι *ᵥ y.ofLp) = y.ofLp ⬝ᵥ y.ofLp
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
    hι, one_mulVec]
/-- The canonical symplectic Stiefel inclusion is `1`-Lipschitz on Euclidean phase space. -/
theorem lipschitzWith_toEuclideanLin_symplecticStiefelInclusion {k n : ℕ} (hkn : k ≤ n) :
    LipschitzWith 1 (fun y ↦ Matrix.toEuclideanLin
      (Matrix.symplecticStiefelInclusion (R := ℝ) hkn) y) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion (R := ℝ) hkn)).map_sub]
    exact (norm_toEuclideanLin_symplecticStiefelInclusion hkn (y₁ - y₂)).le
end PhaseTruncation

/-! ### Global Lipschitz bounds for `G`-reflector stacks -/

section GReflectorLipschitz
/-- Euclidean action `(I_{2n} + β u uᵀ J_{2n}) z = z + (β * canonicalSymplecticForm n u z) • u`
of `gReflectorMatrix u β` in terms of `canonicalSymplecticForm n`. -/
theorem toEuclideanLin_gReflectorMatrix_eq_canonicalSymplecticForm {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Matrix.toEuclideanLin (gReflectorMatrix u β) z =
      z + (β * canonicalSymplecticForm n u z) • u := by
  rw [toEuclideanLin_gReflectorMatrix_apply, canonicalSymplecticForm_apply]

/-- A single `G`-reflector `gReflectorMatrix u β` is `(1 + ‖β‖₊ * ‖u‖₊ ^ 2)`-Lipschitz on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem lipschitzWith_toEuclideanLin_gReflectorMatrix {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (β : ℝ) :
    LipschitzWith (1 + ‖β‖₊ * ‖u‖₊ ^ 2)
      (fun z ↦ Matrix.toEuclideanLin (gReflectorMatrix u β) z) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← (Matrix.toEuclideanLin (gReflectorMatrix u β)).map_sub,
    toEuclideanLin_gReflectorMatrix_eq_canonicalSymplecticForm]
  set w := z₁ - z₂
  have hinner : |canonicalSymplecticForm n u w| ≤ ‖u‖ * ‖w‖ := by
    rw [canonicalSymplecticForm_apply]; simpa [norm_toEuclideanLin_poissonMatrix] using
      abs_real_inner_le_norm u (Matrix.toEuclideanLin (poissonMatrix n) w)
  have hterm : ‖(β * canonicalSymplecticForm n u w) • u‖ ≤ |β| * ‖u‖ ^ 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |β| * |canonicalSymplecticForm n u w| * ‖u‖ ≤ |β| * (‖u‖ * ‖w‖) * ‖u‖ := by gcongr
      _ = |β| * ‖u‖ ^ 2 * ‖w‖ := by ring
  calc ‖w + (β * canonicalSymplecticForm n u w) • u‖
      ≤ ‖w‖ + |β| * ‖u‖ ^ 2 * ‖w‖ := (norm_add_le _ _).trans (add_le_add le_rfl hterm)
    _ = ((1 + ‖β‖₊ * ‖u‖₊ ^ 2 : ℝ≥0) : ℝ) * ‖w‖ := by push_cast; simp [Real.norm_eq_abs]; ring

/-- Explicit Lipschitz constant product of a stack of `G`-reflectors `(β, u)`. -/
noncomputable def reflectorListLipschitzBound {n : ℕ} :
    List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)) → ℝ≥0
  | [] => 1
  | (β, u) :: rest => (1 + ‖β‖₊ * ‖u‖₊ ^ 2) * reflectorListLipschitzBound rest

@[simp, grind =] theorem reflectorListLipschitzBound_nil {n : ℕ} :
    reflectorListLipschitzBound ([] : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) = 1 := by rfl

@[simp, grind =] theorem reflectorListLipschitzBound_cons {n : ℕ} (β : ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (rest : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    reflectorListLipschitzBound ((β, u) :: rest) =
      (1 + ‖β‖₊ * ‖u‖₊ ^ 2) * reflectorListLipschitzBound rest := by rfl

/-- `Matrix.toEuclideanLin (gReflectorProd reflectors)` is globally Lipschitz with constant
`reflectorListLipschitzBound reflectors`. -/
theorem lipschitzWith_toEuclideanLin_gReflectorProd {n : ℕ}
    (reflectors : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) :
    LipschitzWith (reflectorListLipschitzBound reflectors)
      (fun z ↦ Matrix.toEuclideanLin (gReflectorProd reflectors) z) := by
  induction reflectors with
  | nil =>
    rw [reflectorListLipschitzBound_nil, show (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        Matrix.toEuclideanLin (gReflectorProd []) z) = id from funext fun z ↦ by simp]
    exact LipschitzWith.id
  | cons p rest ih =>
    rcases p with ⟨β, u⟩
    rw [reflectorListLipschitzBound_cons, show (fun z ↦ Matrix.toEuclideanLin
        (gReflectorProd ((β, u) :: rest)) z) =
        (fun w ↦ Matrix.toEuclideanLin (gReflectorMatrix u β) w) ∘
        (fun z ↦ Matrix.toEuclideanLin (gReflectorProd rest) z) from funext fun z ↦ by
      rw [gReflectorProd_cons]
      change Matrix.toEuclideanLin (gReflectorMatrix u β * gReflectorProd rest) z =
        (Matrix.toEuclideanLin (gReflectorMatrix u β) ∘ₗ
          Matrix.toEuclideanLin (gReflectorProd rest)) z; rw [← Matrix.toLpLin_mul]]
    exact (lipschitzWith_toEuclideanLin_gReflectorMatrix u β).comp ih
end GReflectorLipschitz

/-! ### Symplectic autoencoder (`f_enc`, `f_dec`) and reconstruction loss `\mathcal{L}_r` -/

section SymplecticAutoencoder
/-- Symplectic encoder `f_enc(x) = τ(G_full (H_full(x)))`. -/
noncomputable def symplecticEncoder {k n : ℕ} (hkn : k ≤ n)
    (G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  phaseTruncation k n hkn (Matrix.toEuclideanLin G_full (henonComp layers x))
/-- Symplectic decoder `f_dec(y) = H_full⁻¹(G_full⁻¹ (ι(y)))`. -/
noncomputable def symplecticDecoder {k n : ℕ} (hkn : k ≤ n)
    (G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonCompInv layers (Matrix.toEuclideanLin G_full⁻¹
    (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y))
private lemma contDiff_toEuclideanLin_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix κ ι ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fun z ↦ Matrix.toEuclideanLin A z) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.contDiff
private lemma symplecticGroup_inv_mem {n : ℕ} {G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG : G ∈ Matrix.symplecticGroup (Fin n) ℝ) : G⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  let g : Matrix.symplecticGroup (Fin n) ℝ := ⟨G, hG⟩
  simpa [g, SymplecticGroup.coe_inv'] using (g⁻¹).2
section AutoencoderDefs
variable {k n : ℕ} (hkn : k ≤ n) (G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
theorem symplecticEncoder_def (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticEncoder hkn G_full layers x =
      phaseTruncation k n hkn (Matrix.toEuclideanLin G_full (henonComp layers x)) := by rfl
theorem symplecticDecoder_def (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    symplecticDecoder hkn G_full layers y = henonCompInv layers (Matrix.toEuclideanLin G_full⁻¹
      (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y)) := by rfl
end AutoencoderDefs
section AutoencoderAPI
variable {k n : ℕ} {hkn : k ≤ n} {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
  {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
/-- `C^m` smoothness of `symplecticEncoder` when all layer potentials are `C^{m+1}`. -/
theorem contDiff_symplecticEncoder {m : WithTop ℕ∞}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ (m + 1) p.1) :
    ContDiff ℝ m (symplecticEncoder hkn G_full layers) := by
  rw [show symplecticEncoder hkn G_full layers = phaseTruncation k n hkn ∘
    (fun z ↦ Matrix.toEuclideanLin G_full z) ∘ henonComp layers from
      funext fun x ↦ by rw [symplecticEncoder_def]; rfl]
  exact (contDiff_phaseTruncation hkn).comp
    ((contDiff_toEuclideanLin_matrix G_full).comp (contDiff_henonComp hlayers))
/-- `C^m` smoothness of `symplecticDecoder` when all layer potentials are `C^{m+1}`. -/
theorem contDiff_symplecticDecoder {m : WithTop ℕ∞}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ (m + 1) p.1) :
    ContDiff ℝ m (symplecticDecoder hkn G_full layers) := by
  rw [show symplecticDecoder hkn G_full layers = henonCompInv layers ∘
    (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z) ∘
    (fun y ↦ Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y) from
      funext fun y ↦ by rw [symplecticDecoder_def]; rfl]
  exact (contDiff_henonCompInv hlayers).comp ((contDiff_toEuclideanLin_matrix G_full⁻¹).comp
    (contDiff_toEuclideanLin_matrix (Matrix.symplecticStiefelInclusion hkn)))
/-- Whenever `G_full ∈ Sp(2n, ℝ)` and potentials are `C²`, `symplecticDecoder` is globally
symplectic (`IsSymplecticMap`). -/
theorem symplecticDecoder_isSymplecticMap (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1) :
    IsSymplecticMap (symplecticDecoder hkn G_full layers) := by
  have hGinv : IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z) :=
    isSymplecticMap_toEuclideanLin_iff.mpr (by
      rw [Matrix.symplecticStiefelSet_self_eq_symplecticGroup]; exact symplecticGroup_inv_mem hG)
  have hι := isSymplecticMap_toEuclideanLin_iff.mpr
    (Matrix.symplecticStiefelInclusion_mem (R := ℝ) hkn)
  rw [show symplecticDecoder hkn G_full layers = henonCompInv layers ∘
    (fun z ↦ Matrix.toEuclideanLin G_full⁻¹ z) ∘
    (fun y ↦ Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y) from
      funext fun y ↦ by rw [symplecticDecoder_def]; rfl]
  exact (isSymplecticMap_henonCompInv hlayers).comp (hGinv.comp hι)
/-- **Exact round-trip latent reconstruction (`f_enc ∘ f_dec = id`)**. -/
@[simp, grind =] theorem symplecticEncoder_symplecticDecoder
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    symplecticEncoder hkn G_full layers (symplecticDecoder hkn G_full layers y) = y := by
  have hGGinv := Matrix.mul_nonsing_inv G_full (SymplecticGroup.symplectic_det hG)
  rw [symplecticEncoder_def, symplecticDecoder_def, henonComp_henonCompInv]
  have hlin : Matrix.toEuclideanLin G_full (Matrix.toEuclideanLin G_full⁻¹
      (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y)) =
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y := by
    change (Matrix.toEuclideanLin G_full ∘ₗ Matrix.toEuclideanLin G_full⁻¹) _ = _
    rw [← Matrix.toLpLin_mul, hGGinv, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hlin, phaseTruncation_comp_symplecticStiefelInclusion]
theorem symplecticEncoder_comp_symplecticDecoder (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticEncoder hkn G_full layers ∘ symplecticDecoder hkn G_full layers = id :=
  funext (symplecticEncoder_symplecticDecoder (hkn := hkn) (layers := layers) hG)
/-- `symplecticDecoder` is globally injective whenever `G_full ∈ Sp(2n, ℝ)`. -/
theorem symplecticDecoder_injective (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    Function.Injective (symplecticDecoder hkn G_full layers) :=
  Function.HasLeftInverse.injective
    ⟨symplecticEncoder hkn G_full layers, symplecticEncoder_symplecticDecoder hG⟩
theorem symplecticDecoder_symplecticEncoder_symplecticDecoder
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    symplecticDecoder hkn G_full layers
      (symplecticEncoder hkn G_full layers (symplecticDecoder hkn G_full layers y)) =
      symplecticDecoder hkn G_full layers y := by rw [symplecticEncoder_symplecticDecoder hG]
theorem symplecticEncoder_symplecticDecoder_symplecticEncoder
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticEncoder hkn G_full layers
      (symplecticDecoder hkn G_full layers (symplecticEncoder hkn G_full layers x)) =
      symplecticEncoder hkn G_full layers x := symplecticEncoder_symplecticDecoder hG _
/-- Full-space reconstruction characterizes `Set.range (symplecticDecoder hkn G_full layers)`. -/
theorem symplecticDecoder_symplecticEncoder_eq_self_iff
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticDecoder hkn G_full layers (symplecticEncoder hkn G_full layers x) = x ↔
      x ∈ Set.range (symplecticDecoder hkn G_full layers) :=
  ⟨fun hx ↦ ⟨symplecticEncoder hkn G_full layers x, hx⟩,
    fun ⟨y, hy⟩ ↦ by rw [← hy, symplecticEncoder_symplecticDecoder hG]⟩
/-- At `k = n`, `symplecticDecoder` and `symplecticEncoder` are global two-sided inverses. -/
@[simp, grind =] theorem symplecticDecoder_symplecticEncoder_self
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticDecoder le_rfl G_full layers (symplecticEncoder le_rfl G_full layers x) = x := by
  have hGinvG := Matrix.nonsing_inv_mul G_full (SymplecticGroup.symplectic_det hG)
  rw [symplecticDecoder_def, symplecticEncoder_def,
    toEuclideanLin_symplecticStiefelInclusion_phaseTruncation_self]
  have hlin : Matrix.toEuclideanLin G_full⁻¹ (Matrix.toEuclideanLin G_full (henonComp layers x)) =
      henonComp layers x := by
    change (Matrix.toEuclideanLin G_full⁻¹ ∘ₗ Matrix.toEuclideanLin G_full) _ = _
    rw [← Matrix.toLpLin_mul, hGinvG, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hlin, henonCompInv_henonComp]
/-- At full dimension `k = n`, `symplecticEncoder` is globally symplectic (`IsSymplecticMap`). -/
theorem isSymplecticMap_symplecticEncoder_self (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1) :
    IsSymplecticMap (symplecticEncoder le_rfl G_full layers) := by
  have hτ : IsSymplecticMap (phaseTruncation n n le_rfl) := by
    rw [show phaseTruncation n n le_rfl = id from funext phaseTruncation_self]
    exact IsSymplecticMap.id
  have hGsymp : IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin G_full z) :=
    isSymplecticMap_toEuclideanLin_iff.mpr (by
      rw [Matrix.symplecticStiefelSet_self_eq_symplecticGroup]; exact hG)
  have heq : symplecticEncoder le_rfl G_full layers = phaseTruncation n n le_rfl ∘
      (fun z ↦ Matrix.toEuclideanLin G_full z) ∘ henonComp layers :=
    funext fun x ↦ by rw [symplecticEncoder_def]; rfl
  rw [heq]; exact hτ.comp (hGsymp.comp (isSymplecticMap_henonComp hlayers))
/-- **Co-symplectic (Poisson submersion) property of `symplecticEncoder`**:
`(D f_enc(x)) J_{2n} (D f_enc(x))ᵀ = J_{2k}` everywhere. -/
theorem euclidJacobian_symplecticEncoder_mul_poissonMatrix_mul_transpose
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (symplecticEncoder hkn G_full layers) x * poissonMatrix n *
      (euclidJacobian (symplecticEncoder hkn G_full layers) x)ᵀ = poissonMatrix k := by
  have hH := isSymplecticMap_henonComp hlayers; have hHd := hH.differentiable x
  have hL : DifferentiableAt ℝ (fun z ↦ Matrix.toEuclideanLin G_full z) (henonComp layers x) :=
    (Matrix.toEuclideanLin G_full).toContinuousLinearMap.differentiableAt
  have hτ : DifferentiableAt ℝ (phaseTruncation k n hkn)
      (Matrix.toEuclideanLin G_full (henonComp layers x)) :=
    (differentiable_phaseTruncation hkn).differentiableAt
  have hci : DifferentiableAt ℝ (fun z ↦ Matrix.toEuclideanLin G_full (henonComp layers z)) x :=
    hL.comp x hHd
  set Jp := euclidJacobian (phaseTruncation k n hkn)
    (Matrix.toEuclideanLin G_full (henonComp layers x))
  set Js := G_full * euclidJacobian (henonComp layers) x
  have hjac : euclidJacobian (symplecticEncoder hkn G_full layers) x = Jp * Js := by
    have h1 : symplecticEncoder hkn G_full layers = phaseTruncation k n hkn ∘
        fun z ↦ Matrix.toEuclideanLin G_full (henonComp layers z) :=
      funext fun z ↦ by rw [symplecticEncoder_def]; rfl
    have hJ1 := euclidJacobian_comp (Ψ := phaseTruncation k n hkn)
      (Φ := fun z ↦ Matrix.toEuclideanLin G_full (henonComp layers z)) hτ hci
    have hJ2 := euclidJacobian_comp (Ψ := fun z ↦ Matrix.toEuclideanLin G_full z)
      (Φ := henonComp layers) hL hHd
    rw [h1, hJ1]; change Jp * euclidJacobian ((fun z ↦ Matrix.toEuclideanLin G_full z) ∘
      henonComp layers) x = Jp * Js; rw [hJ2, euclidJacobian_toEuclideanLin]
  have hHmem : euclidJacobian (henonComp layers) x ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    mem_symplecticGroup_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hH x).2
  have hS : Js * poissonMatrix n * Jsᵀ = poissonMatrix n :=
    mem_symplecticGroup_iff_mul_poissonMatrix_mul_transpose.mp
      ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem hG hHmem)
  rw [hjac, Matrix.transpose_mul]
  calc (Jp * Js) * poissonMatrix n * (Jsᵀ * Jpᵀ)
      = Jp * (Js * poissonMatrix n * Jsᵀ) * Jpᵀ := by simp only [Matrix.mul_assoc]
    _ = Jp * poissonMatrix n * Jpᵀ := by rw [hS]
    _ = poissonMatrix k := euclidJacobian_phaseTruncation_mul_poissonMatrix_mul_transpose hkn _
/-- Chain-rule right-inverse identity `(D f_enc)(f_dec y) * (D f_dec)(y) = I_{2k}`. -/
theorem euclidJacobian_symplecticEncoder_mul_symplecticDecoder
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian (symplecticEncoder hkn G_full layers) (symplecticDecoder hkn G_full layers y) *
      euclidJacobian (symplecticDecoder hkn G_full layers) y = 1 := by
  have h2 : ∀ p ∈ layers, ContDiff ℝ ((1 : WithTop ℕ∞) + 1) p.1 := fun p hp ↦ by
    simpa only [one_add_one_eq_two] using hlayers p hp
  have hdec := ((contDiff_symplecticDecoder (hkn := hkn) (G_full := G_full) (m := 1)
    h2).differentiable one_ne_zero) y
  have henc := ((contDiff_symplecticEncoder (hkn := hkn) (G_full := G_full) (m := 1)
    h2).differentiable one_ne_zero) (symplecticDecoder hkn G_full layers y)
  rw [← euclidJacobian_comp henc hdec,
    symplecticEncoder_comp_symplecticDecoder (hkn := hkn) (layers := layers) hG, euclidJacobian_id]
end AutoencoderAPI
/-- Autoencoder mean squared reconstruction loss
`\mathcal{L}_r = (1 / (T + 1)) ∑_{i=0}^T ‖x_i - f_dec(f_enc(x_i))‖_2^2`. -/
noncomputable def autoencoderReconstructionLoss {ι κ : Type*} [Fintype ι]
    (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (T : ℕ) (x : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (1 / ((T : ℝ) + 1)) * ∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖ ^ 2
theorem autoencoderReconstructionLoss_def {ι κ : Type*} [Fintype ι]
    (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : autoencoderReconstructionLoss f_enc f_dec T x =
      (1 / ((T : ℝ) + 1)) * ∑ i : Fin (T + 1), ‖x i - f_dec (f_enc (x i))‖ ^ 2 := by rfl
/-- `autoencoderReconstructionLoss` is nonnegative for all snapshot sequences `x`. -/
theorem autoencoderReconstructionLoss_nonneg {ι κ : Type*} [Fintype ι]
    (f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ ι) : 0 ≤ autoencoderReconstructionLoss f_enc f_dec T x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp, grind =] theorem autoencoderReconstructionLoss_eq_zero_iff {ι κ : Type*} [Fintype ι]
    {f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ ι} :
    autoencoderReconstructionLoss f_enc f_dec T x = 0 ↔
      ∀ i : Fin (T + 1), f_dec (f_enc (x i)) = x i := by
  rw [autoencoderReconstructionLoss_def, mul_eq_zero,
    or_iff_right (one_div_ne_zero (by positivity)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h i ↦ (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))))).symm,
    fun h i _ ↦ by rw [h i, sub_self, norm_zero, sq, mul_zero]⟩
/-- `autoencoderReconstructionLoss` vanishes on snapshots lying in `Set.range symplecticDecoder`. -/
theorem autoencoderReconstructionLoss_symplectic_eq_zero_of_range {k n : ℕ} (hkn : k ≤ n)
    {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    {T : ℕ} {x : Fin (T + 1) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hx : ∀ i : Fin (T + 1), x i ∈ Set.range (symplecticDecoder hkn G_full layers)) :
    autoencoderReconstructionLoss
      (symplecticEncoder hkn G_full layers) (symplecticDecoder hkn G_full layers) T x = 0 :=
  autoencoderReconstructionLoss_eq_zero_iff.mpr fun i ↦
    (symplecticDecoder_symplecticEncoder_eq_self_iff hG (x i)).mpr (hx i)
end SymplecticAutoencoder

/-! ### Latent dynamics learning (`f_flow`, `\mathcal{L}_f`) and multi-step conjugacy -/

section LatentDynamics
/-- Autonomous `m`-step discrete-time latent flow rollout `f_flow^[m](y₀)`. -/
def latentFlowRollout {ι : Type*} (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (m : ℕ) (y₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := f_flow^[m] y₀
theorem latentFlowRollout_def {ι : Type*} (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (m : ℕ) (y₀ : EuclideanSpace ℝ ι) : latentFlowRollout f_flow m y₀ = f_flow^[m] y₀ := by rfl
@[simp, grind =] theorem latentFlowRollout_zero {ι : Type*}
    (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y₀ : EuclideanSpace ℝ ι) :
    latentFlowRollout f_flow 0 y₀ = y₀ := by rfl
@[simp, grind =] theorem latentFlowRollout_succ {ι : Type*}
    (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (m : ℕ) (y₀ : EuclideanSpace ℝ ι) :
    latentFlowRollout f_flow (m + 1) y₀ = f_flow (latentFlowRollout f_flow m y₀) := by
  rw [latentFlowRollout_def, Function.iterate_succ_apply', latentFlowRollout_def]
theorem latentFlowRollout_add {ι : Type*} (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (m₁ m₂ : ℕ) (y₀ : EuclideanSpace ℝ ι) : latentFlowRollout f_flow (m₁ + m₂) y₀ =
      latentFlowRollout f_flow m₁ (latentFlowRollout f_flow m₂ y₀) := by
  rw [latentFlowRollout_def, Function.iterate_add_apply]; rfl
/-- Symplectic latent flow map `f_flow = \mathcal{H}_flow` realized by a latent HénonNet. -/
noncomputable def symplecticLatentFlow {k : ℕ}
    (flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k) := henonComp flowLayers
theorem symplecticLatentFlow_def {k : ℕ}
    (flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))) :
    symplecticLatentFlow flowLayers = henonComp flowLayers := by rfl
/-- `C^m` smoothness of `symplecticLatentFlow` when all flow potentials are `C^{m+1}`. -/
theorem contDiff_symplecticLatentFlow {m : WithTop ℕ∞} {k : ℕ}
    {flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))}
    (hlayers : ∀ p ∈ flowLayers, ContDiff ℝ (m + 1) p.1) :
    ContDiff ℝ m (symplecticLatentFlow flowLayers) := by
  rw [symplecticLatentFlow_def]; exact contDiff_henonComp hlayers
/-- Every latent HénonNet flow `symplecticLatentFlow flowLayers` with `C²` potentials is
globally symplectic (`IsSymplecticMap`). -/
theorem isSymplecticMap_symplecticLatentFlow {k : ℕ}
    {flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))}
    (hlayers : ∀ p ∈ flowLayers, ContDiff ℝ 2 p.1) :
    IsSymplecticMap (symplecticLatentFlow flowLayers) := by
  rw [symplecticLatentFlow_def]; exact isSymplecticMap_henonComp hlayers
/-- `symplecticLatentFlow flowLayers` is globally bijective with explicit analytical inverse. -/
theorem symplecticLatentFlow_bijective {k : ℕ}
    (flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))) :
    Function.Bijective (symplecticLatentFlow flowLayers) := by
  rw [symplecticLatentFlow_def]; exact Function.bijective_iff_has_inverse.mpr
    ⟨henonCompInv flowLayers, henonCompInv_henonComp flowLayers, henonComp_henonCompInv flowLayers⟩
section DecoderFlowComp
variable {k n : ℕ} {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
  {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
/-- Composing `symplecticDecoder` with any symplectic latent map preserves symplecticity. -/
theorem isSymplecticMap_symplecticDecoder_comp (hkn : k ≤ n)
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1)
    {f_flow : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k)}
    (hflow : IsSymplecticMap f_flow) :
    IsSymplecticMap (symplecticDecoder hkn G_full layers ∘ f_flow) :=
  (symplecticDecoder_isSymplecticMap hG hlayers).comp hflow
/-- Composing `symplecticDecoder` with `symplecticLatentFlow` is globally symplectic. -/
theorem isSymplecticMap_symplecticDecoder_comp_symplecticLatentFlow (hkn : k ≤ n)
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ) (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1)
    {flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k))}
    (hflow : ∀ p ∈ flowLayers, ContDiff ℝ 2 p.1) :
    IsSymplecticMap (symplecticDecoder hkn G_full layers ∘ symplecticLatentFlow flowLayers) :=
  isSymplecticMap_symplecticDecoder_comp hkn hG hlayers (isSymplecticMap_symplecticLatentFlow hflow)
end DecoderFlowComp
/-- Latent flow prediction loss `\mathcal{L}_f = (1 / T) ∑_{i=1}^T ‖y_i - f_flow(y_{i-1})‖_2^2`. -/
noncomputable def latentFlowPredictionLoss {ι : Type*} [Fintype ι]
    (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (T : ℕ) (y : Fin (T + 1) → EuclideanSpace ℝ ι) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, ‖y i.succ - f_flow (y i.castSucc)‖ ^ 2
section LatentLossAPI
variable {ι : Type*} [Fintype ι] (f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
theorem latentFlowPredictionLoss_def (T : ℕ) (y : Fin (T + 1) → EuclideanSpace ℝ ι) :
    latentFlowPredictionLoss f_flow T y =
      (1 / (T : ℝ)) * ∑ i : Fin T, ‖y i.succ - f_flow (y i.castSucc)‖ ^ 2 := by rfl
@[simp] theorem latentFlowPredictionLoss_zero (y : Fin 1 → EuclideanSpace ℝ ι) :
    latentFlowPredictionLoss f_flow 0 y = 0 := by simp [latentFlowPredictionLoss_def]
/-- `latentFlowPredictionLoss` is nonnegative for all latent sequences `y`. -/
theorem latentFlowPredictionLoss_nonneg (T : ℕ) (y : Fin (T + 1) → EuclideanSpace ℝ ι) :
    0 ≤ latentFlowPredictionLoss f_flow T y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end LatentLossAPI
/-- For `0 < T`, `latentFlowPredictionLoss = 0` iff `y` is an exact discrete orbit of `f_flow`. -/
theorem latentFlowPredictionLoss_eq_zero_iff {ι : Type*} [Fintype ι]
    {f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℕ} (hT : 0 < T)
    {y : Fin (T + 1) → EuclideanSpace ℝ ι} :
    latentFlowPredictionLoss f_flow T y = 0 ↔ ∀ i : Fin T, y i.succ = f_flow (y i.castSucc) := by
  rw [latentFlowPredictionLoss_def, mul_eq_zero,
    or_iff_right (one_div_ne_zero (Nat.cast_pos.mpr hT).ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h i ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))),
    fun h i _ ↦ by rw [h i, sub_self, norm_zero, sq, mul_zero]⟩
/-- For `0 < T`, `latentFlowPredictionLoss = 0` iff `y i = latentFlowRollout f_flow i (y 0)`. -/
theorem latentFlowPredictionLoss_eq_zero_iff_rollout {ι : Type*} [Fintype ι]
    {f_flow : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℕ} (hT : 0 < T)
    {y : Fin (T + 1) → EuclideanSpace ℝ ι} : latentFlowPredictionLoss f_flow T y = 0 ↔
      ∀ i : Fin (T + 1), y i = latentFlowRollout f_flow i (y 0) := by
  rw [latentFlowPredictionLoss_eq_zero_iff hT]; refine ⟨fun h ⟨m, hm⟩ ↦ ?_, fun h i ↦ ?_⟩
  · induction m with
    | zero => rfl
    | succ m ih =>
      have hm' := Nat.lt_of_succ_lt_succ hm
      simpa [Fin.castSucc, Fin.succ, latentFlowRollout_succ] using
        (h ⟨m, hm'⟩).trans (congrArg f_flow (ih (Nat.lt_succ_of_lt hm')))
  · rw [h i.succ, h i.castSucc, Fin.val_succ, Fin.val_castSucc]
    exact latentFlowRollout_succ f_flow i.val (y 0)
section LatentConjugacy
variable {ι κ : Type*} {f_enc : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {f_flow : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
  {f_dec : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
/-- **Multi-step conjugacy (positive iterates)**: if `f_enc ∘ f_dec = id`, then
`(f_dec ∘ f_flow ∘ f_enc)^[r + 1] z₀ = f_dec (f_flow^[r + 1] (f_enc z₀))`. -/
theorem fullRollout_succ_eq_decoder_latentRollout (hinv : ∀ y, f_enc (f_dec y) = y)
    (r : ℕ) (z₀ : EuclideanSpace ℝ ι) : (f_dec ∘ f_flow ∘ f_enc)^[r + 1] z₀ =
      f_dec (latentFlowRollout f_flow (r + 1) (f_enc z₀)) := by
  induction r with
  | zero => simp [latentFlowRollout_def]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.comp_apply, Function.comp_apply, hinv]
    exact congrArg f_dec (latentFlowRollout_succ f_flow (r + 1) (f_enc z₀)).symm
/-- **Multi-step conjugacy on the latent manifold**: if `f_enc ∘ f_dec = id`, then
`(f_dec ∘ f_flow ∘ f_enc)^[m] (f_dec y₀) = f_dec (f_flow^[m] y₀)`. -/
theorem fullRollout_decoder_eq_decoder_latentRollout (hinv : ∀ y, f_enc (f_dec y) = y)
    (m : ℕ) (y₀ : EuclideanSpace ℝ κ) :
    (f_dec ∘ f_flow ∘ f_enc)^[m] (f_dec y₀) = f_dec (latentFlowRollout f_flow m y₀) := by
  cases m with | zero => rfl | succ r => rw [fullRollout_succ_eq_decoder_latentRollout hinv, hinv]
/-- Multi-step iterate formula along an exact discrete full-space rollout `xHat`. -/
theorem fullRollout_eq_decoder_latentRollout_of_fixed {xHat : ℕ → EuclideanSpace ℝ ι} (m : ℕ)
    (hstep : ∀ i < m, xHat (i + 1) = f_dec (f_flow (f_enc (xHat i)))) :
    (f_dec ∘ f_flow ∘ f_enc)^[m] (xHat 0) = xHat m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)),
      Function.comp_apply, Function.comp_apply, ← hstep r (Nat.lt_succ_self r)]
end LatentConjugacy
/-- **Symplectic ROM conjugacy**: for the symplectic autoencoder and `symplecticLatentFlow`, the
full-space rollout from `f_dec(y₀)` equals `f_dec(f_flow^[m](y₀))`. -/
theorem symplecticRollout_eq_decoder_latentFlow {k n : ℕ} (hkn : k ≤ n)
    {G_full : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG : G_full ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
    (flowLayers : List ((EuclideanSpace ℝ (Fin k) → ℝ) × EuclideanSpace ℝ (Fin k)))
    (m : ℕ) (y₀ : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (symplecticDecoder hkn G_full layers ∘ symplecticLatentFlow flowLayers ∘
        symplecticEncoder hkn G_full layers)^[m] (symplecticDecoder hkn G_full layers y₀) =
      symplecticDecoder hkn G_full layers
        (latentFlowRollout (symplecticLatentFlow flowLayers) m y₀) :=
  fullRollout_decoder_eq_decoder_latentRollout (symplecticEncoder_symplecticDecoder hG) m y₀
end LatentDynamics

/-! ### Neural `HenonNet` and Section 3.4 composite architecture bridges -/

section NeuralHenonNetBridge

/-- Realized potential-shift layer list of a neural `H : HenonNet n` under activation `a`. -/
noncomputable def henonNetLayerPairs (a : ℝ → ℝ) {n : ℕ} (H : HenonNet n) :
    List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)) :=
  H.layers.map fun L ↦ (L.evalPotential a, L.shift)

theorem henonNetLayerPairs_def (a : ℝ → ℝ) {n : ℕ} (H : HenonNet n) :
    henonNetLayerPairs a H = H.layers.map fun L ↦ (L.evalPotential a, L.shift) := by rfl

@[simp, grind =] theorem henonComp_henonNetLayerPairs (a : ℝ → ℝ) {n : ℕ} (H : HenonNet n) :
    henonComp (henonNetLayerPairs a H) = H.eval a := by
  rw [henonNetLayerPairs_def, H.eval_def]

@[simp, grind =] theorem henonCompInv_henonNetLayerPairs (a : ℝ → ℝ) {n : ℕ} (H : HenonNet n) :
    henonCompInv (henonNetLayerPairs a H) = H.evalInv a := by
  rw [henonNetLayerPairs_def, H.evalInv_def]

private lemma contDiff_henonNetLayerPairs {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ m a)
    {n : ℕ} (H : HenonNet n) : ∀ p ∈ henonNetLayerPairs a H, ContDiff ℝ m p.1 := by
  rintro p hp; rw [henonNetLayerPairs_def] at hp
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hp
  exact L.contDiff_evalPotential ha

/-- Neural symplectic encoder `f_enc(x) = τ(G_full(H_full(x)))` built from a `G`-reflector stack
`gs` and a full-space neural `Hfull : HenonNet n`. -/
noncomputable def neuralSymplecticEncoder (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  symplecticEncoder hkn (gReflectorProd gs) (henonNetLayerPairs a Hfull)

/-- Neural symplectic decoder `f_dec(y) = H_full⁻¹(G_full⁻¹(ι(y)))` built from a `G`-reflector
stack `gs` and a full-space neural `Hfull : HenonNet n`. -/
noncomputable def neuralSymplecticDecoder (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  symplecticDecoder hkn (gReflectorProd gs) (henonNetLayerPairs a Hfull)

/-- Neural latent symplectic flow `f_flow = H_flow` built from a latent-space `Hflow : HenonNet k`.
-/
noncomputable def neuralSymplecticLatentFlow (a : ℝ → ℝ) {k : ℕ} (Hflow : HenonNet k) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  symplecticLatentFlow (henonNetLayerPairs a Hflow)

theorem neuralSymplecticEncoder_def (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) :
    neuralSymplecticEncoder a hkn gs Hfull =
      symplecticEncoder hkn (gReflectorProd gs) (henonNetLayerPairs a Hfull) := by rfl

theorem neuralSymplecticDecoder_def (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) :
    neuralSymplecticDecoder a hkn gs Hfull =
      symplecticDecoder hkn (gReflectorProd gs) (henonNetLayerPairs a Hfull) := by rfl

theorem neuralSymplecticLatentFlow_def (a : ℝ → ℝ) {k : ℕ} (Hflow : HenonNet k) :
    neuralSymplecticLatentFlow a Hflow = symplecticLatentFlow (henonNetLayerPairs a Hflow) := by
  rfl

/-- Pointwise evaluation formula `τ(G_full(H_full(x)))` for `neuralSymplecticEncoder`. -/
theorem neuralSymplecticEncoder_apply (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    neuralSymplecticEncoder a hkn gs Hfull x =
      phaseTruncation k n hkn (Matrix.toEuclideanLin (gReflectorProd gs) (Hfull.eval a x)) := by
  rw [neuralSymplecticEncoder_def, symplecticEncoder_def, henonComp_henonNetLayerPairs]

/-- Pointwise evaluation formula `H_full⁻¹(G_full⁻¹(ι(y)))` for `neuralSymplecticDecoder`. -/
theorem neuralSymplecticDecoder_apply (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    neuralSymplecticDecoder a hkn gs Hfull y =
      Hfull.evalInv a (Matrix.toEuclideanLin (gReflectorProd gs)⁻¹
        (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) y)) := by
  rw [neuralSymplecticDecoder_def, symplecticDecoder_def, henonCompInv_henonNetLayerPairs]

@[simp, grind =] theorem neuralSymplecticLatentFlow_eq_eval (a : ℝ → ℝ) {k : ℕ}
    (Hflow : HenonNet k) : neuralSymplecticLatentFlow a Hflow = Hflow.eval a := by
  rw [neuralSymplecticLatentFlow_def, symplecticLatentFlow_def, henonComp_henonNetLayerPairs]

/-- **Bridge to Section 3.4 `compositeSymplecticInverse`**: the analytical left inverse
`σ⁻¹ = ι⁺ ∘ G⁻¹ ∘ H⁻¹` coincides pointwise with coordinate truncation `phaseTruncation` applied
after `(gReflectorProd gs)⁻¹` and `net.evalInv a`. -/
theorem compositeSymplecticInverse_eq_phaseTruncation (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    compositeSymplecticInverse a hkn gs net w =
      phaseTruncation k n hkn (Matrix.toEuclideanLin (gReflectorProd gs)⁻¹ (net.evalInv a w)) := by
  rw [compositeSymplecticInverse_eq_comp, phaseTruncation_eq_symplecticPseudoInv]

/-- If `a` is `C^{m + 1}`, then `neuralSymplecticEncoder a hkn gs Hfull` is `C^m`. -/
theorem contDiff_neuralSymplecticEncoder {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ (m + 1) a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (Hfull : HenonNet n) : ContDiff ℝ m (neuralSymplecticEncoder a hkn gs Hfull) :=
  contDiff_symplecticEncoder (contDiff_henonNetLayerPairs ha Hfull)

/-- If `a` is `C^{m + 1}`, then `neuralSymplecticDecoder a hkn gs Hfull` is `C^m`. -/
theorem contDiff_neuralSymplecticDecoder {m : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ (m + 1) a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (Hfull : HenonNet n) : ContDiff ℝ m (neuralSymplecticDecoder a hkn gs Hfull) :=
  contDiff_symplecticDecoder (contDiff_henonNetLayerPairs ha Hfull)

/-- **Exact round-trip latent reconstruction for neural HénonNet autoencoders**:
`neuralSymplecticEncoder a hkn gs Hfull (neuralSymplecticDecoder a hkn gs Hfull y) = y` for all
activations `a`, reflector stacks `gs`, and neural architectures `Hfull`. -/
@[simp, grind =] theorem neuralSymplecticEncoder_neuralSymplecticDecoder (a : ℝ → ℝ) {k n : ℕ}
    (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    neuralSymplecticEncoder a hkn gs Hfull (neuralSymplecticDecoder a hkn gs Hfull y) = y :=
  symplecticEncoder_symplecticDecoder (gReflectorProd_mem_symplecticGroup gs) y

/-- Whenever `a` is `C²`, `neuralSymplecticDecoder a hkn gs Hfull` is globally symplectic. -/
theorem isSymplecticMap_neuralSymplecticDecoder {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {k n : ℕ}
    (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) :
    IsSymplecticMap (neuralSymplecticDecoder a hkn gs Hfull) :=
  symplecticDecoder_isSymplecticMap (gReflectorProd_mem_symplecticGroup gs)
    (contDiff_henonNetLayerPairs ha Hfull)

/-- Whenever `a` is `C²`, `neuralSymplecticEncoder a hkn gs Hfull` is a Poisson submersion:
`(D f_enc(x)) J_{2n} (D f_enc(x))ᵀ = J_{2k}` everywhere. -/
theorem euclidJacobian_neuralSymplecticEncoder_poissonMatrix {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (neuralSymplecticEncoder a hkn gs Hfull) x * poissonMatrix n *
      (euclidJacobian (neuralSymplecticEncoder a hkn gs Hfull) x)ᵀ = poissonMatrix k :=
  euclidJacobian_symplecticEncoder_mul_poissonMatrix_mul_transpose
    (gReflectorProd_mem_symplecticGroup gs) (contDiff_henonNetLayerPairs ha Hfull) x

/-- Whenever `a` is `C²`, `neuralSymplecticLatentFlow a Hflow` is globally symplectic. -/
theorem isSymplecticMap_neuralSymplecticLatentFlow {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {k : ℕ}
    (Hflow : HenonNet k) : IsSymplecticMap (neuralSymplecticLatentFlow a Hflow) := by
  rw [neuralSymplecticLatentFlow_eq_eval]; exact Hflow.isSymplecticMap_eval ha

/-- **Multi-step rollout conjugacy for neural HénonNet ROMs**: iterating
`f_dec ∘ f_flow ∘ f_enc` from `f_dec(y₀)` equals `f_dec(f_flow^[m](y₀))`. -/
theorem neuralSymplecticRollout_eq_decoder_latentFlow (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (Hfull : HenonNet n) (Hflow : HenonNet k)
    (m : ℕ) (y₀ : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (neuralSymplecticDecoder a hkn gs Hfull ∘ neuralSymplecticLatentFlow a Hflow ∘
        neuralSymplecticEncoder a hkn gs Hfull)^[m]
      (neuralSymplecticDecoder a hkn gs Hfull y₀) =
      neuralSymplecticDecoder a hkn gs Hfull
        (latentFlowRollout (neuralSymplecticLatentFlow a Hflow) m y₀) :=
  symplecticRollout_eq_decoder_latentFlow hkn (gReflectorProd_mem_symplecticGroup gs)
    (henonNetLayerPairs a Hfull) (henonNetLayerPairs a Hflow) m y₀

end NeuralHenonNetBridge

end Papers.arxiv_2508_11911
end
