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

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.AreaObstruction
public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonNet
public import Papers.arxiv_2508_11911.LinearReflectors

import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.RidgeFlow
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Composite Symplectic Embeddings and Universal Symplectic Approximation

Formalization of Section 3.4 (`\label{def:composite-embedding}`, lines 959–1028) of Yongsheng Chen,
Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on
symplectic neural networks* (`ex_article.tex`), proved under
standard Lean axioms on `PaperLib.Dynamics.Hamiltonian.SymplecticHenon.HenonNet`,
`PaperLib.Dynamics.Hamiltonian.SymplecticHenon.AreaObstruction`, and
`Papers.arxiv_2508_11911.LinearReflectors`.

## Main declarations

- **Composite symplectic embedding and analytical inverse**:
  `Papers.arxiv_2508_11911.compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse`,
  `Papers.arxiv_2508_11911.compositeSymplecticEmbedding_eq_comp`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse_eq_comp`,
  `Papers.arxiv_2508_11911.contDiff_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.contDiff_infty_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.contDiff_compositeSymplecticInverse`,
  `Papers.arxiv_2508_11911.contDiff_infty_compositeSymplecticInverse`,
  `Papers.arxiv_2508_11911.isSymplecticMap_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.transpose_euclidJacobian_compositeSymplecticEmbedding_poissonMatrix`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse_comp_self`,
  `Papers.arxiv_2508_11911.compositeSymplecticEmbedding_comp_inverse_of_mem_range`,
  `Papers.arxiv_2508_11911.injective_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.bijective_compositeSymplecticEmbedding_self`,
  `Papers.arxiv_2508_11911.symplecticPseudoInv_mul_of_mem_symplecticGroup`,
  `Papers.arxiv_2508_11911.euclidJacobian_compositeSymplecticInverse_comp_self`,
  `Papers.arxiv_2508_11911.euclidJacobian_compositeSymplecticInverse_mul_poissonMatrix`.
- **Pseudo-inverse disproofs, co-symplectic repairs, and punctured-domain area obstruction**:
  `Papers.arxiv_2508_11911.leftInverseCounterexampleOneTwo`,
  `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion_one_two`,
  `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion`,
  `Papers.arxiv_2508_11911.unique_left_inverse_symplecticStiefelInclusion_iff`,
  `Papers.arxiv_2508_11911.eq_symplecticPseudoInv_iff_mul_self_and_symplectic_orth`,
  `Papers.arxiv_2508_11911.symplecticPseudoInv_inclusion_mul_poissonMatrix_mul_transpose`,
  `Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq`,
  `Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq_one_two`,
  `Papers.arxiv_2508_11911.not_exists_compositeSymplecticEmbedding_approx_puncturedPlane`.
- **Universal approximation of global symplectic embeddings and non-vacuity witness**:
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_sSup`,
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_tanh`,
  `Papers.arxiv_2508_11911.cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.contDiff_cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.injective_cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.isSymplecticMap_cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.not_exists_affine_cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.nonvacuous_universal_approx_compositeSymplecticEmbedding`.

## Source correspondence

Corresponds to Section 3.4 (`ex_article.tex`, lines 959–1028):
- Lines 965–981:
  `Papers.arxiv_2508_11911.compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse`,
  `Papers.arxiv_2508_11911.contDiff_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.isSymplecticMap_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.compositeSymplecticInverse_comp_self`,
  `Papers.arxiv_2508_11911.injective_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.euclidJacobian_compositeSymplecticInverse_comp_self`.
- Line 983 (symplectic pseudo-inverse uniqueness and co-symplectic identity):
  `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion_one_two`,
  `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion`,
  `Papers.arxiv_2508_11911.unique_left_inverse_symplecticStiefelInclusion_iff`,
  `Papers.arxiv_2508_11911.eq_symplecticPseudoInv_iff_mul_self_and_symplectic_orth`,
  `Papers.arxiv_2508_11911.symplecticPseudoInv_inclusion_mul_poissonMatrix_mul_transpose`,
  `Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq`.
- Lines 987–1028:
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_sSup`,
  `Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding_tanh`,
  `Papers.arxiv_2508_11911.not_exists_compositeSymplecticEmbedding_approx_puncturedPlane`,
  `Papers.arxiv_2508_11911.cubicRectangularSymplecticEmbedding`,
  `Papers.arxiv_2508_11911.nonvacuous_universal_approx_compositeSymplecticEmbedding`.

## Formalization Notes

- **Erratum 3a (line 983, non-uniqueness of left inverse `L ι = I_{2k}`)**: Line 983 states that
  `ι⁺` is uniquely defined by `ι^+ ι = I_{2k}`. Whenever `0 < k < n` (in particular at
  `k = 1, n = 2`), `ι` has nontrivial left nullspace and admits left inverses `L * ι = 1` distinct
  from `ι⁺`
  (`Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion_one_two`,
  `Papers.arxiv_2508_11911.not_unique_left_inverse_symplecticStiefelInclusion`,
  `Papers.arxiv_2508_11911.unique_left_inverse_symplecticStiefelInclusion_iff`). Uniqueness holds
  once `L` is additionally required to vanish on the symplectic orthogonal complement of `range(ι)`
  (`Papers.arxiv_2508_11911.eq_symplecticPseudoInv_iff_mul_self_and_symplectic_orth`).
- **Erratum 3b (line 983, transpose placement in `(ι⁺)ᵀ J_{2n} ι⁺ = J_{2k}`)**: Since `ι` is
  `2n × 2k`, `ι⁺` is `2k × 2n` and `(ι⁺)ᵀ` is `2n × 2k`, so `(ι⁺)ᵀ J_{2n}` is not conformable when
  `k ≠ n`, while `(ι⁺)ᵀ J_{2k} ι⁺` is `2n × 2n` of rank at most `2k < 2n` and never equals `J_{2n}`
  for `k < n`
  (`Papers.arxiv_2508_11911.not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq`).
  The co-symplectic identity places the transpose on the right factor: `ι⁺ J_{2n} (ι⁺)ᵀ = J_{2k}`
  (`Papers.arxiv_2508_11911.symplecticPseudoInv_inclusion_mul_poissonMatrix_mul_transpose`).
- **Erratum 3c (lines 987–1022 `\label{thm:universal-approx}`, global vs. punctured-domain
  target)**:
  A smooth injective symplectic embedding defined only near a non-simply-connected compact set
  `Ω ⊂ ℝ^{2k}` (such as `Dynamics.puncturedPlaneRadialEmbedding` on `ℝ² \ {0}` around the unit
  circle `S¹`) cannot in general be uniformly approximated within `1 / 2` on `S¹` by any globally
  defined `compositeSymplecticEmbedding` due to symplectic disk-area conservation
  (`Papers.arxiv_2508_11911.not_exists_compositeSymplecticEmbedding_approx_puncturedPlane`).
  Universal approximation holds for globally defined smooth injective symplectic embeddings
  `Φ : ℝ^{2k} → ℝ^{2n}` (`Papers.arxiv_2508_11911.universal_approx_compositeSymplecticEmbedding`).
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Composite Symplectic Embedding and Analytical Inverse -/

section CompositeArchitecture

/-- **Composite symplectic embedding** `σ = H ∘ G ∘ ι : ℝ^{2k} → ℝ^{2n}`, composing the canonical
coordinate symplectic Stiefel inclusion `Matrix.symplecticStiefelInclusion hkn`, a linear
`G`-reflector stack `gReflectorProd gs`, and a nonlinear neural Hénon map `net.eval a`. -/
noncomputable def compositeSymplecticEmbedding (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  net.eval a (Matrix.toEuclideanLin (gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn) z)

/-- **Inverse composite symplectic map** `σ⁻¹ = ι⁺ ∘ G⁻¹ ∘ H⁻¹ : ℝ^{2n} → ℝ^{2k}`, composing the
exact analytical inverse `net.evalInv a`, the inverse `G`-reflector product `(gReflectorProd gs)⁻¹`,
and the symplectic pseudo-inverse `(Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv`. -/
noncomputable def compositeSymplecticInverse (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  Matrix.toEuclideanLin
    ((Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv * (gReflectorProd gs)⁻¹)
    (net.evalInv a w)

theorem compositeSymplecticEmbedding_def (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    compositeSymplecticEmbedding a hkn gs net z =
      net.eval a
        (Matrix.toEuclideanLin (gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn) z) := by
  rfl

theorem compositeSymplecticInverse_def (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    compositeSymplecticInverse a hkn gs net w =
      Matrix.toEuclideanLin
        ((Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv * (gReflectorProd gs)⁻¹)
        (net.evalInv a w) := by rfl

/-- Three-stage sequential composition formula `(H ∘ G ∘ ι)(z)` for
`compositeSymplecticEmbedding`. -/
theorem compositeSymplecticEmbedding_eq_comp (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    compositeSymplecticEmbedding a hkn gs net z =
      net.eval a (Matrix.toEuclideanLin (gReflectorProd gs)
        (Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) z)) := by
  rw [compositeSymplecticEmbedding_def]; congr 1; apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Three-stage sequential composition formula `(ι⁺ ∘ G⁻¹ ∘ H⁻¹)(w)` for
`compositeSymplecticInverse`. -/
theorem compositeSymplecticInverse_eq_comp (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    compositeSymplecticInverse a hkn gs net w =
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv
        (Matrix.toEuclideanLin (gReflectorProd gs)⁻¹ (net.evalInv a w)) := by
  rw [compositeSymplecticInverse_def]; apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

@[simp, grind =] theorem compositeSymplecticEmbedding_nil_id (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    compositeSymplecticEmbedding a hkn [] (HenonNet.id n) z =
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn) z := by
  simp [compositeSymplecticEmbedding_def]

@[simp, grind =] theorem compositeSymplecticInverse_nil_id (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    compositeSymplecticInverse a hkn [] (HenonNet.id n) w =
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion hkn).symplecticPseudoInv w := by
  simp [compositeSymplecticInverse_def]

/-- If `a` is `C^{m + 1}`, then `compositeSymplecticEmbedding a hkn gs net` is `C^m`. -/
theorem contDiff_compositeSymplecticEmbedding {m : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (m + 1) a) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    ContDiff ℝ m (compositeSymplecticEmbedding a hkn gs net) :=
  (net.contDiff_eval ha).comp
    (Matrix.toEuclideanLin
      (gReflectorProd gs * Matrix.symplecticStiefelInclusion hkn)).toContinuousLinearMap.contDiff

/-- If `a` is `C^∞`, then `compositeSymplecticEmbedding a hkn gs net` is `C^∞`. -/
theorem contDiff_infty_compositeSymplecticEmbedding {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    ContDiff ℝ ∞ (compositeSymplecticEmbedding a hkn gs net) :=
  contDiff_compositeSymplecticEmbedding (m := ∞) (by simpa using ha) hkn gs net

/-- If `a` is `C^{m + 1}`, then `compositeSymplecticInverse a hkn gs net` is `C^m`. -/
theorem contDiff_compositeSymplecticInverse {m : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (m + 1) a) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    ContDiff ℝ m (compositeSymplecticInverse a hkn gs net) := by
  let L := (Matrix.toEuclideanLin
    ((Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv *
      (gReflectorProd gs)⁻¹)).toContinuousLinearMap
  change ContDiff ℝ m (L ∘ net.evalInv a)
  exact L.contDiff.comp (net.contDiff_evalInv ha)

/-- If `a` is `C^∞`, then `compositeSymplecticInverse a hkn gs net` is `C^∞`. -/
theorem contDiff_infty_compositeSymplecticInverse {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    ContDiff ℝ ∞ (compositeSymplecticInverse a hkn gs net) :=
  contDiff_compositeSymplecticInverse (m := ∞) (by simpa using ha) hkn gs net

/-- Whenever `a` is `C^2`, `compositeSymplecticEmbedding a hkn gs net` is globally symplectic
regardless of reflector parameters and neural network weights. -/
theorem isSymplecticMap_compositeSymplecticEmbedding {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    IsSymplecticMap (compositeSymplecticEmbedding a hkn gs net) := by
  have hcomp : compositeSymplecticEmbedding a hkn gs net =
      net.eval a ∘ fun z ↦ Matrix.toEuclideanLin (symplecticStiefelReflectorParam hkn gs) z := by
    funext z
    rw [compositeSymplecticEmbedding_def, symplecticStiefelReflectorParam_def, Function.comp_apply]
  rw [hcomp]
  exact (net.isSymplecticMap_eval ha).comp
    (isSymplecticMap_toEuclideanLin_symplecticStiefelReflectorParam hkn gs)

/-- Pointwise Jacobian symplectic identity `Dσ(z)ᵀ J_{2n} Dσ(z) = J_{2k}` for
`σ = compositeSymplecticEmbedding a hkn gs net` whenever `a` is `C^2`. -/
theorem transpose_euclidJacobian_compositeSymplecticEmbedding_poissonMatrix {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z)ᵀ * poissonMatrix n *
        euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z = poissonMatrix k :=
  (isSymplecticMap_iff.mp (isSymplecticMap_compositeSymplecticEmbedding ha hkn gs net) z).2

/-- **Exact left-inverse identity `σ⁻¹(σ(z)) = z`** for every activation `a : ℝ → ℝ` (with zero
smoothness assumptions), every reflector list `gs`, and every `net : HenonNet n`. -/
@[simp, grind =] theorem compositeSymplecticInverse_comp_self (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    compositeSymplecticInverse a hkn gs net (compositeSymplecticEmbedding a hkn gs net z) = z := by
  rw [compositeSymplecticEmbedding_def, compositeSymplecticInverse_def, net.evalInv_eval]
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hmat :
      ((Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv *
          (gReflectorProd gs)⁻¹) *
        (gReflectorProd gs * Matrix.symplecticStiefelInclusion (R := ℝ) hkn) = 1 := by
    calc ((Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv *
            (gReflectorProd gs)⁻¹) *
          (gReflectorProd gs * Matrix.symplecticStiefelInclusion (R := ℝ) hkn)
        = (Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv *
            (((gReflectorProd gs)⁻¹ * gReflectorProd gs) *
              Matrix.symplecticStiefelInclusion (R := ℝ) hkn) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [inv_mul_gReflectorProd, Matrix.one_mul,
            Matrix.symplecticPseudoInv_mul_self_of_mem (Matrix.symplecticStiefelInclusion_mem hkn)]
  rw [hmat, Matrix.one_mulVec]

/-- On the embedded submanifold `Set.range (compositeSymplecticEmbedding a hkn gs net)`,
`compositeSymplecticInverse` is also a right inverse: `σ(σ⁻¹(w)) = w`. -/
theorem compositeSymplecticEmbedding_comp_inverse_of_mem_range (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    {w : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hw : w ∈ Set.range (compositeSymplecticEmbedding a hkn gs net)) :
    compositeSymplecticEmbedding a hkn gs net (compositeSymplecticInverse a hkn gs net w) = w := by
  obtain ⟨z, rfl⟩ := hw; rw [compositeSymplecticInverse_comp_self]

/-- Every `compositeSymplecticEmbedding a hkn gs net` is globally injective for every activation
`a : ℝ → ℝ`, reflector list `gs`, and `net : HenonNet n`. -/
theorem injective_compositeSymplecticEmbedding (a : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    Function.Injective (compositeSymplecticEmbedding a hkn gs net) :=
  Function.LeftInverse.injective (compositeSymplecticInverse_comp_self a hkn gs net)

/-- In the equidimensional case `k = n`, `compositeSymplecticEmbedding a (le_refl n) gs net` is a
global bijection on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` with two-sided inverse
`compositeSymplecticInverse a (le_refl n) gs net`. -/
theorem bijective_compositeSymplecticEmbedding_self (a : ℝ → ℝ) {n : ℕ}
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n) :
    Function.Bijective (compositeSymplecticEmbedding a (le_refl n) gs net) := by
  have hincl : Matrix.symplecticStiefelInclusion (R := ℝ) (le_refl n) = 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨compositeSymplecticInverse a (le_refl n) gs net,
      compositeSymplecticInverse_comp_self a (le_refl n) gs net, fun w ↦ ?_⟩
  rw [compositeSymplecticEmbedding_def, compositeSymplecticInverse_def, hincl,
    Matrix.symplecticPseudoInv_eq_inv_of_mem_symplecticGroup
      (Matrix.symplecticGroup (Fin n) ℝ).one_mem, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hmul : Matrix.toEuclideanLin (gReflectorProd gs)
      (Matrix.toEuclideanLin (gReflectorProd gs)⁻¹ (net.evalInv a w)) = net.evalInv a w := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, gReflectorProd_mul_inv,
      Matrix.one_mulVec]
  rw [hmul, net.eval_evalInv]

/-- Multiplicative equivariance of `Matrix.symplecticPseudoInv` under left multiplication by a
square symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ`:
`(S * M).symplecticPseudoInv = M.symplecticPseudoInv * S⁻¹`. -/
theorem symplecticPseudoInv_mul_of_mem_symplecticGroup {k n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    (S * M).symplecticPseudoInv = M.symplecticPseudoInv * S⁻¹ := by
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (SymplecticGroup.symplectic_det hS)
  have hSJ : Sᵀ * Matrix.J (Fin n) ℝ = Matrix.J (Fin n) ℝ * S⁻¹ := by
    calc Sᵀ * Matrix.J (Fin n) ℝ
        = (Sᵀ * Matrix.J (Fin n) ℝ * S) * S⁻¹ := by rw [Matrix.mul_assoc _ S S⁻¹, hSSinv, mul_one]
      _ = Matrix.J (Fin n) ℝ * S⁻¹ := by rw [SymplecticGroup.mem_iff'.mp hS]
  rw [Matrix.symplecticPseudoInv_def, Matrix.symplecticPseudoInv_def, Matrix.transpose_mul]
  calc (Matrix.J (Fin k) ℝ)ᵀ * (Mᵀ * Sᵀ) * Matrix.J (Fin n) ℝ
      = ((Matrix.J (Fin k) ℝ)ᵀ * Mᵀ) * (Sᵀ * Matrix.J (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
    _ = ((Matrix.J (Fin k) ℝ)ᵀ * Mᵀ * Matrix.J (Fin n) ℝ) * S⁻¹ := by
        rw [hSJ]; simp only [Matrix.mul_assoc]

/-- **Jacobian symplectic pseudo-inverse identity on the embedded submanifold**: whenever `a` is
`C^2`, the Euclidean Jacobian of `compositeSymplecticInverse a hkn gs net` at `σ(z)` equals the
symplectic pseudo-inverse `(euclidJacobian σ z).symplecticPseudoInv` of the forward Jacobian. -/
theorem euclidJacobian_compositeSymplecticInverse_comp_self {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {k n : ℕ} (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian (compositeSymplecticInverse a hkn gs net)
        (compositeSymplecticEmbedding a hkn gs net z) =
      (euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z).symplecticPseudoInv := by
  set G := gReflectorProd gs
  set ι : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ := Matrix.symplecticStiefelInclusion hkn
  let L₁ := (Matrix.toEuclideanLin (G * ι)).toContinuousLinearMap
  let L₂ := (Matrix.toEuclideanLin (ι.symplecticPseudoInv * G⁻¹)).toContinuousLinearMap
  set y := L₁ z
  have heval_diff : Differentiable ℝ (net.eval a) :=
    (net.contDiff_eval (k := 1) (by simpa only [one_add_one_eq_two] using ha)).differentiable
      one_ne_zero
  have hevalInv_diff : Differentiable ℝ (net.evalInv a) :=
    (net.contDiff_evalInv (k := 1) (by simpa only [one_add_one_eq_two] using ha)).differentiable
      one_ne_zero
  set A := euclidJacobian (net.eval a) y
  have hA_symp : A ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    mem_symplecticGroup_iff_poissonMatrix.mpr
      (isSymplecticMap_iff.mp (net.isSymplecticMap_eval ha) y).2
  have hBA : euclidJacobian (net.evalInv a) (net.eval a y) * A = 1 := by
    rw [← euclidJacobian_comp (hevalInv_diff (net.eval a y)) (heval_diff y),
      show net.evalInv a ∘ net.eval a = _root_.id from funext (net.evalInv_eval a),
      euclidJacobian_id]
  have hAinv : euclidJacobian (net.evalInv a) (net.eval a y) = A⁻¹ := by
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (SymplecticGroup.symplectic_det hA_symp)
    calc euclidJacobian (net.evalInv a) (net.eval a y)
        = euclidJacobian (net.evalInv a) (net.eval a y) * (A * A⁻¹) := by rw [hAAinv, mul_one]
      _ = (euclidJacobian (net.evalInv a) (net.eval a y) * A) * A⁻¹ := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hBA, Matrix.one_mul]
  have hcomp₁ : compositeSymplecticEmbedding a hkn gs net = net.eval a ∘ L₁ := rfl
  have hcomp₂ : compositeSymplecticInverse a hkn gs net = L₂ ∘ net.evalInv a := rfl
  have hL₁_jac : euclidJacobian L₁ z = G * ι := euclidJacobian_toEuclideanLin (G * ι) z
  have hL₂_jac : euclidJacobian L₂ (net.evalInv a (net.eval a y)) = ι.symplecticPseudoInv * G⁻¹ :=
    euclidJacobian_toEuclideanLin (ι.symplecticPseudoInv * G⁻¹) _
  have hJac_fwd :
      euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z = A * (G * ι) := by
    rw [hcomp₁, euclidJacobian_comp (heval_diff y) L₁.differentiableAt, hL₁_jac]
  have hJac_inv :
      euclidJacobian (compositeSymplecticInverse a hkn gs net) (net.eval a y) =
        (ι.symplecticPseudoInv * G⁻¹) * A⁻¹ := by
    rw [hcomp₂, euclidJacobian_comp L₂.differentiableAt (hevalInv_diff (net.eval a y)), hL₂_jac,
      hAinv]
  change euclidJacobian (compositeSymplecticInverse a hkn gs net) (net.eval a y) = _
  rw [hJac_inv, hJac_fwd, symplecticPseudoInv_mul_of_mem_symplecticGroup hA_symp,
    symplecticPseudoInv_mul_of_mem_symplecticGroup (gReflectorProd_mem_symplecticGroup gs)]

/-- Co-symplectic Poisson preservation of `euclidJacobian (compositeSymplecticInverse a hkn gs net)`
along the embedded submanifold `σ(z)` whenever `a` is `C^2`. -/
theorem euclidJacobian_compositeSymplecticInverse_mul_poissonMatrix {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) {k n : ℕ} (hkn : k ≤ n)
    (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    let D := euclidJacobian (compositeSymplecticInverse a hkn gs net)
      (compositeSymplecticEmbedding a hkn gs net z)
    D * poissonMatrix n * Dᵀ = poissonMatrix k := by
  dsimp only
  rw [euclidJacobian_compositeSymplecticInverse_comp_self ha, poissonMatrix_def, poissonMatrix_def]
  exact Matrix.symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem
    (mem_symplecticStiefelSet_iff_poissonMatrix.mpr
      (transpose_euclidJacobian_compositeSymplecticEmbedding_poissonMatrix ha hkn gs net z))

end CompositeArchitecture

/-! ### 2. Pseudo-Inverse Disproofs, Co-Symplectic Repairs, and Punctured-Domain Obstruction -/

section ErratumThree

/-- Explicit `2 × 4` left inverse of `Matrix.symplecticStiefelInclusion (by decide : 1 ≤ 2)` over
`ℝ` obtained by perturbing `ι⁺` in the unused second position coordinate `(Sum.inl 0, Sum.inl 1)`.
-/
noncomputable def leftInverseCounterexampleOneTwo : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) ℝ :=
  (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv +
    Matrix.single (Sum.inl 0) (Sum.inl 1) 1

theorem leftInverseCounterexampleOneTwo_def :
    leftInverseCounterexampleOneTwo =
      (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv +
        Matrix.single (Sum.inl 0) (Sum.inl 1) 1 := by rfl

/-- Concrete `k = 1, n = 2` left-inverse non-uniqueness witness: `leftInverseCounterexampleOneTwo`
satisfies `L * ι = I_2` yet `L ≠ ι⁺`, refuting left-inverse uniqueness of `ι⁺`. -/
theorem not_unique_left_inverse_symplecticStiefelInclusion_one_two :
    leftInverseCounterexampleOneTwo *
        Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2) = 1 ∧
      leftInverseCounterexampleOneTwo ≠
        (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv ∧
      ¬ ∀ L : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) ℝ,
          L * Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2) = 1 →
            L = (Matrix.symplecticStiefelInclusion (R := ℝ)
              (by decide : 1 ≤ 2)).symplecticPseudoInv := by
  have hmul : leftInverseCounterexampleOneTwo *
      Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2) = 1 := by
    rw [leftInverseCounterexampleOneTwo_def,
      Matrix.mul_eq_one_iff_sub_symplecticPseudoInv_mul_eq_zero
        (Matrix.symplecticStiefelInclusion_mem (by decide : 1 ≤ 2)), add_sub_cancel_left]
    ext a (y | y) <;> rw [Subsingleton.elim y 0] <;> simp [Matrix.mul_apply, Matrix.single]
  have hne : leftInverseCounterexampleOneTwo ≠
      (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv := by
    intro hEq
    have hzero : (Matrix.single (Sum.inl (0 : Fin 1)) (Sum.inl (1 : Fin 2)) (1 : ℝ)) = 0 :=
      add_eq_left.mp hEq
    have h10 := congrFun (congrFun hzero (Sum.inl 0)) (Sum.inl 1)
    simp at h10
  exact ⟨hmul, hne, fun hall ↦ hne (hall leftInverseCounterexampleOneTwo hmul)⟩

/-- General rectangular disproof of left-inverse uniqueness: whenever `0 < k` and `k < n`,
`Matrix.symplecticStiefelInclusion (le_of_lt hkn)` admits a left inverse `L * ι = 1` over `ℝ`
distinct from `ι.symplecticPseudoInv`. -/
theorem not_unique_left_inverse_symplecticStiefelInclusion {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    ¬ ∀ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) ℝ,
        L * Matrix.symplecticStiefelInclusion (R := ℝ) (le_of_lt hkn) = 1 →
          L = (Matrix.symplecticStiefelInclusion (R := ℝ) (le_of_lt hkn)).symplecticPseudoInv := by
  obtain ⟨L, hne, hmul⟩ :=
    Matrix.exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one (R := ℝ) hk hkn
  exact fun hall ↦ hne (hall L hmul)

/-- **Sharp characterization of left-inverse uniqueness for `symplecticStiefelInclusion hkn`**:
`L * ι = 1` uniquely determines `L = ι.symplecticPseudoInv` over `ℝ` if and only if `k = 0` or
`k = n`. -/
theorem unique_left_inverse_symplecticStiefelInclusion_iff {k n : ℕ} (hkn : k ≤ n) :
    (∀ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) ℝ,
        L * Matrix.symplecticStiefelInclusion (R := ℝ) hkn = 1 →
          L = (Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv) ↔
      k = 0 ∨ k = n := by
  have hnot :=
    Matrix.exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one_iff (R := ℝ) hkn
  constructor
  · intro hall; by_contra h; push Not at h
    obtain ⟨L, hne, hmul⟩ := hnot.mpr ⟨Nat.pos_of_ne_zero h.1, lt_of_le_of_ne hkn h.2⟩
    exact hne (hall L hmul)
  · intro hor L hL; by_contra hne
    have hboth : 0 < k ∧ k < n := hnot.mp ⟨L, hne, hL⟩
    rcases hor with rfl | rfl <;> omega

/-- **Sharp geometric uniqueness characterization of `symplecticPseudoInv`**: for any
`U ∈ symplecticStiefelSet`, `U.symplecticPseudoInv` is the **unique** matrix `L` satisfying both
`L * U = 1` and vanishing on the `poissonMatrix`-orthogonal complement
`{w | Uᵀ *ᵥ (poissonMatrix n *ᵥ w) = 0}`. -/
theorem eq_symplecticPseudoInv_iff_mul_self_and_symplectic_orth {k n : ℕ}
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hU : U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ)
    (L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) ℝ) :
    L = U.symplecticPseudoInv ↔
      L * U = 1 ∧ ∀ w : Fin n ⊕ Fin n → ℝ, Uᵀ *ᵥ (poissonMatrix n *ᵥ w) = 0 → L *ᵥ w = 0 := by
  have hUP : Uᵀ * poissonMatrix n * U = poissonMatrix k :=
    mem_symplecticStiefelSet_iff_poissonMatrix.mp hU
  have hpseudo : U.symplecticPseudoInv = -poissonMatrix k * Uᵀ * poissonMatrix n := by
    rw [poissonMatrix_def, poissonMatrix_def, neg_neg, Matrix.mul_neg,
      Matrix.neg_J_mul_transpose_mul_J]
  constructor
  · rintro rfl
    refine ⟨Matrix.symplecticPseudoInv_mul_self_of_mem hU, fun w hw ↦ ?_⟩
    rw [hpseudo, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_zero]
  · rintro ⟨hLU, horth⟩
    ext i j
    set e : Fin n ⊕ Fin n → ℝ := Pi.single j 1
    set w : Fin n ⊕ Fin n → ℝ := e - U *ᵥ (U.symplecticPseudoInv *ᵥ e)
    have hw_orth : Uᵀ *ᵥ (poissonMatrix n *ᵥ w) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hproj : Uᵀ *ᵥ (poissonMatrix n *ᵥ (U *ᵥ (U.symplecticPseudoInv *ᵥ e))) =
          Uᵀ *ᵥ (poissonMatrix n *ᵥ e) := by
        calc Uᵀ *ᵥ (poissonMatrix n *ᵥ (U *ᵥ (U.symplecticPseudoInv *ᵥ e)))
            = (Uᵀ * poissonMatrix n * U) *ᵥ (U.symplecticPseudoInv *ᵥ e) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (poissonMatrix k * (-poissonMatrix k * Uᵀ * poissonMatrix n)) *ᵥ e := by
                rw [hUP, hpseudo, Matrix.mulVec_mulVec]
          _ = ((poissonMatrix k * (-poissonMatrix k)) * (Uᵀ * poissonMatrix n)) *ᵥ e := by
                simp only [Matrix.mul_assoc]
          _ = Uᵀ *ᵥ (poissonMatrix n *ᵥ e) := by
                rw [Matrix.mul_neg, poissonMatrix_mul_self, neg_neg, Matrix.one_mul,
                  Matrix.mulVec_mulVec]
      rw [hproj, sub_self]
    have hLw : L *ᵥ w = 0 := horth w hw_orth
    have hLe : L *ᵥ e = U.symplecticPseudoInv *ᵥ e := by
      have hsub : L *ᵥ e - L *ᵥ (U *ᵥ (U.symplecticPseudoInv *ᵥ e)) = 0 := by
        rwa [Matrix.mulVec_sub] at hLw
      rw [Matrix.mulVec_mulVec (U.symplecticPseudoInv *ᵥ e) L U, hLU, Matrix.one_mulVec] at hsub
      exact sub_eq_zero.mp hsub
    simpa [e, Matrix.mulVec_single_one] using congrFun hLe i

/-- **Sharp co-symplectic identity for `ι⁺`**: for every `hkn : k ≤ n`,
`ι⁺ * poissonMatrix n * (ι⁺)ᵀ = poissonMatrix k` (with transpose on the right factor). -/
theorem symplecticPseudoInv_inclusion_mul_poissonMatrix_mul_transpose {k n : ℕ} (hkn : k ≤ n) :
    (Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv * poissonMatrix n *
        ((Matrix.symplecticStiefelInclusion (R := ℝ) hkn).symplecticPseudoInv)ᵀ =
      poissonMatrix k := by
  rw [poissonMatrix_def, poissonMatrix_def]
  exact Matrix.symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem
    (Matrix.symplecticStiefelInclusion_mem hkn)

private lemma rank_poissonMatrix_eq (n : ℕ) : (poissonMatrix n).rank = 2 * n := by
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  have hle : (poissonMatrix n).rank ≤ 2 * n := hcard ▸ Matrix.rank_le_card_height (poissonMatrix n)
  have hge : 2 * n ≤ (poissonMatrix n).rank := by
    have h1 : (poissonMatrix n * (poissonMatrix n)ᵀ).rank ≤ (poissonMatrix n).rank :=
      Matrix.rank_mul_le_left _ _
    rwa [poissonMatrix_mul_transpose, Matrix.rank_one, hcard] at h1
  exact le_antisymm hle hge

private lemma rank_transpose_symplecticPseudoInv_mul_le {k n : ℕ}
    (U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ)
    (M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) :
    ((U.symplecticPseudoInv)ᵀ * M * U.symplecticPseudoInv).rank ≤ 2 * k := by
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp [two_mul]
  calc ((U.symplecticPseudoInv)ᵀ * M * U.symplecticPseudoInv).rank
      ≤ (U.symplecticPseudoInv).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_height _
    _ = 2 * k := hcard

/-- **Rank-obstruction disproof for left-transposed `(ι⁺)ᵀ`**: whenever `k < n`, `(ι⁺)ᵀ` has shape
`2n × 2k`, and the conformable `2n × 2n` sandwich `(ι⁺)ᵀ * poissonMatrix k * ι⁺` has rank at most
`2k < 2n`, hence never equals `poissonMatrix n`. -/
theorem not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq {k n : ℕ}
    (hkn : k < n) :
    ((Matrix.symplecticStiefelInclusion (R := ℝ) (le_of_lt hkn)).symplecticPseudoInv)ᵀ *
        poissonMatrix k *
        (Matrix.symplecticStiefelInclusion (R := ℝ) (le_of_lt hkn)).symplecticPseudoInv ≠
      poissonMatrix n := by
  intro hEq
  have hrank_le := rank_transpose_symplecticPseudoInv_mul_le
    (Matrix.symplecticStiefelInclusion (R := ℝ) (le_of_lt hkn)) (poissonMatrix k)
  rw [hEq, rank_poissonMatrix_eq] at hrank_le; omega

/-- Concrete `k = 1, n = 2` (`4 × 4` vs `2 × 2`) specialization of
`not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq`. -/
theorem not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq_one_two :
    Fintype.card (Fin 1 ⊕ Fin 1) ≠ Fintype.card (Fin 2 ⊕ Fin 2) ∧
      ((Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv)ᵀ *
          poissonMatrix 1 *
          (Matrix.symplecticStiefelInclusion (R := ℝ) (by decide : 1 ≤ 2)).symplecticPseudoInv ≠
        poissonMatrix 2 :=
  ⟨by decide,
    not_transpose_inclusion_pseudoInv_mul_poissonMatrix_eq (by decide : 1 < 2)⟩

/-- **Topological symplectic area obstruction for `compositeSymplecticEmbedding` on a punctured
domain**: even though `puncturedPlaneRadialEmbedding` is `C^∞`, injective, and symplectic on an open
neighborhood `{0}ᶜ` of the compact unit circle `Metric.sphere 0 1`, for every `C³` scalar activation
`a : ℝ → ℝ` there exist no reflector list `gs` and `net : HenonNet 1` such that
`compositeSymplecticEmbedding a (le_refl 1) gs net` approximates `puncturedPlaneRadialEmbedding`
within `1 / 2` on `Metric.sphere 0 1`. -/
theorem not_exists_compositeSymplecticEmbedding_approx_puncturedPlane {a : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) :
    ¬ ∃ (gs : List (ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) (net : HenonNet 1),
        ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
          ‖puncturedPlaneRadialEmbedding z -
              compositeSymplecticEmbedding a (le_refl 1) gs net z‖ < 1 / 2 := by
  rintro ⟨gs, net, happrox⟩
  have ha3 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) a := ha.of_le (by decide)
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by decide)
  exact not_exists_global_symplecticMap_approx_puncturedPlaneRadialEmbedding
    ⟨compositeSymplecticEmbedding a (le_refl 1) gs net,
      contDiff_compositeSymplecticEmbedding ha3 (le_refl 1) gs net,
      isSymplecticMap_compositeSymplecticEmbedding ha2 (le_refl 1) gs net,
      fun z hz ↦ by rw [norm_sub_rev]; exact happrox z hz⟩

end ErratumThree

/-! ### 3. Universal Approximation for Symplectic Embeddings and Non-Vacuity Witness -/

section UniversalApproximation

/-- **Universal approximation of global symplectic embeddings by the composite architecture**: for
any non-polynomial `C^∞` activation `a : ℝ → ℝ`, any global `C^∞` injective symplectic embedding
`Φ : ℝ^{2k} → ℝ^{2n}`, any compact domain `Ω ⊆ ℝ^{2k}`, and any `ε > 0`, there exist `hkn : k ≤ n`,
a `G`-reflector stack `gs` of length at most `4 * n`, and a shallow `net : HenonNet n` such that
`compositeSymplecticEmbedding a hkn gs net` is a global `C^∞` injective symplectic embedding
uniformly `ε`-close to `Φ` on `Ω`. -/
theorem universal_approx_compositeSymplecticEmbedding {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n),
      gs.length ≤ 4 * n ∧
        net.IsShallow ∧
        ContDiff ℝ ∞ (compositeSymplecticEmbedding a hkn gs net) ∧
        Function.Injective (compositeSymplecticEmbedding a hkn gs net) ∧
        IsSymplecticMap (compositeSymplecticEmbedding a hkn gs net) ∧
        ∀ z ∈ Ω, ‖Φ z - compositeSymplecticEmbedding a hkn gs net z‖ < ε := by
  obtain ⟨hkn, hU₀, net, hshallow, -, -, -, happrox⟩ :=
    HenonNet.exists_comp_euclidJacobian_approx_on_compact ha hnp hΦ_smooth hΦ_inj hΦ_symp hΩ hε
  obtain ⟨gs, hgs_len, hgs_eq⟩ := exists_gReflectorProd_mul_inclusion_eq hkn hU₀
  refine ⟨hkn, gs, net, hgs_len, hshallow,
    contDiff_infty_compositeSymplecticEmbedding ha hkn gs net,
    injective_compositeSymplecticEmbedding a hkn gs net,
    isSymplecticMap_compositeSymplecticEmbedding (ha.of_le (by simp)) hkn gs net, fun z hz ↦ ?_⟩
  rw [compositeSymplecticEmbedding_def, hgs_eq]; exact happrox z hz

/-- Supremum-norm and explicit Jacobian formulation on a nonempty compact domain `Ω`:
`sSup ((fun z ↦ ‖Φ z - σ z‖) '' Ω) < ε` and `(Dσ(z))ᵀ J_{2n} Dσ(z) = J_{2k}` everywhere. -/
theorem universal_approx_compositeSymplecticEmbedding_sSup {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n),
      gs.length ≤ 4 * n ∧
        net.IsShallow ∧
        sSup ((fun z ↦ ‖Φ z - compositeSymplecticEmbedding a hkn gs net z‖) '' Ω) < ε ∧
        ∀ z, (euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z)ᵀ * poissonMatrix n *
          euclidJacobian (compositeSymplecticEmbedding a hkn gs net) z = poissonMatrix k := by
  obtain ⟨hkn, gs, net, hlen, hshallow, hσ_smooth, -, hσ_symp, happrox⟩ :=
    universal_approx_compositeSymplecticEmbedding ha hnp hΦ_smooth hΦ_inj hΦ_symp hΩ hε
  let err : EuclideanSpace ℝ (Fin k ⊕ Fin k) → ℝ :=
    fun z ↦ ‖Φ z - compositeSymplecticEmbedding a hkn gs net z‖
  have herr_cont : Continuous err := (hΦ_smooth.continuous.sub hσ_smooth.continuous).norm
  obtain ⟨z_max, hz_max, hmax⟩ := hΩ.exists_isMaxOn hΩ_ne herr_cont.continuousOn
  have hsSup_le : sSup (err '' Ω) ≤ err z_max :=
    csSup_le (hΩ_ne.image err) fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hmax hz
  exact ⟨hkn, gs, net, hlen, hshallow, hsSup_le.trans_lt (happrox z_max hz_max),
    fun z ↦ (isSymplecticMap_iff.mp hσ_symp z).2⟩

/-- Specialization of `universal_approx_compositeSymplecticEmbedding` to `Real.tanh`. -/
theorem universal_approx_compositeSymplecticEmbedding_tanh {k n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (gs : List (ℝ × EuclideanSpace ℝ (Fin n ⊕ Fin n))) (net : HenonNet n),
      gs.length ≤ 4 * n ∧
        net.IsShallow ∧
        ContDiff ℝ ∞ (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
        Function.Injective (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
        IsSymplecticMap (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
        ∀ z ∈ Ω, ‖Φ z - compositeSymplecticEmbedding Real.tanh hkn gs net z‖ < ε :=
  universal_approx_compositeSymplecticEmbedding NeuralNetwork.contDiff_tanh
    NeuralNetwork.not_exists_polynomial_eval_tanh hΦ_smooth hΦ_inj hΦ_symp hΩ hε

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness (`k = 1, n = 2` Nonlinear Cubic Embedding) -/

/-- Explicit nonlinear rectangular symplectic embedding `Φ : ℝ² → ℝ⁴` (`k = 1, n = 2`) given in
canonical `(q, p)` block coordinates by `Φ((q₀), (p₀)) = ((q₀, 0), (p₀ + q₀³, 0))`. -/
noncomputable def cubicRectangularSymplecticEmbedding
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  phasePair
    ((phaseQ z).ofLp 0 • EuclideanSpace.single 0 1)
    (((phaseP z).ofLp 0 + (phaseQ z).ofLp 0 ^ 3) • EuclideanSpace.single 0 1)

theorem cubicRectangularSymplecticEmbedding_def (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    cubicRectangularSymplecticEmbedding z =
      phasePair
        ((phaseQ z).ofLp 0 • EuclideanSpace.single 0 1)
        (((phaseP z).ofLp 0 + (phaseQ z).ofLp 0 ^ 3) • EuclideanSpace.single 0 1) := by rfl

@[simp] theorem cubicRectangularSymplecticEmbedding_phasePair (q p : EuclideanSpace ℝ (Fin 1)) :
    cubicRectangularSymplecticEmbedding (phasePair q p) =
      phasePair (q.ofLp 0 • EuclideanSpace.single 0 1)
        ((p.ofLp 0 + q.ofLp 0 ^ 3) • EuclideanSpace.single 0 1) := by
  simp [cubicRectangularSymplecticEmbedding_def]

private lemma cubicRectangularSymplecticEmbedding_eq_inclusion_comp_ridgeFlow :
    cubicRectangularSymplecticEmbedding =
      (fun w ↦ Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion (by decide : 1 ≤ 2)) w) ∘
        ridgeHamiltonianFlow (-1 / 4) (phasePair (EuclideanSpace.single 0 1) 0) 4 1 := by
  funext z
  set q₀ : ℝ := (phaseQ z).ofLp 0
  set p₀ : ℝ := (phaseP z).ofLp 0
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hq_eq : phaseQ z = q₀ • e₁ := by ext i; rw [Subsingleton.elim i 0]; simp [q₀, e₁]
  have hp_eq : phaseP z = p₀ • e₁ := by ext i; rw [Subsingleton.elim i 0]; simp [p₀, e₁]
  have hinner : ⟪phasePair e₁ 0, z⟫_ℝ = q₀ := by
    conv_lhs => rw [← phasePair_phaseQ_phaseP z, inner_phasePair, inner_zero_left, add_zero]
    simp [e₁, q₀, EuclideanSpace.inner_single_left]
  have hflow : ridgeHamiltonianFlow (-1 / 4) (phasePair e₁ 0) 4 1 z =
      phasePair (q₀ • e₁) ((p₀ + q₀ ^ 3) • e₁) := by
    rw [ridgeHamiltonianFlow_apply, hinner, toEuclideanLin_poissonMatrix_phasePair]
    conv_lhs => rw [← phasePair_phaseQ_phaseP z, hq_eq, hp_eq]
    rw [phasePair_smul, smul_zero, phasePair_add]
    refine phasePair_inj.mpr ⟨by simp, ?_⟩
    rw [smul_neg, ← neg_smul, ← add_smul]; congr 1; ring
  rw [Function.comp_apply, hflow, cubicRectangularSymplecticEmbedding_def]
  ext (i | i) <;> fin_cases i <;>
    simp [phasePair_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, e₁, q₀, p₀]

/-- `cubicRectangularSymplecticEmbedding` is `C^∞` on all of `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem contDiff_cubicRectangularSymplecticEmbedding :
    ContDiff ℝ ∞ cubicRectangularSymplecticEmbedding := by
  rw [cubicRectangularSymplecticEmbedding_eq_inclusion_comp_ridgeFlow]
  exact (Matrix.toEuclideanLin
    (Matrix.symplecticStiefelInclusion (by decide : 1 ≤ 2))).toContinuousLinearMap.contDiff.comp
    (contDiff_ridgeHamiltonianFlow _ _ _ _)

/-- `cubicRectangularSymplecticEmbedding` is globally injective. -/
theorem injective_cubicRectangularSymplecticEmbedding :
    Function.Injective cubicRectangularSymplecticEmbedding := by
  rw [cubicRectangularSymplecticEmbedding_eq_inclusion_comp_ridgeFlow]
  have hinj_incl : Function.Injective (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      Matrix.toEuclideanLin (Matrix.symplecticStiefelInclusion (by decide : 1 ≤ 2)) w) := by
    have hm := Matrix.mulVec_injective_of_mem_symplecticStiefelSet
      (Matrix.symplecticStiefelInclusion_mem (R := ℝ) (by decide : 1 ≤ 2))
    exact fun u v huv ↦ WithLp.ofLp_injective 2 (hm (congrArg WithLp.ofLp huv))
  exact hinj_incl.comp (Function.LeftInverse.injective (ridgeHamiltonianFlow_neg_time _ _ _ _))

/-- `cubicRectangularSymplecticEmbedding` is globally symplectic (`DΦ(z)ᵀ J_4 DΦ(z) = J_2`). -/
theorem isSymplecticMap_cubicRectangularSymplecticEmbedding :
    IsSymplecticMap cubicRectangularSymplecticEmbedding := by
  rw [cubicRectangularSymplecticEmbedding_eq_inclusion_comp_ridgeFlow]
  exact (isSymplecticMap_toEuclideanLin_iff.mpr
    (Matrix.symplecticStiefelInclusion_mem (by decide : 1 ≤ 2))).comp
    (isSymplecticMap_ridgeHamiltonianFlow _ _ _ _)

/-- `cubicRectangularSymplecticEmbedding` is genuinely nonlinear (not equal to any affine map
`z ↦ Matrix.toEuclideanLin A z + b`). -/
theorem not_exists_affine_cubicRectangularSymplecticEmbedding :
    ¬ ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
        ∀ z, cubicRectangularSymplecticEmbedding z = Matrix.toEuclideanLin A z + b := by
  rintro ⟨A, b, haff⟩
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₁ : e₁.ofLp 0 = 1 := by simp [e₁]
  let ξ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phasePair e₁ 0
  have hΦ0 : (phaseP (cubicRectangularSymplecticEmbedding 0)).ofLp 0 = 0 := by
    rw [cubicRectangularSymplecticEmbedding_def, phaseQ_zero, phaseP_zero, phaseP_phasePair]; simp
  have hΦ1 : (phaseP (cubicRectangularSymplecticEmbedding ξ)).ofLp 0 = 1 := by
    change (phaseP (cubicRectangularSymplecticEmbedding (phasePair e₁ 0))).ofLp 0 = 1
    rw [cubicRectangularSymplecticEmbedding_phasePair, phaseP_phasePair]; simp [he₁]
  have hΦ2 : (phaseP (cubicRectangularSymplecticEmbedding ((2 : ℝ) • ξ))).ofLp 0 = 8 := by
    have he₂ : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by simp
    have h2ξ : (2 : ℝ) • ξ = phasePair ((2 : ℝ) • e₁) 0 := by simp [ξ]
    rw [h2ξ, cubicRectangularSymplecticEmbedding_phasePair, phaseP_phasePair]
    simp only [PiLp.smul_apply, smul_eq_mul, he₁, he₂, mul_one, PiLp.zero_apply, zero_add]
    norm_num
  have h0 := congrArg (fun w ↦ (phaseP w).ofLp 0) (haff 0)
  have h1 := congrArg (fun w ↦ (phaseP w).ofLp 0) (haff ξ)
  have h2 := congrArg (fun w ↦ (phaseP w).ofLp 0) (haff ((2 : ℝ) • ξ))
  rw [hΦ0, map_zero, zero_add] at h0
  rw [hΦ1, map_add, PiLp.add_apply] at h1
  rw [hΦ2, map_smul, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
  linarith

/-- **Intended-domain joint non-vacuity witness**: all hypotheses of
`universal_approx_compositeSymplecticEmbedding` hold simultaneously on the concrete tuple
`(Real.tanh, cubicRectangularSymplecticEmbedding, Metric.closedBall 0 1, 1 / 10)` in rectangular
dimensions `(k = 1, n = 2)`, producing concrete `(hkn, gs, net)` with `gs.length ≤ 8`. -/
theorem nonvacuous_universal_approx_compositeSymplecticEmbedding :
    let Ω : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := Metric.closedBall 0 1
    ContDiff ℝ ∞ Real.tanh ∧
      (¬ ∃ p : Polynomial ℝ, ∀ t, Real.tanh t = p.eval t) ∧
      ContDiff ℝ ∞ cubicRectangularSymplecticEmbedding ∧
      Function.Injective cubicRectangularSymplecticEmbedding ∧
      IsSymplecticMap cubicRectangularSymplecticEmbedding ∧
      IsCompact Ω ∧
      (0 : ℝ) < 1 / 10 ∧
      ∃ (hkn : 1 ≤ 2) (gs : List (ℝ × EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) (net : HenonNet 2),
        gs.length ≤ 4 * 2 ∧
          net.IsShallow ∧
          ContDiff ℝ ∞ (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
          Function.Injective (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
          IsSymplecticMap (compositeSymplecticEmbedding Real.tanh hkn gs net) ∧
          ∀ z ∈ Ω,
            ‖cubicRectangularSymplecticEmbedding z -
                compositeSymplecticEmbedding Real.tanh hkn gs net z‖ < 1 / 10 := by
  dsimp only
  have hΩ : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1) :=
    isCompact_closedBall 0 1
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  exact ⟨NeuralNetwork.contDiff_tanh, NeuralNetwork.not_exists_polynomial_eval_tanh,
    contDiff_cubicRectangularSymplecticEmbedding, injective_cubicRectangularSymplecticEmbedding,
    isSymplecticMap_cubicRectangularSymplecticEmbedding, hΩ, hε,
    universal_approx_compositeSymplecticEmbedding NeuralNetwork.contDiff_tanh
      NeuralNetwork.not_exists_polynomial_eval_tanh contDiff_cubicRectangularSymplecticEmbedding
      injective_cubicRectangularSymplecticEmbedding
      isSymplecticMap_cubicRectangularSymplecticEmbedding hΩ hε⟩

end UniversalApproximation

end Papers.arxiv_2508_11911

end
