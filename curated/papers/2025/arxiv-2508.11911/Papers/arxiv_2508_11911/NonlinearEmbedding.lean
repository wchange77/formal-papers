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

public import PaperLib.Analysis.Matrix.MetricProjection
public import Papers.arxiv_2508_11911.HenonNetArchitecture

import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.IsotopyExtension
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import PaperLib.NumericalAnalysis.NeuralNetwork.SmoothApproximation
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonlinear Symplectic Embeddings, Stiefel Characterization, and Direct HénonNet Lifts

Formalization of Section 3.2 (`\label{sec:nonlinear}`, lines 725–809) of Yongsheng Chen, Wei Guo,
Qi Tang, and Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on symplectic
neural networks* (`ex_article.tex`), proved under standard Lean
axioms.

## Main declarations

- **Nonlinear symplectic embedding, Stiefel characterization,
  one-sided pseudo-inverse, and Erratum 2**:
  `Papers.arxiv_2508_11911.le_of_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.toEuclideanLin_injective_of_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.contDiff_nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.transpose_euclidJacobian_nonlinearSymplecticLift_mul_poissonMatrix`,
  `Papers.arxiv_2508_11911.isSymplecticMap_nonlinearSymplecticLift_iff`,
  `Papers.arxiv_2508_11911.isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.forall_canonicalSymplecticForm_fderiv_nonlinearSymplecticLift_iff`,
  `Papers.arxiv_2508_11911.le_of_isSymplecticMap_nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv_comp_self`,
  `Papers.arxiv_2508_11911.injective_nonlinearSymplecticLift_of_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLift_comp_pseudoInv_of_orthogonal`,
  `Papers.arxiv_2508_11911.not_surjective_nonlinearSymplecticLift_of_lt`,
  `Papers.arxiv_2508_11911.ne_id_nonlinearSymplecticLift_comp_pseudoInv_of_lt`,
  `Papers.arxiv_2508_11911.exists_stiefel_nonlinearSymplecticLift_strict_one_sided`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv_eq_pseudoInv`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv_mul_poissonMatrix`.
- **Canonical phase inclusion and direct HénonNet embedding**:
  `Papers.arxiv_2508_11911.rectangularEye`,
  `Papers.arxiv_2508_11911.rectangularEye_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.canonicalPhaseInclusion`,
  `Papers.arxiv_2508_11911.canonicalPhaseInclusion_eq_fromBlocks`,
  `Papers.arxiv_2508_11911.canonicalPhaseInclusion_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.symplecticPseudoInv_canonicalPhaseInclusion`,
  `Papers.arxiv_2508_11911.toEuclideanLin_canonicalPhaseInclusion_phasePair`,
  `Papers.arxiv_2508_11911.directHenonEmbedding`,
  `Papers.arxiv_2508_11911.directHenonEmbeddingPseudoInv`,
  `Papers.arxiv_2508_11911.contDiff_directHenonEmbedding`,
  `Papers.arxiv_2508_11911.isSymplecticMap_directHenonEmbedding`,
  `Papers.arxiv_2508_11911.directHenonEmbeddingPseudoInv_comp_self`,
  `Papers.arxiv_2508_11911.injective_directHenonEmbedding`,
  `Papers.arxiv_2508_11911.not_surjective_directHenonEmbedding_of_lt`,
  `Papers.arxiv_2508_11911.exists_directHenonEmbedding_approx_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.exists_directHenonEmbedding_approx_nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.exists_directHenonEmbedding_tanh_approx_nonlinearSymplecticLift`.

## Source correspondence

Corresponds to Section 3.2 (`\label{sec:nonlinear}`, lines 725–809) of
`ex_article.tex`:
- Lines 730–783 (`\label{eq:nonlinear-sym-lift}`, Stiefel theorem, one-sided pseudo-inverse):
  `Matrix.stiefelMatrixSet`, `Papers.arxiv_2508_11911.nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLift`,
  `Papers.arxiv_2508_11911.isSymplecticMap_nonlinearSymplecticLift_iff`,
  `Papers.arxiv_2508_11911.isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv`,
  `Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv_comp_self`,
  `Papers.arxiv_2508_11911.not_surjective_nonlinearSymplecticLift_of_lt`,
  `Papers.arxiv_2508_11911.ne_id_nonlinearSymplecticLift_comp_pseudoInv_of_lt`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv_eq_pseudoInv`,
  `Papers.arxiv_2508_11911.euclidJacobian_nonlinearSymplecticLiftPseudoInv_mul_poissonMatrix`.
- Lines 786–809:
  `Papers.arxiv_2508_11911.rectangularEye`, `Papers.arxiv_2508_11911.canonicalPhaseInclusion`,
  `Papers.arxiv_2508_11911.canonicalPhaseInclusion_mem_symplecticStiefelSet`,
  `Papers.arxiv_2508_11911.directHenonEmbedding`,
  `Papers.arxiv_2508_11911.directHenonEmbeddingPseudoInv`,
  `Papers.arxiv_2508_11911.isSymplecticMap_directHenonEmbedding`,
  `Papers.arxiv_2508_11911.injective_directHenonEmbedding`,
  `Papers.arxiv_2508_11911.exists_directHenonEmbedding_approx_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.exists_directHenonEmbedding_approx_nonlinearSymplecticLift`.

## Formalization Notes

- **Erratum 2 (lines 764–782, omitted pseudo-inverse display formula and one-sidedness of `g⁺`)**:
  In lines 764–771, the `definition` environment omits the display formula for the one-sided
  symplectic pseudo-inverse, while lines 772–782 write `g⁻¹` and give its Jacobian `Dg⁻¹` together
  with the symplectic inverse identity `Dg⁻¹ = J_{2k}ᵀ (Dg)ᵀ J_{2n}`. Reconstructing the unique
  map `g⁺(u, v) = (Pᵀ (-v + ∇V(u - η)), Pᵀ (u - η))` matching `Dg⁻¹` and inverting
  `\eqref{eq:nonlinear-sym-lift}` on `range(g)`
  (`Papers.arxiv_2508_11911.nonlinearSymplecticLiftPseudoInv`), `g⁺` is strictly a left inverse
  whenever `0 ≤ k < n` (`Papers.arxiv_2508_11911.not_surjective_nonlinearSymplecticLift_of_lt`,
  `Papers.arxiv_2508_11911.ne_id_nonlinearSymplecticLift_comp_pseudoInv_of_lt`, witnessed at
  `k = 1, n = 2` in
  `Papers.arxiv_2508_11911.exists_stiefel_nonlinearSymplecticLift_strict_one_sided`).
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Private Jacobian and linear-map helpers -/

private lemma euclidJacobian_phasePair_eq_fromBlocks {a b : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin a ⊕ Fin a) → EuclideanSpace ℝ (Fin b)}
    {L₁ L₂ : EuclideanSpace ℝ (Fin a ⊕ Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    {z : EuclideanSpace ℝ (Fin a ⊕ Fin a)} (hf₁ : HasFDerivAt f₁ L₁ z) (hf₂ : HasFDerivAt f₂ L₂ z)
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin b) (Fin a) ℝ)
    (hL₁ : ∀ q p, L₁ (phasePair q p) = Matrix.toEuclideanLin A₁₁ q + Matrix.toEuclideanLin A₁₂ p)
    (hL₂ : ∀ q p, L₂ (phasePair q p) = Matrix.toEuclideanLin A₂₁ q + Matrix.toEuclideanLin A₂₂ p) :
    euclidJacobian (fun w ↦ phasePair (f₁ w) (f₂ w)) z = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  have hpair := (hasFDerivAt_phasePair hf₁ hf₂).fderiv
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  conv_lhs => rw [← phasePair_phaseQ_phaseP v]
  conv_rhs => rw [← phasePair_phaseQ_phaseP v]
  rw [toEuclideanLin_euclidJacobian_apply, hpair, toEuclideanLin_fromBlocks_phasePair]
  simp only [add_apply, ContinuousLinearMap.comp_apply, phaseInl_apply, phaseInr_apply,
    phasePair_add, add_zero, zero_add]
  rw [hL₁, hL₂]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix γ β ℝ) (B : Matrix β α ℝ) (x : EuclideanSpace ℝ α) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  change (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B) x = _; rw [← Matrix.toLpLin_mul]

/-! ### Section 3.2: Nonlinear symplectic embedding, Stiefel theorem, and pseudo-inverse -/

section NonlinearSymplecticLift

/-- Membership in `Matrix.stiefelMatrixSet (Fin n) (Fin k)` forces `k ≤ n`. -/
theorem le_of_mem_stiefelMatrixSet {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) : k ≤ n := by
  simpa using (Matrix.mem_stiefelMatrixSet_iff.mp hP).card_le

/-- Every Stiefel matrix `P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)` induces an injective linear
map `Matrix.toEuclideanLin P`. -/
theorem toEuclideanLin_injective_of_mem_stiefelMatrixSet {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    Function.Injective (Matrix.toEuclideanLin P) := by
  have hPtP : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  intro x y hxy
  have h := congrArg (Matrix.toEuclideanLin Pᵀ) hxy
  rwa [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hPtP, Matrix.toLpLin_one,
    LinearMap.id_apply, LinearMap.id_apply] at h

/-- Nonlinear symplectic lift `g(x, y) = (P y + η, -P x + ∇V(P y))` from
`EuclideanSpace ℝ (Fin k ⊕ Fin k)` to `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def nonlinearSymplecticLift {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (Matrix.toEuclideanLin P (phaseP z) + η)
    (-Matrix.toEuclideanLin P (phaseQ z) + gradient V (Matrix.toEuclideanLin P (phaseP z)))

/-- One-sided symplectic pseudo-inverse `g⁺(u, v) = (Pᵀ (-v + ∇V(u - η)), Pᵀ (u - η))` of
`nonlinearSymplecticLift P V η`. -/
noncomputable def nonlinearSymplecticLiftPseudoInv {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  phasePair (Matrix.toEuclideanLin Pᵀ (-phaseP w + gradient V (phaseQ w - η)))
    (Matrix.toEuclideanLin Pᵀ (phaseQ w - η))

section LiftAPI
variable {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
  (η : EuclideanSpace ℝ (Fin n))

theorem nonlinearSymplecticLift_def (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    nonlinearSymplecticLift P V η z =
      phasePair (Matrix.toEuclideanLin P (phaseP z) + η)
        (-Matrix.toEuclideanLin P (phaseQ z) +
          gradient V (Matrix.toEuclideanLin P (phaseP z))) := by rfl
@[simp, grind =] theorem phaseQ_nonlinearSymplecticLift (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    phaseQ (nonlinearSymplecticLift P V η z) = Matrix.toEuclideanLin P (phaseP z) + η :=
  phaseQ_phasePair _ _
@[simp, grind =] theorem phaseP_nonlinearSymplecticLift (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    phaseP (nonlinearSymplecticLift P V η z) =
      -Matrix.toEuclideanLin P (phaseQ z) + gradient V (Matrix.toEuclideanLin P (phaseP z)) :=
  phaseP_phasePair _ _
theorem nonlinearSymplecticLift_phasePair (x y : EuclideanSpace ℝ (Fin k)) :
    nonlinearSymplecticLift P V η (phasePair x y) =
      phasePair (Matrix.toEuclideanLin P y + η)
        (-Matrix.toEuclideanLin P x + gradient V (Matrix.toEuclideanLin P y)) := by
  simp [nonlinearSymplecticLift]

theorem nonlinearSymplecticLiftPseudoInv_def (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    nonlinearSymplecticLiftPseudoInv P V η w =
      phasePair (Matrix.toEuclideanLin Pᵀ (-phaseP w + gradient V (phaseQ w - η)))
        (Matrix.toEuclideanLin Pᵀ (phaseQ w - η)) := by rfl
@[simp, grind =] theorem phaseQ_nonlinearSymplecticLiftPseudoInv
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ (nonlinearSymplecticLiftPseudoInv P V η w) =
      Matrix.toEuclideanLin Pᵀ (-phaseP w + gradient V (phaseQ w - η)) := phaseQ_phasePair _ _
@[simp, grind =] theorem phaseP_nonlinearSymplecticLiftPseudoInv
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP (nonlinearSymplecticLiftPseudoInv P V η w) = Matrix.toEuclideanLin Pᵀ (phaseQ w - η) :=
  phaseP_phasePair _ _
theorem nonlinearSymplecticLiftPseudoInv_phasePair (u v : EuclideanSpace ℝ (Fin n)) :
    nonlinearSymplecticLiftPseudoInv P V η (phasePair u v) =
      phasePair (Matrix.toEuclideanLin Pᵀ (-v + gradient V (u - η)))
        (Matrix.toEuclideanLin Pᵀ (u - η)) := by simp [nonlinearSymplecticLiftPseudoInv]

end LiftAPI

/-- When `k = n` and `P = 1`, `nonlinearSymplecticLift` specializes to `signedHenonStep`. -/
theorem nonlinearSymplecticLift_one_eq_signedHenonStep {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    nonlinearSymplecticLift (1 : Matrix (Fin n) (Fin n) ℝ) V η = signedHenonStep V η := by
  funext z
  rw [nonlinearSymplecticLift_def, signedHenonStep_def]
  simp [Matrix.toLpLin_one]

/-- A `C^{m+1}` potential `V` induces a `C^m` nonlinear symplectic lift. -/
theorem contDiff_nonlinearSymplecticLift {k n : ℕ} {m : WithTop ℕ∞}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (m + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (nonlinearSymplecticLift P V η) := by
  let LP := (Matrix.toEuclideanLin P).toContinuousLinearMap
  change ContDiff ℝ m (fun z ↦
    phasePair (LP (phaseP z) + η) (-LP (phaseQ z) + gradient V (LP (phaseP z))))
  exact contDiff_phasePair ((LP.contDiff.comp phaseP.contDiff).add contDiff_const)
    ((LP.contDiff.comp phaseQ.contDiff).neg.add
      ((hV.gradient_right le_rfl).comp (LP.contDiff.comp phaseP.contDiff)))

/-- A `C^{m+1}` potential `V` induces a `C^m` pseudo-inverse `nonlinearSymplecticLiftPseudoInv`. -/
theorem contDiff_nonlinearSymplecticLiftPseudoInv {k n : ℕ} {m : WithTop ℕ∞}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (m + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (nonlinearSymplecticLiftPseudoInv P V η) := by
  let LPt := (Matrix.toEuclideanLin Pᵀ).toContinuousLinearMap
  change ContDiff ℝ m (fun w ↦
    phasePair (LPt (-phaseP w + gradient V (phaseQ w - η))) (LPt (phaseQ w - η)))
  exact contDiff_phasePair
    (LPt.contDiff.comp (phaseP.contDiff.neg.add
      ((hV.gradient_right le_rfl).comp (phaseQ.contDiff.sub contDiff_const))))
    (LPt.contDiff.comp (phaseQ.contDiff.sub contDiff_const))

/-- Explicit block Jacobian `Dg = [[0, P], [-P, H_V P]]` of `nonlinearSymplecticLift P V η`. -/
theorem euclidJacobian_nonlinearSymplecticLift {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian (nonlinearSymplecticLift P V η) z =
      Matrix.fromBlocks 0 P (-P)
        (euclidJacobian (gradient V) (Matrix.toEuclideanLin P (phaseP z)) * P) := by
  let LP := (Matrix.toEuclideanLin P).toContinuousLinearMap
  have hgrad : Differentiable ℝ (gradient V) :=
    (hV.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hf₁ : HasFDerivAt (fun w ↦ Matrix.toEuclideanLin P (phaseP w) + η) (LP.comp phaseP) z :=
    (LP.hasFDerivAt.comp z phaseP.hasFDerivAt).add_const η
  have hV_comp : HasFDerivAt (gradient V ∘ fun w ↦ LP (phaseP w))
      ((fderiv ℝ (gradient V) (Matrix.toEuclideanLin P (phaseP z))).comp (LP.comp phaseP)) z :=
    (hgrad (Matrix.toEuclideanLin P (phaseP z))).hasFDerivAt.comp z
      (LP.hasFDerivAt.comp z phaseP.hasFDerivAt)
  have hf₂ : HasFDerivAt
      (fun w ↦ -Matrix.toEuclideanLin P (phaseQ w) +
        gradient V (Matrix.toEuclideanLin P (phaseP w)))
      (-(LP.comp phaseQ) +
        ((fderiv ℝ (gradient V) (Matrix.toEuclideanLin P (phaseP z))).comp (LP.comp phaseP))) z :=
    (LP.hasFDerivAt.comp z phaseQ.hasFDerivAt).neg.add hV_comp
  refine euclidJacobian_phasePair_eq_fromBlocks hf₁ hf₂ 0 P (-P)
    (euclidJacobian (gradient V) (Matrix.toEuclideanLin P (phaseP z)) * P)
    (fun _ _ ↦ by simp [LP]) fun _ _ ↦ ?_
  simp only [LP, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', phaseQ_phasePair, phaseP_phasePair,
    ← toEuclideanLin_euclidJacobian_apply, map_neg]
  rw [toEuclideanLin_mul_apply, LinearMap.neg_apply]

/-- Symplectic pullback matrix identity `(Dg)ᵀ J_{2n} Dg = [[0, Pᵀ P], [-Pᵀ P, 0]]`. -/
theorem transpose_euclidJacobian_nonlinearSymplecticLift_mul_poissonMatrix {k n : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (euclidJacobian (nonlinearSymplecticLift P V η) z)ᵀ * poissonMatrix n *
        euclidJacobian (nonlinearSymplecticLift P V η) z =
      Matrix.fromBlocks 0 (Pᵀ * P) (-(Pᵀ * P)) 0 := by
  rw [euclidJacobian_nonlinearSymplecticLift P hV, poissonMatrix_eq_fromBlocks,
    Matrix.fromBlocks_transpose, Matrix.transpose_mul,
    (isSymm_euclidJacobian_gradient hV (Matrix.toEuclideanLin P (phaseP z))).eq]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

/-- **Stiefel characterization of nonlinear symplectic lifts**: `nonlinearSymplecticLift P V η`
preserves the symplectic form (`IsSymplecticMap`) if and only if `Pᵀ * P = 1`. -/
theorem isSymplecticMap_nonlinearSymplecticLift_iff {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMap (nonlinearSymplecticLift P V η) ↔ Pᵀ * P = 1 := by
  have hd : Differentiable ℝ (nonlinearSymplecticLift P V η) :=
    (contDiff_nonlinearSymplecticLift P (m := 1)
      (by simpa only [one_add_one_eq_two] using hV) η).differentiable one_ne_zero
  rw [isSymplecticMap_iff]
  refine ⟨fun h ↦ ?_, fun hP z ↦ ⟨hd z, by
    rw [transpose_euclidJacobian_nonlinearSymplecticLift_mul_poissonMatrix P hV, hP,
      poissonMatrix_eq_fromBlocks]⟩⟩
  have h0 := (h 0).2
  rw [transpose_euclidJacobian_nonlinearSymplecticLift_mul_poissonMatrix P hV,
    poissonMatrix_eq_fromBlocks, Matrix.fromBlocks_inj] at h0
  exact h0.2.1

/-- Equivalence between `IsSymplecticMap (nonlinearSymplecticLift P V η)` and
`P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet {k n : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMap (nonlinearSymplecticLift P V η) ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
  (isSymplecticMap_nonlinearSymplecticLift_iff P hV η).trans
    (Matrix.isOrthonormalCols_iff.symm.trans Matrix.mem_stiefelMatrixSet_iff.symm)

/-- Canonical symplectic pullback characterization of `nonlinearSymplecticLift` on tangent
vectors. -/
theorem forall_canonicalSymplecticForm_fderiv_nonlinearSymplecticLift_iff {k n : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) :
    (∀ z u v : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      canonicalSymplecticForm n (fderiv ℝ (nonlinearSymplecticLift P V η) z u)
        (fderiv ℝ (nonlinearSymplecticLift P V η) z v) = canonicalSymplecticForm k u v) ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
  (isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
    ((contDiff_nonlinearSymplecticLift P (m := 1)
      (by simpa only [one_add_one_eq_two] using hV) η).differentiable one_ne_zero)).symm.trans
    (isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet P hV η)

/-- Symplecticity of `nonlinearSymplecticLift P V η` forces `k ≤ n`. -/
theorem le_of_isSymplecticMap_nonlinearSymplecticLift {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n))
    (hg : IsSymplecticMap (nonlinearSymplecticLift P V η)) : k ≤ n :=
  le_of_mem_stiefelMatrixSet
    ((isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet P hV η).mp hg)

/-- Left-inverse identity: whenever `Pᵀ * P = 1`, `nonlinearSymplecticLiftPseudoInv P V η` is an
exact left inverse of `nonlinearSymplecticLift P V η` (valid for all `V`, `η`, `z`). -/
theorem nonlinearSymplecticLiftPseudoInv_comp_self {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    nonlinearSymplecticLiftPseudoInv P V η (nonlinearSymplecticLift P V η z) = z := by
  have hmul : ∀ u : EuclideanSpace ℝ (Fin k),
      Matrix.toEuclideanLin Pᵀ (Matrix.toEuclideanLin P u) = u := fun u ↦ by
    rw [toEuclideanLin_mul_apply, hP, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [nonlinearSymplecticLiftPseudoInv_def, phaseQ_nonlinearSymplecticLift,
    phaseP_nonlinearSymplecticLift, add_sub_cancel_right]
  have h1 :
      -(-Matrix.toEuclideanLin P (phaseQ z) + gradient V (Matrix.toEuclideanLin P (phaseP z))) +
        gradient V (Matrix.toEuclideanLin P (phaseP z)) = Matrix.toEuclideanLin P (phaseQ z) := by
    abel
  rw [h1, hmul, hmul, phasePair_phaseQ_phaseP]

/-- Whenever `P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)`, `nonlinearSymplecticLift P V η` is
injective. -/
theorem injective_nonlinearSymplecticLift_of_mem_stiefelMatrixSet {k n : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (nonlinearSymplecticLift P V η) :=
  Function.HasLeftInverse.injective ⟨nonlinearSymplecticLiftPseudoInv P V η,
    nonlinearSymplecticLiftPseudoInv_comp_self
      (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)) V η⟩

/-- In the square orthogonal case (`k = n` and `P * Pᵀ = 1`), `nonlinearSymplecticLiftPseudoInv` is
also a right inverse. -/
theorem nonlinearSymplecticLift_comp_pseudoInv_of_orthogonal {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P * Pᵀ = 1) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    nonlinearSymplecticLift P V η (nonlinearSymplecticLiftPseudoInv P V η w) = w := by
  have hmul : ∀ u, Matrix.toEuclideanLin P (Matrix.toEuclideanLin Pᵀ u) = u := fun u ↦ by
    rw [toEuclideanLin_mul_apply, hP, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [nonlinearSymplecticLift_def, phaseQ_nonlinearSymplecticLiftPseudoInv,
    phaseP_nonlinearSymplecticLiftPseudoInv, hmul, hmul, sub_add_cancel]
  have h2 : -(-phaseP w + gradient V (phaseQ w - η)) + gradient V (phaseQ w - η) = phaseP w := by
    abel
  rw [h2, phasePair_phaseQ_phaseP]

/-- For any `k < n`, no `nonlinearSymplecticLift P V η` is surjective onto
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem not_surjective_nonlinearSymplecticLift_of_lt {k n : ℕ} (hkn : k < n)
    (P : Matrix (Fin n) (Fin k) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) : ¬ Function.Surjective (nonlinearSymplecticLift P V η) := by
  intro hsurj
  have hP_surj : Function.Surjective (Matrix.toEuclideanLin P) := fun q ↦ by
    obtain ⟨z, hz⟩ := hsurj (phasePair (q + η) 0)
    exact ⟨phaseP z, by simpa using congrArg phaseQ hz⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hP_surj
  rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- Whenever `k < n`, `nonlinearSymplecticLiftPseudoInv` is strictly one-sided:
`nonlinearSymplecticLift P V η ∘ nonlinearSymplecticLiftPseudoInv P V η ≠ id`. -/
theorem ne_id_nonlinearSymplecticLift_comp_pseudoInv_of_lt {k n : ℕ} (hkn : k < n)
    (P : Matrix (Fin n) (Fin k) ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) :
    nonlinearSymplecticLift P V η ∘ nonlinearSymplecticLiftPseudoInv P V η ≠ id := fun hcomp ↦
  not_surjective_nonlinearSymplecticLift_of_lt hkn P V η
    (Function.RightInverse.surjective (congrFun hcomp))

/-- Concrete `k = 1, n = 2` intended-domain witness: with `P = (1, 0)ᵀ ∈ St(1, 2)`, cubic
potential `V(y) = y₀³ / 3 + y₁² / 2`, and `η = e₀`, `g = nonlinearSymplecticLift P V η` is `C^∞`,
nonlinear, symplectic, and left-inverted by `g⁺`, while `g (g⁺ w) ≠ w` at `w = (e₁, 0)`. -/
theorem exists_stiefel_nonlinearSymplecticLift_strict_one_sided :
    ∃ (P : Matrix (Fin 2) (Fin 1) ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (η : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧ ContDiff ℝ ∞ V ∧
        IsSymplecticMap (nonlinearSymplecticLift P V η) ∧
        (∀ z, nonlinearSymplecticLiftPseudoInv P V η (nonlinearSymplecticLift P V η z) = z) ∧
        nonlinearSymplecticLift P V η (nonlinearSymplecticLiftPseudoInv P V η w) ≠ w := by
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y.ofLp 0) ^ 3 / 3 + (y.ofLp 1) ^ 2 / 2
  let η : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := phasePair (EuclideanSpace.single 1 1) 0
  have hPtP : Pᵀ * P = 1 := by ext i j; fin_cases i; fin_cases j; simp [P, Matrix.mul_apply]
  have hP : P ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) :=
    Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hPtP)
  have hV : ContDiff ℝ ∞ V := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact (((p₀.contDiff.pow 3).div_const 3).add ((p₁.contDiff.pow 2).div_const 2) :
      ContDiff ℝ ∞ fun y ↦ (p₀ y) ^ 3 / 3 + (p₁ y) ^ 2 / 2)
  refine ⟨P, V, η, w, hP, hV,
    (isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet P
      (hV.of_le (by simp)) η).mpr hP,
    nonlinearSymplecticLiftPseudoInv_comp_self hPtP V η, fun heq ↦ ?_⟩
  have hq := congrArg (fun z ↦ (phaseQ z).ofLp 1) heq
  have hPu : ∀ u : EuclideanSpace ℝ (Fin 1), (Matrix.toEuclideanLin P u).ofLp 1 = 0 := fun u ↦ by
    simp [P, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [w, phaseQ_nonlinearSymplecticLift, phaseP_nonlinearSymplecticLiftPseudoInv,
    phaseQ_phasePair, PiLp.add_apply, hPu] at hq
  simp [η, EuclideanSpace.single] at hq

/-- Explicit block Jacobian `Dg⁺ = [[Pᵀ H_V(u - η), -Pᵀ], [Pᵀ, 0]]` of
`nonlinearSymplecticLiftPseudoInv P V η`. -/
theorem euclidJacobian_nonlinearSymplecticLiftPseudoInv {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (nonlinearSymplecticLiftPseudoInv P V η) w =
      Matrix.fromBlocks (Pᵀ * euclidJacobian (gradient V) (phaseQ w - η)) (-Pᵀ) Pᵀ 0 := by
  let LPt := (Matrix.toEuclideanLin Pᵀ).toContinuousLinearMap
  have hgrad : Differentiable ℝ (gradient V) :=
    (hV.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hV_comp : HasFDerivAt (gradient V ∘ fun u ↦ phaseQ u - η)
      ((fderiv ℝ (gradient V) (phaseQ w - η)).comp phaseQ) w :=
    (hgrad (phaseQ w - η)).hasFDerivAt.comp w (phaseQ.hasFDerivAt.sub_const η)
  have hf₁ : HasFDerivAt
      (fun u ↦ Matrix.toEuclideanLin Pᵀ (-phaseP u + gradient V (phaseQ u - η)))
      (LPt.comp (-phaseP + ((fderiv ℝ (gradient V) (phaseQ w - η)).comp phaseQ))) w :=
    LPt.hasFDerivAt.comp w (phaseP.hasFDerivAt.neg.add hV_comp)
  have hf₂ : HasFDerivAt (fun u ↦ Matrix.toEuclideanLin Pᵀ (phaseQ u - η))
      (LPt.comp phaseQ) w :=
    LPt.hasFDerivAt.comp w (phaseQ.hasFDerivAt.sub_const η)
  refine euclidJacobian_phasePair_eq_fromBlocks hf₁ hf₂
    (Pᵀ * euclidJacobian (gradient V) (phaseQ w - η)) (-Pᵀ) Pᵀ 0
    (fun _ _ ↦ ?_) (fun _ _ ↦ by simp [LPt])
  simp only [LPt, ContinuousLinearMap.comp_apply, add_apply, neg_apply,
    LinearMap.coe_toContinuousLinearMap', phaseQ_phasePair, phaseP_phasePair,
    ← toEuclideanLin_euclidJacobian_apply, map_add, map_neg]
  rw [add_comm, toEuclideanLin_mul_apply, LinearMap.neg_apply]

/-- Symplectic pseudo-inverse Jacobian identity: at `w = nonlinearSymplecticLift P V η z`, the
Jacobian of `nonlinearSymplecticLiftPseudoInv P V η` equals the matrix symplectic pseudo-inverse
`(Dg(z))⁺ = J_{2k}ᵀ (Dg(z))ᵀ J_{2n}` of the forward Jacobian. -/
theorem euclidJacobian_nonlinearSymplecticLiftPseudoInv_eq_pseudoInv {k n : ℕ}
    (P : Matrix (Fin n) (Fin k) ℝ) {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian (nonlinearSymplecticLiftPseudoInv P V η) (nonlinearSymplecticLift P V η z) =
      (euclidJacobian (nonlinearSymplecticLift P V η) z).symplecticPseudoInv := by
  rw [euclidJacobian_nonlinearSymplecticLiftPseudoInv P hV, phaseQ_nonlinearSymplecticLift,
    add_sub_cancel_right, ← Matrix.transpose_neg_J_mul_transpose_mul_neg_J,
    ← poissonMatrix_def, ← poissonMatrix_def, euclidJacobian_nonlinearSymplecticLift P hV,
    poissonMatrix_eq_fromBlocks k, poissonMatrix_eq_fromBlocks n, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_transpose, Matrix.transpose_mul,
    (isSymm_euclidJacobian_gradient hV (Matrix.toEuclideanLin P (phaseP z))).eq]
  simp [Matrix.fromBlocks_multiply]

/-- Symplectic co-preservation of `Dg⁺`: whenever `P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)`
and `V` is `C²`, `(Dg⁺(w)) * J_{2n} * (Dg⁺(w))ᵀ = J_{2k}` at every point `w`. -/
theorem euclidJacobian_nonlinearSymplecticLiftPseudoInv_mul_poissonMatrix {k n : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (nonlinearSymplecticLiftPseudoInv P V η) w * poissonMatrix n *
        (euclidJacobian (nonlinearSymplecticLiftPseudoInv P V η) w)ᵀ =
      poissonMatrix k := by
  have hPtP : Pᵀ * P = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  rw [euclidJacobian_nonlinearSymplecticLiftPseudoInv P hV, poissonMatrix_eq_fromBlocks n,
    poissonMatrix_eq_fromBlocks k, Matrix.fromBlocks_transpose, Matrix.transpose_mul,
    (isSymm_euclidJacobian_gradient hV (phaseQ w - η)).eq]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc, hPtP]

end NonlinearSymplecticLift

/-! ### Section 3.2: Canonical inclusion `ι` and direct HénonNet embedding -/

section DirectHenonEmbedding

/-- Rectangular coordinate inclusion matrix `I_{n × k}` for `k ≤ n`. -/
def rectangularEye {k n : ℕ} (hkn : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn)

theorem rectangularEye_def {k n : ℕ} (hkn : k ≤ n) :
    rectangularEye hkn = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn) := by rfl
@[simp, grind =] theorem rectangularEye_apply {k n : ℕ} (hkn : k ≤ n) (i : Fin n) (j : Fin k) :
    rectangularEye hkn i j = if i = Fin.castLE hkn j then 1 else 0 := by
  rw [rectangularEye_def, Matrix.submatrix_apply, Matrix.one_apply, id_eq]

/-- `rectangularEye hkn` belongs to `Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem rectangularEye_mem_stiefelMatrixSet {k n : ℕ} (hkn : k ≤ n) :
    rectangularEye hkn ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj, eq_comm]

/-- Coordinate action of `Matrix.toEuclideanLin (rectangularEye hkn)`: zero-padding `q` from `ℝ^k`
into `ℝ^n`. -/
theorem toEuclideanLin_rectangularEye_apply {k n : ℕ} (hkn : k ≤ n)
    (q : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (Matrix.toEuclideanLin (rectangularEye hkn) q).ofLp i =
      if hi : (i : ℕ) < k then q.ofLp ⟨i, hi⟩ else 0 := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rectangularEye_apply]
  split_ifs with hi
  · have heq : ∀ j : Fin k, (i = Fin.castLE hkn j) ↔ j = ⟨i, hi⟩ := fun _ ↦ by
      simp [Fin.ext_iff, eq_comm]
    simp [heq]
  · simp [show ∀ j : Fin k, i ≠ Fin.castLE hkn j from fun j h ↦ hi (h ▸ j.isLt)]

/-- Coordinate action of `Matrix.toEuclideanLin (rectangularEye hkn)ᵀ`: projection onto the first
`k` coordinates. -/
theorem toEuclideanLin_transpose_rectangularEye_apply {k n : ℕ} (hkn : k ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    (Matrix.toEuclideanLin (rectangularEye hkn)ᵀ u).ofLp j = u.ofLp (Fin.castLE hkn j) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Canonical symplectic phase-space inclusion `ι = diag(I_{n × k}, I_{n × k})` for `k ≤ n`. -/
def canonicalPhaseInclusion {k n : ℕ} (hkn : k ≤ n) : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ :=
  Matrix.symplecticStiefelInclusion hkn

theorem canonicalPhaseInclusion_def {k n : ℕ} (hkn : k ≤ n) :
    canonicalPhaseInclusion hkn = Matrix.symplecticStiefelInclusion hkn := by rfl

/-- Block form `canonicalPhaseInclusion hkn = Matrix.fromBlocks (rectangularEye hkn) 0 0
(rectangularEye hkn)`. -/
theorem canonicalPhaseInclusion_eq_fromBlocks {k n : ℕ} (hkn : k ≤ n) :
    canonicalPhaseInclusion hkn =
      Matrix.fromBlocks (rectangularEye hkn) 0 0 (rectangularEye hkn) := by
  ext (i | i) (j | j) <;>
    simp [canonicalPhaseInclusion_def, Matrix.symplecticStiefelInclusion_apply,
      rectangularEye_apply]

/-- `canonicalPhaseInclusion hkn` belongs to `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem canonicalPhaseInclusion_mem_symplecticStiefelSet {k n : ℕ} (hkn : k ≤ n) :
    canonicalPhaseInclusion hkn ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
  Matrix.symplecticStiefelInclusion_mem hkn

/-- The symplectic pseudo-inverse `(canonicalPhaseInclusion hkn).symplecticPseudoInv` coincides
with `(canonicalPhaseInclusion hkn)ᵀ`. -/
@[simp] theorem symplecticPseudoInv_canonicalPhaseInclusion {k n : ℕ} (hkn : k ≤ n) :
    (canonicalPhaseInclusion hkn).symplecticPseudoInv = (canonicalPhaseInclusion hkn)ᵀ :=
  Matrix.symplecticPseudoInv_symplecticStiefelInclusion hkn

/-- Block action of `canonicalPhaseInclusion hkn` on `phasePair q p`. -/
theorem toEuclideanLin_canonicalPhaseInclusion_phasePair {k n : ℕ} (hkn : k ≤ n)
    (q p : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) (phasePair q p) =
      phasePair (Matrix.toEuclideanLin (rectangularEye hkn) q)
        (Matrix.toEuclideanLin (rectangularEye hkn) p) := by
  rw [canonicalPhaseInclusion_eq_fromBlocks, toEuclideanLin_fromBlocks_phasePair]; simp

/-- Left-inverse identity for `canonicalPhaseInclusion hkn` and its symplectic pseudo-inverse on
Euclidean phase space. -/
theorem toEuclideanLin_canonicalPhaseInclusion_symplecticPseudoInv_comp {k n : ℕ}
    (hkn : k ≤ n) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    Matrix.toEuclideanLin (canonicalPhaseInclusion hkn).symplecticPseudoInv
        (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z) = z := by
  rw [toEuclideanLin_mul_apply, Matrix.symplecticPseudoInv_mul_self_of_mem
    (canonicalPhaseInclusion_mem_symplecticStiefelSet hkn), Matrix.toLpLin_one, LinearMap.id_apply]

/-- Direct HénonNet embedding `HénonNet ∘ ι` from `EuclideanSpace ℝ (Fin k ⊕ Fin k)` to
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def directHenonEmbedding (a : ℝ → ℝ) {k n N : ℕ} (hkn : k ≤ n)
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  henonNetEval a V hin hout η (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z)

/-- Canonical one-sided inverse `ι⁺ ∘ HénonNet⁻¹` of `directHenonEmbedding`. -/
noncomputable def directHenonEmbeddingPseudoInv (a : ℝ → ℝ) {k n N : ℕ} (hkn : k ≤ n)
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
    (η : Fin N → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  Matrix.toEuclideanLin (canonicalPhaseInclusion hkn).symplecticPseudoInv
    (henonNetEvalInv a V hin hout η w)

section DirectAPI
variable (a : ℝ → ℝ) {k n N : ℕ} (hkn : k ≤ n) (V : Fin N → NeuralNetwork.ANN)
  (hin : ∀ i, (V i).inDim = n) (hout : ∀ i, (V i).outDim = 1)
  (η : Fin N → EuclideanSpace ℝ (Fin n))

theorem directHenonEmbedding_def (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    directHenonEmbedding a hkn V hin hout η z =
      henonNetEval a V hin hout η (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z) := by rfl
theorem directHenonEmbeddingPseudoInv_def (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    directHenonEmbeddingPseudoInv a hkn V hin hout η w =
      Matrix.toEuclideanLin (canonicalPhaseInclusion hkn).symplecticPseudoInv
        (henonNetEvalInv a V hin hout η w) := by rfl
theorem directHenonEmbedding_eq_comp :
    directHenonEmbedding a hkn V hin hout η =
      henonNetEval a V hin hout η ∘
        fun z ↦ Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z := by rfl

/-- Exact left-inverse identity for `directHenonEmbedding` and `directHenonEmbeddingPseudoInv`. -/
@[simp, grind =] theorem directHenonEmbeddingPseudoInv_comp_self
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    directHenonEmbeddingPseudoInv a hkn V hin hout η
        (directHenonEmbedding a hkn V hin hout η z) = z := by
  rw [directHenonEmbeddingPseudoInv_def, directHenonEmbedding_def,
    henonNetEvalInv_henonNetEval, toEuclideanLin_canonicalPhaseInclusion_symplecticPseudoInv_comp]

/-- Every `directHenonEmbedding` is globally injective for arbitrary activation `a`. -/
theorem injective_directHenonEmbedding :
    Function.Injective (directHenonEmbedding a hkn V hin hout η) :=
  Function.HasLeftInverse.injective ⟨directHenonEmbeddingPseudoInv a hkn V hin hout η,
    directHenonEmbeddingPseudoInv_comp_self a hkn V hin hout η⟩

end DirectAPI

/-- If the activation `a` is `C^{m+1}`, then `directHenonEmbedding a hkn V hin hout η` is `C^m`. -/
theorem contDiff_directHenonEmbedding {m : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ (m + 1) a) {k n N : ℕ} (hkn : k ≤ n)
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
    (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (directHenonEmbedding a hkn V hin hout η) :=
  (contDiff_henonNetEval ha V hin hout η).comp
    ((Matrix.toEuclideanLin (canonicalPhaseInclusion hkn)).toContinuousLinearMap.contDiff)

/-- Whenever `a` is `C²`, `directHenonEmbedding a hkn V hin hout η` is globally symplectic for
every depth `N` and all network parameters. -/
theorem isSymplecticMap_directHenonEmbedding {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {k n N : ℕ}
    (hkn : k ≤ n) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
    (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMap (directHenonEmbedding a hkn V hin hout η) :=
  (isSymplecticMap_henonNetEval ha V hin hout η).comp
    (isSymplecticMap_toEuclideanLin_iff.mpr (canonicalPhaseInclusion_mem_symplecticStiefelSet hkn))

/-- When `k < n`, `directHenonEmbedding` is never surjective onto ambient phase space. -/
theorem not_surjective_directHenonEmbedding_of_lt (a : ℝ → ℝ) {k n N : ℕ} (hkn : k < n)
    (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
    (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)) :
    ¬ Function.Surjective (directHenonEmbedding a hkn.le V hin hout η) := by
  intro hsurj
  have hlin_surj :
      Function.Surjective (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn.le)) := fun w ↦ by
    obtain ⟨z, hz⟩ := hsurj (henonNetEval a V hin hout η w)
    exact ⟨z, (bijective_henonNetEval a V hin hout η).injective hz⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hlin_surj
  rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- **Universal approximation of smooth injective symplectic embeddings by `HénonNet ∘ ι`**: any
injective `C^∞` symplectic embedding `Φ : ℝ^{2k} → ℝ^{2n}` is uniformly approximated within `ε` on
any compact `Ω ⊆ ℝ^{2k}` by a symplectic direct composition `directHenonEmbedding`. -/
theorem exists_directHenonEmbedding_approx_of_isSymplecticMap {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, a t = p.eval t)
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ_smooth : ContDiff ℝ ∞ Φ) (hΦ_inj : Function.Injective Φ) (hΦ_symp : IsSymplecticMap Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (directHenonEmbedding a hkn V hin hout η) ∧
        ∀ z ∈ Ω, ‖directHenonEmbedding a hkn V hin hout η z - Φ z‖ < ε := by
  obtain ⟨hkn, _, _, _, ψ, _, _, _, _, _, _, hψ_props, hψ_eq⟩ :=
    exists_compactSupport_hamiltonianFlow_comp_linear_eq_on_compact hΦ_smooth hΦ_inj hΦ_symp hΩ
  have hJ0 : euclidJacobian Φ 0 ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
    mem_symplecticStiefelSet_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hΦ_symp 0).2
  obtain ⟨S, hS⟩ := Matrix.exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkn hJ0
  let LS := (Matrix.toEuclideanLin S.1).toContinuousLinearMap
  let Lι := (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn)).toContinuousLinearMap
  let Ψ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun w ↦ ψ 1 (Matrix.toEuclideanLin S.1 w) + Φ 0
  have hS_st : S.1 ∈ Matrix.symplecticStiefelSet (Fin n) (Fin n) ℝ :=
    (Matrix.symplecticStiefelSet_self_eq_symplecticGroup (Fin n) ℝ).symm ▸ S.2
  have hS_inj : Function.Injective (Matrix.toEuclideanLin S.1) := fun _ _ huv ↦
    WithLp.ofLp_injective 2
      (Matrix.mulVec_injective_of_mem_symplecticStiefelSet hS_st (congrArg WithLp.ofLp huv))
  obtain ⟨N, V, hin, hout, η, _, happrox⟩ :=
    exists_henonNetEval_approx_of_not_polynomial (Φ := Ψ) ha hnp
      (((hψ_props 1).2.2.comp LS.contDiff).add contDiff_const)
      ((add_left_injective (Φ 0)).comp ((hψ_props 1).2.1.injective.comp hS_inj))
      (((hψ_props 1).1.comp (isSymplecticMap_toEuclideanLin_iff.mpr hS_st)).add_const (Φ 0))
      (hΩ.image Lι.continuous) hε
  refine ⟨hkn, N, V, hin, hout, η,
    isSymplecticMap_directHenonEmbedding (ha.of_le (by simp)) hkn V hin hout η, fun z hz ↦ ?_⟩
  have hSι : Matrix.toEuclideanLin S.1 (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z) =
      Matrix.toEuclideanLin (euclidJacobian Φ 0) z := by
    rw [toEuclideanLin_mul_apply, canonicalPhaseInclusion_def]
    exact congrArg (fun M ↦ Matrix.toEuclideanLin M z) hS
  have hΨ_eq : Ψ (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z) = Φ z := by
    change ψ 1 (Matrix.toEuclideanLin S.1
      (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z)) + Φ 0 = Φ z
    rw [hSι, hψ_eq z hz]
  simpa only [directHenonEmbedding_def, hΨ_eq] using
    happrox (Matrix.toEuclideanLin (canonicalPhaseInclusion hkn) z) (mem_image_of_mem Lι hz)

/-- Specialization of `exists_directHenonEmbedding_approx_of_isSymplecticMap` to any smooth
nonlinear symplectic lift `nonlinearSymplecticLift P W η₀` with
`P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem exists_directHenonEmbedding_approx_nonlinearSymplecticLift {k n : ℕ} {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, a t = p.eval t)
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ContDiff ℝ ∞ W) (η₀ : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (directHenonEmbedding a hkn V hin hout η) ∧
        ∀ z ∈ Ω,
          ‖directHenonEmbedding a hkn V hin hout η z - nonlinearSymplecticLift P W η₀ z‖ < ε :=
  exists_directHenonEmbedding_approx_of_isSymplecticMap ha hnp
    (contDiff_nonlinearSymplecticLift P (m := ∞) hW η₀)
    (injective_nonlinearSymplecticLift_of_mem_stiefelMatrixSet hP W η₀)
    ((isSymplecticMap_nonlinearSymplecticLift_iff_mem_stiefelMatrixSet P
      (hW.of_le (by simp)) η₀).mpr hP) hΩ hε

/-- Parameter-free `Real.tanh` specialization of
`exists_directHenonEmbedding_approx_nonlinearSymplecticLift`. -/
theorem exists_directHenonEmbedding_tanh_approx_nonlinearSymplecticLift {k n : ℕ}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ContDiff ℝ ∞ W) (η₀ : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hΩ : IsCompact Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hkn : k ≤ n) (N : ℕ) (V : Fin N → NeuralNetwork.ANN) (hin : ∀ i, (V i).inDim = n)
      (hout : ∀ i, (V i).outDim = 1) (η : Fin N → EuclideanSpace ℝ (Fin n)),
      IsSymplecticMap (directHenonEmbedding Real.tanh hkn V hin hout η) ∧
        ∀ z ∈ Ω,
          ‖directHenonEmbedding Real.tanh hkn V hin hout η z -
            nonlinearSymplecticLift P W η₀ z‖ < ε :=
  exists_directHenonEmbedding_approx_nonlinearSymplecticLift
    NeuralNetwork.contDiff_tanh NeuralNetwork.not_exists_polynomial_eval_tanh hP hW η₀ hΩ hε

end DirectHenonEmbedding

end Papers.arxiv_2508_11911

end
