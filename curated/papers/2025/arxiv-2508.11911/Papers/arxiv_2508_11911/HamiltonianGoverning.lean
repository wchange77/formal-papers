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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2508_11911.SymplecticPhaseSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hamiltonian Dynamics, Störmer–Verlet Integration, and Symplectic Embeddings

Formalization of Hamilton's equations, autonomous Hamiltonian flow conservation laws, implicit and
separable Störmer–Verlet integration, nonlinear/linear symplectic embeddings, and the matrix
symplectic inverse in Section 2 (`\label{sec:governing}`, lines 180–213 and 263–296) of Yongsheng
Chen, Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-order modeling of Hamiltonian dynamics based on
symplectic neural networks* (`ex_article.tex`), proved under
standard Lean axioms.

## Main declarations

- **Hamilton's equations and autonomous flow invariants**:
  `Papers.arxiv_2508_11911.IsHamiltonianTrajectoryBlock`,
  `Papers.arxiv_2508_11911.IsHamiltonianTrajectory`,
  `Papers.arxiv_2508_11911.gradient_eq_phasePair`,
  `Papers.arxiv_2508_11911.isHamiltonianTrajectory_phasePair_iff`,
  `Papers.arxiv_2508_11911.IsHamiltonianTrajectory.apply_eq`,
  `Papers.arxiv_2508_11911.isHamiltonianTrajectory_hamiltonianFlow`,
  `Papers.arxiv_2508_11911.isHamiltonianTrajectoryBlock_hamiltonianFlow`,
  `Papers.arxiv_2508_11911.bijective_hamiltonianFlow`,
  `Papers.arxiv_2508_11911.isSymplecticMap_hamiltonianFlow`,
  `Papers.arxiv_2508_11911.measurePreserving_volume_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.measurePreserving_hamiltonianFlow`, and
  `Papers.arxiv_2508_11911.harmonicOscillatorHamiltonian`.
- **Implicit Störmer–Verlet method and exact symplecticity**:
  `Papers.arxiv_2508_11911.IsStormerVerletStep`,
  `Papers.arxiv_2508_11911.isSymplecticMapOn_of_isStormerVerletStep`,
  `Papers.arxiv_2508_11911.isSymplecticMap_of_isStormerVerletStep`,
  `Papers.arxiv_2508_11911.separableHamiltonian`,
  `Papers.arxiv_2508_11911.separableStormerVerletHalfP`,
  `Papers.arxiv_2508_11911.separableStormerVerletStep`,
  `Papers.arxiv_2508_11911.isStormerVerletStep_separableStormerVerletStep`,
  `Papers.arxiv_2508_11911.isSymplecticMap_separableStormerVerletStep`,
  `Papers.arxiv_2508_11911.bijective_separableStormerVerletStep`, and
  `Papers.arxiv_2508_11911.measurePreserving_separableStormerVerletStep`.
- **Nonlinear and linear symplectic embeddings and symplectic inverse**:
  `Papers.arxiv_2508_11911.isSymplecticMapOn_iff_forall_canonicalSymplecticForm_fderiv`,
  `Papers.arxiv_2508_11911.canonicalSymplecticForm_fderiv_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.injective_fderiv_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.mem_symplecticStiefelSet_euclidJacobian_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.rank_euclidJacobian_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.le_of_isSymplecticMap`,
  `Papers.arxiv_2508_11911.symplecticMatrixInverse`,
  `Papers.arxiv_2508_11911.isSymplecticMap_toEuclideanLin_iff_poissonMatrix`,
  `Papers.arxiv_2508_11911.symplecticMatrixInverse_eq_symplecticPseudoInv`,
  `Papers.arxiv_2508_11911.symplecticMatrixInverse_mul_self_of_mem`,
  `Papers.arxiv_2508_11911.symplecticMatrixInverse_mul_poissonMatrix_mul_transpose`, and
  `Papers.arxiv_2508_11911.toEuclideanLin_symplecticMatrixInverse_apply_of_mem`.

## Source correspondence

Section 2 (`\label{sec:governing}`, lines 180–213 and 263–296 of `ex_article.tex`):
- Lines 180–192: Hamilton's
  equations (`Papers.arxiv_2508_11911.isHamiltonianTrajectory_phasePair_iff`), energy
  conservation (`Papers.arxiv_2508_11911.IsHamiltonianTrajectory.apply_eq`,
  `TauCeti.SymplecticForm.hamiltonianFlow_conserves`), symplecticity
  (`Papers.arxiv_2508_11911.isSymplecticMap_hamiltonianFlow`), and Liouville volume
  conservation (`Papers.arxiv_2508_11911.measurePreserving_hamiltonianFlow`).
- Lines 193–213: implicit Störmer–Verlet symplecticity
  (`Papers.arxiv_2508_11911.isSymplecticMapOn_of_isStormerVerletStep`) and separable mechanical
  realization (`Papers.arxiv_2508_11911.isSymplecticMap_separableStormerVerletStep`).
- Lines 263–296: symplectic
  lifts (`Papers.arxiv_2508_11911.isSymplecticMapOn_iff_forall_canonicalSymplecticForm_fderiv`,
  `Papers.arxiv_2508_11911.isSymplecticMap_toEuclideanLin_iff_poissonMatrix`) and matrix
  symplectic inverse (`Papers.arxiv_2508_11911.symplecticMatrixInverse_mul_self_of_mem`,
  `Papers.arxiv_2508_11911.symplecticMatrixInverse_mul_poissonMatrix_mul_transpose`).

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Hamilton's equations and autonomous flow conservation laws -/

section HamiltonianDynamics

variable {n : ℕ}

/-- Block form of Hamilton's equations `q' = ∇_p H(q, p)`, `p' = -∇_q H(q, p)` for position and
momentum curves `q, p : ℝ → EuclideanSpace ℝ (Fin n)`. -/
def IsHamiltonianTrajectoryBlock (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, HasDerivAt q (gradient (fun p' ↦ H (phasePair (q t) p')) (p t)) t ∧
    HasDerivAt p (-gradient (fun q' ↦ H (phasePair q' (p t))) (q t)) t

/-- Compact phase-space form of Hamilton's equations `x' = J_{2n} ∇H(x)` for a curve
`x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def IsHamiltonianTrajectory (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  ∀ t, HasDerivAt x (Matrix.toEuclideanLin (poissonMatrix n) (gradient H (x t))) t

theorem isHamiltonianTrajectoryBlock_def (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsHamiltonianTrajectoryBlock H q p =
      (∀ t, HasDerivAt q (gradient (fun p' ↦ H (phasePair (q t) p')) (p t)) t ∧
        HasDerivAt p (-gradient (fun q' ↦ H (phasePair q' (p t))) (q t)) t) := by rfl

theorem isHamiltonianTrajectory_def (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsHamiltonianTrajectory H x =
      (∀ t, HasDerivAt x (Matrix.toEuclideanLin (poissonMatrix n) (gradient H (x t))) t) := by rfl

@[simp, grind =]
theorem isHamiltonianTrajectoryBlock_iff {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsHamiltonianTrajectoryBlock H q p ↔
      ∀ t, HasDerivAt q (gradient (fun p' ↦ H (phasePair (q t) p')) (p t)) t ∧
        HasDerivAt p (-gradient (fun q' ↦ H (phasePair q' (p t))) (q t)) t := Iff.rfl

@[simp, grind =]
theorem isHamiltonianTrajectory_iff {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    IsHamiltonianTrajectory H x ↔
      ∀ t, HasDerivAt x (Matrix.toEuclideanLin (poissonMatrix n) (gradient H (x t))) t := Iff.rfl

/-- At any point `z` where `H` is differentiable, the phase-space gradient `∇H(z)` splits into the
partial gradients `(∇_q H(q, p), ∇_p H(q, p))`. -/
theorem gradient_eq_phasePair {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hH : DifferentiableAt ℝ H z) :
    gradient H z =
      phasePair (gradient (fun q' ↦ H (phasePair q' (phaseP z))) (phaseQ z))
        (gradient (fun p' ↦ H (phasePair (phaseQ z) p')) (phaseP z)) := by
  have hQ_slice : HasFDerivAt (fun q' ↦ phasePair q' (phaseP z)) phaseInl (phaseQ z) := by
    have heq : (fun q' ↦ phasePair q' (phaseP z)) =
        fun q' ↦ phaseInl q' + phaseInr (phaseP z) := by
      ext q'; simp
    rw [heq]
    exact phaseInl.hasFDerivAt.add_const (phaseInr (phaseP z))
  have hP_slice : HasFDerivAt (fun p' ↦ phasePair (phaseQ z) p') phaseInr (phaseP z) := by
    have heq : (fun p' ↦ phasePair (phaseQ z) p') =
        fun p' ↦ phaseInl (phaseQ z) + phaseInr p' := by
      ext p'; simp
    rw [heq]
    simpa using (phaseInr.hasFDerivAt (x := phaseP z)).const_add (phaseInl (phaseQ z))
  have hHz : HasFDerivAt H (fderiv ℝ H z) (phasePair (phaseQ z) (phaseP z)) := by
    rw [phasePair_phaseQ_phaseP]; exact hH.hasFDerivAt
  have hfQ : HasFDerivAt (fun q' ↦ H (phasePair q' (phaseP z)))
      ((fderiv ℝ H z).comp phaseInl) (phaseQ z) :=
    hHz.comp (phaseQ z) hQ_slice
  have hfP : HasFDerivAt (fun p' ↦ H (phasePair (phaseQ z) p'))
      ((fderiv ℝ H z).comp phaseInr) (phaseP z) :=
    hHz.comp (f := fun p' ↦ phasePair (phaseQ z) p') (phaseP z) hP_slice
  have hgQ : gradient (fun q' ↦ H (phasePair q' (phaseP z))) (phaseQ z) =
      phaseQ (gradient H z) := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left, hfQ.fderiv, ContinuousLinearMap.comp_apply, phaseInl_apply,
      ← inner_gradient_left (f := H) (x := z), inner_eq_phaseQ_add_phaseP, phaseQ_phasePair,
      phaseP_phasePair, inner_zero_right, add_zero]
  have hgP : gradient (fun p' ↦ H (phasePair (phaseQ z) p')) (phaseP z) =
      phaseP (gradient H z) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfP.fderiv, ContinuousLinearMap.comp_apply, phaseInr_apply,
      ← inner_gradient_left (f := H) (x := z), inner_eq_phaseQ_add_phaseP, phaseQ_phasePair,
      phaseP_phasePair, inner_zero_right, zero_add]
  rw [hgQ, hgP, phasePair_phaseQ_phaseP]

theorem phaseQ_gradient_of_differentiableAt {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hH : DifferentiableAt ℝ H z) :
    phaseQ (gradient H z) = gradient (fun q' ↦ H (phasePair q' (phaseP z))) (phaseQ z) := by
  rw [gradient_eq_phasePair hH, phaseQ_phasePair]

theorem phaseP_gradient_of_differentiableAt {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hH : DifferentiableAt ℝ H z) :
    phaseP (gradient H z) = gradient (fun p' ↦ H (phasePair (phaseQ z) p')) (phaseP z) := by
  rw [gradient_eq_phasePair hH, phaseP_phasePair]

private lemma hasDerivAt_phasePair_iff {q p : ℝ → EuclideanSpace ℝ (Fin n)}
    {vQ vP : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt (fun s ↦ phasePair (q s) (p s)) (phasePair vQ vP) t ↔
      HasDerivAt q vQ t ∧ HasDerivAt p vP t := by
  constructor
  · intro h
    have hq_eq : (phaseQ ∘ fun s ↦ phasePair (q s) (p s)) = q := by ext s; simp
    have hp_eq : (phaseP ∘ fun s ↦ phasePair (q s) (p s)) = p := by ext s; simp
    refine ⟨?_, ?_⟩
    · rw [← hq_eq, ← phaseQ_phasePair vQ vP]
      exact phaseQ.hasFDerivAt.comp_hasDerivAt t h
    · rw [← hp_eq, ← phaseP_phasePair vQ vP]
      exact phaseP.hasFDerivAt.comp_hasDerivAt t h
  · rintro ⟨hq, hp⟩
    have heq : (fun s ↦ phasePair (q s) (p s)) = (phaseInl ∘ q) + (phaseInr ∘ p) := by
      ext s; simp
    have hv : phasePair vQ vP = phaseInl vQ + phaseInr vP := by simp
    rw [heq, hv]
    exact (phaseInl.hasFDerivAt.comp_hasDerivAt t hq).add
      (phaseInr.hasFDerivAt.comp_hasDerivAt t hp)

/-- Equivalence of the compact Hamiltonian equation `x' = J_{2n} ∇H(x)` for `x(t) = (q(t), p(t))`
and the block Hamilton equations `(q' = ∇_p H, p' = -∇_q H)` when `H` is differentiable. -/
theorem isHamiltonianTrajectory_phasePair_iff {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : Differentiable ℝ H) {q p : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsHamiltonianTrajectory H (fun t ↦ phasePair (q t) (p t)) ↔
      IsHamiltonianTrajectoryBlock H q p := by
  rw [isHamiltonianTrajectory_iff, isHamiltonianTrajectoryBlock_iff]
  refine forall_congr' fun t ↦ ?_
  rw [gradient_eq_phasePair (hH (phasePair (q t) (p t))), phaseQ_phasePair, phaseP_phasePair,
    toEuclideanLin_poissonMatrix_phasePair, hasDerivAt_phasePair_iff]

/-- Conservation of energy along any trajectory of `x' = J_{2n} ∇H(x)` for differentiable `H`. -/
theorem IsHamiltonianTrajectory.apply_eq {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hx : IsHamiltonianTrajectory H x)
    (hH : Differentiable ℝ H) (t t₀ : ℝ) :
    H (x t) = H (x t₀) := by
  refine (canonicalSymplecticForm n).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_univ (fun s _ ↦ ?_) (fun s _ ↦ hH (x s)) (mem_univ t₀) (mem_univ t)
  rw [hamiltonianVectorField_canonicalSymplecticForm]
  exact (hx s).hasDerivWithinAt

/-- Orbits of `(canonicalSymplecticForm n).hamiltonianFlow H hX` satisfy the compact Hamiltonian
differential equation `x' = J_{2n} ∇H(x)`. -/
theorem isHamiltonianTrajectory_hamiltonianFlow (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    {K : ℝ≥0} (hX : LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField H))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsHamiltonianTrajectory H
      (fun t ↦ (canonicalSymplecticForm n).hamiltonianFlow H hX t x) := by
  intro t
  have hd := (canonicalSymplecticForm n).hasDerivAt_hamiltonianFlow H hX x t
  rwa [hamiltonianVectorField_canonicalSymplecticForm] at hd

/-- Position and momentum projections of `(canonicalSymplecticForm n).hamiltonianFlow H hX` solve
the block Hamilton equations when `H` is differentiable. -/
theorem isHamiltonianTrajectoryBlock_hamiltonianFlow {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : Differentiable ℝ H) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField H))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsHamiltonianTrajectoryBlock H
      (fun t ↦ phaseQ ((canonicalSymplecticForm n).hamiltonianFlow H hX t x))
      (fun t ↦ phaseP ((canonicalSymplecticForm n).hamiltonianFlow H hX t x)) := by
  rw [← isHamiltonianTrajectory_phasePair_iff hH]
  simpa only [phasePair_phaseQ_phaseP] using isHamiltonianTrajectory_hamiltonianFlow H hX x

/-- Every time-`t` map of `(canonicalSymplecticForm n).hamiltonianFlow H hX` is bijective on phase
space, with inverse given by the time-`(-t)` map. -/
theorem bijective_hamiltonianFlow (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField H)) (t : ℝ) :
    Function.Bijective ((canonicalSymplecticForm n).hamiltonianFlow H hX t) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(canonicalSymplecticForm n).hamiltonianFlow H hX (-t),
      Flow.map_neg_apply_map _ t, Flow.map_apply_map_neg _ t⟩

/-- Every time-`t` map of the autonomous Hamiltonian flow of a `C²` Hamiltonian with globally
Lipschitz Hamiltonian vector field is a symplectomorphism (`IsSymplecticMap`). -/
theorem isSymplecticMap_hamiltonianFlow {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : ContDiff ℝ 2 H) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField H)) (t : ℝ) :
    IsSymplecticMap ((canonicalSymplecticForm n).hamiltonianFlow H hX t) := by
  have hd : Differentiable ℝ ((canonicalSymplecticForm n).hamiltonianFlow H hX t) :=
    ((canonicalSymplecticForm n).contDiff_hamiltonianFlow_apply H 0 hX (by simpa using hH)
      t).differentiable one_ne_zero
  rw [isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv hd]
  exact (canonicalSymplecticForm n).apply_fderiv_hamiltonianFlow H hX hH t

private lemma det_fderiv_eq_det_euclidJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    (fderiv ℝ Φ z).det = (euclidJacobian Φ z).det := by
  change LinearMap.det (fderiv ℝ Φ z).toLinearMap = _
  rw [← toEuclideanLin_euclidJacobian, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

/-- **Liouville's theorem for symplectomorphisms**: every bijective symplectic map on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` preserves Lebesgue phase-space volume `MeasureTheory.volume`. -/
theorem measurePreserving_volume_of_isSymplecticMap
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ : IsSymplecticMap Φ) (hbij : Function.Bijective Φ) :
    MeasurePreserving Φ volume volume := by
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable
  have hmeas : Measurable Φ := hdiff.continuous.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  have hpre : MeasurableSet (Φ ⁻¹' s) := hmeas hs
  have hdet : ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      ENNReal.ofReal |(fderiv ℝ Φ x).det| = 1 := fun x ↦ by
    rw [det_fderiv_eq_det_euclidJacobian, det_euclidJacobian_eq_one_of_isSymplecticMap hΦ x,
      abs_one, ENNReal.ofReal_one]
  calc (Measure.map Φ volume) s
      = volume (Φ ⁻¹' s) := Measure.map_apply hmeas hs
    _ = ∫⁻ _ in Φ ⁻¹' s, 1 ∂volume := by simp
    _ = ∫⁻ x in Φ ⁻¹' s, ENNReal.ofReal |(fderiv ℝ Φ x).det| ∂volume :=
          lintegral_congr fun x ↦ (hdet x).symm
    _ = volume (Φ '' (Φ ⁻¹' s)) :=
          lintegral_abs_det_fderiv_eq_addHaar_image volume hpre
            (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) hbij.injective.injOn
    _ = volume s := by rw [Set.image_preimage_eq s hbij.surjective]

/-- **Liouville's theorem for autonomous Hamiltonian flows**: every time-`t` map of the flow of a
`C²` Hamiltonian with globally Lipschitz Hamiltonian vector field preserves Lebesgue phase-space
volume `MeasureTheory.volume`. -/
theorem measurePreserving_hamiltonianFlow {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : ContDiff ℝ 2 H) {K : ℝ≥0}
    (hX : LipschitzWith K ((canonicalSymplecticForm n).hamiltonianVectorField H)) (t : ℝ) :
    MeasurePreserving ((canonicalSymplecticForm n).hamiltonianFlow H hX t) volume volume :=
  measurePreserving_volume_of_isSymplecticMap (isSymplecticMap_hamiltonianFlow hH hX t)
    (bijective_hamiltonianFlow H hX t)

/-- Canonical harmonic-oscillator Hamiltonian `H(q, p) = ‖(q, p)‖ ^ 2 / 2` providing an explicit
smooth globally Lipschitz autonomous Hamiltonian benchmark in every dimension `n`. -/
noncomputable def harmonicOscillatorHamiltonian (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ := ‖z‖ ^ 2 / 2

theorem harmonicOscillatorHamiltonian_def (n : ℕ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    harmonicOscillatorHamiltonian n z = ‖z‖ ^ 2 / 2 := by rfl

theorem harmonicOscillatorHamiltonian_phasePair (n : ℕ) (q p : EuclideanSpace ℝ (Fin n)) :
    harmonicOscillatorHamiltonian n (phasePair q p) = (‖q‖ ^ 2 + ‖p‖ ^ 2) / 2 := by
  rw [harmonicOscillatorHamiltonian_def, norm_sq_phasePair]

/-- `harmonicOscillatorHamiltonian n` is `C^∞` (and hence `C²`) on phase space. -/
theorem contDiff_harmonicOscillatorHamiltonian (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (harmonicOscillatorHamiltonian n) := by
  have heq : harmonicOscillatorHamiltonian n = fun z ↦ ⟪z, z⟫_ℝ / 2 := by
    ext z; rw [harmonicOscillatorHamiltonian_def, real_inner_self_eq_norm_sq]
  exact heq ▸ (contDiff_id.inner ℝ contDiff_id).div_const 2

@[simp, grind =] theorem gradient_harmonicOscillatorHamiltonian (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradient (harmonicOscillatorHamiltonian n) z = z := by
  have heq : harmonicOscillatorHamiltonian n = fun y ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; rw [harmonicOscillatorHamiltonian_def]; ring
  rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]

/-- The Hamiltonian vector field of `harmonicOscillatorHamiltonian n` is globally `1`-Lipschitz. -/
theorem lipschitzWith_hamiltonianVectorField_harmonicOscillatorHamiltonian (n : ℕ) :
    LipschitzWith 1
      ((canonicalSymplecticForm n).hamiltonianVectorField (harmonicOscillatorHamiltonian n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    hamiltonianVectorField_canonicalSymplecticForm,
    hamiltonianVectorField_canonicalSymplecticForm,
    gradient_harmonicOscillatorHamiltonian, gradient_harmonicOscillatorHamiltonian, ← map_sub,
    norm_toEuclideanLin_poissonMatrix]

end HamiltonianDynamics

/-! ### Implicit Störmer–Verlet method and exact symplecticity -/

section StormerVerlet

variable {n : ℕ}

/-- One step `(z₀, pHalf, z₁)` of the implicit Störmer–Verlet integrator with time step `Δt` for a
Hamiltonian `H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ`. -/
def IsStormerVerletStep (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (pHalf : EuclideanSpace ℝ (Fin n))
    (z₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  pHalf = phaseP z₀ - (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₀) ∧
    phaseQ z₁ = phaseQ z₀ + (Δt / 2) •
      (gradient (fun p ↦ H (phasePair (phaseQ z₀) p)) pHalf +
        gradient (fun p ↦ H (phasePair (phaseQ z₁) p)) pHalf) ∧
    phaseP z₁ = pHalf - (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₁)

theorem isStormerVerletStep_def (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (pHalf : EuclideanSpace ℝ (Fin n))
    (z₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsStormerVerletStep H Δt z₀ pHalf z₁ =
      (pHalf = phaseP z₀ - (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₀) ∧
        phaseQ z₁ = phaseQ z₀ + (Δt / 2) •
          (gradient (fun p ↦ H (phasePair (phaseQ z₀) p)) pHalf +
            gradient (fun p ↦ H (phasePair (phaseQ z₁) p)) pHalf) ∧
        phaseP z₁ = pHalf -
          (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₁)) := by rfl

@[simp, grind =] theorem isStormerVerletStep_iff {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {Δt : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} {pHalf : EuclideanSpace ℝ (Fin n)}
    {z₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    IsStormerVerletStep H Δt z₀ pHalf z₁ ↔
      pHalf = phaseP z₀ - (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₀) ∧
        phaseQ z₁ = phaseQ z₀ + (Δt / 2) •
          (gradient (fun p ↦ H (phasePair (phaseQ z₀) p)) pHalf +
            gradient (fun p ↦ H (phasePair (phaseQ z₁) p)) pHalf) ∧
        phaseP z₁ = pHalf -
          (Δt / 2) • gradient (fun q ↦ H (phasePair q pHalf)) (phaseQ z₁) := Iff.rfl

/-- Algebraic core for each half-step of Störmer–Verlet: if `L` is symmetric on phase space and
`A_u = L (dq_u, dpHalf_u)`, `A_v = L (dq_v, dpHalf_v)`, then shifting `p = pHalf + c • A_Q` and
`qMid = q + c • A_P` preserves the canonical symplectic pairing. -/
private lemma symplecticEuler_half_step_pairing
    {L : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hL : (L : EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n)).IsSymmetric)
    (c : ℝ) (dq_u dpHalf_u dq_v dpHalf_v : EuclideanSpace ℝ (Fin n)) :
    let A_u := L (phasePair dq_u dpHalf_u)
    let A_v := L (phasePair dq_v dpHalf_v)
    ⟪dq_u + c • phaseP A_u, dpHalf_v⟫_ℝ - ⟪dpHalf_u, dq_v + c • phaseP A_v⟫_ℝ =
      ⟪dq_u, dpHalf_v + c • phaseQ A_v⟫_ℝ - ⟪dpHalf_u + c • phaseQ A_u, dq_v⟫_ℝ := by
  intro A_u A_v
  have hsym : ⟪A_u, phasePair dq_v dpHalf_v⟫_ℝ = ⟪phasePair dq_u dpHalf_u, A_v⟫_ℝ :=
    hL (phasePair dq_u dpHalf_u) (phasePair dq_v dpHalf_v)
  rw [inner_eq_phaseQ_add_phaseP, phaseQ_phasePair, phaseP_phasePair,
    inner_eq_phaseQ_add_phaseP, phaseQ_phasePair, phaseP_phasePair] at hsym
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination c * hsym

/-- **Exact symplecticity of the implicit Störmer–Verlet method**: if `H` is `C²`, `U` is open, and
`Φ` and `pHalfMap` are differentiable on `U` and satisfy `IsStormerVerletStep H Δt z (pHalfMap z)
(Φ z)` at every `z ∈ U`, then `Φ` is a symplectic map on `U` (`IsSymplecticMapOn Φ U`). -/
theorem isSymplecticMapOn_of_isStormerVerletStep {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : ContDiff ℝ 2 H) {Δt : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hU : IsOpen U)
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ : DifferentiableOn ℝ Φ U)
    {pHalfMap : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n)}
    (hpHalf : DifferentiableOn ℝ pHalfMap U)
    (hstep : ∀ z ∈ U, IsStormerVerletStep H Δt z (pHalfMap z) (Φ z)) :
    IsSymplecticMapOn Φ U := by
  have hH_diff : Differentiable ℝ H := hH.differentiable (by decide)
  have hgrad_diff : Differentiable ℝ (gradient H) :=
    (hH.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [isSymplecticMapOn_iff]
  intro z hz
  have hnhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have hdΦ : DifferentiableAt ℝ Φ z := hΦ.differentiableAt hnhds
  have hdpHalf : DifferentiableAt ℝ pHalfMap z := hpHalf.differentiableAt hnhds
  refine ⟨hdΦ, ?_⟩
  refine (forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix.mp fun u v ↦ ?_)
  rw [toEuclideanLin_euclidJacobian_apply, toEuclideanLin_euclidJacobian_apply]
  set γ₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun w ↦ phasePair (phaseQ w) (pHalfMap w)
  set γ₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun w ↦ phasePair (phaseQ (Φ w)) (pHalfMap w)
  have hdγ₀ : HasFDerivAt γ₀ (phaseInl.comp phaseQ + phaseInr.comp (fderiv ℝ pHalfMap z)) z :=
    hasFDerivAt_phasePair phaseQ.hasFDerivAt hdpHalf.hasFDerivAt
  have hdQ₁ : HasFDerivAt (fun w ↦ phaseQ (Φ w)) (phaseQ.comp (fderiv ℝ Φ z)) z :=
    phaseQ.hasFDerivAt.comp z hdΦ.hasFDerivAt
  have hdP₁ : HasFDerivAt (fun w ↦ phaseP (Φ w)) (phaseP.comp (fderiv ℝ Φ z)) z :=
    phaseP.hasFDerivAt.comp z hdΦ.hasFDerivAt
  have hdγ₁ : HasFDerivAt γ₁
      (phaseInl.comp (phaseQ.comp (fderiv ℝ Φ z)) + phaseInr.comp (fderiv ℝ pHalfMap z)) z :=
    hasFDerivAt_phasePair hdQ₁ hdpHalf.hasFDerivAt
  set L₀ := fderiv ℝ (gradient H) (γ₀ z)
  set L₁ := fderiv ℝ (gradient H) (γ₁ z)
  have hsym₀ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall hH_diff)
      (hgrad_diff (γ₀ z)).hasFDerivAt
  have hsym₁ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall hH_diff)
      (hgrad_diff (γ₁ z)).hasFDerivAt
  have hdG₀ : HasFDerivAt (fun w ↦ gradient H (γ₀ w))
      (L₀.comp (phaseInl.comp phaseQ + phaseInr.comp (fderiv ℝ pHalfMap z))) z :=
    (hgrad_diff (γ₀ z)).hasFDerivAt.comp z hdγ₀
  have hdG₁ : HasFDerivAt (fun w ↦ gradient H (γ₁ w))
      (L₁.comp (phaseInl.comp (phaseQ.comp (fderiv ℝ Φ z)) +
        phaseInr.comp (fderiv ℝ pHalfMap z))) z :=
    (hgrad_diff (γ₁ z)).hasFDerivAt.comp z hdγ₁
  have hev₁ : pHalfMap =ᶠ[𝓝 z]
      fun w ↦ phaseP w - (Δt / 2) • phaseQ (gradient H (γ₀ w)) := by
    filter_upwards [hnhds] with w hw
    rw [phaseQ_gradient_of_differentiableAt (hH_diff (γ₀ w)), phaseQ_phasePair, phaseP_phasePair]
    exact (hstep w hw).1
  have hev₂ : (fun w ↦ phaseQ (Φ w)) =ᶠ[𝓝 z]
      fun w ↦ phaseQ w + (Δt / 2) •
        (phaseP (gradient H (γ₀ w)) + phaseP (gradient H (γ₁ w))) := by
    filter_upwards [hnhds] with w hw
    rw [phaseP_gradient_of_differentiableAt (hH_diff (γ₀ w)),
      phaseP_gradient_of_differentiableAt (hH_diff (γ₁ w)),
      phaseQ_phasePair, phaseP_phasePair, phaseQ_phasePair, phaseP_phasePair]
    exact (hstep w hw).2.1
  have hev₃ : (fun w ↦ phaseP (Φ w)) =ᶠ[𝓝 z]
      fun w ↦ pHalfMap w - (Δt / 2) • phaseQ (gradient H (γ₁ w)) := by
    filter_upwards [hnhds] with w hw
    rw [phaseQ_gradient_of_differentiableAt (hH_diff (γ₁ w)), phaseQ_phasePair, phaseP_phasePair]
    exact (hstep w hw).2.2
  have hlin₁ := hdpHalf.hasFDerivAt.unique
    ((phaseP.hasFDerivAt.fun_sub
      ((phaseQ.hasFDerivAt.comp z hdG₀).fun_const_smul (Δt / 2))).congr_of_eventuallyEq hev₁)
  have hlin₂ := hdQ₁.unique
    ((phaseQ.hasFDerivAt.fun_add
      (((phaseP.hasFDerivAt.comp z hdG₀).fun_add (phaseP.hasFDerivAt.comp z hdG₁)).fun_const_smul
        (Δt / 2))).congr_of_eventuallyEq hev₂)
  have hlin₃ := hdP₁.unique
    ((hdpHalf.hasFDerivAt.fun_sub
      ((phaseQ.hasFDerivAt.comp z hdG₁).fun_const_smul (Δt / 2))).congr_of_eventuallyEq hev₃)
  have hp₀ : ∀ w, phaseP w = fderiv ℝ pHalfMap z w +
      (Δt / 2) • phaseQ (L₀ (phasePair (phaseQ w) (fderiv ℝ pHalfMap z w))) := fun w ↦ by
    have hw := DFunLike.congr_fun hlin₁ w
    simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.comp_apply, FunLike.coe_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, phaseInl_apply, phaseInr_apply, phasePair_add,
      add_zero, zero_add] at hw
    exact sub_eq_iff_eq_add.mp hw.symm
  have hq₁ : ∀ w, phaseQ (fderiv ℝ Φ z w) =
      (phaseQ w + (Δt / 2) • phaseP (L₀ (phasePair (phaseQ w) (fderiv ℝ pHalfMap z w)))) +
        (Δt / 2) • phaseP (L₁ (phasePair (phaseQ (fderiv ℝ Φ z w)) (fderiv ℝ pHalfMap z w))) :=
      fun w ↦ by
    have hw := DFunLike.congr_fun hlin₂ w
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.add_apply,
      Pi.smul_apply, phaseInl_apply, phaseInr_apply, phasePair_add, add_zero, zero_add] at hw
    exact hw.trans (by rw [smul_add, add_assoc])
  have hp₁ : ∀ w, phaseP (fderiv ℝ Φ z w) = fderiv ℝ pHalfMap z w +
      (-(Δt / 2)) • phaseQ (L₁ (phasePair (phaseQ (fderiv ℝ Φ z w)) (fderiv ℝ pHalfMap z w))) :=
      fun w ↦ by
    have hw := DFunLike.congr_fun hlin₃ w
    simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.comp_apply, FunLike.coe_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, phaseInl_apply, phaseInr_apply, phasePair_add,
      add_zero, zero_add] at hw
    exact hw.trans (by rw [neg_smul, sub_eq_add_neg])
  have hhalf₁ := symplecticEuler_half_step_pairing hsym₀ (Δt / 2)
    (phaseQ u) (fderiv ℝ pHalfMap z u) (phaseQ v) (fderiv ℝ pHalfMap z v)
  have hhalf₂ := symplecticEuler_half_step_pairing hsym₁ (-(Δt / 2))
    (phaseQ (fderiv ℝ Φ z u)) (fderiv ℝ pHalfMap z u)
    (phaseQ (fderiv ℝ Φ z v)) (fderiv ℝ pHalfMap z v)
  set qMid_u := phaseQ u + (Δt / 2) • phaseP (L₀ (phasePair (phaseQ u) (fderiv ℝ pHalfMap z u)))
  set qMid_v := phaseQ v + (Δt / 2) • phaseP (L₀ (phasePair (phaseQ v) (fderiv ℝ pHalfMap z v)))
  have hmid_u : phaseQ (fderiv ℝ Φ z u) +
      (-(Δt / 2)) • phaseP (L₁ (phasePair (phaseQ (fderiv ℝ Φ z u)) (fderiv ℝ pHalfMap z u))) =
      qMid_u := by
    rw [neg_smul, ← sub_eq_add_neg]; exact sub_eq_of_eq_add (hq₁ u)
  have hmid_v : phaseQ (fderiv ℝ Φ z v) +
      (-(Δt / 2)) • phaseP (L₁ (phasePair (phaseQ (fderiv ℝ Φ z v)) (fderiv ℝ pHalfMap z v))) =
      qMid_v := by
    rw [neg_smul, ← sub_eq_add_neg]; exact sub_eq_of_eq_add (hq₁ v)
  calc canonicalSymplecticForm n (fderiv ℝ Φ z u) (fderiv ℝ Φ z v)
      = ⟪phaseQ (fderiv ℝ Φ z u),
            fderiv ℝ pHalfMap z v + (-(Δt / 2)) •
              phaseQ (L₁ (phasePair (phaseQ (fderiv ℝ Φ z v)) (fderiv ℝ pHalfMap z v)))⟫_ℝ -
          ⟪fderiv ℝ pHalfMap z u + (-(Δt / 2)) •
              phaseQ (L₁ (phasePair (phaseQ (fderiv ℝ Φ z u)) (fderiv ℝ pHalfMap z u))),
            phaseQ (fderiv ℝ Φ z v)⟫_ℝ := by
        rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP, hp₁ u, hp₁ v]
    _ = ⟪qMid_u, fderiv ℝ pHalfMap z v⟫_ℝ - ⟪fderiv ℝ pHalfMap z u, qMid_v⟫_ℝ := by
        rw [← hmid_u, ← hmid_v]; exact hhalf₂.symm
    _ = ⟪phaseQ u, phaseP v⟫_ℝ - ⟪phaseP u, phaseQ v⟫_ℝ := by
        rw [hp₀ u, hp₀ v]; exact hhalf₁
    _ = canonicalSymplecticForm n u v :=
        (canonicalSymplecticForm_eq_inner_phaseQ_phaseP u v).symm

/-- Global version of `isSymplecticMapOn_of_isStormerVerletStep` on the full phase space. -/
theorem isSymplecticMap_of_isStormerVerletStep {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hH : ContDiff ℝ 2 H) {Δt : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ : Differentiable ℝ Φ)
    {pHalfMap : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n)}
    (hpHalf : Differentiable ℝ pHalfMap)
    (hstep : ∀ z, IsStormerVerletStep H Δt z (pHalfMap z) (Φ z)) :
    IsSymplecticMap Φ :=
  isSymplecticMapOn_univ_iff.mp
    (isSymplecticMapOn_of_isStormerVerletStep hH isOpen_univ hΦ.differentiableOn
      hpHalf.differentiableOn fun z _ ↦ hstep z)

/-- Separable mechanical Hamiltonian `H(q, p) = ‖p‖ ^ 2 / 2 + W(q)` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def separableHamiltonian (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ‖phaseP z‖ ^ 2 / 2 + W (phaseQ z)

/-- Explicit half-step momentum `p_{n+1/2} = p_n - (Δt / 2) ∇W(q_n)` of Störmer–Verlet for
`separableHamiltonian W`. -/
noncomputable def separableStormerVerletHalfP (W : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  phaseP z₀ - (Δt / 2) • gradient W (phaseQ z₀)

/-- Explicit full Störmer–Verlet map `(q_n, p_n) ↦ (q_{n+1}, p_{n+1})` for
`separableHamiltonian W`. -/
noncomputable def separableStormerVerletStep (W : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  let pHalf := separableStormerVerletHalfP W Δt z₀
  let q₁ := phaseQ z₀ + Δt • pHalf
  phasePair q₁ (pHalf - (Δt / 2) • gradient W q₁)

theorem separableHamiltonian_def (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    separableHamiltonian W z = ‖phaseP z‖ ^ 2 / 2 + W (phaseQ z) := by rfl

theorem separableStormerVerletHalfP_def (W : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    separableStormerVerletHalfP W Δt z₀ = phaseP z₀ - (Δt / 2) • gradient W (phaseQ z₀) := by rfl

theorem separableStormerVerletStep_def (W : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    separableStormerVerletStep W Δt z₀ =
      phasePair (phaseQ z₀ + Δt • separableStormerVerletHalfP W Δt z₀)
        (separableStormerVerletHalfP W Δt z₀ -
          (Δt / 2) • gradient W (phaseQ z₀ + Δt • separableStormerVerletHalfP W Δt z₀)) := by rfl

@[simp, grind =] theorem separableHamiltonian_phasePair (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    separableHamiltonian W (phasePair q p) = ‖p‖ ^ 2 / 2 + W q := by
  rw [separableHamiltonian_def, phaseQ_phasePair, phaseP_phasePair]

@[simp, grind =] theorem phaseQ_separableStormerVerletStep (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δt : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ (separableStormerVerletStep W Δt z₀) =
      phaseQ z₀ + Δt • separableStormerVerletHalfP W Δt z₀ := phaseQ_phasePair _ _

@[simp, grind =] theorem phaseP_separableStormerVerletStep (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δt : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP (separableStormerVerletStep W Δt z₀) =
      separableStormerVerletHalfP W Δt z₀ -
        (Δt / 2) • gradient W (phaseQ z₀ + Δt • separableStormerVerletHalfP W Δt z₀) :=
  phaseP_phasePair _ _

/-- `separableHamiltonian W` is `C^m` whenever `W` is `C^m`. -/
theorem contDiff_separableHamiltonian {m : WithTop ℕ∞} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiff ℝ m W) : ContDiff ℝ m (separableHamiltonian W) := by
  have heq : separableHamiltonian W = fun z ↦ ⟪phaseP z, phaseP z⟫_ℝ / 2 + W (phaseQ z) := by
    ext z; rw [separableHamiltonian_def, real_inner_self_eq_norm_sq]
  exact heq ▸ ((phaseP.contDiff.inner ℝ phaseP.contDiff).div_const 2).add (hW.comp phaseQ.contDiff)

/-- Explicit Störmer–Verlet steps for `separableHamiltonian W` satisfy `IsStormerVerletStep`
globally for every potential `W`, time step `Δt`, and initial state `z₀`. -/
theorem isStormerVerletStep_separableStormerVerletStep (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δt : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsStormerVerletStep (separableHamiltonian W) Δt z₀
      (separableStormerVerletHalfP W Δt z₀) (separableStormerVerletStep W Δt z₀) := by
  have hgradQ : ∀ p q : EuclideanSpace ℝ (Fin n),
      gradient (fun q' ↦ separableHamiltonian W (phasePair q' p)) q = gradient W q := fun p q ↦ by
    have heq : (fun q' ↦ separableHamiltonian W (phasePair q' p)) =
        fun q' ↦ W q' + ‖p‖ ^ 2 / 2 := by ext q'; rw [separableHamiltonian_phasePair, add_comm]
    rw [heq, _root_.gradient, _root_.gradient, fderiv_add_const]
  have hgradP : ∀ q p : EuclideanSpace ℝ (Fin n),
      gradient (fun p' ↦ separableHamiltonian W (phasePair q p')) p = p := fun q p ↦ by
    have heq : (fun p' ↦ separableHamiltonian W (phasePair q p')) =
        fun p' ↦ (1 : ℝ) / 2 * ‖p'‖ ^ 2 + W q := by
      ext p'; rw [separableHamiltonian_phasePair]; ring
    rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  rw [isStormerVerletStep_iff, hgradQ, hgradP, hgradP, hgradQ,
    phaseQ_separableStormerVerletStep, phaseP_separableStormerVerletStep]
  refine ⟨rfl, ?_, rfl⟩
  rw [← two_smul ℝ, smul_smul]; ring_nf

/-- Time-reversibility of `separableStormerVerletStep`: stepping backward by `-Δt` is the exact
inverse of stepping forward by `Δt`. -/
@[simp, grind =] theorem separableStormerVerletStep_neg_apply (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δt : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    separableStormerVerletStep W (-Δt) (separableStormerVerletStep W Δt z₀) = z₀ := by
  set pHalf := separableStormerVerletHalfP W Δt z₀
  set q₁ := phaseQ z₀ + Δt • pHalf
  have hpHalf_back : separableStormerVerletHalfP W (-Δt) (separableStormerVerletStep W Δt z₀) =
      pHalf := by
    rw [separableStormerVerletHalfP_def, phaseQ_separableStormerVerletStep,
      phaseP_separableStormerVerletStep]
    change (pHalf - (Δt / 2) • gradient W q₁) - (-Δt / 2) • gradient W q₁ = pHalf
    rw [neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hq_back : q₁ + (-Δt) • pHalf = phaseQ z₀ := by
    change (phaseQ z₀ + Δt • pHalf) + (-Δt) • pHalf = phaseQ z₀
    rw [neg_smul, add_neg_cancel_right]
  rw [separableStormerVerletStep_def, hpHalf_back, phaseQ_separableStormerVerletStep, hq_back]
  have hp_back : pHalf - (-Δt / 2) • gradient W (phaseQ z₀) = phaseP z₀ := by
    change (phaseP z₀ - (Δt / 2) • gradient W (phaseQ z₀)) -
      (-Δt / 2) • gradient W (phaseQ z₀) = phaseP z₀
    rw [neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  rw [hp_back, phasePair_phaseQ_phaseP]

/-- `separableStormerVerletStep W Δt` is a bijection on phase space for every potential `W` and
step size `Δt`. -/
theorem bijective_separableStormerVerletStep (W : EuclideanSpace ℝ (Fin n) → ℝ) (Δt : ℝ) :
    Function.Bijective (separableStormerVerletStep W Δt) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨separableStormerVerletStep W (-Δt), separableStormerVerletStep_neg_apply W Δt,
      fun z ↦ by simpa using separableStormerVerletStep_neg_apply W (-Δt) z⟩

/-- For any `C²` potential `W`, the explicit Störmer–Verlet step `separableStormerVerletStep W Δt`
is globally symplectic (`IsSymplecticMap`). -/
theorem isSymplecticMap_separableStormerVerletStep {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiff ℝ 2 W) (Δt : ℝ) : IsSymplecticMap (separableStormerVerletStep W Δt) := by
  have hgrad : ContDiff ℝ 1 (gradient W) := hW.gradient_right (m := 1) le_rfl
  have hpHalf_smooth : ContDiff ℝ 1 (separableStormerVerletHalfP W Δt) :=
    phaseP.contDiff.sub ((hgrad.comp phaseQ.contDiff).const_smul (Δt / 2))
  have hq₁_smooth : ContDiff ℝ 1
      (fun z₀ ↦ phaseQ z₀ + Δt • separableStormerVerletHalfP W Δt z₀) :=
    phaseQ.contDiff.add (hpHalf_smooth.const_smul Δt)
  have hΦ_smooth : ContDiff ℝ 1 (separableStormerVerletStep W Δt) :=
    contDiff_phasePair hq₁_smooth (hpHalf_smooth.sub ((hgrad.comp hq₁_smooth).const_smul (Δt / 2)))
  exact isSymplecticMap_of_isStormerVerletStep (contDiff_separableHamiltonian hW)
    (hΦ_smooth.differentiable one_ne_zero) (hpHalf_smooth.differentiable one_ne_zero)
    (isStormerVerletStep_separableStormerVerletStep W Δt)

/-- For any `C²` potential `W`, `separableStormerVerletStep W Δt` preserves Lebesgue phase-space
volume `MeasureTheory.volume`. -/
theorem measurePreserving_separableStormerVerletStep {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiff ℝ 2 W) (Δt : ℝ) :
    MeasurePreserving (separableStormerVerletStep W Δt) volume volume :=
  measurePreserving_volume_of_isSymplecticMap (isSymplecticMap_separableStormerVerletStep hW Δt)
    (bijective_separableStormerVerletStep W Δt)

end StormerVerlet

/-! ### Nonlinear and linear symplectic embeddings and symplectic inverse -/

section SymplecticEmbeddings

variable {k n : ℕ}

/-- Local pullback characterization of `IsSymplecticMapOn`: a map `g` differentiable on `U` is
symplectic on `U` if and only if `g^* Ω = ω` holds on tangent vectors at every `z ∈ U`. -/
theorem isSymplecticMapOn_iff_forall_canonicalSymplecticForm_fderiv
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} (hg : ∀ z ∈ U, DifferentiableAt ℝ g z) :
    IsSymplecticMapOn g U ↔ ∀ z ∈ U, ∀ z₁ z₂,
      canonicalSymplecticForm n (fderiv ℝ g z z₁) (fderiv ℝ g z z₂) =
        canonicalSymplecticForm k z₁ z₂ := by
  rw [isSymplecticMapOn_iff]
  refine ⟨fun h z hz z₁ z₂ ↦ ?_, fun h z hz ↦ ⟨hg z hz, ?_⟩⟩
  · rw [← toEuclideanLin_euclidJacobian_apply, ← toEuclideanLin_euclidJacobian_apply]
    exact forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix.mpr (h z hz).2 z₁ z₂
  · refine forall_canonicalSymplecticForm_toEuclideanLin_iff_poissonMatrix.mp fun z₁ z₂ ↦ ?_
    rw [toEuclideanLin_euclidJacobian_apply, toEuclideanLin_euclidJacobian_apply]
    exact h z hz z₁ z₂

/-- Every symplectic embedding `g` pulls back `canonicalSymplecticForm n` to
`canonicalSymplecticForm k` on tangent vectors (`g^* Ω = ω`). -/
theorem canonicalSymplecticForm_fderiv_of_isSymplecticMap
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hg : IsSymplecticMap g) (z z₁ z₂ : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    canonicalSymplecticForm n (fderiv ℝ g z z₁) (fderiv ℝ g z z₂) =
      canonicalSymplecticForm k z₁ z₂ :=
  (isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv hg.differentiable).mp hg z z₁ z₂

/-- Every symplectic embedding `g` has an injective Fréchet derivative `fderiv ℝ g z` at every
latent point `z` (it is a smooth immersion when smooth). -/
theorem injective_fderiv_of_isSymplecticMap
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hg : IsSymplecticMap g) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    Function.Injective (fderiv ℝ g z) :=
  injective_fderiv_of_isSymplecticMapAt (isSymplecticMap_iff.mp hg z).2

/-- At every point `z`, the Euclidean Jacobian `euclidJacobian g z` of a symplectic embedding `g`
belongs to the symplectic Stiefel manifold `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem mem_symplecticStiefelSet_euclidJacobian_of_isSymplecticMap
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hg : IsSymplecticMap g) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    euclidJacobian g z ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ :=
  mem_symplecticStiefelSet_iff_poissonMatrix.mpr (isSymplecticMap_iff.mp hg z).2

/-- At every point `z`, the Euclidean Jacobian of a symplectic embedding `g` has full rank
`2 * k`. -/
theorem rank_euclidJacobian_of_isSymplecticMap
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hg : IsSymplecticMap g) (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (euclidJacobian g z).rank = 2 * k :=
  rank_eq_two_mul_of_mem_symplecticStiefelSet
    (mem_symplecticStiefelSet_euclidJacobian_of_isSymplecticMap hg z)

/-- Existence of any symplectic map from `EuclideanSpace ℝ (Fin k ⊕ Fin k)` to
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` forces `k ≤ n`. -/
theorem le_of_isSymplecticMap
    {g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hg : IsSymplecticMap g) : k ≤ n :=
  le_of_mem_symplecticStiefelSet
    (mem_symplecticStiefelSet_euclidJacobian_of_isSymplecticMap hg 0)

/-- Characterization of linear symplectic lifts `g(z) = A z` directly in terms of the Poisson
matrix equation `Aᵀ J_{2n} A = J_{2k}`. -/
theorem isSymplecticMap_toEuclideanLin_iff_poissonMatrix
    {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ} :
    IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin A z) ↔
      Aᵀ * poissonMatrix n * A = poissonMatrix k :=
  isSymplecticMap_toEuclideanLin_iff.trans mem_symplecticStiefelSet_iff_poissonMatrix

/-- The **symplectic inverse** `A⁺ = J_{2k}ᵀ Aᵀ J_{2n}` of a rectangular matrix
`A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ`. -/
def symplecticMatrixInverse (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) ℝ := (poissonMatrix k)ᵀ * Aᵀ * poissonMatrix n

theorem symplecticMatrixInverse_def (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    symplecticMatrixInverse A = (poissonMatrix k)ᵀ * Aᵀ * poissonMatrix n := by rfl

/-- Sign-invariant agreement of `symplecticMatrixInverse A` (`J_{2k}ᵀ Aᵀ J_{2n}`) with
`Matrix.symplecticPseudoInv A`. -/
theorem symplecticMatrixInverse_eq_symplecticPseudoInv
    (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    symplecticMatrixInverse A = A.symplecticPseudoInv := by
  rw [symplecticMatrixInverse_def, poissonMatrix_def, poissonMatrix_def,
    Matrix.transpose_neg_J_mul_transpose_mul_neg_J]

/-- Explicit negated formula `A⁺ = -(J_{2k} Aᵀ J_{2n})`. -/
theorem symplecticMatrixInverse_eq_neg (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    symplecticMatrixInverse A = -(poissonMatrix k * Aᵀ * poissonMatrix n) := by
  rw [symplecticMatrixInverse_def, poissonMatrix_transpose, Matrix.neg_mul, Matrix.neg_mul]

/-- For every `A ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`, the symplectic inverse is an
exact left inverse: `A⁺ A = I_{2k}`. -/
theorem symplecticMatrixInverse_mul_self_of_mem {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hA : A ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    symplecticMatrixInverse A * A = 1 :=
  symplecticMatrixInverse_eq_symplecticPseudoInv A ▸ Matrix.symplecticPseudoInv_mul_self_of_mem hA

/-- Left-inverse identity `A⁺ A = I_{2k}` directly from `Aᵀ J_{2n} A = J_{2k}`. -/
theorem symplecticMatrixInverse_mul_self_of_poissonMatrix
    {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hA : Aᵀ * poissonMatrix n * A = poissonMatrix k) : symplecticMatrixInverse A * A = 1 :=
  symplecticMatrixInverse_mul_self_of_mem (mem_symplecticStiefelSet_iff_poissonMatrix.mpr hA)

/-- Symplectic co-preservation `A⁺ J_{2n} (A⁺)ᵀ = J_{2k}` for every
`A ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem symplecticMatrixInverse_mul_poissonMatrix_mul_transpose
    {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hA : A ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ) :
    symplecticMatrixInverse A * poissonMatrix n * (symplecticMatrixInverse A)ᵀ =
      poissonMatrix k := by
  rw [symplecticMatrixInverse_eq_symplecticPseudoInv, poissonMatrix_def, poissonMatrix_def]
  exact Matrix.symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem hA

/-- For a square symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ`,
`symplecticMatrixInverse S` coincides with the matrix inverse `S⁻¹`. -/
theorem symplecticMatrixInverse_eq_inv_of_mem_symplecticGroup
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticMatrixInverse S = S⁻¹ :=
  symplecticMatrixInverse_eq_symplecticPseudoInv S ▸
    Matrix.symplecticPseudoInv_eq_inv_of_mem_symplecticGroup hS

/-- For a square symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ`,
`symplecticMatrixInverse S` is also a right inverse: `S * S⁺ = I_{2n}`. -/
theorem mul_symplecticMatrixInverse_of_mem_symplecticGroup
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    S * symplecticMatrixInverse S = 1 :=
  symplecticMatrixInverse_eq_symplecticPseudoInv S ▸
    Matrix.mul_symplecticPseudoInv_of_mem_symplecticGroup hS

/-- On Euclidean phase spaces, `Matrix.toEuclideanLin (symplecticMatrixInverse A)` is a left
inverse of the linear symplectic lift `Matrix.toEuclideanLin A`. -/
theorem toEuclideanLin_symplecticMatrixInverse_apply_of_mem
    {A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ}
    (hA : A ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    Matrix.toEuclideanLin (symplecticMatrixInverse A) (Matrix.toEuclideanLin A z) = z := by
  change (Matrix.toEuclideanLin (symplecticMatrixInverse A) ∘ₗ Matrix.toEuclideanLin A) z = z
  rw [← Matrix.toLpLin_mul, symplecticMatrixInverse_mul_self_of_mem hA, Matrix.toLpLin_one]; rfl

end SymplecticEmbeddings

end Papers.arxiv_2508_11911

end
