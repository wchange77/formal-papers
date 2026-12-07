module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Foundational Definitions and Local Hessian Geometry for Weak-AICN

Foundational definitions, operator functional-calculus identities, and local Hessian norm
infrastructure for Affine-Invariant Cubic Newton with weak learners (weak-AICN) over a general
real Hilbert space `E`, without finite-dimensionality assumptions.

## Main declarations

* `Papers.«arxiv-2610.33516».sqrtOp` and `Papers.«arxiv-2610.33516».invSqrtOp`: positive
  square root `CFC.sqrt H` and inverse square root `H ^ (-(1 / 2 : ℝ))` of a bounded operator,
  together with self-adjointness, composition, invertibility (`H_comp_inverse`,
  `inverse_comp_H`), and Loewner inverse monotonicity
  (`Papers.«arxiv-2610.33516».loewner_inv_quadratic_le`).
* `Papers.«arxiv-2610.33516».hessianInner`, `Papers.«arxiv-2610.33516».hessianNorm`, and
  `Papers.«arxiv-2610.33516».hessianDualNorm`: Hessian-induced inner product, primal norm, and
  dual norm, identified with `‖sqrtOp H u‖` and `‖invSqrtOp H v‖`.
* `Papers.«arxiv-2610.33516».quadraticModel`, `Papers.«arxiv-2610.33516».cubicModel`, and
  `Papers.«arxiv-2610.33516».exactNewtonStep`: local quadratic and cubic Taylor models and the
  exact Newton step `-Ring.inverse H g`.
* `Papers.«arxiv-2610.33516».IsScalable`, `Papers.«arxiv-2610.33516».directionalImprovement`,
  `Papers.«arxiv-2610.33516».maxDirectionalImprovement`, `Papers.«arxiv-2610.33516».cosineAngle`,
  and `Papers.«arxiv-2610.33516».weakCosineAngle`: scalable weak-learner families, directional
  improvement, and Hessian-induced cosine alignment metrics.
* `Papers.«arxiv-2610.33516».weakAICNAlpha`: the explicit weak-AICN damping stepsize
  `2 / (1 + √(1 + 2 * cEst * δ))`.
* `Papers.«arxiv-2610.33516».affOpNorm` and
  `Papers.«arxiv-2610.33516».IsSemiStronglySelfConcordant`: the affine-invariant operator norm
  (shown equal to the `sSup` quotient over `u ≠ 0`) and semi-strong self-concordance.
* `Papers.«arxiv-2610.33516».IsWeakAICNStep`, `Papers.«arxiv-2610.33516».IsWeakAICNSeq`, and
  `Papers.«arxiv-2610.33516».HasHessianDominance`: weak-AICN iterates and Hessian dominance.

## Source correspondence

Read against `references.tex` (`arXiv:2610.33516v1`):

* Section 2 (`Q_k`, `f^N`, `\label{ass:scalableWeakLearnerFamily}`): `quadraticModel`,
  `exactNewtonStep`, `IsScalable`.
* Section 2.2 (`\label{def:hessianNorm}`, `\label{def:CosineAngle}`): `hessianInner`,
  `hessianNorm`, `hessianDualNorm`, `cosineAngle`, `directionalImprovement`,
  `maxDirectionalImprovement`, `weakCosineAngle`.
* Section 3 (`\label{def:weakAICN}`, stepsize `\alpha_k`): `cubicModel`, `weakAICNAlpha`,
  `IsWeakAICNStep`, `IsWeakAICNSeq`.
* Section 3.1 (`\label{def:semi-strong-self-concordance}`): `affOpNorm`, `affOpNorm_eq_sSup`,
  `IsSemiStronglySelfConcordant`.
* Section 3.3 (`\label{defHessianDominatedLoss}`): `HasHessianDominance`.
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Gradient NNReal

noncomputable section

namespace Papers.arxiv_2610_33516

section CFCOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left composition of a strictly positive operator `H` with its inverse is the identity. -/
theorem H_comp_inverse {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    H ∘L Ring.inverse H = 1 := by
  rw [← ContinuousLinearMap.mul_def]; exact Ring.mul_inverse_cancel H hH.isUnit

/-- Right composition of `Ring.inverse H` with `H` is the identity. -/
theorem inverse_comp_H {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    Ring.inverse H ∘L H = 1 := by
  rw [← ContinuousLinearMap.mul_def]; exact Ring.inverse_mul_cancel H hH.isUnit

/-- Pointwise identity `H (Ring.inverse H v) = v` for strictly positive `H`. -/
theorem H_inverse_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    H (Ring.inverse H v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (H_comp_inverse hH) v

/-- Pointwise identity `Ring.inverse H (H v) = v` for strictly positive `H`. -/
theorem inverse_H_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    Ring.inverse H (H v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (inverse_comp_H hH) v

/-- A strictly positive operator `H` is injective. -/
theorem H_injective {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) : Function.Injective H :=
  fun _ _ h ↦ by
    have h1 := congrArg (fun x ↦ Ring.inverse H x) h
    simpa only [inverse_H_apply hH] using h1

/-- For a nonnegative operator `H`, the quadratic form `⟪H v, v⟫_ℝ` is nonnegative. -/
theorem inner_H_nonneg_of_nonneg {H : E →L[ℝ] E} (hH : 0 ≤ H) (v : E) : 0 ≤ ⟪H v, v⟫_ℝ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hH).inner_nonneg_left v

/-- For a strictly positive operator `H`, the quadratic form `⟪H v, v⟫_ℝ` is nonnegative. -/
theorem inner_H_nonneg {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) : 0 ≤ ⟪H v, v⟫_ℝ :=
  inner_H_nonneg_of_nonneg hH.nonneg v

section Complete

variable [CompleteSpace E]

/-- Positive operator square root `H^{1/2}` via the real continuous functional calculus. -/
def sqrtOp (H : E →L[ℝ] E) : E →L[ℝ] E := CFC.sqrt H

/-- Unfolding lemma for `sqrtOp`. -/
theorem sqrtOp_def (H : E →L[ℝ] E) : sqrtOp H = CFC.sqrt H := rfl

/-- Inverse operator square root `H^{-1/2}` via the real continuous functional calculus. -/
def invSqrtOp (H : E →L[ℝ] E) : E →L[ℝ] E := H ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `invSqrtOp`. -/
theorem invSqrtOp_def (H : E →L[ℝ] E) : invSqrtOp H = H ^ (-(1 / 2 : ℝ)) := rfl

/-- Evaluating `sqrtOp H` at `0` gives `0`. -/
@[simp]
theorem sqrtOp_apply_zero (H : E →L[ℝ] E) : sqrtOp H 0 = 0 := map_zero _

/-- Evaluating `invSqrtOp H` at `0` gives `0`. -/
@[simp]
theorem invSqrtOp_apply_zero (H : E →L[ℝ] E) : invSqrtOp H 0 = 0 := map_zero _

private theorem inner_apply_left_of_isSelfAdjoint {H : E →L[ℝ] E} (hH : IsSelfAdjoint H)
    (u v : E) : ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := hH.isSymmetric u v

/-- Every strictly positive bounded operator on a real Hilbert space is self-adjoint. -/
theorem isSelfAdjoint_of_isStrictlyPositive {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    IsSelfAdjoint H := hH.isSelfAdjoint

/-- The operator square root `sqrtOp H` is always self-adjoint. -/
theorem isSelfAdjoint_sqrtOp (H : E →L[ℝ] E) : IsSelfAdjoint (sqrtOp H) := by
  rw [sqrtOp_def]; exact (CFC.sqrt_nonneg H).isSelfAdjoint

/-- The inverse operator square root `invSqrtOp H` is always self-adjoint. -/
theorem isSelfAdjoint_invSqrtOp (H : E →L[ℝ] E) : IsSelfAdjoint (invSqrtOp H) := by
  rw [invSqrtOp_def]; exact (CFC.rpow_nonneg (a := H) (y := -(1 / 2 : ℝ))).isSelfAdjoint

/-- A self-adjoint operator with a uniform positive quadratic-form lower bound is strictly
positive. -/
theorem isStrictlyPositive_of_coercive {H : E →L[ℝ] E} (hSA : IsSelfAdjoint H) {μ : ℝ}
    (hμ : 0 < μ) (hcoer : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) : IsStrictlyPositive H := by
  have hpos : 0 ≤ H := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    exact ⟨hSA, fun v ↦ (mul_nonneg hμ.le (sq_nonneg ‖v‖)).trans (hcoer v)⟩
  exact (ContinuousLinearMap.isUnit_of_coercive H hμ hcoer).isStrictlyPositive hpos

/-- For a nonnegative operator `H`, `sqrtOp H ∘L sqrtOp H = H`. -/
theorem sqrtOp_comp_sqrtOp_of_nonneg {H : E →L[ℝ] E} (hH : 0 ≤ H) :
    sqrtOp H ∘L sqrtOp H = H := by
  rw [sqrtOp_def, ← ContinuousLinearMap.mul_def]; exact CFC.sqrt_mul_sqrt_self H hH

/-- For a strictly positive operator `H`, `sqrtOp H ∘L sqrtOp H = H`. -/
theorem sqrtOp_comp_sqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    sqrtOp H ∘L sqrtOp H = H := sqrtOp_comp_sqrtOp_of_nonneg hH.nonneg

/-- For a strictly positive operator `H`, `invSqrtOp H ∘L sqrtOp H = 1`. -/
theorem invSqrtOp_comp_sqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    invSqrtOp H ∘L sqrtOp H = 1 := by
  rw [invSqrtOp_def, sqrtOp_def, CFC.sqrt_eq_rpow, ← ContinuousLinearMap.mul_def]
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hH

/-- For a strictly positive operator `H`, `sqrtOp H ∘L invSqrtOp H = 1`. -/
theorem sqrtOp_comp_invSqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    sqrtOp H ∘L invSqrtOp H = 1 := by
  rw [invSqrtOp_def, sqrtOp_def, CFC.sqrt_eq_rpow, ← ContinuousLinearMap.mul_def]
  exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hH

/-- Squaring `invSqrtOp H` yields `Ring.inverse H` when `H` is strictly positive. -/
theorem invSqrtOp_comp_invSqrtOp_eq_inverse {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    invSqrtOp H ∘L invSqrtOp H = Ring.inverse H := by
  rw [invSqrtOp_def, ← ContinuousLinearMap.mul_def, ← CFC.rpow_add hH.isUnit]
  have hexp : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = (-1 : ℝ) := by norm_num
  rw [hexp, ← CFC.inverse_eq_rpow_neg_one hH]

/-- The inverse of a strictly positive operator is strictly positive. -/
theorem isStrictlyPositive_inverse {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    IsStrictlyPositive (Ring.inverse H) := hH.ringInverse

/-- The square root of a strictly positive operator is strictly positive. -/
theorem isStrictlyPositive_sqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    IsStrictlyPositive (sqrtOp H) := by rw [sqrtOp_def]; exact hH.sqrt

/-- The inverse square root of a strictly positive operator is strictly positive. -/
theorem isStrictlyPositive_invSqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    IsStrictlyPositive (invSqrtOp H) := by
  rw [invSqrtOp_def]; exact IsStrictlyPositive.rpow H (-(1 / 2 : ℝ)) hH

/-- The square root of a strictly positive operator is a unit. -/
theorem isUnit_sqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) : IsUnit (sqrtOp H) :=
  (isStrictlyPositive_sqrtOp hH).isUnit

/-- The inverse square root of a strictly positive operator is a unit. -/
theorem isUnit_invSqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) : IsUnit (invSqrtOp H) :=
  (isStrictlyPositive_invSqrtOp hH).isUnit

/-- Composition `H ∘L invSqrtOp H` simplifies to `sqrtOp H`. -/
theorem H_comp_invSqrtOp {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    H ∘L invSqrtOp H = sqrtOp H := by
  calc
    H ∘L invSqrtOp H = (sqrtOp H ∘L sqrtOp H) ∘L invSqrtOp H := by rw [sqrtOp_comp_sqrtOp hH]
    _ = sqrtOp H ∘L (sqrtOp H ∘L invSqrtOp H) := rfl
    _ = sqrtOp H ∘L (1 : E →L[ℝ] E) := by rw [sqrtOp_comp_invSqrtOp hH]
    _ = sqrtOp H := by ext v; simp

/-- Composition `invSqrtOp H ∘L H` simplifies to `sqrtOp H`. -/
theorem invSqrtOp_comp_H {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    invSqrtOp H ∘L H = sqrtOp H := by
  calc
    invSqrtOp H ∘L H = invSqrtOp H ∘L (sqrtOp H ∘L sqrtOp H) := by rw [sqrtOp_comp_sqrtOp hH]
    _ = (invSqrtOp H ∘L sqrtOp H) ∘L sqrtOp H := rfl
    _ = (1 : E →L[ℝ] E) ∘L sqrtOp H := by rw [invSqrtOp_comp_sqrtOp hH]
    _ = sqrtOp H := by ext v; simp

/-- Pointwise identity `sqrtOp H (sqrtOp H v) = H v`. -/
theorem sqrtOp_sqrtOp_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    sqrtOp H (sqrtOp H v) = H v := DFunLike.congr_fun (sqrtOp_comp_sqrtOp hH) v

/-- Pointwise identity `invSqrtOp H (sqrtOp H v) = v`. -/
theorem invSqrtOp_sqrtOp_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    invSqrtOp H (sqrtOp H v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (invSqrtOp_comp_sqrtOp hH) v

/-- Pointwise identity `sqrtOp H (invSqrtOp H v) = v`. -/
theorem sqrtOp_invSqrtOp_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    sqrtOp H (invSqrtOp H v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
    DFunLike.congr_fun (sqrtOp_comp_invSqrtOp hH) v

/-- Pointwise identity `invSqrtOp H (invSqrtOp H v) = Ring.inverse H v`. -/
theorem invSqrtOp_invSqrtOp_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    invSqrtOp H (invSqrtOp H v) = Ring.inverse H v :=
  DFunLike.congr_fun (invSqrtOp_comp_invSqrtOp_eq_inverse hH) v

/-- Pointwise identity `H (invSqrtOp H v) = sqrtOp H v`. -/
theorem H_invSqrtOp_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    H (invSqrtOp H v) = sqrtOp H v := DFunLike.congr_fun (H_comp_invSqrtOp hH) v

/-- Pointwise identity `invSqrtOp H (H v) = sqrtOp H v`. -/
theorem invSqrtOp_H_apply {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (v : E) :
    invSqrtOp H (H v) = sqrtOp H v := DFunLike.congr_fun (invSqrtOp_comp_H hH) v

/-- `sqrtOp H` is injective when `H` is strictly positive. -/
theorem sqrtOp_injective {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    Function.Injective (sqrtOp H) := fun _ _ h ↦ by
  have h1 := congrArg (fun x ↦ invSqrtOp H x) h
  simpa only [invSqrtOp_sqrtOp_apply hH] using h1

/-- `invSqrtOp H` is injective when `H` is strictly positive. -/
theorem invSqrtOp_injective {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) :
    Function.Injective (invSqrtOp H) := fun _ _ h ↦ by
  have h1 := congrArg (fun x ↦ sqrtOp H x) h
  simpa only [sqrtOp_invSqrtOp_apply hH] using h1

/-- For a strictly positive operator `H`, `⟪H v, v⟫_ℝ > 0` whenever `v ≠ 0`. -/
theorem inner_H_pos {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) {v : E} (hv : v ≠ 0) :
    0 < ⟪H v, v⟫_ℝ := by
  have hsq : ⟪H v, v⟫_ℝ = ‖sqrtOp H v‖ ^ 2 := by
    rw [sqrtOp_def, ← ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hH.nonneg v v,
      real_inner_self_eq_norm_sq]
  rw [hsq]
  have hne : sqrtOp H v ≠ 0 := fun hzero ↦
    hv (sqrtOp_injective hH (by simpa only [map_zero] using hzero))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Loewner order between self-adjoint operators equals pointwise comparison of quadratic forms. -/
theorem le_iff_forall_inner_le {A B : E →L[ℝ] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ v, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  have hSA : IsSelfAdjoint (B - A) := hB.sub hA
  simp only [hSA, true_and, sub_apply, inner_sub_left, sub_nonneg]

/-- Operator-inverse antitonicity on quadratic forms for strictly positive operators on an
arbitrary real Hilbert space. -/
theorem loewner_inv_quadratic_le {A B : E →L[ℝ] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) (hAB : ∀ v, ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ) :
    ∀ u, ⟪Ring.inverse B u, u⟫_ℝ ≤ ⟪Ring.inverse A u, u⟫_ℝ := by
  intro u
  let w : E := Ring.inverse B u
  have hBw : B w = u := H_inverse_apply hB u
  have hX_nonneg : 0 ≤ ⟪w, u⟫_ℝ := by
    simpa only [w, hBw] using inner_H_nonneg (isStrictlyPositive_inverse hB) u
  have hYX : ⟪A w, w⟫_ℝ ≤ ⟪w, u⟫_ℝ := calc
    ⟪A w, w⟫_ℝ ≤ ⟪B w, w⟫_ℝ := hAB w
    _ = ⟪w, B w⟫_ℝ := inner_apply_left_of_isSelfAdjoint hB.isSelfAdjoint w w
    _ = ⟪w, u⟫_ℝ := by rw [hBw]
  have hinner_eq : ⟪w, u⟫_ℝ = ⟪sqrtOp A w, invSqrtOp A u⟫_ℝ := calc
    ⟪w, u⟫_ℝ = ⟪w, sqrtOp A (invSqrtOp A u)⟫_ℝ := by rw [sqrtOp_invSqrtOp_apply hA u]
    _ = ⟪sqrtOp A w, invSqrtOp A u⟫_ℝ :=
      (inner_apply_left_of_isSelfAdjoint (isSelfAdjoint_sqrtOp A) w (invSqrtOp A u)).symm
  have hY_eq : ⟪A w, w⟫_ℝ = ‖sqrtOp A w‖ ^ 2 := by
    rw [sqrtOp_def, ← ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hA.nonneg w w,
      real_inner_self_eq_norm_sq]
  have hZ_eq : ⟪Ring.inverse A u, u⟫_ℝ = ‖invSqrtOp A u‖ ^ 2 := by
    rw [← invSqrtOp_invSqrtOp_apply hA u,
      inner_apply_left_of_isSelfAdjoint (isSelfAdjoint_invSqrtOp A) (invSqrtOp A u) u,
      real_inner_self_eq_norm_sq]
  have hZ_nonneg : 0 ≤ ⟪Ring.inverse A u, u⟫_ℝ := by rw [hZ_eq]; exact sq_nonneg _
  have hcs : ⟪w, u⟫_ℝ ≤ ‖sqrtOp A w‖ * ‖invSqrtOp A u‖ := by
    rw [hinner_eq]; exact real_inner_le_norm _ _
  have hsq : ⟪w, u⟫_ℝ ^ 2 ≤ ⟪A w, w⟫_ℝ * ⟪Ring.inverse A u, u⟫_ℝ := by
    rw [hY_eq, hZ_eq, ← mul_pow]; exact pow_le_pow_left₀ hX_nonneg hcs 2
  rcases eq_or_lt_of_le hX_nonneg with hX0 | hXpos
  · rw [show ⟪Ring.inverse B u, u⟫_ℝ = ⟪w, u⟫_ℝ from rfl, ← hX0]; exact hZ_nonneg
  · have hmul : ⟪w, u⟫_ℝ ^ 2 ≤ ⟪w, u⟫_ℝ * ⟪Ring.inverse A u, u⟫_ℝ :=
      hsq.trans (mul_le_mul_of_nonneg_right hYX hZ_nonneg)
    rw [sq] at hmul
    exact le_of_mul_le_mul_left hmul hXpos

/-- Operator-inverse antitonicity in the Loewner order for strictly positive operators. -/
theorem ringInverse_le_of_le {A B : E →L[ℝ] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) (hAB : A ≤ B) : Ring.inverse B ≤ Ring.inverse A := by
  rw [le_iff_forall_inner_le (isStrictlyPositive_inverse hB).isSelfAdjoint
    (isStrictlyPositive_inverse hA).isSelfAdjoint]
  exact loewner_inv_quadratic_le hA hB
    ((le_iff_forall_inner_le hA.isSelfAdjoint hB.isSelfAdjoint).mp hAB)

end Complete

end CFCOperators

section HessianNorms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessian-induced inner product `⟪u, H v⟫_ℝ`. -/
def hessianInner (H : E →L[ℝ] E) (u v : E) : ℝ := ⟪u, H v⟫_ℝ

/-- Unfolding lemma for `hessianInner`. -/
theorem hessianInner_def (H : E →L[ℝ] E) (u v : E) : hessianInner H u v = ⟪u, H v⟫_ℝ := rfl

/-- Left zero simplification for `hessianInner`. -/
@[simp]
theorem hessianInner_zero_left (H : E →L[ℝ] E) (v : E) : hessianInner H 0 v = 0 := by
  simp [hessianInner_def]

/-- Right zero simplification for `hessianInner`. -/
@[simp]
theorem hessianInner_zero_right (H : E →L[ℝ] E) (u : E) : hessianInner H u 0 = 0 := by
  simp [hessianInner_def]

/-- Left negation simplification for `hessianInner`. -/
@[simp]
theorem hessianInner_neg_left (H : E →L[ℝ] E) (u v : E) :
    hessianInner H (-u) v = -hessianInner H u v := by simp [hessianInner_def]

/-- Right negation simplification for `hessianInner`. -/
@[simp]
theorem hessianInner_neg_right (H : E →L[ℝ] E) (u v : E) :
    hessianInner H u (-v) = -hessianInner H u v := by simp [hessianInner_def]

/-- Left scalar multiplication for `hessianInner`. -/
@[simp]
theorem hessianInner_smul_left (H : E →L[ℝ] E) (t : ℝ) (u v : E) :
    hessianInner H (t • u) v = t * hessianInner H u v := by
  simp [hessianInner_def, real_inner_smul_left]

/-- Right scalar multiplication for `hessianInner`. -/
@[simp]
theorem hessianInner_smul_right (H : E →L[ℝ] E) (t : ℝ) (u v : E) :
    hessianInner H u (t • v) = t * hessianInner H u v := by
  simp [hessianInner_def, real_inner_smul_right]

/-- Left additivity of `hessianInner`. -/
theorem hessianInner_add_left (H : E →L[ℝ] E) (u₁ u₂ v : E) :
    hessianInner H (u₁ + u₂) v = hessianInner H u₁ v + hessianInner H u₂ v := by
  simp [hessianInner_def, inner_add_left]

/-- Right additivity of `hessianInner`. -/
theorem hessianInner_add_right (H : E →L[ℝ] E) (u v₁ v₂ : E) :
    hessianInner H u (v₁ + v₂) = hessianInner H u v₁ + hessianInner H u v₂ := by
  simp [hessianInner_def, inner_add_right]

/-- Left subtraction for `hessianInner`. -/
theorem hessianInner_sub_left (H : E →L[ℝ] E) (u₁ u₂ v : E) :
    hessianInner H (u₁ - u₂) v = hessianInner H u₁ v - hessianInner H u₂ v := by
  simp [hessianInner_def, inner_sub_left]

/-- Right subtraction for `hessianInner`. -/
theorem hessianInner_sub_right (H : E →L[ℝ] E) (u v₁ v₂ : E) :
    hessianInner H u (v₁ - v₂) = hessianInner H u v₁ - hessianInner H u v₂ := by
  simp [hessianInner_def, inner_sub_right]

/-- Symmetry of `hessianInner` for self-adjoint operators. -/
theorem hessianInner_symm_of_isSelfAdjoint [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsSelfAdjoint H) (u v : E) :
    hessianInner H u v = hessianInner H v u := by
  rw [hessianInner_def, hessianInner_def, ← inner_apply_left_of_isSelfAdjoint hH u v,
    real_inner_comm]

/-- Symmetry of `hessianInner` for strictly positive operators. -/
theorem hessianInner_symm [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : hessianInner H u v = hessianInner H v u :=
  hessianInner_symm_of_isSelfAdjoint hH.isSelfAdjoint u v

/-- Nonnegativity of the Hessian quadratic form for nonnegative operators. -/
theorem hessianInner_self_nonneg_of_nonneg {H : E →L[ℝ] E} (hH : 0 ≤ H) (u : E) :
    0 ≤ hessianInner H u u := by
  rw [hessianInner_def, real_inner_comm]; exact inner_H_nonneg_of_nonneg hH u

/-- Nonnegativity of the Hessian quadratic form for strictly positive operators. -/
theorem hessianInner_self_nonneg {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (u : E) :
    0 ≤ hessianInner H u u := hessianInner_self_nonneg_of_nonneg hH.nonneg u

/-- Strict positivity of the Hessian quadratic form on nonzero vectors. -/
theorem hessianInner_self_pos [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {u : E} (hu : u ≠ 0) : 0 < hessianInner H u u := by
  rw [hessianInner_def, real_inner_comm]; exact inner_H_pos hH hu

/-- Identification of `hessianInner` with the inner product under `sqrtOp H`. -/
theorem hessianInner_eq_inner_sqrtOp_of_nonneg [CompleteSpace E] {H : E →L[ℝ] E} (hH : 0 ≤ H)
    (u v : E) : hessianInner H u v = ⟪sqrtOp H u, sqrtOp H v⟫_ℝ := by
  rw [hessianInner_def, real_inner_comm, sqrtOp_def,
    ← ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hH v u, real_inner_comm]

/-- Identification of `hessianInner` with the inner product under `sqrtOp H`. -/
theorem hessianInner_eq_inner_sqrtOp [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (u v : E) :
    hessianInner H u v = ⟪sqrtOp H u, sqrtOp H v⟫_ℝ :=
  hessianInner_eq_inner_sqrtOp_of_nonneg hH.nonneg u v

/-- The Hessian-induced norm `‖u‖_H = √(⟪u, H u⟫_ℝ)`. -/
def hessianNorm (H : E →L[ℝ] E) (u : E) : ℝ := Real.sqrt (hessianInner H u u)

/-- Unfolding lemma for `hessianNorm`. -/
theorem hessianNorm_def (H : E →L[ℝ] E) (u : E) :
    hessianNorm H u = Real.sqrt (hessianInner H u u) := rfl

/-- The dual Hessian-induced norm `‖v‖_H^* = √(⟪v, H⁻¹ v⟫_ℝ)`. -/
def hessianDualNorm (H : E →L[ℝ] E) (v : E) : ℝ :=
  Real.sqrt (hessianInner (Ring.inverse H) v v)

/-- Unfolding lemma for `hessianDualNorm`. -/
theorem hessianDualNorm_def (H : E →L[ℝ] E) (v : E) :
    hessianDualNorm H v = Real.sqrt (hessianInner (Ring.inverse H) v v) := rfl

/-- Nonnegativity of `hessianNorm`. -/
@[simp]
theorem hessianNorm_nonneg (H : E →L[ℝ] E) (u : E) : 0 ≤ hessianNorm H u := Real.sqrt_nonneg _

/-- Nonnegativity of `hessianDualNorm`. -/
@[simp]
theorem hessianDualNorm_nonneg (H : E →L[ℝ] E) (v : E) : 0 ≤ hessianDualNorm H v :=
  Real.sqrt_nonneg _

/-- `hessianNorm` vanishes at `0`. -/
@[simp]
theorem hessianNorm_zero (H : E →L[ℝ] E) : hessianNorm H 0 = 0 := by simp [hessianNorm_def]

/-- `hessianDualNorm` vanishes at `0`. -/
@[simp]
theorem hessianDualNorm_zero (H : E →L[ℝ] E) : hessianDualNorm H 0 = 0 := by
  simp [hessianDualNorm_def]

/-- Sign invariance of `hessianNorm`. -/
@[simp]
theorem hessianNorm_neg (H : E →L[ℝ] E) (u : E) : hessianNorm H (-u) = hessianNorm H u := by
  simp [hessianNorm_def]

/-- Sign invariance of `hessianDualNorm`. -/
@[simp]
theorem hessianDualNorm_neg (H : E →L[ℝ] E) (v : E) :
    hessianDualNorm H (-v) = hessianDualNorm H v := by simp [hessianDualNorm_def]

/-- Positive homogeneity of `hessianNorm`. -/
@[simp]
theorem hessianNorm_smul (H : E →L[ℝ] E) (t : ℝ) (u : E) :
    hessianNorm H (t • u) = |t| * hessianNorm H u := by
  rw [hessianNorm_def, hessianInner_smul_left, hessianInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, ← hessianNorm_def]

/-- Positive homogeneity of `hessianDualNorm`. -/
@[simp]
theorem hessianDualNorm_smul (H : E →L[ℝ] E) (t : ℝ) (v : E) :
    hessianDualNorm H (t • v) = |t| * hessianDualNorm H v := by
  rw [hessianDualNorm_def, hessianInner_smul_left, hessianInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, ← hessianDualNorm_def]

/-- Squared Hessian norm equals the Hessian quadratic form when `0 ≤ H`. -/
theorem hessianNorm_sq_of_nonneg {H : E →L[ℝ] E} (hH : 0 ≤ H) (u : E) :
    hessianNorm H u ^ 2 = hessianInner H u u :=
  Real.sq_sqrt (hessianInner_self_nonneg_of_nonneg hH u)

/-- Squared Hessian norm equals the Hessian quadratic form when `H` is strictly positive. -/
theorem hessianNorm_sq {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (u : E) :
    hessianNorm H u ^ 2 = hessianInner H u u := hessianNorm_sq_of_nonneg hH.nonneg u

/-- Squared dual Hessian norm equals `⟪v, Ring.inverse H v⟫_ℝ` when `H` is strictly positive. -/
theorem hessianDualNorm_sq [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (v : E) : hessianDualNorm H v ^ 2 = hessianInner (Ring.inverse H) v v :=
  Real.sq_sqrt (hessianInner_self_nonneg (isStrictlyPositive_inverse hH) v)

/-- Identification `hessianNorm H u = ‖sqrtOp H u‖` for nonnegative `H`. -/
theorem hessianNorm_eq_norm_sqrtOp_of_nonneg [CompleteSpace E] {H : E →L[ℝ] E} (hH : 0 ≤ H)
    (u : E) : hessianNorm H u = ‖sqrtOp H u‖ := by
  rw [hessianNorm_def, hessianInner_eq_inner_sqrtOp_of_nonneg hH u u,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Identification `hessianNorm H u = ‖sqrtOp H u‖` for strictly positive `H`. -/
theorem hessianNorm_eq_norm_sqrtOp [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (u : E) : hessianNorm H u = ‖sqrtOp H u‖ :=
  hessianNorm_eq_norm_sqrtOp_of_nonneg hH.nonneg u

/-- Identification `hessianDualNorm H v = ‖invSqrtOp H v‖` for strictly positive `H`. -/
theorem hessianDualNorm_eq_norm_invSqrtOp [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (v : E) : hessianDualNorm H v = ‖invSqrtOp H v‖ := by
  rw [hessianDualNorm_def, hessianInner_def, ← invSqrtOp_invSqrtOp_apply hH v,
    ← inner_apply_left_of_isSelfAdjoint (isSelfAdjoint_invSqrtOp H) v (invSqrtOp H v),
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `hessianNorm` when `0 ≤ H`. -/
theorem hessianNorm_add_le_of_nonneg [CompleteSpace E] {H : E →L[ℝ] E} (hH : 0 ≤ H)
    (u v : E) : hessianNorm H (u + v) ≤ hessianNorm H u + hessianNorm H v := by
  simpa only [hessianNorm_eq_norm_sqrtOp_of_nonneg hH, map_add] using
    norm_add_le (sqrtOp H u) (sqrtOp H v)

/-- Triangle inequality for `hessianNorm` when `H` is strictly positive. -/
theorem hessianNorm_add_le [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : hessianNorm H (u + v) ≤ hessianNorm H u + hessianNorm H v :=
  hessianNorm_add_le_of_nonneg hH.nonneg u v

/-- Triangle inequality for `hessianDualNorm` when `H` is strictly positive. -/
theorem hessianDualNorm_add_le [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : hessianDualNorm H (u + v) ≤ hessianDualNorm H u + hessianDualNorm H v := by
  simpa only [hessianDualNorm_eq_norm_invSqrtOp hH, map_add] using
    norm_add_le (invSqrtOp H u) (invSqrtOp H v)

/-- Reverse triangle inequality for `hessianNorm` when `H` is strictly positive. -/
theorem abs_hessianNorm_sub_hessianNorm_le [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (u v : E) :
    |hessianNorm H u - hessianNorm H v| ≤ hessianNorm H (u - v) := by
  simpa only [hessianNorm_eq_norm_sqrtOp hH, map_sub] using
    abs_norm_sub_norm_le (sqrtOp H u) (sqrtOp H v)

/-- Definiteness of `hessianNorm` for strictly positive `H`. -/
theorem hessianNorm_eq_zero_iff [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u : E) : hessianNorm H u = 0 ↔ u = 0 := by
  rw [hessianNorm_eq_norm_sqrtOp hH, norm_eq_zero]
  exact ⟨fun h ↦ sqrtOp_injective hH (by simpa only [map_zero] using h), fun h ↦ by simp [h]⟩

/-- Strict positivity of `hessianNorm` on nonzero vectors. -/
theorem hessianNorm_pos [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {u : E} (hu : u ≠ 0) : 0 < hessianNorm H u :=
  lt_of_le_of_ne (hessianNorm_nonneg H u) (Ne.symm ((hessianNorm_eq_zero_iff hH u).not.mpr hu))

/-- Definiteness of `hessianDualNorm` for strictly positive `H`. -/
theorem hessianDualNorm_eq_zero_iff [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (v : E) : hessianDualNorm H v = 0 ↔ v = 0 := by
  rw [hessianDualNorm_eq_norm_invSqrtOp hH, norm_eq_zero]
  exact ⟨fun h ↦ invSqrtOp_injective hH (by simpa only [map_zero] using h), fun h ↦ by simp [h]⟩

/-- Strict positivity of `hessianDualNorm` on nonzero vectors. -/
theorem hessianDualNorm_pos [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {v : E} (hv : v ≠ 0) : 0 < hessianDualNorm H v :=
  lt_of_le_of_ne (hessianDualNorm_nonneg H v)
    (Ne.symm ((hessianDualNorm_eq_zero_iff hH v).not.mpr hv))

/-- Generalized Cauchy–Schwarz inequality pairing the dual and primal Hessian norms. -/
theorem abs_inner_le_hessianDualNorm_mul_hessianNorm [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (u v : E) :
    |⟪u, v⟫_ℝ| ≤ hessianDualNorm H u * hessianNorm H v := by
  have hinner : ⟪u, v⟫_ℝ = ⟪invSqrtOp H u, sqrtOp H v⟫_ℝ := by
    calc
      ⟪u, v⟫_ℝ = ⟪sqrtOp H (invSqrtOp H u), v⟫_ℝ := by rw [sqrtOp_invSqrtOp_apply hH u]
      _ = ⟪invSqrtOp H u, sqrtOp H v⟫_ℝ :=
        inner_apply_left_of_isSelfAdjoint (isSelfAdjoint_sqrtOp H) (invSqrtOp H u) v
  rw [hinner, hessianDualNorm_eq_norm_invSqrtOp hH u, hessianNorm_eq_norm_sqrtOp hH v]
  exact abs_real_inner_le_norm _ _

/-- Upper bound `⟪u, v⟫_ℝ ≤ hessianDualNorm H u * hessianNorm H v`. -/
theorem inner_le_hessianDualNorm_mul_hessianNorm [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (u v : E) :
    ⟪u, v⟫_ℝ ≤ hessianDualNorm H u * hessianNorm H v :=
  (le_abs_self _).trans (abs_inner_le_hessianDualNorm_mul_hessianNorm hH u v)

/-- Cauchy–Schwarz inequality for `hessianInner` when `0 ≤ H`. -/
theorem abs_hessianInner_le_of_nonneg [CompleteSpace E] {H : E →L[ℝ] E} (hH : 0 ≤ H)
    (u v : E) : |hessianInner H u v| ≤ hessianNorm H u * hessianNorm H v := by
  rw [hessianInner_eq_inner_sqrtOp_of_nonneg hH u v,
    hessianNorm_eq_norm_sqrtOp_of_nonneg hH u, hessianNorm_eq_norm_sqrtOp_of_nonneg hH v]
  exact abs_real_inner_le_norm _ _

/-- Cauchy–Schwarz inequality for `hessianInner` when `H` is strictly positive. -/
theorem abs_hessianInner_le [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : |hessianInner H u v| ≤ hessianNorm H u * hessianNorm H v :=
  abs_hessianInner_le_of_nonneg hH.nonneg u v

/-- Duality identity `‖H u‖_H^* = ‖u‖_H` for strictly positive `H`. -/
theorem hessianDualNorm_apply_H [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u : E) : hessianDualNorm H (H u) = hessianNorm H u := by
  rw [hessianDualNorm_eq_norm_invSqrtOp hH (H u), invSqrtOp_H_apply hH u,
    hessianNorm_eq_norm_sqrtOp hH u]

/-- Duality identity `‖H⁻¹ v‖_H = ‖v‖_H^*` for strictly positive `H`. -/
theorem hessianNorm_apply_inverse [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (v : E) :
    hessianNorm H (Ring.inverse H v) = hessianDualNorm H v := by
  rw [← H_inverse_apply hH v, hessianDualNorm_apply_H hH (Ring.inverse H v),
    H_inverse_apply hH v]

end HessianNorms

section ModelsAndNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local second-order quadratic Taylor model `Q(f) = ⟪f, g⟫ + ½ ⟪f, H f⟫`. -/
def quadraticModel (H : E →L[ℝ] E) (g f : E) : ℝ :=
  ⟪f, g⟫_ℝ + (1 / 2 : ℝ) * hessianInner H f f

/-- Unfolding lemma for `quadraticModel`. -/
theorem quadraticModel_def (H : E →L[ℝ] E) (g f : E) :
    quadraticModel H g f = ⟪f, g⟫_ℝ + (1 / 2 : ℝ) * hessianInner H f f := rfl

/-- Evaluation of `quadraticModel` at `0`. -/
@[simp]
theorem quadraticModel_zero (H : E →L[ℝ] E) (g : E) : quadraticModel H g 0 = 0 := by
  simp [quadraticModel_def]

/-- Scaling formula for `quadraticModel` along a ray `t • f`. -/
theorem quadraticModel_smul (H : E →L[ℝ] E) (g : E) (t : ℝ) (f : E) :
    quadraticModel H g (t • f) = t * ⟪f, g⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * hessianInner H f f := by
  simp only [quadraticModel_def, real_inner_smul_left, hessianInner_smul_left,
    hessianInner_smul_right]
  ring

/-- Evaluation of `quadraticModel` at `-f`. -/
theorem quadraticModel_neg (H : E →L[ℝ] E) (g f : E) :
    quadraticModel H g (-f) = -⟪f, g⟫_ℝ + (1 / 2 : ℝ) * hessianInner H f f := by
  simp [quadraticModel_def]

/-- Local cubic-regularized Taylor model `M(f) = Q(f) + (C_est / 6) ‖f‖_H^3`. -/
def cubicModel (H : E →L[ℝ] E) (g : E) (cEst : ℝ) (f : E) : ℝ :=
  quadraticModel H g f + (cEst / 6) * hessianNorm H f ^ 3

/-- Unfolding lemma for `cubicModel`. -/
theorem cubicModel_def (H : E →L[ℝ] E) (g : E) (cEst : ℝ) (f : E) :
    cubicModel H g cEst f = quadraticModel H g f + (cEst / 6) * hessianNorm H f ^ 3 := rfl

/-- Evaluation of `cubicModel` at `0`. -/
@[simp]
theorem cubicModel_zero (H : E →L[ℝ] E) (g : E) (cEst : ℝ) : cubicModel H g cEst 0 = 0 := by
  simp [cubicModel_def]

/-- Scaling formula for `cubicModel` along a nonnegative ray parameter `t ≥ 0`. -/
theorem cubicModel_smul_of_nonneg (H : E →L[ℝ] E) (g : E) (cEst : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : E) :
    cubicModel H g cEst (t • f) =
      t * ⟪f, g⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * hessianInner H f f +
        (cEst / 6) * t ^ 3 * hessianNorm H f ^ 3 := by
  rw [cubicModel_def, quadraticModel_smul, hessianNorm_smul, abs_of_nonneg ht, mul_pow]; ring

/-- Subhomogeneity inequality `M(η • f) ≤ η * M(f)` for `η ∈ [0, 1]` and `cEst ≥ 0`. -/
theorem cubicModel_smul_le_mul {H : E →L[ℝ] E} (hH : 0 ≤ H) (g : E) {cEst : ℝ}
    (hc : 0 ≤ cEst) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (f : E) :
    cubicModel H g cEst (η • f) ≤ η * cubicModel H g cEst f := by
  rw [cubicModel_smul_of_nonneg H g cEst hη0 f, cubicModel_def, quadraticModel_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * η * (1 - η) * hessianInner H f f := by
    have hq := hessianInner_self_nonneg_of_nonneg hH f
    have hη' : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    positivity
  have h2 : 0 ≤ (cEst / 6) * η * (1 - η ^ 2) * hessianNorm H f ^ 3 := by
    have hn : 0 ≤ hessianNorm H f := hessianNorm_nonneg H f
    have hη2 : 0 ≤ 1 - η ^ 2 := by nlinarith
    positivity
  linarith

/-- Exact Newton step `-H⁻¹ g` (using `Ring.inverse H`). -/
def exactNewtonStep (H : E →L[ℝ] E) (g : E) : E := -Ring.inverse H g

/-- Unfolding lemma for `exactNewtonStep`. -/
theorem exactNewtonStep_def (H : E →L[ℝ] E) (g : E) :
    exactNewtonStep H g = -Ring.inverse H g := rfl

/-- Exact Newton step at zero gradient vanishes. -/
@[simp]
theorem exactNewtonStep_zero (H : E →L[ℝ] E) : exactNewtonStep H 0 = 0 := by
  simp [exactNewtonStep_def]

/-- Applying `H` to `exactNewtonStep H g` recovers `-g` when `H` is strictly positive. -/
theorem H_exactNewtonStep {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (g : E) :
    H (exactNewtonStep H g) = -g := by
  rw [exactNewtonStep_def, map_neg, H_inverse_apply hH g]

/-- The Hessian inner product with `exactNewtonStep H g` on the left equals `-⟪g, v⟫_ℝ`. -/
theorem hessianInner_exactNewtonStep_left [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g v : E) :
    hessianInner H (exactNewtonStep H g) v = -⟪g, v⟫_ℝ := by
  rw [hessianInner_symm hH, hessianInner_def, H_exactNewtonStep hH g, inner_neg_right,
    real_inner_comm]

/-- The Hessian inner product with `exactNewtonStep H g` on the right equals `-⟪v, g⟫_ℝ`. -/
theorem hessianInner_exactNewtonStep_right {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (v g : E) : hessianInner H v (exactNewtonStep H g) = -⟪v, g⟫_ℝ := by
  rw [hessianInner_def, H_exactNewtonStep hH g, inner_neg_right]

/-- The Hessian norm of the exact Newton step equals the dual norm of the gradient. -/
theorem hessianNorm_exactNewtonStep [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g : E) :
    hessianNorm H (exactNewtonStep H g) = hessianDualNorm H g := by
  rw [exactNewtonStep_def, hessianNorm_neg, hessianNorm_apply_inverse hH g]

/-- Completing-the-square identity for the quadratic model around the exact Newton step. -/
theorem quadraticModel_eq_half_hessianNorm_sub [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g f : E) :
    quadraticModel H g f =
      (1 / 2 : ℝ) * hessianNorm H (f - exactNewtonStep H g) ^ 2 -
        (1 / 2 : ℝ) * hessianDualNorm H g ^ 2 := by
  rw [hessianNorm_sq hH, hessianInner_sub_left, hessianInner_sub_right,
    hessianInner_sub_right, hessianInner_symm hH (exactNewtonStep H g) f,
    hessianInner_exactNewtonStep_right hH f g, ← hessianNorm_sq hH (exactNewtonStep H g),
    hessianNorm_exactNewtonStep hH g, quadraticModel_def, real_inner_comm g f]
  ring

/-- Value of the quadratic model at the exact Newton step. -/
theorem quadraticModel_exactNewtonStep [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g : E) :
    quadraticModel H g (exactNewtonStep H g) = -(1 / 2 : ℝ) * hessianDualNorm H g ^ 2 := by
  rw [quadraticModel_eq_half_hessianNorm_sub hH g (exactNewtonStep H g), sub_self,
    hessianNorm_zero]
  ring

/-- The exact Newton step minimizes `quadraticModel H g` over `Set.univ`. -/
theorem isMinOn_quadraticModel_exactNewtonStep [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g : E) :
    IsMinOn (quadraticModel H g) Set.univ (exactNewtonStep H g) := by
  intro f _
  change quadraticModel H g (exactNewtonStep H g) ≤ quadraticModel H g f
  rw [quadraticModel_exactNewtonStep hH g, quadraticModel_eq_half_hessianNorm_sub hH g f]
  have hsq : 0 ≤ (1 / 2 : ℝ) * hessianNorm H (f - exactNewtonStep H g) ^ 2 := by positivity
  linarith

end ModelsAndNewton

section WeakLearnersAndAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A weak-learner family `Fset ⊆ E` is scalable if it is closed under scalar multiplication. -/
def IsScalable (Fset : Set E) : Prop := ∀ f ∈ Fset, ∀ t : ℝ, t • f ∈ Fset

/-- Unfolding lemma for `IsScalable`. -/
theorem isScalable_def (Fset : Set E) :
    IsScalable Fset ↔ ∀ f ∈ Fset, ∀ t : ℝ, t • f ∈ Fset := Iff.rfl

/-- Scalar multiples of elements in a scalable set remain in the set. -/
theorem IsScalable.smul_mem {Fset : Set E} (hF : IsScalable Fset) {f : E} (hf : f ∈ Fset)
    (t : ℝ) : t • f ∈ Fset := hF f hf t

/-- Negatives of elements in a scalable set remain in the set. -/
theorem IsScalable.neg_mem {Fset : Set E} (hF : IsScalable Fset) {f : E} (hf : f ∈ Fset) :
    -f ∈ Fset := by simpa using hF.smul_mem hf (-1)

/-- Any nonempty scalable weak-learner family contains `0`. -/
theorem zero_mem_of_isScalable {Fset : Set E} (hF : IsScalable Fset) (hne : Fset.Nonempty) :
    (0 : E) ∈ Fset := by
  obtain ⟨f, hf⟩ := hne; simpa using hF.smul_mem hf 0

/-- The full Hilbert space `Set.univ` is scalable. -/
theorem isScalable_univ : IsScalable (Set.univ : Set E) := fun _ _ _ ↦ Set.mem_univ _

/-- Directional improvement `δ(f) = -⟪g, f⟫ / ‖f‖_H` (totalized to `0` at `‖f‖_H = 0`). -/
def directionalImprovement (H : E →L[ℝ] E) (g f : E) : ℝ := -⟪g, f⟫_ℝ / hessianNorm H f

/-- Unfolding lemma for `directionalImprovement`. -/
theorem directionalImprovement_def (H : E →L[ℝ] E) (g f : E) :
    directionalImprovement H g f = -⟪g, f⟫_ℝ / hessianNorm H f := rfl

/-- Directional improvement vanishes at `0`. -/
@[simp]
theorem directionalImprovement_zero (H : E →L[ℝ] E) (g : E) :
    directionalImprovement H g 0 = 0 := by simp [directionalImprovement_def]

/-- Directional improvement vanishes when the gradient is `0`. -/
@[simp]
theorem directionalImprovement_zero_grad (H : E →L[ℝ] E) (f : E) :
    directionalImprovement H 0 f = 0 := by simp [directionalImprovement_def]

/-- Sign reversal of `directionalImprovement`. -/
@[simp]
theorem directionalImprovement_neg (H : E →L[ℝ] E) (g f : E) :
    directionalImprovement H g (-f) = -directionalImprovement H g f := by
  simp [directionalImprovement_def, neg_div]

/-- Positive scaling invariance of `directionalImprovement`. -/
theorem directionalImprovement_smul_pos (H : E →L[ℝ] E) (g : E) {t : ℝ} (ht : 0 < t) (f : E) :
    directionalImprovement H g (t • f) = directionalImprovement H g f := by
  rw [directionalImprovement_def, inner_smul_right, hessianNorm_smul, abs_of_pos ht,
    ← mul_neg, mul_div_mul_left _ _ ht.ne', directionalImprovement_def]

/-- Negative scaling reverses the sign of `directionalImprovement`. -/
theorem directionalImprovement_smul_neg (H : E →L[ℝ] E) (g : E) {t : ℝ} (ht : t < 0) (f : E) :
    directionalImprovement H g (t • f) = -directionalImprovement H g f := by
  have hpos : 0 < -t := neg_pos.mpr ht
  calc
    directionalImprovement H g (t • f) = directionalImprovement H g ((-t) • (-f)) := by
      rw [smul_neg, neg_smul, neg_neg]
    _ = directionalImprovement H g (-f) := directionalImprovement_smul_pos H g hpos (-f)
    _ = -directionalImprovement H g f := directionalImprovement_neg H g f

/-- Directional improvement expressed via `hessianInner` with `exactNewtonStep H g`. -/
theorem directionalImprovement_eq_hessianInner [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g f : E) :
    directionalImprovement H g f =
      hessianInner H (exactNewtonStep H g) ((hessianNorm H f)⁻¹ • f) := by
  rw [hessianInner_smul_right, hessianInner_exactNewtonStep_left hH, directionalImprovement_def,
    div_eq_inv_mul]

/-- Absolute directional improvement is bounded by the dual gradient norm. -/
theorem abs_directionalImprovement_le [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g f : E) :
    |directionalImprovement H g f| ≤ hessianDualNorm H g := by
  rw [directionalImprovement_def, abs_div, abs_neg, abs_of_nonneg (hessianNorm_nonneg H f)]
  rcases eq_or_lt_of_le (hessianNorm_nonneg H f) with h0 | hpos
  · rw [← h0, div_zero]; exact hessianDualNorm_nonneg H g
  · exact (div_le_iff₀ hpos).mpr (abs_inner_le_hessianDualNorm_mul_hessianNorm hH g f)

/-- Directional improvement is bounded above by the dual gradient norm. -/
theorem directionalImprovement_le_hessianDualNorm [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g f : E) :
    directionalImprovement H g f ≤ hessianDualNorm H g :=
  (le_abs_self _).trans (abs_directionalImprovement_le hH g f)

/-- Evaluating `directionalImprovement` at a nonzero exact Newton step recovers `‖g‖_H^*`. -/
theorem directionalImprovement_exactNewtonStep [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {g : E} (hg : g ≠ 0) :
    directionalImprovement H g (exactNewtonStep H g) = hessianDualNorm H g := by
  have hnorm : hessianDualNorm H g ≠ 0 := (hessianDualNorm_eq_zero_iff hH g).not.mpr hg
  rw [directionalImprovement_eq_hessianInner hH, hessianInner_smul_right,
    ← hessianNorm_sq hH, hessianNorm_exactNewtonStep hH, sq, ← mul_assoc,
    inv_mul_cancel₀ hnorm, one_mul]

/-- Maximal directional improvement `δ(F) = sup_{f ∈ F \ {0}} δ(f)`. -/
def maxDirectionalImprovement (H : E →L[ℝ] E) (Fset : Set E) (g : E) : ℝ :=
  sSup (directionalImprovement H g '' (Fset \ {0}))

/-- Unfolding lemma for `maxDirectionalImprovement`. -/
theorem maxDirectionalImprovement_def (H : E →L[ℝ] E) (Fset : Set E) (g : E) :
    maxDirectionalImprovement H Fset g = sSup (directionalImprovement H g '' (Fset \ {0})) := rfl

/-- Maximal directional improvement vanishes when the gradient is `0`. -/
@[simp]
theorem maxDirectionalImprovement_zero_grad (H : E →L[ℝ] E) (Fset : Set E) :
    maxDirectionalImprovement H Fset 0 = 0 := by
  rw [maxDirectionalImprovement_def]
  by_cases hne : (Fset \ {0}).Nonempty
  · have himg : directionalImprovement H 0 '' (Fset \ {0}) = {0} := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
        directionalImprovement_zero_grad]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨f, hf⟩ := hne; exact ⟨f, hf, rfl⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- The image of `Fset \ {0}` under `directionalImprovement H g` is bounded above. -/
theorem bddAbove_directionalImprovement_image [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (Fset : Set E) (g : E) :
    BddAbove (directionalImprovement H g '' (Fset \ {0})) := by
  refine ⟨hessianDualNorm H g, ?_⟩
  rintro _ ⟨f, _, rfl⟩; exact directionalImprovement_le_hessianDualNorm hH g f

/-- Maximal directional improvement over a scalable weak-learner family is nonnegative. -/
theorem maxDirectionalImprovement_nonneg [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset) (g : E) :
    0 ≤ maxDirectionalImprovement H Fset g := by
  rw [maxDirectionalImprovement_def]
  by_cases hne : (Fset \ {0}).Nonempty
  · obtain ⟨f, hf, hf0⟩ := hne
    have hbdd := bddAbove_directionalImprovement_image hH Fset g
    rcases le_total 0 (directionalImprovement H g f) with hpos | hneg
    · exact hpos.trans (le_csSup hbdd ⟨f, ⟨hf, hf0⟩, rfl⟩)
    · have hnf : -f ∈ Fset \ {0} := ⟨hF.neg_mem hf, neg_ne_zero.mpr hf0⟩
      have hpos' : 0 ≤ directionalImprovement H g (-f) := by
        rw [directionalImprovement_neg]; exact neg_nonneg.mpr hneg
      exact hpos'.trans (le_csSup hbdd ⟨-f, hnf, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Maximal directional improvement never exceeds the dual gradient norm. -/
theorem maxDirectionalImprovement_le_hessianDualNorm [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (Fset : Set E) (g : E) :
    maxDirectionalImprovement H Fset g ≤ hessianDualNorm H g := by
  rw [maxDirectionalImprovement_def]
  by_cases hne : (Fset \ {0}).Nonempty
  · exact csSup_le (hne.image _) (fun _ ⟨f, _, hy⟩ ↦
      hy ▸ directionalImprovement_le_hessianDualNorm hH g f)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Any nonzero `f ∈ Fset` has `directionalImprovement H g f ≤ δ(Fset)`. -/
theorem directionalImprovement_le_maxDirectionalImprovement [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) {Fset : Set E} {g f : E} (hf : f ∈ Fset) (hf0 : f ≠ 0) :
    directionalImprovement H g f ≤ maxDirectionalImprovement H Fset g :=
  le_csSup (bddAbove_directionalImprovement_image hH Fset g) ⟨f, ⟨hf, hf0⟩, rfl⟩

/-- On a scalable family, absolute directional improvement is bounded by `δ(Fset)`. -/
theorem abs_directionalImprovement_le_maxDirectionalImprovement [CompleteSpace E]
    {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) {Fset : Set E} (hF : IsScalable Fset)
    {g f : E} (hf : f ∈ Fset) (hf0 : f ≠ 0) :
    |directionalImprovement H g f| ≤ maxDirectionalImprovement H Fset g := by
  rw [abs_le]
  refine ⟨?_, directionalImprovement_le_maxDirectionalImprovement hH hf hf0⟩
  have hneg := directionalImprovement_le_maxDirectionalImprovement hH (g := g)
    (hF.neg_mem hf) (neg_ne_zero.mpr hf0)
  rw [directionalImprovement_neg] at hneg
  linarith

/-- Over `Set.univ`, maximal directional improvement equals `hessianDualNorm`. -/
theorem maxDirectionalImprovement_univ [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (g : E) :
    maxDirectionalImprovement H Set.univ g = hessianDualNorm H g := by
  by_cases hg : g = 0
  · subst hg; simp
  · refine le_antisymm (maxDirectionalImprovement_le_hessianDualNorm hH Set.univ g) ?_
    have hf0 : exactNewtonStep H g ≠ 0 := fun hzero ↦
      hg (by have := H_exactNewtonStep hH g; rw [hzero, map_zero, zero_eq_neg] at this; exact this)
    calc
      hessianDualNorm H g = directionalImprovement H g (exactNewtonStep H g) :=
        (directionalImprovement_exactNewtonStep hH hg).symm
      _ ≤ maxDirectionalImprovement H Set.univ g :=
        directionalImprovement_le_maxDirectionalImprovement hH (Set.mem_univ _) hf0

/-- Cosine angle between two vectors `u` and `v` in the `H`-induced inner product. -/
def cosineAngle (H : E →L[ℝ] E) (u v : E) : ℝ :=
  if hessianNorm H u = 0 ∨ hessianNorm H v = 0 then 0
  else hessianInner H u v / (hessianNorm H u * hessianNorm H v)

/-- Unfolding lemma for `cosineAngle`. -/
theorem cosineAngle_def (H : E →L[ℝ] E) (u v : E) :
    cosineAngle H u v =
      if hessianNorm H u = 0 ∨ hessianNorm H v = 0 then 0
      else hessianInner H u v / (hessianNorm H u * hessianNorm H v) := rfl

/-- Left zero simplification for `cosineAngle`. -/
@[simp]
theorem cosineAngle_zero_left (H : E →L[ℝ] E) (v : E) : cosineAngle H 0 v = 0 := by
  simp [cosineAngle_def]

/-- Right zero simplification for `cosineAngle`. -/
@[simp]
theorem cosineAngle_zero_right (H : E →L[ℝ] E) (u : E) : cosineAngle H u 0 = 0 := by
  simp [cosineAngle_def]

/-- Symmetry of `cosineAngle` for self-adjoint operators. -/
theorem cosineAngle_symm_of_isSelfAdjoint [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsSelfAdjoint H) (u v : E) : cosineAngle H u v = cosineAngle H v u := by
  simp only [cosineAngle_def, or_comm, hessianInner_symm_of_isSelfAdjoint hH u v, mul_comm]

/-- Symmetry of `cosineAngle` for strictly positive operators. -/
theorem cosineAngle_symm [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : cosineAngle H u v = cosineAngle H v u :=
  cosineAngle_symm_of_isSelfAdjoint hH.isSelfAdjoint u v

/-- A nonzero vector has unit cosine angle with itself when `H` is strictly positive. -/
theorem cosineAngle_self [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {u : E} (hu : u ≠ 0) : cosineAngle H u u = 1 := by
  have hn : hessianNorm H u ≠ 0 := (hessianNorm_eq_zero_iff hH u).not.mpr hu
  rw [cosineAngle_def]
  split_ifs with hzero
  · exfalso; rcases hzero with h | h <;> exact hn h
  · rw [← hessianNorm_sq hH, sq]; exact div_self (mul_ne_zero hn hn)

/-- The Hessian cosine angle satisfies `|cosineAngle H u v| ≤ 1`. -/
theorem abs_cosineAngle_le_one [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : |cosineAngle H u v| ≤ 1 := by
  rw [cosineAngle_def]
  split_ifs with hzero
  · norm_num
  · push Not at hzero
    have hu : 0 < hessianNorm H u := lt_of_le_of_ne (hessianNorm_nonneg H u) hzero.1.symm
    have hv : 0 < hessianNorm H v := lt_of_le_of_ne (hessianNorm_nonneg H v) hzero.2.symm
    rw [abs_div, abs_of_pos (mul_pos hu hv)]
    exact (div_le_one (mul_pos hu hv)).mpr (abs_hessianInner_le hH u v)

/-- Upper bound `cosineAngle H u v ≤ 1`. -/
theorem cosineAngle_le_one [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : cosineAngle H u v ≤ 1 := (le_abs_self _).trans (abs_cosineAngle_le_one hH u v)

/-- Lower bound `-1 ≤ cosineAngle H u v`. -/
theorem neg_one_le_cosineAngle [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (u v : E) : -1 ≤ cosineAngle H u v := neg_le_of_abs_le (abs_cosineAngle_le_one hH u v)

/-- Weak learner cosine angle `Θ(H, Fset, g) = δ(Fset) / ‖g‖_H^*` (`0` when `‖g‖_H^* = 0`). -/
def weakCosineAngle (H : E →L[ℝ] E) (Fset : Set E) (g : E) : ℝ :=
  if hessianDualNorm H g = 0 then 0 else maxDirectionalImprovement H Fset g / hessianDualNorm H g

/-- Unfolding lemma for `weakCosineAngle`. -/
theorem weakCosineAngle_def (H : E →L[ℝ] E) (Fset : Set E) (g : E) :
    weakCosineAngle H Fset g =
      if hessianDualNorm H g = 0 then 0
      else maxDirectionalImprovement H Fset g / hessianDualNorm H g := rfl

/-- `weakCosineAngle` vanishes at zero gradient. -/
@[simp]
theorem weakCosineAngle_zero_grad (H : E →L[ℝ] E) (Fset : Set E) :
    weakCosineAngle H Fset 0 = 0 := by simp [weakCosineAngle_def]

/-- Nonnegativity of `weakCosineAngle` for scalable weak-learner families. -/
theorem weakCosineAngle_nonneg [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {Fset : Set E} (hF : IsScalable Fset) (g : E) : 0 ≤ weakCosineAngle H Fset g := by
  rw [weakCosineAngle_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (maxDirectionalImprovement_nonneg hH hF g) (hessianDualNorm_nonneg H g)

/-- Upper bound `weakCosineAngle H Fset g ≤ 1` for strictly positive `H`. -/
theorem weakCosineAngle_le_one [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (Fset : Set E) (g : E) : weakCosineAngle H Fset g ≤ 1 := by
  rw [weakCosineAngle_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : 0 < hessianDualNorm H g :=
      lt_of_le_of_ne (hessianDualNorm_nonneg H g) (Ne.symm h0)
    exact (div_le_one hpos).mpr (maxDirectionalImprovement_le_hessianDualNorm hH Fset g)

/-- Fundamental identity `weakCosineAngle H Fset g * ‖g‖_H^* = δ(Fset)`. -/
theorem weakCosineAngle_mul_hessianDualNorm [CompleteSpace E] {H : E →L[ℝ] E}
    (hH : IsStrictlyPositive H) (Fset : Set E) (g : E) :
    weakCosineAngle H Fset g * hessianDualNorm H g = maxDirectionalImprovement H Fset g := by
  rw [weakCosineAngle_def]
  split_ifs with h0
  · have hg : g = 0 := (hessianDualNorm_eq_zero_iff hH g).mp h0; subst hg; simp
  · exact div_mul_cancel₀ _ h0

/-- Over `Set.univ`, `weakCosineAngle` equals `1` for any nonzero gradient. -/
theorem weakCosineAngle_univ [CompleteSpace E] {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    {g : E} (hg : g ≠ 0) : weakCosineAngle H Set.univ g = 1 := by
  have hne : hessianDualNorm H g ≠ 0 := (hessianDualNorm_eq_zero_iff hH g).not.mpr hg
  rw [weakCosineAngle_def]
  split_ifs with h0
  · exact False.elim (hne h0)
  · rw [maxDirectionalImprovement_univ hH g, div_self hne]

end WeakLearnersAndAngles

section StepsizeAlpha

/-- Explicit weak-AICN damping stepsize `α(cEst, δ) = 2 / (1 + √(1 + 2 cEst δ))`. -/
def weakAICNAlpha (cEst δ : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + 2 * cEst * δ))

/-- Unfolding lemma for `weakAICNAlpha`. -/
theorem weakAICNAlpha_def (cEst δ : ℝ) :
    weakAICNAlpha cEst δ = 2 / (1 + Real.sqrt (1 + 2 * cEst * δ)) := rfl

/-- `weakAICNAlpha cEst 0 = 1`. -/
@[simp]
theorem weakAICNAlpha_zero_right (cEst : ℝ) : weakAICNAlpha cEst 0 = 1 := by
  simp [weakAICNAlpha_def]; norm_num

/-- `weakAICNAlpha 0 δ = 1`. -/
@[simp]
theorem weakAICNAlpha_zero_left (δ : ℝ) : weakAICNAlpha 0 δ = 1 := by
  simp [weakAICNAlpha_def]; norm_num

/-- Positivity `0 < weakAICNAlpha cEst δ` when `0 ≤ cEst` and `0 ≤ δ`. -/
theorem weakAICNAlpha_pos {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    0 < weakAICNAlpha cEst δ := by
  rw [weakAICNAlpha_def]
  have hden : 0 < 1 + Real.sqrt (1 + 2 * cEst * δ) := by positivity
  exact div_pos two_pos hden

/-- Upper bound `weakAICNAlpha cEst δ ≤ 1` when `0 ≤ cEst` and `0 ≤ δ`. -/
theorem weakAICNAlpha_le_one {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    weakAICNAlpha cEst δ ≤ 1 := by
  rw [weakAICNAlpha_def]
  have hsqrt : 1 ≤ Real.sqrt (1 + 2 * cEst * δ) := Real.one_le_sqrt.mpr (by nlinarith)
  have hden : 0 < 1 + Real.sqrt (1 + 2 * cEst * δ) := by linarith
  exact (div_le_one hden).mpr (by linarith)

/-- Rationalized quadratic-root formula for `weakAICNAlpha` when `0 < cEst * δ`. -/
theorem weakAICNAlpha_eq_sub_div {cEst δ : ℝ} (hprod : 0 < cEst * δ) :
    weakAICNAlpha cEst δ = (-1 + Real.sqrt (1 + 2 * cEst * δ)) / (cEst * δ) := by
  rw [weakAICNAlpha_def]
  have hrad : 0 ≤ 1 + 2 * cEst * δ := by linarith
  have hden1 : 1 + Real.sqrt (1 + 2 * cEst * δ) ≠ 0 := by positivity
  have hden2 : cEst * δ ≠ 0 := hprod.ne'
  rw [div_eq_div_iff hden1 hden2]
  have hsq : Real.sqrt (1 + 2 * cEst * δ) ^ 2 = 1 + 2 * cEst * δ := Real.sq_sqrt hrad
  linarith [show (-1 + Real.sqrt (1 + 2 * cEst * δ)) * (1 + Real.sqrt (1 + 2 * cEst * δ)) =
    Real.sqrt (1 + 2 * cEst * δ) ^ 2 - 1 by ring]

/-- Optimality identity `(1 / 2) * cEst * δ * α^2 = 1 - α` for `α = weakAICNAlpha cEst δ`. -/
theorem weakAICNAlpha_quadratic_identity {cEst δ : ℝ} (hc : 0 ≤ cEst) (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * cEst * δ * weakAICNAlpha cEst δ ^ 2 = 1 - weakAICNAlpha cEst δ := by
  rw [weakAICNAlpha_def]
  have hrad : 0 ≤ 1 + 2 * cEst * δ := by positivity
  have hden : 1 + Real.sqrt (1 + 2 * cEst * δ) ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + 2 * cEst * δ) ^ 2 = 1 + 2 * cEst * δ := Real.sq_sqrt hrad
  field_simp [hden]; nlinarith [hsq]

/-- Antitonicity of `weakAICNAlpha cEst` in `δ ≥ 0` for `cEst ≥ 0`. -/
theorem weakAICNAlpha_antitone {cEst δ₁ δ₂ : ℝ} (hc : 0 ≤ cEst) (hδ₁ : 0 ≤ δ₁)
    (hδ : δ₁ ≤ δ₂) : weakAICNAlpha cEst δ₂ ≤ weakAICNAlpha cEst δ₁ := by
  rw [weakAICNAlpha_def, weakAICNAlpha_def]
  have hsqrt : Real.sqrt (1 + 2 * cEst * δ₁) ≤ Real.sqrt (1 + 2 * cEst * δ₂) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hpos : 0 < 1 + Real.sqrt (1 + 2 * cEst * δ₁) := by positivity
  exact div_le_div_of_nonneg_left zero_le_two hpos (by linarith)

end StepsizeAlpha

section AffineOpNormAndSSC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian-induced affine-invariant operator norm `‖H^{-1/2} A H^{-1/2}‖`. -/
def affOpNorm (H A : E →L[ℝ] E) : ℝ := ‖invSqrtOp H ∘L A ∘L invSqrtOp H‖

/-- Unfolding lemma for `affOpNorm`. -/
theorem affOpNorm_def (H A : E →L[ℝ] E) :
    affOpNorm H A = ‖invSqrtOp H ∘L A ∘L invSqrtOp H‖ := rfl

/-- Nonnegativity of `affOpNorm`. -/
@[simp]
theorem affOpNorm_nonneg (H A : E →L[ℝ] E) : 0 ≤ affOpNorm H A := norm_nonneg _

/-- `affOpNorm` of the zero operator vanishes. -/
@[simp]
theorem affOpNorm_zero (H : E →L[ℝ] E) : affOpNorm H 0 = 0 := by simp [affOpNorm_def]

/-- Sign invariance of `affOpNorm`. -/
@[simp]
theorem affOpNorm_neg (H A : E →L[ℝ] E) : affOpNorm H (-A) = affOpNorm H A := by
  have h : invSqrtOp H ∘L (-A) ∘L invSqrtOp H = -(invSqrtOp H ∘L A ∘L invSqrtOp H) := by
    ext v; simp
  rw [affOpNorm_def, h, norm_neg, affOpNorm_def]

/-- Symmetry of `affOpNorm (H) (A - B)` in `A` and `B`. -/
theorem affOpNorm_sub_comm (H A B : E →L[ℝ] E) : affOpNorm H (A - B) = affOpNorm H (B - A) := by
  rw [← affOpNorm_neg H (A - B), neg_sub]

/-- Triangle inequality for `affOpNorm`. -/
theorem affOpNorm_add_le (H A B : E →L[ℝ] E) :
    affOpNorm H (A + B) ≤ affOpNorm H A + affOpNorm H B := by
  have h : invSqrtOp H ∘L (A + B) ∘L invSqrtOp H =
      invSqrtOp H ∘L A ∘L invSqrtOp H + invSqrtOp H ∘L B ∘L invSqrtOp H := by ext v; simp
  rw [affOpNorm_def, h]; exact norm_add_le _ _

/-- Positive homogeneity of `affOpNorm`. -/
theorem affOpNorm_smul (H : E →L[ℝ] E) (c : ℝ) (A : E →L[ℝ] E) :
    affOpNorm H (c • A) = |c| * affOpNorm H A := by
  have h : invSqrtOp H ∘L (c • A) ∘L invSqrtOp H = c • (invSqrtOp H ∘L A ∘L invSqrtOp H) := by
    ext v; simp
  rw [affOpNorm_def, h, norm_smul, Real.norm_eq_abs, affOpNorm_def]

/-- Dual-to-primal norm bound `‖A u‖_H^* ≤ ‖A‖_{aff-op, H} ‖u‖_H`. -/
theorem hessianDualNorm_apply_le_affOpNorm {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (A : E →L[ℝ] E) (u : E) : hessianDualNorm H (A u) ≤ affOpNorm H A * hessianNorm H u := by
  rw [hessianDualNorm_eq_norm_invSqrtOp hH, hessianNorm_eq_norm_sqrtOp hH, affOpNorm_def]
  have heq : invSqrtOp H (A u) = (invSqrtOp H ∘L A ∘L invSqrtOp H) (sqrtOp H u) := by
    simp [invSqrtOp_sqrtOp_apply hH u]
  rw [heq]; exact (invSqrtOp H ∘L A ∘L invSqrtOp H).le_opNorm (sqrtOp H u)

/-- Bilinear bound `|⟪u, A v⟫_ℝ| ≤ ‖A‖_{aff-op, H} ‖u‖_H ‖v‖_H`. -/
theorem abs_inner_apply_le_affOpNorm {H : E →L[ℝ] E} (hH : IsStrictlyPositive H)
    (A : E →L[ℝ] E) (u v : E) :
    |⟪u, A v⟫_ℝ| ≤ affOpNorm H A * hessianNorm H u * hessianNorm H v := by
  have h1 : |⟪u, A v⟫_ℝ| ≤ hessianDualNorm H (A v) * hessianNorm H u := by
    rw [real_inner_comm]; exact abs_inner_le_hessianDualNorm_mul_hessianNorm hH (A v) u
  have h2 : hessianDualNorm H (A v) * hessianNorm H u ≤
      (affOpNorm H A * hessianNorm H v) * hessianNorm H u :=
    mul_le_mul_of_nonneg_right (hessianDualNorm_apply_le_affOpNorm hH A v)
      (hessianNorm_nonneg H u)
  linarith [h1, h2, show (affOpNorm H A * hessianNorm H v) * hessianNorm H u =
    affOpNorm H A * hessianNorm H u * hessianNorm H v by ring]

/-- Equivalence between `affOpNorm H A = ‖H^{-1/2} A H^{-1/2}‖` and the supremum quotient
`sup_{u ≠ 0} ‖A u‖_H^* / ‖u‖_H` on a general real Hilbert space. -/
theorem affOpNorm_eq_sSup {H : E →L[ℝ] E} (hH : IsStrictlyPositive H) (A : E →L[ℝ] E) :
    affOpNorm H A =
      sSup ((fun u ↦ hessianDualNorm H (A u) / hessianNorm H u) '' {u | u ≠ 0}) := by
  let T : E →L[ℝ] E := invSqrtOp H ∘L A ∘L invSqrtOp H
  let S : Set ℝ := (fun u ↦ hessianDualNorm H (A u) / hessianNorm H u) '' {u | u ≠ 0}
  change ‖T‖ = sSup S
  by_cases hnt : Nontrivial E
  · have hS_bdd : BddAbove S := by
      refine ⟨‖T‖, ?_⟩
      rintro _ ⟨u, hu0, rfl⟩
      exact (div_le_iff₀ (hessianNorm_pos hH hu0)).mpr (hessianDualNorm_apply_le_affOpNorm hH A u)
    obtain ⟨u0, hu0⟩ := exists_ne (0 : E)
    have hS_ne : S.Nonempty := ⟨_, ⟨u0, hu0, rfl⟩⟩
    have hsSup_nonneg : 0 ≤ sSup S :=
      (div_nonneg (hessianDualNorm_nonneg H _) (hessianNorm_nonneg H _)).trans
        (le_csSup hS_bdd ⟨u0, hu0, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound T hsSup_nonneg fun w ↦ ?_
      by_cases hw0 : w = 0
      · subst hw0; simp
      · let u : E := invSqrtOp H w
        have hu_ne : u ≠ 0 := fun hzero ↦ hw0 (by
          have : sqrtOp H u = 0 := by rw [hzero, map_zero]
          rwa [sqrtOp_invSqrtOp_apply hH w] at this)
        have hTw : ‖T w‖ = hessianDualNorm H (A u) := by
          rw [hessianDualNorm_eq_norm_invSqrtOp hH]; rfl
        have hw_norm : ‖w‖ = hessianNorm H u := by
          rw [hessianNorm_eq_norm_sqrtOp hH, sqrtOp_invSqrtOp_apply hH w]
        have hu_pos : 0 < hessianNorm H u := hessianNorm_pos hH hu_ne
        have hle := le_csSup hS_bdd ⟨u, hu_ne, rfl⟩
        calc
          ‖T w‖ = (hessianDualNorm H (A u) / hessianNorm H u) * hessianNorm H u := by
            rw [hTw, div_mul_cancel₀ _ hu_pos.ne']
          _ ≤ sSup S * ‖w‖ := by rw [hw_norm]; exact mul_le_mul_of_nonneg_right hle hu_pos.le
    · exact csSup_le hS_ne fun _ ⟨u, hu0, heq⟩ ↦ by
        rw [← heq]
        exact (div_le_iff₀ (hessianNorm_pos hH hu0)).mpr (hessianDualNorm_apply_le_affOpNorm hH A u)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hT0 : T = 0 := Subsingleton.elim T 0
    have hS0 : ({u : E | u ≠ 0}) = ∅ := by ext u; simp [Subsingleton.elim u 0]
    simp [S, hT0, hS0]

/-- Semi-strong self-concordance (SSC) of a convex twice Fréchet differentiable loss
`L : E → ℝ` with strictly positive Hessians and constant `cSsc > 0`. -/
def IsSemiStronglySelfConcordant (L : E → ℝ) (cSsc : ℝ) : Prop :=
  0 < cSsc ∧ ConvexOn ℝ Set.univ L ∧ (∀ x, DifferentiableAt ℝ L x) ∧
    (∀ x, DifferentiableAt ℝ (∇ L) x) ∧
    (∀ x, IsStrictlyPositive (TauCeti.hessianOperator L x)) ∧
    ∀ F f, affOpNorm (TauCeti.hessianOperator L F)
      (TauCeti.hessianOperator L (F + f) - TauCeti.hessianOperator L F) ≤
      cSsc * hessianNorm (TauCeti.hessianOperator L F) f

/-- Unfolding lemma for `IsSemiStronglySelfConcordant`. -/
theorem isSemiStronglySelfConcordant_def (L : E → ℝ) (cSsc : ℝ) :
    IsSemiStronglySelfConcordant L cSsc ↔
      0 < cSsc ∧ ConvexOn ℝ Set.univ L ∧ (∀ x, DifferentiableAt ℝ L x) ∧
        (∀ x, DifferentiableAt ℝ (∇ L) x) ∧
        (∀ x, IsStrictlyPositive (TauCeti.hessianOperator L x)) ∧
        ∀ F f, affOpNorm (TauCeti.hessianOperator L F)
          (TauCeti.hessianOperator L (F + f) - TauCeti.hessianOperator L F) ≤
          cSsc * hessianNorm (TauCeti.hessianOperator L F) f := Iff.rfl

/-- Positivity of the SSC constant. -/
theorem IsSemiStronglySelfConcordant.pos {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) : 0 < cSsc := hL.1

/-- Global convexity of an SSC loss. -/
theorem IsSemiStronglySelfConcordant.convexOn {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) : ConvexOn ℝ Set.univ L := hL.2.1

/-- Pointwise differentiability of an SSC loss. -/
theorem IsSemiStronglySelfConcordant.differentiableAt {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) : DifferentiableAt ℝ L x := hL.2.2.1 x

/-- Global differentiability of an SSC loss. -/
theorem IsSemiStronglySelfConcordant.differentiable {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) : Differentiable ℝ L := hL.differentiableAt

/-- Pointwise differentiability of the gradient of an SSC loss. -/
theorem IsSemiStronglySelfConcordant.differentiableAt_grad {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) : DifferentiableAt ℝ (∇ L) x :=
  hL.2.2.2.1 x

/-- Global differentiability of the gradient of an SSC loss. -/
theorem IsSemiStronglySelfConcordant.differentiable_grad {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) : Differentiable ℝ (∇ L) :=
  hL.differentiableAt_grad

/-- Strict positivity of the Hessian operator at every point for an SSC loss. -/
theorem IsSemiStronglySelfConcordant.isStrictlyPositive_hessian {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) :
    IsStrictlyPositive (TauCeti.hessianOperator L x) := hL.2.2.2.2.1 x

/-- Self-adjointness of the Hessian operator at every point for an SSC loss. -/
theorem IsSemiStronglySelfConcordant.isSelfAdjoint_hessian {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) :
    IsSelfAdjoint (TauCeti.hessianOperator L x) := (hL.isStrictlyPositive_hessian x).isSelfAdjoint

/-- Affine-invariant Hessian variation bound for an SSC loss. -/
theorem IsSemiStronglySelfConcordant.affOpNorm_hessian_sub_le {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (F f : E) :
    affOpNorm (TauCeti.hessianOperator L F)
      (TauCeti.hessianOperator L (F + f) - TauCeti.hessianOperator L F) ≤
      cSsc * hessianNorm (TauCeti.hessianOperator L F) f := hL.2.2.2.2.2 F f

/-- Pointwise `HasGradientAt` witness for an SSC loss. -/
theorem IsSemiStronglySelfConcordant.hasGradientAt {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) : HasGradientAt L (∇ L x) x :=
  (hL.differentiableAt x).hasGradientAt

/-- Pointwise `HasFDerivAt` witness for `∇ L` with derivative `TauCeti.hessianOperator L x`. -/
theorem IsSemiStronglySelfConcordant.hasFDerivAt_grad {L : E → ℝ} {cSsc : ℝ}
    (hL : IsSemiStronglySelfConcordant L cSsc) (x : E) :
    HasFDerivAt (∇ L) (TauCeti.hessianOperator L x) x := by
  rw [← TauCeti.fderiv_gradient L x]; exact (hL.differentiableAt_grad x).hasFDerivAt

end AffineOpNormAndSSC

section WeakAICNAndDominance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single step of the weak-AICN algorithm from `F` to `Fnext` with weak-learner family
`Fset`, smoothness constant `cEst`, and learning rate `η`. -/
def IsWeakAICNStep (L : E → ℝ) (Fset : Set E) (cEst η : ℝ) (F Fnext : E) : Prop :=
  ∃ f ∈ Fset,
    IsMinOn (cubicModel (TauCeti.hessianOperator L F) (∇ L F) cEst) Fset f ∧
    Fnext = F + η • f

/-- Unfolding lemma for `IsWeakAICNStep`. -/
theorem isWeakAICNStep_def (L : E → ℝ) (Fset : Set E) (cEst η : ℝ) (F Fnext : E) :
    IsWeakAICNStep L Fset cEst η F Fnext ↔
      ∃ f ∈ Fset,
        IsMinOn (cubicModel (TauCeti.hessianOperator L F) (∇ L F) cEst) Fset f ∧
        Fnext = F + η • f := Iff.rfl

/-- Weak-AICN iterate sequence `F : ℕ → E`. -/
def IsWeakAICNSeq (L : E → ℝ) (Fset : Set E) (cEst η : ℝ) (F : ℕ → E) : Prop :=
  ∀ k : ℕ, IsWeakAICNStep L Fset cEst η (F k) (F (k + 1))

/-- Unfolding lemma for `IsWeakAICNSeq`. -/
theorem isWeakAICNSeq_def (L : E → ℝ) (Fset : Set E) (cEst η : ℝ) (F : ℕ → E) :
    IsWeakAICNSeq L Fset cEst η F ↔
      ∀ k : ℕ, IsWeakAICNStep L Fset cEst η (F k) (F (k + 1)) := Iff.rfl

/-- Step-level projection of `IsWeakAICNSeq`. -/
theorem IsWeakAICNSeq.step {L : E → ℝ} {Fset : Set E} {cEst η : ℝ} {F : ℕ → E}
    (hSeq : IsWeakAICNSeq L Fset cEst η F) (k : ℕ) :
    IsWeakAICNStep L Fset cEst η (F k) (F (k + 1)) := hSeq k

/-- Hessian-dominance along the sequence `F : ℕ → E` with constant `c > 0`, guarded by
`BddBelow (Set.range L)` so `sInf (Set.range L)` is the genuine finite infimum. -/
def HasHessianDominance (L : E → ℝ) (F : ℕ → E) (c : ℝ) : Prop :=
  0 < c ∧ BddBelow (Set.range L) ∧
    ∀ k : ℕ, c * (L (F k) - sInf (Set.range L)) ≤
      hessianNorm (TauCeti.hessianOperator L (F k))
        (exactNewtonStep (TauCeti.hessianOperator L (F k)) (∇ L (F k))) ^ 2

/-- Unfolding lemma for `HasHessianDominance`. -/
theorem hasHessianDominance_def (L : E → ℝ) (F : ℕ → E) (c : ℝ) :
    HasHessianDominance L F c ↔
      0 < c ∧ BddBelow (Set.range L) ∧
        ∀ k : ℕ, c * (L (F k) - sInf (Set.range L)) ≤
          hessianNorm (TauCeti.hessianOperator L (F k))
            (exactNewtonStep (TauCeti.hessianOperator L (F k)) (∇ L (F k))) ^ 2 := Iff.rfl

/-- Positivity of the Hessian-dominance constant. -/
theorem HasHessianDominance.pos {L : E → ℝ} {F : ℕ → E} {c : ℝ}
    (hDom : HasHessianDominance L F c) : 0 < c := hDom.1

/-- Lower boundedness of `Set.range L` from Hessian dominance. -/
theorem HasHessianDominance.bddBelow {L : E → ℝ} {F : ℕ → E} {c : ℝ}
    (hDom : HasHessianDominance L F c) : BddBelow (Set.range L) := hDom.2.1

/-- Stepwise Hessian-dominance inequality at iterate `k`. -/
theorem HasHessianDominance.ineq {L : E → ℝ} {F : ℕ → E} {c : ℝ}
    (hDom : HasHessianDominance L F c) (k : ℕ) :
    c * (L (F k) - sInf (Set.range L)) ≤
      hessianNorm (TauCeti.hessianOperator L (F k))
        (exactNewtonStep (TauCeti.hessianOperator L (F k)) (∇ L (F k))) ^ 2 := hDom.2.2 k

/-- Lower bound `sInf (Set.range L) ≤ L (F k)` from Hessian dominance. -/
theorem HasHessianDominance.sInf_le {L : E → ℝ} {F : ℕ → E} {c : ℝ}
    (hDom : HasHessianDominance L F c) (k : ℕ) : sInf (Set.range L) ≤ L (F k) :=
  csInf_le hDom.bddBelow (Set.mem_range_self (F k))

/-- Dual-norm form of Hessian dominance when the Hessian at iterate `k` is strictly positive. -/
theorem HasHessianDominance.hessianDualNorm_sq_ge {L : E → ℝ} {F : ℕ → E} {c : ℝ}
    (hDom : HasHessianDominance L F c) (k : ℕ)
    (hH : IsStrictlyPositive (TauCeti.hessianOperator L (F k))) :
    c * (L (F k) - sInf (Set.range L)) ≤
      hessianDualNorm (TauCeti.hessianOperator L (F k)) (∇ L (F k)) ^ 2 := by
  simpa only [hessianNorm_exactNewtonStep hH] using hDom.ineq k

end WeakAICNAndDominance

end Papers.arxiv_2610_33516
