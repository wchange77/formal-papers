module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Louis Antonsanti, Joan Glaunès,
   Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark, "Partial Matching in the Space of
   Varifolds", arXiv:2103.12441 (v1), https://arxiv.org/abs/2103.12441. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Pushforward
public import Papers.arxiv_2103_12441.Defs

import PaperLib.Geometry.MeasureTheory.TangentialCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Diffeomorphic Shape Pushforward, Varifold Area Formula, and Representer Convergence

Formalization of the geometric measure-theoretic pushforward of compact `m`-rectifiable oriented
shapes under $C^1$-diffeomorphisms of $\mathbb{R}^d$, the oriented varifold change-of-variables
area formula, and $C^1$-uniform convergence of tangential Jacobians and RKHS representers from
Section 2.4 of `arXiv:2103.12441v1` (*Partial Matching in the Space of Varifolds*), proved under
standard Lean axioms:

* Pointwise Fréchet continuous linear equivalences `diffeomorphFDerivCLE` of $C^1$-diffeomorphisms
  on `EuclideanSpace ℝ (Fin d)`.
* Normalized tangent/normal orientation transport `pushforwardDir` and explicit curve (`m = 1`) and
  hypersurface (`m = d - 1`) tangential Jacobians `shapeTangentialJacobian`.
* Diffeomorphic image `OrientedShape.pushforward` preserving compactness, countable
  `m`-rectifiability, finite Hausdorff measure, $\mathcal{H}^m$-null sets, measurability, unit
  orientation, and approximate tangent `m`-planes.
* Oriented varifold area formula (`setIntegral_pushforward_phase`, `shapeC0Varifold_pushforward`,
  `shapeVarifold_pushforward`).
* Uniform tangential Jacobian convergence (`eventually_abs_shapeTangentialJacobian_sub_lt`),
  uniform phase-point convergence (`eventually_dist_pushforwardPhase_lt`), and RKHS representer
  norm convergence (`tendsto_shapeRepresenter_pushforward`) under uniform $C^1$ diffeomorphism
  convergence on compact carriers.

## Main declarations

* `Papers.arxiv_2103_12441.diffeomorphFDerivCLE`
* `Papers.arxiv_2103_12441.pushforwardDir`,
  `Papers.arxiv_2103_12441.norm_pushforwardDir_eq_one`,
  `Papers.arxiv_2103_12441.map_plane_eq_plane_pushforwardDir`
* `Papers.arxiv_2103_12441.shapeTangentialJacobian`,
  `Papers.arxiv_2103_12441.ae_approxTangentialJacobian_eq_shapeTangentialJacobian`
* `Papers.arxiv_2103_12441.OrientedShape.pushforward`,
  `Papers.arxiv_2103_12441.setIntegral_pushforward_phase`,
  `Papers.arxiv_2103_12441.shapeC0Varifold_pushforward`,
  `Papers.arxiv_2103_12441.shapeVarifold_pushforward`
* `Papers.arxiv_2103_12441.eventually_abs_shapeTangentialJacobian_sub_lt`,
  `Papers.arxiv_2103_12441.eventually_dist_pushforwardPhase_lt`,
  `Papers.arxiv_2103_12441.tendsto_shapeRepresenter_pushforward`

## Source correspondence

In `template.tex` (`arXiv:2103.12441v1`), Section 2.4 (lines
326–356): diffeomorphic shape image $\phi(S)$, varifold area formula (`template.tex:338–340`),
uniform convergence of restricted tangential Jacobians $|d_x\phi^n|_{\tau_x S}| \to
|d_x\phi|_{\tau_x S}|$ (`template.tex:347–349`), and RKHS norm convergence $\|\omega_{S_n} -
\omega_{S_*}\|_W \to 0$ (`template.tex:354`).
-/

public section

namespace Papers.arxiv_2103_12441

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Manifold NNReal ZeroAtInfty

/-! ### 1. Fréchet Linear Equivalences of $C^1$-Diffeomorphisms -/

private lemma contDiff_of_diffeomorph {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
    ContDiff ℝ 1 φ :=
  contMDiff_iff_contDiff.mp φ.contMDiff_toFun

private lemma differentiable_of_diffeomorph {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
    Differentiable ℝ φ :=
  (contDiff_of_diffeomorph φ).differentiable one_ne_zero

private lemma continuous_fderiv_of_diffeomorph {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (fderiv ℝ φ) :=
  (contDiff_of_diffeomorph φ).continuous_fderiv one_ne_zero

private lemma fderiv_symm_comp_fderiv_diffeomorph {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hcomp : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x)) x :=
    ((differentiable_of_diffeomorph φ.symm) (φ x)).hasFDerivAt.comp x
      ((differentiable_of_diffeomorph φ) x).hasFDerivAt
  have hid : φ.symm ∘ φ = id := funext φ.symm_apply_apply
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id x)

private lemma fderiv_comp_fderiv_symm_diffeomorph {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ φ x).comp (fderiv ℝ φ.symm (φ x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hcomp :=
    ((differentiable_of_diffeomorph φ) (φ.symm (φ x))).hasFDerivAt.comp (φ x)
      ((differentiable_of_diffeomorph φ.symm) (φ x)).hasFDerivAt
  rw [φ.symm_apply_apply] at hcomp
  have hid : φ ∘ φ.symm = id := funext φ.apply_symm_apply
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id (φ x))

/-- Pointwise Fréchet derivative of a $C^1$-diffeomorphism `φ` of `EuclideanSpace ℝ (Fin d)` at `x`
bundled as a continuous linear equivalence with inverse `fderiv ℝ φ.symm (φ x)`. -/
def diffeomorphFDerivCLE {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ φ x)
    (fderiv ℝ φ.symm (φ x))
    (fun v ↦ by
      simpa using ContinuousLinearMap.ext_iff.mp (fderiv_symm_comp_fderiv_diffeomorph φ x) v)
    (fun v ↦ by
      simpa using ContinuousLinearMap.ext_iff.mp (fderiv_comp_fderiv_symm_diffeomorph φ x) v)

@[simp]
theorem coe_diffeomorphFDerivCLE {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (diffeomorphFDerivCLE φ x :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = fderiv ℝ φ x := by
  rfl

@[simp]
theorem coe_diffeomorphFDerivCLE_symm {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((diffeomorphFDerivCLE φ x).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = fderiv ℝ φ.symm (φ x) := by
  rfl

theorem diffeomorphFDerivCLE_apply {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x v : EuclideanSpace ℝ (Fin d)) :
    diffeomorphFDerivCLE φ x v = fderiv ℝ φ x v := by
  rfl

theorem diffeomorphFDerivCLE_symm_apply {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (diffeomorphFDerivCLE φ x).symm v = fderiv ℝ φ.symm (φ x) v := by
  rfl

/-! ### 2. Orientation Transport and Approximate Tangent Plane Pushforward -/

/-- Normalized orientation pushforward of a direction vector `u` at `x` under a
$C^1$-diffeomorphism `φ`: normalized forward tangent `‖d_x φ(u)‖⁻¹ • d_x φ(u)` for curves and
normalized inverse-transpose normal `‖(d_{φ(x)} φ⁻¹)* u‖⁻¹ • (d_{φ(x)} φ⁻¹)* u` for
hypersurfaces. -/
def pushforwardDir {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  match kind with
  | .curve => ‖fderiv ℝ φ x u‖⁻¹ • fderiv ℝ φ x u
  | .hypersurface =>
    let w := (fderiv ℝ φ.symm (φ x)).adjoint u
    ‖w‖⁻¹ • w

/-- Unfolding characterization of `pushforwardDir`. -/
theorem pushforwardDir_def {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    pushforwardDir kind φ x u =
      match kind with
      | .curve => ‖fderiv ℝ φ x u‖⁻¹ • fderiv ℝ φ x u
      | .hypersurface =>
        let w := (fderiv ℝ φ.symm (φ x)).adjoint u
        ‖w‖⁻¹ • w := by
  rfl

@[simp]
theorem pushforwardDir_curve {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    pushforwardDir .curve φ x u = ‖fderiv ℝ φ x u‖⁻¹ • fderiv ℝ φ x u := by
  rfl

@[simp]
theorem pushforwardDir_hypersurface {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    pushforwardDir .hypersurface φ x u =
      ‖(fderiv ℝ φ.symm (φ x)).adjoint u‖⁻¹ • (fderiv ℝ φ.symm (φ x)).adjoint u := by
  rfl

/-- `pushforwardDir` preserves unit norm: if `‖u‖ = 1`, then `‖pushforwardDir kind φ x u‖ = 1`. -/
theorem norm_pushforwardDir_eq_one {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖pushforwardDir kind φ x u‖ = 1 := by
  cases kind with
  | curve =>
    exact (MeasureTheory.map_span_singleton_eq_span_norm_inv_smul hu
      (D := fderiv ℝ φ x) (diffeomorphFDerivCLE φ x).injective).2.1
  | hypersurface =>
    simpa only [pushforwardDir_hypersurface, coe_diffeomorphFDerivCLE_symm] using
      (MeasureTheory.map_orthogonal_span_singleton_unit hu (diffeomorphFDerivCLE φ x)).2.1

private lemma toLinearMap_diffeomorphFDerivCLE {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (diffeomorphFDerivCLE φ x).toLinearMap = (fderiv ℝ φ x).toLinearMap :=
  rfl

private lemma pushforwardDir_smul_pos {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    pushforwardDir kind φ x (c • u) = pushforwardDir kind φ x u := by
  cases kind with
  | curve =>
    rw [pushforwardDir_curve, pushforwardDir_curve, map_smul, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv, mul_comm c⁻¹, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  | hypersurface =>
    rw [pushforwardDir_hypersurface, pushforwardDir_hypersurface, map_smul, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv, mul_comm c⁻¹, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]

/-- Linear image of `kind.plane u` under `fderiv ℝ φ x` equals
`kind.plane (pushforwardDir kind φ x u)`. -/
theorem map_plane_eq_plane_pushforwardDir {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    (kind.plane u).map (fderiv ℝ φ x).toLinearMap =
      kind.plane (pushforwardDir kind φ x u) := by
  rcases eq_or_ne u 0 with rfl | hu_ne
  · cases kind with
    | curve => simp
    | hypersurface =>
      ext y
      simp only [ShapeKind.plane_hypersurface, Submodule.mem_map,
        Submodule.mem_orthogonal_singleton_iff_inner_right, inner_zero_left, true_and,
        pushforwardDir_hypersurface, map_zero, smul_zero, iff_true]
      exact (diffeomorphFDerivCLE φ x).surjective y
  · let u₁ : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hu₁_norm : ‖u₁‖ = 1 := norm_smul_inv_norm hu_ne
    have hspan_u : (ℝ ∙ u₁) = (ℝ ∙ u) :=
      Submodule.span_singleton_smul_eq (inv_ne_zero hu_pos.ne').isUnit u
    have hdir : pushforwardDir kind φ x u₁ = pushforwardDir kind φ x u :=
      pushforwardDir_smul_pos kind φ x u (inv_pos.mpr hu_pos)
    rw [← hdir]
    cases kind with
    | curve =>
      rw [ShapeKind.plane_curve, ShapeKind.plane_curve, ← hspan_u, pushforwardDir_curve]
      exact (MeasureTheory.map_span_singleton_eq_span_norm_inv_smul hu₁_norm
        (D := fderiv ℝ φ x) (diffeomorphFDerivCLE φ x).injective).2.2
    | hypersurface =>
      rw [ShapeKind.plane_hypersurface, ShapeKind.plane_hypersurface, ← hspan_u,
        pushforwardDir_hypersurface]
      have h := (MeasureTheory.map_orthogonal_span_singleton_unit hu₁_norm
        (diffeomorphFDerivCLE φ x)).2.2
      simpa only [toLinearMap_diffeomorphFDerivCLE, coe_diffeomorphFDerivCLE_symm] using h

private lemma measurable_pushforwardDir_uncurry {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pushforwardDir kind φ p.1 p.2) := by
  cases kind with
  | curve =>
    have hcont : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ φ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((continuous_fderiv_of_diffeomorph φ).comp continuous_fst).prodMk continuous_snd)
    exact (continuous_norm.comp hcont).measurable.inv.smul hcont.measurable
  | hypersurface =>
    have hcont : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (fderiv ℝ φ.symm (φ p.1)).adjoint p.2) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_fderiv_of_diffeomorph φ.symm).comp
            (φ.continuous.comp continuous_fst))).prodMk continuous_snd)
    exact (continuous_norm.comp hcont).measurable.inv.smul hcont.measurable

/-! ### 3. Explicit Shape Tangential Jacobian -/

/-- Explicit tangential area/length Jacobian $|d_x \phi|_{\tau_x S}|$ of a $C^1$-diffeomorphism `φ`
at `x` with orientation vector `u`: `‖d_x φ(u)‖` for curves and
`|det(d_x φ)| * ‖(d_{φ(x)} φ⁻¹)* u‖` for hypersurfaces. -/
def shapeTangentialJacobian {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match kind with
  | .curve => ‖fderiv ℝ φ x u‖
  | .hypersurface => |(fderiv ℝ φ x).toLinearMap.det| * ‖(fderiv ℝ φ.symm (φ x)).adjoint u‖

/-- Unfolding characterization of `shapeTangentialJacobian`. -/
theorem shapeTangentialJacobian_def {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    shapeTangentialJacobian kind φ x u =
      match kind with
      | .curve => ‖fderiv ℝ φ x u‖
      | .hypersurface =>
        |(fderiv ℝ φ x).toLinearMap.det| * ‖(fderiv ℝ φ.symm (φ x)).adjoint u‖ := by
  rfl

@[simp]
theorem shapeTangentialJacobian_curve {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    shapeTangentialJacobian .curve φ x u = ‖fderiv ℝ φ x u‖ := by
  rfl

@[simp]
theorem shapeTangentialJacobian_hypersurface {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    shapeTangentialJacobian .hypersurface φ x u =
      |(fderiv ℝ φ x).toLinearMap.det| * ‖(fderiv ℝ φ.symm (φ x)).adjoint u‖ := by
  rfl

/-- Nonnegativity of `shapeTangentialJacobian`. -/
theorem shapeTangentialJacobian_nonneg {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (x u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ shapeTangentialJacobian kind φ x u := by
  cases kind with
  | curve => exact norm_nonneg _
  | hypersurface => exact mul_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Joint continuity of `(x, u) ↦ shapeTangentialJacobian kind φ x u`. -/
theorem continuous_shapeTangentialJacobian_uncurry {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        shapeTangentialJacobian kind φ p.1 p.2) := by
  cases kind with
  | curve =>
    exact continuous_norm.comp (isBoundedBilinearMap_apply.continuous.comp
      (((continuous_fderiv_of_diffeomorph φ).comp continuous_fst).prodMk continuous_snd))
  | hypersurface =>
    have hdet : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |(fderiv ℝ φ p.1).toLinearMap.det|) :=
      continuous_abs.comp (ContinuousLinearMap.continuous_det.comp
        ((continuous_fderiv_of_diffeomorph φ).comp continuous_fst))
    have hadj : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(fderiv ℝ φ.symm (φ p.1)).adjoint p.2‖) :=
      continuous_norm.comp (isBoundedBilinearMap_apply.continuous.comp
        ((ContinuousLinearMap.adjoint.continuous.comp
          ((continuous_fderiv_of_diffeomorph φ.symm).comp
            (φ.continuous.comp continuous_fst))).prodMk continuous_snd))
    exact hdet.mul hadj

/-- On any compact set `K` and vectors `‖u‖ ≤ 1`, `shapeTangentialJacobian kind φ x u` is
uniformly bounded above. -/
theorem exists_shapeTangentialJacobian_bound_of_isCompact {d : ℕ} (kind : ShapeKind)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ K, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
        shapeTangentialJacobian kind φ x u ≤ B := by
  have hcomp : IsCompact (K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hK.prod (isCompact_closedBall 0 1)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_shapeTangentialJacobian_uncurry kind φ).continuousOn
  refine ⟨max 0 B, le_max_left 0 B, fun x hx u hu ↦ ?_⟩
  have hmem : (x, u) ∈ K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨hx, by simpa using hu⟩
  exact (le_abs_self _).trans
    ((Real.norm_eq_abs _ ▸ hB (x, u) hmem).trans (le_max_right 0 B))

/-- Almost everywhere on `S.carrier` with respect to $\mathcal{H}^m$, the geometric
`MeasureTheory.approxTangentialJacobian` coincides with `shapeTangentialJacobian`. -/
theorem ae_approxTangentialJacobian_eq_shapeTangentialJacobian {d : ℕ} {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier →
      MeasureTheory.approxTangentialJacobian (kind.dim d) φ S.carrier x =
        shapeTangentialJacobian kind φ x (S.orient x) := by
  have hae := MeasureTheory.ae_approxTangentialJacobian_eq_normDet_comp_subtypeL
    S.countablyRectifiable S.measurableSet_carrier.nullMeasurableSet
    (fun x _ ↦ ((differentiable_of_diffeomorph φ) x).hasFDerivAt.hasFDerivWithinAt)
  rw [ae_restrict_iff' S.measurableSet_carrier] at hae
  filter_upwards [hae, S.ae_norm_orient, S.ae_isApproximateTangentPlaneAt]
    with x hjac hu htan hx
  rw [hjac hx (kind.plane (S.orient x)) (htan hx)]
  cases kind with
  | curve =>
    rw [ShapeKind.plane_curve, shapeTangentialJacobian_curve]
    exact MeasureTheory.normDet_comp_span_singleton_subtypeL (hu hx) (fderiv ℝ φ x)
  | hypersurface =>
    rw [ShapeKind.plane_hypersurface, shapeTangentialJacobian_hypersurface]
    have h := MeasureTheory.normDet_comp_orthogonal_span_singleton_subtypeL (hu hx)
      (diffeomorphFDerivCLE φ x)
    simpa only [coe_diffeomorphFDerivCLE, toLinearMap_diffeomorphFDerivCLE,
      coe_diffeomorphFDerivCLE_symm] using h

/-! ### 4. Diffeomorphic Pushforward of `OrientedShape` -/

/-- Every $C^1$-diffeomorphism of `EuclideanSpace ℝ (Fin d)` is Lipschitz on every compact set. -/
theorem exists_lipschitzOnWith_diffeomorph_of_isCompact {d : ℕ}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L φ K := by
  obtain ⟨R, hsub⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).bddAbove_image
    (continuous_nnNorm.comp (continuous_fderiv_of_diffeomorph φ)).continuousOn
  have hLip_ball : LipschitzOnWith L φ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (differentiable_of_diffeomorph φ) z)
      (fun z hz ↦ hL ⟨z, hz, rfl⟩)
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  exact ⟨L, hLip_ball.mono hsub⟩

/-- $C^1$-diffeomorphisms preserve $\mathcal{H}^m$-null sets in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanHausdorffMeasure_diffeomorph_image_of_null {d : ℕ} (m : ℕ)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    {N : Set (EuclideanSpace ℝ (Fin d))} (hN : μHE[m] N = 0) :
    μHE[m] (φ '' N) = 0 := by
  have hcover : φ '' N =
      ⋃ k : ℕ, φ '' (N ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)) := by
    ext y
    simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨⌈‖x‖⌉₊, x, ⟨hx, Nat.le_ceil ‖x‖⟩, hy⟩, ?_⟩
    rintro ⟨_, x, ⟨hx, _⟩, hy⟩
    exact ⟨x, hx, hy⟩
  rw [hcover]
  refine measure_iUnion_null fun k ↦ ?_
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_diffeomorph_of_isCompact φ
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ))
  have hNk : μHE[m] (N ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)) = 0 :=
    measure_mono_null inter_subset_left hN
  exact nonpos_iff_eq_zero.mp
    ((hLip.mono inter_subset_right).euclideanHausdorffMeasure_image_le m |>.trans_eq
      (by simp [hNk]))

theorem euclideanHausdorffMeasure_diffeomorph_image_eq_zero {d : ℕ} (m : ℕ)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (N : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[m] (φ '' N) = 0 ↔ μHE[m] N = 0 := by
  refine ⟨fun h ↦ ?_, euclideanHausdorffMeasure_diffeomorph_image_of_null m φ⟩
  have hsymm := euclideanHausdorffMeasure_diffeomorph_image_of_null m φ.symm h
  rwa [show φ.symm '' (φ '' N) = N by ext x; simp] at hsymm

private lemma quasiMeasurePreserving_diffeomorph_symm {d : ℕ} (m : ℕ)
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (M : Set (EuclideanSpace ℝ (Fin d))) :
    QuasiMeasurePreserving φ.symm
      (μHE[m].restrict (φ '' M)) (μHE[m].restrict M) := by
  refine ⟨φ.symm.continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun A hAm hA0 ↦ ?_⟩
  rw [Measure.restrict_apply hAm] at hA0
  rw [Measure.map_apply φ.symm.continuous.measurable hAm,
    Measure.restrict_apply (hAm.preimage φ.symm.continuous.measurable)]
  have hset : φ.symm ⁻¹' A ∩ φ '' M = φ '' (A ∩ M) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hyA, x, hxM, rfl⟩
      rw [φ.symm_apply_apply] at hyA
      exact ⟨x, ⟨hyA, hxM⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxM⟩, rfl⟩
      rw [φ.symm_apply_apply]
      exact ⟨hxA, x, hxM, rfl⟩
  rw [hset]
  exact euclideanHausdorffMeasure_diffeomorph_image_of_null m φ hA0

/-- Image $\phi(S)$ of an `OrientedShape` $S$ under a $C^1$-diffeomorphism `φ` of
`EuclideanSpace ℝ (Fin d)`. -/
def OrientedShape.pushforward {d : ℕ} {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) : OrientedShape d kind where
  carrier := φ '' S.carrier
  isCompact := S.isCompact.image φ.continuous
  countablyRectifiable := by
    obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_diffeomorph_of_isCompact φ S.isCompact
    exact S.countablyRectifiable.image hLip
  measure_lt_top := by
    obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_diffeomorph_of_isCompact φ S.isCompact
    exact (hLip.euclideanHausdorffMeasure_image_le (kind.dim d)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) S.measure_lt_top)
  orient y := pushforwardDir kind φ (φ.symm y) (S.orient (φ.symm y))
  aestronglyMeasurable_orient := by
    have hbase : AEStronglyMeasurable
        (fun x ↦ pushforwardDir kind φ x (S.orient x))
        (μHE[kind.dim d].restrict S.carrier) :=
      ((measurable_pushforwardDir_uncurry kind φ).comp_aemeasurable
        (aestronglyMeasurable_id.aemeasurable.prodMk
          S.aestronglyMeasurable_orient.aemeasurable)).aestronglyMeasurable
    exact hbase.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_diffeomorph_symm (kind.dim d) φ S.carrier)
  ae_norm_orient := by
    have hqp := quasiMeasurePreserving_diffeomorph_symm (kind.dim d) φ S.carrier
    have hae_src : ∀ᵐ x ∂(μHE[kind.dim d].restrict S.carrier), ‖S.orient x‖ = 1 :=
      (ae_restrict_iff' S.measurableSet_carrier).mpr S.ae_norm_orient
    have hae_img := (ae_restrict_iff'
      (S.isCompact.image φ.continuous).isClosed.measurableSet).mp
        (QuasiMeasurePreserving.ae hqp hae_src)
    filter_upwards [hae_img] with y hy hy_mem
    exact norm_pushforwardDir_eq_one kind φ (φ.symm y) (hy hy_mem)
  ae_isApproximateTangentPlaneAt := by
    have hqp := quasiMeasurePreserving_diffeomorph_symm (kind.dim d) φ S.carrier
    have hae_src : ∀ᵐ x ∂(μHE[kind.dim d].restrict S.carrier),
        x ∈ S.carrier ∧ MeasureTheory.IsApproximateTangentPlaneAt (kind.dim d) S.carrier x
          (kind.plane (S.orient x)) := by
      rw [ae_restrict_iff' S.measurableSet_carrier]
      filter_upwards [S.ae_isApproximateTangentPlaneAt] with x hx hx_mem
      exact ⟨hx_mem, hx hx_mem⟩
    have hae_img := (ae_restrict_iff'
      (S.isCompact.image φ.continuous).isClosed.measurableSet).mp
        (QuasiMeasurePreserving.ae hqp hae_src)
    filter_upwards [hae_img] with y hy hy_mem
    obtain ⟨hx_mem, htan⟩ := hy hy_mem
    have himg :=
      (MeasureTheory.IsApproximateTangentPlaneAt.diffeomorph_image φ hx_mem).mp htan
    rwa [φ.apply_symm_apply, map_plane_eq_plane_pushforwardDir] at himg

@[simp]
theorem OrientedShape.pushforward_carrier {d : ℕ} {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) :
    (S.pushforward φ).carrier = φ '' S.carrier := by
  rfl

@[simp]
theorem OrientedShape.pushforward_orient_apply {d : ℕ} {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (y : EuclideanSpace ℝ (Fin d)) :
    (S.pushforward φ).orient y = pushforwardDir kind φ (φ.symm y) (S.orient (φ.symm y)) := by
  rfl

@[simp]
theorem OrientedShape.orientSphere_pushforward_apply {d : ℕ} [NeZero d] {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (x : EuclideanSpace ℝ (Fin d)) :
    (S.pushforward φ).orientSphere (φ x) =
      toUnitSphere (pushforwardDir kind φ x (S.orient x)) := by
  simp [OrientedShape.orientSphere_def]

/-- Almost-everywhere sphere orientation transport along `φ` on `S.carrier`. -/
theorem OrientedShape.ae_orientSphere_pushforward_apply {d : ℕ} [NeZero d] {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) :
    ∀ᵐ x ∂μHE[kind.dim d], x ∈ S.carrier →
      (S.pushforward φ).orientSphere (φ x) =
        toUnitSphere (pushforwardDir kind φ x (S.orient x)) :=
  Eventually.of_forall fun x _ ↦ S.orientSphere_pushforward_apply φ x

/-! ### 5. Oriented Varifold Area Formula (`template.tex:339`) -/

/-- **Varifold phase-space area formula** (`template.tex:339`): integrating `F` against the
pushed-forward shape `S.pushforward φ` pulls back to `S.carrier` with weight
`shapeTangentialJacobian kind φ x (S.orient x)`. -/
theorem setIntegral_pushforward_phase {d : ℕ} [NeZero d] {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (F : VarifoldPhaseSpace d → ℝ) :
    ∫ y in (S.pushforward φ).carrier,
        F (y, (S.pushforward φ).orientSphere y) ∂μHE[kind.dim d] =
      ∫ x in S.carrier,
        shapeTangentialJacobian kind φ x (S.orient x) *
          F (φ x, toUnitSphere (pushforwardDir kind φ x (S.orient x))) ∂μHE[kind.dim d] := by
  have := S.isFiniteMeasure_restrict
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_diffeomorph_of_isCompact φ S.isCompact
  rw [OrientedShape.pushforward_carrier,
    MeasureTheory.integral_image_eq_integral_approxTangentialJacobian_smul
      S.measurableSet_carrier S.countablyRectifiable hLip φ.injective.injOn
      (fun y ↦ F (y, (S.pushforward φ).orientSphere y))]
  refine setIntegral_congr_ae S.measurableSet_carrier ?_
  filter_upwards [ae_approxTangentialJacobian_eq_shapeTangentialJacobian φ S] with x hjac hx
  rw [smul_eq_mul, hjac hx, S.orientSphere_pushforward_apply φ x]

/-- Integrability transfer for phase-space functions under `S.pushforward φ`. -/
theorem integrableOn_pushforward_phase_iff {d : ℕ} [NeZero d] {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (F : VarifoldPhaseSpace d → ℝ) :
    IntegrableOn (fun y ↦ F (y, (S.pushforward φ).orientSphere y))
        (S.pushforward φ).carrier μHE[kind.dim d] ↔
      IntegrableOn (fun x ↦ shapeTangentialJacobian kind φ x (S.orient x) *
        F (φ x, toUnitSphere (pushforwardDir kind φ x (S.orient x))))
        S.carrier μHE[kind.dim d] := by
  have := S.isFiniteMeasure_restrict
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_diffeomorph_of_isCompact φ S.isCompact
  rw [OrientedShape.pushforward_carrier,
    MeasureTheory.integrableOn_image_iff_integrableOn_approxTangentialJacobian_smul
      S.measurableSet_carrier S.countablyRectifiable hLip φ.injective.injOn
      (fun y ↦ F (y, (S.pushforward φ).orientSphere y))]
  refine integrableOn_congr_fun_ae ?_
  filter_upwards [(ae_restrict_iff' S.measurableSet_carrier).mpr
    (ae_approxTangentialJacobian_eq_shapeTangentialJacobian φ S)] with x hjac
  rw [smul_eq_mul, hjac, S.orientSphere_pushforward_apply φ x]

/-- **Varifold area formula on $C_0(\mathbb{R}^d \times \mathbb{S}^{d-1})$** (`template.tex:339`).
-/
theorem shapeC0Varifold_pushforward {d : ℕ} [NeZero d] {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (ω : C₀(VarifoldPhaseSpace d, ℝ)) :
    shapeC0Varifold (S.pushforward φ) ω =
      ∫ x in S.carrier,
        shapeTangentialJacobian kind φ x (S.orient x) *
          ω (φ x, toUnitSphere (pushforwardDir kind φ x (S.orient x))) ∂μHE[kind.dim d] := by
  rw [shapeC0Varifold_apply]
  exact setIntegral_pushforward_phase φ S ω

/-- **Varifold area formula on an admissible RKHS $W$** (`template.tex:339`). -/
theorem shapeVarifold_pushforward {d : ℕ} [NeZero d] {kind : ShapeKind}
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) (ω : W) :
    shapeVarifold W k_e k_t (S.pushforward φ) ω =
      ∫ x in S.carrier,
        shapeTangentialJacobian kind φ x (S.orient x) *
          ω (φ x, toUnitSphere (pushforwardDir kind φ x (S.orient x))) ∂μHE[kind.dim d] := by
  rw [shapeVarifold_apply]
  exact setIntegral_pushforward_phase φ S ω

/-! ### 6. Uniform $C^1$ Convergence of Tangential Jacobians and RKHS Representers -/

private lemma norm_inv_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v v₀ : E} (hv₀ : 0 < ‖v₀‖) :
    ‖‖v‖⁻¹ • v - ‖v₀‖⁻¹ • v₀‖ ≤ (2 / ‖v₀‖) * ‖v - v₀‖ := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ hv₀.ne']
    rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]
    linarith
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hsplit : ‖v‖⁻¹ • v - ‖v₀‖⁻¹ • v₀ =
        ‖v₀‖⁻¹ • (v - v₀) + (‖v‖⁻¹ - ‖v₀‖⁻¹) • v := by
      rw [smul_sub, sub_smul]
      abel
    have hterm1 : ‖‖v₀‖⁻¹ • (v - v₀)‖ = ‖v - v₀‖ / ‖v₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀.le), inv_mul_eq_div]
    have hterm2 : ‖(‖v‖⁻¹ - ‖v₀‖⁻¹) • v‖ ≤ ‖v - v₀‖ / ‖v₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hv_pos.ne' hv₀.ne', abs_div, abs_mul,
        abs_of_pos hv_pos, abs_of_pos hv₀, div_mul_eq_mul_div, mul_comm ‖v‖ ‖v₀‖,
        mul_div_mul_right _ _ hv_pos.ne', abs_sub_comm]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le v v₀) hv₀.le
    calc ‖‖v‖⁻¹ • v - ‖v₀‖⁻¹ • v₀‖
        ≤ ‖‖v₀‖⁻¹ • (v - v₀)‖ + ‖(‖v‖⁻¹ - ‖v₀‖⁻¹) • v‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖v - v₀‖ / ‖v₀‖ + ‖v - v₀‖ / ‖v₀‖ := add_le_add hterm1.le hterm2
      _ = (2 / ‖v₀‖) * ‖v - v₀‖ := by ring

private lemma tendstoUniformlyOn_fderiv_symm {d : ℕ}
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hfderiv : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop K)
    (hinv_bdd : ∃ L : ℝ, ∀ n, ∀ x ∈ K, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L) :
    TendstoUniformlyOn
      (fun n x ↦ fderiv ℝ (φ n).symm (φ n x))
      (fun x ↦ fderiv ℝ φ₀.symm (φ₀ x)) atTop K := by
  obtain ⟨L, hL⟩ := hinv_bdd
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    ((continuous_fderiv_of_diffeomorph φ₀.symm).comp φ₀.continuous).continuousOn
  let C : ℝ := max L 0 * max M₀ 0 + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at hfderiv ⊢
  intro ε hε
  filter_upwards [hfderiv (ε / C) (div_pos hε hC_pos)] with n hn x hx
  let An := fderiv ℝ (φ n) x
  let A0 := fderiv ℝ φ₀ x
  let Bn := fderiv ℝ (φ n).symm (φ n x)
  let B0 := fderiv ℝ φ₀.symm (φ₀ x)
  have hid_diff : B0 - Bn = Bn.comp ((An - A0).comp B0) := by
    have h1 : Bn.comp An = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
      fderiv_symm_comp_fderiv_diffeomorph (φ n) x
    have h2 : A0.comp B0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
      fderiv_comp_fderiv_symm_diffeomorph φ₀ x
    calc B0 - Bn = (Bn.comp An).comp B0 - Bn.comp (A0.comp B0) := by
            rw [h1, h2, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
      _ = Bn.comp ((An - A0).comp B0) := by
            rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_sub,
              ← ContinuousLinearMap.sub_comp]
  have hBn : ‖Bn‖ ≤ max L 0 := (hL n x hx).trans (le_max_left L 0)
  have hB0 : ‖B0‖ ≤ max M₀ 0 := (hM₀ x hx).trans (le_max_left M₀ 0)
  have hAn : ‖An - A0‖ < ε / C := by
    simpa only [dist_eq_norm, norm_sub_rev] using hn x hx
  rw [dist_eq_norm, hid_diff]
  calc ‖Bn.comp ((An - A0).comp B0)‖
      ≤ ‖Bn‖ * ‖(An - A0).comp B0‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Bn‖ * (‖An - A0‖ * ‖B0‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = (‖Bn‖ * ‖B0‖) * ‖An - A0‖ := by ring
    _ ≤ (max L 0 * max M₀ 0) * (ε / C) := by
        refine mul_le_mul (mul_le_mul hBn hB0 (norm_nonneg _) (le_max_right L 0)) hAn.le
          (norm_nonneg _) (mul_nonneg (le_max_right L 0) (le_max_right M₀ 0))
    _ < C * (ε / C) := by
        dsimp only [C]
        exact mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Uniform convergence of `shapeTangentialJacobian` on `S.carrier` for vectors `‖u‖ ≤ 1` under
uniform Fréchet derivative convergence and uniformly bounded inverse derivatives. -/
theorem eventually_abs_shapeTangentialJacobian_sub_lt_of_norm_le_one {d : ℕ} {kind : ShapeKind}
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    (S : OrientedShape d kind)
    (hfderiv :
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop S.carrier)
    (hinv_bdd : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S.carrier, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |shapeTangentialJacobian kind (φ n) x u - shapeTangentialJacobian kind φ₀ x u| < ε := by
  cases kind with
  | curve =>
    rw [Metric.tendstoUniformlyOn_iff] at hfderiv
    filter_upwards [hfderiv ε hε] with n hn x hx u hu
    rw [shapeTangentialJacobian_curve, shapeTangentialJacobian_curve]
    calc |‖fderiv ℝ (φ n) x u‖ - ‖fderiv ℝ φ₀ x u‖|
        ≤ ‖(fderiv ℝ (φ n) x - fderiv ℝ φ₀ x) u‖ := by
          simpa only [sub_apply] using
            abs_norm_sub_norm_le (fderiv ℝ (φ n) x u) (fderiv ℝ φ₀ x u)
      _ ≤ ‖fderiv ℝ (φ n) x - fderiv ℝ φ₀ x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (φ n) x - fderiv ℝ φ₀ x‖ * 1 :=
          mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ < ε := by
          rw [mul_one, ← dist_eq_norm, dist_comm]
          exact hn x hx
  | hypersurface =>
    have hB_unif := tendstoUniformlyOn_fderiv_symm S.isCompact hfderiv hinv_bdd
    obtain ⟨MA, hMA⟩ := S.isCompact.exists_bound_of_continuousOn
      (continuous_fderiv_of_diffeomorph φ₀).continuousOn
    obtain ⟨MB, hMB⟩ := S.isCompact.exists_bound_of_continuousOn
      ((continuous_fderiv_of_diffeomorph φ₀.symm).comp φ₀.continuous).continuousOn
    let R_op : ℝ := max MA 0 + 1
    let B_op : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      closedBall 0 R_op
    have hB_op_compact : IsCompact B_op := isCompact_closedBall 0 R_op
    have hdet_cont :
        Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          |L.toLinearMap.det|) :=
      continuous_abs.comp ContinuousLinearMap.continuous_det
    obtain ⟨Mdet, hMdet⟩ := hB_op_compact.exists_bound_of_continuousOn hdet_cont.continuousOn
    have hdet_uc : UniformContinuousOn
        (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ |L.toLinearMap.det|)
        B_op :=
      hB_op_compact.uniformContinuousOn_of_continuous hdet_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hdet_uc
    let C₁ : ℝ := max Mdet 0 + 1
    let C₂ : ℝ := max MB 0 + 1
    have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
    have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
    obtain ⟨δ_det, hδ_det_pos, hδ_det⟩ := hdet_uc (ε / (2 * C₂)) (div_pos hε (by positivity))
    rw [Metric.tendstoUniformlyOn_iff] at hfderiv hB_unif
    filter_upwards [hfderiv (min 1 δ_det) (lt_min zero_lt_one hδ_det_pos),
      hB_unif (ε / (2 * C₁)) (div_pos hε (by positivity))] with n hnA hnB x hx u hu
    let An := fderiv ℝ (φ n) x
    let A0 := fderiv ℝ φ₀ x
    let Bn := fderiv ℝ (φ n).symm (φ n x)
    let B0 := fderiv ℝ φ₀.symm (φ₀ x)
    have hA0_mem : A0 ∈ B_op := by
      rw [mem_closedBall_zero_iff]
      exact (hMA x hx).trans ((le_max_left MA 0).trans (lt_add_one _).le)
    have hAn_dist : dist An A0 < min 1 δ_det := by
      rw [dist_comm]; exact hnA x hx
    have hAn_mem : An ∈ B_op := by
      rw [mem_closedBall_zero_iff]
      calc ‖An‖ ≤ ‖A0‖ + ‖An - A0‖ := by
              simpa only [add_sub_cancel] using norm_add_le A0 (An - A0)
        _ ≤ max MA 0 + 1 := add_le_add ((hMA x hx).trans (le_max_left MA 0))
              ((dist_eq_norm An A0 ▸ hAn_dist.le).trans (min_le_left _ _))
    let dn : ℝ := |An.toLinearMap.det|
    let d0 : ℝ := |A0.toLinearMap.det|
    have hdn_nn : 0 ≤ dn := abs_nonneg _
    have hdet_diff : |dn - d0| < ε / (2 * C₂) := by
      simpa only [Real.dist_eq, dn, d0] using
        hδ_det An hAn_mem A0 hA0_mem (hAn_dist.trans_le (min_le_right _ _))
    have hdet_le : dn ≤ max Mdet 0 := by
      have h := hMdet An hAn_mem
      rw [Real.norm_eq_abs, abs_abs] at h
      exact h.trans (le_max_left Mdet 0)
    have hadj_diff : |‖Bn.adjoint u‖ - ‖B0.adjoint u‖| < ε / (2 * C₁) := by
      calc |‖Bn.adjoint u‖ - ‖B0.adjoint u‖|
          ≤ ‖(Bn - B0).adjoint u‖ := by
            simpa only [map_sub, sub_apply] using
              abs_norm_sub_norm_le (Bn.adjoint u) (B0.adjoint u)
        _ ≤ ‖(Bn - B0).adjoint‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖Bn - B0‖ * 1 := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < ε / (2 * C₁) := by
            rw [mul_one, ← dist_eq_norm, dist_comm]
            exact hnB x hx
    have hB0_norm : ‖B0.adjoint u‖ ≤ max MB 0 := by
      calc ‖B0.adjoint u‖ ≤ ‖B0.adjoint‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖B0‖ * 1 := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ ≤ max MB 0 := by rw [mul_one]; exact (hMB x hx).trans (le_max_left MB 0)
    rw [shapeTangentialJacobian_hypersurface, shapeTangentialJacobian_hypersurface]
    change |dn * ‖Bn.adjoint u‖ - d0 * ‖B0.adjoint u‖| < ε
    have hsplit : dn * ‖Bn.adjoint u‖ - d0 * ‖B0.adjoint u‖ =
        dn * (‖Bn.adjoint u‖ - ‖B0.adjoint u‖) + (dn - d0) * ‖B0.adjoint u‖ := by ring
    have hle : |dn * ‖Bn.adjoint u‖ - d0 * ‖B0.adjoint u‖| ≤
        max Mdet 0 * (ε / (2 * C₁)) + (ε / (2 * C₂)) * max MB 0 := by
      calc |dn * ‖Bn.adjoint u‖ - d0 * ‖B0.adjoint u‖|
          ≤ |dn * (‖Bn.adjoint u‖ - ‖B0.adjoint u‖)| + |(dn - d0) * ‖B0.adjoint u‖| :=
            hsplit ▸ abs_add_le _ _
        _ = dn * |‖Bn.adjoint u‖ - ‖B0.adjoint u‖| + |dn - d0| * ‖B0.adjoint u‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hdn_nn, abs_of_nonneg (norm_nonneg _)]
        _ ≤ max Mdet 0 * (ε / (2 * C₁)) + (ε / (2 * C₂)) * max MB 0 :=
            add_le_add
              (mul_le_mul hdet_le hadj_diff.le (abs_nonneg _) (le_max_right Mdet 0))
              (mul_le_mul hdet_diff.le hB0_norm (norm_nonneg _) (div_pos hε (by positivity)).le)
    have h1 : max Mdet 0 * (ε / (2 * C₁)) < C₁ * (ε / (2 * C₁)) :=
      mul_lt_mul_of_pos_right (lt_add_one (max Mdet 0)) (div_pos hε (by positivity))
    have h2 : (ε / (2 * C₂)) * max MB 0 < (ε / (2 * C₂)) * C₂ :=
      mul_lt_mul_of_pos_left (lt_add_one (max MB 0)) (div_pos hε (by positivity))
    have hsum : C₁ * (ε / (2 * C₁)) + (ε / (2 * C₂)) * C₂ = ε := by
      field_simp [hC₁.ne', hC₂.ne']; ring
    linarith

/-- Uniform tangential Jacobian convergence along `S.orient` at unit-orientation points
(`template.tex:347–349`). -/
theorem eventually_abs_shapeTangentialJacobian_sub_lt {d : ℕ} {kind : ShapeKind}
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    (S : OrientedShape d kind)
    (hfderiv :
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop S.carrier)
    (hinv_bdd : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S.carrier, ‖S.orient x‖ = 1 →
      |shapeTangentialJacobian kind (φ n) x (S.orient x) -
        shapeTangentialJacobian kind φ₀ x (S.orient x)| < ε := by
  intro ε hε
  filter_upwards [eventually_abs_shapeTangentialJacobian_sub_lt_of_norm_le_one
    S hfderiv hinv_bdd hε] with n hn x hx hu
  exact hn x hx (S.orient x) hu.le

/-- Uniform phase-space point convergence `(φ_n x, d_x φ_n(u)) → (φ_0 x, d_x φ_0(u))` on
`S.carrier` for unit vectors `‖u‖ = 1` under uniform $C^1$ convergence. -/
theorem eventually_dist_pushforwardPhase_lt {d : ℕ} [NeZero d] {kind : ShapeKind}
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    (S : OrientedShape d kind)
    (hφ : TendstoUniformlyOn (fun n x ↦ φ n x) (fun x ↦ φ₀ x) atTop S.carrier)
    (hfderiv :
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop S.carrier)
    (hinv_bdd : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S.carrier, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      dist
        ((φ n x, toUnitSphere (pushforwardDir kind (φ n) x u)) : VarifoldPhaseSpace d)
        (φ₀ x, toUnitSphere (pushforwardDir kind φ₀ x u)) < ε := by
  intro ε hε
  have hB_unif := tendstoUniformlyOn_fderiv_symm S.isCompact hfderiv hinv_bdd
  obtain ⟨MA, hMA⟩ := S.isCompact.exists_bound_of_continuousOn
    (continuous_fderiv_of_diffeomorph φ₀).continuousOn
  obtain ⟨MB, hMB⟩ := S.isCompact.exists_bound_of_continuousOn
    ((continuous_fderiv_of_diffeomorph φ₀.symm).comp φ₀.continuous).continuousOn
  let cA : ℝ := max MA 0 + 1
  let cB : ℝ := max MB 0 + 1
  have hcA : 0 < cA := by dsimp [cA]; positivity
  have hcB : 0 < cB := by dsimp [cB]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at hφ hfderiv hB_unif
  filter_upwards [hφ ε hε,
    hfderiv (ε / (2 * cB)) (div_pos hε (by positivity)),
    hB_unif (ε / (2 * cA)) (div_pos hε (by positivity))] with n hnφ hnA hnB x hx u hu
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨by rw [dist_comm]; exact hnφ x hx, ?_⟩
  rw [Subtype.dist_eq, coe_toUnitSphere_of_norm_eq_one (norm_pushforwardDir_eq_one kind (φ n) x hu),
    coe_toUnitSphere_of_norm_eq_one (norm_pushforwardDir_eq_one kind φ₀ x hu), dist_eq_norm]
  cases kind with
  | curve =>
    have hmul_lb : 1 ≤ cB * ‖fderiv ℝ φ₀ x u‖ := by
      have hid : fderiv ℝ φ₀.symm (φ₀ x) (fderiv ℝ φ₀ x u) = u := by
        simpa using ContinuousLinearMap.ext_iff.mp (fderiv_symm_comp_fderiv_diffeomorph φ₀ x) u
      have h1 : 1 ≤ ‖fderiv ℝ φ₀.symm (φ₀ x)‖ * ‖fderiv ℝ φ₀ x u‖ :=
        calc (1 : ℝ) = ‖u‖ := hu.symm
          _ = ‖fderiv ℝ φ₀.symm (φ₀ x) (fderiv ℝ φ₀ x u)‖ := by rw [hid]
          _ ≤ ‖fderiv ℝ φ₀.symm (φ₀ x)‖ * ‖fderiv ℝ φ₀ x u‖ :=
              ContinuousLinearMap.le_opNorm _ _
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((hMB x hx).trans ((le_max_left MB 0).trans (lt_add_one _).le)) (norm_nonneg _))
    have hv0_pos : 0 < ‖fderiv ℝ φ₀ x u‖ :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hmul_lb) hcB.le
    have hdiff : ‖fderiv ℝ (φ n) x u - fderiv ℝ φ₀ x u‖ < ε / (2 * cB) := by
      calc ‖fderiv ℝ (φ n) x u - fderiv ℝ φ₀ x u‖
          = ‖(fderiv ℝ (φ n) x - fderiv ℝ φ₀ x) u‖ := by rw [sub_apply]
        _ ≤ ‖fderiv ℝ (φ n) x - fderiv ℝ φ₀ x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ < ε / (2 * cB) := by
            rw [hu, mul_one, ← dist_eq_norm, dist_comm]
            exact hnA x hx
    rw [pushforwardDir_curve, pushforwardDir_curve]
    calc ‖‖fderiv ℝ (φ n) x u‖⁻¹ • fderiv ℝ (φ n) x u -
            ‖fderiv ℝ φ₀ x u‖⁻¹ • fderiv ℝ φ₀ x u‖
        ≤ (2 / ‖fderiv ℝ φ₀ x u‖) * ‖fderiv ℝ (φ n) x u - fderiv ℝ φ₀ x u‖ :=
          norm_inv_smul_sub_le hv0_pos
      _ ≤ (2 * cB) * ‖fderiv ℝ (φ n) x u - fderiv ℝ φ₀ x u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_iff₀ hv0_pos]
          linarith
      _ < (2 * cB) * (ε / (2 * cB)) := mul_lt_mul_of_pos_left hdiff (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  | hypersurface =>
    let wn := (fderiv ℝ (φ n).symm (φ n x)).adjoint u
    let w0 := (fderiv ℝ φ₀.symm (φ₀ x)).adjoint u
    have hmul_lb : 1 ≤ cA * ‖w0‖ := by
      have hid : fderiv ℝ φ₀.symm (φ₀ x) (fderiv ℝ φ₀ x u) = u := by
        simpa using ContinuousLinearMap.ext_iff.mp (fderiv_symm_comp_fderiv_diffeomorph φ₀ x) u
      have hinner : ⟪w0, fderiv ℝ φ₀ x u⟫_ℝ = 1 := by
        dsimp only [w0]
        rw [ContinuousLinearMap.adjoint_inner_left, hid, real_inner_self_eq_norm_sq, hu, one_pow]
      have h1 : 1 ≤ ‖w0‖ * ‖fderiv ℝ φ₀ x‖ :=
        calc (1 : ℝ) = ⟪w0, fderiv ℝ φ₀ x u⟫_ℝ := hinner.symm
          _ ≤ ‖w0‖ * ‖fderiv ℝ φ₀ x u‖ := real_inner_le_norm _ _
          _ ≤ ‖w0‖ * (‖fderiv ℝ φ₀ x‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖w0‖ * ‖fderiv ℝ φ₀ x‖ := by rw [hu, mul_one]
      have hA_le : ‖fderiv ℝ φ₀ x‖ ≤ cA :=
        (hMA x hx).trans ((le_max_left MA 0).trans (lt_add_one _).le)
      linarith [mul_le_mul_of_nonneg_left hA_le (norm_nonneg w0)]
    have hw0_pos : 0 < ‖w0‖ :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hmul_lb) hcA.le
    have hdiff : ‖wn - w0‖ < ε / (2 * cA) := by
      calc ‖wn - w0‖
          = ‖(fderiv ℝ (φ n).symm (φ n x) - fderiv ℝ φ₀.symm (φ₀ x)).adjoint u‖ := by
            dsimp only [wn, w0]; rw [map_sub, sub_apply]
        _ ≤ ‖(fderiv ℝ (φ n).symm (φ n x) - fderiv ℝ φ₀.symm (φ₀ x)).adjoint‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ < ε / (2 * cA) := by
            rw [ContinuousLinearMap.adjoint.norm_map, hu, mul_one, ← dist_eq_norm, dist_comm]
            exact hnB x hx
    rw [pushforwardDir_hypersurface, pushforwardDir_hypersurface]
    calc ‖‖wn‖⁻¹ • wn - ‖w0‖⁻¹ • w0‖
        ≤ (2 / ‖w0‖) * ‖wn - w0‖ := norm_inv_smul_sub_le hw0_pos
      _ ≤ (2 * cA) * ‖wn - w0‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_iff₀ hw0_pos]
          linarith
      _ < (2 * cA) * (ε / (2 * cA)) := mul_lt_mul_of_pos_left hdiff (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma integrableOn_shapeTangentialJacobian_mul_of_continuous {d : ℕ} [NeZero d]
    {kind : ShapeKind}
    (φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
    (S : OrientedShape d kind) {F : VarifoldPhaseSpace d → ℝ}
    (hF_cont : Continuous F) (hF_bdd : ∃ M : ℝ, ∀ p : VarifoldPhaseSpace d, |F p| ≤ M) :
    IntegrableOn (fun x ↦ shapeTangentialJacobian kind φ x (S.orient x) *
      F (φ x, toUnitSphere (pushforwardDir kind φ x (S.orient x))))
      S.carrier μHE[kind.dim d] := by
  have := S.isFiniteMeasure_restrict
  obtain ⟨M, hM⟩ := hF_bdd
  have hcomp : IntegrableOn (fun y ↦ F (y, (S.pushforward φ).orientSphere y))
      (S.pushforward φ).carrier μHE[kind.dim d] := by
    have := (S.pushforward φ).isFiniteMeasure_restrict
    exact Integrable.of_bound
      (hF_cont.comp_aestronglyMeasurable (S.pushforward φ).aestronglyMeasurable_phaseMap)
      (max 0 M)
      (Eventually.of_forall fun y ↦
        (Real.norm_eq_abs _ ▸ hM _).trans (le_max_right 0 M))
  exact (integrableOn_pushforward_phase_iff φ S F).mp hcomp

private lemma tendsto_inner_shapeRepresenter_pushforward_pair {d : ℕ} [NeZero d]
    {kind : ShapeKind}
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (S : OrientedShape d kind)
    {φ ψ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ ψ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    (hφ : TendstoUniformlyOn (fun n x ↦ φ n x) (fun x ↦ φ₀ x) atTop S.carrier)
    (hfφ : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop S.carrier)
    (hbφ : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L)
    (hψ : TendstoUniformlyOn (fun n x ↦ ψ n x) (fun x ↦ ψ₀ x) atTop S.carrier)
    (hfψ : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (ψ n) x) (fun x ↦ fderiv ℝ ψ₀ x) atTop S.carrier)
    (hbψ : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (ψ n).symm (ψ n x)‖ ≤ L) :
    Tendsto
      (fun n ↦ ⟪shapeRepresenter W k_e k_t (S.pushforward (φ n)),
        shapeRepresenter W k_e k_t (S.pushforward (ψ n))⟫_ℝ)
      atTop
      (𝓝 ⟪shapeRepresenter W k_e k_t (S.pushforward φ₀),
        shapeRepresenter W k_e k_t (S.pushforward ψ₀)⟫_ℝ) := by
  have := S.isFiniteMeasure_restrict
  obtain ⟨MK, hMK_nn, hMK⟩ := exists_varifoldKernel_bound W k_e k_t
  obtain ⟨BJ₁, hBJ₁_nn, hBJ₁⟩ :=
    exists_shapeTangentialJacobian_bound_of_isCompact kind φ₀ S.isCompact
  obtain ⟨BJ₂, hBJ₂_nn, hBJ₂⟩ :=
    exists_shapeTangentialJacobian_bound_of_isCompact kind ψ₀ S.isCompact
  obtain ⟨R₁, hR₁⟩ := (S.isCompact.image φ₀.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨R₂, hR₂⟩ := (S.isCompact.image ψ₀.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max (max R₁ R₂) 0 + 1
  let K_phase : Set (VarifoldPhaseSpace d) :=
    closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ (univ : Set (UnitSphere d))
  have hK_phase_compact : IsCompact K_phase :=
    (isCompact_closedBall 0 R).prod
      (isCompact_univ_iff.mpr
        (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)))
  have hK_uc : UniformContinuousOn (Function.uncurry (varifoldKernel k_e k_t))
      (K_phase ×ˢ K_phase) :=
    (hK_phase_compact.prod hK_phase_compact).uniformContinuousOn_of_continuous
      (continuous_varifoldKernel W k_e k_t).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  let μS := μHE[kind.dim d].restrict S.carrier
  let volS : ℝ := μS.real univ
  have hvolS_nn : 0 ≤ volS := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A_const : ℝ := volS * ((BJ₁ + 1) * volS * (BJ₂ + MK + 1) + BJ₂ * MK * volS)
  let D : ℝ := A_const + 1
  have hD_pos : 0 < D := by dsimp [D, A_const]; positivity
  let η : ℝ := ε / D
  have hη_pos : 0 < η := div_pos hε hD_pos
  obtain ⟨δK, hδK_pos, hδK⟩ := hK_uc η hη_pos
  have hφ_ball : ∀ᶠ n in atTop, ∀ x ∈ S.carrier, dist (φ n x) (φ₀ x) < 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hφ
    filter_upwards [hφ 1 zero_lt_one] with n hn x hx
    rw [dist_comm]; exact hn x hx
  have hψ_ball : ∀ᶠ n in atTop, ∀ x ∈ S.carrier, dist (ψ n x) (ψ₀ x) < 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hψ
    filter_upwards [hψ 1 zero_lt_one] with n hn x hx
    rw [dist_comm]; exact hn x hx
  filter_upwards [hφ_ball, hψ_ball,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfφ hbφ 1 zero_lt_one,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfψ hbψ 1 zero_lt_one,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfφ hbφ η hη_pos,
    eventually_abs_shapeTangentialJacobian_sub_lt S hfψ hbψ η hη_pos,
    eventually_dist_pushforwardPhase_lt S hφ hfφ hbφ δK hδK_pos,
    eventually_dist_pushforwardPhase_lt S hψ hfψ hbψ δK hδK_pos]
    with n hφ1 hψ1 hJφ1 hJψ1 hJφη hJψη hΦφ hΦψ
  let Φ (α : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1)
      (x : EuclideanSpace ℝ (Fin d)) : VarifoldPhaseSpace d :=
    (α x, toUnitSphere (pushforwardDir kind α x (S.orient x)))
  let ωψn := shapeRepresenter W k_e k_t (S.pushforward (ψ n))
  let ωψ0 := shapeRepresenter W k_e k_t (S.pushforward ψ₀)
  have hrep_eq (α β : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) :
      ⟪shapeRepresenter W k_e k_t (S.pushforward α),
          shapeRepresenter W k_e k_t (S.pushforward β)⟫_ℝ =
        ∫ x in S.carrier, shapeTangentialJacobian kind α x (S.orient x) *
          shapeRepresenter W k_e k_t (S.pushforward β) (Φ α x) ∂μHE[kind.dim d] := by
    rw [inner_shapeRepresenter_eq_shapeVarifold, shapeVarifold_pushforward]
  have hint_outer (α : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) (g : W) :
      IntegrableOn (fun x ↦ shapeTangentialJacobian kind α x (S.orient x) * g (Φ α x))
        S.carrier μHE[kind.dim d] :=
    integrableOn_shapeTangentialJacobian_mul_of_continuous α S
      (continuous_varifoldRKHS_apply W k_e k_t g)
      ⟨‖varifoldRKHSToZeroAtInftyCLM W k_e k_t‖ * ‖g‖, fun p ↦ by
        simpa only [Real.norm_eq_abs] using norm_varifoldRKHS_apply_le W k_e k_t g p⟩
  have hω_eval (β : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) (p : VarifoldPhaseSpace d) :
      shapeRepresenter W k_e k_t (S.pushforward β) p =
        ∫ y in S.carrier, shapeTangentialJacobian kind β y (S.orient y) *
          varifoldKernel k_e k_t p (Φ β y) ∂μHE[kind.dim d] := by
    rw [shapeRepresenter_apply]
    simpa only [varifoldKernel_apply] using
      setIntegral_pushforward_phase β S (fun q ↦ k_e p.1 q.1 * k_t p.2 q.2)
  have hint_inner (β : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1) (p : VarifoldPhaseSpace d) :
      IntegrableOn (fun y ↦ shapeTangentialJacobian kind β y (S.orient y) *
        varifoldKernel k_e k_t p (Φ β y)) S.carrier μHE[kind.dim d] :=
    integrableOn_shapeTangentialJacobian_mul_of_continuous β S
      ((continuous_varifoldKernel W k_e k_t).comp (continuous_const.prodMk continuous_id))
      ⟨MK, fun q ↦ by
        rw [abs_of_nonneg (varifoldKernel_nonneg W k_e k_t p q)]
        exact hMK p q⟩
  have hω0_le (p : VarifoldPhaseSpace d) : |ωψ0 p| ≤ BJ₂ * MK * volS := by
    rw [hω_eval ψ₀ p]
    refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le_const ?_)
    rw [ae_restrict_iff' S.measurableSet_carrier]
    filter_upwards [S.ae_norm_orient] with y hy hyS
    rw [Real.norm_of_nonneg (mul_nonneg (shapeTangentialJacobian_nonneg _ _ _ _)
      (varifoldKernel_nonneg W k_e k_t p _))]
    exact mul_le_mul (hBJ₂ y hyS _ (hy hyS).le) (hMK p _)
      (varifoldKernel_nonneg W k_e k_t p _) hBJ₂_nn
  have hinner_diff {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.carrier)
      (hux : ‖S.orient x‖ = 1) :
      |ωψn (Φ (φ n) x) - ωψ0 (Φ φ₀ x)| ≤ ((BJ₂ + 1 + MK) * η) * volS := by
    rw [hω_eval (ψ n) (Φ (φ n) x), hω_eval ψ₀ (Φ φ₀ x),
      ← integral_sub (hint_inner (ψ n) (Φ (φ n) x)) (hint_inner ψ₀ (Φ φ₀ x))]
    have hΦφn_mem : Φ (φ n) x ∈ K_phase := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      have h0 : ‖φ₀ x‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ ⟨x, hx, rfl⟩)
      have h1 : ‖φ n x - φ₀ x‖ ≤ 1 := by simpa only [dist_eq_norm] using (hφ1 x hx).le
      calc ‖φ n x‖ ≤ ‖φ₀ x‖ + ‖φ n x - φ₀ x‖ := by
              simpa only [add_sub_cancel] using norm_add_le (φ₀ x) (φ n x - φ₀ x)
        _ ≤ R := by dsimp [R]; linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
    have hΦφ0_mem : Φ φ₀ x ∈ K_phase := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      have h0 : ‖φ₀ x‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ ⟨x, hx, rfl⟩)
      dsimp [R]; linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
    refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le_const ?_)
    rw [ae_restrict_iff' S.measurableSet_carrier]
    filter_upwards [S.ae_norm_orient] with y hy hyS
    have huy : ‖S.orient y‖ = 1 := hy hyS
    have hΦψn_mem : Φ (ψ n) y ∈ K_phase := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      have h0 : ‖ψ₀ y‖ ≤ R₂ := mem_closedBall_zero_iff.mp (hR₂ ⟨y, hyS, rfl⟩)
      have h1 : ‖ψ n y - ψ₀ y‖ ≤ 1 := by simpa only [dist_eq_norm] using (hψ1 y hyS).le
      calc ‖ψ n y‖ ≤ ‖ψ₀ y‖ + ‖ψ n y - ψ₀ y‖ := by
              simpa only [add_sub_cancel] using norm_add_le (ψ₀ y) (ψ n y - ψ₀ y)
        _ ≤ R := by dsimp [R]; linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
    have hΦψ0_mem : Φ ψ₀ y ∈ K_phase := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      have h0 : ‖ψ₀ y‖ ≤ R₂ := mem_closedBall_zero_iff.mp (hR₂ ⟨y, hyS, rfl⟩)
      dsimp [R]; linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
    have hK_diff :
        |varifoldKernel k_e k_t (Φ (φ n) x) (Φ (ψ n) y) -
          varifoldKernel k_e k_t (Φ φ₀ x) (Φ ψ₀ y)| ≤ η := by
      have hdist_prod :
          dist (Φ (φ n) x, Φ (ψ n) y) (Φ φ₀ x, Φ ψ₀ y) < δK :=
        max_lt (hΦφ x hx (S.orient x) hux) (hΦψ y hyS (S.orient y) huy)
      exact (Real.dist_eq _ _ ▸
        hδK (Φ (φ n) x, Φ (ψ n) y) ⟨hΦφn_mem, hΦψn_mem⟩
          (Φ φ₀ x, Φ ψ₀ y) ⟨hΦφ0_mem, hΦψ0_mem⟩ hdist_prod).le
    let Jn := shapeTangentialJacobian kind (ψ n) y (S.orient y)
    let J0 := shapeTangentialJacobian kind ψ₀ y (S.orient y)
    let Kn := varifoldKernel k_e k_t (Φ (φ n) x) (Φ (ψ n) y)
    let K0 := varifoldKernel k_e k_t (Φ φ₀ x) (Φ ψ₀ y)
    have hJn_le : Jn ≤ BJ₂ + 1 := by
      have h0 : J0 ≤ BJ₂ := hBJ₂ y hyS _ huy.le
      have h1 : |Jn - J0| < 1 := hJψ1 y hyS huy
      linarith [(abs_lt.mp h1).2]
    have hJn_nn : 0 ≤ Jn := shapeTangentialJacobian_nonneg _ _ _ _
    have hsplit : Jn * Kn - J0 * K0 = Jn * (Kn - K0) + (Jn - J0) * K0 := by ring
    rw [Real.norm_eq_abs, hsplit]
    calc |Jn * (Kn - K0) + (Jn - J0) * K0|
        ≤ |Jn * (Kn - K0)| + |(Jn - J0) * K0| := abs_add_le _ _
      _ = Jn * |Kn - K0| + |Jn - J0| * K0 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hJn_nn,
            abs_of_nonneg (varifoldKernel_nonneg W k_e k_t _ _)]
      _ ≤ (BJ₂ + 1) * η + η * MK :=
          add_le_add (mul_le_mul hJn_le hK_diff (abs_nonneg _) (by positivity))
            (mul_le_mul (hJψη y hyS huy).le (hMK _ _) (varifoldKernel_nonneg W k_e k_t _ _)
              hη_pos.le)
      _ = (BJ₂ + 1 + MK) * η := by ring
  rw [Real.dist_eq, hrep_eq (φ n) (ψ n), hrep_eq φ₀ ψ₀,
    ← integral_sub (hint_outer (φ n) ωψn) (hint_outer φ₀ ωψ0)]
  have houter_le :
      |∫ x in S.carrier,
          (shapeTangentialJacobian kind (φ n) x (S.orient x) * ωψn (Φ (φ n) x) -
            shapeTangentialJacobian kind φ₀ x (S.orient x) * ωψ0 (Φ φ₀ x)) ∂μHE[kind.dim d]| ≤
        ((BJ₁ + 1) * ((BJ₂ + 1 + MK) * η * volS) + η * (BJ₂ * MK * volS)) * volS := by
    refine (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le_const ?_)
    rw [ae_restrict_iff' S.measurableSet_carrier]
    filter_upwards [S.ae_norm_orient] with x hx hxS
    have hux : ‖S.orient x‖ = 1 := hx hxS
    let In := shapeTangentialJacobian kind (φ n) x (S.orient x)
    let I0 := shapeTangentialJacobian kind φ₀ x (S.orient x)
    have hIn_le : In ≤ BJ₁ + 1 := by
      have h0 : I0 ≤ BJ₁ := hBJ₁ x hxS _ hux.le
      have h1 : |In - I0| < 1 := hJφ1 x hxS hux
      linarith [(abs_lt.mp h1).2]
    have hIn_nn : 0 ≤ In := shapeTangentialJacobian_nonneg _ _ _ _
    have hsplit : In * ωψn (Φ (φ n) x) - I0 * ωψ0 (Φ φ₀ x) =
        In * (ωψn (Φ (φ n) x) - ωψ0 (Φ φ₀ x)) + (In - I0) * ωψ0 (Φ φ₀ x) := by ring
    rw [Real.norm_eq_abs, hsplit]
    calc |In * (ωψn (Φ (φ n) x) - ωψ0 (Φ φ₀ x)) + (In - I0) * ωψ0 (Φ φ₀ x)|
        ≤ |In * (ωψn (Φ (φ n) x) - ωψ0 (Φ φ₀ x))| + |(In - I0) * ωψ0 (Φ φ₀ x)| :=
          abs_add_le _ _
      _ = In * |ωψn (Φ (φ n) x) - ωψ0 (Φ φ₀ x)| + |In - I0| * |ωψ0 (Φ φ₀ x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hIn_nn]
      _ ≤ (BJ₁ + 1) * (((BJ₂ + 1 + MK) * η) * volS) + η * (BJ₂ * MK * volS) :=
          add_le_add
            (mul_le_mul hIn_le (hinner_diff hxS hux) (abs_nonneg _) (by positivity))
            (mul_le_mul (hJφη x hxS hux).le (hω0_le _) (abs_nonneg _) hη_pos.le)
      _ = (BJ₁ + 1) * ((BJ₂ + 1 + MK) * η * volS) + η * (BJ₂ * MK * volS) := by ring
  refine houter_le.trans_lt ?_
  have hfactor :
      ((BJ₁ + 1) * ((BJ₂ + 1 + MK) * η * volS) + η * (BJ₂ * MK * volS)) * volS =
        η * A_const := by
    dsimp only [A_const]
    ring
  rw [hfactor]
  calc η * A_const < η * D := mul_lt_mul_of_pos_left (lt_add_one A_const) hη_pos
    _ = ε := div_mul_cancel₀ ε hD_pos.ne'

/-- **RKHS representer norm convergence under uniform $C^1$ diffeomorphism convergence**
(`template.tex:354`): if $\phi_n \to \phi_0$ and $d\phi_n \to d\phi_0$ uniformly on `S.carrier`
with uniformly bounded inverse derivatives on $\phi_n(S)$, then
$\omega_{\phi_n(S)} \to \omega_{\phi_0(S)}$ in the RKHS norm of $W$. -/
theorem tendsto_shapeRepresenter_pushforward {d : ℕ} [NeZero d] {kind : ShapeKind}
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [RKHS ℝ W (VarifoldPhaseSpace d) ℝ]
    (k_e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_t : UnitSphere d → UnitSphere d → ℝ)
    [IsVarifoldKernelPair d W k_e k_t]
    (S : OrientedShape d kind)
    {φ : ℕ → Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    {φ₀ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1}
    (hφ : TendstoUniformlyOn (fun n x ↦ φ n x) (fun x ↦ φ₀ x) atTop S.carrier)
    (hfderiv :
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (φ n) x) (fun x ↦ fderiv ℝ φ₀ x) atTop S.carrier)
    (hinv_bdd : ∃ L : ℝ, ∀ n, ∀ x ∈ S.carrier, ‖fderiv ℝ (φ n).symm (φ n x)‖ ≤ L) :
    Tendsto
      (fun n ↦ shapeRepresenter W k_e k_t (S.pushforward (φ n)))
      atTop
      (𝓝 (shapeRepresenter W k_e k_t (S.pushforward φ₀))) := by
  obtain ⟨L₀, hL₀⟩ := S.isCompact.exists_bound_of_continuousOn
    ((continuous_fderiv_of_diffeomorph φ₀.symm).comp φ₀.continuous).continuousOn
  have hb₀ : ∃ L : ℝ, ∀ _ : ℕ, ∀ x ∈ S.carrier, ‖fderiv ℝ φ₀.symm (φ₀ x)‖ ≤ L :=
    ⟨L₀, fun _ x hx ↦ hL₀ x hx⟩
  have hconst_φ : TendstoUniformlyOn (fun _ : ℕ ↦ fun x ↦ φ₀ x) (fun x ↦ φ₀ x) atTop S.carrier :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hδ ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hδ
  have hconst_dφ :
      TendstoUniformlyOn (fun _ : ℕ ↦ fun x ↦ fderiv ℝ φ₀ x) (fun x ↦ fderiv ℝ φ₀ x)
        atTop S.carrier :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hδ ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa using hδ
  have h_nn := tendsto_inner_shapeRepresenter_pushforward_pair W k_e k_t S
    hφ hfderiv hinv_bdd hφ hfderiv hinv_bdd
  have h_n0 := tendsto_inner_shapeRepresenter_pushforward_pair W k_e k_t S
    hφ hfderiv hinv_bdd hconst_φ hconst_dφ hb₀
  let rep := fun n ↦ shapeRepresenter W k_e k_t (S.pushforward (φ n))
  let rep₀ := shapeRepresenter W k_e k_t (S.pushforward φ₀)
  have hsq : Tendsto (fun n ↦ ‖rep n - rep₀‖ ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun n ↦ ⟪rep n, rep n⟫_ℝ - 2 * ⟪rep n, rep₀⟫_ℝ + ⟪rep₀, rep₀⟫_ℝ)
        atTop
        (𝓝 (⟪rep₀, rep₀⟫_ℝ - 2 * ⟪rep₀, rep₀⟫_ℝ + ⟪rep₀, rep₀⟫_ℝ)) :=
      (h_nn.sub (h_n0.const_mul 2)).add tendsto_const_nhds
    have hzero : ⟪rep₀, rep₀⟫_ℝ - 2 * ⟪rep₀, rep₀⟫_ℝ + ⟪rep₀, rep₀⟫_ℝ = 0 := by ring
    rw [hzero] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnorm : Tendsto (fun n ↦ ‖rep n - rep₀‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end
end Papers.arxiv_2103_12441
