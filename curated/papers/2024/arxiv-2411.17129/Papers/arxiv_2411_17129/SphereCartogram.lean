module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Sargent, "Minimum-distortion
   continuous cartograms by numerically optimized meshes", arXiv:2411.17129 (v1),
   https://arxiv.org/abs/2411.17129v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Sphere Cartograms, Tangent-Plane Projection, and Projected Gradient Descent

Formalizes Sections 4 and 6 of Robert C. Sargent, *Minimum-Distortion Continuous Cartograms by
Numerically Optimized Meshes* (`arXiv:2411.17129v1`).

## Main declarations

- `Papers.arxiv_2411_17129.nzd`, `norm_nzd`, and `nzd_smul_pos`: radial normalization
  $\mathrm{nzd}(\mathbf{v}) = \mathbf{v} / \|\mathbf{v}\|$ onto the unit sphere $S^2$.
- `Papers.arxiv_2411_17129.triangleMidpoint` and `triangleMidpoint_eq_nzd_sum`: spherical
  triangle midpoint $\mathbf{n} = \mathrm{nzd}((\mathbf{a}+\mathbf{b}+\mathbf{c})/3) =
  \mathrm{nzd}(\mathbf{a}+\mathbf{b}+\mathbf{c})$.
- `Papers.arxiv_2411_17129.tangentPlaneProj`, `tangentPlaneProj_sub_orthogonal`,
  `tangentPlaneProj_normal_invariant`, and `tangentPlaneProj_nearest`: orthogonal projection
  $\mathbf{a}^{\mathrm{tp}} = \mathbf{a} + (1 - \mathbf{a}\cdot\mathbf{n})\mathbf{n}$ onto the
  tangent plane $T_{\mathbf{n}} S^2$, normal-variation invariance, and Pythagorean optimality.
- `Papers.arxiv_2411_17129.greatCircle_collinear_not_affine_collinear`: distinct points on $S^2$
  lying on a great circle span a nondegenerate 3D chordal triangle.
- `Papers.arxiv_2411_17129.sphereEdgeMatrix` and `sphereEdgeMatrix_orth_basis`: tangential
  $2 \times 2$ edge matrix $G$ and its covariance under orthonormal tangent-basis rotations.
- `Papers.arxiv_2411_17129.hasFDerivAt_nzd` and `hasFDerivAt_tangentPlaneProj`: exact
  Fréchet derivatives of radial normalization and tangent-plane vertex projection.
- `Papers.arxiv_2411_17129.sphereProjGrad`, `hasDerivAt_comp_nzd_step`,
  `exists_armijo_step_sphere`, `exists_satisfiesArmijo_sphere`, and
  `unprojected_armijo_failure_example`: tangent-projected gradient $\widetilde{\mathbf{g}}_i =
  \mathbf{g}_i - (\mathbf{g}_i \cdot \mathbf{v}_i)\mathbf{v}_i$, Armijo line-search compatibility
  under radial renormalization, and failure of unprojected gradient steps.
- `Papers.arxiv_2411_17129.radialProj_tangentPlane_jacobian_det` and
  `equilateral_circumradius_sq`: exact area Jacobian scaling $\|\mathbf{v}^{\mathrm{tp}}\|^{-3} =
  (1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2)^{-3/2}$ of radial projection from
  $T_{\mathbf{n}} S^2$ to $S^2$ and the equilateral circumradius-squared area relation.

## Source correspondence

- `ms.tex`, Section 4 (`\label{sphere}`, lines 375–444) and
  Section 6 (`\label{performance}`, line 555).

## Formalization Notes

- In Section 6 (`ms.tex:555`), the radial projection area scaling factor from $T_{\mathbf{n}} S^2$
  to $S^2$ is stated as $\|\mathbf{v}^{\mathrm{tp}}\| = \sqrt{1 + \|\mathbf{v}^{\mathrm{tp}} -
  \mathbf{n}\|^2}$; the exact Jacobian determinant is $\|\mathbf{v}^{\mathrm{tp}}\|^{-3} =
  (1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2)^{-3/2}$, proved in
  `radialProj_tangentPlane_jacobian_det` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_17129

/-- Radial normalization $\mathrm{nzd}(\mathbf{v}) = \mathbf{v} / \|\mathbf{v}\|$. -/
noncomputable def nzd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  ‖v‖⁻¹ • v

lemma nzd_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    nzd v = ‖v‖⁻¹ • v := by
  unfold nzd; rfl

/-- For any nonzero vector $\mathbf{v}$, $\mathrm{nzd}(\mathbf{v})$ has unit norm. -/
theorem norm_nzd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    ‖nzd v‖ = 1 := by
  rw [nzd_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- $\mathrm{nzd}(\mathbf{v})$ lies on the unit sphere `Metric.sphere 0 1` whenever
$\mathbf{v} \ne 0$. -/
theorem nzd_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    nzd v ∈ Metric.sphere (0 : E) 1 := by
  simp [norm_nzd hv]

/-- Positive scalar invariance $\mathrm{nzd}(c \mathbf{v}) = \mathrm{nzd}(\mathbf{v})$
for $c > 0$. -/
theorem nzd_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c)
    (v : E) :
    nzd (c • v) = nzd v := by
  rw [nzd_def, nzd_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul,
    inv_mul_cancel_right₀ hc.ne']

/-- Spherical triangle midpoint $\mathbf{n} = \mathrm{nzd}\!\left(\frac{\mathbf{a} +
\mathbf{b} + \mathbf{c}}{3}\right)$. -/
noncomputable def triangleMidpoint (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  nzd ((1 / 3 : ℝ) • (a + b + c))

/-- The triangle midpoint simplifies to $\mathrm{nzd}(\mathbf{a} + \mathbf{b} +
\mathbf{c})$. -/
theorem triangleMidpoint_eq_nzd_sum (a b c : EuclideanSpace ℝ (Fin 3)) :
    triangleMidpoint a b c = nzd (a + b + c) :=
  nzd_smul_pos (by norm_num) (a + b + c)

/-- Orthogonal projection $\mathbf{a}^{\mathrm{tp}} = \mathbf{a} + (1 - \mathbf{a}\cdot\mathbf{n})
\mathbf{n}$ of a vertex $\mathbf{a}$ onto the tangent plane to $S^2$ at unit normal $\mathbf{n}$. -/
noncomputable def tangentPlaneProj (n a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  a + (1 - inner ℝ a n) • n

/-- When $\|\mathbf{n}\| = 1$, the tangent-plane projection $\mathbf{a}^{\mathrm{tp}}$ satisfies
$(\mathbf{a}^{\mathrm{tp}} - \mathbf{n}) \cdot \mathbf{n} = 0$. -/
theorem tangentPlaneProj_sub_orthogonal {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (tangentPlaneProj n a - n) n = 0 := by
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [tangentPlaneProj, add_sub_assoc, inner_add_left, inner_sub_left, inner_smul_left]
  simp only [RCLike.conj_to_real, hnn]
  ring

/-- Tangential $2 \times 2$ edge matrix $G = [(\mathbf{b}^{\mathrm{tp}} -
\mathbf{a}^{\mathrm{tp}})_{\mathcal{B}} \mid (\mathbf{c}^{\mathrm{tp}} -
\mathbf{a}^{\mathrm{tp}})_{\mathcal{B}}]$ in an orthonormal tangent basis
$(\mathcal{B}_1, \mathcal{B}_2)$. -/
noncomputable def sphereEdgeMatrix (B₁ B₂ a b c : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let n := triangleMidpoint a b c
  let atp := tangentPlaneProj n a
  let btp := tangentPlaneProj n b
  let ctp := tangentPlaneProj n c
  !![inner ℝ (btp - atp) B₁, inner ℝ (ctp - atp) B₁;
     inner ℝ (btp - atp) B₂, inner ℝ (ctp - atp) B₂]

/-- Continuous linear map giving the Fréchet derivative of $\mathrm{nzd}$ at
$\mathbf{d} \ne 0$: $h \mapsto -\|\mathbf{d}\|^{-3}(\mathbf{d}\cdot h)\mathbf{d} +
\|\mathbf{d}\|^{-1} h$. -/
noncomputable def nzdFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : E) : E →L[ℝ] E :=
  -(‖d‖ ^ (-3 : ℝ)) • (innerSL ℝ d).smulRight d + (‖d‖⁻¹) • ContinuousLinearMap.id ℝ E

@[simp]
lemma nzdFDeriv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d h : E) :
    nzdFDeriv d h = -(‖d‖ ^ (-3 : ℝ) * inner ℝ d h) • d + ‖d‖⁻¹ • h := by
  unfold nzdFDeriv
  simp [mul_smul]

/-- Exact Fréchet derivative of $\mathrm{nzd}(\mathbf{d}) = (\mathbf{d}\cdot\mathbf{d})
^{-1/2} \mathbf{d}$ at any $\mathbf{d} \ne 0$. -/
theorem hasFDerivAt_nzd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : E} (hd : d ≠ 0) :
    HasFDerivAt nzd (nzdFDeriv d) d := by
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hsq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hnorm_sq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ d) d :=
    (hasStrictFDerivAt_norm_sq d).hasFDerivAt
  have hrpow := hnorm_sq.rpow_const (Or.inl hsq_pos.ne') (p := -(1 / 2 : ℝ))
  have hinv_eq : (fun x : E ↦ (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) = fun x : E ↦ ‖x‖⁻¹ := by
    ext x
    have h2 : ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), h2, Real.rpow_neg_one]
  rw [hinv_eq] at hrpow
  have hsmul := hrpow.smul (hasFDerivAt_id d)
  have hnzd_eq : ((fun x : E ↦ ‖x‖⁻¹) • (id : E → E)) = nzd := by
    ext x
    simp [nzd_def]
  rw [hnzd_eq] at hsmul
  refine hsmul.congr_fderiv ?_
  ext h
  rw [nzdFDeriv_apply]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    id_eq, smul_eq_mul]
  have hpow : (‖d‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ‖d‖ ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast ‖d‖ 2, ← Real.rpow_mul hnorm_pos.le]
    norm_num
  rw [hpow]
  module

/-- Fréchet derivative of the tangent-plane vertex projection
$\mathbf{a}^{\mathrm{tp}}(\mathbf{a}, \mathbf{b}, \mathbf{c}) = \mathbf{a} +
(1 - \mathbf{a} \cdot \mathbf{n}) \mathbf{n}$ at any triple with $\mathbf{a} + \mathbf{b} +
\mathbf{c} \ne 0$, matching Eq. (17) of `arXiv:2411.17129v1`. -/
theorem hasFDerivAt_tangentPlaneProj {a b c : EuclideanSpace ℝ (Fin 3)}
    (habc : a + b + c ≠ 0) :
    let n := triangleMidpoint a b c
    let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    let dn : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (nzdFDeriv (a + b + c)).comp
        (fstCLM +
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
              (EuclideanSpace ℝ (Fin 3))).comp sndCLM +
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
              (EuclideanSpace ℝ (Fin 3))).comp sndCLM)
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) ↦
        tangentPlaneProj (triangleMidpoint q.1 q.2.1 q.2.2) q.1)
      (fstCLM - ((innerSL ℝ n).comp fstCLM + (innerSL ℝ a).comp dn).smulRight n +
        (1 - inner ℝ a n) • dn) (a, b, c) := by
  dsimp only
  let Triple := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let p₀ : Triple := (a, b, c)
  let sumCLM : Triple →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) +
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
  have hn_deriv : HasFDerivAt
      (fun q : Triple ↦ triangleMidpoint q.1 q.2.1 q.2.2)
      ((nzdFDeriv (a + b + c)).comp sumCLM) p₀ := by
    have hfun : (fun q : Triple ↦ triangleMidpoint q.1 q.2.1 q.2.2) =
        fun q : Triple ↦ nzd (sumCLM q) := by
      ext q
      rw [triangleMidpoint_eq_nzd_sum]
      rfl
    rw [hfun]
    exact (hasFDerivAt_nzd habc).comp p₀ sumCLM.hasFDerivAt
  have ha_deriv : HasFDerivAt
      (fun q : Triple ↦ q.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) p₀ :=
    hasFDerivAt_fst
  have hinner_deriv := ha_deriv.inner ℝ hn_deriv
  have hcoeff_deriv : HasFDerivAt
      (fun q : Triple ↦ 1 - inner ℝ q.1 (triangleMidpoint q.1 q.2.1 q.2.2))
      (-(innerSL ℝ (triangleMidpoint a b c)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) -
        (innerSL ℝ a).comp ((nzdFDeriv (a + b + c)).comp sumCLM)) p₀ := by
    refine ((hasFDerivAt_const (1 : ℝ) p₀).sub hinner_deriv).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [p₀, innerSL_apply_apply, real_inner_comm]
    ring
  have hprod_deriv := hcoeff_deriv.smul hn_deriv
  have hsum_deriv := ha_deriv.add hprod_deriv
  have hfun_eq : ((fun q : Triple ↦ q.1) +
      ((fun q : Triple ↦ 1 - inner ℝ q.1 (triangleMidpoint q.1 q.2.1 q.2.2)) •
        fun q : Triple ↦ triangleMidpoint q.1 q.2.1 q.2.2)) =
      fun q : Triple ↦ tangentPlaneProj (triangleMidpoint q.1 q.2.1 q.2.2) q.1 := by
    ext q
    rfl
  rw [hfun_eq] at hsum_deriv
  refine hsum_deriv.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [p₀, sumCLM, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

/-- Tangent-projected sphere gradient $\widetilde{\mathbf{g}}_i = \mathbf{g}_i -
(\mathbf{g}_i \cdot \mathbf{v}_i)\mathbf{v}_i$, removing the radial off-sphere component. -/
noncomputable def sphereProjGrad {ιV : Type*} (V g : ιV → EuclideanSpace ℝ (Fin 3)) (i : ιV) :
    EuclideanSpace ℝ (Fin 3) :=
  g i - inner ℝ (g i) (V i) • V i

/-- When $\|\mathbf{v}_i\| = 1$, the projected gradient $\widetilde{\mathbf{g}}_i$ is
orthogonal to $\mathbf{v}_i$. -/
theorem sphereProjGrad_orthogonal {ιV : Type*} {V : ιV → EuclideanSpace ℝ (Fin 3)}
    (g : ιV → EuclideanSpace ℝ (Fin 3)) {i : ιV} (hv : ‖V i‖ = 1) :
    inner ℝ (sphereProjGrad V g i) (V i) = 0 := by
  rw [sphereProjGrad, inner_sub_left, inner_smul_left]
  simp [hv]

/-- Directional derivative of radial normalization $\mathrm{nzd}(\mathbf{v} + t\mathbf{s})$
at $t = 0$ for $\|\mathbf{v}\| = 1$ equals the tangential projection $\mathbf{s} -
(\mathbf{s} \cdot \mathbf{v})\mathbf{v}$. -/
theorem hasDerivAt_nzd_step {v s : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    HasDerivAt (fun t : ℝ ↦ nzd (v + t • s)) (s - inner ℝ s v • v) 0 := by
  have hv0 : v ≠ 0 := by
    intro h0
    simp [h0] at hv
  have hv0' : v + (0 : ℝ) • s ≠ 0 := by
    rw [zero_smul, add_zero]
    exact hv0
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add v
  have hcomp : HasDerivAt (nzd ∘ (fun t : ℝ ↦ v + t • s))
      ((nzdFDeriv (v + (0 : ℝ) • s)) s) 0 :=
    (hasFDerivAt_nzd hv0').comp_hasDerivAt (0 : ℝ) hline
  change HasDerivAt (nzd ∘ (fun t : ℝ ↦ v + t • s)) (s - inner ℝ s v • v) 0
  refine hcomp.congr_deriv ?_
  rw [zero_smul, add_zero, nzdFDeriv_apply, hv, Real.one_rpow, inv_one, one_mul, one_smul,
    real_inner_comm]
  module

/-- First-order directional derivative of a differentiable cost $C(\mathcal{V})$ along a radially
renormalized search step $t \mapsto \mathrm{nzd}(\mathbf{v}_i + t\mathbf{s}_i)$ equals
$\sum_i \widetilde{\mathbf{g}}_i \cdot \mathbf{s}_i$, so off-sphere step components contribute
zero at first order. -/
theorem hasDerivAt_comp_nzd_step {ιV : Type*} [Fintype ιV]
    {C : (ιV → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {V g S : ιV → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ i : ιV, ‖V i‖ = 1)
    (hC : HasFDerivAt C
      (∑ i : ιV, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) V) :
    HasDerivAt (fun t : ℝ ↦ C (fun i : ιV ↦ nzd (V i + t • S i)))
      (∑ i : ιV, inner ℝ (sphereProjGrad V g i) (S i)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ fun i : ιV ↦ nzd (V i + t • S i))
      (fun i : ιV ↦ S i - inner ℝ (S i) (V i) • V i) 0 := by
    rw [hasDerivAt_pi]
    intro i
    exact hasDerivAt_nzd_step (hV i)
  have hV0 : (fun i : ιV ↦ nzd (V i + (0 : ℝ) • S i)) = V := by
    ext i
    simp [nzd_def, hV i]
  rw [← hV0] at hC
  have hcomp : HasDerivAt (fun t : ℝ ↦ C (fun i : ιV ↦ nzd (V i + t • S i)))
      ((∑ i : ιV, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i))
        (fun i : ιV ↦ S i - inner ℝ (S i) (V i) • V i)) 0 :=
    hC.comp_hasDerivAt (0 : ℝ) hpath
  convert hcomp using 1
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sphereProjGrad, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [real_inner_comm (S i) (V i)]
  ring

/-- Existence of an Armijo backtracking step size $t > 0$ after radial renormalization whenever
$\sum_i \widetilde{\mathbf{g}}_i \cdot \mathbf{s}_i < 0$ and $c < 1$. -/
theorem exists_armijo_step_sphere {ιV : Type*} [Fintype ιV]
    {C : (ιV → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {V g S : ιV → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ i : ιV, ‖V i‖ = 1)
    (hC : HasFDerivAt C
      (∑ i : ιV, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) V)
    {c : ℝ} (hc : c < 1)
    (hdesc : ∑ i : ιV, inner ℝ (sphereProjGrad V g i) (S i) < 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      C (fun i : ιV ↦ nzd (V i + t • S i)) - C V ≤
        c * (t * ∑ i : ιV, inner ℝ (sphereProjGrad V g i) (S i)) := by
  let d₀ := ∑ i : ιV, inner ℝ (sphereProjGrad V g i) (S i)
  have hderiv := hasDerivAt_comp_nzd_step (S := S) hV hC
  have hlim := hderiv.tendsto_slope_zero
  have hV0 : C (fun i : ιV ↦ nzd (V i + (0 : ℝ) • S i)) = C V := by
    congr 1
    ext i
    simp [nzd_def, hV i]
  have heps : 0 < (1 - c) * (-d₀) := mul_pos (sub_pos.mpr hc) (neg_pos.mpr hdesc)
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hball⟩ := hlim ((1 - c) * (-d₀)) heps
  refine ⟨δ, hδ, fun t ht0 htδ ↦ ?_⟩
  have ht_ne : t ≠ 0 := ht0.ne'
  have hdist_t : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using htδ
  have hslope := hball ht_ne hdist_t
  rw [Real.dist_eq, smul_eq_mul, zero_add, hV0, ← div_eq_inv_mul] at hslope
  have hle : (C (fun i : ιV ↦ nzd (V i + t • S i)) - C V) / t - d₀ ≤ (1 - c) * (-d₀) :=
    (le_abs_self _).trans hslope.le
  have hle' : (C (fun i : ιV ↦ nzd (V i + t • S i)) - C V) / t ≤ d₀ + (1 - c) * (-d₀) :=
    sub_le_iff_le_add'.mp hle
  rw [div_le_iff₀ ht0] at hle'
  linarith

/-- Pythagorean norm identity $\|\mathbf{v}^{\mathrm{tp}}\| = \sqrt{1 + \|\mathbf{v}^{\mathrm{tp}}
- \mathbf{n}\|^2}$ for a point $\mathbf{v}^{\mathrm{tp}}$ in the tangent plane to $S^2$ at
unit normal $\mathbf{n}$. -/
theorem radialProj_tangentPlane_norm {n vtp : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (horth : inner ℝ (vtp - n) n = 0) :
    ‖vtp‖ = Real.sqrt (1 + ‖vtp - n‖ ^ 2) := by
  have hsq : ‖vtp‖ ^ 2 = 1 + ‖vtp - n‖ ^ 2 := by
    have hv : vtp = n + (vtp - n) := (add_sub_cancel n vtp).symm
    calc
      ‖vtp‖ ^ 2 = ‖n + (vtp - n)‖ ^ 2 := by rw [← hv]
      _ = ‖n‖ ^ 2 + 2 * inner ℝ n (vtp - n) + ‖vtp - n‖ ^ 2 := norm_add_sq_real n (vtp - n)
      _ = 1 + ‖vtp - n‖ ^ 2 := by
        rw [hn, real_inner_comm, horth]
        ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg vtp)]

/-- Exact area Jacobian scaling factor $\|\mathbf{v}^{\mathrm{tp}}\|^{-3} =
(1 + \|\mathbf{v}^{\mathrm{tp}} - \mathbf{n}\|^2)^{-3/2}$ of the radial projection
$\mathrm{nzd} : T_{\mathbf{n}} S^2 \to S^2$ along radial and azimuthal tangent basis
vectors $(\mathbf{e}_1, \mathbf{e}_2)$ with $\mathbf{v}^{\mathrm{tp}} = \mathbf{n} +
r\mathbf{e}_1$. -/
theorem radialProj_tangentPlane_jacobian_det {n e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hne₁ : inner ℝ n e₁ = 0) (hne₂ : inner ℝ n e₂ = 0) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (r : ℝ) :
    let vtp := n + r • e₁
    ‖nzdFDeriv vtp e₁‖ * ‖nzdFDeriv vtp e₂‖ = (1 + r ^ 2) ^ (-(3 : ℝ) / 2) := by
  intro vtp
  have hvtp_sq : ‖vtp‖ ^ 2 = 1 + r ^ 2 := by
    calc
      ‖n + r • e₁‖ ^ 2 = ‖n‖ ^ 2 + 2 * inner ℝ n (r • e₁) + ‖r • e₁‖ ^ 2 :=
        norm_add_sq_real n (r • e₁)
      _ = 1 + r ^ 2 := by
        rw [hn, inner_smul_right, hne₁, norm_smul, he₁, mul_one, Real.norm_eq_abs, sq_abs]
        ring
  have hvtp_pos : 0 < ‖vtp‖ := norm_pos_iff.mpr (by
    intro h0
    rw [h0, norm_zero] at hvtp_sq
    linarith [sq_nonneg r])
  have hinner_e₁ : inner ℝ vtp e₁ = r := by
    simp [vtp, inner_add_left, inner_smul_left, hne₁, he₁]
  have hinner_e₂ : inner ℝ vtp e₂ = 0 := by
    simp [vtp, inner_add_left, inner_smul_left, hne₂, he₁₂]
  have hpow3 : ‖vtp‖ ^ (-3 : ℝ) * ‖vtp‖ ^ 2 = ‖vtp‖⁻¹ := by
    have h3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_neg hvtp_pos.le, Real.rpow_natCast]
    field_simp [hvtp_pos.ne']
  have hnorm₁ : ‖nzdFDeriv vtp e₁‖ = ‖vtp‖ ^ (-2 : ℝ) := by
    have hvec : nzdFDeriv vtp e₁ = (‖vtp‖ ^ (-3 : ℝ)) • (e₁ - r • n) := by
      rw [nzdFDeriv_apply, hinner_e₁]
      have h1 : ‖vtp‖⁻¹ = ‖vtp‖ ^ (-3 : ℝ) * ‖vtp‖ ^ 2 := hpow3.symm
      rw [h1, hvtp_sq]
      simp only [vtp]
      module
    have horth_vec : ‖e₁ - r • n‖ = ‖vtp‖ := by
      have hsq1 : ‖e₁ - r • n‖ ^ 2 = 1 + r ^ 2 := by
        calc
          ‖e₁ - r • n‖ ^ 2 = ‖e₁‖ ^ 2 - 2 * inner ℝ e₁ (r • n) + ‖r • n‖ ^ 2 :=
            norm_sub_sq_real e₁ (r • n)
          _ = 1 + r ^ 2 := by
            rw [he₁, inner_smul_right, real_inner_comm, hne₁, norm_smul, hn, mul_one,
              Real.norm_eq_abs, sq_abs]
            ring
      have hsq_eq : ‖e₁ - r • n‖ ^ 2 = ‖vtp‖ ^ 2 := hsq1.trans hvtp_sq.symm
      nlinarith [norm_nonneg (e₁ - r • n), norm_nonneg vtp]
    rw [hvec, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hvtp_pos.le _), horth_vec]
    have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    have h3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [h2, h3, Real.rpow_neg hvtp_pos.le, Real.rpow_neg hvtp_pos.le, Real.rpow_natCast,
      Real.rpow_natCast]
    field_simp [hvtp_pos.ne']
  have hnorm₂ : ‖nzdFDeriv vtp e₂‖ = ‖vtp‖ ^ (-1 : ℝ) := by
    rw [nzdFDeriv_apply, hinner_e₂, mul_zero, neg_zero, zero_smul, zero_add, norm_smul, he₂,
      mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hvtp_pos.le), Real.rpow_neg_one]
  rw [hnorm₁, hnorm₂, ← Real.rpow_add hvtp_pos]
  have h1r : 1 + r ^ 2 = ‖vtp‖ ^ (2 : ℝ) := by
    exact_mod_cast hvtp_sq.symm
  rw [h1r, ← Real.rpow_mul hvtp_pos.le]
  norm_num

/-- Three distinct points on the unit sphere $S^2$ that are linearly dependent in $\mathbb{R}^3$
(i.e. lie on a great circle) nevertheless span a nondegenerate 3D chordal triangle:
$\mathbf{b} - \mathbf{a}$ and $\mathbf{c} - \mathbf{a}$ are linearly independent in
$\mathbb{R}^3$. -/
theorem greatCircle_collinear_not_affine_collinear {a b c : EuclideanSpace ℝ (Fin 3)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (_hgc : ∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ α • a + β • b + γ • c = 0) :
    LinearIndependent ℝ ![b - a, c - a] := by
  rw [LinearIndependent.pair_iff]
  intro u v huv
  by_cases hu : u = 0
  · refine ⟨hu, ?_⟩
    rw [hu, zero_smul, zero_add, smul_eq_zero] at huv
    exact huv.resolve_right (sub_ne_zero.mpr hac.symm)
  · exfalso
    let t : ℝ := -v / u
    have hba : b - a = t • (c - a) := by
      apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hu
      have hut : u * t = -v := mul_div_cancel₀ (-v) hu
      calc
        u • (b - a) = -(v • (c - a)) := eq_neg_of_add_eq_zero_left huv
        _ = (-v) • (c - a) := (neg_smul v (c - a)).symm
        _ = (u * t) • (c - a) := by rw [hut]
        _ = u • (t • (c - a)) := mul_smul u t (c - a)
    have hb_eq : b = (1 - t) • a + t • c := by
      have h1 : b = a + (b - a) := (add_sub_cancel a b).symm
      rw [h1, hba]
      module
    have hnorm_b : 1 = (1 - t) ^ 2 + 2 * (1 - t) * t * inner ℝ a c + t ^ 2 := by
      calc
        (1 : ℝ) = ‖b‖ ^ 2 := by rw [hb, one_pow]
        _ = ‖(1 - t) • a + t • c‖ ^ 2 := by rw [← hb_eq]
        _ = ‖(1 - t) • a‖ ^ 2 + 2 * inner ℝ ((1 - t) • a) (t • c) + ‖t • c‖ ^ 2 :=
          norm_add_sq_real _ _
        _ = (1 - t) ^ 2 + 2 * (1 - t) * t * inner ℝ a c + t ^ 2 := by
          rw [norm_smul, norm_smul, ha, hc, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real]
          ring
    have hac_pos : 0 < 1 - inner ℝ a c := by
      have hdiff_ne : a - c ≠ 0 := sub_ne_zero.mpr hac
      have hdiff_sq : ‖a - c‖ ^ 2 = 2 * (1 - inner ℝ a c) := by
        calc
          ‖a - c‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a c + ‖c‖ ^ 2 := norm_sub_sq_real a c
          _ = 2 * (1 - inner ℝ a c) := by rw [ha, hc]; ring
      have hpos : 0 < ‖a - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
      linarith
    have hprod : t * (1 - t) * (1 - inner ℝ a c) = 0 := by linarith
    have ht01 : t = 0 ∨ t = 1 := by
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with ht0 | ht1
        · exact Or.inl ht0
        · exact Or.inr (sub_eq_zero.mp ht1).symm
      · linarith
    rcases ht01 with ht0 | ht1
    · apply hab
      rw [hb_eq, ht0]
      module
    · apply hbc
      rw [hb_eq, ht1]
      module

/-- Normal variation invariance: adding a multiple of the unit normal $\mathbf{n}$ does not change
the tangent-plane projection $\mathbf{a}^{\mathrm{tp}}$. -/
theorem tangentPlaneProj_normal_invariant {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    tangentPlaneProj n (a + t • n) = tangentPlaneProj n a := by
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [tangentPlaneProj, tangentPlaneProj, inner_add_left, inner_smul_left]
  simp only [RCLike.conj_to_real, hnn]
  module

/-- Pythagorean optimality of $\mathbf{a}^{\mathrm{tp}}$: for any point $\mathbf{x}$ in the
tangent plane $T_{\mathbf{n}} S^2$ (satisfying $(\mathbf{x} - \mathbf{n}) \cdot \mathbf{n} = 0$),
$\|\mathbf{a} - \mathbf{x}\|^2 = \|\mathbf{a} - \mathbf{a}^{\mathrm{tp}}\|^2 +
\|\mathbf{a}^{\mathrm{tp}} - \mathbf{x}\|^2$. -/
theorem tangentPlaneProj_nearest {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (a x : EuclideanSpace ℝ (Fin 3)) (hx : inner ℝ (x - n) n = 0) :
    ‖a - x‖ ^ 2 = ‖a - tangentPlaneProj n a‖ ^ 2 + ‖tangentPlaneProj n a - x‖ ^ 2 := by
  have horth_diff : inner ℝ (tangentPlaneProj n a - x) n = 0 := by
    have hsub : tangentPlaneProj n a - x = (tangentPlaneProj n a - n) - (x - n) := by module
    rw [hsub, inner_sub_left, tangentPlaneProj_sub_orthogonal hn a, hx, sub_self]
  have horth_diff' : inner ℝ n (tangentPlaneProj n a - x) = 0 := by
    rw [real_inner_comm]
    exact horth_diff
  have horth_perp : inner ℝ (a - tangentPlaneProj n a) (tangentPlaneProj n a - x) = 0 := by
    have hperp : a - tangentPlaneProj n a = -(1 - inner ℝ a n) • n := by
      rw [tangentPlaneProj]
      module
    rw [hperp, inner_smul_left, horth_diff', mul_zero]
  have hdecomp : a - x = (a - tangentPlaneProj n a) + (tangentPlaneProj n a - x) := by module
  calc
    ‖a - x‖ ^ 2 = ‖(a - tangentPlaneProj n a) + (tangentPlaneProj n a - x)‖ ^ 2 := by
      rw [← hdecomp]
    _ = ‖a - tangentPlaneProj n a‖ ^ 2 +
          2 * inner ℝ (a - tangentPlaneProj n a) (tangentPlaneProj n a - x) +
          ‖tangentPlaneProj n a - x‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖a - tangentPlaneProj n a‖ ^ 2 + ‖tangentPlaneProj n a - x‖ ^ 2 := by
      rw [horth_perp]
      ring

/-- Rotating the orthonormal tangent basis $(\mathcal{B}_1, \mathcal{B}_2)$ by angle $\theta$
multiplies the tangential edge matrix $G$ on the left by the $2 \times 2$ rotation matrix and
preserves $\det G$. -/
theorem sphereEdgeMatrix_orth_basis (B₁ B₂ a b c : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    let B₁' := Real.cos θ • B₁ + Real.sin θ • B₂
    let B₂' := -Real.sin θ • B₁ + Real.cos θ • B₂
    sphereEdgeMatrix B₁' B₂' a b c =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] * sphereEdgeMatrix B₁ B₂ a b c ∧
    (sphereEdgeMatrix B₁' B₂' a b c).det = (sphereEdgeMatrix B₁ B₂ a b c).det := by
  dsimp only
  have hmat : sphereEdgeMatrix (Real.cos θ • B₁ + Real.sin θ • B₂)
      (-Real.sin θ • B₁ + Real.cos θ • B₂) a b c =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] * sphereEdgeMatrix B₁ B₂ a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sphereEdgeMatrix, Matrix.mul_apply, Fin.sum_univ_two, inner_add_right,
        inner_smul_right, inner_neg_right]
  refine ⟨hmat, ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_fin_two_of]
  have htrig : Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [htrig, one_mul]

/-- Connection to `Optimization.SatisfiesArmijo`: along a radially renormalized step with
$\sum_i \widetilde{\mathbf{g}}_i \cdot \mathbf{s}_i < 0$ and $c < 1$, sufficiently small positive
step lengths $t > 0$ satisfy `Optimization.SatisfiesArmijo`. -/
theorem exists_satisfiesArmijo_sphere {ιV : Type*} [Fintype ιV]
    {C : (ιV → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {V g S : ιV → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ i : ιV, ‖V i‖ = 1)
    (hC : HasFDerivAt C
      (∑ i : ιV, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) V)
    {c : ℝ} (hc : c < 1)
    (hdesc : ∑ i : ιV, inner ℝ (sphereProjGrad V g i) (S i) < 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Optimization.SatisfiesArmijo
        (fun τ : ℝ ↦ C (fun i : ιV ↦ nzd (V i + τ • S i))) c t := by
  obtain ⟨t₀, ht₀, hstep⟩ := exists_armijo_step_sphere hV hC hc hdesc
  have hderiv := hasDerivAt_comp_nzd_step (S := S) hV hC
  have hV0 : C (fun i : ιV ↦ nzd (V i + (0 : ℝ) • S i)) = C V := by
    congr 1
    ext i
    simp [nzd_def, hV i]
  refine ⟨t₀, ht₀, fun t ht0 htt₀ ↦ ?_⟩
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hderiv, hV0]
  exact ⟨ht0, by linarith [hstep t ht0 htt₀]⟩

/-- Failure of unprojected gradient descent under radial renormalization: on a single-vertex
sphere mesh with $\mathbf{v} = (1, 0, 0) \in S^2$, cost $C(\mathbf{w}) = w_0 + 2(w_0 - 1)^2$
having ambient gradient $\mathbf{g} = (1, 0, 0)$, unprojected steepest-descent direction
$\mathbf{s} = -\mathbf{g}$, and Armijo constant $c = 1 / 2$, $\mathbf{s}$ is a strict ambient
descent direction ($\mathbf{s} \cdot \mathbf{g} < 0$), yet no step size $t > 0$ satisfies the
radially renormalized Armijo inequality. -/
theorem unprojected_armijo_failure_example :
    let V : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    let g : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    let S : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[-1, 0, 0]
    let C : (Unit → EuclideanSpace ℝ (Fin 3)) → ℝ :=
      fun W ↦ (W () 0) + 2 * ((W () 0) - 1) ^ 2
    (∀ i : Unit, ‖V i‖ = 1) ∧
      HasFDerivAt C (∑ i : Unit, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)) V ∧
      (∑ i : Unit, inner ℝ (g i) (S i) < 0) ∧
      ∀ t : ℝ, 0 < t →
        ¬ (C (fun i : Unit ↦ nzd (V i + t • S i)) - C V ≤
            (1 / 2 : ℝ) * (t * ∑ i : Unit, inner ℝ (g i) (S i))) := by
  dsimp only
  let V : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
  let g : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
  let S : Unit → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[-1, 0, 0]
  let L : (Unit → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    ∑ i : Unit, (innerSL ℝ (g i)).comp (ContinuousLinearMap.proj i)
  have hL_apply : ∀ W : Unit → EuclideanSpace ℝ (Fin 3), L W = W () 0 := by
    intro W
    simp [L, g, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead]
  have hLV : L V = 1 := by
    rw [hL_apply]
    simp [V]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    have hsq : ‖V ()‖ ^ 2 = 1 := by
      simp [V, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hnn : 0 ≤ ‖V ()‖ := norm_nonneg _
    nlinarith
  · have hquad := ((L.hasFDerivAt (x := V)).sub_const (1 : ℝ)).pow 2
    rw [hLV] at hquad
    have hsum := (L.hasFDerivAt (x := V)).add (hquad.const_mul (2 : ℝ))
    have hfun : (fun W : Unit → EuclideanSpace ℝ (Fin 3) ↦ (W () 0) + 2 * ((W () 0) - 1) ^ 2) =
        fun W ↦ L W + 2 * (L W - 1) ^ 2 := by
      ext W
      rw [hL_apply]
    rw [hfun]
    refine hsum.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun W ↦ ?_
    simp [L, g]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead]
  · intro t ht harm
    let w : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 0, 0] + t • !₂[-1, 0, 0]
    have hw0 : w 0 = 1 - t := by simp [w]; ring
    have hw1 : w 1 = 0 := by simp [w]
    have hw2 : w 2 = 0 := by simp [w]
    have hnorm_w : ‖w‖ = |1 - t| := by
      have hsq : ‖w‖ ^ 2 = |1 - t| ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hw0, hw1, hw2, sq_abs]
      have hnn1 : 0 ≤ ‖w‖ := norm_nonneg w
      have hnn2 : 0 ≤ |1 - t| := abs_nonneg _
      nlinarith
    have hnzd0 : nzd w 0 = |1 - t|⁻¹ * (1 - t) := by
      rw [nzd_def, PiLp.smul_apply, smul_eq_mul, hnorm_w, hw0]
    have hbase : ((!₂[(1 : ℝ), 0, 0]) 0) + 2 * (((!₂[(1 : ℝ), 0, 0]) 0) - 1) ^ 2 = 1 := by
      simp
    have hdot : ∑ i : Unit, inner ℝ (g i) (S i) = -1 := by
      simp [g, S, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead]
    change (nzd w 0) + 2 * ((nzd w 0) - 1) ^ 2 -
        (((!₂[(1 : ℝ), 0, 0]) 0) + 2 * (((!₂[(1 : ℝ), 0, 0]) 0) - 1) ^ 2) ≤
      (1 / 2 : ℝ) * (t * ∑ i : Unit, inner ℝ (g i) (S i)) at harm
    rw [hbase, hdot, hnzd0] at harm
    rcases lt_trichotomy t 1 with ht_lt | rfl | ht_gt
    · have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
      rw [abs_of_pos h1t, inv_mul_cancel₀ h1t.ne'] at harm
      linarith
    · simp at harm
      norm_num at harm
    · have h1t : 1 - t < 0 := sub_neg.mpr ht_gt
      rw [abs_of_neg h1t, inv_neg, neg_mul, inv_mul_cancel₀ h1t.ne] at harm
      linarith

/-- Equilateral triangle circumradius-squared identity (`ms.tex:555`): for an equilateral triangle
of side length $a > 0$, area $A = \frac{\sqrt{3}}{4} a^2$, and circumradius
$R = \frac{a}{\sqrt{3}}$, we have $R^2 = \frac{4}{3^{3/2}} A$. -/
theorem equilateral_circumradius_sq {a : ℝ} (_ha : 0 < a) :
    let A := Real.sqrt 3 / 4 * a ^ 2
    let R := a / Real.sqrt 3
    R ^ 2 = (4 / (3 : ℝ) ^ ((3 : ℝ) / 2)) * A := by
  dsimp only
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrpow3 : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    have hsplit : ((3 : ℝ) / 2) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow3, div_pow, hsqrt3_sq]
  field_simp [hsqrt3_pos.ne']

/-- Discrepancy witness for Section 6 (`ms.tex:555`): for every $r \ne 0$, the exact radial
projection area Jacobian $(1 + r^2)^{-3/2}$ is strictly less than $1$, whereas the claimed
scaling factor $\sqrt{1 + r^2}$ is strictly greater than $1$, so $(1 + r^2)^{-3/2} \ne
\sqrt{1 + r^2}$. -/
theorem radialProj_area_jacobian_ne_norm_of_ne {r : ℝ} (hr : r ≠ 0) :
    (1 + r ^ 2) ^ (-(3 : ℝ) / 2) < 1 ∧ 1 < Real.sqrt (1 + r ^ 2) ∧
      (1 + r ^ 2) ^ (-(3 : ℝ) / 2) ≠ Real.sqrt (1 + r ^ 2) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hbase : 1 < 1 + r ^ 2 := by linarith
  have hneg_exp : -(3 : ℝ) / 2 < 0 := by norm_num
  have hlt1 : (1 + r ^ 2) ^ (-(3 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hbase hneg_exp
  have hgt1 : 1 < Real.sqrt (1 + r ^ 2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + r ^ 2) := Real.sqrt_lt_sqrt zero_le_one hbase
  exact ⟨hlt1, hgt1, (hlt1.trans hgt1).ne⟩

end Papers.arxiv_2411_17129
