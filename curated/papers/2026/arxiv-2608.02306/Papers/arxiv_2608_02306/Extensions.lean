module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roua Rouatbi, Juan-Esteban Suarez Cardona,
   Ivo F. Sbalzarini, "The Push-Forward Transform for Continuous and Robust Comparison of
   Dynamic Shapes", arXiv:2608.02306 (v1), https://arxiv.org/abs/2608.02306. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.AlessandriniNesi
public import Papers.arxiv_2608_02306.Defs

import PaperLib.LinearAlgebra.End.Projective
import Mathlib.Analysis.Convex.Star
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Diffeomorphism Properties of Radial and Harmonic Deformation Extensions

Formalizes Section 3.1 (Theorem 1) and Appendix A of Rouatbi, Suarez Cardona, and Sbalzarini,
*The Push-Forward Transform for Continuous and Robust Comparison of Dynamic Shapes*
(`arXiv:2608.02306v1`).

## Main declarations
* `Papers.arxiv_2608_02306.zero_mem_of_starConvex_radialFrontier`,
  `mem_shape_iff_norm_lt_radial`, `existsUnique_ray_of_mem_sdiff_zero`: ray decomposition of $S$.
* `Papers.arxiv_2608_02306.det_polarJacobian_radialExtension2D`, `det_fderiv_radialExtension`:
  polar ($\det D\Psi_r = r\,\nu^2$) and Cartesian ($\det D_x\Psi_r = \nu^d$) Jacobian identities.
* `Papers.arxiv_2608_02306.radialInverse`, `isBoundaryDeformationMap_radialBoundaryMap`,
  `radialExtension_diffeomorph_punctured_and_continuous`: punctured diffeomorphism of $\Psi_r$.
* `Papers.arxiv_2608_02306.euc2ToComplex`,
  `harmonicExtension_orientationPreserving_diffeomorph_iff`,
  `harmonicExtension_isC1DiffeomorphOn_iff_det_ne_zero`: planar harmonic closed-disk equivalences.
* `Papers.arxiv_2608_02306.harmonicExtension_orientationReversing_counterexample`,
  `exists_noncircular_ellipse_extension_witness`: orientation-reversing counterexample and witness.

## Source correspondence
* `\label{thm:diffeomorphism_extensions}` (`main.tex:197-222`), `\label{eq:non_deg}`
  (`main.tex:218-220`): `isBoundaryDeformationMap_radialBoundaryMap`,
  `radialExtension_diffeomorph_punctured_and_continuous`,
  `det_fderivWithin_refClosedBall_eq_closedBallJacobianDet`,
  `harmonicExtension_orientationPreserving_diffeomorph_iff`,
  `harmonicExtension_isC1DiffeomorphOn_iff_det_ne_zero`.
* `\label{app:theorem}` (`main.tex:856-885`): `zero_mem_of_starConvex_radialFrontier`,
  `mem_shape_iff_norm_lt_radial`, `existsUnique_ray_of_mem_sdiff_zero`,
  `det_polarJacobian_radialExtension2D`, `det_fderiv_radialExtension`.

## Formalization Notes
In `\label{thm:diffeomorphism_extensions}`(ii) (`main.tex:214-221`), characterizing closed-disk
$C^1$-diffeomorphisms $\Psi_h : \overline{B_r} \to \overline{S}$ by $\det D\Psi_h > 0$ on
$\partial B_r$ omits orientation-preservation; see
`harmonicExtension_orientationPreserving_diffeomorph_iff`,
`harmonicExtension_isC1DiffeomorphOn_iff_det_ne_zero`, and
`harmonicExtension_orientationReversing_counterexample`.
-/

public section
namespace Papers.arxiv_2608_02306

open Filter InnerProductSpace MeasureTheory Metric Real Set SphericalHarmonic Topology
open scoped Laplacian Matrix

/-! ### Star-convex ray decomposition (`\label{app:theorem}`, `main.tex:876-880`) -/

private lemma nonempty_refSphere {d : ℕ} (hd : 1 ≤ d) : (refSphere d).Nonempty :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩,
    mem_refSphere_iff.mpr ((EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one ⟨0, hd⟩)⟩
private lemma unitProj_mem_refSphere {d : ℕ} {x : Euc d} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ refSphere d := by
  rw [mem_refSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
private lemma unitProj_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (x : Euc d) :
    ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]
private lemma ray_mem_frontier_iff {d : ℕ} {S : Set (Euc d)} {ν : Euc d → ℝ}
    (hν_pos : ∀ u ∈ refSphere d, 0 < ν u)
    (hfront : frontier S = radialBoundaryMap ν '' refSphere d) {u : Euc d} (hu : u ∈ refSphere d)
    {t : ℝ} (ht : 0 ≤ t) : t • u ∈ frontier S ↔ t = ν u := by
  refine ⟨fun hmem ↦ ?_, by rintro rfl; rw [hfront]; exact ⟨u, hu, radialBoundaryMap_apply ν u⟩⟩
  rw [hfront] at hmem; rcases hmem with ⟨v, hv, hvu⟩; rw [radialBoundaryMap_apply] at hvu
  have hνv_pos : 0 < ν v := hν_pos v hv
  have ht_eq : ν v = t := by
    simpa [norm_smul, Real.norm_of_nonneg hνv_pos.le, Real.norm_of_nonneg ht,
      mem_refSphere_iff.mp hv, mem_refSphere_iff.mp hu] using congrArg norm hvu
  have hv_eq_u : v = u := (smul_right_inj (ht_eq ▸ hνv_pos).ne').mp (ht_eq ▸ hvu)
  rw [← ht_eq, hv_eq_u]

/-- Any star-convex shape $S \subseteq \mathbb{R}^d$ ($d \ge 1$) with respect to $0$ whose frontier
is parameterized radially over $\partial B_r$ contains $0 \in S$. -/
theorem zero_mem_of_starConvex_radialFrontier {d : ℕ} (hd : 1 ≤ d) {S : Set (Euc d)} {ν : Euc d → ℝ}
    (hstar : StarConvex ℝ (0 : Euc d) S)
    (hfront : frontier S = radialBoundaryMap ν '' refSphere d) : (0 : Euc d) ∈ S := by
  obtain ⟨u, hu⟩ := nonempty_refSphere hd
  have ⟨y, hy⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    simpa [h0] using (hfront ▸ ⟨u, hu, rfl⟩ : radialBoundaryMap ν u ∈ frontier S)
  simpa using hstar hy (a := 1) (b := 0) zero_le_one le_rfl (add_zero 1)
/-- Ray characterization of an open star-convex shape $S \subseteq \mathbb{R}^d$ ($d \ge 1$) and
its closure $\overline{S}$ when $\partial S = \{\nu(u)\,u : u \in \partial B_r\}$ with $\nu > 0$. -/
theorem mem_shape_iff_norm_lt_radial {d : ℕ} (hd : 1 ≤ d) {S : Set (Euc d)} {ν : Euc d → ℝ}
    (hS_open : IsOpen S) (hstar : StarConvex ℝ (0 : Euc d) S) (hν_pos : ∀ u ∈ refSphere d, 0 < ν u)
    (hfront : frontier S = radialBoundaryMap ν '' refSphere d) :
    S = {x : Euc d | x = 0 ∨ ‖x‖ < ν (‖x‖⁻¹ • x)} ∧
      closure S = {x : Euc d | x = 0 ∨ ‖x‖ ≤ ν (‖x‖⁻¹ • x)} := by
  have h0S : (0 : Euc d) ∈ S := zero_mem_of_starConvex_radialFrontier hd hstar hfront
  have hray_in {u : Euc d} (hu : u ∈ refSphere d) {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < ν u) :
      t • u ∈ S := by
    have hcont : Continuous fun s : ℝ ↦ s • u := continuous_id.smul continuous_const
    refine IsPreconnected.subset_left_of_subset_union (s := Set.Icc 0 t) (hS_open.preimage hcont)
      (isClosed_closure.isOpen_compl.preimage hcont)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (subset_closure h1)) (fun s hs ↦ ?_)
      ⟨0, ⟨le_rfl, ht0⟩, by simpa [Set.mem_ofPred_eq] using h0S⟩ isPreconnected_Icc ⟨ht0, le_rfl⟩
    exact (em (s • u ∈ S)).imp id fun hsS hcl ↦ (ray_mem_frontier_iff hν_pos hfront hu hs.1).not.mpr
      (hs.2.trans_lt ht_lt).ne (hS_open.frontier_eq.symm ▸ ⟨hcl, hsS⟩)
  have hray_cl {u : Euc d} (hu : u ∈ refSphere d) {t : ℝ} (ht0 : 0 ≤ t) (htcl : t • u ∈ closure S) :
      t ≤ ν u := by
    by_contra ht_gt; push Not at ht_gt; have hνu_pos : 0 < ν u := hν_pos u hu
    have ht_pos : 0 < t := hνu_pos.trans ht_gt
    have ht_memS : t • u ∈ S := by_contra fun hnotS ↦
      (ray_mem_frontier_iff hν_pos hfront hu ht0).not.mpr ht_gt.ne'
        (hS_open.frontier_eq.symm ▸ ⟨htcl, hnotS⟩)
    have hsmul := hstar ht_memS (a := 1 - ν u / t) (b := ν u / t)
      (sub_nonneg.mpr ((div_le_one ht_pos).mpr ht_gt.le)) (div_nonneg hνu_pos.le ht_pos.le)
      (sub_add_cancel 1 _)
    have hfr := hS_open.frontier_eq ▸ (ray_mem_frontier_iff hν_pos hfront hu hνu_pos.le).mpr rfl
    exact hfr.2 (by simpa [smul_smul, div_mul_cancel₀ _ ht_pos.ne'] using hsmul)
  have hchar {x : Euc d} (hx0 : x ≠ 0) :
      (x ∈ S ↔ ‖x‖ < ν (‖x‖⁻¹ • x)) ∧ (x ∈ closure S ↔ ‖x‖ ≤ ν (‖x‖⁻¹ • x)) := by
    have hu := unitProj_mem_refSphere hx0
    have hx_eq : ‖x‖ • (‖x‖⁻¹ • x) = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x
    refine ⟨⟨fun hxS ↦ lt_of_le_of_ne (hray_cl hu (norm_nonneg x) (hx_eq.symm ▸ subset_closure hxS))
      fun heq ↦ ?_, fun hlt ↦ hx_eq ▸ hray_in hu (norm_nonneg x) hlt⟩,
      ⟨fun hxcl ↦ hray_cl hu (norm_nonneg x) (by rwa [hx_eq]), fun hle ↦ hx_eq ▸
        (lt_or_eq_of_le hle).elim (fun hlt ↦ subset_closure (hray_in hu (norm_nonneg x) hlt))
          fun heq ↦ frontier_subset_closure
            ((ray_mem_frontier_iff hν_pos hfront hu (norm_nonneg x)).mpr heq)⟩⟩
    exact (hS_open.frontier_eq ▸ hx_eq ▸
      (ray_mem_frontier_iff hν_pos hfront hu (norm_nonneg x)).mpr heq).2 hxS
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩ <;> by_cases hx0 : x = 0 <;>
    simp [hx0, h0S, subset_closure h0S, hchar]
/-- Every $x \in S \setminus \{0\}$ in an open star-convex shape $S \subseteq \mathbb{R}^d$
($d \ge 1$) with frontier $\partial S = \{\nu(u)\,u : u \in \partial B_r\}$ ($\nu > 0$) admits a
unique ray representation $x = \rho\,u$ with $u \in \partial B_r$ and $\rho \in (0, \nu(u))$. -/
theorem existsUnique_ray_of_mem_sdiff_zero {d : ℕ} (hd : 1 ≤ d) {S : Set (Euc d)} {ν : Euc d → ℝ}
    (hS_open : IsOpen S) (hstar : StarConvex ℝ (0 : Euc d) S) (hν_pos : ∀ u ∈ refSphere d, 0 < ν u)
    (hfront : frontier S = radialBoundaryMap ν '' refSphere d) {x : Euc d} (hx : x ∈ S \ {0}) :
    ∃! p : ℝ × Euc d, p.2 ∈ refSphere d ∧ p.1 ∈ Set.Ioo 0 (ν p.2) ∧ x = p.1 • p.2 := by
  have hx0 : x ≠ 0 := hx.2
  have hS_eq := (mem_shape_iff_norm_lt_radial hd hS_open hstar hν_pos hfront).1
  have hx_lt := (show x = 0 ∨ _ by simpa [hS_eq] using hx.1).resolve_left hx0
  refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨unitProj_mem_refSphere hx0, ⟨norm_pos_iff.mpr hx0, hx_lt⟩,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x).symm⟩, fun ⟨ρ, u⟩ ⟨hu, hρ, hxu⟩ ↦ ?_⟩
  have hρ_eq : ρ = ‖x‖ := by
    rw [hxu, norm_smul, Real.norm_of_nonneg hρ.1.le, mem_refSphere_iff.mp hu, mul_one]
  exact Prod.ext hρ_eq (by rw [← hρ_eq, hxu, inv_smul_smul₀ hρ.1.ne'])

/-! ### Polar and Cartesian Jacobian identities (`\label{app:theorem}`, `main.tex:860-875`) -/

private lemma det_euc2_linearMap (L : Euc 2 →ₗ[ℝ] Euc 2) : LinearMap.det L =
    L (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 * L (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 -
      L (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 * L (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]; simp [b, LinearMap.toMatrix_apply]

/-- Polar Jacobian determinant of the 2D radial extension: for $\nu_{\mathrm{ang}}$ differentiable
at $\theta$, $\det D_{(r, \theta)}\Psi_r(r, \theta) = r\,\nu_{\mathrm{ang}}(\theta)^2$. -/
theorem det_polarJacobian_radialExtension2D {νAng : ℝ → ℝ} {r θ : ℝ}
    (hν : DifferentiableAt ℝ νAng θ) :
    LinearMap.det (fderiv ℝ (fun p : Euc 2 ↦ radialExtension2DPolar νAng (p 0) (p 1))
      (WithLp.toLp 2 ![r, θ])).toLinearMap = r * νAng θ ^ 2 := by
  let p₀ : Euc 2 := WithLp.toLp 2 ![r, θ]; let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let π₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let π₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp₀1 : π₁ p₀ = θ := rfl
  have hF_eq : ∀ p : Euc 2, radialExtension2DPolar νAng (p 0) (p 1) =
      (π₀ p * νAng (π₁ p)) • (cos (π₁ p) • b 0 + sin (π₁ p) • b 1) := fun p ↦ by
    ext i; fin_cases i <;> simp [radialExtension2DPolar_def, circleParam_zero, circleParam_one,
      π₀, π₁, b]
  have h_ν := (hp₀1.symm ▸ hν.hasDerivAt).comp_hasFDerivAt p₀ π₁.hasFDerivAt
  have h_cos := (hp₀1.symm ▸ hasDerivAt_cos θ).comp_hasFDerivAt p₀ π₁.hasFDerivAt
  have h_sin := (hp₀1.symm ▸ hasDerivAt_sin θ).comp_hasFDerivAt p₀ π₁.hasFDerivAt
  have h_full := ((π₀.hasFDerivAt.mul h_ν).smul
    ((h_cos.smul_const (b 0)).add (h_sin.smul_const (b 1)))).congr_of_eventuallyEq
    (Eventually.of_forall hF_eq)
  set L := (fderiv ℝ (fun p : Euc 2 ↦ radialExtension2DPolar νAng (p 0) (p 1)) p₀).toLinearMap
  have h00 : L (b 0) 0 = νAng θ * cos θ := by simp [L, h_full.fderiv, p₀, b, π₀, π₁, mul_comm]
  have h11 : L (b 1) 1 = r * νAng θ * cos θ + r * deriv νAng θ * sin θ := by
    simp [L, h_full.fderiv, p₀, b, π₀, π₁]
  have h10 : L (b 1) 0 = -(r * νAng θ * sin θ) + r * deriv νAng θ * cos θ := by
    simp [L, h_full.fderiv, p₀, b, π₀, π₁]
  have h01 : L (b 0) 1 = νAng θ * sin θ := by simp [L, h_full.fderiv, p₀, b, π₀, π₁, mul_comm]
  rw [det_euc2_linearMap, h00, h11, h10, h01]
  linear_combination r * νAng θ ^ 2 * cos_sq_add_sin_sq θ
/-- Positivity of the 2D polar Jacobian determinant for $r > 0$ and nonvanishing profile. -/
theorem det_polarJacobian_radialExtension2D_pos {νAng : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hν_ne : νAng θ ≠ 0) (hν : DifferentiableAt ℝ νAng θ) :
    0 < LinearMap.det (fderiv ℝ (fun p : Euc 2 ↦ radialExtension2DPolar νAng (p 0) (p 1))
      (WithLp.toLp 2 ![r, θ])).toLinearMap := by
  rw [det_polarJacobian_radialExtension2D hν]; exact mul_pos hr (sq_pos_of_ne_zero hν_ne)
private lemma contDiffOn_unitProj {d : ℕ} : ContDiffOn ℝ 1 (fun x : Euc d ↦ ‖x‖⁻¹ • x) ({0}ᶜ) :=
  ContDiffOn.smul (fun _ hx ↦ ((contDiffAt_norm ℝ hx).inv
    (norm_ne_zero_iff.mpr hx)).contDiffWithinAt) contDiffOn_id
private lemma contDiffOn_radialFactor {d : ℕ} {ν : Euc d → ℝ}
    (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d)) :
    ContDiffOn ℝ 1 (fun x : Euc d ↦ ν (‖x‖⁻¹ • x)) ({0}ᶜ) :=
  hν_c1.comp contDiffOn_unitProj fun _ hx ↦ unitProj_mem_refSphere hx
private lemma contDiffOn_radialExtension_compl_zero {d : ℕ} {ν : Euc d → ℝ}
    (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d)) : ContDiffOn ℝ 1 (radialExtension ν) ({0}ᶜ) :=
  ((contDiffOn_radialFactor hν_c1).smul contDiffOn_id).congr fun _ hx ↦
    radialExtension_of_ne_zero ν hx
/-- Cartesian Jacobian determinant of the radial extension on $\mathbb{R}^d \setminus \{0\}$: for
$\nu \in C^1(\partial B_r)$ and $x \neq 0$, $\det D_x\Psi_r(x) = \nu(x / \|x\|_2)^d$. -/
theorem det_fderiv_radialExtension {d : ℕ} {ν : Euc d → ℝ} (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d))
    {x : Euc d} (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ (radialExtension ν) x).toLinearMap = ν (‖x‖⁻¹ • x) ^ d := by
  let g : Euc d → ℝ := fun y ↦ ν (‖y‖⁻¹ • y)
  have hg_diff : DifferentiableAt ℝ g x := ((contDiffOn_radialFactor hν_c1).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero
  have heuler : fderiv ℝ g x x = 0 := by
    have h_at : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by simpa using hg_diff.hasFDerivAt
    have h_chain : HasDerivAt (fun t : ℝ ↦ g (t • x)) (fderiv ℝ g x x) 1 := by
      simpa only [Function.comp_def] using
        h_at.comp_hasDerivAt (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x)
    refine h_chain.unique ((hasDerivAt_const (1 : ℝ) (g x)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht; exact congrArg ν (unitProj_smul_pos ht x)
  have hΨ_fderiv : HasFDerivAt (radialExtension ν)
      (g x • ContinuousLinearMap.id ℝ (Euc d) + (fderiv ℝ g x).smulRight x) x := by
    refine ((hg_diff.hasFDerivAt.smul (hasFDerivAt_id x)).congr_of_eventuallyEq ?_).congr_fderiv
      (by ext v; simp)
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact radialExtension_of_ne_zero ν hy
  rw [hΨ_fderiv.fderiv]
  let L : Module.End ℝ (Euc d) := g x • 1 + (fderiv ℝ g x).toLinearMap.smulRight x
  change LinearMap.det L = g x ^ d
  have hd_ne : d ≠ 0 := by rintro rfl; exact hx (Subsingleton.elim x 0)
  by_cases hg0 : g x = 0
  · rw [hg0, zero_pow hd_ne]; by_contra hdet
    exact hx ((LinearMap.equivOfDetNeZero L hdet).injective (by simp [L, hg0, heuler]))
  · have hL_fac : L = g x • (1 + ((g x)⁻¹ • (fderiv ℝ g x).toLinearMap).smulRight x) := by
      ext v; simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
      change (g x • v + (fderiv ℝ g x) v • x) _ = (g x • (v + ((g x)⁻¹ * (fderiv ℝ g x) v) • x)) _
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hg0]
    rw [hL_fac, LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin,
      LinearMap.det_one_add_smulRight]; simp [heuler]
/-- Strict positivity of $\det D_x\Psi_r(x)$ on $\mathbb{R}^d \setminus \{0\}$ when $\nu > 0$. -/
theorem det_fderiv_radialExtension_pos {d : ℕ} {ν : Euc d → ℝ}
    (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d)) (hν_pos : ∀ u ∈ refSphere d, 0 < ν u) {x : Euc d}
    (hx : x ≠ 0) : 0 < LinearMap.det (fderiv ℝ (radialExtension ν) x).toLinearMap := by
  rw [det_fderiv_radialExtension hν_c1 hx]; exact pow_pos (hν_pos _ (unitProj_mem_refSphere hx)) d

/-! ### Punctured $C^1$-diffeomorphism and continuous extension of $\Psi_r$ (`main.tex:200-213`) -/

private lemma isC1DiffeomorphOn_of_invOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {U : Set E} {V : Set F}
    (hinv : InvOn g f U V) (hfU : MapsTo f U V) (hgV : MapsTo g V U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g V) : IsC1DiffeomorphOn f U V :=
  let hbij := hinv.bijOn hfU hgV
  isC1DiffeomorphOn_iff.mpr ⟨hbij, hf, hg.congr fun _ hy ↦
    hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (hgV hy)
      ((hbij.invOn_invFunOn.2 hy).trans (hinv.2 hy).symm)⟩
/-- Explicit inverse of $\Psi_r$, mapping $0 \mapsto 0$ and $y \neq 0$ to $\nu(y/\|y\|_2)^{-1}y$. -/
noncomputable def radialInverse {d : ℕ} (ν : Euc d → ℝ) (y : Euc d) : Euc d :=
  if y = 0 then 0 else (ν (‖y‖⁻¹ • y))⁻¹ • y
theorem radialInverse_def {d : ℕ} (ν : Euc d → ℝ) (y : Euc d) :
    radialInverse ν y = if y = 0 then 0 else (ν (‖y‖⁻¹ • y))⁻¹ • y := by rfl
@[simp, grind =] theorem radialInverse_zero {d : ℕ} (ν : Euc d → ℝ) :
    radialInverse ν (0 : Euc d) = 0 := by simp [radialInverse]
theorem radialInverse_of_ne_zero {d : ℕ} (ν : Euc d → ℝ) {y : Euc d} (hy : y ≠ 0) :
    radialInverse ν y = (ν (‖y‖⁻¹ • y))⁻¹ • y := by simp [radialInverse, hy]
private lemma radialInverse_eq {d : ℕ} (ν : Euc d → ℝ) : radialInverse ν = radialExtension ν⁻¹ :=
  funext fun y ↦ by
    by_cases hy : y = 0 <;> simp [hy, radialInverse_of_ne_zero, radialExtension_of_ne_zero]
private lemma radialInverse_radialExtension {d : ℕ} {ν : Euc d → ℝ}
    (hν_pos : ∀ u ∈ refSphere d, 0 < ν u) (x : Euc d) :
    radialInverse ν (radialExtension ν x) = x := by
  by_cases hx : x = 0; · simp [hx]
  have hpos := hν_pos _ (unitProj_mem_refSphere hx)
  rw [radialExtension_of_ne_zero ν hx, radialInverse_of_ne_zero ν (smul_ne_zero hpos.ne' hx),
    unitProj_smul_pos hpos x, inv_smul_smul₀ hpos.ne']
/-- When $\nu \in C^1(\partial B_r)$ is strictly positive and parameterizes $\partial S$, the radial
boundary map $\psi_S(u) = \nu(u)\,u$ is a $C^1$ boundary deformation map. -/
theorem isBoundaryDeformationMap_radialBoundaryMap {d : ℕ} {bdyS : Set (Euc d)} {ν : Euc d → ℝ}
    (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d)) (hν_pos : ∀ u ∈ refSphere d, 0 < ν u)
    (hbdy : bdyS = radialBoundaryMap ν '' refSphere d) :
    IsBoundaryDeformationMap (refSphere d) bdyS (radialBoundaryMap ν) := by
  have hbdy_ne : bdyS ⊆ ({0} : Set (Euc d))ᶜ := by
    rw [hbdy]; rintro _ ⟨u, hu, rfl⟩; rw [mem_compl_singleton_iff, radialBoundaryMap_apply]
    exact smul_ne_zero (hν_pos u hu).ne' fun h0 ↦ by simpa [h0] using mem_refSphere_iff.mp hu
  refine isBoundaryDeformationMap_iff.mpr (isC1DiffeomorphOn_of_invOn
    (g := fun y : Euc d ↦ ‖y‖⁻¹ • y) ⟨fun u hu ↦ ?_, fun y hy ↦ ?_⟩
    (fun u hu ↦ hbdy ▸ ⟨u, hu, rfl⟩) (fun y hy ↦ unitProj_mem_refSphere (hbdy_ne hy))
    ((hν_c1.smul contDiffOn_id).congr fun u _ ↦ radialBoundaryMap_apply ν u)
    (contDiffOn_unitProj.mono hbdy_ne))
  · simp [radialBoundaryMap_apply, unitProj_smul_pos (hν_pos u hu) u, mem_refSphere_iff.mp hu]
  · rw [hbdy] at hy; rcases hy with ⟨u, hu, rfl⟩
    simp [radialBoundaryMap_apply, unitProj_smul_pos (hν_pos u hu) u, mem_refSphere_iff.mp hu]
/-- For an open star-convex $S \subseteq \mathbb{R}^d$ ($d \ge 1$) with radial frontier
$\partial S = \{\nu(u)\,u : u \in \partial B_r\}$, $\nu \in C^1(\partial B_r)$, and $\nu > 0$,
$\Psi_r$ is a $C^1$-diffeomorphism $\overline{B_r}\setminus\{0\} \to \overline{S}\setminus\{0\}$,
bijective on $B_r\setminus\{0\}$ and $\overline{B_r}$, and continuous with $\Psi_r(0) = 0$. -/
theorem radialExtension_diffeomorph_punctured_and_continuous {d : ℕ} (hd : 1 ≤ d)
    {S : Set (Euc d)} {ν : Euc d → ℝ} (hS_open : IsOpen S) (hstar : StarConvex ℝ (0 : Euc d) S)
    (hν_c1 : ContDiffOn ℝ 1 ν (refSphere d)) (hν_pos : ∀ u ∈ refSphere d, 0 < ν u)
    (hfront : frontier S = radialBoundaryMap ν '' refSphere d) :
    IsC1DiffeomorphOn (radialExtension ν) (refClosedBall d \ {0}) (closure S \ {0}) ∧
      BijOn (radialExtension ν) (refBall d \ {0}) (S \ {0}) ∧
      BijOn (radialExtension ν) (refClosedBall d) (closure S) ∧
      ContinuousOn (radialExtension ν) (refClosedBall d) ∧ radialExtension ν 0 = 0 := by
  obtain ⟨hS_eq, hcl_eq⟩ := mem_shape_iff_norm_lt_radial hd hS_open hstar hν_pos hfront
  have hrinv : ∀ y, radialExtension ν (radialInverse ν y) = y := fun y ↦ by
    simpa [radialInverse_eq] using
      radialInverse_radialExtension (ν := ν⁻¹) (fun u hu ↦ inv_pos.mpr (hν_pos u hu)) y
  have hbij_iff {U V : Set (Euc d)} (hiff : ∀ x, x ∈ U ↔ radialExtension ν x ∈ V) :
      InvOn (radialInverse ν) (radialExtension ν) U V ∧
        MapsTo (radialExtension ν) U V ∧ MapsTo (radialInverse ν) V U :=
    ⟨⟨fun x _ ↦ radialInverse_radialExtension hν_pos x, fun y _ ↦ hrinv y⟩,
      fun x hx ↦ (hiff x).mp hx, fun y hy ↦ (hiff _).mpr (by rwa [hrinv y])⟩
  have hext_ne {x : Euc d} (hx : x ≠ 0) : radialExtension ν x ≠ 0 ∧
      ‖radialExtension ν x‖ = ν (‖x‖⁻¹ • x) * ‖x‖ ∧
      ‖radialExtension ν x‖⁻¹ • radialExtension ν x = ‖x‖⁻¹ • x := by
    have hpos := hν_pos _ (unitProj_mem_refSphere hx); rw [radialExtension_of_ne_zero ν hx]
    exact ⟨smul_ne_zero hpos.ne' hx, by rw [norm_smul, Real.norm_of_nonneg hpos.le],
      unitProj_smul_pos hpos x⟩
  have hcb_iff : ∀ x, x ∈ refClosedBall d \ {0} ↔ radialExtension ν x ∈ closure S \ {0} := by
    intro x; by_cases hx : x = 0; · simp [hx]
    obtain ⟨hne, hn, hu⟩ := hext_ne hx; have hpos := hν_pos _ (unitProj_mem_refSphere hx)
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hx, hne, not_false_eq_true, and_true,
      mem_refClosedBall_iff, hcl_eq, Set.mem_ofPred_eq, false_or]; rw [hu, hn]
    exact ⟨mul_le_of_le_one_right hpos.le, fun h ↦ le_of_mul_le_mul_left (by simpa using h) hpos⟩
  have hb_iff : ∀ x, x ∈ refBall d \ {0} ↔ radialExtension ν x ∈ S \ {0} := by
    intro x; by_cases hx : x = 0; · simp [hx]
    obtain ⟨hne, hn, hu⟩ := hext_ne hx; have hpos := hν_pos _ (unitProj_mem_refSphere hx)
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hx, hne, not_false_eq_true, and_true,
      mem_refBall_iff, hS_eq, Set.mem_ofPred_eq, false_or]; rw [hu, hn]
    exact ⟨mul_lt_of_lt_one_right hpos, fun h ↦ lt_of_mul_lt_mul_left (by simpa using h) hpos.le⟩
  have h0_cl := subset_closure (zero_mem_of_starConvex_radialFrontier hd hstar hfront)
  have hcb0_iff : ∀ x, x ∈ refClosedBall d ↔ radialExtension ν x ∈ closure S := fun x ↦ by
    by_cases hx : x = 0; · simp [hx, mem_refClosedBall_iff, h0_cl]
    simpa [hx, (hext_ne hx).1] using hcb_iff x
  obtain ⟨hinv_cb, hm_cb, hmi_cb⟩ := hbij_iff hcb_iff
  obtain ⟨hinv_b, hm_b, hmi_b⟩ := hbij_iff hb_iff
  obtain ⟨hinv_cb0, hm_cb0, hmi_cb0⟩ := hbij_iff hcb0_iff
  have hdiffeo := isC1DiffeomorphOn_of_invOn hinv_cb hm_cb hmi_cb
    ((contDiffOn_radialExtension_compl_zero hν_c1).mono fun _ hx ↦ hx.2)
    (radialInverse_eq ν ▸ (contDiffOn_radialExtension_compl_zero
      (hν_c1.inv fun u hu ↦ (hν_pos u hu).ne')).mono fun _ hy ↦ hy.2)
  refine ⟨hdiffeo, hinv_b.bijOn hm_b hmi_b, hinv_cb0.bijOn hm_cb0 hmi_cb0, fun x _ ↦ ?_,
    radialExtension_zero ν⟩
  by_cases hx0 : x = 0
  · subst hx0; refine ContinuousAt.continuousWithinAt ?_; rw [ContinuousAt, radialExtension_zero]
    obtain ⟨C, hC⟩ := (show IsCompact (refSphere d) from refSphere_def d ▸
      isCompact_sphere (0 : Euc d) 1).exists_bound_of_continuousOn hν_c1.continuousOn
    refine squeeze_zero_norm (fun y : Euc d ↦ ?_)
      (by simpa using tendsto_norm_zero.const_mul (max C 0))
    by_cases hy0 : y = 0; · simp [hy0]
    rw [radialExtension_of_ne_zero ν hy0, norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hC _ (unitProj_mem_refSphere hy0)).trans (le_max_left C 0)) (norm_nonneg y)
  · exact ((contDiffOn_radialExtension_compl_zero hν_c1).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hx0)).continuousWithinAt

/-! ### Isometric bridge $\mathbb{R}^2 \simeq_{\mathbb{R}} \mathbb{C}$ and harmonic extensions -/

private lemma norm_sq_euc2 (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Canonical $\mathbb{R}$-linear isometric equivalence $\mathbb{R}^2 \simeq_{\mathbb{R}}
\mathbb{C}$ sending $(x_0, x_1) \mapsto x_0 + i\,x_1$. -/
noncomputable def euc2ToComplex : Euc 2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' x y := Complex.ext (by simp) (by simp)
  map_smul' c x := Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := Complex.ext (by simp) (by simp)
  norm_map' x := by simp [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, sq]
@[simp, grind =] theorem euc2ToComplex_apply_re (x : Euc 2) : (euc2ToComplex x).re = x 0 := by rfl
@[simp, grind =] theorem euc2ToComplex_apply_im (x : Euc 2) : (euc2ToComplex x).im = x 1 := by rfl
@[simp, grind =] theorem euc2ToComplex_symm_apply_zero (z : ℂ) :
    euc2ToComplex.symm z 0 = z.re := by rfl
@[simp, grind =] theorem euc2ToComplex_symm_apply_one (z : ℂ) :
    euc2ToComplex.symm z 1 = z.im := by rfl
/-- `euc2ToComplex` maps `refBall 2`, `refClosedBall 2`, and `refSphere 2` onto the unit open disk,
closed disk, and unit circle in $\mathbb{C}$. -/
theorem euc2ToComplex_image_refDomains :
    euc2ToComplex '' refBall 2 = Metric.ball (0 : ℂ) 1 ∧
      euc2ToComplex '' refClosedBall 2 = Metric.closedBall (0 : ℂ) 1 ∧
      euc2ToComplex '' refSphere 2 = Metric.sphere (0 : ℂ) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext z <;> refine ⟨by rintro ⟨x, hx, rfl⟩; simpa [mem_refBall_iff,
    mem_refClosedBall_iff, mem_refSphere_iff] using hx, fun hz ↦ ⟨euc2ToComplex.symm z,
    by simpa [mem_refBall_iff, mem_refClosedBall_iff, mem_refSphere_iff] using hz,
    euc2ToComplex.apply_symm_apply z⟩⟩

private lemma uniqueDiffOn_refClosedBall2 : UniqueDiffOn ℝ (refClosedBall 2) :=
  refClosedBall_def 2 ▸ uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) 1)
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
private lemma uniqueDiffOn_complexClosedBall : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
    ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
/-- Conjugating a $C^1(\overline{B_r})$ planar map $\Psi$ by `euc2ToComplex` preserves its
closed-disk Jacobian determinant. -/
theorem det_fderivWithin_refClosedBall_eq_closedBallJacobianDet {Ψ : Euc 2 → Euc 2}
    (hΨ : ContDiffOn ℝ 1 Ψ (refClosedBall 2)) {x : Euc 2} (hx : x ∈ refClosedBall 2) :
    LinearMap.det (fderivWithin ℝ Ψ (refClosedBall 2) x).toLinearMap =
      Complex.closedBallJacobianDet (euc2ToComplex ∘ Ψ ∘ euc2ToComplex.symm) (euc2ToComplex x) := by
  let e : Euc 2 ≃L[ℝ] ℂ := euc2ToComplex.toContinuousLinearEquiv; let z : ℂ := euc2ToComplex x
  have hz : z ∈ closedBall (0 : ℂ) 1 := by simpa [z, mem_refClosedBall_iff] using hx
  have hmaps : MapsTo e.symm (closedBall (0 : ℂ) 1) (refClosedBall 2) := fun w hw ↦ by
    simpa [e, mem_refClosedBall_iff] using hw
  have hΨz : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (refClosedBall 2) x) (refClosedBall 2)
      (e.symm z) := (euc2ToComplex.symm_apply_apply x).symm ▸
        (hΨ.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hcomp := (e : Euc 2 →L[ℝ] ℂ).hasFDerivAt.comp_hasFDerivWithinAt z
    (hΨz.comp z (e.symm : ℂ →L[ℝ] Euc 2).hasFDerivAt.hasFDerivWithinAt hmaps)
  have hf_eq : fderivWithin ℝ (euc2ToComplex ∘ Ψ ∘ euc2ToComplex.symm) (closedBall (0 : ℂ) 1) z =
      (e : Euc 2 →L[ℝ] ℂ).comp ((fderivWithin ℝ Ψ (refClosedBall 2) x).comp
        (e.symm : ℂ →L[ℝ] Euc 2)) := hcomp.fderivWithin (uniqueDiffOn_complexClosedBall z hz)
  rw [Complex.closedBallJacobianDet_apply, hf_eq]
  exact (LinearMap.det_conj (fderivWithin ℝ Ψ (refClosedBall 2) x).toLinearMap e.toLinearEquiv).symm
/-- Conjugation by `euc2ToComplex` carries `IsHarmonicExtension ψ Ψ` on `refBall 2` to
`HarmonicOnNhd` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_complex_of_isHarmonicExtension {ψ Ψ : Euc 2 → Euc 2}
    (hΨ : IsHarmonicExtension ψ Ψ) :
    HarmonicOnNhd (euc2ToComplex ∘ Ψ ∘ euc2ToComplex.symm) (ball (0 : ℂ) 1) := by
  have hC2 := (isHarmonicExtension_iff.mp hΨ).1; have hΔ := (isHarmonicExtension_iff.mp hΨ).2.2.1
  have hopen_ref : IsOpen (refBall 2) := refBall_def 2 ▸ isOpen_ball
  have hmem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : euc2ToComplex.symm w ∈ refBall 2 := by
    simpa [mem_refBall_iff] using hw
  intro z hz; refine ⟨euc2ToComplex.contDiff.contDiffAt.comp z ((hC2.contDiffAt
    (hopen_ref.mem_nhds (hmem hz))).comp z euc2ToComplex.symm.contDiff.contDiffAt), ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  change Δ ((euc2ToComplex ∘ Ψ) ∘ euc2ToComplex.symm) w = 0
  rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right euc2ToComplex.symm
    (euc2ToComplex ∘ Ψ)) w]
  change Δ (euc2ToComplex.toContinuousLinearMap ∘ Ψ) (euc2ToComplex.symm w) = 0
  rw [(hC2.contDiffAt (hopen_ref.mem_nhds (hmem hw))).laplacian_CLM_comp_left]
  simp [hΔ _ (hmem hw)]
private lemma isC1DiffeomorphOn_conj_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {Ψ : E → E} {U V : Set E}
    (h : IsC1DiffeomorphOn Ψ U V) : IsC1DiffeomorphOn (e ∘ Ψ ∘ e.symm) (e '' U) (e '' V) := by
  rcases isC1DiffeomorphOn_iff.mp h with ⟨hbij, hΨ_c1, hinv_c1⟩
  have hmU : MapsTo e.symm (e '' U) U := by rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hmV : MapsTo e.symm (e '' V) V := by rintro _ ⟨y, hy, rfl⟩; simpa using hy
  refine isC1DiffeomorphOn_of_invOn (g := e ∘ Function.invFunOn Ψ U ∘ e.symm)
    ⟨fun z hz ↦ by simp [hbij.invOn_invFunOn.1 (hmU hz)],
      fun w hw ↦ by simp [hbij.invOn_invFunOn.2 (hmV hw)]⟩
    (fun z hz ↦ ⟨Ψ (e.symm z), hbij.mapsTo (hmU hz), rfl⟩)
    (fun w hw ↦ ⟨_, hbij.surjOn.mapsTo_invFunOn (hmV hw), rfl⟩)
    (e.contDiff.comp_contDiffOn (hΨ_c1.comp e.symm.contDiff.contDiffOn hmU))
    (e.contDiff.comp_contDiffOn (hinv_c1.comp e.symm.contDiff.contDiffOn hmV))
/-- Conjugation by `euc2ToComplex` identifies `IsC1DiffeomorphOn` from `refClosedBall 2` onto
`closure S` with `Complex.IsClosedBallC1DiffeomorphOn`. -/
theorem isC1DiffeomorphOn_iff_isClosedBallC1DiffeomorphOn {Ψ : Euc 2 → Euc 2} {S : Set (Euc 2)} :
    IsC1DiffeomorphOn Ψ (refClosedBall 2) (closure S) ↔
      Complex.IsClosedBallC1DiffeomorphOn (euc2ToComplex ∘ Ψ ∘ euc2ToComplex.symm)
        (euc2ToComplex '' S) := by
  let e : Euc 2 ≃L[ℝ] ℂ := euc2ToComplex.toContinuousLinearEquiv
  have hcb_eq : e '' refClosedBall 2 = closedBall (0 : ℂ) 1 := euc2ToComplex_image_refDomains.2.1
  have hcl_eq : e '' closure S = closure (euc2ToComplex '' S) :=
    euc2ToComplex.toHomeomorph.image_closure S
  refine ⟨fun h ↦ Complex.isClosedBallC1DiffeomorphOn_iff.mpr (by
      have he := isC1DiffeomorphOn_conj_cle e h
      rwa [hcb_eq, hcl_eq, isC1DiffeomorphOn_iff] at he), fun h ↦ ?_⟩
  have he := isC1DiffeomorphOn_conj_cle e.symm
    (isC1DiffeomorphOn_iff.mpr (Complex.isClosedBallC1DiffeomorphOn_iff.mp h))
  rw [← hcb_eq, ← hcl_eq, ← image_comp, ← image_comp] at he; simpa [Function.comp_def, e] using he
private lemma bijOn_sphere_complex_of_boundaryDeformationMap {S : Set (Euc 2)}
    {ψ Ψh : Euc 2 → Euc 2} (hψ : IsBoundaryDeformationMap (refSphere 2) (frontier S) ψ)
    (hΨ_harm : IsHarmonicExtension ψ Ψh) :
    BijOn (euc2ToComplex ∘ Ψh ∘ euc2ToComplex.symm) (sphere (0 : ℂ) 1)
      (frontier (euc2ToComplex '' S)) := by
  have hbij_ψ := (isC1DiffeomorphOn_iff.mp (isC1DiffeomorphOn_conj_cle
    euc2ToComplex.toContinuousLinearEquiv (isBoundaryDeformationMap_iff.mp hψ))).1
  rw [show (euc2ToComplex.toContinuousLinearEquiv : Euc 2 → ℂ) '' refSphere 2 =
    sphere (0 : ℂ) 1 from euc2ToComplex_image_refDomains.2.2,
    show (euc2ToComplex.toContinuousLinearEquiv : Euc 2 → ℂ) '' frontier S =
      frontier (euc2ToComplex '' S) from euc2ToComplex.toHomeomorph.image_frontier S] at hbij_ψ
  exact hbij_ψ.congr fun z hz ↦ congrArg euc2ToComplex <|
    ((isHarmonicExtension_iff.mp hΨ_harm).2.2.2 (by simpa [mem_refSphere_iff] using hz)).symm
private lemma contDiffOn_complex_of_refClosedBall {Ψh : Euc 2 → Euc 2}
    (hΨ_c1 : ContDiffOn ℝ 1 Ψh (refClosedBall 2)) :
    ContDiffOn ℝ 1 (euc2ToComplex ∘ Ψh ∘ euc2ToComplex.symm) (closedBall (0 : ℂ) 1) :=
  euc2ToComplex.contDiff.comp_contDiffOn (hΨ_c1.comp euc2ToComplex.symm.contDiff.contDiffOn
    fun _ hz ↦ by simpa [mem_refClosedBall_iff] using hz)
private lemma forall_sphere_det_iff_complex {Ψh : Euc 2 → Euc 2}
    (hΨ_c1 : ContDiffOn ℝ 1 Ψh (refClosedBall 2)) (P : ℝ → Prop) :
    (∀ x ∈ refSphere 2, P (LinearMap.det (fderivWithin ℝ Ψh (refClosedBall 2) x).toLinearMap)) ↔
      ∀ z ∈ sphere (0 : ℂ) 1,
        P (Complex.closedBallJacobianDet (euc2ToComplex ∘ Ψh ∘ euc2ToComplex.symm) z) := by
  refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx : euc2ToComplex.symm z ∈ refSphere 2 := by simpa [mem_refSphere_iff] using hz
    have heq := det_fderivWithin_refClosedBall_eq_closedBallJacobianDet hΨ_c1
      (mem_refClosedBall_iff.mpr (le_of_eq (mem_refSphere_iff.mp hx)))
    rw [euc2ToComplex.apply_symm_apply] at heq; exact heq ▸ h _ hx
  · rw [det_fderivWithin_refClosedBall_eq_closedBallJacobianDet hΨ_c1
      (mem_refClosedBall_iff.mpr (le_of_eq (mem_refSphere_iff.mp hx)))]
    exact h (euc2ToComplex x) (by simpa [mem_refSphere_iff] using hx)
/-- For an open bounded planar shape $S \subseteq \mathbb{R}^2$, boundary deformation map
$\psi_S : \partial B_r \to \partial S$, and harmonic extension
$\Psi_h \in C^2(B_r; \mathbb{R}^2) \cap C^1(\overline{B_r}; \mathbb{R}^2)$, $\Psi_h$ is an
orientation-preserving $C^1$-diffeomorphism $\overline{B_r} \to \overline{S}$ iff $\det D\Psi_h > 0$
everywhere on $\partial B_r$. -/
theorem harmonicExtension_orientationPreserving_diffeomorph_iff {S : Set (Euc 2)}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) {ψ Ψh : Euc 2 → Euc 2}
    (hψ : IsBoundaryDeformationMap (refSphere 2) (frontier S) ψ)
    (hΨ_harm : IsHarmonicExtension ψ Ψh) (hΨ_c1 : ContDiffOn ℝ 1 Ψh (refClosedBall 2)) :
    IsOrientationPreservingC1DiffeomorphOn Ψh (refClosedBall 2) (closure S) ↔
      ∀ x ∈ refSphere 2, 0 < LinearMap.det (fderivWithin ℝ Ψh (refClosedBall 2) x).toLinearMap := by
  refine ⟨fun h x hx ↦ (isOrientationPreservingC1DiffeomorphOn_iff.mp h).2 x
    (mem_refClosedBall_iff.mpr (le_of_eq (mem_refSphere_iff.mp hx))), fun hdet_sph ↦ ?_⟩
  have hSc_open : IsOpen (euc2ToComplex '' S) := euc2ToComplex.toHomeomorph.isOpenMap S hS_open
  obtain ⟨hdet_cb, -, hsp, -⟩ := Complex.alessandrini_nesi_closedBall_diffeomorph hSc_open
    (euc2ToComplex.lipschitzWith.isBounded_image hS_bdd)
    (harmonicOnNhd_complex_of_isHarmonicExtension hΨ_harm)
    (contDiffOn_complex_of_refClosedBall hΨ_c1)
    (bijOn_sphere_complex_of_boundaryDeformationMap hψ hΨ_harm)
    ((forall_sphere_det_iff_complex hΨ_c1 (0 < ·)).mp hdet_sph)
  refine isOrientationPreservingC1DiffeomorphOn_iff.mpr
    ⟨isC1DiffeomorphOn_iff_isClosedBallC1DiffeomorphOn.mpr
      (Complex.isSensePreservingClosedBallC1DiffeomorphOn_iff.mp hsp).1, fun x hx ↦ ?_⟩
  rw [det_fderivWithin_refClosedBall_eq_closedBallJacobianDet hΨ_c1 hx]
  exact hdet_cb (euc2ToComplex x) (by simpa [mem_refClosedBall_iff] using hx)
/-- Without an orientation restriction, a planar harmonic extension
$\Psi_h \in C^2(B_r; \mathbb{R}^2) \cap C^1(\overline{B_r}; \mathbb{R}^2)$ of a boundary
deformation map $\psi_S : \partial B_r \to \partial S$ onto the frontier of an open bounded shape
$S \subseteq \mathbb{R}^2$ is a $C^1$-diffeomorphism $\overline{B_r} \to \overline{S}$ iff
$\det D\Psi_h \neq 0$ everywhere on $\partial B_r$. -/
theorem harmonicExtension_isC1DiffeomorphOn_iff_det_ne_zero {S : Set (Euc 2)}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) {ψ Ψh : Euc 2 → Euc 2}
    (hψ : IsBoundaryDeformationMap (refSphere 2) (frontier S) ψ)
    (hΨ_harm : IsHarmonicExtension ψ Ψh) (hΨ_c1 : ContDiffOn ℝ 1 Ψh (refClosedBall 2)) :
    IsC1DiffeomorphOn Ψh (refClosedBall 2) (closure S) ↔
      ∀ x ∈ refSphere 2, LinearMap.det (fderivWithin ℝ Ψh (refClosedBall 2) x).toLinearMap ≠ 0 := by
  have hSc_open : IsOpen (euc2ToComplex '' S) := euc2ToComplex.toHomeomorph.isOpenMap S hS_open
  rw [isC1DiffeomorphOn_iff_isClosedBallC1DiffeomorphOn,
    Complex.isClosedBallC1DiffeomorphOn_iff_det_ne_zero_sphere hSc_open
      (euc2ToComplex.lipschitzWith.isBounded_image hS_bdd)
      (harmonicOnNhd_complex_of_isHarmonicExtension hΨ_harm)
      (contDiffOn_complex_of_refClosedBall hΨ_c1)
      (bijOn_sphere_complex_of_boundaryDeformationMap hψ hΨ_harm),
    forall_sphere_det_iff_complex hΨ_c1 (· ≠ 0)]

/-! ### Orientation-reversing harmonic counterexample and non-circular ellipse witness -/

private noncomputable def planarDiagCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Euc 2 ≃L[ℝ] Euc 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := WithLp.toLp 2 ![a * x 0, b * x 1]
      map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm]
      invFun y := WithLp.toLp 2 ![a⁻¹ * y 0, b⁻¹ * y 1]
      left_inv x := by
        ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ hb]
      right_inv y := by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ hb] }
@[simp] private lemma planarDiagCLE_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : Euc 2) :
    planarDiagCLE a b ha hb x = WithLp.toLp 2 ![a * x 0, b * x 1] := by rfl
@[simp] private lemma planarDiagCLE_symm_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (y : Euc 2) :
    (planarDiagCLE a b ha hb).symm y = WithLp.toLp 2 ![a⁻¹ * y 0, b⁻¹ * y 1] := by rfl
private lemma det_fderivWithin_planarDiagCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) {x : Euc 2}
    (hx : x ∈ refClosedBall 2) :
    LinearMap.det (fderivWithin ℝ (planarDiagCLE a b ha hb) (refClosedBall 2) x).toLinearMap =
      a * b := by
  let T : Euc 2 →L[ℝ] Euc 2 := planarDiagCLE a b ha hb
  change LinearMap.det (fderivWithin ℝ T (refClosedBall 2) x).toLinearMap = a * b
  rw [T.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_refClosedBall2 x hx),
    det_euc2_linearMap]; simp [T]
private lemma isHarmonicExtension_planarDiagCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsHarmonicExtension (planarDiagCLE a b ha hb) (planarDiagCLE a b ha hb) := by
  let T : Euc 2 →L[ℝ] Euc 2 := planarDiagCLE a b ha hb
  refine isHarmonicExtension_iff.mpr ⟨T.contDiff.contDiffOn, T.continuous.continuousOn,
    fun x _ ↦ ?_, Set.eqOn_refl _ _⟩
  change Δ (fun y : Euc 2 ↦ T y) x = 0
  rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun y : Euc 2 ↦ T y) = fun _ ↦ T from
    funext fun _ ↦ T.fderiv, fderiv_const_apply, map_zero]
private lemma isC1DiffeomorphOn_cle (T : Euc 2 ≃L[ℝ] Euc 2) {U V : Set (Euc 2)}
    (hV : V = T '' U) : IsC1DiffeomorphOn T U V :=
  isC1DiffeomorphOn_of_invOn ⟨fun x _ ↦ T.symm_apply_apply x, fun y _ ↦ T.apply_symm_apply y⟩
    (fun x hx ↦ hV ▸ ⟨x, hx, rfl⟩)
    (by rintro _ hy; rw [hV] at hy; rcases hy with ⟨x, hx, rfl⟩; simpa using hx)
    T.contDiff.contDiffOn T.symm.contDiff.contDiffOn
private lemma cle_refBall_domain_props (T : Euc 2 ≃L[ℝ] Euc 2) {S : Set (Euc 2)}
    (hS : S = T.symm ⁻¹' refBall 2) :
    IsOpen S ∧ closure S = T.symm ⁻¹' refClosedBall 2 ∧ frontier S = T.symm ⁻¹' refSphere 2 ∧
      IsBoundaryDeformationMap (refSphere 2) (frontier S) T ∧
      IsC1DiffeomorphOn T (refClosedBall 2) (closure S) := by
  let h : Euc 2 ≃ₜ Euc 2 := T.symm.toHomeomorph
  have hcl : closure S = T.symm ⁻¹' refClosedBall 2 := by
    rw [hS, show (T.symm : Euc 2 → Euc 2) = h from rfl, ← h.preimage_closure, refBall_def,
      closure_ball (0 : Euc 2) one_ne_zero, ← refClosedBall_def]
  have hfr : frontier S = T.symm ⁻¹' refSphere 2 := by
    rw [hS, show (T.symm : Euc 2 → Euc 2) = h from rfl, ← h.preimage_frontier, refBall_def,
      frontier_ball (0 : Euc 2) one_ne_zero, ← refSphere_def]
  exact ⟨hS ▸ (refBall_def 2 ▸ isOpen_ball).preimage T.symm.continuous, hcl, hfr,
    isBoundaryDeformationMap_iff.mpr (isC1DiffeomorphOn_cle T
      (hfr.trans (T.image_eq_preimage_symm _).symm)),
    isC1DiffeomorphOn_cle T (hcl.trans (T.image_eq_preimage_symm _).symm)⟩
/-- Smooth level-set function $L_S(x) = \frac{1}{4} - \|x\|_2^2$ cutting out $B(0, 1/2)$. -/
noncomputable def halfDiskLevelSet (x : Euc 2) : ℝ := (1 / 4 : ℝ) - ‖x‖ ^ 2
theorem halfDiskLevelSet_def (x : Euc 2) : halfDiskLevelSet x = (1 / 4 : ℝ) - ‖x‖ ^ 2 := by rfl
/-- Orientation-reversing planar harmonic reflection $\Psi_h(x) = (\frac{1}{2} x_0, -\frac{1}{2}
x_1)$ scaling the unit disk onto $B(0, 1/2)$. -/
noncomputable def harmonicHalfReflection (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, -(1 / 2 : ℝ) * x 1]
theorem harmonicHalfReflection_def (x : Euc 2) :
    harmonicHalfReflection x = WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, -(1 / 2 : ℝ) * x 1] := by rfl
/-- On $\Omega = (-1, 1)^2$ with $L_S(x) = \frac{1}{4} - \|x\|_2^2$, $S = B(0, 1/2)$, and harmonic
reflection $\Psi_h(x) = (\frac{1}{2} x_0, -\frac{1}{2} x_1)$, all standing level-set, boundary, and
harmonic hypotheses hold and $\Psi_h$ is a $C^1$-diffeomorphism $\overline{B_r} \to \overline{S}$,
yet $\det D\Psi_h = -1/4 < 0$ everywhere on $\partial B_r$. -/
theorem harmonicExtension_orientationReversing_counterexample :
    IsLevelSetFunction (openHypercube 2) (sphere (0 : Euc 2) (1 / 2)) halfDiskLevelSet ∧
      shapeInterior (openHypercube 2) halfDiskLevelSet = ball (0 : Euc 2) (1 / 2) ∧
      closure (shapeInterior (openHypercube 2) halfDiskLevelSet) ⊆ openHypercube 2 ∧
      IsBoundaryDeformationMap (refSphere 2)
        (frontier (shapeInterior (openHypercube 2) halfDiskLevelSet)) harmonicHalfReflection ∧
      IsHarmonicExtension harmonicHalfReflection harmonicHalfReflection ∧
      ContDiffOn ℝ 1 harmonicHalfReflection (refClosedBall 2) ∧
      IsC1DiffeomorphOn harmonicHalfReflection (refClosedBall 2)
        (closure (shapeInterior (openHypercube 2) halfDiskLevelSet)) ∧
      (∀ x ∈ refSphere 2, LinearMap.det
        (fderivWithin ℝ harmonicHalfReflection (refClosedBall 2) x).toLinearMap = -(1 / 4 : ℝ)) ∧
      ¬ ∀ x ∈ refSphere 2, 0 < LinearMap.det
        (fderivWithin ℝ harmonicHalfReflection (refClosedBall 2) x).toLinearMap := by
  have hcb_sub : closedBall (0 : Euc 2) (1 / 2) ⊆ openHypercube 2 := fun x hx ↦
    mem_openHypercube_iff.mpr fun i ↦ by
      have hle : |x i| ≤ 1 / 2 := (norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx))
      exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  have hS_eq : shapeInterior (openHypercube 2) halfDiskLevelSet = ball (0 : Euc 2) (1 / 2) := by
    ext x; rw [mem_shapeInterior_iff, halfDiskLevelSet_def, mem_ball_zero_iff]
    exact ⟨fun ⟨_, hp⟩ ↦ by nlinarith [norm_nonneg x],
      fun hlt ↦ ⟨hcb_sub (mem_closedBall_zero_iff.mpr hlt.le), by nlinarith [norm_nonneg x]⟩⟩
  have hL : IsLevelSetFunction (openHypercube 2) (sphere 0 (1 / 2)) halfDiskLevelSet := by
    refine isLevelSetFunction_iff.mpr ⟨sphere_subset_closedBall.trans hcb_sub,
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.of_le le_top, fun x hx hgrad0 ↦ ?_, ?_⟩
    · have hnsq : Differentiable ℝ (fun y : Euc 2 ↦ ‖y‖ ^ 2) :=
        ((contDiff_norm_sq ℝ).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).differentiable one_ne_zero
      have hf := (((hasFDerivAt_const (1 / 4 : ℝ) x).sub (hnsq x).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall halfDiskLevelSet_def)).fderiv
      have hinner : ⟪gradient halfDiskLevelSet x, x⟫_ℝ = -(1 / 2 : ℝ) := by
        rw [inner_gradient_left, hf, sub_apply, fderiv_norm_sq_apply]
        simp [mem_sphere_zero_iff_norm.mp hx]; norm_num
      simp [hgrad0] at hinner
    · ext x; simp only [mem_sep_iff, mem_sphere_zero_iff_norm, halfDiskLevelSet_def]
      exact ⟨fun hx ↦ ⟨hcb_sub (mem_closedBall_zero_iff.mpr hx.le), by rw [hx]; norm_num⟩,
        fun ⟨_, h0⟩ ↦ by nlinarith [norm_nonneg x]⟩
  let T := planarDiagCLE (1 / 2) (-(1 / 2)) (by norm_num) (by norm_num)
  have hT_eq : (harmonicHalfReflection : Euc 2 → Euc 2) = T := rfl
  have hTsymm_norm : ∀ y : Euc 2, ‖T.symm y‖ = 2 * ‖y‖ := fun y ↦ (sq_eq_sq₀ (norm_nonneg _)
    (by positivity)).mp (by rw [norm_sq_euc2, mul_pow, norm_sq_euc2]; simp [T]; ring)
  have hS_pre : shapeInterior (openHypercube 2) halfDiskLevelSet = T.symm ⁻¹' refBall 2 := by
    rw [hS_eq]; ext y; simp only [mem_ball_zero_iff, mem_preimage, mem_refBall_iff, hTsymm_norm]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  obtain ⟨-, -, -, hbdy, hdiffeo⟩ := cle_refBall_domain_props T hS_pre
  have hdet_sph : ∀ x ∈ refSphere 2, LinearMap.det
      (fderivWithin ℝ harmonicHalfReflection (refClosedBall 2) x).toLinearMap = -(1 / 4 : ℝ) :=
    fun x hx ↦ by rw [hT_eq, det_fderivWithin_planarDiagCLE (1 / 2) (-(1 / 2)) _ _
      (mem_refClosedBall_iff.mpr (le_of_eq (mem_refSphere_iff.mp hx)))]; norm_num
  refine ⟨hL, hS_eq, by rw [hS_eq, closure_ball 0 (by norm_num)]; exact hcb_sub,
    hT_eq ▸ hbdy, hT_eq ▸ isHarmonicExtension_planarDiagCLE _ _ _ _, T.contDiff.contDiffOn,
    hT_eq ▸ hdiffeo, hdet_sph, fun hpos ↦ ?_⟩
  obtain ⟨u, hu⟩ := nonempty_refSphere (by decide : 1 ≤ 2); linarith [hpos u hu, hdet_sph u hu]
/-- On the non-circular ellipse $S = \{x \in \mathbb{R}^2 : (x_0 / (3/4))^2 + (x_1 / (1/2))^2 < 1\}
\subseteq (-1, 1)^2$, all radial and harmonic extension hypotheses and conclusions hold jointly. -/
theorem exists_noncircular_ellipse_extension_witness :
    let q : Euc 2 → ℝ := fun x ↦ (x 0 / (3 / 4 : ℝ)) ^ 2 + (x 1 / (1 / 2 : ℝ)) ^ 2
    let S : Set (Euc 2) := {x : Euc 2 | q x < 1}
    let ν : Euc 2 → ℝ := fun u ↦ (sqrt (q u))⁻¹
    let Ψh : Euc 2 → Euc 2 := fun x ↦ WithLp.toLp 2 ![(3 / 4 : ℝ) * x 0, (1 / 2 : ℝ) * x 1]
    closure S ⊆ openHypercube 2 ∧ S ⊆ openHypercube 2 ∧ IsOpen S ∧ Bornology.IsBounded S ∧
      StarConvex ℝ (0 : Euc 2) S ∧ ContDiffOn ℝ 1 ν (refSphere 2) ∧
      (∀ u ∈ refSphere 2, 0 < ν u) ∧ (∃ u₁ ∈ refSphere 2, ∃ u₂ ∈ refSphere 2, ν u₁ ≠ ν u₂) ∧
      frontier S = radialBoundaryMap ν '' refSphere 2 ∧
      IsC1DiffeomorphOn (radialExtension ν) (refClosedBall 2 \ {0}) (closure S \ {0}) ∧
      IsBoundaryDeformationMap (refSphere 2) (frontier S) Ψh ∧ IsHarmonicExtension Ψh Ψh ∧
      ContDiffOn ℝ 1 Ψh (refClosedBall 2) ∧
      (∀ x ∈ refSphere 2, 0 < LinearMap.det (fderivWithin ℝ Ψh (refClosedBall 2) x).toLinearMap) ∧
      IsOrientationPreservingC1DiffeomorphOn Ψh (refClosedBall 2) (closure S) := by
  intro q S ν Ψh; let A := planarDiagCLE (3 / 4) (1 / 2) (by norm_num) (by norm_num)
  have hA_eq : Ψh = A := rfl
  have hquad_symm : ∀ y : Euc 2, q y = ‖A.symm y‖ ^ 2 := fun y ↦ by
    dsimp [q]; rw [norm_sq_euc2]; simp [A]; ring
  have hquad_smul : ∀ (c : ℝ) (u : Euc 2), q (c • u) = c ^ 2 * q u := fun c u ↦ by
    simp only [q, PiLp.smul_apply, smul_eq_mul]; ring
  have hS_pre : S = A.symm ⁻¹' refBall 2 := Set.ext fun y ↦ by
    simp only [S, mem_ofPred_eq, hquad_symm, mem_preimage, mem_refBall_iff]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (A.symm y)],
      fun h ↦ by nlinarith [norm_nonneg (A.symm y)]⟩
  obtain ⟨hS_open, hcl_pre, hfront_pre, hbdy_pred, -⟩ := cle_refBall_domain_props A hS_pre
  have hcl_sub : closure S ⊆ openHypercube 2 := fun x hx ↦ mem_openHypercube_iff.mpr fun i ↦ by
    have hn : ‖A.symm x‖ ≤ 1 := mem_refClosedBall_iff.mp (by rwa [hcl_pre] at hx)
    have hq : (x 0 / (3 / 4 : ℝ)) ^ 2 + (x 1 / (1 / 2 : ℝ)) ^ 2 ≤ 1 := by
      change q x ≤ 1; rw [hquad_symm]; nlinarith [norm_nonneg (A.symm x)]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> exact
      ⟨by nlinarith [sq_nonneg (x 0 / (3 / 4 : ℝ)), sq_nonneg (x 1 / (1 / 2 : ℝ))],
        by nlinarith [sq_nonneg (x 0 / (3 / 4 : ℝ)), sq_nonneg (x 1 / (1 / 2 : ℝ))]⟩
  have hS_sub : S ⊆ openHypercube 2 := subset_closure.trans hcl_sub
  have hS_bdd : Bornology.IsBounded S := (isBounded_openHypercube 2).subset hS_sub
  have hstar : StarConvex ℝ (0 : Euc 2) S :=
    (show Convex ℝ S by rw [hS_pre, refBall_def]; exact
      (convex_ball (0 : Euc 2) 1).linear_preimage A.symm.toLinearMap).starConvex (by simp [S, q])
  have hquad_c1 : ContDiff ℝ 1 q :=
    ((((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.div_const _).pow 2).add
      (((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.div_const _).pow 2)).of_le le_top
  have hquad_sph_pos : ∀ u ∈ refSphere 2, 0 < q u := fun u hu ↦ by
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_euc2, mem_refSphere_iff.mp hu, one_pow]
    dsimp [q]; nlinarith
  have hν_c1 : ContDiffOn ℝ 1 ν (refSphere 2) := fun u hu ↦
    (((contDiffAt_sqrt (hquad_sph_pos u hu).ne').comp u hquad_c1.contDiffAt).inv
      (sqrt_pos.mpr (hquad_sph_pos u hu)).ne').contDiffWithinAt
  have hν_pos : ∀ u ∈ refSphere 2, 0 < ν u := fun u hu ↦
    inv_pos.mpr (sqrt_pos.mpr (hquad_sph_pos u hu))
  have hnoncirc : ∃ u₁ ∈ refSphere 2, ∃ u₂ ∈ refSphere 2, ν u₁ ≠ ν u₂ := by
    refine ⟨WithLp.toLp 2 ![1, 0], ?_, WithLp.toLp 2 ![0, 1], ?_, fun heq ↦ ?_⟩
    · simp [mem_refSphere_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp [mem_refSphere_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · have hval := congrArg (fun t ↦ (t⁻¹) ^ 2) heq
      norm_num [ν, q, div_pow, sq_sqrt] at hval
  have hfront_rad : frontier S = radialBoundaryMap ν '' refSphere 2 := by
    rw [hfront_pre]; ext y
    have h1_iff : ‖A.symm y‖ = 1 ↔ q y = 1 := by
      rw [hquad_symm]; exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ (sq_eq_one_iff.mp h).resolve_right
        (by linarith [norm_nonneg (A.symm y)])⟩
    rw [mem_preimage, mem_refSphere_iff, h1_iff, mem_image]; constructor
    · intro hy1; have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0, q] at hy1
      refine ⟨‖y‖⁻¹ • y, unitProj_mem_refSphere hy0, ?_⟩
      rw [radialBoundaryMap_apply]; dsimp only [ν]; rw [hquad_smul, hy1, mul_one,
        sqrt_sq (inv_nonneg.mpr (norm_nonneg y)), inv_inv]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hy0) y
    · rintro ⟨u, hu, rfl⟩; have hpos := hquad_sph_pos u hu
      rw [radialBoundaryMap_apply, hquad_smul]; dsimp only [ν]
      rw [inv_pow, sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hharm : IsHarmonicExtension Ψh Ψh := hA_eq ▸ isHarmonicExtension_planarDiagCLE _ _ _ _
  have hdet_pos : ∀ x ∈ refSphere 2,
      0 < LinearMap.det (fderivWithin ℝ Ψh (refClosedBall 2) x).toLinearMap :=
    fun x hx ↦ by rw [hA_eq, det_fderivWithin_planarDiagCLE (3 / 4) (1 / 2) _ _
      (mem_refClosedBall_iff.mpr (le_of_eq (mem_refSphere_iff.mp hx)))]; norm_num
  exact ⟨hcl_sub, hS_sub, hS_open, hS_bdd, hstar, hν_c1, hν_pos, hnoncirc, hfront_rad,
    (radialExtension_diffeomorph_punctured_and_continuous (by decide) hS_open hstar hν_c1 hν_pos
      hfront_rad).1, hA_eq ▸ hbdy_pred, hharm, A.contDiff.contDiffOn, hdet_pos,
    (harmonicExtension_orientationPreserving_diffeomorph_iff hS_open hS_bdd (hA_eq ▸ hbdy_pred)
      hharm A.contDiff.contDiffOn).mpr hdet_pos⟩

end Papers.arxiv_2608_02306
