module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Gopalakrishnan, Michael Neunteufel,
   "Guided modes of helical waveguides", arXiv:2506.03276 (v1),
   https://arxiv.org/abs/2506.03276v1, DOI: https://doi.org/10.1016/j.wavemoti.2025.103621.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03276.ReducedModelDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Straightened Weak Eigenproblem and Helical Transverse Modes

This module formalizes Section 3.2 (transformation of the 3D weak eigenproblem to the straightened
cylinder) and Section 4.1 (the helical transverse propagation vector field $Z$ and characterization
of propagating helical transverse modes) of Jay Gopalakrishnan and Michael Neunteufel,
*"Guided modes of helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean axioms:

1. **Test-function diffeomorphism equivalence** ($\mathcal{D}(\Omega) \simeq
   \mathcal{D}(\hat\Omega)$): smooth compactly supported pullback `pullbackTestFunction` and
   pushforward `pushforwardTestFunction` along $\Phi$ and $\Phi^{-1}$, mutual inverse identities,
   bundled equivalence `testFunctionEquiv`, and the classical complex gradient chain rule
   $\hat\nabla (V \circ \Phi) = [\hat\nabla \Phi]^\top ((\nabla V) \circ \Phi)$.
2. **Weak-gradient chain rule and sesquilinear change of variables** (Section 3.2): almost
   everywhere complex weak-gradient chain rule `cweakGrad_comp_unbendingMap_ae`, Jacobian integral
   and $L^2$-inner-product change of variables from $\Omega$ to $\hat\Omega$, and exact
   sesquilinear form identities $a(U, V) = \hat a(\hat U, \hat V)$ (`sesqA_eq_straightenedSesqA`),
   $b(U, V) = \hat b(\hat U, \hat V)$ (`sesqB_eq_straightenedSesqB`), and
   $c(U, V) = \hat c(\hat U, \hat V)$ (`sesqC_eq_straightenedSesqC`).
3. **Straightened 3D weak eigenproblem equivalence** (Section 3.2, Proposition 3.3): two-sided
   equivalence `prop_straight_cyl_ewp` between `SolvesHelicalWeakEigenproblem` on $\Omega$ and
   `SolvesStraightenedWeakEigenproblem` on $\hat\Omega$ for $\hat U = U \circ \Phi$ and
   $\hat n = n \circ \Phi$.
4. **Helical transverse vector field $Z$ and longitudinal invariance** (Section 4.1,
   Proposition 4.1): Jacobian column identity $(Z \circ \Phi)(q) = D\Phi(q) e_{\hat z}$
   (`helicalTransverseField_unbendingMap`), centerline tangent property $Z(\gamma(s)) = T(s)$
   (`helicalTransverseField_helix`), cross-sectional rotational vortex decomposition, orthogonality,
   and $|\tau|$-proportional norm on $D(\hat z)$, vertical-fiber derivative characterization of
   `IsZIndependentOnCylinder`, equivalence `prop_ansatz_in_helix` between $\hat z$-independence of
   $U \circ \Phi$ on $\hat\Omega$ and $Z \cdot \nabla U = 0$ on $\Omega$, weak-gradient counterpart
   `cweakGrad_two_comp_unbendingMap_eq_zero_ae_iff`, and nonconstant smooth mode witness.

## Main declarations

- `Papers.arxiv_2506_03276.pullbackTestFunction`,
  `Papers.arxiv_2506_03276.pushforwardTestFunction`,
  `Papers.arxiv_2506_03276.pushforwardTestFunction_pullbackTestFunction`,
  `Papers.arxiv_2506_03276.pullbackTestFunction_pushforwardTestFunction`,
  `Papers.arxiv_2506_03276.testFunctionEquiv`,
  `Papers.arxiv_2506_03276.cgrad_pullbackTestFunction`.
- `Papers.arxiv_2506_03276.cweakGrad_comp_unbendingMap_ae`,
  `Papers.arxiv_2506_03276.sesqA_eq_straightenedSesqA`,
  `Papers.arxiv_2506_03276.sesqB_eq_straightenedSesqB`,
  `Papers.arxiv_2506_03276.sesqC_eq_straightenedSesqC`,
  `Papers.arxiv_2506_03276.prop_straight_cyl_ewp`.
- `Papers.arxiv_2506_03276.helicalTransverseField_unbendingMap`,
  `Papers.arxiv_2506_03276.helicalTransverseField_helix`,
  `Papers.arxiv_2506_03276.helicalTransverseField_transverse_eq`,
  `Papers.arxiv_2506_03276.inner_helicalTransverseField_transverse_tangent`,
  `Papers.arxiv_2506_03276.inner_helicalTransverseField_transverse_radial`,
  `Papers.arxiv_2506_03276.norm_helicalTransverseField_transverse`.
- `Papers.arxiv_2506_03276.isZIndependentOnCylinder_iff_cgrad_two_eq_zero`,
  `Papers.arxiv_2506_03276.prop_ansatz_in_helix`,
  `Papers.arxiv_2506_03276.isPropagatingHelicalTransverseMode_iff_isZIndependentOnCylinder`,
  `Papers.arxiv_2506_03276.cweakGrad_two_comp_unbendingMap_eq_zero_ae_iff`,
  `Papers.arxiv_2506_03276.exists_nonconst_transverse_envelope`.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - Proposition 3.3 (`\label{prop:straight-cyl-ewp}`, lines 690–772): `pullbackTestFunction`,
    `pushforwardTestFunction`,
    `cgrad_pullbackTestFunction`, `cweakGrad_comp_unbendingMap_ae`, `sesqA_eq_straightenedSesqA`,
    `sesqB_eq_straightenedSesqB`, `sesqC_eq_straightenedSesqC`, `prop_straight_cyl_ewp`.
  - Helical transverse field $Z$ (`\label{eq:Z-defn}`, lines 796–805):
    `contDiffOn_helicalTransverseField`, `helicalTransverseField_unbendingMap`,
    `helicalTransverseField_helix`, `inner_helixTangent_helicalTransverseField_unbendingMap`,
    `helicalTransverseField_transverse_eq`, `helicalTransverseField_transverse_eq_cross3`,
    `inner_helicalTransverseField_transverse_tangent`,
    `inner_helicalTransverseField_transverse_radial`, `norm_helicalTransverseField_transverse`.
  - Longitudinal $\hat z$-independence and Proposition 4.1 (`\label{eq:ansatz-transverse}`,
    lines 805–871):
    `isZIndependentOnCylinder_iff_cgrad_two_eq_zero`, `prop_ansatz_in_helix`,
    `isPropagatingHelicalTransverseMode_iff_isZIndependentOnCylinder`,
    `cweakGrad_two_comp_unbendingMap_eq_zero_ae_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter InnerProductGeometry Matrix MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Test-Function Diffeomorphism Equivalence and Classical Gradient Chain Rule -/

private noncomputable def diffeoTestFunction {U V : Opens Vec3} {Φ Ψ : Vec3 → Vec3}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hΨ : ContinuousOn Ψ V)
    (hmapsΨ : MapsTo Ψ V U) (hleft : LeftInvOn Ψ Φ U) (ψ : 𝓓(V, ℂ)) : 𝓓(U, ℂ) :=
  let K_U : Set Vec3 := Ψ '' tsupport ψ
  have hKU_cpt : IsCompact K_U :=
    ψ.hasCompactSupport.isCompact.image_of_continuousOn (hΨ.mono ψ.tsupport_subset)
  have hKU_sub : K_U ⊆ (U : Set Vec3) := (hmapsΨ.mono_left ψ.tsupport_subset).image_subset
  let fn : Vec3 → ℂ := (U : Set Vec3).indicator (fun x ↦ ψ (Φ x))
  have hsupp : Function.support fn ⊆ K_U := fun x hx ↦ by
    have hxU : x ∈ (U : Set Vec3) := by
      by_contra hxU
      exact hx (Set.indicator_of_notMem hxU _)
    change (U : Set Vec3).indicator (fun y ↦ ψ (Φ y)) x ≠ 0 at hx
    rw [Set.indicator_of_mem hxU] at hx
    exact ⟨Φ x, subset_tsupport _ hx, hleft hxU⟩
  have hts : tsupport fn ⊆ K_U := closure_minimal hsupp hKU_cpt.isClosed
  have hcd : ContDiff ℝ (⊤ : ℕ∞) fn := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxK : x ∈ K_U
    · refine ((ψ.contDiff.comp_contDiffOn hΦ).contDiffAt
        (U.isOpen.mem_nhds (hKU_sub hxK))).congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds (hKU_sub hxK)] with y hy
      exact Set.indicator_of_mem hy _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKU_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact Function.notMem_support.mp fun hys ↦ hy (hsupp hys)
  ⟨fn, hcd, hKU_cpt.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKU_sub⟩

/-- Smooth compactly supported pullback of a test function $V \in \mathcal{D}(\Omega; \mathbb{C})$
along the unbending map $\Phi$ to $\mathcal{D}(\hat\Omega; \mathbb{C})$, equal to $V \circ \Phi$ on
`straightCylinderSet R` and $0$ outside `straightCylinderSet R`. -/
noncomputable def pullbackTestFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) : 𝓓(straightCylinder R, ℂ) :=
  diffeoTestFunction
    (contDiff_unbendingMap aH bH).contDiffOn
    ((coe_helicalWaveguide aH bH R ha hR hRκ).symm ▸
      (contDiffOn_unbendingInv ha hR hRκ hd).continuousOn)
    (fun _ hp ↦ (coe_straightCylinder R).symm ▸
      mapsTo_unbendingInv ha hR hd (coe_helicalWaveguide aH bH R ha hR hRκ ▸ hp))
    (fun _ hq ↦ leftInvOn_unbendingInv ha hR hd (coe_straightCylinder R ▸ hq))
    V

/-- Indicator representation of `pullbackTestFunction` on `straightCylinderSet R`. -/
theorem pullbackTestFunction_coe_apply {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) (q : Vec3) :
    pullbackTestFunction ha hR hRκ hd V q =
      (straightCylinderSet R).indicator (fun x ↦ V (unbendingMap aH bH x)) q := by
  change (straightCylinder R : Set Vec3).indicator (fun x ↦ V (unbendingMap aH bH x)) q = _
  rw [coe_straightCylinder]

/-- Piecewise formula for `pullbackTestFunction`: equal to $V(\Phi(q))$ for
$q \in \hat\Omega$ and $0$ otherwise. -/
theorem pullbackTestFunction_eq_ite {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) [DecidablePred (· ∈ straightCylinderSet R)]
    (q : Vec3) :
    pullbackTestFunction ha hR hRκ hd V q =
      if q ∈ straightCylinderSet R then V (unbendingMap aH bH q) else 0 := by
  rw [pullbackTestFunction_coe_apply, Set.indicator_apply]

@[simp]
theorem pullbackTestFunction_apply_of_mem {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    pullbackTestFunction ha hR hRκ hd V q = V (unbendingMap aH bH q) := by
  rw [pullbackTestFunction_coe_apply, Set.indicator_of_mem hq]

/-- Outside `straightCylinderSet R`, `pullbackTestFunction` evaluates to $0$. -/
theorem pullbackTestFunction_apply_of_notMem {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) {q : Vec3} (hq : q ∉ straightCylinderSet R) :
    pullbackTestFunction ha hR hRκ hd V q = 0 := by
  rw [pullbackTestFunction_coe_apply, Set.indicator_of_notMem hq]

/-- Smooth compactly supported pushforward of a test function
$\hat V \in \mathcal{D}(\hat\Omega; \mathbb{C})$ along $\Phi^{-1}$ to
$\mathcal{D}(\Omega; \mathbb{C})$, equal to $\hat V \circ \Phi^{-1}$ on
`helicalWaveguideSet aH bH R` and $0$ outside `helicalWaveguideSet aH bH R`. -/
noncomputable def pushforwardTestFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ) :=
  diffeoTestFunction
    ((coe_helicalWaveguide aH bH R ha hR hRκ).symm ▸ contDiffOn_unbendingInv ha hR hRκ hd)
    (contDiff_unbendingMap aH bH).continuous.continuousOn
    (fun _ hq ↦ (coe_helicalWaveguide aH bH R ha hR hRκ).symm ▸
      mapsTo_unbendingMap ha bH hR (coe_straightCylinder R ▸ hq))
    (fun _ hp ↦ rightInvOn_unbendingInv ha hR hd (coe_helicalWaveguide aH bH R ha hR hRκ ▸ hp))
    Vhat

/-- Indicator representation of `pushforwardTestFunction` on `helicalWaveguideSet aH bH R`. -/
theorem pushforwardTestFunction_coe_apply {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) (p : Vec3) :
    pushforwardTestFunction ha hR hRκ hd Vhat p =
      (helicalWaveguideSet aH bH R).indicator (fun x ↦ Vhat (unbendingInv aH bH R x)) p := by
  change (helicalWaveguide aH bH R ha hR hRκ : Set Vec3).indicator
    (fun x ↦ Vhat (unbendingInv aH bH R x)) p = _
  rw [coe_helicalWaveguide]

@[simp]
theorem pushforwardTestFunction_apply_of_mem {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R) :
    pushforwardTestFunction ha hR hRκ hd Vhat p = Vhat (unbendingInv aH bH R p) := by
  rw [pushforwardTestFunction_coe_apply, Set.indicator_of_mem hp]

/-- Outside `helicalWaveguideSet aH bH R`, `pushforwardTestFunction` evaluates to $0$. -/
theorem pushforwardTestFunction_apply_of_notMem {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) {p : Vec3} (hp : p ∉ helicalWaveguideSet aH bH R) :
    pushforwardTestFunction ha hR hRκ hd Vhat p = 0 := by
  rw [pushforwardTestFunction_coe_apply, Set.indicator_of_notMem hp]

/-- Pushforward followed by pullback is the identity on $\mathcal{D}(\Omega; \mathbb{C})$. -/
@[simp]
theorem pushforwardTestFunction_pullbackTestFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) :
    pushforwardTestFunction ha hR hRκ hd (pullbackTestFunction ha hR hRκ hd V) = V := by
  ext p
  by_cases hp : p ∈ helicalWaveguideSet aH bH R
  · rw [pushforwardTestFunction_apply_of_mem ha hR hRκ hd _ hp,
      pullbackTestFunction_apply_of_mem ha hR hRκ hd V (mapsTo_unbendingInv ha hR hd hp),
      rightInvOn_unbendingInv ha hR hd hp]
  · rw [pushforwardTestFunction_apply_of_notMem ha hR hRκ hd _ hp]
    exact (V.zero_on_compl
      (show p ∈ (helicalWaveguide aH bH R ha hR hRκ : Set Vec3)ᶜ by
        rwa [Set.mem_compl_iff, coe_helicalWaveguide])).symm

/-- Pullback followed by pushforward is the identity on $\mathcal{D}(\hat\Omega; \mathbb{C})$. -/
@[simp]
theorem pullbackTestFunction_pushforwardTestFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) :
    pullbackTestFunction ha hR hRκ hd (pushforwardTestFunction ha hR hRκ hd Vhat) = Vhat := by
  ext q
  by_cases hq : q ∈ straightCylinderSet R
  · rw [pullbackTestFunction_apply_of_mem ha hR hRκ hd _ hq,
      pushforwardTestFunction_apply_of_mem ha hR hRκ hd Vhat (mapsTo_unbendingMap ha bH hR hq),
      leftInvOn_unbendingInv ha hR hd hq]
  · rw [pullbackTestFunction_apply_of_notMem ha hR hRκ hd _ hq]
    exact (Vhat.zero_on_compl
      (show q ∈ (straightCylinder R : Set Vec3)ᶜ by
        rwa [Set.mem_compl_iff, coe_straightCylinder])).symm

/-- Bijective equivalence $\mathcal{D}(\Omega; \mathbb{C}) \simeq
\mathcal{D}(\hat\Omega; \mathbb{C})$ induced by the unbending diffeomorphism $\Phi$. -/
noncomputable def testFunctionEquiv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) :
    𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ) ≃ 𝓓(straightCylinder R, ℂ) where
  toFun := pullbackTestFunction ha hR hRκ hd
  invFun := pushforwardTestFunction ha hR hRκ hd
  left_inv := pushforwardTestFunction_pullbackTestFunction ha hR hRκ hd
  right_inv := pullbackTestFunction_pushforwardTestFunction ha hR hRκ hd

@[simp]
theorem testFunctionEquiv_apply {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) :
    testFunctionEquiv ha hR hRκ hd V = pullbackTestFunction ha hR hRκ hd V := by rfl

@[simp]
theorem testFunctionEquiv_symm_apply {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (Vhat : 𝓓(straightCylinder R, ℂ)) :
    (testFunctionEquiv ha hR hRκ hd).symm Vhat = pushforwardTestFunction ha hR hRκ hd Vhat := by
  rfl

private lemma eq_sum_single_vec3 (v : Vec3) :
    v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three]

private lemma cgrad_congr_nhds {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    cgrad f x = cgrad g x := by
  have hre : (fun y ↦ (f y).re) =ᶠ[𝓝 x] fun y ↦ (g y).re := h.fun_comp Complex.re
  have him : (fun y ↦ (f y).im) =ᶠ[𝓝 x] fun y ↦ (g y).im := h.fun_comp Complex.im
  ext i
  rw [cgrad_apply_re_im, cgrad_apply_re_im, hre.fderiv_eq, him.fderiv_eq]

/-- Classical complex gradient chain rule along `unbendingMap aH bH`: for $f : \mathbb{R}^3 \to
\mathbb{C}$ differentiable at $\Phi(q)$, $\hat\nabla (f \circ \Phi)(q) =
[\hat\nabla \Phi(q)]^\top (\nabla f)(\Phi(q))$. -/
theorem cgrad_comp_unbendingMap {aH bH : ℝ} {f : Vec3 → ℂ} {q : Vec3}
    (hf : DifferentiableAt ℝ f (unbendingMap aH bH q)) :
    cgrad (f ∘ unbendingMap aH bH) q =
      realMatMulCVec (unbendingJacobian aH bH q).transpose (cgrad f (unbendingMap aH bH q)) := by
  have hΦ : DifferentiableAt ℝ (unbendingMap aH bH) q :=
    (contDiff_unbendingMap aH bH).differentiable (by simp) q
  have hcomp : DifferentiableAt ℝ (f ∘ unbendingMap aH bH) q := hf.comp q hΦ
  ext i
  rw [cgrad_apply hcomp i, fderiv_comp q hf hΦ, ContinuousLinearMap.comp_apply,
    realMatMulCVec_apply]
  conv_lhs => rw [eq_sum_single_vec3 (fderiv ℝ (unbendingMap aH bH) q (EuclideanSpace.single i 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Complex.real_smul, cgrad_apply hf j, transpose_apply, unbendingJacobian_apply]

/-- Complex gradient of `pullbackTestFunction` at any point $q \in \hat\Omega$:
$\hat\nabla \hat V(q) = [\hat\nabla \Phi(q)]^\top (\nabla V)(\Phi(q))$. -/
theorem cgrad_pullbackTestFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    cgrad (pullbackTestFunction ha hR hRκ hd V) q =
      realMatMulCVec (unbendingJacobian aH bH q).transpose (cgrad V (unbendingMap aH bH q)) := by
  have hev : (pullbackTestFunction ha hR hRκ hd V : Vec3 → ℂ) =ᶠ[𝓝 q]
      (V : Vec3 → ℂ) ∘ unbendingMap aH bH := by
    filter_upwards [(isOpen_straightCylinderSet R).mem_nhds hq] with x hx
    exact pullbackTestFunction_apply_of_mem ha hR hRκ hd V hx
  rw [cgrad_congr_nhds hev]
  exact cgrad_comp_unbendingMap (V.contDiff.differentiable (by simp) (unbendingMap aH bH q))

/-! ### 2. Weak-Gradient Chain Rule and Sesquilinear Change-of-Variables Identities -/

/-- Almost-everywhere complex weak-gradient chain rule on $\hat\Omega$ for
$U \in H^1_{0,\mathrm{loc}}(\Omega)$:
$\hat\nabla_{\mathrm{w}}(U \circ \Phi)(q) = [\hat\nabla \Phi(q)]^\top
(\nabla_{\mathrm{w}} U)(\Phi(q))$. -/
theorem cweakGrad_comp_unbendingMap_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U) :
    cweakGrad (straightCylinder R) (U ∘ unbendingMap aH bH)
      =ᵐ[volume.restrict (straightCylinder R)]
      fun q ↦ realMatMulCVec (unbendingJacobian aH bH q).transpose
        (cweakGrad (helicalWaveguide aH bH R ha hR hRκ) U (unbendingMap aH bH q)) := by
  filter_upwards [weakGradRe_comp_unbendingMap_ae ha hR hRκ hd hU,
    weakGradIm_comp_unbendingMap_ae ha hR hRκ hd hU] with q hRe hIm
  ext i
  rw [cweakGrad_apply, realMatMulCVec_apply]
  have hRe_i : weakGradRe volume (straightCylinder R) (U ∘ unbendingMap aH bH) q i =
      ∑ j : Fin 3, (unbendingJacobian aH bH q).transpose i j *
        weakGradRe volume (helicalWaveguide aH bH R ha hR hRκ) U (unbendingMap aH bH q) j := by
    rw [hRe]; simp [mulVec, dotProduct]
  have hIm_i : weakGradIm volume (straightCylinder R) (U ∘ unbendingMap aH bH) q i =
      ∑ j : Fin 3, (unbendingJacobian aH bH q).transpose i j *
        weakGradIm volume (helicalWaveguide aH bH R ha hR hRκ) U (unbendingMap aH bH q) j := by
    rw [hIm]; simp [mulVec, dotProduct]
  rw [hRe_i, hIm_i]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cweakGrad_apply]
  ring

private lemma realMatMulCVec_one {d : ℕ} (w : CVec d) :
    realMatMulCVec (1 : Matrix (Fin d) (Fin d) ℝ) w = w := by
  ext i; simp [realMatMulCVec_apply, Matrix.one_apply, apply_ite Complex.ofReal]

private lemma realMatMulCVec_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (w : CVec d) :
    realMatMulCVec (A * B) w = realMatMulCVec A (realMatMulCVec B w) := by
  ext i
  simp only [realMatMulCVec_apply, Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

private lemma inner_realMatMulCVec_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v w : CVec d) :
    ⟪realMatMulCVec M v, w⟫_ℂ = ⟪v, realMatMulCVec M.transpose w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, realMatMulCVec_apply, transpose_apply, map_sum, map_mul,
    Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_realMatMulCVec_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v w : CVec d) :
    ⟪v, realMatMulCVec M w⟫_ℂ = ⟪realMatMulCVec M.transpose v, w⟫_ℂ := by
  simpa only [transpose_transpose] using (inner_realMatMulCVec_left M.transpose v w).symm

/-- Bochner integral change-of-variables formula from the helical waveguide $\Omega$ to the
straightened cylinder $\hat\Omega$ via $\Phi$:
$\int_\Omega g(p)\,dp = \int_{\hat\Omega} J(q) \cdot g(\Phi(q))\,dq$. -/
theorem integral_helicalWaveguideSet_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R) (hd : PairwiseDisjointDisks aH bH R)
    (g : Vec3 → F) :
    (∫ p in helicalWaveguideSet aH bH R, g p) =
      ∫ q in straightCylinderSet R, jacobianFactor aH bH q • g (unbendingMap aH bH q) := by
  have hdiff : ∀ q ∈ straightCylinderSet R,
      HasFDerivWithinAt (unbendingMap aH bH) (fderiv ℝ (unbendingMap aH bH) q)
        (straightCylinderSet R) q :=
    fun q _ ↦ ((contDiff_unbendingMap aH bH).differentiable (by simp) q).hasFDerivAt
      |>.hasFDerivWithinAt
  rw [← unbendingMap_straightCylinderSet ha bH hR,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_straightCylinderSet R).measurableSet hdiff ((injOn_unbendingMap_iff ha bH hR).mpr hd)]
  refine setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q _ ↦ ?_
  rw [← jacobianFactor_eq_abs_fderiv_det]

/-- Sesquilinear $L^2$-pairing change-of-variables formula from $\Omega$ to $\hat\Omega$:
$(f, g)_\Omega = (J (f \circ \Phi), g \circ \Phi)_{\hat\Omega}$. -/
theorem l2Inner_helicalWaveguideSet_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R) (hd : PairwiseDisjointDisks aH bH R)
    (f g : Vec3 → F) :
    l2Inner (helicalWaveguideSet aH bH R) f g =
      l2Inner (straightCylinderSet R)
        (fun q ↦ (jacobianFactor aH bH q : ℂ) • f (unbendingMap aH bH q))
        (fun q ↦ g (unbendingMap aH bH q)) := by
  have : NormedSpace ℝ F := NormedSpace.complexToReal
  rw [l2Inner_def, l2Inner_def, integral_helicalWaveguideSet_eq ha hR hd]
  refine setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q _ ↦ ?_
  rw [inner_smul_right, Complex.real_smul]

private lemma realDotCVec_metricInvEz_mul_transpose {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {q : Vec3} (hq : q ∈ straightCylinderSet R) (w : CVec 3) :
    realDotCVec (metricInvEz aH bH q)
        (realMatMulCVec (unbendingJacobian aH bH q).transpose w) =
      ⟪realVecToCVec (gradient (arclengthPhase aH bH R) (unbendingMap aH bH q)), w⟫_ℂ := by
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
    jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
  have hu := isUnit_det_unbendingJacobian ha hJ
  let M := unbendingJacobian aH bH q
  have hd_eq : realVecToCVec (metricInvEz aH bH q) =
      realMatMulCVec (metricMatrix aH bH q)⁻¹ (realVecToCVec e3z) := by
    ext i
    simp [metricInvEz_def, realMatMulCVec_apply, e3z_def, vec3_def, mulVec, dotProduct,
      Fin.sum_univ_three]
  have hgrad_eq : realVecToCVec (gradient (arclengthPhase aH bH R) (unbendingMap aH bH q)) =
      realMatMulCVec M⁻¹.transpose (realVecToCVec e3z) := by
    rw [gradient_arclengthPhase_unbendingMap_eq_inv_transpose ha hR hRκ hd hq]
    ext i
    simp [M, realMatMulCVec_apply, e3z_def, vec3_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hmat : M * (metricMatrix aH bH q)⁻¹ = M⁻¹.transpose := by
    rw [metricMatrix_inv_eq ha hJ, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [realDotCVec_eq_inner, hd_eq, inner_realMatMulCVec_right, transpose_transpose,
    ← realMatMulCVec_mul, hmat, hgrad_eq]

/-- Change-of-variables identity for the stiffness-minus-mass sesquilinear form:
$a(U, V) = \hat a(U \circ \Phi, V \circ \Phi)$ for $U \in H^1_{0,\mathrm{loc}}(\Omega)$ and
$V \in \mathcal{D}(\Omega; \mathbb{C})$. -/
theorem sesqA_eq_straightenedSesqA {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (k : ℝ) (n : Vec3 → ℝ) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) :
    sesqA (helicalWaveguide aH bH R ha hR hRκ) k n U V =
      straightenedSesqA aH bH R k (straightenedIndex aH bH n) (U ∘ unbendingMap aH bH)
        (pullbackTestFunction ha hR hRκ hd V) := by
  let Ω := helicalWaveguide aH bH R ha hR hRκ
  let Vhat := pullbackTestFunction ha hR hRκ hd V
  have hUgrad_ae := coe_straightCylinder R ▸ cweakGrad_comp_unbendingMap_ae ha hR hRκ hd hU
  rw [sesqA_def, straightenedSesqA_def, coe_helicalWaveguide,
    l2Inner_helicalWaveguideSet_eq ha hR hd, l2Inner_helicalWaveguideSet_eq ha hR hd]
  congr 1
  · rw [l2Inner_def, l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet,
      hUgrad_ae] with q hq hUgrad
    have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
      jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
    have hu := isUnit_det_unbendingJacobian ha hJ
    have hut : IsUnit (unbendingJacobian aH bH q).transpose.det := by rwa [det_transpose]
    let M := unbendingJacobian aH bH q
    have hCinv_Mt : (metricMatrix aH bH q)⁻¹ * M.transpose = M⁻¹ := by
      rw [metricMatrix_inv_eq ha hJ, Matrix.mul_assoc, transpose_nonsing_inv,
        Matrix.nonsing_inv_mul _ hut, Matrix.mul_one]
    change ⟪cgrad V (unbendingMap aH bH q),
        (jacobianFactor aH bH q : ℂ) • cweakGrad Ω U (unbendingMap aH bH q)⟫_ℂ =
      ⟪cgrad Vhat q, (jacobianFactor aH bH q : ℂ) •
        realMatMulCVec (metricMatrix aH bH q)⁻¹
          (cweakGrad (straightCylinder R) (U ∘ unbendingMap aH bH) q)⟫_ℂ
    rw [cgrad_pullbackTestFunction ha hR hRκ hd V hq, hUgrad, ← realMatMulCVec_mul, hCinv_Mt,
      inner_smul_right, inner_smul_right, inner_realMatMulCVec_left, transpose_transpose,
      ← realMatMulCVec_mul, Matrix.mul_nonsing_inv _ hu, realMatMulCVec_one]
  · refine l2Inner_congr_ae ?_ ?_
    · filter_upwards [ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet] with q _
      simp only [Function.comp_apply, straightenedIndex_apply, smul_eq_mul]
      push_cast
      ring
    · filter_upwards [ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet] with q hq
      exact (pullbackTestFunction_apply_of_mem ha hR hRκ hd V hq).symm

/-- Change-of-variables identity for the gyroscopic sesquilinear form:
$b(U, V) = \hat b(U \circ \Phi, V \circ \Phi)$ for $U \in H^1_{0,\mathrm{loc}}(\Omega)$ and
$V \in \mathcal{D}(\Omega; \mathbb{C})$. -/
theorem sesqB_eq_straightenedSesqB {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U)
    (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) :
    sesqB (helicalWaveguide aH bH R ha hR hRκ) (arclengthPhase aH bH R) U V =
      straightenedSesqB aH bH R (U ∘ unbendingMap aH bH)
        (pullbackTestFunction ha hR hRκ hd V) := by
  let Ω := helicalWaveguide aH bH R ha hR hRκ
  let S := arclengthPhase aH bH R
  let Vhat := pullbackTestFunction ha hR hRκ hd V
  have hUgrad_ae := coe_straightCylinder R ▸ cweakGrad_comp_unbendingMap_ae ha hR hRκ hd hU
  rw [sesqB_def, straightenedSesqB_def, coe_helicalWaveguide,
    l2Inner_helicalWaveguideSet_eq ha hR hd, l2Inner_helicalWaveguideSet_eq ha hR hd]
  congr 1
  · congr 1
    rw [l2Inner_def, l2Inner_def]
    refine setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q hq ↦ ?_
    change ⟪cgrad V (unbendingMap aH bH q),
        (jacobianFactor aH bH q : ℂ) •
          (U (unbendingMap aH bH q) • realVecToCVec (gradient S (unbendingMap aH bH q)))⟫_ℂ =
      ⟪realDotCVec (metricInvEz aH bH q) (cgrad Vhat q),
        (jacobianFactor aH bH q : ℂ) * (U ∘ unbendingMap aH bH) q⟫_ℂ
    rw [cgrad_pullbackTestFunction ha hR hRκ hd V hq,
      realDotCVec_metricInvEz_mul_transpose ha hR hRκ hd hq, inner_smul_right, inner_smul_right,
      ← inner_conj_symm (realVecToCVec (gradient S (unbendingMap aH bH q)))]
    simp only [Function.comp_apply, RCLike.inner_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  · congr 1
    rw [l2Inner_def, l2Inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet,
      hUgrad_ae] with q hq hUgrad
    change ⟪(V (unbendingMap aH bH q) : ℂ) • realVecToCVec (gradient S (unbendingMap aH bH q)),
        (jacobianFactor aH bH q : ℂ) • cweakGrad Ω U (unbendingMap aH bH q)⟫_ℂ =
      ⟪Vhat q, (jacobianFactor aH bH q : ℂ) *
        realDotCVec (metricInvEz aH bH q)
          (cweakGrad (straightCylinder R) (U ∘ unbendingMap aH bH) q)⟫_ℂ
    rw [pullbackTestFunction_apply_of_mem ha hR hRκ hd V hq, hUgrad,
      realDotCVec_metricInvEz_mul_transpose ha hR hRκ hd hq, inner_smul_left, inner_smul_right]
    simp only [RCLike.inner_apply]
    ring

/-- Change-of-variables identity for the quadratic phase-gradient sesquilinear form:
$c(U, V) = \hat c(U \circ \Phi, V \circ \Phi)$ for any $U : \mathbb{R}^3 \to \mathbb{C}$ and
$V \in \mathcal{D}(\Omega; \mathbb{C})$. -/
theorem sesqC_eq_straightenedSesqC {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (U : Vec3 → ℂ) (V : 𝓓(helicalWaveguide aH bH R ha hR hRκ, ℂ)) :
    sesqC (helicalWaveguide aH bH R ha hR hRκ) (arclengthPhase aH bH R) U V =
      straightenedSesqC aH bH R (U ∘ unbendingMap aH bH)
        (pullbackTestFunction ha hR hRκ hd V) := by
  rw [sesqC_eq_norm_sq_integral, coe_helicalWaveguide, integral_helicalWaveguideSet_eq ha hR hd,
    straightenedSesqC_def, l2Inner_scalar_eq]
  refine setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q hq ↦ ?_
  have hJpos : 0 < jacobianFactor aH bH q := jacobianFactor_pos ha hR hRκ hq
  have hJne : (jacobianFactor aH bH q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJpos.ne'
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hnorm : ‖gradient (arclengthPhase aH bH R) (unbendingMap aH bH q)‖ =
      (jacobianFactor aH bH q)⁻¹ := by
    rw [gradient_arclengthPhase_unbendingMap ha hR hRκ hd hq, norm_smul, hfr.norm_t, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hJpos.le)]
  rw [pullbackTestFunction_apply_of_mem ha hR hRκ hd V hq, hnorm, Complex.real_smul]
  simp only [Function.comp_apply, Complex.ofReal_inv]
  field_simp [hJne]

/-! ### 3. Straightened Weak Quadratic Eigenproblem Equivalence (Section 3.2) -/

/-- **Equivalence of the weak quadratic eigenproblems on $\Omega$ and $\hat\Omega$**: for
$a_{\mathrm{H}} > 0$, $b_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, and
`PairwiseDisjointDisks aH bH R`, $(\beta, U)$ solves the weak eigenproblem on the helical waveguide
$\Omega$ if and only if $(\beta, U \circ \Phi)$ solves the straightened weak eigenproblem on the
cylinder $\hat\Omega$ with pulled-back refractive index $\hat n = n \circ \Phi$. -/
theorem prop_straight_cyl_ewp {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (k : ℝ) (n : Vec3 → ℝ) (β : ℝ) (U : Vec3 → ℂ) :
    SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) k n
        (arclengthPhase aH bH R) β U ↔
      SolvesStraightenedWeakEigenproblem aH bH R k (straightenedIndex aH bH n) β
        (U ∘ unbendingMap aH bH) := by
  rw [solvesHelicalWeakEigenproblem_iff, solvesStraightenedWeakEigenproblem_iff]
  constructor
  · rintro ⟨hU, hEq⟩
    refine ⟨(memW12ZeroLoc_comp_unbendingMap_iff ha hb hR hRκ hd).mpr hU, fun Vhat ↦ ?_⟩
    let V := pushforwardTestFunction ha hR hRκ hd Vhat
    rw [← pullbackTestFunction_pushforwardTestFunction ha hR hRκ hd Vhat,
      ← sesqA_eq_straightenedSesqA ha hR hRκ hd k n hU V,
      ← sesqB_eq_straightenedSesqB ha hR hRκ hd hU V,
      ← sesqC_eq_straightenedSesqC ha hR hRκ hd U V]
    exact hEq V
  · rintro ⟨hUhat, hEqHat⟩
    have hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U :=
      (memW12ZeroLoc_comp_unbendingMap_iff ha hb hR hRκ hd).mp hUhat
    refine ⟨hU, fun V ↦ ?_⟩
    rw [sesqA_eq_straightenedSesqA ha hR hRκ hd k n hU V,
      sesqB_eq_straightenedSesqB ha hR hRκ hd hU V,
      sesqC_eq_straightenedSesqC ha hR hRκ hd U V]
    exact hEqHat (pullbackTestFunction ha hR hRκ hd V)

/-! ### 4. Helical Transverse Vector Field $Z$ and Transverse-Mode Characterization (Section 4.1) -/

/-- The helical transverse propagation vector field $Z$ is $C^\infty$ smooth on
`helicalWaveguideSet aH bH R` when $a_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, and
`PairwiseDisjointDisks aH bH R`. -/
theorem contDiffOn_helicalTransverseField {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (helicalTransverseField aH bH R) (helicalWaveguideSet aH bH R) := by
  let colTwo : Vec3 → Vec3 := fun q ↦
    helixTangent aH bH (q 2) - (q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
      (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
      (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)
  have hp : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 ↦ q i) :=
    contDiff_euclidean.mp contDiff_id
  have hcol : ContDiff ℝ (⊤ : ℕ∞) colTwo :=
    ((((contDiff_helixTangent aH bH).comp (hp 2)).sub
      (((hp 0).mul contDiff_const).smul ((contDiff_helixTangent aH bH).comp (hp 2)))).add
      (((hp 0).mul contDiff_const).smul ((contDiff_helixBinormal ha bH).comp (hp 2)))).sub
      (((hp 1).mul contDiff_const).smul ((contDiff_helixNormal ha bH).comp (hp 2)))
  rw [helicalTransverseField_def]
  exact hcol.comp_contDiffOn (contDiffOn_unbendingInv ha hR hRκ hd)

/-- Frenet-frame expansion of $Z(\Phi(q))$ for $q \in \hat\Omega$:
$Z(\Phi(q)) = (1 - q_0 \kappa) T(q_2) + q_0 \tau B(q_2) - q_1 \tau N(q_2)$. -/
theorem helicalTransverseField_unbendingMap_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    helicalTransverseField aH bH R (unbendingMap aH bH q) =
      (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
        (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
        (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2) := by
  rw [helicalTransverseField_apply, leftInvOn_unbendingInv ha hR hd hq]
  module

/-- Jacobian pushforward identity $(Z \circ \Phi)(q) = D\Phi(q) e_{\hat z}$ for every
$q \in \hat\Omega$. -/
theorem helicalTransverseField_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    helicalTransverseField aH bH R (unbendingMap aH bH q) =
      fderiv ℝ (unbendingMap aH bH) q e3z := by
  rw [helicalTransverseField_unbendingMap_eq ha hR hd hq, fderiv_unbendingMap_eq ha, e3z_def]
  simp

/-- Coordinatewise agreement of $Z(\Phi(q))$ with the third column of `unbendingJacobian aH bH q`
for $q \in \hat\Omega$. -/
theorem helicalTransverseField_unbendingMap_apply {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) (i : Fin 3) :
    helicalTransverseField aH bH R (unbendingMap aH bH q) i = unbendingJacobian aH bH q i 2 := by
  have he3z : e3z = EuclideanSpace.single 2 (1 : ℝ) := by
    ext j; fin_cases j <;> simp [e3z_def]
  rw [helicalTransverseField_unbendingMap ha hR hd hq, he3z, unbendingJacobian_apply]

/-- Along the waveguide centerline $p = \gamma(s)$, the transverse propagation vector field $Z$
coincides with the unit tangent vector $T(s)$. -/
theorem helicalTransverseField_helix {aH bH R : ℝ} (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) (s : ℝ) :
    helicalTransverseField aH bH R (helix aH bH s) = helixTangent aH bH s := by
  have hS : arclengthPhase aH bH R (helix aH bH s) = s :=
    arclengthPhase_eq_of_mem hd (center_mem_transverseDisk aH bH hR s)
  rw [helicalTransverseField_apply, unbendingInv_zero, unbendingInv_one, unbendingInv_two, hS]
  simp

/-- Longitudinal component of $Z(\Phi(q))$ along the centerline unit tangent $T(q_2)$ equals
$1 - q_0 \kappa$. -/
theorem inner_helixTangent_helicalTransverseField_unbendingMap {aH bH R : ℝ} (ha : 0 < aH)
    (hR : 0 < R) (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ⟪helixTangent aH bH (q 2), helicalTransverseField aH bH R (unbendingMap aH bH q)⟫ =
      1 - q 0 * helixCurvature aH bH := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  rw [helicalTransverseField_unbendingMap_eq ha hR hd hq, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hfr.inner_t_t,
    hfr.inner_t_b, hfr.inner_t_n]
  ring

/-- Cross-sectional tangential component $Z_\perp = Z(\Phi(q)) - (1 - q_0 \kappa) T(q_2)$ on the
disk $D(q_2)$: $Z_\perp = \tau (q_0 B(q_2) - q_1 N(q_2))$. -/
theorem helicalTransverseField_transverse_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    helicalTransverseField aH bH R (unbendingMap aH bH q) -
        (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) =
      helixTorsion aH bH • (q 0 • helixBinormal aH bH (q 2) - q 1 • helixNormal aH bH (q 2)) := by
  rw [helicalTransverseField_unbendingMap_eq ha hR hd hq]
  module

/-- Rotational vortex cross-product representation of $Z_\perp$ on $D(q_2)$:
$Z(\Phi(q)) - (1 - q_0 \kappa) T(q_2) = \tau \, (T(q_2) \times (\Phi(q) - \gamma(q_2)))$. -/
theorem helicalTransverseField_transverse_eq_cross3 {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    helicalTransverseField aH bH R (unbendingMap aH bH q) -
        (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) =
      helixTorsion aH bH •
        cross3 (helixTangent aH bH (q 2)) (unbendingMap aH bH q - helix aH bH (q 2)) := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hsub : unbendingMap aH bH q - helix aH bH (q 2) =
      q 0 • helixNormal aH bH (q 2) + q 1 • helixBinormal aH bH (q 2) := by
    rw [unbendingMap_apply]; abel
  rw [helicalTransverseField_transverse_eq ha hR hd hq, hsub, cross3_add_right, cross3_smul_right,
    cross3_smul_right, hfr.cross3_t_n, hfr.cross3_t_b, smul_neg, ← sub_eq_add_neg]

/-- The cross-sectional component $Z_\perp$ at $p = \Phi(q)$ is orthogonal to the centerline unit
tangent $T(q_2)$ (so $Z_\perp$ is tangent to the cross-section disk $D(q_2)$). -/
theorem inner_helicalTransverseField_transverse_tangent {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ⟪helicalTransverseField aH bH R (unbendingMap aH bH q) -
        (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2),
      helixTangent aH bH (q 2)⟫ = 0 := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  rw [helicalTransverseField_transverse_eq ha hR hd hq, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hfr.inner_b_t, hfr.inner_n_t]
  ring

/-- The cross-sectional component $Z_\perp$ at $p = \Phi(q)$ is orthogonal to the radial offset
$p - \gamma(q_2)$ on the cross-section disk $D(q_2)$. -/
theorem inner_helicalTransverseField_transverse_radial {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ⟪helicalTransverseField aH bH R (unbendingMap aH bH q) -
        (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2),
      unbendingMap aH bH q - helix aH bH (q 2)⟫ = 0 := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hsub : unbendingMap aH bH q - helix aH bH (q 2) =
      q 0 • helixNormal aH bH (q 2) + q 1 • helixBinormal aH bH (q 2) := by
    rw [unbendingMap_apply]; abel
  rw [helicalTransverseField_transverse_eq ha hR hd hq, hsub]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hfr.inner_b_n, hfr.inner_b_b, hfr.inner_n_n, hfr.inner_n_b]
  ring

/-- Vortex speed formula on $D(q_2)$: the Euclidean norm of the cross-sectional tangential
component $Z_\perp$ at $p = \Phi(q)$ equals $|\tau| \, \|p - \gamma(q_2)\|$. -/
theorem norm_helicalTransverseField_transverse {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ‖helicalTransverseField aH bH R (unbendingMap aH bH q) -
        (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2)‖ =
      |helixTorsion aH bH| * ‖unbendingMap aH bH q - helix aH bH (q 2)‖ := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hsub : unbendingMap aH bH q - helix aH bH (q 2) =
      q 0 • helixNormal aH bH (q 2) + q 1 • helixBinormal aH bH (q 2) := by
    rw [unbendingMap_apply]; abel
  rw [helicalTransverseField_transverse_eq ha hR hd hq, norm_smul, Real.norm_eq_abs]
  congr 1
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hfr.inner_b_b, hfr.inner_n_n, hfr.inner_b_n,
    hfr.inner_n_b]
  ring

/-- Vertical-fiber derivative characterization of longitudinal $\hat z$-independence: a function
$f : \mathbb{R}^3 \to \mathbb{C}$ differentiable on `straightCylinderSet R` satisfies
`IsZIndependentOnCylinder R f` if and only if $\partial_{\hat z} f(q) = (\hat\nabla f(q))_2 = 0$
for every $q \in \hat\Omega$. -/
theorem isZIndependentOnCylinder_iff_cgrad_two_eq_zero {R : ℝ} {f : Vec3 → ℂ}
    (hf : DifferentiableOn ℝ f (straightCylinderSet R)) :
    IsZIndependentOnCylinder R f ↔ ∀ q ∈ straightCylinderSet R, cgrad f q 2 = 0 := by
  rw [isZIndependentOnCylinder_iff]
  let e₂ : Vec3 := EuclideanSpace.single 2 (1 : ℝ)
  let L : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₂
  constructor
  · intro hZ q hq
    have hfq : DifferentiableAt ℝ f q :=
      hf.differentiableAt ((isOpen_straightCylinderSet R).mem_nhds hq)
    rw [cgrad_apply hfq 2]
    let γ : ℝ → Vec3 := fun t ↦ q + L t
    have hγ_fderiv : HasFDerivAt γ L 0 := L.hasFDerivAt.const_add q
    have hq0 : γ 0 = q := by simp [γ, L]
    have hfγ0 : HasFDerivAt f (fderiv ℝ f q) (γ 0) := hq0.symm ▸ hfq.hasFDerivAt
    have hcomp_fderiv : HasFDerivAt (f ∘ γ) ((fderiv ℝ f q).comp L) 0 :=
      hfγ0.comp 0 hγ_fderiv
    have hconst : f ∘ γ = fun _ : ℝ ↦ f q := by
      ext t
      have hγ_mem : γ t ∈ straightCylinderSet R := by
        simpa [γ, L, e₂, mem_straightCylinderSet_iff] using hq
      exact hZ hγ_mem hq (by simp [γ, L, e₂]) (by simp [γ, L, e₂])
    have hzero := hcomp_fderiv.unique (hconst ▸ hasFDerivAt_const (f q) (0 : ℝ))
    simpa [L] using congrArg (fun M : ℝ →L[ℝ] ℂ ↦ M 1) hzero
  · intro hgrad q₁ q₂ hq₁ hq₂ h0 h1
    let φ : ℝ → Vec3 := fun z ↦ vec3 (q₁ 0) (q₁ 1) 0 + L z
    have hφ_mem : ∀ z : ℝ, φ z ∈ straightCylinderSet R := fun z ↦ by
      simpa [φ, L, e₂, mem_straightCylinderSet_iff] using hq₁
    have hφ_fderiv : ∀ z : ℝ, HasFDerivAt (f ∘ φ) 0 z := fun z ↦ by
      have hfz : DifferentiableAt ℝ f (φ z) :=
        hf.differentiableAt ((isOpen_straightCylinderSet R).mem_nhds (hφ_mem z))
      have hdφ : HasFDerivAt φ L z := L.hasFDerivAt.const_add (vec3 (q₁ 0) (q₁ 1) 0)
      have hdz := hfz.hasFDerivAt.comp z hdφ
      have hz0 : (fderiv ℝ f (φ z)).comp L = 0 := by
        ext
        dsimp [L]
        rw [one_smul, ← cgrad_apply hfz 2]
        exact hgrad (φ z) (hφ_mem z)
      rwa [hz0] at hdz
    have hdiff_comp : Differentiable ℝ (f ∘ φ) := fun z ↦ (hφ_fderiv z).differentiableAt
    have hfderiv_zero : ∀ z : ℝ, fderiv ℝ (f ∘ φ) z = 0 := fun z ↦ (hφ_fderiv z).fderiv
    have hconst := is_const_of_fderiv_eq_zero hdiff_comp hfderiv_zero (q₁ 2) (q₂ 2)
    have hφ₁ : φ (q₁ 2) = q₁ := by ext i; fin_cases i <;> simp [φ, L, e₂]
    have hφ₂ : φ (q₂ 2) = q₂ := by ext i; fin_cases i <;> simp [φ, L, e₂, h0, h1]
    simpa only [Function.comp_apply, hφ₁, hφ₂] using hconst

private lemma realMatMulCVec_transpose_two_eq_realDotCVec_Z {aH bH R : ℝ} (ha : 0 < aH)
    (hR : 0 < R) (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R)
    (w : CVec 3) :
    realMatMulCVec (unbendingJacobian aH bH q).transpose w 2 =
      realDotCVec (helicalTransverseField aH bH R (unbendingMap aH bH q)) w := by
  rw [realMatMulCVec_apply, realDotCVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_apply, helicalTransverseField_unbendingMap_apply ha hR hd hq j]

/-- **Equivalence of straightened $\hat z$-independence and helical transversality**: for
$a_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, `PairwiseDisjointDisks aH bH R`, and
$U : \mathbb{R}^3 \to \mathbb{C}$ differentiable on $\Omega$, the pulled-back field
$\hat U = U \circ \Phi$ is independent of $\hat z$ on $\hat\Omega$ if and only if
$Z \cdot \nabla U = 0$ throughout $\Omega$. -/
theorem prop_ansatz_in_helix {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : DifferentiableOn ℝ U (helicalWaveguideSet aH bH R)) :
    IsZIndependentOnCylinder R (U ∘ unbendingMap aH bH) ↔
      ∀ p ∈ helicalWaveguideSet aH bH R,
        realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0 := by
  have hUhat_diff : DifferentiableOn ℝ (U ∘ unbendingMap aH bH) (straightCylinderSet R) :=
    hU.comp ((contDiff_unbendingMap aH bH).differentiable (by simp)).differentiableOn
      (mapsTo_unbendingMap ha bH hR)
  have hΩ_open : IsOpen (helicalWaveguideSet aH bH R) := isOpen_helicalWaveguideSet ha hR hRκ
  rw [isZIndependentOnCylinder_iff_cgrad_two_eq_zero hUhat_diff]
  have hpointwise : ∀ q ∈ straightCylinderSet R,
      cgrad (U ∘ unbendingMap aH bH) q 2 =
        realDotCVec (helicalTransverseField aH bH R (unbendingMap aH bH q))
          (cgrad U (unbendingMap aH bH q)) := fun q hq ↦ by
    have hp : unbendingMap aH bH q ∈ helicalWaveguideSet aH bH R :=
      mapsTo_unbendingMap ha bH hR hq
    rw [cgrad_comp_unbendingMap (hU.differentiableAt (hΩ_open.mem_nhds hp)),
      realMatMulCVec_transpose_two_eq_realDotCVec_Z ha hR hd hq]
  constructor
  · intro hcyl p hp
    rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
    rw [← hpointwise q hq]
    exact hcyl q hq
  · intro hhel q hq
    rw [hpointwise q hq]
    exact hhel (unbendingMap aH bH q) (mapsTo_unbendingMap ha bH hR hq)

/-- Characterization of `IsPropagatingHelicalTransverseMode` via $\hat z$-independence of
$\hat U = U \circ \Phi$ on the straightened cylinder $\hat\Omega$. -/
theorem isPropagatingHelicalTransverseMode_iff_isZIndependentOnCylinder {aH bH R k : ℝ}
    (ha : 0 < aH) (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹)
    (hd : PairwiseDisjointDisks aH bH R) (n : Vec3 → ℝ) (β : ℝ) {U : Vec3 → ℂ}
    (hU : DifferentiableOn ℝ U (helicalWaveguideSet aH bH R)) :
    IsPropagatingHelicalTransverseMode aH bH R k n β U ↔
      SolvesHelmholtzBVP (helicalWaveguideSet aH bH R) k n
        (phaseAnsatz (β : ℂ) (arclengthPhase aH bH R) U) ∧
        IsZIndependentOnCylinder R (U ∘ unbendingMap aH bH) := by
  rw [isPropagatingHelicalTransverseMode_iff, prop_ansatz_in_helix ha hR hRκ hd hU]

/-- Almost-everywhere equivalence between $\hat\Omega$ and $\Omega$ under the smooth bi-Lipschitz
diffeomorphism $\Phi$: $P \circ \Phi$ holds almost everywhere on $\hat\Omega$ if and only if $P$
holds almost everywhere on $\Omega$. -/
theorem ae_comp_unbendingMap_iff {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {P : Vec3 → Prop} :
    (∀ᵐ q ∂volume.restrict (straightCylinder R), P (unbendingMap aH bH q)) ↔
      (∀ᵐ p ∂volume.restrict (helicalWaveguide aH bH R ha hR hRκ), P p) := by
  rw [coe_straightCylinder, coe_helicalWaveguide]
  have hΩ_open : IsOpen (helicalWaveguideSet aH bH R) := isOpen_helicalWaveguideSet ha hR hRκ
  have hΩhat_open : IsOpen (straightCylinderSet R) := isOpen_straightCylinderSet R
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  constructor
  · intro hq
    have hΨ_diff : DifferentiableOn ℝ (unbendingInv aH bH R) (helicalWaveguideSet aH bH R) :=
      (contDiffOn_unbendingInv ha hR hRκ hd).differentiableOn (by simp)
    have hΨ_inj : InjOn (unbendingInv aH bH R) (helicalWaveguideSet aH bH R) :=
      (rightInvOn_unbendingInv ha hR hd).injOn
    have hc' : 0 < (1 + R * helixCurvature aH bH)⁻¹ := by positivity
    have hacΨ : ((volume.restrict (helicalWaveguideSet aH bH R)).map (unbendingInv aH bH R)) ≪
        volume.restrict (straightCylinderSet R) :=
      Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume hΩ_open hΨ_diff hΨ_inj
          (mapsTo_unbendingInv ha hR hd) hc'
          (fun _ hp ↦ le_abs_det_fderiv_unbendingInv ha hR hRκ hd hp))
    have hmΨ : AEMeasurable (unbendingInv aH bH R)
        (volume.restrict (helicalWaveguideSet aH bH R)) :=
      hΨ_diff.continuousOn.aemeasurable hΩ_open.measurableSet
    filter_upwards [ae_comp_of_map_absolutelyContinuous hmΨ hacΨ hq,
      ae_restrict_mem hΩ_open.measurableSet] with p hp_comp hp_mem
    rwa [rightInvOn_unbendingInv ha hR hd hp_mem] at hp_comp
  · intro hp
    have hΦ_diff : DifferentiableOn ℝ (unbendingMap aH bH) (straightCylinderSet R) :=
      ((contDiff_unbendingMap aH bH).differentiable (by simp)).differentiableOn
    have hΦ_inj : InjOn (unbendingMap aH bH) (straightCylinderSet R) :=
      (injOn_unbendingMap_iff ha bH hR).mpr hd
    have hc : 0 < 1 - R * helixCurvature aH bH := by
      have hm := mul_lt_mul_of_pos_right hRκ hκ
      rw [inv_mul_cancel₀ hκ.ne'] at hm
      linarith
    have hacΦ : ((volume.restrict (straightCylinderSet R)).map (unbendingMap aH bH)) ≪
        volume.restrict (helicalWaveguideSet aH bH R) :=
      Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume hΩhat_open hΦ_diff hΦ_inj
          (mapsTo_unbendingMap ha bH hR) hc
          (fun _ hq ↦ jacobianFactor_eq_abs_fderiv_det aH bH _ ▸
            (jacobianFactor_lower_bound ha hR hRκ hq).le))
    have hmΦ : AEMeasurable (unbendingMap aH bH) (volume.restrict (straightCylinderSet R)) :=
      hΦ_diff.continuousOn.aemeasurable hΩhat_open.measurableSet
    exact ae_comp_of_map_absolutelyContinuous hmΦ hacΦ hp

/-- Weak-gradient counterpart of helical transversality for $U \in H^1_{0,\mathrm{loc}}(\Omega)$:
$(\hat\nabla_{\mathrm{w}}(U \circ \Phi))_2 = 0$ almost everywhere on $\hat\Omega$ if and only if
$Z \cdot \nabla_{\mathrm{w}} U = 0$ almost everywhere on $\Omega$. -/
theorem cweakGrad_two_comp_unbendingMap_eq_zero_ae_iff {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U) :
    (∀ᵐ q ∂volume.restrict (straightCylinder R),
        cweakGrad (straightCylinder R) (U ∘ unbendingMap aH bH) q 2 = 0) ↔
      (∀ᵐ p ∂volume.restrict (helicalWaveguide aH bH R ha hR hRκ),
        realDotCVec (helicalTransverseField aH bH R p)
          (cweakGrad (helicalWaveguide aH bH R ha hR hRκ) U p) = 0) := by
  let Ω := helicalWaveguide aH bH R ha hR hRκ
  rw [← ae_comp_unbendingMap_iff ha hR hRκ hd
    (P := fun p ↦ realDotCVec (helicalTransverseField aH bH R p) (cweakGrad Ω U p) = 0)]
  have hchain : ∀ᵐ q ∂volume.restrict (straightCylinder R),
      cweakGrad (straightCylinder R) (U ∘ unbendingMap aH bH) q 2 =
        realDotCVec (helicalTransverseField aH bH R (unbendingMap aH bH q))
          (cweakGrad Ω U (unbendingMap aH bH q)) := by
    filter_upwards [ae_restrict_mem (straightCylinder R).isOpen.measurableSet,
      cweakGrad_comp_unbendingMap_ae ha hR hRκ hd hU] with q hq hUgrad
    rw [hUgrad, realMatMulCVec_transpose_two_eq_realDotCVec_Z ha hR hd
      (coe_straightCylinder R ▸ hq)]
  exact ⟨fun h ↦ by filter_upwards [h, hchain] with q hq hcq; rwa [← hcq],
    fun h ↦ by filter_upwards [h, hchain] with q hq hcq; rwa [hcq]⟩

/-- Non-vacuity witness for helical transversality: for any $a_{\mathrm{H}} > 0$, $R > 0$,
$R < \kappa^{-1}$, and `PairwiseDisjointDisks aH bH R`, there exists a smooth nonconstant complex
envelope $U \in C^\infty(\Omega; \mathbb{C})$ such that $U \circ \Phi$ is independent of $\hat z$
on $\hat\Omega$ and $Z \cdot \nabla U = 0$ throughout $\Omega$. -/
theorem exists_nonconst_transverse_envelope {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) :
    ∃ U : Vec3 → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) U (helicalWaveguideSet aH bH R) ∧
      (∃ p₁ ∈ helicalWaveguideSet aH bH R, ∃ p₂ ∈ helicalWaveguideSet aH bH R, U p₁ ≠ U p₂) ∧
      IsZIndependentOnCylinder R (U ∘ unbendingMap aH bH) ∧
      ∀ p ∈ helicalWaveguideSet aH bH R,
        realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0 := by
  let U : Vec3 → ℂ := fun p ↦ (unbendingInv aH bH R p 0 : ℂ)
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) U (helicalWaveguideSet aH bH R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_euclidean.mp contDiff_id 0).comp_contDiffOn
        (contDiffOn_unbendingInv ha hR hRκ hd))
  have hZind : IsZIndependentOnCylinder R (U ∘ unbendingMap aH bH) := by
    rw [isZIndependentOnCylinder_iff]
    intro q₁ q₂ hq₁ hq₂ h0 _
    simp only [U, Function.comp_apply, leftInvOn_unbendingInv ha hR hd hq₁,
      leftInvOn_unbendingInv ha hR hd hq₂, h0]
  have hZdot : ∀ p ∈ helicalWaveguideSet aH bH R,
      realDotCVec (helicalTransverseField aH bH R p) (cgrad U p) = 0 :=
    (prop_ansatz_in_helix ha hR hRκ hd (hcd.differentiableOn (by simp))).mp hZind
  let q₁ : Vec3 := vec3 0 0 0
  let q₂ : Vec3 := vec3 (R / 2) 0 0
  have hq₁ : q₁ ∈ straightCylinderSet R := by
    rw [mem_straightCylinderSet_iff]
    simp only [q₁, vec3_zero, vec3_one]
    nlinarith
  have hq₂ : q₂ ∈ straightCylinderSet R := by
    rw [mem_straightCylinderSet_iff]
    simp only [q₂, vec3_zero, vec3_one]
    nlinarith
  have hne : U (unbendingMap aH bH q₁) ≠ U (unbendingMap aH bH q₂) := by
    simp only [U, leftInvOn_unbendingInv ha hR hd hq₁, leftInvOn_unbendingInv ha hR hd hq₂,
      q₁, q₂, vec3_zero, ne_eq, Complex.ofReal_inj]
    linarith
  exact ⟨U, hcd, ⟨unbendingMap aH bH q₁, mapsTo_unbendingMap ha bH hR hq₁,
    unbendingMap aH bH q₂, mapsTo_unbendingMap ha bH hR hq₂, hne⟩, hZind, hZdot⟩

end Papers.arxiv_2506_03276
