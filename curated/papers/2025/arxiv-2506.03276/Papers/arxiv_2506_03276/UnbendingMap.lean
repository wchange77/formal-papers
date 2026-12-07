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

public import PaperLib.Analysis.Sobolev.ComplexW12.ZeroLoc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2506_03276.HelixGeometry

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Unbending Diffeomorphism, Pullback Metric Tensor, and Straightened Sobolev Bijection

This module formalizes Section 3.1, the phase pullback identities of Section 3.2, and the explicit
inverse formula of Section 5.2 of Jay Gopalakrishnan and Michael Neunteufel, *"Guided modes of
helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean axioms:

1. **Straightened cylinder and unbending map**: upright infinite circular cylinder $\hat\Omega$
   (`straightCylinderSet`, `straightCylinder`), horizontal slices $\hat\Gamma(s)$ (`cylinderSlice`),
   and smooth Frenet-frame unbending map $\Phi$ (`unbendingMap`), with $\Phi(\hat\Gamma(s)) = D(s)$,
   $\Phi(\hat\Omega) = \Omega$, and injectivity equivalence with `PairwiseDisjointDisks`.
2. **Jacobian matrix, pullback metric tensor, and inverse vector**: Jacobian $[\hat\nabla \Phi]$
   (`unbendingJacobian`), metric $\mathcal{C} = [\hat\nabla \Phi]^\top [\hat\nabla \Phi]$
   (`metricMatrix`), factor $J = |\det[\hat\nabla \Phi]|$ (`jacobianFactor`), drift vector
   $d = \mathcal{C}^{-1} e_{\hat z}$ (`metricInvEz`), bridges to `fderiv` and its adjoint, Frenet
   column formulas, and closed-form expressions for $\mathcal{C}$, $\det \mathcal{C}$, $J$, and $d$.
3. **Positivity, smooth inverse, phase gradient, and Sobolev bijection**: positivity bounds
   $J = 1 - \hat x \kappa = 1 - (\hat x / l)\cos\alpha > 1 - R\kappa > 0$ on $\hat\Omega$ for
   $R < \kappa^{-1}$, local invertibility via the inverse function theorem, openness of $\Omega$
   (`isOpen_helicalWaveguideSet`, `helicalWaveguide`), explicit inverse $\Phi^{-1}$
   (`unbendingInv`), $C^\infty$ smoothness of $\Phi^{-1}$ and $S$ on $\Omega$, phase gradient
   formulas, and the two-sided $H^1_{0,\mathrm{loc}}$ pullback equivalence with weak-gradient
   chain rules.

## Main declarations

- `Papers.arxiv_2506_03276.straightCylinderSet`, `Papers.arxiv_2506_03276.straightCylinder`,
  `Papers.arxiv_2506_03276.cylinderSlice`, `Papers.arxiv_2506_03276.unbendingMap`,
  `Papers.arxiv_2506_03276.unbendingMap_cylinderSlice`,
  `Papers.arxiv_2506_03276.unbendingMap_straightCylinderSet`,
  `Papers.arxiv_2506_03276.injOn_unbendingMap_iff`.
- `Papers.arxiv_2506_03276.unbendingJacobian`, `Papers.arxiv_2506_03276.metricMatrix`,
  `Papers.arxiv_2506_03276.jacobianFactor`, `Papers.arxiv_2506_03276.metricInvEz`,
  `Papers.arxiv_2506_03276.metricMatrix_eq`, `Papers.arxiv_2506_03276.det_metricMatrix`,
  `Papers.arxiv_2506_03276.jacobianFactor_eq`, `Papers.arxiv_2506_03276.metricInvEz_eq`.
- `Papers.arxiv_2506_03276.jacobianFactor_eq_sub_on_cylinder`,
  `Papers.arxiv_2506_03276.jacobianFactor_pos`,
  `Papers.arxiv_2506_03276.exists_openPartialHomeomorph_unbendingMap`,
  `Papers.arxiv_2506_03276.isOpen_helicalWaveguideSet`,
  `Papers.arxiv_2506_03276.helicalWaveguide`, `Papers.arxiv_2506_03276.unbendingInv`,
  `Papers.arxiv_2506_03276.contDiffOn_unbendingInv`,
  `Papers.arxiv_2506_03276.contDiffOn_arclengthPhase`.
- `Papers.arxiv_2506_03276.arclengthPhase_unbendingMap`,
  `Papers.arxiv_2506_03276.gradient_arclengthPhase_unbendingMap_eq_inv_transpose`,
  `Papers.arxiv_2506_03276.memW12ZeroLoc_comp_unbendingMap_iff`,
  `Papers.arxiv_2506_03276.weakGradRe_comp_unbendingMap_ae`,
  `Papers.arxiv_2506_03276.weakGradIm_comp_unbendingMap_ae`.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - `\label{eq:cyl-defn}`, `\label{eq:10a}` (lines 560–577):
    `straightCylinderSet`, `isOpen_straightCylinderSet`, `straightCylinder`, `cylinderSlice`,
    `unbendingMap`, `contDiff_unbendingMap`, `unbendingMap_cylinderSlice`,
    `unbendingMap_straightCylinderSet`, `mapsTo_unbendingMap`, `injOn_unbendingMap_iff`.
  - `\label{eq:C-d-J-0}`, Lemma 3.1, `\label{eq:110}` (lines 588–660): `unbendingJacobian`,
    `metricMatrix`, `jacobianFactor`, `metricInvEz`, `jacobianFactor_eq_abs_fderiv_det`,
    `fderiv_unbendingMap_apply`, `adjoint_fderiv_unbendingMap_apply`,
    `unbendingJacobian_col_zero`, `unbendingJacobian_col_one`, `unbendingJacobian_col_two`,
    `det_unbendingJacobian`, `metricMatrix_eq`, `det_metricMatrix`, `jacobianFactor_eq`,
    `isUnit_det_metricMatrix`, `metricMatrix_mulVec_metricInvEz`, `metricInvEz_eq`,
    `metricInvEz_two`.
  - Remark 3.2 (`\label{rem:J-positive}`, lines 662–688):
    `mul_helixCurvature_lt_one`, `jacobianFactor_eq_sub_on_cylinder`,
    `jacobianFactor_eq_cos_slopeAngle_on_cylinder`, `jacobianFactor_lower_bound`,
    `jacobianFactor_pos`, `exists_openPartialHomeomorph_unbendingMap`.
  - Pullback bijection and chain rules (`\label{eq:13}`, lines 692, 720–771) and
    explicit inverse formula (lines 1314–1320): `isOpen_helicalWaveguideSet`, `helicalWaveguide`,
    `unbendingInv`, `leftInvOn_unbendingInv`, `rightInvOn_unbendingInv`, `mapsTo_unbendingInv`,
    `contDiffOn_unbendingInv`, `contDiffOn_arclengthPhase`, `centerlineProj_unbendingMap`,
    `arclengthPhase_unbendingMap`, `gradient_arclengthPhase_comp_unbendingMap`,
    `gradient_arclengthPhase_unbendingMap`,
    `gradient_arclengthPhase_unbendingMap_eq_inv_transpose`,
    `memW12ZeroLoc_comp_unbendingMap_iff`, `weakGradRe_comp_unbendingMap_ae`,
    `weakGradIm_comp_unbendingMap_ae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter InnerProductGeometry Matrix MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ContDiff Gradient Matrix RealInnerProductSpace

/-! ### 1. Straightened Cylinder, Cross-Section Slices, and Unbending Map -/

/-- Infinite upright circular cylinder
$\hat\Omega = \{(\hat x, \hat y, \hat z) \in \mathbb{R}^3 : \hat x^2 + \hat y^2 < R^2\}$. -/
def straightCylinderSet (R : ℝ) : Set Vec3 := {q : Vec3 | q 0 ^ 2 + q 1 ^ 2 < R ^ 2}

theorem straightCylinderSet_def (R : ℝ) :
    straightCylinderSet R = {q : Vec3 | q 0 ^ 2 + q 1 ^ 2 < R ^ 2} := by rfl

@[simp] theorem mem_straightCylinderSet_iff {R : ℝ} {q : Vec3} :
    q ∈ straightCylinderSet R ↔ q 0 ^ 2 + q 1 ^ 2 < R ^ 2 := by rfl

/-- The upright circular cylinder `straightCylinderSet R` is an open subset of `Vec3`. -/
theorem isOpen_straightCylinderSet (R : ℝ) : IsOpen (straightCylinderSet R) :=
  isOpen_lt (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
    continuous_const

/-- The upright infinite circular cylinder $\hat\Omega$ packaged as `Opens Vec3`. -/
def straightCylinder (R : ℝ) : Opens Vec3 := ⟨straightCylinderSet R, isOpen_straightCylinderSet R⟩

theorem straightCylinder_def (R : ℝ) :
    straightCylinder R = ⟨straightCylinderSet R, isOpen_straightCylinderSet R⟩ := by rfl

@[simp] theorem coe_straightCylinder (R : ℝ) :
    (straightCylinder R : Set Vec3) = straightCylinderSet R := by rfl

@[simp] theorem mem_straightCylinder_iff {R : ℝ} {q : Vec3} :
    q ∈ straightCylinder R ↔ q 0 ^ 2 + q 1 ^ 2 < R ^ 2 := by rfl

/-- First transverse coordinate bound $|\hat x| < R$ on `straightCylinderSet R` ($R > 0$). -/
theorem abs_zero_lt_of_mem_straightCylinderSet {R : ℝ} (hR : 0 < R) {q : Vec3}
    (hq : q ∈ straightCylinderSet R) : |q 0| < R :=
  (sq_lt_sq₀ (abs_nonneg _) hR.le).mp
    (sq_abs (q 0) ▸ lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg (q 1))) hq)

/-- Second transverse coordinate bound $|\hat y| < R$ on `straightCylinderSet R` ($R > 0$). -/
theorem abs_one_lt_of_mem_straightCylinderSet {R : ℝ} (hR : 0 < R) {q : Vec3}
    (hq : q ∈ straightCylinderSet R) : |q 1| < R :=
  (sq_lt_sq₀ (abs_nonneg _) hR.le).mp
    (sq_abs (q 1) ▸ lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg (q 0))) hq)

/-- Horizontal cross-section disk slice $\hat\Gamma(s) = \{q \in \hat\Omega : q_2 = s\}$. -/
def cylinderSlice (R s : ℝ) : Set Vec3 := {q ∈ straightCylinderSet R | q 2 = s}

theorem cylinderSlice_def (R s : ℝ) :
    cylinderSlice R s = {q ∈ straightCylinderSet R | q 2 = s} := by rfl

@[simp] theorem mem_cylinderSlice_iff {R s : ℝ} {q : Vec3} :
    q ∈ cylinderSlice R s ↔ q ∈ straightCylinderSet R ∧ q 2 = s := by rfl

/-- Every horizontal slice `cylinderSlice R s` is contained in `straightCylinderSet R`. -/
theorem cylinderSlice_subset_straightCylinderSet (R s : ℝ) :
    cylinderSlice R s ⊆ straightCylinderSet R := fun _ hq ↦ hq.1

/-- `straightCylinderSet R` is the union over $s \in \mathbb{R}$ of `cylinderSlice R s`. -/
theorem iUnion_cylinderSlice (R : ℝ) : (⋃ s : ℝ, cylinderSlice R s) = straightCylinderSet R := by
  ext q; simp only [mem_iUnion, mem_cylinderSlice_iff]
  exact ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ ⟨q 2, hq, rfl⟩⟩

/-- Smooth Frenet-frame unbending map
$\Phi(\hat x, \hat y, \hat z) = \gamma(\hat z) + \hat x N(\hat z) + \hat y B(\hat z)$. -/
noncomputable def unbendingMap (aH bH : ℝ) (q : Vec3) : Vec3 :=
  helix aH bH (q 2) + (q 0) • helixNormal aH bH (q 2) + (q 1) • helixBinormal aH bH (q 2)

theorem unbendingMap_def (aH bH : ℝ) :
    unbendingMap aH bH = fun q ↦
      helix aH bH (q 2) + (q 0) • helixNormal aH bH (q 2) + (q 1) • helixBinormal aH bH (q 2) := by
  rfl

theorem unbendingMap_apply (aH bH : ℝ) (q : Vec3) :
    unbendingMap aH bH q =
      helix aH bH (q 2) + (q 0) • helixNormal aH bH (q 2) + (q 1) • helixBinormal aH bH (q 2) := by
  rfl

/-- Explicit vertical coordinate of $\Phi(\hat x, \hat y, \hat z)$ for $a_{\mathrm{H}} > 0$:
$\Phi(\hat x, \hat y, \hat z)_2 = (b_{\mathrm{H}} \hat z + a_{\mathrm{H}} \hat y) / l$. -/
theorem unbendingMap_two {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    unbendingMap aH bH q 2 = (bH * q 2 + aH * q 1) / helixScale aH bH := by
  rw [unbendingMap_apply, helixNormal_eq ha, helixBinormal_eq ha]
  simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    helix_two, vec3_two, mul_zero, neg_zero, add_zero]
  ring

private lemma eq_vec3_coords (v : Vec3) : v = vec3 (v 0) (v 1) (v 2) := by
  ext j; fin_cases j <;> simp

private lemma contDiff_vec3_local {n : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun s ↦ vec3 (f₀ s) (f₁ s) (f₂ s)) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, vec3_zero] using h₀
  · simpa only [Fin.mk_one, Fin.isValue, vec3_one] using h₁
  · simpa only [Fin.reduceFinMk, Fin.isValue, vec3_two] using h₂

private lemma contDiff_helixNormal_all (aH bH : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (helixNormal aH bH) := by
  rcases lt_trichotomy aH 0 with ha_neg | rfl | ha_pos
  · have hsym : helixNormal aH bH = fun s ↦
        vec3 (Real.cos (s / helixScale aH bH)) (Real.sin (s / helixScale aH bH)) 0 := by
      ext s i
      have hpos : 0 < -aH := neg_pos.mpr ha_neg
      have hl_eq : helixScale (-aH) bH = helixScale aH bH := by simp [helixScale_def]
      have hnorm_neg : ∀ u : Vec3, ‖vec3 (-u 0) (-u 1) (u 2)‖ = ‖u‖ := fun u ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sq_vec3]; conv_rhs => rw [eq_vec3_coords u, norm_sq_vec3]
        ring
      let Q : Vec3 →ₗᵢ[ℝ] Vec3 :=
        { toFun := fun v ↦ vec3 (-v 0) (-v 1) (v 2)
          map_add' := fun u v ↦ by ext j; fin_cases j <;> simp <;> ring
          map_smul' := fun c u ↦ by ext j; fin_cases j <;> simp
          norm_map' := hnorm_neg }
      have hhelix_Q : (fun r ↦ Q (helix (-aH) bH r) + 0) = helix aH bH := by
        ext r j; fin_cases j <;> simp [Q, helix_apply, hl_eq]
      have hN := principalNormal_rigidMotion Q 0
        (((contDiff_helix (-aH) bH).of_le (by simp)).contDiffAt (x := s))
      rw [hhelix_Q, ← helixNormal_apply, ← helixNormal_apply, helixNormal_eq hpos] at hN
      rw [hN]; fin_cases i <;> simp [Q, hl_eq]
    rw [hsym]
    exact contDiff_vec3_local (Real.contDiff_cos.comp (contDiff_id.div_const _))
      (Real.contDiff_sin.comp (contDiff_id.div_const _)) contDiff_const
  · have hzero : helixNormal 0 bH = 0 := by
      ext s i
      have hd1 : deriv (helix 0 bH) = fun _ ↦ (helixScale 0 bH)⁻¹ • vec3 0 0 bH := by
        ext r; simp [deriv_helix]
      have hd2 : deriv (deriv (helix 0 bH)) s = 0 := by rw [hd1]; exact deriv_const s _
      rw [helixNormal_apply, principalNormal_def, curveNormalAccel_def, hd2]; simp
    rw [hzero]; exact contDiff_const
  · exact contDiff_helixNormal ha_pos bH

private lemma contDiff_helixBinormal_all (aH bH : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (helixBinormal aH bH) := by
  have hTi := fun j ↦ contDiff_euclidean.mp (contDiff_helixTangent aH bH) j
  have hNi := fun j ↦ contDiff_euclidean.mp (contDiff_helixNormal_all aH bH) j
  rw [funext (helixBinormal_eq_cross3 aH bH)]
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, cross3_apply_zero] using
      ((hTi 1).mul (hNi 2)).sub ((hTi 2).mul (hNi 1))
  · simpa only [Fin.mk_one, Fin.isValue, cross3_apply_one] using
      ((hTi 2).mul (hNi 0)).sub ((hTi 0).mul (hNi 2))
  · simpa only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two] using
      ((hTi 0).mul (hNi 1)).sub ((hTi 1).mul (hNi 0))

/-- The unbending map $\Phi : \mathbb{R}^3 \to \mathbb{R}^3$ is globally $C^\infty$ smooth for all
parameters $a_{\mathrm{H}}, b_{\mathrm{H}} \in \mathbb{R}$. -/
theorem contDiff_unbendingMap (aH bH : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (unbendingMap aH bH) := by
  rw [unbendingMap_def]
  have hp : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 ↦ q i) :=
    contDiff_euclidean.mp contDiff_id
  exact (((contDiff_helix aH bH).comp (hp 2)).add
    ((hp 0).smul ((contDiff_helixNormal_all aH bH).comp (hp 2)))).add
    ((hp 1).smul ((contDiff_helixBinormal_all aH bH).comp (hp 2)))

/-- For $a_{\mathrm{H}} > 0$ and $R > 0$, $\Phi$ maps each horizontal slice $\hat\Gamma(s)$ onto
the transverse waveguide disk $D(s)$. -/
theorem unbendingMap_cylinderSlice {aH : ℝ} (ha : 0 < aH) (bH : ℝ) {R : ℝ} (hR : 0 < R)
    (s : ℝ) : unbendingMap aH bH '' cylinderSlice R s = transverseDisk aH bH R s := by
  ext p; constructor
  · rintro ⟨q, ⟨hq_cyl, rfl⟩, rfl⟩
    exact (mem_transverseDisk_iff_exists ha bH hR (q 2)).mpr ⟨q 0, q 1, hq_cyl, rfl⟩
  · intro hp
    obtain ⟨x, y, hxy, rfl⟩ := (mem_transverseDisk_iff_exists ha bH hR s).mp hp
    exact ⟨vec3 x y s, by simp [cylinderSlice_def, straightCylinderSet_def, hxy],
      by simp [unbendingMap_apply]⟩

/-- For $a_{\mathrm{H}} > 0$, $\Phi$ is injective on each horizontal cross-section slice
$\hat\Gamma(s)$. -/
theorem injOn_unbendingMap_cylinderSlice {aH : ℝ} (ha : 0 < aH) (bH R s : ℝ) :
    InjOn (unbendingMap aH bH) (cylinderSlice R s) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have hs₁ : q₁ 2 = s := hq₁.2
  have hs₂ : q₂ 2 = s := hq₂.2
  have hfr := isRightHandedFrame3_helix ha bH s
  rw [unbendingMap_apply, unbendingMap_apply, hs₁, hs₂] at heq
  have hdiff : (q₁ 0 - q₂ 0) • helixNormal aH bH s +
      (q₁ 1 - q₂ 1) • helixBinormal aH bH s = 0 := by
    rw [← sub_eq_zero.mpr heq]; module
  have h0 : q₁ 0 = q₂ 0 := by
    have hin := congrArg (fun v ↦ ⟪helixNormal aH bH s, v⟫) hdiff
    simp only [inner_add_right, real_inner_smul_right, hfr.inner_n_n, hfr.inner_n_b,
      inner_zero_right, mul_one, mul_zero, add_zero] at hin
    linarith
  have h1 : q₁ 1 = q₂ 1 := by
    have hin := congrArg (fun v ↦ ⟪helixBinormal aH bH s, v⟫) hdiff
    simp only [inner_add_right, real_inner_smul_right, hfr.inner_b_n, hfr.inner_b_b,
      inner_zero_right, mul_one, mul_zero, zero_add] at hin
    linarith
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact hs₁.trans hs₂.symm

/-- For $a_{\mathrm{H}} > 0$ and $R > 0$, $\Phi$ maps the straight cylinder $\hat\Omega$ onto the
helical waveguide domain $\Omega$. -/
theorem unbendingMap_straightCylinderSet {aH : ℝ} (ha : 0 < aH) (bH : ℝ) {R : ℝ} (hR : 0 < R) :
    unbendingMap aH bH '' straightCylinderSet R = helicalWaveguideSet aH bH R := by
  rw [← iUnion_cylinderSlice, image_iUnion]
  simp_rw [unbendingMap_cylinderSlice ha bH hR, helicalWaveguideSet_def]

/-- For $a_{\mathrm{H}} > 0$ and $R > 0$, `unbendingMap aH bH` maps `straightCylinderSet R` into
`helicalWaveguideSet aH bH R`. -/
theorem mapsTo_unbendingMap {aH : ℝ} (ha : 0 < aH) (bH : ℝ) {R : ℝ} (hR : 0 < R) :
    MapsTo (unbendingMap aH bH) (straightCylinderSet R) (helicalWaveguideSet aH bH R) :=
  mapsTo_iff_image_subset.mpr (unbendingMap_straightCylinderSet ha bH hR).subset

/-- Global injectivity of $\Phi$ on $\hat\Omega$ ($a_{\mathrm{H}} > 0$, $R > 0$) is equivalent to
pairwise disjointness of the transverse disks $D(s)$ (`PairwiseDisjointDisks aH bH R`). -/
theorem injOn_unbendingMap_iff {aH : ℝ} (ha : 0 < aH) (bH : ℝ) {R : ℝ} (hR : 0 < R) :
    InjOn (unbendingMap aH bH) (straightCylinderSet R) ↔ PairwiseDisjointDisks aH bH R := by
  constructor
  · intro hinj
    rw [pairwiseDisjointDisks_iff]
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    rw [← unbendingMap_cylinderSlice ha bH hR s₁] at hp₁
    rw [← unbendingMap_cylinderSlice ha bH hR s₂] at hp₂
    rcases hp₁ with ⟨q₁, ⟨hq₁, hs₁⟩, rfl⟩
    rcases hp₂ with ⟨q₂, ⟨hq₂, hs₂⟩, heq⟩
    exact hne (hs₁.symm.trans (congrArg (fun v : Vec3 ↦ v 2) (hinj hq₁ hq₂ heq.symm) |>.trans hs₂))
  · intro hd q₁ hq₁ q₂ hq₂ heq
    have hm₁ : unbendingMap aH bH q₁ ∈ transverseDisk aH bH R (q₁ 2) :=
      (unbendingMap_cylinderSlice ha bH hR (q₁ 2)).subset ⟨q₁, ⟨hq₁, rfl⟩, rfl⟩
    have hm₂ : unbendingMap aH bH q₂ ∈ transverseDisk aH bH R (q₂ 2) :=
      (unbendingMap_cylinderSlice ha bH hR (q₂ 2)).subset ⟨q₂, ⟨hq₂, rfl⟩, rfl⟩
    rw [heq] at hm₁
    exact injOn_unbendingMap_cylinderSlice ha bH R (q₂ 2) ⟨hq₁, hd.eq_of_mem hm₁ hm₂⟩ ⟨hq₂, rfl⟩ heq

/-! ### 2. Jacobian Matrix, Pullback Metric Tensor, Jacobian Factor, and Inverse Vector -/

/-- The $3 \times 3$ Jacobian matrix $[\hat\nabla \Phi](q)$ of `unbendingMap aH bH` in the
standard basis of `Vec3`, with $(i, j)$ entry $\partial_j \Phi_i(q)$. -/
noncomputable def unbendingJacobian (aH bH : ℝ) (q : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (unbendingMap aH bH) q (EuclideanSpace.single j 1) i

theorem unbendingJacobian_def (aH bH : ℝ) (q : Vec3) :
    unbendingJacobian aH bH q =
      Matrix.of fun i j ↦ fderiv ℝ (unbendingMap aH bH) q (EuclideanSpace.single j 1) i := by
  rfl

@[simp] theorem unbendingJacobian_apply (aH bH : ℝ) (q : Vec3) (i j : Fin 3) :
    unbendingJacobian aH bH q i j =
      fderiv ℝ (unbendingMap aH bH) q (EuclideanSpace.single j 1) i := by rfl

/-- Pullback metric matrix $\mathcal{C}(q) = [\hat\nabla \Phi(q)]^\top [\hat\nabla \Phi(q)]$. -/
noncomputable def metricMatrix (aH bH : ℝ) (q : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (unbendingJacobian aH bH q).transpose * unbendingJacobian aH bH q

theorem metricMatrix_def (aH bH : ℝ) (q : Vec3) :
    metricMatrix aH bH q =
      (unbendingJacobian aH bH q).transpose * unbendingJacobian aH bH q := by rfl

/-- `metricMatrix aH bH q` is symmetric for every $q \in \mathbb{R}^3$. -/
@[simp] theorem transpose_metricMatrix (aH bH : ℝ) (q : Vec3) :
    (metricMatrix aH bH q).transpose = metricMatrix aH bH q := by
  rw [metricMatrix_def, transpose_mul, transpose_transpose]

/-- Jacobian determinant factor $J(q) = |\det [\hat\nabla \Phi(q)]|$. -/
noncomputable def jacobianFactor (aH bH : ℝ) (q : Vec3) : ℝ := |(unbendingJacobian aH bH q).det|

theorem jacobianFactor_def (aH bH : ℝ) (q : Vec3) :
    jacobianFactor aH bH q = |(unbendingJacobian aH bH q).det| := by rfl

/-- `jacobianFactor aH bH q` is nonnegative everywhere. -/
theorem jacobianFactor_nonneg (aH bH : ℝ) (q : Vec3) : 0 ≤ jacobianFactor aH bH q := abs_nonneg _

/-- Auxiliary drift vector $d(q) = \mathcal{C}(q)^{-1} e_{\hat z}$ in `Vec3`. -/
noncomputable def metricInvEz (aH bH : ℝ) (q : Vec3) : Vec3 :=
  toLp 2 ((metricMatrix aH bH q)⁻¹ *ᵥ ![0, 0, 1])

theorem metricInvEz_def (aH bH : ℝ) (q : Vec3) :
    metricInvEz aH bH q = toLp 2 ((metricMatrix aH bH q)⁻¹ *ᵥ ![0, 0, 1]) := by rfl

private lemma inner_euclideanSingle_one (u : Vec3) (j : Fin 3) :
    ⟪u, EuclideanSpace.single j (1 : ℝ)⟫ = u j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [dotProduct]

private lemma eq_sum_euclideanSingle (v : Vec3) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;> simp

private lemma clm_toMatrix_basisFun (L : Vec3 →L[ℝ] Vec3) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap =
      Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i := by
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Matrix representation of `fderiv ℝ (unbendingMap aH bH) q` in the standard orthonormal basis
of `Vec3`. -/
theorem unbendingJacobian_eq_toMatrix (aH bH : ℝ) (q : Vec3) :
    unbendingJacobian aH bH q =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (fderiv ℝ (unbendingMap aH bH) q).toLinearMap :=
  (clm_toMatrix_basisFun _).symm

/-- Agreement of `(unbendingJacobian aH bH q).det` with `(fderiv ℝ (unbendingMap aH bH) q).det`. -/
theorem unbendingJacobian_det_eq_fderiv_det (aH bH : ℝ) (q : Vec3) :
    (unbendingJacobian aH bH q).det = (fderiv ℝ (unbendingMap aH bH) q).det := by
  rw [unbendingJacobian_eq_toMatrix, LinearMap.det_toMatrix]

/-- Agreement of `jacobianFactor aH bH q` with `|(fderiv ℝ (unbendingMap aH bH) q).det|`. -/
theorem jacobianFactor_eq_abs_fderiv_det (aH bH : ℝ) (q : Vec3) :
    jacobianFactor aH bH q = |(fderiv ℝ (unbendingMap aH bH) q).det| := by
  rw [jacobianFactor_def, unbendingJacobian_det_eq_fderiv_det]

/-- Matrix-vector representation of `fderiv ℝ (unbendingMap aH bH) q` on `Vec3`. -/
theorem ofLp_fderiv_unbendingMap (aH bH : ℝ) (q v : Vec3) :
    (fderiv ℝ (unbendingMap aH bH) q v).ofLp = unbendingJacobian aH bH q *ᵥ v.ofLp := by
  ext i
  conv_lhs => rw [eq_sum_euclideanSingle v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Fin.sum_univ_three, unbendingJacobian_apply]
  ring

/-- Coordinatewise action of `fderiv ℝ (unbendingMap aH bH) q` via `unbendingJacobian`. -/
theorem fderiv_unbendingMap_apply (aH bH : ℝ) (q v : Vec3) (i : Fin 3) :
    fderiv ℝ (unbendingMap aH bH) q v i = (unbendingJacobian aH bH q *ᵥ v.ofLp) i :=
  congrFun (ofLp_fderiv_unbendingMap aH bH q v) i

/-- Matrix-vector representation of `(fderiv ℝ (unbendingMap aH bH) q).adjoint` via the transpose
`(unbendingJacobian aH bH q).transpose`. -/
theorem ofLp_adjoint_fderiv_unbendingMap (aH bH : ℝ) (q w : Vec3) :
    ((fderiv ℝ (unbendingMap aH bH) q).adjoint w).ofLp =
      (unbendingJacobian aH bH q).transpose *ᵥ w.ofLp := by
  ext j
  change ((fderiv ℝ (unbendingMap aH bH) q).adjoint w) j = _
  rw [← inner_euclideanSingle_one _ j, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [mulVec, dotProduct, transpose_apply, unbendingJacobian_apply, mul_comm]

/-- Coordinatewise action of `(fderiv ℝ (unbendingMap aH bH) q).adjoint` via the transpose of
`unbendingJacobian`. -/
theorem adjoint_fderiv_unbendingMap_apply (aH bH : ℝ) (q w : Vec3) (i : Fin 3) :
    (fderiv ℝ (unbendingMap aH bH) q).adjoint w i =
      ((unbendingJacobian aH bH q).transpose *ᵥ w.ofLp) i :=
  congrFun (ofLp_adjoint_fderiv_unbendingMap aH bH q w) i

private noncomputable def unbendingColTwo (aH bH : ℝ) (q : Vec3) : Vec3 :=
  (1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
    (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
    (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)

private lemma hasFDerivAt_unbendingMap {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    HasFDerivAt (unbendingMap aH bH)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).smulRight (helixNormal aH bH (q 2)) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).smulRight (helixBinormal aH bH (q 2)) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).smulRight (unbendingColTwo aH bH q)) q := by
  let π₀ : Vec3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let π₁ : Vec3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  let π₂ : Vec3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hγ : HasDerivAt (helix aH bH) (helixTangent aH bH (π₂ q)) (π₂ q) := by
    rw [helixTangent_eq_deriv (Or.inl ha)]
    exact ((contDiff_helix aH bH).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hN : HasDerivAt (helixNormal aH bH)
      (-(helixCurvature aH bH) • helixTangent aH bH (π₂ q) +
        helixTorsion aH bH • helixBinormal aH bH (π₂ q)) (π₂ q) := by
    rw [← deriv_helixNormal ha]
    exact ((contDiff_helixNormal ha bH).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hB : HasDerivAt (helixBinormal aH bH)
      (-(helixTorsion aH bH) • helixNormal aH bH (π₂ q)) (π₂ q) := by
    rw [← deriv_helixBinormal ha]
    exact ((contDiff_helixBinormal ha bH).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hsum := ((hγ.hasFDerivAt.comp q π₂.hasFDerivAt).add
    (π₀.hasFDerivAt.smul (hN.hasFDerivAt.comp q π₂.hasFDerivAt))).add
    (π₁.hasFDerivAt.smul (hB.hasFDerivAt.comp q π₂.hasFDerivAt))
  refine (hsum.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v i
  simp [π₀, π₁, π₂, unbendingColTwo]
  ring

/-- Explicit Frenet-frame action of `fderiv ℝ (unbendingMap aH bH) q` on $v \in \mathbb{R}^3$ for
$a_{\mathrm{H}} > 0$. -/
theorem fderiv_unbendingMap_eq {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q v : Vec3) :
    fderiv ℝ (unbendingMap aH bH) q v =
      v 0 • helixNormal aH bH (q 2) + v 1 • helixBinormal aH bH (q 2) +
        v 2 • ((1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
          (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
          (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)) := by
  rw [(hasFDerivAt_unbendingMap ha bH q).fderiv]; rfl

/-- First column of `unbendingJacobian`: $\partial_{\hat x} \Phi(q) = N(q_2)$
($a_{\mathrm{H}} > 0$). -/
theorem unbendingJacobian_col_zero {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) (i : Fin 3) :
    unbendingJacobian aH bH q i 0 = helixNormal aH bH (q 2) i := by
  rw [unbendingJacobian_apply, fderiv_unbendingMap_eq ha]; simp

/-- Second column of `unbendingJacobian`: $\partial_{\hat y} \Phi(q) = B(q_2)$
($a_{\mathrm{H}} > 0$). -/
theorem unbendingJacobian_col_one {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) (i : Fin 3) :
    unbendingJacobian aH bH q i 1 = helixBinormal aH bH (q 2) i := by
  rw [unbendingJacobian_apply, fderiv_unbendingMap_eq ha]; simp

/-- Third column of `unbendingJacobian` ($a_{\mathrm{H}} > 0$):
$\partial_{\hat z} \Phi(q) = (1 - q_0 \kappa) T(q_2) + q_0 \tau B(q_2) - q_1 \tau N(q_2)$. -/
theorem unbendingJacobian_col_two {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) (i : Fin 3) :
    unbendingJacobian aH bH q i 2 =
      ((1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
        (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
        (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)) i := by
  rw [unbendingJacobian_apply, fderiv_unbendingMap_eq ha]; simp

private lemma det_matrix_cols_eq_tripleProduct3 (c₀ c₁ c₂ : Vec3) :
    (Matrix.of fun i j ↦ (![c₀, c₁, c₂] j : Vec3) i).det = tripleProduct3 c₀ c₁ c₂ := by
  rw [Matrix.det_fin_three, tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

private lemma unbendingJacobian_eq_cols {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    unbendingJacobian aH bH q = Matrix.of fun i j ↦
      (![helixNormal aH bH (q 2), helixBinormal aH bH (q 2),
        unbendingColTwo aH bH q] j : Vec3) i := by
  ext i j; fin_cases j
  · exact unbendingJacobian_col_zero ha bH q i
  · exact unbendingJacobian_col_one ha bH q i
  · exact unbendingJacobian_col_two ha bH q i

/-- Signed Jacobian determinant $\det [\hat\nabla \Phi(q)] = 1 - q_0 \kappa$ for
$a_{\mathrm{H}} > 0$. -/
theorem det_unbendingJacobian {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    (unbendingJacobian aH bH q).det = 1 - q 0 * helixCurvature aH bH := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  rw [unbendingJacobian_eq_cols ha, det_matrix_cols_eq_tripleProduct3, tripleProduct3_def]
  dsimp only [unbendingColTwo]
  rw [cross3_sub_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
    cross3_smul_right, hfr.cross3_b_t, cross3_self, hfr.cross3_b_n, smul_zero, add_zero,
    smul_neg, sub_neg_eq_add, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hfr.inner_n_n, hfr.inner_n_t]
  ring

/-- Signed Fréchet-derivative determinant $\det(D\Phi(q)) = 1 - q_0 \kappa$ for
$a_{\mathrm{H}} > 0$. -/
theorem fderiv_unbendingMap_det {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    (fderiv ℝ (unbendingMap aH bH) q).det = 1 - q 0 * helixCurvature aH bH := by
  rw [← unbendingJacobian_det_eq_fderiv_det, det_unbendingJacobian ha]

/-- Closed-form $3 \times 3$ pullback metric matrix $\mathcal{C}(q) = [\hat\nabla \Phi]^\top
[\hat\nabla \Phi]$ for $a_{\mathrm{H}} > 0$. -/
theorem metricMatrix_eq {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    metricMatrix aH bH q =
      Matrix.of
        ![![1, 0, -(q 1) * helixTorsion aH bH],
          ![0, 1, q 0 * helixTorsion aH bH],
          ![-(q 1) * helixTorsion aH bH, q 0 * helixTorsion aH bH,
            (1 - q 0 * helixCurvature aH bH) ^ 2 +
              (q 0 ^ 2 + q 1 ^ 2) * helixTorsion aH bH ^ 2]] := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  let cols : Fin 3 → Vec3 :=
    ![helixNormal aH bH (q 2), helixBinormal aH bH (q 2), unbendingColTwo aH bH q]
  have hentry : ∀ i j : Fin 3, metricMatrix aH bH q i j = ⟪cols i, cols j⟫ := fun i j ↦ by
    rw [metricMatrix_def, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    simp only [dotProduct, Matrix.transpose_apply, unbendingJacobian_eq_cols ha, Matrix.of_apply,
      cols]
  ext i j; rw [hentry i j]
  fin_cases i <;> fin_cases j <;>
    simp only [cols, unbendingColTwo, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hfr.inner_t_t, hfr.inner_n_n,
      hfr.inner_b_b, hfr.inner_t_n, hfr.inner_n_t, hfr.inner_t_b, hfr.inner_b_t, hfr.inner_n_b,
      hfr.inner_b_n] <;>
    ring

/-- Determinant of the metric matrix: $\det \mathcal{C}(q) = J(q)^2$. -/
theorem det_metricMatrix_eq_jacobianFactor_sq (aH bH : ℝ) (q : Vec3) :
    (metricMatrix aH bH q).det = jacobianFactor aH bH q ^ 2 := by
  rw [metricMatrix_def, det_mul, det_transpose, jacobianFactor_def, sq_abs, sq]

/-- Closed-form metric determinant $\det \mathcal{C}(q) = (1 - q_0 \kappa)^2$ for
$a_{\mathrm{H}} > 0$. -/
theorem det_metricMatrix {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    (metricMatrix aH bH q).det = (1 - q 0 * helixCurvature aH bH) ^ 2 := by
  rw [metricMatrix_eq ha, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Closed-form Jacobian factor $J(q) = |1 - q_0 \kappa|$ for $a_{\mathrm{H}} > 0$. -/
theorem jacobianFactor_eq {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    jacobianFactor aH bH q = |1 - q 0 * helixCurvature aH bH| := by
  rw [jacobianFactor_def, det_unbendingJacobian ha]

/-- When $1 - q_0 \kappa \neq 0$ ($a_{\mathrm{H}} > 0$), `unbendingJacobian aH bH q` has unit
determinant. -/
theorem isUnit_det_unbendingJacobian {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    IsUnit (unbendingJacobian aH bH q).det :=
  (det_unbendingJacobian ha bH q) ▸ isUnit_iff_ne_zero.mpr hJ

/-- When $1 - q_0 \kappa \neq 0$ ($a_{\mathrm{H}} > 0$), `metricMatrix aH bH q` is nonsingular. -/
theorem isUnit_det_metricMatrix {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    IsUnit (metricMatrix aH bH q).det :=
  (det_metricMatrix ha bH q) ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hJ)

/-- Factorization $\mathcal{C}(q)^{-1} = [\hat\nabla \Phi(q)]^{-1} [\hat\nabla \Phi(q)]^{-\top}$
whenever $1 - q_0 \kappa \neq 0$ ($a_{\mathrm{H}} > 0$). -/
theorem metricMatrix_inv_eq {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    (metricMatrix aH bH q)⁻¹ =
      (unbendingJacobian aH bH q)⁻¹ * (unbendingJacobian aH bH q)⁻¹.transpose := by
  have hu := isUnit_det_unbendingJacobian ha hJ
  have hut : IsUnit (unbendingJacobian aH bH q).transpose.det := by rwa [det_transpose]
  rw [metricMatrix_def]
  refine inv_eq_left_inv ?_
  calc
    (unbendingJacobian aH bH q)⁻¹ * (unbendingJacobian aH bH q)⁻¹.transpose *
        ((unbendingJacobian aH bH q).transpose * unbendingJacobian aH bH q)
        = (unbendingJacobian aH bH q)⁻¹ *
            ((unbendingJacobian aH bH q)⁻¹.transpose * (unbendingJacobian aH bH q).transpose) *
            unbendingJacobian aH bH q := by simp only [Matrix.mul_assoc]
    _ = (unbendingJacobian aH bH q)⁻¹ * 1 * unbendingJacobian aH bH q := by
          rw [transpose_nonsing_inv, nonsing_inv_mul _ hut]
    _ = 1 := by simpa using nonsing_inv_mul _ hu

/-- Defining linear system $\mathcal{C}(q) d(q) = e_{\hat z}$ when $1 - q_0 \kappa \neq 0$
($a_{\mathrm{H}} > 0$). -/
theorem metricMatrix_mulVec_metricInvEz {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    metricMatrix aH bH q *ᵥ (metricInvEz aH bH q).ofLp = ![0, 0, 1] := by
  rw [metricInvEz_def, ofLp_toLp, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_det_metricMatrix ha hJ), one_mulVec]

/-- Closed-form formula $d(q) = J(q)^{-2} (q_1 \tau, -q_0 \tau, 1)^\top$ whenever
$1 - q_0 \kappa \neq 0$ ($a_{\mathrm{H}} > 0$). -/
theorem metricInvEz_eq {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    metricInvEz aH bH q =
      (jacobianFactor aH bH q)⁻¹ ^ 2 •
        vec3 (q 1 * helixTorsion aH bH) (-(q 0) * helixTorsion aH bH) 1 := by
  let v : Fin 3 → ℝ := (jacobianFactor aH bH q)⁻¹ ^ 2 •
    ![q 1 * helixTorsion aH bH, -(q 0) * helixTorsion aH bH, 1]
  have hJsq : jacobianFactor aH bH q ^ 2 = (1 - q 0 * helixCurvature aH bH) ^ 2 := by
    rw [jacobianFactor_eq ha, sq_abs]
  have hJ2_ne : (1 - q 0 * helixCurvature aH bH) ^ 2 ≠ 0 := pow_ne_zero 2 hJ
  have hmul : metricMatrix aH bH q *ᵥ v = ![0, 0, 1] := by
    rw [metricMatrix_eq ha]; ext i; fin_cases i <;>
    · simp only [v, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        inv_pow, hJsq]
      field_simp [hJ2_ne]; ring
  have hinv_v : (metricMatrix aH bH q)⁻¹ *ᵥ ![0, 0, 1] = v := by
    rw [← hmul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_metricMatrix ha hJ), one_mulVec]
  rw [metricInvEz_def, hinv_v]; ext i; fin_cases i <;> simp [v]

/-- Third coordinate identity $d(q)_2 = J(q)^{-2}$ when $1 - q_0 \kappa \neq 0$
($a_{\mathrm{H}} > 0$). -/
theorem metricInvEz_two {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    metricInvEz aH bH q 2 = (jacobianFactor aH bH q)⁻¹ ^ 2 := by
  rw [metricInvEz_eq ha hJ]; simp

/-- Inner product identity $e_{\hat z} \cdot d(q) = J(q)^{-2}$ when $1 - q_0 \kappa \neq 0$
($a_{\mathrm{H}} > 0$). -/
theorem inner_e3z_metricInvEz {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    ⟪e3z, metricInvEz aH bH q⟫ = (jacobianFactor aH bH q)⁻¹ ^ 2 := by
  rw [metricInvEz_eq ha hJ, e3z_def, real_inner_smul_right, inner_vec3]; ring

/-! ### 3. Positivity on Cylinder, Smooth Inverse, Phase Gradient, and Sobolev Bijection -/

/-- Curvature product inequalities $|\hat x| \kappa < R \kappa < 1$ on `straightCylinderSet R`
when $a_{\mathrm{H}} > 0$, $R > 0$, and $R < \kappa^{-1}$. -/
theorem mul_helixCurvature_lt_one {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    |q 0| * helixCurvature aH bH < R * helixCurvature aH bH ∧
      R * helixCurvature aH bH < 1 := by
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  refine ⟨mul_lt_mul_of_pos_right (abs_zero_lt_of_mem_straightCylinderSet hR hq) hκ, ?_⟩
  simpa [inv_mul_cancel₀ hκ.ne'] using mul_lt_mul_of_pos_right hRκ hκ

/-- On `straightCylinderSet R` with $R < \kappa^{-1}$, $J(\hat x, \hat y, \hat z) =
1 - \hat x \kappa$. -/
theorem jacobianFactor_eq_sub_on_cylinder {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    jacobianFactor aH bH q = 1 - q 0 * helixCurvature aH bH := by
  obtain ⟨h1, h2⟩ := mul_helixCurvature_lt_one ha hR hRκ hq
  have hle := mul_le_mul_of_nonneg_right (le_abs_self (q 0)) (helixCurvature_pos ha bH).le
  rw [jacobianFactor_eq ha, abs_of_pos (by linarith)]

/-- Slope-angle representation $J(\hat x, \hat y, \hat z) = 1 - (\hat x / l) \cos \alpha$ on
`straightCylinderSet R` when $R < \kappa^{-1}$. -/
theorem jacobianFactor_eq_cos_slopeAngle_on_cylinder {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    jacobianFactor aH bH q =
      1 - (q 0 / helixScale aH bH) * Real.cos (helixSlopeAngle aH bH) := by
  rw [jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq, helixCurvature_eq_cos_div ha]; ring

/-- Uniform positive lower bound $1 - R \kappa < J(q)$ on `straightCylinderSet R` for
$R < \kappa^{-1}$. -/
theorem jacobianFactor_lower_bound {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    1 - R * helixCurvature aH bH < jacobianFactor aH bH q := by
  obtain ⟨h1, _⟩ := mul_helixCurvature_lt_one ha hR hRκ hq
  have hle := mul_le_mul_of_nonneg_right (le_abs_self (q 0)) (helixCurvature_pos ha bH).le
  rw [jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq]; linarith

/-- Strict positivity $J(q) > 0$ at every point $q \in \hat\Omega$ when $R < \kappa^{-1}$. -/
theorem jacobianFactor_pos {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    0 < jacobianFactor aH bH q := by
  obtain ⟨_, h2⟩ := mul_helixCurvature_lt_one ha hR hRκ hq
  linarith [jacobianFactor_lower_bound ha hR hRκ hq]

/-- Cylinder specialization of `metricInvEz_eq` on `straightCylinderSet R` for
$R < \kappa^{-1}$. -/
theorem metricInvEz_eq_on_cylinder {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    metricInvEz aH bH q =
      (jacobianFactor aH bH q)⁻¹ ^ 2 •
        vec3 (q 1 * helixTorsion aH bH) (-(q 0) * helixTorsion aH bH) 1 :=
  metricInvEz_eq ha
    (jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq ▸ (jacobianFactor_pos ha hR hRκ hq).ne')

/-- Cylinder specialization of `metricInvEz_two` on `straightCylinderSet R` for
$R < \kappa^{-1}$. -/
theorem metricInvEz_two_on_cylinder {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    metricInvEz aH bH q 2 = (jacobianFactor aH bH q)⁻¹ ^ 2 := by
  rw [metricInvEz_eq_on_cylinder ha hR hRκ hq]; simp

private noncomputable def unbendingFDerivEquiv {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) : Vec3 ≃L[ℝ] Vec3 :=
  let T : Vec3 := helixTangent aH bH (q 2)
  let N : Vec3 := helixNormal aH bH (q 2)
  let B : Vec3 := helixBinormal aH bH (q 2)
  let J : ℝ := 1 - q 0 * helixCurvature aH bH
  let τ : ℝ := helixTorsion aH bH
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fderiv ℝ (unbendingMap aH bH) q
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := fun w ↦ vec3 (⟪N, w⟫ + q 1 * τ * J⁻¹ * ⟪T, w⟫)
        (⟪B, w⟫ - q 0 * τ * J⁻¹ * ⟪T, w⟫) (J⁻¹ * ⟪T, w⟫)
      left_inv := fun v ↦ by
        rw [fderiv_unbendingMap_eq ha]
        let u : Vec3 := v 0 • N + v 1 • B + v 2 • (J • T + (q 0 * τ) • B - (q 1 * τ) • N)
        change vec3 (⟪N, u⟫ + q 1 * τ * J⁻¹ * ⟪T, u⟫)
          (⟪B, u⟫ - q 0 * τ * J⁻¹ * ⟪T, u⟫) (J⁻¹ * ⟪T, u⟫) = v
        have hTu : ⟪T, u⟫ = J * v 2 := by
          simp only [u, T, N, B, inner_add_right, inner_sub_right, real_inner_smul_right,
            hfr.inner_t_n, hfr.inner_t_b, hfr.inner_t_t]; ring
        have hNu : ⟪N, u⟫ = v 0 - q 1 * τ * v 2 := by
          simp only [u, T, N, B, inner_add_right, inner_sub_right, real_inner_smul_right,
            hfr.inner_n_n, hfr.inner_n_b, hfr.inner_n_t]; ring
        have hBu : ⟪B, u⟫ = v 1 + q 0 * τ * v 2 := by
          simp only [u, T, N, B, inner_add_right, inner_sub_right, real_inner_smul_right,
            hfr.inner_b_n, hfr.inner_b_b, hfr.inner_b_t]; ring
        have hJ' : J ≠ 0 := hJ
        rw [hTu, hNu, hBu]
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            vec3_zero, vec3_one, vec3_two] <;>
          field_simp [hJ'] <;>
          ring
      right_inv := fun w ↦ by
        rw [fderiv_unbendingMap_eq ha]
        simp only [vec3_zero, vec3_one, vec3_two]
        have hJw : (J⁻¹ * ⟪T, w⟫) * J = ⟪T, w⟫ := by
          rw [mul_right_comm, inv_mul_cancel₀ hJ, one_mul]
        have hexp :
            (⟪N, w⟫ + q 1 * τ * J⁻¹ * ⟪T, w⟫) • N + (⟪B, w⟫ - q 0 * τ * J⁻¹ * ⟪T, w⟫) • B +
              (J⁻¹ * ⟪T, w⟫) • (J • T + (q 0 * τ) • B - (q 1 * τ) • N) =
              ((J⁻¹ * ⟪T, w⟫) * J) • T + ⟪N, w⟫ • N + ⟪B, w⟫ • B := by module
        change (⟪N, w⟫ + q 1 * τ * J⁻¹ * ⟪T, w⟫) • N + (⟪B, w⟫ - q 0 * τ * J⁻¹ * ⟪T, w⟫) • B +
          (J⁻¹ * ⟪T, w⟫) • (J • T + (q 0 * τ) • B - (q 1 * τ) • N) = w
        rw [hexp, hJw]; exact (hfr.eq_inner_smul_add w).symm }

private lemma unbendingFDerivEquiv_toCLM {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    (unbendingFDerivEquiv ha hJ : Vec3 →L[ℝ] Vec3) = fderiv ℝ (unbendingMap aH bH) q := by
  ext v i; rfl

private lemma unbendingFDerivEquiv_symm_apply {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) (w : Vec3) :
    (unbendingFDerivEquiv ha hJ).symm w =
      vec3
        (⟪helixNormal aH bH (q 2), w⟫ +
          q 1 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
            ⟪helixTangent aH bH (q 2), w⟫)
        (⟪helixBinormal aH bH (q 2), w⟫ -
          q 0 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
            ⟪helixTangent aH bH (q 2), w⟫)
        ((1 - q 0 * helixCurvature aH bH)⁻¹ * ⟪helixTangent aH bH (q 2), w⟫) := by rfl

private lemma hasFDerivAt_unbendingFDerivEquiv {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    HasFDerivAt (unbendingMap aH bH) (unbendingFDerivEquiv ha hJ : Vec3 →L[ℝ] Vec3) q := by
  rw [unbendingFDerivEquiv_toCLM]
  exact ((contDiff_unbendingMap aH bH).contDiffAt.differentiableAt (by simp)).hasFDerivAt

/-- Local invertibility of $\Phi$ on $\hat\Omega$: when $a_{\mathrm{H}} > 0$, $R > 0$, and
$R < \kappa^{-1}$, every $q \in \hat\Omega$ admits an `OpenPartialHomeomorph Vec3 Vec3` whose
source contains $q$ and which agrees with `unbendingMap aH bH` on its source. -/
theorem exists_openPartialHomeomorph_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ∃ e : OpenPartialHomeomorph Vec3 Vec3,
      q ∈ e.source ∧ ∀ x ∈ e.source, e x = unbendingMap aH bH x := by
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
    jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (unbendingMap aH bH) q :=
    (contDiff_unbendingMap aH bH).contDiffAt
  have hf' := hasFDerivAt_unbendingFDerivEquiv ha hJ
  exact ⟨hcd.toOpenPartialHomeomorph (unbendingMap aH bH) hf' (by simp),
    hcd.mem_toOpenPartialHomeomorph_source hf' (by simp),
    fun x _ ↦ congrFun (hcd.toOpenPartialHomeomorph_coe hf' (by simp)) x⟩

/-- When $a_{\mathrm{H}} > 0$, $R > 0$, and $R < \kappa^{-1}$, the waveguide domain
`helicalWaveguideSet aH bH R` is an open subset of `Vec3`. -/
theorem isOpen_helicalWaveguideSet {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) : IsOpen (helicalWaveguideSet aH bH R) := by
  rw [← unbendingMap_straightCylinderSet ha bH hR, isOpen_iff_forall_mem_open]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨e, hqe, he_eq⟩ := exists_openPartialHomeomorph_unbendingMap ha hR hRκ hq
  refine ⟨e '' (e.source ∩ straightCylinderSet R), ?_,
    e.isOpen_image_source_inter (isOpen_straightCylinderSet R), ?_⟩
  · rintro _ ⟨x, ⟨hxe, hxcyl⟩, rfl⟩; exact ⟨x, hxcyl, (he_eq x hxe).symm⟩
  · rw [← he_eq q hqe]; exact ⟨q, ⟨hqe, hq⟩, rfl⟩

/-- Open helical waveguide domain $\Omega \subseteq \mathbb{R}^3$ packaged as `Opens Vec3`
for $a_{\mathrm{H}} > 0$, $R > 0$, and $R < \kappa^{-1}$. -/
noncomputable def helicalWaveguide (aH bH R : ℝ) (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) : Opens Vec3 :=
  ⟨helicalWaveguideSet aH bH R, isOpen_helicalWaveguideSet ha hR hRκ⟩

theorem helicalWaveguide_def (aH bH R : ℝ) (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) :
    helicalWaveguide aH bH R ha hR hRκ =
      ⟨helicalWaveguideSet aH bH R, isOpen_helicalWaveguideSet ha hR hRκ⟩ := by rfl

@[simp] theorem coe_helicalWaveguide (aH bH R : ℝ) (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) :
    (helicalWaveguide aH bH R ha hR hRκ : Set Vec3) = helicalWaveguideSet aH bH R := by rfl

@[simp] theorem mem_helicalWaveguide_iff {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {p : Vec3} :
    p ∈ helicalWaveguide aH bH R ha hR hRκ ↔ p ∈ helicalWaveguideSet aH bH R := by rfl

/-- Explicit inverse map $\Phi^{-1}(p) = ((p - \gamma(S(p))) \cdot N(S(p)),
(p - \gamma(S(p))) \cdot B(S(p)), S(p))$ expressed via the arclength phase $S$. -/
noncomputable def unbendingInv (aH bH R : ℝ) (p : Vec3) : Vec3 :=
  vec3
    ⟪p - helix aH bH (arclengthPhase aH bH R p),
      helixNormal aH bH (arclengthPhase aH bH R p)⟫
    ⟪p - helix aH bH (arclengthPhase aH bH R p),
      helixBinormal aH bH (arclengthPhase aH bH R p)⟫
    (arclengthPhase aH bH R p)

theorem unbendingInv_def (aH bH R : ℝ) :
    unbendingInv aH bH R = fun p ↦ vec3
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixNormal aH bH (arclengthPhase aH bH R p)⟫
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixBinormal aH bH (arclengthPhase aH bH R p)⟫
      (arclengthPhase aH bH R p) := by rfl

theorem unbendingInv_apply (aH bH R : ℝ) (p : Vec3) :
    unbendingInv aH bH R p = vec3
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixNormal aH bH (arclengthPhase aH bH R p)⟫
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixBinormal aH bH (arclengthPhase aH bH R p)⟫
      (arclengthPhase aH bH R p) := by rfl

@[simp] theorem unbendingInv_zero (aH bH R : ℝ) (p : Vec3) :
    unbendingInv aH bH R p 0 =
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixNormal aH bH (arclengthPhase aH bH R p)⟫ := by rw [unbendingInv_apply, vec3_zero]

@[simp] theorem unbendingInv_one (aH bH R : ℝ) (p : Vec3) :
    unbendingInv aH bH R p 1 =
      ⟪p - helix aH bH (arclengthPhase aH bH R p),
        helixBinormal aH bH (arclengthPhase aH bH R p)⟫ := by rw [unbendingInv_apply, vec3_one]

@[simp] theorem unbendingInv_two (aH bH R : ℝ) (p : Vec3) :
    unbendingInv aH bH R p 2 = arclengthPhase aH bH R p := by rw [unbendingInv_apply, vec3_two]

/-- Pullback identity $(P \circ \Phi)(\hat x, \hat y, \hat z) = \gamma(\hat z)$ on $\hat\Omega$
under `PairwiseDisjointDisks`. -/
theorem centerlineProj_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    centerlineProj aH bH R (unbendingMap aH bH q) = helix aH bH (q 2) :=
  centerlineProj_eq_of_mem hd
    ((unbendingMap_cylinderSlice ha bH hR (q 2)).subset ⟨q, ⟨hq, rfl⟩, rfl⟩)

/-- Phase pullback identity $(S \circ \Phi)(\hat x, \hat y, \hat z) = \hat z$ on $\hat\Omega$
under `PairwiseDisjointDisks`. -/
theorem arclengthPhase_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    arclengthPhase aH bH R (unbendingMap aH bH q) = q 2 :=
  arclengthPhase_eq_of_mem hd
    ((unbendingMap_cylinderSlice ha bH hR (q 2)).subset ⟨q, ⟨hq, rfl⟩, rfl⟩)

/-- `unbendingInv aH bH R` is a left inverse to `unbendingMap aH bH` on `straightCylinderSet R`
under `PairwiseDisjointDisks`. -/
theorem leftInvOn_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) :
    LeftInvOn (unbendingInv aH bH R) (unbendingMap aH bH) (straightCylinderSet R) := by
  intro q hq
  have hS := arclengthPhase_unbendingMap ha hR hd hq
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hsub : unbendingMap aH bH q - helix aH bH (q 2) =
      q 0 • helixNormal aH bH (q 2) + q 1 • helixBinormal aH bH (q 2) := by
    rw [unbendingMap_apply]; abel
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unbendingInv_zero, hS, hsub, inner_add_left,
      real_inner_smul_left, hfr.inner_n_n, hfr.inner_b_n]; ring
  · simp only [Fin.mk_one, Fin.isValue, unbendingInv_one, hS, hsub, inner_add_left,
      real_inner_smul_left, hfr.inner_n_b, hfr.inner_b_b]; ring
  · simp [hS]

/-- `unbendingInv aH bH R` maps `helicalWaveguideSet aH bH R` into `straightCylinderSet R`
under `PairwiseDisjointDisks`. -/
theorem mapsTo_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) :
    MapsTo (unbendingInv aH bH R) (helicalWaveguideSet aH bH R) (straightCylinderSet R) := by
  intro p hp
  rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
  rwa [leftInvOn_unbendingInv ha hR hd hq]

/-- `unbendingInv aH bH R` is a right inverse to `unbendingMap aH bH` on `helicalWaveguideSet`
under `PairwiseDisjointDisks`. -/
theorem rightInvOn_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) :
    RightInvOn (unbendingInv aH bH R) (unbendingMap aH bH) (helicalWaveguideSet aH bH R) := by
  intro p hp
  rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
  rw [leftInvOn_unbendingInv ha hR hd hq]

private lemma contDiffAt_and_hasFDerivAt_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    let hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
      jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
    ContDiffAt ℝ (⊤ : ℕ∞) (unbendingInv aH bH R) (unbendingMap aH bH q) ∧
      HasFDerivAt (unbendingInv aH bH R)
        ((unbendingFDerivEquiv ha hJ).symm : Vec3 →L[ℝ] Vec3) (unbendingMap aH bH q) := by
  intro hJ
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (unbendingMap aH bH) q :=
    (contDiff_unbendingMap aH bH).contDiffAt
  have hf' := hasFDerivAt_unbendingFDerivEquiv ha hJ
  have hstrict := hcd.hasStrictFDerivAt hf' (by simp)
  have hleft_nhds : ∀ᶠ x in 𝓝 q, unbendingInv aH bH R (unbendingMap aH bH x) = x := by
    filter_upwards [(isOpen_straightCylinderSet R).mem_nhds hq] with x hx
    exact leftInvOn_unbendingInv ha hR hd hx
  exact ⟨(hcd.to_localInverse hf' (by simp)).congr_of_eventuallyEq
      (hstrict.localInverse_unique hleft_nhds),
    (hstrict.to_local_left_inverse hleft_nhds).hasFDerivAt⟩

/-- The inverse map $\Phi^{-1}$ (`unbendingInv aH bH R`) is $C^\infty$ smooth on
`helicalWaveguideSet aH bH R` when $a_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, and
`PairwiseDisjointDisks aH bH R`. -/
theorem contDiffOn_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unbendingInv aH bH R) (helicalWaveguideSet aH bH R) := fun p hp ↦ by
  rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
  exact (contDiffAt_and_hasFDerivAt_unbendingInv ha hR hRκ hd hq).1.contDiffWithinAt

/-- The centerline arclength phase $S$ (`arclengthPhase aH bH R`) is $C^\infty$ smooth on
`helicalWaveguideSet aH bH R` when $a_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, and
`PairwiseDisjointDisks aH bH R`. -/
theorem contDiffOn_arclengthPhase {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (arclengthPhase aH bH R) (helicalWaveguideSet aH bH R) := by
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec3 ↦ v 2) := contDiff_euclidean.mp contDiff_id 2
  rw [show arclengthPhase aH bH R = (fun v : Vec3 ↦ v 2) ∘ unbendingInv aH bH R from
    funext fun p ↦ (unbendingInv_two aH bH R p).symm]
  exact hp2.comp_contDiffOn (contDiffOn_unbendingInv ha hR hRκ hd)

private lemma inner_e3z_eq_two (v : Vec3) : ⟪e3z, v⟫ = v 2 := by
  nth_rw 1 [eq_vec3_coords v]; rw [e3z_def, inner_vec3]; ring

/-- Gradient of the pulled-back phase $\hat S = S \circ \Phi$ on $\hat\Omega$:
$\hat\nabla (S \circ \Phi)(q) = e_{\hat z}$. -/
theorem gradient_arclengthPhase_comp_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    gradient (arclengthPhase aH bH R ∘ unbendingMap aH bH) q = e3z := by
  have hev : (arclengthPhase aH bH R ∘ unbendingMap aH bH) =ᶠ[𝓝 q] innerSL ℝ e3z := by
    filter_upwards [(isOpen_straightCylinderSet R).mem_nhds hq] with x hx
    simp only [Function.comp_apply, innerSL_apply_apply, inner_e3z_eq_two]
    exact arclengthPhase_unbendingMap ha hR hd hx
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    ((innerSL ℝ e3z).hasFDerivAt.congr_of_eventuallyEq hev)).gradient

/-- Explicit Frenet-frame formula for the phase gradient at $\Phi(q)$ ($q \in \hat\Omega$):
$(\nabla S)(\Phi(q)) = J(q)^{-1} T(q_2)$. -/
theorem gradient_arclengthPhase_unbendingMap {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    gradient (arclengthPhase aH bH R) (unbendingMap aH bH q) =
      (jacobianFactor aH bH q)⁻¹ • helixTangent aH bH (q 2) := by
  have hJ_eq := jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
    hJ_eq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
  have hinv_fderiv := (contDiffAt_and_hasFDerivAt_unbendingInv ha hR hRκ hd hq).2
  have hS_eq : arclengthPhase aH bH R = (innerSL ℝ e3z) ∘ unbendingInv aH bH R := by
    ext p; simp [inner_e3z_eq_two]
  have hfS : HasFDerivAt (arclengthPhase aH bH R)
      ((innerSL ℝ e3z).comp ((unbendingFDerivEquiv ha hJ).symm : Vec3 →L[ℝ] Vec3))
      (unbendingMap aH bH q) := hS_eq ▸ (innerSL ℝ e3z).hasFDerivAt.comp _ hinv_fderiv
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hfS.congr_fderiv ?_)).gradient
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    innerSL_apply_apply, inner_e3z_eq_two, unbendingFDerivEquiv_symm_apply, vec3_two,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, hJ_eq]

/-- Matrix-inverse transpose formula for the phase gradient at $\Phi(q)$ ($q \in \hat\Omega$):
$(\nabla S)(\Phi(q)) = [\hat\nabla \Phi(q)]^{-\top} e_{\hat z}$. -/
theorem gradient_arclengthPhase_unbendingMap_eq_inv_transpose {aH bH R : ℝ} (ha : 0 < aH)
    (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    gradient (arclengthPhase aH bH R) (unbendingMap aH bH q) =
      toLp 2 ((unbendingJacobian aH bH q)⁻¹.transpose *ᵥ ![0, 0, 1]) := by
  rw [gradient_arclengthPhase_unbendingMap ha hR hRκ hd hq]
  have hJ_eq := jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
    hJ_eq ▸ (jacobianFactor_pos ha hR hRκ hq).ne'
  have hut : IsUnit (unbendingJacobian aH bH q).transpose.det := by
    rw [det_transpose]; exact isUnit_det_unbendingJacobian ha hJ
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  let g : Vec3 := (jacobianFactor aH bH q)⁻¹ • helixTangent aH bH (q 2)
  have hmul : (unbendingJacobian aH bH q).transpose *ᵥ g.ofLp = ![0, 0, 1] := by
    ext j
    have hj : ((unbendingJacobian aH bH q).transpose *ᵥ g.ofLp) j =
        ⟪g, toLp 2 fun i ↦ unbendingJacobian aH bH q i j⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp [mulVec, dotProduct, transpose_apply, mul_comm]
    rw [hj]
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have hc : (toLp 2 fun i ↦ unbendingJacobian aH bH q i 0) = helixNormal aH bH (q 2) := by
        ext i; exact unbendingJacobian_col_zero ha bH q i
      rw [hc]; simp [g, real_inner_smul_left, hfr.inner_t_n]
    · have hc : (toLp 2 fun i ↦ unbendingJacobian aH bH q i 1) = helixBinormal aH bH (q 2) := by
        ext i; exact unbendingJacobian_col_one ha bH q i
      rw [hc]; simp [g, real_inner_smul_left, hfr.inner_t_b]
    · have hc : (toLp 2 fun i ↦ unbendingJacobian aH bH q i 2) = unbendingColTwo aH bH q := by
        ext i; exact unbendingJacobian_col_two ha bH q i
      rw [hc]
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, g, unbendingColTwo, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hfr.inner_t_t, hfr.inner_t_b, hfr.inner_t_n,
        hJ_eq]
      field_simp [hJ]; ring
  have hinv : (unbendingJacobian aH bH q)⁻¹.transpose *ᵥ ![0, 0, 1] = g.ofLp := by
    rw [← hmul, transpose_nonsing_inv, mulVec_mulVec, nonsing_inv_mul _ hut, one_mulVec]
  rw [hinv, toLp_ofLp]

private lemma abs_coord_le_norm_local (v : Vec3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    nth_rw 1 [eq_vec3_coords v]; exact norm_sq_vec3 (v 0) (v 1) (v 2)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  apply Real.sqrt_le_sqrt; rw [hv]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma norm_le_sum_abs_coords (v : Vec3) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    nth_rw 1 [eq_vec3_coords v]; exact norm_sq_vec3 (v 0) (v 1) (v 2)
  refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
  rw [hv]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2),
    sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]

/-- Global uniform operator-norm bound on `fderiv ℝ (unbendingMap aH bH)` over the infinite
straight cylinder $\hat\Omega$. -/
theorem norm_fderiv_unbendingMap_le {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    ‖fderiv ℝ (unbendingMap aH bH) q‖ ≤
      3 + R * helixCurvature aH bH + 2 * R * |helixTorsion aH bH| := by
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  have hq0 : |q 0| ≤ R := (abs_zero_lt_of_mem_straightCylinderSet hR hq).le
  have hq1 : |q 1| ≤ R := (abs_one_lt_of_mem_straightCylinderSet hR hq).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_unbendingMap_eq ha]
  have hc2 : ‖(1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
      (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
      (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)‖ ≤
      1 + R * helixCurvature aH bH + 2 * R * |helixTorsion aH bH| := by
    have h1 := norm_sub_le
      ((1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
        (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2))
      ((q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2))
    have h2 := norm_add_le
      ((1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2))
      ((q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2))
    rw [norm_smul, norm_smul, hfr.norm_t, hfr.norm_b, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at h2
    rw [norm_smul, hfr.norm_n, mul_one, Real.norm_eq_abs, abs_mul] at h1
    have ht := abs_sub (1 : ℝ) (q 0 * helixCurvature aH bH)
    rw [abs_one, abs_mul, abs_of_pos hκ] at ht
    nlinarith [abs_nonneg (helixTorsion aH bH)]
  have hv0 := abs_coord_le_norm_local v 0
  have hv1 := abs_coord_le_norm_local v 1
  have hv2 := abs_coord_le_norm_local v 2
  have hsum1 := norm_add_le (v 0 • helixNormal aH bH (q 2) + v 1 • helixBinormal aH bH (q 2))
    (v 2 • ((1 - q 0 * helixCurvature aH bH) • helixTangent aH bH (q 2) +
      (q 0 * helixTorsion aH bH) • helixBinormal aH bH (q 2) -
      (q 1 * helixTorsion aH bH) • helixNormal aH bH (q 2)))
  have hsum2 := norm_add_le (v 0 • helixNormal aH bH (q 2)) (v 1 • helixBinormal aH bH (q 2))
  rw [norm_smul, norm_smul, hfr.norm_n, hfr.norm_b, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs] at hsum2
  rw [norm_smul, Real.norm_eq_abs] at hsum1
  have hv2_mul := mul_le_mul hv2 hc2 (norm_nonneg _) (norm_nonneg v)
  linarith

/-- Global uniform operator-norm bound on `fderiv ℝ (unbendingInv aH bH R)` over $\Omega$. -/
theorem norm_fderiv_unbendingInv_le {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R) :
    ‖fderiv ℝ (unbendingInv aH bH R) p‖ ≤
      2 + (1 + 2 * R * |helixTorsion aH bH|) * (1 - R * helixCurvature aH bH)⁻¹ := by
  rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
  have hJ_eq := jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq
  have hJ_pos := jacobianFactor_pos ha hR hRκ hq
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 := hJ_eq ▸ hJ_pos.ne'
  obtain ⟨_, h2⟩ := mul_helixCurvature_lt_one ha hR hRκ hq
  have hc_pos : 0 < 1 - R * helixCurvature aH bH := by linarith
  have hJ_inv_le : (1 - q 0 * helixCurvature aH bH)⁻¹ ≤ (1 - R * helixCurvature aH bH)⁻¹ :=
    (inv_le_inv₀ (hJ_eq ▸ hJ_pos) hc_pos).mpr
      (hJ_eq ▸ (jacobianFactor_lower_bound ha hR hRκ hq).le)
  rw [(contDiffAt_and_hasFDerivAt_unbendingInv ha hR hRκ hd hq).2.fderiv]
  have hfr := isRightHandedFrame3_helix ha bH (q 2)
  have hq0 : |q 0| ≤ R := (abs_zero_lt_of_mem_straightCylinderSet hR hq).le
  have hq1 : |q 1| ≤ R := (abs_one_lt_of_mem_straightCylinderSet hR hq).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  change ‖(unbendingFDerivEquiv ha hJ).symm w‖ ≤ _
  have hTw : |⟪helixTangent aH bH (q 2), w⟫| ≤ ‖w‖ := by
    simpa [hfr.norm_t] using abs_real_inner_le_norm (helixTangent aH bH (q 2)) w
  have hNw : |⟪helixNormal aH bH (q 2), w⟫| ≤ ‖w‖ := by
    simpa [hfr.norm_n] using abs_real_inner_le_norm (helixNormal aH bH (q 2)) w
  have hBw : |⟪helixBinormal aH bH (q 2), w⟫| ≤ ‖w‖ := by
    simpa [hfr.norm_b] using abs_real_inner_le_norm (helixBinormal aH bH (q 2)) w
  have hcoord := norm_le_sum_abs_coords ((unbendingFDerivEquiv ha hJ).symm w)
  rw [unbendingFDerivEquiv_symm_apply] at hcoord ⊢
  simp only [vec3_zero, vec3_one, vec3_two] at hcoord
  have hJinv_pos : 0 < (1 - q 0 * helixCurvature aH bH)⁻¹ := inv_pos.mpr (hJ_eq ▸ hJ_pos)
  have hb0 : |⟪helixNormal aH bH (q 2), w⟫ +
      q 1 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
        ⟪helixTangent aH bH (q 2), w⟫| ≤
      (1 + R * |helixTorsion aH bH| * (1 - R * helixCurvature aH bH)⁻¹) * ‖w‖ := by
    have ht := abs_add_le ⟪helixNormal aH bH (q 2), w⟫
      (q 1 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
        ⟪helixTangent aH bH (q 2), w⟫)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hJinv_pos] at ht
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hq1 (abs_nonneg (helixTorsion aH bH)))
        hJ_inv_le hJinv_pos.le (by positivity))
      hTw (abs_nonneg _) (by positivity)
    linarith
  have hb1 : |⟪helixBinormal aH bH (q 2), w⟫ -
      q 0 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
        ⟪helixTangent aH bH (q 2), w⟫| ≤
      (1 + R * |helixTorsion aH bH| * (1 - R * helixCurvature aH bH)⁻¹) * ‖w‖ := by
    have ht := abs_sub ⟪helixBinormal aH bH (q 2), w⟫
      (q 0 * helixTorsion aH bH * (1 - q 0 * helixCurvature aH bH)⁻¹ *
        ⟪helixTangent aH bH (q 2), w⟫)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hJinv_pos] at ht
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_right hq0 (abs_nonneg (helixTorsion aH bH)))
        hJ_inv_le hJinv_pos.le (by positivity))
      hTw (abs_nonneg _) (by positivity)
    linarith
  have hb2 : |(1 - q 0 * helixCurvature aH bH)⁻¹ * ⟪helixTangent aH bH (q 2), w⟫| ≤
      (1 - R * helixCurvature aH bH)⁻¹ * ‖w‖ := by
    rw [abs_mul, abs_of_pos hJinv_pos]
    exact mul_le_mul hJ_inv_le hTw (abs_nonneg _) (by positivity)
  have hsum_eq :
      (1 + R * |helixTorsion aH bH| * (1 - R * helixCurvature aH bH)⁻¹) * ‖w‖ +
        (1 + R * |helixTorsion aH bH| * (1 - R * helixCurvature aH bH)⁻¹) * ‖w‖ +
        (1 - R * helixCurvature aH bH)⁻¹ * ‖w‖ =
      (2 + (1 + 2 * R * |helixTorsion aH bH|) * (1 - R * helixCurvature aH bH)⁻¹) * ‖w‖ := by ring
  linarith

/-- Uniform positive lower bound $(1 + R \kappa)^{-1} \le |\det(D\Phi^{-1}(p))|$ on
`helicalWaveguideSet aH bH R`. -/
theorem le_abs_det_fderiv_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {p : Vec3} (hp : p ∈ helicalWaveguideSet aH bH R) :
    (1 + R * helixCurvature aH bH)⁻¹ ≤ |(fderiv ℝ (unbendingInv aH bH R) p).det| := by
  rcases (unbendingMap_straightCylinderSet ha bH hR).symm.subset hp with ⟨q, hq, rfl⟩
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  have hJ_eq := jacobianFactor_eq_sub_on_cylinder ha hR hRκ hq
  have hJ_pos := jacobianFactor_pos ha hR hRκ hq
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 := hJ_eq ▸ hJ_pos.ne'
  have hcomp : (fderiv ℝ (unbendingInv aH bH R) (unbendingMap aH bH q)).comp
      (fderiv ℝ (unbendingMap aH bH) q) = ContinuousLinearMap.id ℝ Vec3 := by
    rw [(contDiffAt_and_hasFDerivAt_unbendingInv ha hR hRκ hd hq).2.fderiv,
      ← unbendingFDerivEquiv_toCLM ha hJ]
    ext v; simp
  have hdet_mul : (fderiv ℝ (unbendingInv aH bH R) (unbendingMap aH bH q)).det *
      (fderiv ℝ (unbendingMap aH bH) q).det = 1 := by
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using
      congrArg ContinuousLinearMap.det hcomp
  rw [fderiv_unbendingMap_det ha] at hdet_mul
  rw [eq_inv_of_mul_eq_one_left hdet_mul, abs_of_pos (inv_pos.mpr (hJ_eq ▸ hJ_pos))]
  obtain ⟨h1, _⟩ := mul_helixCurvature_lt_one ha hR hRκ hq
  have hneg := mul_le_mul_of_nonneg_right (neg_abs_le (q 0)) hκ.le
  exact (inv_le_inv₀ (by positivity) (hJ_eq ▸ hJ_pos)).mpr (by linarith)

/-- `unbendingMap aH bH` maps bounded subsets of `Vec3` to bounded subsets of `Vec3`. -/
theorem isBounded_image_unbendingMap (aH bH : ℝ) {s : Set Vec3} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (unbendingMap aH bH '' s) :=
  (hs.isCompact_closure.image (contDiff_unbendingMap aH bH).continuous).isBounded.subset
    (image_mono subset_closure)

/-- For $a_{\mathrm{H}} > 0$, $b_{\mathrm{H}} > 0$, $R > 0$, and `PairwiseDisjointDisks`,
`unbendingInv aH bH R` maps bounded subsets of $\Omega$ to bounded subsets of $\hat\Omega$. -/
theorem isBounded_image_unbendingInv {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) {s : Set Vec3} (hsΩ : s ⊆ helicalWaveguideSet aH bH R)
    (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (unbendingInv aH bH R '' s) := by
  obtain ⟨M₀, hM₀⟩ := hs.subset_ball (0 : Vec3)
  let M : ℝ := max M₀ 0
  have hl : 0 < helixScale aH bH := helixScale_pos (Or.inl ha)
  let B : ℝ := 2 * R + (helixScale aH bH * M + aH * R) / bH
  refine (Metric.isBounded_closedBall (x := (0 : Vec3)) (r := B)).subset ?_
  rintro _ ⟨p, hps, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  let q := unbendingInv aH bH R p
  have hq_cyl : q ∈ straightCylinderSet R := mapsTo_unbendingInv ha hR hd (hsΩ hps)
  have hp_eq : unbendingMap aH bH q = p := rightInvOn_unbendingInv ha hR hd (hsΩ hps)
  have hq0 : |q 0| ≤ R := (abs_zero_lt_of_mem_straightCylinderSet hR hq_cyl).le
  have hq1 : |q 1| ≤ R := (abs_one_lt_of_mem_straightCylinderSet hR hq_cyl).le
  have hp2 : |p 2| ≤ M := by
    have hm := Metric.mem_ball.mp (hM₀ hps); rw [dist_zero_right] at hm
    exact (abs_coord_le_norm_local p 2).trans (hm.le.trans (le_max_left M₀ 0))
  have hq2_eq : q 2 = (helixScale aH bH * p 2 - aH * q 1) / bH := by
    have hz := unbendingMap_two ha bH q; rw [hp_eq] at hz
    field_simp [hb.ne', hl.ne'] at hz ⊢; linarith
  have hq2 : |q 2| ≤ (helixScale aH bH * M + aH * R) / bH := by
    rw [hq2_eq, abs_div, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    have ht := abs_sub (helixScale aH bH * p 2) (aH * q 1)
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos ha] at ht
    linarith [mul_le_mul_of_nonneg_left hp2 hl.le, mul_le_mul_of_nonneg_left hq1 ha.le]
  have hnorm := norm_le_sum_abs_coords q
  dsimp only [q, B] at hnorm ⊢; linarith

/-- **Global $H^1_{0,\mathrm{loc}}$ pullback equivalence**: for $a_{\mathrm{H}} > 0$,
$b_{\mathrm{H}} > 0$, $R > 0$, $R < \kappa^{-1}$, and `PairwiseDisjointDisks aH bH R`,
precomposition $U \mapsto U \circ \Phi$ maps $H^1_{0,\mathrm{loc}}(\Omega)$ bijectively onto
$H^1_{0,\mathrm{loc}}(\hat\Omega)$. -/
theorem memW12ZeroLoc_comp_unbendingMap_iff {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH)
    (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {U : Vec3 → ℂ} :
    MemW12ZeroLoc volume (straightCylinder R) (U ∘ unbendingMap aH bH) ↔
      MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U := by
  have hκ : 0 < helixCurvature aH bH := helixCurvature_pos ha bH
  have hc_pos : 0 < 1 - R * helixCurvature aH bH := by
    have hm := mul_lt_mul_of_pos_right hRκ hκ; rw [inv_mul_cancel₀ hκ.ne'] at hm; linarith
  exact memW12ZeroLoc_comp_diffeo_iff
    (contDiff_unbendingMap aH bH).contDiffOn
    (contDiffOn_unbendingInv ha hR hRκ hd)
    (mapsTo_unbendingMap ha bH hR)
    (mapsTo_unbendingInv ha hR hd)
    (leftInvOn_unbendingInv ha hR hd)
    (rightInvOn_unbendingInv ha hR hd)
    (fun _ _ hbdd ↦ isBounded_image_unbendingMap aH bH hbdd)
    (fun _ hs hbdd ↦ isBounded_image_unbendingInv ha hb hR hd hs hbdd)
    (fun _ hq ↦ norm_fderiv_unbendingMap_le ha hR hq)
    hc_pos
    (fun _ hq ↦ jacobianFactor_eq_abs_fderiv_det aH bH _ ▸
      (jacobianFactor_lower_bound ha hR hRκ hq).le)
    (fun _ hp ↦ norm_fderiv_unbendingInv_le ha hR hRκ hd hp)
    (by positivity)
    (fun _ hp ↦ le_abs_det_fderiv_unbendingInv ha hR hRκ hd hp)

/-- Real weak-gradient chain rule $\hat\nabla (u \circ \Phi) = [\hat\nabla \Phi]^\top
((\nabla u) \circ \Phi)$ almost everywhere on $\hat\Omega$ for $u \in
W^{1,2}_{0,\mathrm{loc}}(\Omega; \mathbb{R})$. -/
theorem weakGrad_comp_unbendingMap_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {u : Vec3 → ℝ}
    (hu : MemW1p0Loc volume (helicalWaveguide aH bH R ha hR hRκ) 2 u) :
    weakGrad volume (straightCylinder R) (u ∘ unbendingMap aH bH)
      =ᵐ[volume.restrict (straightCylinder R)]
      fun q ↦ toLp 2 ((unbendingJacobian aH bH q).transpose *ᵥ
        (weakGrad volume (helicalWaveguide aH bH R ha hR hRκ) u (unbendingMap aH bH q)).ofLp) := by
  have hdet : ∀ q ∈ (straightCylinder R : Set Vec3),
      (fderiv ℝ (unbendingMap aH bH) q).det ≠ 0 := fun q hq ↦ by
    rw [← unbendingJacobian_det_eq_fderiv_det, ← abs_ne_zero, ← jacobianFactor_def]
    exact (jacobianFactor_pos ha hR hRκ hq).ne'
  filter_upwards [hu.weakGrad_comp_diffeo_ae
    ((contDiff_unbendingMap aH bH).of_le (by simp)).contDiffOn
    ((injOn_unbendingMap_iff ha bH hR).mpr hd) hdet (mapsTo_unbendingMap ha bH hR)] with q hq
  rw [hq, ← ofLp_adjoint_fderiv_unbendingMap, toLp_ofLp]

/-- Real-part weak-gradient chain rule $\hat\nabla (\mathrm{Re}\,\hat U) = [\hat\nabla \Phi]^\top
((\nabla \mathrm{Re}\,U) \circ \Phi)$ almost everywhere on $\hat\Omega$ for
$U \in H^1_{0,\mathrm{loc}}(\Omega)$. -/
theorem weakGradRe_comp_unbendingMap_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U) :
    weakGradRe volume (straightCylinder R) (U ∘ unbendingMap aH bH)
      =ᵐ[volume.restrict (straightCylinder R)]
      fun q ↦ toLp 2 ((unbendingJacobian aH bH q).transpose *ᵥ
        (weakGradRe volume (helicalWaveguide aH bH R ha hR hRκ) U
          (unbendingMap aH bH q)).ofLp) := by
  simp only [weakGradRe_def]
  exact weakGrad_comp_unbendingMap_ae ha hR hRκ hd hU.re

/-- Imaginary-part weak-gradient chain rule $\hat\nabla (\mathrm{Im}\,\hat U) =
[\hat\nabla \Phi]^\top ((\nabla \mathrm{Im}\,U) \circ \Phi)$ almost everywhere on $\hat\Omega$
for $U \in H^1_{0,\mathrm{loc}}(\Omega)$. -/
theorem weakGradIm_comp_unbendingMap_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R) {U : Vec3 → ℂ}
    (hU : MemW12ZeroLoc volume (helicalWaveguide aH bH R ha hR hRκ) U) :
    weakGradIm volume (straightCylinder R) (U ∘ unbendingMap aH bH)
      =ᵐ[volume.restrict (straightCylinder R)]
      fun q ↦ toLp 2 ((unbendingJacobian aH bH q).transpose *ᵥ
        (weakGradIm volume (helicalWaveguide aH bH R ha hR hRκ) U
          (unbendingMap aH bH q)).ofLp) := by
  simp only [weakGradIm_def]
  exact weakGrad_comp_unbendingMap_ae ha hR hRκ hd hU.im

end Papers.arxiv_2506_03276
