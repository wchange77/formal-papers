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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Two-Dimensional Cross-Sectional Eigenproblem and Dimension Reduction

This module formalizes Section 4.2 of Jay Gopalakrishnan and Michael Neunteufel, *"Guided modes of
helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean axioms:

1. Cross-section slice identification $\hat D \cong \hat\Gamma(0)$, Jacobian positivity and bounds,
   rank-one representation $\mathcal{A} = I + J^2 r r^\top$, and block inversion of
   $\mathcal{C}^{-1}$.
2. Complex test-function embedding `w12OfTestFunction`, continuity and density on $H_0^1(\hat D)$,
   and strong-weak equivalence for the 2D eigenproblem via `classicalMode2D`.
3. Cylindrical mode lift (`memW12ZeroLoc_lift2DToCylinder`, `cweakGrad_lift2DToCylinder_ae`),
   longitudinal slice integration (`sliceIntegralTestFun`, `sliceIntegral2D`, `sliceIntegralW12`),
   Fubini sesquilinear reductions, and straightened-to-2D equivalence
   (`solves2DWeakEigenproblem_iff_straightened`).

## Main declarations

- `crossSectionEmbed_zero_crossSectionDiskSet`, `mem_straightCylinderSet_iff_crossSectionProj`,
  `isBounded_crossSectionDiskSet`, `jacobianFactor_eq_jacobianFactor2D`,
  `jacobianFactor2D_eq_sub`, `jacobianFactor2D_lower_bound`, `jacobianFactor2D_pos`,
  `reducedMetricMatrix2D_eq_one_add`, `metricMatrix_inv_block`,
  `w12OfTestFunction`, `classicalMode2D`, `solves2DStrongEigenproblem_iff_weak_of_value_ae`,
  `solves2DStrongEigenproblem_iff_weak`, `memW12ZeroLoc_lift2DToCylinder`,
  `cweakGrad_lift2DToCylinder_ae`, `sliceIntegralTestFun`, `sliceIntegral2D`, `sliceIntegralW12`,
  `straightenedSesqA_lift2D_eq`, `straightenedSesqB_lift2D_eq`, `straightenedSesqC_lift2D_eq`,
  `solves2DWeakEigenproblem_iff_straightened` (all inside `Papers.arxiv_2506_03276`).

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`, lines 875–1037):
  - Geometry & `\label{eq:r-and-A}`, $\mathcal{C}^{-1}$ (877–913, 1006–1018):
    `crossSectionEmbed_zero_crossSectionDiskSet`, `jacobianFactor2D_eq_sub`,
    `reducedMetricMatrix2D_eq_one_add`, `metricMatrix_inv_block`.
  - `\label{eq:2D-eigenproblem}` & `\label{eq:12}` (913–957): `classicalMode2D`,
    `solves2DStrongEigenproblem_iff_weak`.
  - Theorem 4.2 (`\label{thm:2D-reduction}`, 939–1037): `sliceIntegral2D`,
    `straightenedSesqA_lift2D_eq`, `straightenedSesqB_lift2D_eq`, `straightenedSesqC_lift2D_eq`,
    `solves2DWeakEigenproblem_iff_straightened`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter Matrix MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix

/-! ### 1. Cross-Section Slice Bijection, Positivity, Rank-One Identity, and Block Inverse -/

/-- Transverse coordinate equivalence for `straightCylinderSet R` via `crossSectionProj`. -/
theorem mem_straightCylinderSet_iff_crossSectionProj {R : ℝ} {q : Vec3} :
    q ∈ straightCylinderSet R ↔ crossSectionProj q ∈ crossSectionDiskSet R := by
  simp [straightCylinderSet_def, crossSectionDiskSet_def]

/-- `crossSectionEmbed x z ∈ straightCylinderSet R` if and only if `x ∈ crossSectionDiskSet R`. -/
theorem crossSectionEmbed_mem_straightCylinderSet_iff {R : ℝ} {x : Vec2} {z : ℝ} :
    crossSectionEmbed x z ∈ straightCylinderSet R ↔ x ∈ crossSectionDiskSet R := by
  rw [mem_straightCylinderSet_iff_crossSectionProj, crossSectionProj_embed]

/-- Embedding `crossSectionDiskSet R` at longitudinal coordinate $s$ yields `cylinderSlice R s`. -/
theorem crossSectionEmbed_crossSectionDiskSet (R s : ℝ) :
    (fun x ↦ crossSectionEmbed x s) '' crossSectionDiskSet R = cylinderSlice R s := by
  ext q; rw [Set.mem_image, mem_cylinderSlice_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx, crossSectionEmbed_two x s⟩
  · rintro ⟨hq, hq2⟩
    refine ⟨crossSectionProj q, mem_straightCylinderSet_iff_crossSectionProj.mp hq, ?_⟩
    ext i; fin_cases i <;> simp [hq2]

/-- Slice correspondence $\hat D \cong \hat\Gamma(0)$: embedding `crossSectionDiskSet R` at
$\hat z = 0$ produces `cylinderSlice R 0`. -/
theorem crossSectionEmbed_zero_crossSectionDiskSet (R : ℝ) :
    (fun x ↦ crossSectionEmbed x 0) '' crossSectionDiskSet R = cylinderSlice R 0 :=
  crossSectionEmbed_crossSectionDiskSet R 0

/-- Squared Euclidean norm formula on `Vec2`: $\|x\|^2 = x_0^2 + x_1^2$. -/
theorem norm_sq_vec2_eq (x : Vec2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Every point of `crossSectionDiskSet R` lies in `Metric.closedBall 0 |R|`. -/
theorem crossSectionDiskSet_subset_closedBall (R : ℝ) :
    crossSectionDiskSet R ⊆ Metric.closedBall (0 : Vec2) |R| := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (sq_le_sq₀ (norm_nonneg x) (abs_nonneg R)).mp
    (by rw [norm_sq_vec2_eq, sq_abs]; exact le_of_lt (mem_crossSectionDiskSet_iff.mp hx))

/-- The 2D cross-section disk `crossSectionDiskSet R` is bounded for every $R \in \mathbb{R}$. -/
theorem isBounded_crossSectionDiskSet (R : ℝ) : Bornology.IsBounded (crossSectionDiskSet R) :=
  Metric.isBounded_closedBall.subset (crossSectionDiskSet_subset_closedBall R)

/-- First coordinate bound $|x_0| < R$ on `crossSectionDiskSet R` when $R > 0$. -/
theorem abs_zero_lt_of_mem_crossSectionDiskSet {R : ℝ} (hR : 0 < R) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) : |x 0| < R := by
  simpa using abs_zero_lt_of_mem_straightCylinderSet hR
    (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx : crossSectionEmbed x 0 ∈ _)

/-- Second coordinate bound $|x_1| < R$ on `crossSectionDiskSet R` when $R > 0$. -/
theorem abs_one_lt_of_mem_crossSectionDiskSet {R : ℝ} (hR : 0 < R) {x : Vec2}
    (hx : x ∈ crossSectionDiskSet R) : |x 1| < R := by
  simpa using abs_one_lt_of_mem_straightCylinderSet hR
    (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx : crossSectionEmbed x 0 ∈ _)

/-- Longitudinal $\hat z$-independence of $J$: $J(q) = J_{2\mathrm{D}}(q_0, q_1)$. -/
theorem jacobianFactor_eq_jacobianFactor2D {aH : ℝ} (ha : 0 < aH) (bH : ℝ) (q : Vec3) :
    jacobianFactor aH bH q = jacobianFactor2D aH bH (crossSectionProj q) := by
  rw [jacobianFactor_eq ha, jacobianFactor2D_def]; simp

/-- On `crossSectionDiskSet R` ($a_{\mathrm{H}} > 0$, $0 < R < \kappa^{-1}$),
$J(x) = 1 - x_0 \kappa$. -/
theorem jacobianFactor2D_eq_sub {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {x : Vec2} (hx : x ∈ crossSectionDiskSet R) :
    jacobianFactor2D aH bH x = 1 - x 0 * helixCurvature aH bH := by
  have h := jacobianFactor_eq_sub_on_cylinder ha hR hRκ
    (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx : crossSectionEmbed x 0 ∈ _)
  rwa [jacobianFactor_eq_jacobianFactor2D ha, crossSectionProj_embed, crossSectionEmbed_zero] at h

/-- Uniform lower bound $1 - R \kappa < J(x)$ on `crossSectionDiskSet R` for $R < \kappa^{-1}$. -/
theorem jacobianFactor2D_lower_bound {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {x : Vec2} (hx : x ∈ crossSectionDiskSet R) :
    1 - R * helixCurvature aH bH < jacobianFactor2D aH bH x := by
  simpa [jacobianFactor_eq_jacobianFactor2D ha] using jacobianFactor_lower_bound ha hR hRκ
    (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx : crossSectionEmbed x 0 ∈ _)

/-- Strict positivity $J(x) > 0$ on `crossSectionDiskSet R` for $R < \kappa^{-1}$. -/
theorem jacobianFactor2D_pos {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {x : Vec2} (hx : x ∈ crossSectionDiskSet R) :
    0 < jacobianFactor2D aH bH x := by
  simpa [jacobianFactor_eq_jacobianFactor2D ha] using jacobianFactor_pos ha hR hRκ
    (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx : crossSectionEmbed x 0 ∈ _)

/-- The $2 \times 2$ cross-sectional metric matrix `reducedMetricMatrix2D` is symmetric. -/
@[simp] theorem transpose_reducedMetricMatrix2D (aH bH : ℝ) (x : Vec2) :
    (reducedMetricMatrix2D aH bH x).transpose = reducedMetricMatrix2D aH bH x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reducedMetricMatrix2D_def]

/-- Rank-one identity $\mathcal{A} = I_{2 \times 2} + J^2 r r^\top$ for $1 - x_0 \kappa \neq 0$. -/
theorem reducedMetricMatrix2D_eq_one_add {aH bH : ℝ} {x : Vec2}
    (hJ : 1 - x 0 * helixCurvature aH bH ≠ 0) :
    reducedMetricMatrix2D aH bH x = 1 + (jacobianFactor2D aH bH x ^ 2) •
      Matrix.vecMulVec (torsionDrift2D aH bH x).ofLp (torsionDrift2D aH bH x).ofLp := by
  have hJ_ne : jacobianFactor2D aH bH x ≠ 0 := by
    rw [jacobianFactor2D_def]; exact abs_ne_zero.mpr hJ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [reducedMetricMatrix2D_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.vecMulVec_apply, torsionDrift2D_zero, torsionDrift2D_one,
      smul_eq_mul] <;> field_simp [hJ_ne] <;> ring

private noncomputable def metricMatrixInvExplicit (aH bH : ℝ) (q : Vec3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let J := jacobianFactor2D aH bH (crossSectionProj q); let τ := helixTorsion aH bH
  (J⁻¹ ^ 2) • Matrix.of
    ![![J ^ 2 + τ ^ 2 * q 1 ^ 2, -(τ ^ 2 * q 0 * q 1), τ * q 1],
      ![-(τ ^ 2 * q 0 * q 1), J ^ 2 + τ ^ 2 * q 0 ^ 2, -(τ * q 0)], ![τ * q 1, -(τ * q 0), 1]]

private lemma metricMatrix_inv_eq_explicit {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    (metricMatrix aH bH q)⁻¹ = metricMatrixInvExplicit aH bH q := by
  have hJsq : jacobianFactor2D aH bH (crossSectionProj q) ^ 2 =
      (1 - q 0 * helixCurvature aH bH) ^ 2 := by
    rw [jacobianFactor2D_def, crossSectionProj_zero, sq_abs]
  have hJ2_ne : (1 - q 0 * helixCurvature aH bH) ^ 2 ≠ 0 := pow_ne_zero 2 hJ
  refine Matrix.inv_eq_left_inv ?_; rw [metricMatrix_eq ha]; ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [metricMatrixInvExplicit, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, Matrix.tail_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, smul_eq_mul,
      inv_pow, hJsq, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      Fin.reduceEq, not_false_eq_true]
    field_simp [hJ2_ne]; ring

/-- Explicit $3 \times 3$ block decomposition of $\mathcal{C}(q)^{-1}$ and $d(q)$ into
$\mathcal{A}$, $r$, and $J^{-2}$ whenever $a_{\mathrm{H}} > 0$ and $1 - q_0 \kappa \neq 0$. -/
theorem metricMatrix_inv_block {aH : ℝ} (ha : 0 < aH) {bH : ℝ} {q : Vec3}
    (hJ : 1 - q 0 * helixCurvature aH bH ≠ 0) :
    let x := crossSectionProj q
    (∀ i j : Fin 2, (metricMatrix aH bH q)⁻¹ (Fin.castSucc i) (Fin.castSucc j) =
      reducedMetricMatrix2D aH bH x i j) ∧
    (∀ i : Fin 2, (metricMatrix aH bH q)⁻¹ (Fin.castSucc i) 2 = torsionDrift2D aH bH x i ∧
      (metricMatrix aH bH q)⁻¹ 2 (Fin.castSucc i) = torsionDrift2D aH bH x i ∧
      metricInvEz aH bH q (Fin.castSucc i) = torsionDrift2D aH bH x i) ∧
    (metricMatrix aH bH q)⁻¹ 2 2 = (jacobianFactor2D aH bH x)⁻¹ ^ 2 := by
  dsimp only; rw [metricMatrix_inv_eq_explicit ha hJ]
  refine ⟨fun i j ↦ ?_, fun i ↦ ⟨?_, ?_, ?_⟩, by simp [metricMatrixInvExplicit]⟩
  · fin_cases i <;> fin_cases j <;> simp [metricMatrixInvExplicit, reducedMetricMatrix2D_def]
  · fin_cases i <;> simp [metricMatrixInvExplicit, torsionDrift2D_def]
  · fin_cases i <;> simp [metricMatrixInvExplicit, torsionDrift2D_def]
  · rw [metricInvEz_eq ha hJ, jacobianFactor_eq_jacobianFactor2D ha]
    fin_cases i <;> · simp [-mul_eq_mul_left_iff]; ring

/-! ### 2. Strong-to-Weak and Weak-to-Strong Equivalence for the 2D Eigenproblem -/

/-- Canonical embedding of a complex test function $\psi \in \mathcal{D}(\Omega; \mathbb{C})$ into
`TauCeti.W12Complex volume Ω` via its real and imaginary parts. -/
noncomputable def w12OfTestFunction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : 𝓓(Ω, ℂ)) : TauCeti.W12Complex volume Ω :=
  TauCeti.W12Complex.mk
    (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.postcompCLM Complex.reCLM ψ))
    (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.postcompCLM Complex.imCLM ψ))

theorem w12OfTestFunction_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℂ)) :
    w12OfTestFunction ψ = TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume Ω 2
      (TestFunction.postcompCLM Complex.reCLM ψ)) (TauCeti.W1p.ofTestFunctionₗ volume Ω 2
      (TestFunction.postcompCLM Complex.imCLM ψ)) := by rfl

/-- Every embedded complex test function belongs to `TauCeti.w12ZeroSubmodule volume Ω`. -/
theorem w12OfTestFunction_mem_w12ZeroSubmodule {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : 𝓓(Ω, ℂ)) : w12OfTestFunction ψ ∈ TauCeti.w12ZeroSubmodule volume Ω :=
  (TauCeti.mem_w12ZeroSubmodule_iff _).mpr
    ⟨TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩

/-- The `L²` value of `w12OfTestFunction ψ` agrees almost everywhere on $\Omega$ with $\psi$. -/
theorem value_w12OfTestFunction_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℂ)) :
    TauCeti.W12Complex.value (w12OfTestFunction ψ) =ᵐ[volume.restrict Ω] ψ := by
  filter_upwards [TauCeti.W12Complex.value_apply_ae (w12OfTestFunction ψ),
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2)
      (TestFunction.postcompCLM Complex.reCLM ψ),
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2)
      (TestFunction.postcompCLM Complex.imCLM ψ)] with x hval hre him
  rw [hval, w12OfTestFunction_def, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hre, him]
  change ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) = ψ x; simp [mul_comm Complex.I]

/-- Whenever `W12Complex.value Uhat` agrees almost everywhere on $\Omega$ with a $C^1$ function
$U$, `w12ComplexGrad Uhat` agrees almost everywhere on $\Omega$ with `cgrad U`. -/
theorem w12ComplexGrad_ae_eq_cgrad_of_value_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Uhat : TauCeti.W12Complex volume Ω} {U : EuclideanSpace ℝ (Fin d) → ℂ}
    (hU : ContDiffOn ℝ 1 U Ω) (hval : TauCeti.W12Complex.value Uhat =ᵐ[volume.restrict Ω] U) :
    w12ComplexGrad Uhat =ᵐ[volume.restrict Ω] cgrad U := by
  have hre_val : TauCeti.W1p.value Uhat.re =ᵐ[volume.restrict Ω] fun x ↦ (U x).re := by
    filter_upwards [TauCeti.W12Complex.re_value_apply_ae Uhat, hval] with _ hx hv; rw [← hx, hv]
  have him_val : TauCeti.W1p.value Uhat.im =ᵐ[volume.restrict Ω] fun x ↦ (U x).im := by
    filter_upwards [TauCeti.W12Complex.im_value_apply_ae Uhat, hval] with _ hx hv; rw [← hx, hv]
  have hre_g : TauCeti.W12Complex.gradRe Uhat =ᵐ[volume.restrict Ω] gradient fun x ↦ (U x).re := by
    rw [TauCeti.W12Complex.gradRe_def]
    exact (MeasureTheory.weakGrad_w1p_value_ae Uhat.re).symm.trans <|
      (MeasureTheory.weakGrad_congr_ae hre_val).trans
        (MeasureTheory.weakGrad_ae_eq_gradient_of_contDiffOn
          (Complex.reCLM.contDiff.comp_contDiffOn hU)).2
  have him_g : TauCeti.W12Complex.gradIm Uhat =ᵐ[volume.restrict Ω] gradient fun x ↦ (U x).im := by
    rw [TauCeti.W12Complex.gradIm_def]
    exact (MeasureTheory.weakGrad_w1p_value_ae Uhat.im).symm.trans <|
      (MeasureTheory.weakGrad_congr_ae him_val).trans
        (MeasureTheory.weakGrad_ae_eq_gradient_of_contDiffOn
          (Complex.imCLM.contDiff.comp_contDiffOn hU)).2
  filter_upwards [hre_g, him_g] with x hxre hxim
  ext i; rw [w12ComplexGrad_apply, cgrad_def, hxre, hxim]; simp

/-- The Sobolev gradient of `w12OfTestFunction ψ` agrees a.e. on $\Omega$ with `cgrad ψ`. -/
theorem w12ComplexGrad_w12OfTestFunction_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : 𝓓(Ω, ℂ)) : w12ComplexGrad (w12OfTestFunction ψ) =ᵐ[volume.restrict Ω] cgrad ψ :=
  w12ComplexGrad_ae_eq_cgrad_of_value_ae (ψ.contDiff.contDiffOn.of_le (by simp))
    (value_w12OfTestFunction_ae ψ)

private noncomputable def w12ComplexGradCoordL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) : TauCeti.W12Complex volume Ω →L[ℝ]
      Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let projLp := (EuclideanSpace.proj i).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (TauCeti.W12Complex.ofRealLpCLM volume Ω).comp (projLp.comp TauCeti.W12Complex.gradReL) +
    (TauCeti.W12Complex.iMulOfRealLpCLM volume Ω).comp (projLp.comp TauCeti.W12Complex.gradImL)

private lemma w12ComplexGradCoordL_apply_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) (u : TauCeti.W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict Ω, w12ComplexGradCoordL Ω i u x = w12ComplexGrad u x i := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let reLp := proj.compLpL 2 μΩ (TauCeti.W12Complex.gradRe u)
  let imLp := proj.compLpL 2 μΩ (TauCeti.W12Complex.gradIm u)
  have h2 : ⇑(TauCeti.W12Complex.ofRealLpCLM volume Ω reLp) =ᵐ[μΩ] fun x ↦ (reLp x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL reLp
  have h3 : ⇑(TauCeti.W12Complex.iMulOfRealLpCLM volume Ω imLp) =ᵐ[μΩ]
      fun x ↦ Complex.I * (imLp x : ℂ) := by
    filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL
      (p := 2) (μ := μΩ) imLp] with x hx
    change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μΩ imLp x = _
    rw [hx]; simp [Complex.real_smul, mul_comm]
  filter_upwards [Lp.coeFn_add (TauCeti.W12Complex.ofRealLpCLM volume Ω reLp)
      (TauCeti.W12Complex.iMulOfRealLpCLM volume Ω imLp), h2, h3,
    proj.coeFn_compLpL (p := 2) (μ := μΩ) (TauCeti.W12Complex.gradRe u),
    proj.coeFn_compLpL (p := 2) (μ := μΩ) (TauCeti.W12Complex.gradIm u)] with x ha hre him hpr hpi
  change (TauCeti.W12Complex.ofRealLpCLM volume Ω reLp +
    TauCeti.W12Complex.iMulOfRealLpCLM volume Ω imLp) x = _
  rw [ha, Pi.add_apply, hre, him]
  change (proj.compLpL 2 μΩ (TauCeti.W12Complex.gradRe u) x : ℂ) +
    Complex.I * (proj.compLpL 2 μΩ (TauCeti.W12Complex.gradIm u) x : ℂ) = _
  rw [hpr, hpi, w12ComplexGrad_apply]; rfl

private lemma memLp_w12ComplexGrad_coord {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W12Complex volume Ω) (i : Fin d) :
    MemLp (fun x ↦ w12ComplexGrad u x i) 2 (volume.restrict Ω) :=
  (Lp.memLp (w12ComplexGradCoordL Ω i u)).ae_eq (w12ComplexGradCoordL_apply_ae Ω i u)

private lemma l2Inner_value_eq_L2_inner {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 (volume.restrict Ω))
    (V : TauCeti.W12Complex volume Ω) : l2Inner (Ω : Set _) f (TauCeti.W12Complex.value V) =
      ⟪TauCeti.W12Complex.value V, hf.toLp f⟫_ℂ := by
  rw [L2.inner_def, l2Inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma setIntegral_mul_conj_grad_eq_L2_inner {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : MemLp f 2 (volume.restrict Ω))
    (i : Fin d) (V : TauCeti.W12Complex volume Ω) :
    (∫ x in (Ω : Set _), f x * starRingEnd ℂ (w12ComplexGrad V x i)) =
      ⟪w12ComplexGradCoordL Ω i V, hf.toLp f⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [w12ComplexGradCoordL_apply_ae Ω i V, hf.coeFn_toLp] with x hg hx
  rw [hg, hx]; simp

private def posJacobian2DSet (aH bH : ℝ) : Set Vec2 :=
  {x : Vec2 | 0 < 1 - x 0 * helixCurvature aH bH}

private lemma closedBall_subset_posJacobian2DSet {aH bH R : ℝ} (ha : 0 < aH)
    (hRκ : R < (helixCurvature aH bH)⁻¹) :
    Metric.closedBall (0 : Vec2) R ⊆ posJacobian2DSet aH bH := fun x hx ↦ by
  have hκ := helixCurvature_pos ha bH
  have hRκ1 : R * helixCurvature aH bH < 1 := by
    simpa [inv_mul_cancel₀ hκ.ne'] using mul_lt_mul_of_pos_right hRκ hκ
  have hx0 : x 0 ≤ R := (le_abs_self (x 0)).trans
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans
      (by simpa [Metric.mem_closedBall] using hx))
  have hmul := mul_le_mul_of_nonneg_right hx0 hκ.le
  change 0 < 1 - x 0 * helixCurvature aH bH; linarith

private lemma crossSectionDiskSet_subset_posJacobian2DSet {aH bH R : ℝ} (ha : 0 < aH)
    (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹) :
    crossSectionDiskSet R ⊆ posJacobian2DSet aH bH :=
  Subset.trans (by simpa [abs_of_pos hR] using crossSectionDiskSet_subset_closedBall R)
    (closedBall_subset_posJacobian2DSet ha hRκ)

private lemma contDiff_coord2D (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ x i) :=
  contDiff_euclidean.mp contDiff_id i

private lemma contDiffOn_jacobianFactor2D {aH bH : ℝ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (jacobianFactor2D aH bH) (posJacobian2DSet aH bH) :=
  (contDiff_const.sub ((contDiff_coord2D 0).mul contDiff_const)).contDiffOn.congr
    fun _ hx ↦ by rw [jacobianFactor2D_def, abs_of_pos hx]

private lemma contDiffOn_inv_jacobianFactor2D {aH bH : ℝ} : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x : Vec2 ↦ (jacobianFactor2D aH bH x)⁻¹) (posJacobian2DSet aH bH) :=
  ((contDiff_const.sub ((contDiff_coord2D 0).mul contDiff_const)).contDiffOn.inv
    fun _ hx ↦ ne_of_gt hx).congr fun x hx ↦ by
      change 0 < 1 - x 0 * helixCurvature aH bH at hx; rw [jacobianFactor2D_def, abs_of_pos hx]; rfl

private lemma contDiffOn_torsionDrift2D_coord (aH bH : ℝ) (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x : Vec2 ↦ torsionDrift2D aH bH x i) (posJacobian2DSet aH bH) := by
  have hinv2 := (contDiffOn_inv_jacobianFactor2D (aH := aH) (bH := bH)).pow 2; fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, torsionDrift2D_zero] using
      hinv2.mul (contDiffOn_const.mul (contDiff_coord2D 1).contDiffOn)
  · simpa only [Fin.mk_one, Fin.isValue, torsionDrift2D_one] using
      hinv2.mul (contDiffOn_const.mul (contDiff_coord2D 0).contDiffOn).neg

private lemma contDiffOn_reducedMetricMatrix2D_entry (aH bH : ℝ) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ reducedMetricMatrix2D aH bH x i j)
      (posJacobian2DSet aH bH) := by
  have hinv2 := (contDiffOn_inv_jacobianFactor2D (aH := aH) (bH := bH)).pow 2
  have hJ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec2 ↦ jacobianFactor2D aH bH x ^ 2)
      (posJacobian2DSet aH bH) :=
    ((contDiff_const.sub ((contDiff_coord2D 0).mul contDiff_const)).pow 2).contDiffOn.congr
      fun _ _ ↦ by rw [jacobianFactor2D_def, sq_abs]
  have hp0 := (contDiff_coord2D 0).contDiffOn (s := posJacobian2DSet aH bH)
  have hp1 := (contDiff_coord2D 1).contDiffOn (s := posJacobian2DSet aH bH)
  fin_cases i <;> fin_cases j <;>
  · simp only [reducedMetricMatrix2D_def, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    first
    | exact hinv2.mul (hJ2.add (contDiffOn_const.mul (hp1.pow 2)))
    | exact hinv2.mul ((contDiffOn_const.mul hp0).mul hp1).neg
    | exact hinv2.mul (hJ2.add (contDiffOn_const.mul (hp0.pow 2)))

private lemma memLp_top_real_posJacobian {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {f : Vec2 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (posJacobian2DSet aH bH)) :
    MemLp (fun x ↦ (f x : ℂ)) ∞ (volume.restrict (crossSectionDisk R)) := by
  rw [coe_crossSectionDisk]
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hf).continuousOn.mono
    (closedBall_subset_posJacobian2DSet ha hRκ)).memLp_restrict_of_subset_isCompact
    (isCompact_closedBall 0 R) (isOpen_crossSectionDiskSet R).measurableSet
    (by simpa [abs_of_pos hR] using crossSectionDiskSet_subset_closedBall R) ∞

private lemma memLp_sesq2D_coeffs {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R)))
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) : (∀ i : Fin 2, MemLp (fun x ↦
      ((jacobianFactor2D aH bH x : ℂ) • realMatMulCVec (reducedMetricMatrix2D aH bH x)
        (w12ComplexGrad Uhat x)) i) 2 (volume.restrict (crossSectionDisk R))) ∧
    MemLp (fun x ↦ ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
      TauCeti.W12Complex.value Uhat x) 2 (volume.restrict (crossSectionDisk R)) ∧
    (∀ i : Fin 2, MemLp (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * TauCeti.W12Complex.value Uhat x *
      (torsionDrift2D aH bH x i : ℂ)) 2 (volume.restrict (crossSectionDisk R))) ∧
    MemLp (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * realDotCVec (torsionDrift2D aH bH x)
      (w12ComplexGrad Uhat x)) 2 (volume.restrict (crossSectionDisk R)) ∧
    MemLp (fun x ↦ ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * TauCeti.W12Complex.value Uhat x)
      2 (volume.restrict (crossSectionDisk R)) := by
  have hU_lp := Lp.memLp (TauCeti.W12Complex.value Uhat)
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [show (fun x ↦ ((jacobianFactor2D aH bH x : ℂ) •
        realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)) i) =
      fun x ↦ ((jacobianFactor2D aH bH x * reducedMetricMatrix2D aH bH x i 0 : ℝ) : ℂ) *
          w12ComplexGrad Uhat x 0 +
        ((jacobianFactor2D aH bH x * reducedMetricMatrix2D aH bH x i 1 : ℝ) : ℂ) *
          w12ComplexGrad Uhat x 1 by ext x; simp [Fin.sum_univ_two]; ring]
    have ht : ∀ j : Fin 2, MemLp _ 2 _ := fun j ↦ (memLp_top_real_posJacobian ha hR hRκ
      (contDiffOn_jacobianFactor2D.mul (contDiffOn_reducedMetricMatrix2D_entry aH bH i j))).mul
      (memLp_w12ComplexGrad_coord Uhat j)
    exact (ht 0).add (ht 1)
  · have hn_c : MemLp (fun x ↦ (n2D x : ℂ)) ∞ (volume.restrict (crossSectionDisk R)) :=
      Complex.ofRealCLM.comp_memLp' hn_bdd
    have hn2 : MemLp (fun x ↦ (n2D x : ℂ) * (n2D x : ℂ)) ∞ (volume.restrict (crossSectionDisk R)) :=
      hn_c.mul hn_c
    have hm : MemLp (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * ((k ^ 2 : ℝ) : ℂ) *
        ((n2D x : ℂ) * (n2D x : ℂ))) ∞ (volume.restrict (crossSectionDisk R)) :=
      ((memLp_top_real_posJacobian ha hR hRκ contDiffOn_jacobianFactor2D).mul_const
        ((k ^ 2 : ℝ) : ℂ)).mul hn2
    exact (hm.ae_eq (.of_forall fun _ ↦ by push_cast; ring)).mul hU_lp
  · exact ((memLp_top_real_posJacobian ha hR hRκ (contDiffOn_jacobianFactor2D.mul
      (contDiffOn_torsionDrift2D_coord aH bH i))).mul hU_lp).ae_eq
      (.of_forall fun _ ↦ by dsimp; push_cast; ring)
  · rw [show (fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
        realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x)) =
      fun x ↦ ((jacobianFactor2D aH bH x * torsionDrift2D aH bH x 0 : ℝ) : ℂ) *
          w12ComplexGrad Uhat x 0 +
        ((jacobianFactor2D aH bH x * torsionDrift2D aH bH x 1 : ℝ) : ℂ) *
          w12ComplexGrad Uhat x 1 by ext x; simp [realDotCVec_def, Fin.sum_univ_two]; ring]
    have ht : ∀ j : Fin 2, MemLp _ 2 _ := fun j ↦ (memLp_top_real_posJacobian ha hR hRκ
      (contDiffOn_jacobianFactor2D.mul (contDiffOn_torsionDrift2D_coord aH bH j))).mul
      (memLp_w12ComplexGrad_coord Uhat j)
    exact (ht 0).add (ht 1)
  · exact ((memLp_top_real_posJacobian ha hR hRκ contDiffOn_inv_jacobianFactor2D).ae_eq
      (.of_forall fun _ ↦ by simp)).mul hU_lp

private lemma integrable_mul_conj_of_memLp_two {R : ℝ} {f g : Vec2 → ℂ}
    (hf : MemLp f 2 (volume.restrict (crossSectionDisk R)))
    (hg : MemLp g 2 (volume.restrict (crossSectionDisk R))) :
    IntegrableOn (fun x ↦ f x * starRingEnd ℂ (g x)) (crossSectionDiskSet R) volume := by
  rw [IntegrableOn, ← coe_crossSectionDisk R]
  refine (L2.integrable_inner (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx; simp [hfx, hgx]

private lemma continuous_and_add_l2Inner_value {R : ℝ} {f : Vec2 → ℂ}
    (hf : MemLp f 2 (volume.restrict (crossSectionDisk R))) :
    Continuous (fun V : TauCeti.W12Complex volume (crossSectionDisk R) ↦
      l2Inner (crossSectionDiskSet R) f (TauCeti.W12Complex.value V)) ∧
    ∀ V₁ V₂ : TauCeti.W12Complex volume (crossSectionDisk R),
      l2Inner (crossSectionDiskSet R) f (TauCeti.W12Complex.value (V₁ + V₂)) =
        l2Inner (crossSectionDiskSet R) f (TauCeti.W12Complex.value V₁) +
        l2Inner (crossSectionDiskSet R) f (TauCeti.W12Complex.value V₂) := by
  let L : TauCeti.W12Complex volume (crossSectionDisk R) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (((innerSL ℂ (hf.toLp f)).restrictScalars ℝ).comp
      (TauCeti.W12Complex.valueRealL (mu := volume) (Omega := crossSectionDisk R)))
  have hL : ∀ V, l2Inner (crossSectionDiskSet R) f (TauCeti.W12Complex.value V) = L V := fun V ↦ by
    rw [← coe_crossSectionDisk R, l2Inner_value_eq_L2_inner hf V]
    exact (inner_conj_symm (TauCeti.W12Complex.value V) (hf.toLp f)).symm
  exact ⟨by simpa only [hL] using L.continuous, fun V₁ V₂ ↦ by rw [hL, hL, hL, L.map_add]⟩

private lemma continuous_and_add_setIntegral_grad {R : ℝ} {f : Vec2 → ℂ}
    (hf : MemLp f 2 (volume.restrict (crossSectionDisk R))) (i : Fin 2) :
    Continuous (fun V : TauCeti.W12Complex volume (crossSectionDisk R) ↦
      ∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (w12ComplexGrad V x i)) ∧
    ∀ V₁ V₂ : TauCeti.W12Complex volume (crossSectionDisk R),
      (∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (w12ComplexGrad (V₁ + V₂) x i)) =
        (∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (w12ComplexGrad V₁ x i)) +
        (∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (w12ComplexGrad V₂ x i)) := by
  let L : TauCeti.W12Complex volume (crossSectionDisk R) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (((innerSL ℂ (hf.toLp f)).restrictScalars ℝ).comp
      (w12ComplexGradCoordL (crossSectionDisk R) i))
  have hL : ∀ V, (∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (w12ComplexGrad V x i)) =
      L V := fun V ↦ by
    rw [← coe_crossSectionDisk R, setIntegral_mul_conj_grad_eq_L2_inner hf i V]
    exact (inner_conj_symm (w12ComplexGradCoordL (crossSectionDisk R) i V) (hf.toLp f)).symm
  exact ⟨by simpa only [hL] using L.continuous, fun V₁ V₂ ↦ by rw [hL, hL, hL, L.map_add]⟩

private lemma sesq2D_clm_decomp {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R)))
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    (Continuous (fun Vhat ↦ sesqA2D aH bH R k n2D Uhat Vhat) ∧ ∀ V₁ V₂,
      sesqA2D aH bH R k n2D Uhat (V₁ + V₂) =
        sesqA2D aH bH R k n2D Uhat V₁ + sesqA2D aH bH R k n2D Uhat V₂) ∧
    (Continuous (fun Vhat ↦ sesqB2D aH bH R Uhat Vhat) ∧ ∀ V₁ V₂,
      sesqB2D aH bH R Uhat (V₁ + V₂) = sesqB2D aH bH R Uhat V₁ + sesqB2D aH bH R Uhat V₂) ∧
    (Continuous (fun Vhat ↦ sesqC2D aH bH R Uhat Vhat) ∧ ∀ V₁ V₂,
      sesqC2D aH bH R Uhat (V₁ + V₂) = sesqC2D aH bH R Uhat V₁ + sesqC2D aH bH R Uhat V₂) := by
  let Jc (x : Vec2) : ℂ := jacobianFactor2D aH bH x; let Uv := TauCeti.W12Complex.value Uhat
  let a0 (x : Vec2) :=
    (Jc x • realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)) 0
  let a1 (x : Vec2) :=
    (Jc x • realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)) 1
  let av (x : Vec2) := ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * Uv x
  let b0 (x : Vec2) := Jc x * Uv x * (torsionDrift2D aH bH x 0 : ℂ)
  let b1 (x : Vec2) := Jc x * Uv x * (torsionDrift2D aH bH x 1 : ℂ)
  let bv (x : Vec2) := Jc x * realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x)
  have hc := memLp_sesq2D_coeffs ha hR hRκ k hn_bdd Uhat
  have pA0 := continuous_and_add_setIntegral_grad (f := a0) (hc.1 0) 0
  have pA1 := continuous_and_add_setIntegral_grad (f := a1) (hc.1 1) 1
  have pAv := continuous_and_add_l2Inner_value (f := av) hc.2.1
  have pB0 := continuous_and_add_setIntegral_grad (f := b0) (hc.2.2.1 0) 0
  have pB1 := continuous_and_add_setIntegral_grad (f := b1) (hc.2.2.1 1) 1
  have pBv := continuous_and_add_l2Inner_value (f := bv) hc.2.2.2.1
  have pC := continuous_and_add_l2Inner_value hc.2.2.2.2
  have hA : ∀ V, sesqA2D aH bH R k n2D Uhat V =
      ((∫ x in crossSectionDiskSet R, a0 x * starRingEnd ℂ (w12ComplexGrad V x 0)) +
        ∫ x in crossSectionDiskSet R, a1 x * starRingEnd ℂ (w12ComplexGrad V x 1)) -
      l2Inner (crossSectionDiskSet R) av (TauCeti.W12Complex.value V) := fun V ↦ by
    rw [sesqA2D_def, l2Inner_cvec_eq]; simp_rw [Fin.sum_univ_two]
    exact congrArg (· - _) (integral_add
      (integrable_mul_conj_of_memLp_two (hc.1 0) (memLp_w12ComplexGrad_coord V 0))
      (integrable_mul_conj_of_memLp_two (hc.1 1) (memLp_w12ComplexGrad_coord V 1)))
  have hB : ∀ V, sesqB2D aH bH R Uhat V = Complex.I *
      (((∫ x in crossSectionDiskSet R, b0 x * starRingEnd ℂ (w12ComplexGrad V x 0)) +
        ∫ x in crossSectionDiskSet R, b1 x * starRingEnd ℂ (w12ComplexGrad V x 1)) -
      l2Inner (crossSectionDiskSet R) bv (TauCeti.W12Complex.value V)) := fun V ↦ by
    rw [sesqB2D_def]; refine congrArg (fun z ↦ Complex.I * (z - _)) ?_
    rw [← integral_add (integrable_mul_conj_of_memLp_two (hc.2.2.1 0)
      (memLp_w12ComplexGrad_coord V 0)) (integrable_mul_conj_of_memLp_two (hc.2.2.1 1)
      (memLp_w12ComplexGrad_coord V 1)), l2Inner_scalar_eq]
    refine setIntegral_congr_fun (isOpen_crossSectionDiskSet R).measurableSet fun _ _ ↦ ?_
    dsimp only [b0, b1]
    simp only [realDotCVec_def, Fin.sum_univ_two, map_add, map_mul, Complex.conj_ofReal]; ring
  exact ⟨⟨by rw [funext hA]; exact (pA0.1.add pA1.1).sub pAv.1,
      fun V₁ V₂ ↦ by rw [hA, hA, hA, pA0.2, pA1.2, pAv.2]; ring⟩,
    ⟨by rw [funext hB]; exact continuous_const.mul ((pB0.1.add pB1.1).sub pBv.1),
      fun V₁ V₂ ↦ by rw [hB, hB, hB, pB0.2, pB1.2, pBv.2]; ring⟩,
    ⟨by rw [funext (sesqC2D_def aH bH R Uhat)]; exact pC.1,
      fun V₁ V₂ ↦ by rw [sesqC2D_def, sesqC2D_def, sesqC2D_def, pC.2]⟩⟩

/-- Continuity of the 2D quadratic sesquilinear functional in `Vhat` on `TauCeti.W12Complex`
whenever $a_{\mathrm{H}} > 0$, $0 < R < \kappa^{-1}$, and `n2D` is essentially bounded. -/
theorem continuous_sesqQuadratic2D {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R))) (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    Continuous (fun Vhat : TauCeti.W12Complex volume (crossSectionDisk R) ↦
      sesqA2D aH bH R k n2D Uhat Vhat + (β : ℂ) * sesqB2D aH bH R Uhat Vhat +
        (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat Vhat) := by
  have hd := sesq2D_clm_decomp ha hR hRκ k hn_bdd Uhat
  exact (hd.1.1.add (continuous_const.mul hd.2.1.1)).add (continuous_const.mul hd.2.2.1)

/-- Density upgrade on $H_0^1(\hat D)$: if the 2D quadratic sesquilinear equation holds against
`w12OfTestFunction ψ` for every $\psi \in \mathcal{D}(\hat D; \mathbb{C})$, then it holds on
$H_0^1(\hat D)$. -/
theorem sesqQuadratic2D_eq_zero_of_forall_testFunction {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R))) (β : ℝ)
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} (htest : ∀ ψ : 𝓓(crossSectionDisk R, ℂ),
      sesqA2D aH bH R k n2D Uhat (w12OfTestFunction ψ) + (β : ℂ) *
        sesqB2D aH bH R Uhat (w12OfTestFunction ψ) +
        (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat (w12OfTestFunction ψ) = 0)
    {Vhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hVhat : Vhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    sesqA2D aH bH R k n2D Uhat Vhat + (β : ℂ) * sesqB2D aH bH R Uhat Vhat +
      (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat Vhat = 0 := by
  let Q : TauCeti.W12Complex volume (crossSectionDisk R) → ℂ := fun V ↦
    sesqA2D aH bH R k n2D Uhat V + (β : ℂ) * sesqB2D aH bH R Uhat V +
      (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat V
  have hQ_cont : Continuous Q := continuous_sesqQuadratic2D ha hR hRκ k hn_bdd β Uhat
  have hpart : ∀ (emb : TauCeti.W1p volume (crossSectionDisk R) 2 →
        TauCeti.W12Complex volume (crossSectionDisk R)) (L : ℝ →L[ℝ] ℂ), Continuous emb →
      (∀ φ : 𝓓(crossSectionDisk R, ℝ),
        emb (TauCeti.W1p.ofTestFunctionₗ volume (crossSectionDisk R) 2 φ) =
          w12OfTestFunction (TestFunction.postcompCLM L φ)) →
      ∀ w ∈ TauCeti.w1p0Submodule volume (crossSectionDisk R) 2, Q (emb w) = 0 :=
    fun emb L hemb hφ ↦ TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_singleton.preimage (hQ_cont.comp hemb)) fun φ ↦ by
        change Q (emb _) = 0; rw [hφ φ]; exact htest _
  have hzero_val : TauCeti.W1p.value (0 : TauCeti.W1p volume (crossSectionDisk R) 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  have hre_zero := hpart (fun w ↦ TauCeti.W12Complex.mk w 0) Complex.ofRealCLM
    (continuous_iff_continuousAt.mpr fun _ ↦
      TauCeti.W12Complex.tendsto_iff_re_im.mpr ⟨tendsto_id, tendsto_const_nhds⟩)
    fun φ ↦ TauCeti.W12Complex.ext_value <| Lp.ext <| by
      filter_upwards [TauCeti.W12Complex.value_apply_ae _,
        value_w12OfTestFunction_ae (TestFunction.postcompCLM Complex.ofRealCLM φ),
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := crossSectionDisk R)
          (p := 2) φ, Lp.coeFn_zero ℝ 2 _] with x h1 h2 h3 h0
      rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, hzero_val, h0]; simp
  let iCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  have him_zero := hpart (fun w ↦ TauCeti.W12Complex.mk 0 w) iCLM
    (continuous_iff_continuousAt.mpr fun _ ↦
      TauCeti.W12Complex.tendsto_iff_re_im.mpr ⟨tendsto_const_nhds, tendsto_id⟩)
    fun φ ↦ TauCeti.W12Complex.ext_value <| Lp.ext <| by
      filter_upwards [TauCeti.W12Complex.value_apply_ae _,
        value_w12OfTestFunction_ae (TestFunction.postcompCLM iCLM φ),
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := crossSectionDisk R)
          (p := 2) φ, Lp.coeFn_zero ℝ 2 _] with x h1 h2 h3 h0
      rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, hzero_val, h0]
      simp [iCLM, Complex.real_smul, mul_comm]
  obtain ⟨hre, him⟩ := (TauCeti.mem_w12ZeroSubmodule_iff Vhat).mp hVhat
  have hsplit : Vhat = TauCeti.W12Complex.mk Vhat.re 0 + TauCeti.W12Complex.mk 0 Vhat.im := by
    ext <;> simp
  have hd := sesq2D_clm_decomp ha hR hRκ k hn_bdd Uhat
  have hQ_add : ∀ V₁ V₂, Q (V₁ + V₂) = Q V₁ + Q V₂ := fun V₁ V₂ ↦ by
    simp only [Q, hd.1.2, hd.2.1.2, hd.2.2.2]; ring
  change Q Vhat = 0; rw [hsplit, hQ_add, hre_zero Vhat.re hre, him_zero Vhat.im him, add_zero]

private noncomputable def strong2DResidual (aH bH k : ℝ) (n2D : Vec2 → ℝ) (β : ℝ)
    (U2D : Vec2 → ℂ) (x : Vec2) : ℂ :=
  cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x +
    Complex.I * (β : ℂ) * cdiv (fun y ↦
      ((jacobianFactor2D aH bH y : ℂ) * U2D y) • realVecToCVec (torsionDrift2D aH bH y)) x +
    Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
      realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x) +
    ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x -
    (β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x

private lemma strong2D_regularity {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn : ContinuousOn n2D (crossSectionDisk R)) (β : ℝ) {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R)) :
    (∀ i : Fin 2, ContDiffOn ℝ 1 (fun x ↦ ((jacobianFactor2D aH bH x : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH x) (cgrad U2D x)) i) (crossSectionDisk R)) ∧
    (∀ i : Fin 2, ContDiffOn ℝ 1 (fun x ↦ (((jacobianFactor2D aH bH x : ℂ) * U2D x) •
      realVecToCVec (torsionDrift2D aH bH x)) i) (crossSectionDisk R)) ∧
    ContinuousOn (fun x ↦ cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x) (crossSectionDisk R) ∧
    ContinuousOn (fun x ↦ Complex.I * (β : ℂ) * cdiv (fun y ↦ ((jacobianFactor2D aH bH y : ℂ) *
      U2D y) • realVecToCVec (torsionDrift2D aH bH y)) x) (crossSectionDisk R) ∧
    ContinuousOn (fun x ↦ Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
      realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x)) (crossSectionDisk R) ∧
    ContinuousOn (fun x ↦ ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x)
      (crossSectionDisk R) ∧
    ContinuousOn (fun x ↦ -((β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x))
      (crossSectionDisk R) ∧
    ContinuousOn (strong2DResidual aH bH k n2D β U2D) (crossSectionDisk R) := by
  have hO := (crossSectionDisk R).isOpen
  have hsub : (crossSectionDisk R : Set Vec2) ⊆ posJacobian2DSet aH bH := by
    rw [coe_crossSectionDisk]; exact crossSectionDiskSet_subset_posJacobian2DSet ha hR hRκ
  have h1le : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hJ1 : ContDiffOn ℝ 1 (fun x ↦ (jacobianFactor2D aH bH x : ℂ)) (crossSectionDisk R) :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_jacobianFactor2D).mono hsub).of_le h1le
  have hJinv0 : ContinuousOn (fun x ↦ ((jacobianFactor2D aH bH x)⁻¹ : ℂ)) (crossSectionDisk R) :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_inv_jacobianFactor2D).congr
      fun _ _ ↦ by simp).continuousOn.mono hsub
  have hr1 := fun i : Fin 2 ↦ ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_torsionDrift2D_coord aH bH i)).mono hsub).of_le h1le
  have hA1 := fun i j : Fin 2 ↦ ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_reducedMetricMatrix2D_entry aH bH i j)).mono hsub).of_le h1le
  have hF1_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x ↦ ((jacobianFactor2D aH bH x : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH x) (cgrad U2D x)) i) (crossSectionDisk R) :=
    fun i ↦ (hJ1.mul (((hA1 i 0).mul (contDiffOn_cgrad_coord hO hU 0)).add
      ((hA1 i 1).mul (contDiffOn_cgrad_coord hO hU 1)))).congr fun _ _ ↦ by
        simp [Fin.sum_univ_two]; ring
  have hF2_cd : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x ↦ (((jacobianFactor2D aH bH x : ℂ) * U2D x) •
      realVecToCVec (torsionDrift2D aH bH x)) i) (crossSectionDisk R) :=
    fun i ↦ ((hJ1.mul (hU.of_le (by norm_num))).mul (hr1 i)).congr fun _ _ ↦ by simp
  have hc_div : ∀ {G : Vec2 → CVec 2},
      (∀ i : Fin 2, ContDiffOn ℝ 1 (fun x ↦ G x i) (crossSectionDisk R)) →
      ContinuousOn (cdiv G) (crossSectionDisk R) := fun {G} hG ↦ by
    rw [show cdiv G = fun x ↦ fderiv ℝ (fun y ↦ G y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ G y 1) x (EuclideanSpace.single 1 1) from
        funext fun _ ↦ by simp [cdiv_def, Fin.sum_univ_two]]
    exact (((hG 0).fderiv_of_isOpen hO (m := 0) le_rfl).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single 0 (1 : ℝ)))).continuousOn.add
      (((hG 1).fderiv_of_isOpen hO (m := 0) le_rfl).clm_apply
        (contDiffOn_const (c := EuclideanSpace.single 1 (1 : ℝ)))).continuousOn
  have hc1 := hc_div hF1_cd
  have hc2 := (continuousOn_const (c := Complex.I * (β : ℂ))).mul (hc_div hF2_cd)
  have hdot_c : ContinuousOn (fun x ↦ realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x))
      (crossSectionDisk R) := by
    rw [show (fun x ↦ realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x)) = fun x ↦
      (torsionDrift2D aH bH x 0 : ℂ) * cgrad U2D x 0 +
        (torsionDrift2D aH bH x 1 : ℂ) * cgrad U2D x 1 from
        funext fun _ ↦ by simp [realDotCVec_def, Fin.sum_univ_two]]
    exact ((hr1 0).continuousOn.mul (contDiffOn_cgrad_coord hO hU 0).continuousOn).add
      ((hr1 1).continuousOn.mul (contDiffOn_cgrad_coord hO hU 1).continuousOn)
  have hc3 := ((continuousOn_const (c := Complex.I * (β : ℂ))).mul hJ1.continuousOn).mul hdot_c
  have hc4 : ContinuousOn (fun x ↦
      ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x) (crossSectionDisk R) :=
    (Complex.continuous_ofReal.comp_continuousOn (((Complex.continuous_re.comp_continuousOn
      hJ1.continuousOn).mul (continuousOn_const (c := k ^ 2))).mul (hn.pow 2))).mul hU.continuousOn
  have hc5 := (((continuousOn_const (c := (β : ℂ) ^ 2)).mul hJinv0).mul hU.continuousOn).neg
  exact ⟨hF1_cd, hF2_cd, hc1, hc2, hc3, hc4, hc5,
    ((((hc1.add hc2).add hc3).add hc4).add hc5).congr fun _ _ ↦ by
      simp only [strong2DResidual, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; push_cast; ring⟩

private lemma integrableOn_mul_conj_testFun2D {R : ℝ} {g : Vec2 → ℂ}
    (hg : LocallyIntegrableOn g (crossSectionDisk R) volume) (V : 𝓓(crossSectionDisk R, ℂ)) :
    IntegrableOn (fun x ↦ g x * starRingEnd ℂ (V x)) (crossSectionDisk R : Set Vec2) volume :=
  ((TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap V).integrable_bilin
    (ContinuousLinearMap.mul ℝ ℂ).flip hg).integrableOn

private lemma setIntegral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ : α → ℂ} (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) : ∫ x in s, (f₁ x + f₂ x + f₃ x) ∂μ =
      (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) + ∫ x in s, f₃ x ∂μ :=
  (integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂))

private lemma setIntegral_add5 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℂ} (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) (h₄ : IntegrableOn f₄ s μ) (h₅ : IntegrableOn f₅ s μ) :
    ∫ x in s, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ∂μ = (∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) +
      (∫ x in s, f₃ x ∂μ) + (∫ x in s, f₄ x ∂μ) + ∫ x in s, f₅ x ∂μ :=
  (integral_add (((h₁.add h₂).add h₃).add h₄) h₅).trans (congrArg (· + _)
    ((integral_add ((h₁.add h₂).add h₃) h₄).trans (congrArg (· + _) (setIntegral_add3 h₁ h₂ h₃))))

private lemma integral_strong2DResidual_mul_conj_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn : ContinuousOn n2D (crossSectionDisk R)) (β : ℝ) {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hval : TauCeti.W12Complex.value Uhat =ᵐ[volume.restrict (crossSectionDisk R)] U2D)
    (V : 𝓓(crossSectionDisk R, ℂ)) :
    (∫ x in crossSectionDiskSet R, strong2DResidual aH bH k n2D β U2D x * starRingEnd ℂ (V x)) =
      -(sesqA2D aH bH R k n2D Uhat (w12OfTestFunction V) +
        (β : ℂ) * sesqB2D aH bH R Uhat (w12OfTestFunction V) +
        (β : ℂ) ^ 2 * sesqC2D aH bH R Uhat (w12OfTestFunction V)) := by
  have hO := (crossSectionDisk R).isOpen
  obtain ⟨hF1_cd, hF2_cd, hc1, hc2, hc3, hc4, hc5, -⟩ := strong2D_regularity ha hR hRκ k hn β hU
  have hgradU_ae := w12ComplexGrad_ae_eq_cgrad_of_value_ae (hU.of_le (by norm_num)) hval
  have hvalV_ae := value_w12OfTestFunction_ae V
  have hgradV_ae := w12ComplexGrad_w12OfTestFunction_ae V
  let f1 : Vec2 → ℂ := fun x ↦ cdiv (fun y ↦ (jacobianFactor2D aH bH y : ℂ) •
    realMatMulCVec (reducedMetricMatrix2D aH bH y) (cgrad U2D y)) x
  let f2 : Vec2 → ℂ := fun x ↦ Complex.I * (β : ℂ) * cdiv (fun y ↦
    ((jacobianFactor2D aH bH y : ℂ) * U2D y) • realVecToCVec (torsionDrift2D aH bH y)) x
  let f3 : Vec2 → ℂ := fun x ↦ Complex.I * (β : ℂ) * (jacobianFactor2D aH bH x : ℂ) *
    realDotCVec (torsionDrift2D aH bH x) (cgrad U2D x)
  let f4 : Vec2 → ℂ := fun x ↦ ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * U2D x
  let f5 : Vec2 → ℂ := fun x ↦ -((β : ℂ) ^ 2 * ((jacobianFactor2D aH bH x)⁻¹ : ℂ) * U2D x)
  have ht1 : (∫ x in (crossSectionDisk R : Set Vec2), f1 x * starRingEnd ℂ (V x)) =
      -l2Inner (crossSectionDisk R : Set Vec2) (fun x ↦ (jacobianFactor2D aH bH x : ℂ) •
        realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x))
        (w12ComplexGrad (w12OfTestFunction V)) := by
    dsimp only [f1]; rw [integral_cdiv_mul_conj_eq_neg_l2Inner (Ω := crossSectionDisk R) hF1_cd V]
    exact congrArg (- ·)
      (l2Inner_congr_ae (hgradU_ae.mono fun _ hx ↦ by dsimp only; rw [hx]) hgradV_ae.symm)
  have ht2 : (∫ x in (crossSectionDisk R : Set Vec2), f2 x * starRingEnd ℂ (V x)) =
      -(Complex.I * (β : ℂ) * l2Inner (crossSectionDisk R : Set Vec2)
        (fun x ↦ (jacobianFactor2D aH bH x : ℂ) * TauCeti.W12Complex.value Uhat x)
        (fun x ↦ realDotCVec (torsionDrift2D aH bH x)
          (w12ComplexGrad (w12OfTestFunction V) x))) := by
    dsimp only [f2]
    have hc : (∫ x in (crossSectionDisk R : Set Vec2), Complex.I * (β : ℂ) * cdiv (fun y ↦
          ((jacobianFactor2D aH bH y : ℂ) * U2D y) • realVecToCVec (torsionDrift2D aH bH y)) x *
          starRingEnd ℂ (V x)) = (Complex.I * (β : ℂ)) * ∫ x in (crossSectionDisk R : Set Vec2),
          cdiv (fun y ↦ ((jacobianFactor2D aH bH y : ℂ) * U2D y) •
            realVecToCVec (torsionDrift2D aH bH y)) x * starRingEnd ℂ (V x) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hO.measurableSet fun _ _ ↦ by ring
    rw [hc, integral_cdiv_mul_conj_eq_neg_l2Inner (Ω := crossSectionDisk R) hF2_cd V, mul_neg]
    refine congrArg (fun z ↦ -(Complex.I * (β : ℂ) * z)) ?_
    rw [l2Inner_cvec_eq, l2Inner_scalar_eq]; refine integral_congr_ae ?_
    filter_upwards [hval, hgradV_ae] with x hvx hgvx; rw [hvx, hgvx]
    simp only [PiLp.smul_apply, realVecToCVec_apply, smul_eq_mul, realDotCVec_def,
      Fin.sum_univ_two, map_add, map_mul, Complex.conj_ofReal]; ring
  have ht3 : (∫ x in (crossSectionDisk R : Set Vec2), f3 x * starRingEnd ℂ (V x)) =
      Complex.I * (β : ℂ) * l2Inner (crossSectionDisk R : Set Vec2)
        (fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
          realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x))
        (TauCeti.W12Complex.value (w12OfTestFunction V)) := by
    dsimp only [f3]; rw [l2Inner_scalar_eq, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hgradU_ae, hvalV_ae] with x hgx hVx; rw [hgx, hVx]; ring
  have ht4 : (∫ x in (crossSectionDisk R : Set Vec2), f4 x * starRingEnd ℂ (V x)) =
      l2Inner (crossSectionDisk R : Set Vec2) (fun x ↦
        ((jacobianFactor2D aH bH x * k ^ 2 * n2D x ^ 2 : ℝ) : ℂ) * TauCeti.W12Complex.value Uhat x)
        (TauCeti.W12Complex.value (w12OfTestFunction V)) := by
    dsimp only [f4]; rw [l2Inner_scalar_eq]; refine integral_congr_ae ?_
    filter_upwards [hval, hvalV_ae] with x hvx hVx; rw [hvx, hVx]
  have ht5 : (∫ x in (crossSectionDisk R : Set Vec2), f5 x * starRingEnd ℂ (V x)) =
      -(β : ℂ) ^ 2 * sesqC2D aH bH R Uhat (w12OfTestFunction V) := by
    dsimp only [f5]; rw [sesqC2D_def, ← coe_crossSectionDisk R, l2Inner_scalar_eq]
    simp_rw [neg_mul]; rw [integral_neg, ← integral_const_mul]
    refine congrArg (- ·) (integral_congr_ae ?_)
    filter_upwards [hval, hvalV_ae] with x hvx hVx; rw [hvx, hVx]; ring
  have hi := fun {g : Vec2 → ℂ} (hc : ContinuousOn g (crossSectionDisk R)) ↦
    integrableOn_mul_conj_testFun2D (hc.locallyIntegrableOn hO.measurableSet) V
  rw [← coe_crossSectionDisk R, show (∫ x in (crossSectionDisk R : Set Vec2),
        strong2DResidual aH bH k n2D β U2D x * starRingEnd ℂ (V x)) =
      ∫ x in (crossSectionDisk R : Set Vec2), (f1 x + f2 x + f3 x + f4 x + f5 x) *
        starRingEnd ℂ (V x) from rfl]
  simp_rw [add_mul]
  rw [setIntegral_add5 (hi hc1) (hi hc2) (hi hc3) (hi hc4) (hi hc5),
    ht1, ht2, ht3, ht4, ht5, sesqA2D_def, sesqB2D_def, ← coe_crossSectionDisk R]; ring

/-- Existence of a zero-trace Sobolev representative in $H_0^1(\hat D)$ for any classical mode
$U_{2\mathrm{D}} \in C^2(\hat D) \cap C^0(\overline{\hat D})$ with
$D U_{2\mathrm{D}} \in L^2(\hat D)$ that vanishes on $\partial \hat D$. -/
theorem exists_w12Zero_of_contDiffOn_zero_frontier_2D {R : ℝ} {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    ∃ Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R),
      TauCeti.W12Complex.value Uhat =ᵐ[volume.restrict (crossSectionDisk R)] U2D := by
  have hbdd' : Bornology.IsBounded (crossSectionDisk R : Set Vec2) :=
    coe_crossSectionDisk R ▸ isBounded_crossSectionDiskSet R
  exact (MeasureTheory.memW12ZeroLoc_iff_exists_w12Zero_of_isBounded hbdd').mp
    (MeasureTheory.memW12ZeroLoc_of_contDiffOn_zero_frontier (hU.of_le (by norm_num))
      (by rwa [coe_crossSectionDisk]) (by rwa [coe_crossSectionDisk])
      fun W hW _ ↦ hgrad.mono_measure (Measure.restrict_mono hW le_rfl))

/-- Canonical $H_0^1(\hat D)$ Sobolev representative associated to a classical mode
$U_{2\mathrm{D}} \in C^2(\hat D) \cap C^0(\overline{\hat D})$ with
$D U_{2\mathrm{D}} \in L^2(\hat D)$ vanishing on $\partial \hat D$. -/
noncomputable def classicalMode2D {R : ℝ} {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    TauCeti.W12Complex volume (crossSectionDisk R) :=
  (exists_w12Zero_of_contDiffOn_zero_frontier_2D hU hU_cl hgrad hU_front).choose

theorem classicalMode2D_def {R : ℝ} {U2D : Vec2 → ℂ} (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    classicalMode2D hU hU_cl hgrad hU_front =
      (exists_w12Zero_of_contDiffOn_zero_frontier_2D hU hU_cl hgrad hU_front).choose := by rfl

/-- `classicalMode2D` belongs to the homogeneous Dirichlet subspace $H_0^1(\hat D)$. -/
theorem classicalMode2D_mem_w12ZeroSubmodule {R : ℝ} {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    classicalMode2D hU hU_cl hgrad hU_front ∈
      TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) :=
  (exists_w12Zero_of_contDiffOn_zero_frontier_2D hU hU_cl hgrad hU_front).choose_spec.1

/-- `W12Complex.value` of `classicalMode2D` agrees a.e. on $\hat D$ with $U_{2\mathrm{D}}$. -/
theorem value_classicalMode2D_ae {R : ℝ} {U2D : Vec2 → ℂ}
    (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    TauCeti.W12Complex.value (classicalMode2D hU hU_cl hgrad hU_front)
      =ᵐ[volume.restrict (crossSectionDisk R)] U2D :=
  (exists_w12Zero_of_contDiffOn_zero_frontier_2D hU hU_cl hgrad hU_front).choose_spec.2

/-- Strong-weak equivalence for the 2D cross-section eigenproblem for any Sobolev element
$\hat U \in H^1(\hat D)$ representing a classical mode $U_{2\mathrm{D}}$ almost everywhere on
$\hat D$ and vanishing on $\partial \hat D$. -/
theorem solves2DStrongEigenproblem_iff_weak_of_value_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn : ContinuousOn n2D (closure (crossSectionDiskSet R))) (β : ℝ)
    {U2D : Vec2 → ℂ} (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0)
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hval : TauCeti.W12Complex.value Uhat =ᵐ[volume.restrict (crossSectionDisk R)] U2D) :
    Solves2DStrongEigenproblem aH bH R k n2D β U2D ↔
      Solves2DWeakEigenproblem aH bH R k n2D β Uhat := by
  have hO := (crossSectionDisk R).isOpen
  have hn_open : ContinuousOn n2D (crossSectionDisk R) :=
    coe_crossSectionDisk R ▸ hn.mono subset_closure
  have hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R)) := by
    rw [coe_crossSectionDisk]
    exact hn.memLp_restrict_of_subset_isCompact (isBounded_crossSectionDiskSet R).isCompact_closure
      (isOpen_crossSectionDiskSet R).measurableSet subset_closure ∞
  obtain ⟨U₀, hU₀_mem, hU₀_val⟩ :=
    exists_w12Zero_of_contDiffOn_zero_frontier_2D hU hU_cl hgrad hU_front
  have hUhat_mem : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) :=
    TauCeti.W12Complex.ext_value (Lp.ext (hval.trans hU₀_val.symm)) ▸ hU₀_mem
  rw [solves2DStrongEigenproblem_iff, solves2DWeakEigenproblem_iff]; constructor
  · intro hstrong; refine ⟨hUhat_mem, fun Vhat hVhat ↦
      sesqQuadratic2D_eq_zero_of_forall_testFunction ha hR hRκ k hn_bdd β (fun V ↦ ?_) hVhat⟩
    have hid := integral_strong2DResidual_mul_conj_eq ha hR hRκ k hn_open β hU hval V
    have hzero : (∫ x in crossSectionDiskSet R,
        strong2DResidual aH bH k n2D β U2D x * starRingEnd ℂ (V x)) = 0 :=
      (setIntegral_congr_fun (isOpen_crossSectionDiskSet R).measurableSet (g := fun _ ↦ (0 : ℂ))
        fun x hx ↦ by
          dsimp only [strong2DResidual]
          rw [sub_eq_zero.mpr (hstrong.1 x hx), zero_mul]).trans (by simp)
    exact neg_eq_zero.mp (hid.symm.trans hzero)
  · intro hweak; refine ⟨?_, hU_front⟩; let L : Vec2 → ℂ := strong2DResidual aH bH k n2D β U2D
    have hL_cont : ContinuousOn L (crossSectionDisk R) :=
      (strong2D_regularity ha hR hRκ k hn_open β hU).2.2.2.2.2.2.2
    have hae_zero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hO
      (hL_cont.locallyIntegrableOn hO.measurableSet) fun g hg hgc hgs ↦ by
        let φ : 𝓓(crossSectionDisk R, ℝ) := ⟨g, hg, hgc, hgs⟩
        let V : 𝓓(crossSectionDisk R, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ
        have hset : ∫ x in (crossSectionDisk R : Set Vec2), g x • L x = ∫ x, g x • L x :=
          TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := L) φ
        rw [← hset, coe_crossSectionDisk, setIntegral_congr_fun
          (isOpen_crossSectionDiskSet R).measurableSet (g := fun x ↦ L x * starRingEnd ℂ (V x))
          fun x _ ↦ by
            change g x • L x = L x * starRingEnd ℂ (g x : ℂ)
            rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]]
        simpa [L, hweak.2 (w12OfTestFunction V) (w12OfTestFunction_mem_w12ZeroSubmodule V)] using
          integral_strong2DResidual_mul_conj_eq ha hR hRκ k hn_open β hU hval V
    have hae := (ae_restrict_iff' hO.measurableSet).mpr hae_zero
    exact fun x hx ↦ sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hae hO hL_cont continuousOn_const
      (by rwa [coe_crossSectionDisk]))

/-- Strong-weak equivalence for the 2D cross-section eigenproblem via `classicalMode2D`. -/
theorem solves2DStrongEigenproblem_iff_weak {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {n2D : Vec2 → ℝ}
    (hn : ContinuousOn n2D (closure (crossSectionDiskSet R))) (β : ℝ)
    {U2D : Vec2 → ℂ} (hU : ContDiffOn ℝ 2 U2D (crossSectionDisk R))
    (hU_cl : ContinuousOn U2D (closure (crossSectionDiskSet R)))
    (hgrad : MemLp (fderiv ℝ U2D) 2 (volume.restrict (crossSectionDisk R)))
    (hU_front : ∀ x ∈ frontier (crossSectionDiskSet R), U2D x = 0) :
    Solves2DStrongEigenproblem aH bH R k n2D β U2D ↔
      Solves2DWeakEigenproblem aH bH R k n2D β (classicalMode2D hU hU_cl hgrad hU_front) :=
  solves2DStrongEigenproblem_iff_weak_of_value_ae ha hR hRκ k hn β hU hU_cl hgrad hU_front
    (value_classicalMode2D_ae hU hU_cl hgrad hU_front)

/-! ### 3. Cylindrical Mode Lift, Longitudinal Integration, and Dimension Reduction -/

private noncomputable def cylSplitEquiv : Vec3 ≃ₗᵢ[ℝ] WithLp 2 (Vec2 × ℝ) where
  toFun q := WithLp.toLp 2 (crossSectionProj q, q 2)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext
    (by ext i; fin_cases i <;> simp [crossSectionProj_def, vec2_def]) (by simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext
    (by ext i; fin_cases i <;> simp [crossSectionProj_def, vec2_def]) (by simp)
  invFun p := crossSectionEmbed (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_vec2_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private def cylProdOpens (R : ℝ) : Opens (WithLp 2 (Vec2 × ℝ)) :=
  ⟨WithLp.ofLp ⁻¹' ((crossSectionDisk R : Set Vec2) ×ˢ Set.univ),
    ((crossSectionDisk R).isOpen.prod isOpen_univ).preimage (WithLp.prod_continuous_ofLp 2 Vec2 ℝ)⟩

private lemma straightCylinder_eq_preimage_cylSplitEquiv (R : ℝ) :
    (straightCylinder R : Set Vec3) = cylSplitEquiv ⁻¹' (cylProdOpens R : Set _) := by
  ext q; simp [cylProdOpens, coe_straightCylinder, coe_crossSectionDisk, cylSplitEquiv]

/-- Lifting $\hat U \in H_0^1(\hat D)$ constantly along $\hat z$ yields an element of
$H^1_{0,\mathrm{loc}}(\hat\Omega)$ on the infinite straight cylinder. -/
theorem memW12ZeroLoc_lift2DToCylinder {R : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    MeasureTheory.MemW12ZeroLoc volume (straightCylinder R) (lift2DToCylinder Uhat) := by
  rw [lift2DToCylinder_def]
  exact (MeasureTheory.memW12ZeroLoc_prod_univ_of_mem_w12ZeroSubmodule (E₂ := ℝ)
    hUhat).1.comp_linearIsometryEquiv cylSplitEquiv (straightCylinder_eq_preimage_cylSplitEquiv R)

/-- Almost everywhere on $\hat\Omega$, the 3D complex weak gradient of `lift2DToCylinder Uhat`
consists of `w12ComplexGrad Uhat` in the transverse slots and $0$ in the $\hat z$-slot. -/
theorem cweakGrad_lift2DToCylinder_ae {R : ℝ}
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    cweakGrad (straightCylinder R) (lift2DToCylinder Uhat)
      =ᵐ[volume.restrict (straightCylinder R)]
      fun q ↦ WithLp.toLp 2 ![w12ComplexGrad Uhat (crossSectionProj q) 0,
        w12ComplexGrad Uhat (crossSectionProj q) 1, 0] := by
  have hprod := MeasureTheory.memW12ZeroLoc_prod_univ_of_mem_w12ZeroSubmodule (E₂ := ℝ) hUhat
  have hwRe := hprod.1.hasWeakFDerivOn_weakGradRe.congr_ae_deriv
    (hprod.2.1.mono fun _ h ↦ congrArg (innerSL ℝ) h)
  have hwIm := hprod.1.hasWeakFDerivOn_weakGradIm.congr_ae_deriv
    (hprod.2.2.mono fun _ h ↦ congrArg (innerSL ℝ) h)
  rw [lift2DToCylinder_def]
  filter_upwards [MeasureTheory.weakGrad_comp_linearIsometryEquiv_ae cylSplitEquiv
      (straightCylinder_eq_preimage_cylSplitEquiv R) hwRe,
    MeasureTheory.weakGrad_comp_linearIsometryEquiv_ae cylSplitEquiv
      (straightCylinder_eq_preimage_cylSplitEquiv R) hwIm] with q hqRe hqIm
  have hr : MeasureTheory.weakGrad volume (straightCylinder R)
      (fun y ↦ (TauCeti.W12Complex.value Uhat (crossSectionProj y)).re) q =
      crossSectionEmbed (TauCeti.W12Complex.gradRe Uhat (crossSectionProj q)) 0 := hqRe
  have hi : MeasureTheory.weakGrad volume (straightCylinder R)
      (fun y ↦ (TauCeti.W12Complex.value Uhat (crossSectionProj y)).im) q =
      crossSectionEmbed (TauCeti.W12Complex.gradIm Uhat (crossSectionProj q)) 0 := hqIm
  ext i; fin_cases i <;> simp [cweakGrad_apply, hr, hi, w12ComplexGrad_apply]

private noncomputable def embedCLM : (Vec2 × ℝ) →L[ℝ] Vec3 :=
  cylSplitEquiv.symm.toLinearIsometry.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ Vec2 ℝ).symm.toContinuousLinearMap

private noncomputable def projCLM : Vec3 →L[ℝ] Vec2 :=
  (WithLp.fstL 2 ℝ Vec2 ℝ).comp cylSplitEquiv.toLinearIsometry.toContinuousLinearMap

private lemma embedCLM_apply (p : Vec2 × ℝ) : embedCLM p = crossSectionEmbed p.1 p.2 := rfl

/-- Longitudinal slice integral
$\hat V(\hat x, \hat y) = \int_{\mathbb{R}} W(\hat x, \hat y, z)\,dz$ of a 3D cylindrical test
function $W \in \mathcal{D}(\hat\Omega; \mathbb{C})$. -/
noncomputable def sliceIntegralTestFun {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) (x : Vec2) : ℂ :=
  ∫ z : ℝ, W (crossSectionEmbed x z)

theorem sliceIntegralTestFun_def {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    sliceIntegralTestFun W = fun x ↦ ∫ z : ℝ, W (crossSectionEmbed x z) := by rfl

@[simp] theorem sliceIntegralTestFun_apply {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) (x : Vec2) :
    sliceIntegralTestFun W x = ∫ z : ℝ, W (crossSectionEmbed x z) := by rfl

private lemma exists_z_bound_testFun {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x : Vec2) {z : ℝ}, M ≤ |z| →
      W (crossSectionEmbed x z) = 0 ∧ ∀ i : Fin 3, cgrad W (crossSectionEmbed x z) i = 0 := by
  obtain ⟨M₀, hM₀⟩ := W.hasCompactSupport.isBounded.subset_ball (0 : Vec3)
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun x {z} hz ↦ ?_⟩
  have hnot : crossSectionEmbed x z ∉ tsupport (W : Vec3 → ℂ) := fun hmem ↦ by
    have hlt := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hM₀ hmem) (le_max_left M₀ 1)
    have hle : |z| ≤ ‖crossSectionEmbed x z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (crossSectionEmbed x z) 2
    linarith
  refine ⟨image_eq_zero_of_notMem_tsupport hnot, fun i ↦ ?_⟩
  rw [cgrad_apply (W.contDiff.differentiable (by simp) _) i,
    (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; simp

private lemma integrable_const_one_Icc_comap (M : ℝ) :
    Integrable (fun _ : Set.Icc (-M) M ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (continuousOn_const.integrableOn_compact isCompact_Icc)

private lemma sliceIntegralTestFun_eq_subtype {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) {M : ℝ}
    (hzero : ∀ (x : Vec2) {z : ℝ}, M ≤ |z| → W (crossSectionEmbed x z) = 0) (x : Vec2) :
    sliceIntegralTestFun W x =
      ∫ y : Set.Icc (-M) M, (1 : ℝ) • (⇑W ∘ ⇑embedCLM) (x, y.1) ∂(volume.comap Subtype.val) := by
  simp_rw [one_smul, Function.comp_apply, embedCLM_apply]
  rw [integral_subtype_comap measurableSet_Icc (fun z ↦ W (crossSectionEmbed x z)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      hzero x (le_of_lt (not_le.mp fun hle ↦ hz (abs_le.mp hle))), sliceIntegralTestFun_apply]

private lemma tsupport_sliceIntegralTestFun_subset {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    tsupport (sliceIntegralTestFun W) ⊆ projCLM '' tsupport (W : Vec3 → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) (W.hasCompactSupport.image projCLM.continuous).isClosed
  by_contra hxK; exact hx (by
    simp [sliceIntegralTestFun_apply, fun z ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hxK ⟨crossSectionEmbed x z, hm, crossSectionProj_embed x z⟩])

/-- Longitudinal slice integration packages `sliceIntegralTestFun W` as a 2D test function in
$\mathcal{D}(\hat D; \mathbb{C})$. -/
noncomputable def sliceIntegral2D {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    𝓓(crossSectionDisk R, ℂ) :=
  ⟨sliceIntegralTestFun W, by
    obtain ⟨M, -, hM⟩ := exists_z_bound_testFun W
    have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const_one_Icc_comap M)
      continuous_subtype_val isOpen_univ
      ((W.contDiff.comp embedCLM.contDiff).contDiffOn (s := Set.univ)) (U := Set.univ)
      fun _ _ _ ↦ trivial
    refine contDiffOn_univ.mp (hcd.congr fun x _ ↦ ?_)
    exact sliceIntegralTestFun_eq_subtype W (fun x' {z} hz ↦ (hM x' hz).1) x,
  (W.hasCompactSupport.image projCLM.continuous).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_sliceIntegralTestFun_subset W),
  (tsupport_sliceIntegralTestFun_subset W).trans fun _ ⟨q, hq, hproj⟩ ↦ by
    rw [← hproj, coe_crossSectionDisk]
    exact mem_straightCylinderSet_iff_crossSectionProj.mp
      (coe_straightCylinder R ▸ W.tsupport_subset hq)⟩

@[simp] theorem sliceIntegral2D_apply {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) (x : Vec2) :
    sliceIntegral2D W x = ∫ z : ℝ, W (crossSectionEmbed x z) := by rfl

/-- Sobolev representative in $H_0^1(\hat D)$ associated to `sliceIntegral2D W`. -/
noncomputable def sliceIntegralW12 {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    TauCeti.W12Complex volume (crossSectionDisk R) := w12OfTestFunction (sliceIntegral2D W)

theorem sliceIntegralW12_def {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    sliceIntegralW12 W = w12OfTestFunction (sliceIntegral2D W) := by rfl

/-- `sliceIntegralW12 W` belongs to `TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)`. -/
theorem sliceIntegralW12_mem_w12ZeroSubmodule {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) :
    sliceIntegralW12 W ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) :=
  w12OfTestFunction_mem_w12ZeroSubmodule (sliceIntegral2D W)

/-- Differentiation under the longitudinal integral for transverse coordinates $i \in \{0, 1\}$. -/
theorem cgrad_sliceIntegral2D_apply {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) (x : Vec2) (i : Fin 2) :
    cgrad (sliceIntegral2D W) x i = ∫ z : ℝ, cgrad W (crossSectionEmbed x z) (Fin.castSucc i) := by
  obtain ⟨M, -, hM⟩ := exists_z_bound_testFun W
  have hg := integrable_const_one_Icc_comap M
  have hF1 : ContDiffOn ℝ 1 (⇑W ∘ ⇑embedCLM) Set.univ :=
    ((W.contDiff.comp embedCLM.contDiff).of_le (by simp)).contDiffOn
  have hdf := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg continuous_subtype_val
    isOpen_univ hF1 (x₀ := x) fun _ ↦ trivial).congr_of_eventuallyEq (.of_forall fun x' ↦
      sliceIntegralTestFun_eq_subtype W (fun x'' {z} hz ↦ (hM x'' hz).1) x')
  have hfn : (sliceIntegral2D W : Vec2 → ℂ) = sliceIntegralTestFun W := by ext x'; rfl
  rw [← hfn] at hdf
  have hcomm := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm
    (TauCeti.integrable_smul_of_continuousOn hg continuous_subtype_val
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF1) isOpen_univ).continuousOn
      (x := x) fun _ ↦ trivial)
  have hpt : ∀ z : ℝ, fderiv ℝ (fun x' : Vec2 ↦ (⇑W ∘ ⇑embedCLM) (x', z)) x
      (EuclideanSpace.single i 1) = cgrad W (crossSectionEmbed x z) (Fin.castSucc i) := fun z ↦ by
    have hl : HasFDerivAt (fun x' : Vec2 ↦ crossSectionEmbed x' z)
        (embedCLM.comp (ContinuousLinearMap.inl ℝ Vec2 ℝ)) x :=
      embedCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x))
    have hc := (W.contDiff.differentiable (by simp) (crossSectionEmbed x z)).hasFDerivAt.comp x hl
    change fderiv ℝ ((W : Vec3 → ℂ) ∘ fun x' : Vec2 ↦ crossSectionEmbed x' z) x _ = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, cgrad_apply
      (W.contDiff.differentiable (by simp) _) (Fin.castSucc i)]
    refine congrArg (fderiv ℝ (W : Vec3 → ℂ) (crossSectionEmbed x z)) ?_
    ext k; fin_cases i <;> fin_cases k <;> simp [embedCLM_apply]
  rw [cgrad_apply ((sliceIntegral2D W).contDiff.differentiable (by simp) x) i]
  change (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ)))
    (fderiv ℝ (sliceIntegral2D W : Vec2 → ℂ) x) = _
  rw [hdf.fderiv, ← hcomm]; simp_rw [one_smul, ContinuousLinearMap.apply_apply]
  rw [show (fun y : Set.Icc (-M) M ↦ (fderiv ℝ (fun x' ↦ (⇑W ∘ ⇑embedCLM) (x', y.1)) x)
        (EuclideanSpace.single i 1)) =
      fun y : Set.Icc (-M) M ↦ cgrad W (crossSectionEmbed x y.1) (Fin.castSucc i) from
    funext fun y ↦ hpt y.1, integral_subtype_comap measurableSet_Icc
      (fun z ↦ cgrad W (crossSectionEmbed x z) (Fin.castSucc i)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      (hM x (le_of_lt (not_le.mp fun hle ↦ hz (abs_le.mp hle)))).2 (Fin.castSucc i)]

/-- By the fundamental theorem of calculus and compact support of $W$, the longitudinal integral of
$\partial_{\hat z} W$ vanishes identically on $\mathbb{R}^2$. -/
theorem integral_cgrad_two_eq_zero {R : ℝ} (W : 𝓓(straightCylinder R, ℂ)) (x : Vec2) :
    ∫ z : ℝ, cgrad W (crossSectionEmbed x z) 2 = 0 := by
  obtain ⟨M, hM_pos, hM⟩ := exists_z_bound_testFun W
  have hl : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ crossSectionEmbed x s) (EuclideanSpace.single 2 1) z :=
    fun z ↦ (embedCLM.hasFDerivAt.comp_hasDerivAt z
      (((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)).hasDerivAt)).congr_deriv
      (by ext k; fin_cases k <;> simp [embedCLM_apply])
  have hc0 : ∀ z ∉ Set.Ioc (-M) M, cgrad W (crossSectionEmbed x z) 2 = 0 := fun z hz ↦
    (hM x (le_abs.mpr ((not_and_or.mp hz).elim (fun h ↦ .inr (by linarith))
      fun h ↦ .inl (by linarith)))).2 2
  have hint : IntervalIntegrable (fun z ↦ cgrad W (crossSectionEmbed x z) 2) volume (-M) M :=
    ((contDiffOn_univ.mp (contDiffOn_cgrad_coord isOpen_univ
      (W.contDiff.contDiffOn.of_le (by simp)) 2)).continuous.comp
      (embedCLM.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-M) M
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hc0,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ by
      have hd := W.contDiff.differentiable (by simp) (crossSectionEmbed x z)
      exact (hd.hasFDerivAt.comp_hasDerivAt z (hl z)).congr_deriv (cgrad_apply hd 2).symm) hint]
  simp only [Function.comp_apply]
  rw [(hM x (by simp [abs_of_pos hM_pos])).1, (hM x (by simp [abs_of_pos hM_pos])).1, sub_zero]

/-- Every 2D test function $\psi \in \mathcal{D}(\hat D; \mathbb{C})$ arises as `sliceIntegral2D W`
by tensoring $\psi$ with a normalized 1D bump function along $\hat z$. -/
theorem sliceIntegral2D_surjective {R : ℝ} : Function.Surjective (sliceIntegral2D (R := R)) :=
  fun ψ ↦ by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let fn : Vec3 → ℂ := fun q ↦ b.normed volume (q 2) • ψ (crossSectionProj q)
    let K : Set Vec3 := embedCLM '' (tsupport (ψ : Vec2 → ℂ) ×ˢ Metric.closedBall (0 : ℝ) 2)
    have hK : IsCompact K :=
      (ψ.hasCompactSupport.prod (isCompact_closedBall (0 : ℝ) 2)).image embedCLM.continuous
    have hsupp : Function.support fn ⊆ K := fun q hq ↦ by
      have h1 : q 2 ∈ Function.support (b.normed volume) := fun h0 ↦ hq (by simp [fn, h0])
      rw [b.support_normed_eq] at h1
      refine ⟨(crossSectionProj q, q 2),
        ⟨subset_tsupport _ fun h0 ↦ hq (by simp [fn, h0]), Metric.ball_subset_closedBall h1⟩, ?_⟩
      rw [embedCLM_apply]; ext i; fin_cases i <;> simp
    have hts : tsupport fn ⊆ K := closure_minimal hsupp hK.isClosed
    have hK_sub : K ⊆ (straightCylinder R : Set Vec3) := by
      rintro _ ⟨⟨x, z⟩, ⟨hx, -⟩, rfl⟩; rw [embedCLM_apply, coe_straightCylinder]
      exact crossSectionEmbed_mem_straightCylinderSet_iff.mpr
        (coe_crossSectionDisk R ▸ ψ.tsupport_subset hx)
    let W : 𝓓(straightCylinder R, ℂ) := ⟨fn, (b.contDiff_normed.comp
        (contDiff_euclidean.mp contDiff_id 2)).smul (ψ.contDiff.comp projCLM.contDiff),
      hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hK_sub⟩
    refine ⟨W, ?_⟩; ext x; rw [sliceIntegral2D_apply]
    simp_rw [show ∀ z, W (crossSectionEmbed x z) = b.normed volume z • ψ x from fun z ↦ by
      change fn (crossSectionEmbed x z) = _; simp [fn]]
    exact b.integral_normed_smul volume (ψ x)

private lemma setIntegral_straightCylinder_lift_mul_conj_testFun {R : ℝ} {f : Vec2 → ℂ}
    (hf : MemLp f 2 (volume.restrict (crossSectionDisk R))) (Φ : 𝓓(straightCylinder R, ℂ)) :
    IntegrableOn (fun q ↦ f (crossSectionProj q) * starRingEnd ℂ (Φ q))
      (straightCylinderSet R) volume ∧
    (∫ q in straightCylinderSet R, f (crossSectionProj q) * starRingEnd ℂ (Φ q)) =
      ∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (sliceIntegralTestFun Φ x) := by
  let e : (Vec2 × ℝ) ≃ₜ Vec3 :=
    (WithLp.homeomorphProd 2 Vec2 ℝ).symm.trans cylSplitEquiv.symm.toHomeomorph
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    cylSplitEquiv.symm.measurePreserving.comp (WithLp.volume_preserving_toLp Vec2 ℝ)
  have hmp_symm : MeasurePreserving e.symm volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp Vec2 ℝ).comp cylSplitEquiv.measurePreserving
  have : IsFiniteMeasure (volume.restrict (crossSectionDisk R : Set Vec2)) :=
    isFiniteMeasure_restrict.mpr
      (by rw [coe_crossSectionDisk]; exact (isBounded_crossSectionDiskSet R).measure_lt_top.ne)
  have hf_int : Integrable f (volume.restrict (crossSectionDiskSet R)) :=
    coe_crossSectionDisk R ▸ hf.integrable one_le_two
  have hf_loc : LocallyIntegrableOn (fun q : Vec3 ↦ f (crossSectionProj q))
      (straightCylinder R) volume := by
    refine locallyIntegrableOn_iff_forall_isCompact_closure.mpr fun V hVc hVsub ↦ ?_
    let K₂ : Set ℝ := (fun q : Vec3 ↦ q 2) '' closure (V : Set Vec3)
    have : IsFiniteMeasure (volume.restrict K₂) :=
      isFiniteMeasure_restrict.mpr (hVc.image (PiLp.continuous_apply 2 _ 2)).measure_lt_top.ne
    let S : Set (Vec2 × ℝ) := crossSectionDiskSet R ×ˢ K₂
    have hp_int : Integrable (fun p : Vec2 × ℝ ↦ f p.1) ((volume.prod volume).restrict S) := by
      rw [← Measure.prod_restrict]
      exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf_int).comp_fst _)
    have hVS : (V : Set Vec3) ⊆ e.symm ⁻¹' S := fun q hq ↦
      ⟨mem_straightCylinderSet_iff_crossSectionProj.mp
        (coe_straightCylinder R ▸ hVsub (subset_closure hq)), ⟨q, subset_closure hq, rfl⟩⟩
    have hpre_int : IntegrableOn (fun q : Vec3 ↦ f (crossSectionProj q)) (e.symm ⁻¹' S) volume :=
      (hmp_symm.restrict_preimage_emb e.symm.measurableEmbedding S).integrable_comp_emb
        e.symm.measurableEmbedding |>.mpr hp_int
    exact (hpre_int.mono_set hVS).locallyIntegrableOn
  have hG_int : IntegrableOn (fun q ↦ f (crossSectionProj q) * starRingEnd ℂ (Φ q))
      (straightCylinderSet R) volume := coe_straightCylinder R ▸
    ((TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap Φ).integrable_bilin
      (ContinuousLinearMap.mul ℝ ℂ).flip hf_loc).integrableOn
  refine ⟨hG_int, ?_⟩
  let G : Vec3 → ℂ := fun q ↦ f (crossSectionProj q) * starRingEnd ℂ (Φ q)
  have hmp_cyl := hmp.restrict_preimage_emb e.measurableEmbedding (straightCylinderSet R)
  have hpre : e ⁻¹' straightCylinderSet R = crossSectionDiskSet R ×ˢ Set.univ := by
    ext ⟨x, z⟩; change crossSectionEmbed x z ∈ straightCylinderSet R ↔ _; simp
  have hG_prod : Integrable (G ∘ e) ((volume.restrict (crossSectionDiskSet R)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, ← hpre]
    exact (hmp_cyl.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  have hprod_int : (∫ p, G (e p) ∂((volume.prod volume).restrict
      (crossSectionDiskSet R ×ˢ Set.univ))) =
      ∫ p, G (e p) ∂((volume.restrict (crossSectionDiskSet R)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
  rw [← hmp_cyl.integral_comp e.measurableEmbedding G, hpre, hprod_int,
    MeasureTheory.integral_prod (fun p ↦ G (e p)) hG_prod]
  refine setIntegral_congr_fun (isOpen_crossSectionDiskSet R).measurableSet fun x _ ↦ ?_
  trans ∫ z : ℝ, f x * starRingEnd ℂ (Φ (crossSectionEmbed x z))
  · refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have he : e (x, z) = crossSectionEmbed x z := rfl
    dsimp only [G]; rw [he, crossSectionProj_embed]
  · rw [integral_const_mul, integral_conj, sliceIntegralTestFun_apply]

private lemma setIntegral_straightCylinder_lift_mul_conj_cgrad {R : ℝ} {f : Vec2 → ℂ}
    (hf : MemLp f 2 (volume.restrict (crossSectionDisk R))) (W : 𝓓(straightCylinder R, ℂ))
    (i : Fin 3) : IntegrableOn (fun q ↦ f (crossSectionProj q) * starRingEnd ℂ (cgrad W q i))
      (straightCylinderSet R) volume ∧
    (∫ q in straightCylinderSet R, f (crossSectionProj q) * starRingEnd ℂ (cgrad W q i)) =
      ∫ x in crossSectionDiskSet R,
        f x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) i) := by
  let Φ : 𝓓(straightCylinder R, ℂ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) W
  have hΦ : ∀ q : Vec3, Φ q = cgrad W q i := fun q ↦ by
    have hd := W.contDiff.differentiable (by simp) q
    change (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) W :
      𝓓(straightCylinder R, ℂ)) q = _
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, hd.lineDeriv_eq_fderiv, cgrad_apply hd i]
  simpa only [sliceIntegralTestFun_apply, hΦ] using
    setIntegral_straightCylinder_lift_mul_conj_testFun hf Φ

private lemma metricMatrix_inv_on_cylinder {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {q : Vec3} (hq : q ∈ straightCylinderSet R) :
    let x := crossSectionProj q; 0 < jacobianFactor2D aH bH x ∧
    (metricMatrix aH bH q)⁻¹ 0 0 = reducedMetricMatrix2D aH bH x 0 0 ∧
    (metricMatrix aH bH q)⁻¹ 0 1 = reducedMetricMatrix2D aH bH x 0 1 ∧
    (metricMatrix aH bH q)⁻¹ 1 0 = reducedMetricMatrix2D aH bH x 1 0 ∧
    (metricMatrix aH bH q)⁻¹ 1 1 = reducedMetricMatrix2D aH bH x 1 1 ∧
    (metricMatrix aH bH q)⁻¹ 2 0 = torsionDrift2D aH bH x 0 ∧
    (metricMatrix aH bH q)⁻¹ 2 1 = torsionDrift2D aH bH x 1 ∧
    metricInvEz aH bH q 0 = torsionDrift2D aH bH x 0 ∧
    metricInvEz aH bH q 1 = torsionDrift2D aH bH x 1 ∧
    metricInvEz aH bH q 2 = (jacobianFactor2D aH bH x)⁻¹ ^ 2 := by
  have hx := mem_straightCylinderSet_iff_crossSectionProj.mp hq
  have hJp := jacobianFactor2D_pos ha hR hRκ hx
  have hJ : 1 - q 0 * helixCurvature aH bH ≠ 0 :=
    ne_of_gt (by simpa [jacobianFactor2D_eq_sub ha hR hRκ hx] using hJp)
  have hb := metricMatrix_inv_block ha hJ
  refine ⟨hJp, hb.1 0 0, hb.1 0 1, hb.1 1 0, hb.1 1 1, (hb.2.1 0).2.1, (hb.2.1 1).2.1,
    (hb.2.1 0).2.2, (hb.2.1 1).2.2, ?_⟩
  rw [metricInvEz_two ha hJ, jacobianFactor_eq_jacobianFactor2D ha]

private lemma setIntegral_mul_conj_sliceIntegralTestFun {R : ℝ} (f : Vec2 → ℂ)
    (W : 𝓓(straightCylinder R, ℂ)) :
    (∫ x in crossSectionDiskSet R, f x * starRingEnd ℂ (sliceIntegralTestFun W x)) =
      ∫ x in crossSectionDiskSet R,
        f x * starRingEnd ℂ (TauCeti.W12Complex.value (sliceIntegralW12 W) x) := by
  rw [← coe_crossSectionDisk R, sliceIntegralW12_def]; refine integral_congr_ae ?_
  filter_upwards [value_w12OfTestFunction_ae (sliceIntegral2D W)] with x hvx
  rw [hvx, sliceIntegral2D_apply, sliceIntegralTestFun_apply]

private lemma add_setIntegral_slice_cgrad_eq {R : ℝ} {u₀ u₁ : Vec2 → ℂ}
    (hu₀ : MemLp u₀ 2 (volume.restrict (crossSectionDisk R)))
    (hu₁ : MemLp u₁ 2 (volume.restrict (crossSectionDisk R))) (W : 𝓓(straightCylinder R, ℂ)) :
    (∫ x in crossSectionDiskSet R,
        u₀ x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 0)) +
      (∫ x in crossSectionDiskSet R,
        u₁ x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 1)) =
    ∫ x in crossSectionDiskSet R, (u₀ x * starRingEnd ℂ (w12ComplexGrad (sliceIntegralW12 W) x 0) +
      u₁ x * starRingEnd ℂ (w12ComplexGrad (sliceIntegralW12 W) x 1)) := by
  have h₀ : ∀ᵐ x ∂volume.restrict (crossSectionDiskSet R),
      u₀ x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 0) =
        u₀ x * starRingEnd ℂ (w12ComplexGrad (sliceIntegralW12 W) x 0) := by
    rw [← coe_crossSectionDisk R, sliceIntegralW12_def]
    filter_upwards [w12ComplexGrad_w12OfTestFunction_ae (sliceIntegral2D W)] with x hx
    rw [hx, cgrad_sliceIntegral2D_apply W x 0]; rfl
  have h₁ : ∀ᵐ x ∂volume.restrict (crossSectionDiskSet R),
      u₁ x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 1) =
        u₁ x * starRingEnd ℂ (w12ComplexGrad (sliceIntegralW12 W) x 1) := by
    rw [← coe_crossSectionDisk R, sliceIntegralW12_def]
    filter_upwards [w12ComplexGrad_w12OfTestFunction_ae (sliceIntegral2D W)] with x hx
    rw [hx, cgrad_sliceIntegral2D_apply W x 1]; rfl
  rw [integral_congr_ae h₀, integral_congr_ae h₁,
    ← integral_add (integrable_mul_conj_of_memLp_two hu₀ (memLp_w12ComplexGrad_coord _ 0))
      (integrable_mul_conj_of_memLp_two hu₁ (memLp_w12ComplexGrad_coord _ 1))]

/-- Fubini reduction of the straightened stiffness-minus-mass sesquilinear form:
$\hat a(\hat U \circ \pi, W) = a_{2\mathrm{D}}(\hat U, \int_{\mathbb{R}} W\,d\hat z)$. -/
theorem straightenedSesqA_lift2D_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {nhat : Vec3 → ℝ}
    (hn_indep : IsZIndependentOnCylinder R nhat)
    (hn_bdd : MemLp (fun x ↦ nhat (crossSectionEmbed x 0)) ∞ (volume.restrict (crossSectionDisk R)))
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R))
    (W : 𝓓(straightCylinder R, ℂ)) : straightenedSesqA aH bH R k nhat (lift2DToCylinder Uhat) W =
      sesqA2D aH bH R k (fun x ↦ nhat (crossSectionEmbed x 0)) Uhat (sliceIntegralW12 W) := by
  let n2D : Vec2 → ℝ := fun x ↦ nhat (crossSectionEmbed x 0)
  have hc := memLp_sesq2D_coeffs ha hR hRκ k hn_bdd Uhat
  have hg_ae := coe_straightCylinder R ▸ cweakGrad_lift2DToCylinder_ae hUhat
  rw [straightenedSesqA_def, sesqA2D_def]; congr 1
  · rw [l2Inner_cvec_eq, l2Inner_cvec_eq]
    let f0 : Vec2 → ℂ := fun x ↦ ((jacobianFactor2D aH bH x : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)) 0
    let f1 : Vec2 → ℂ := fun x ↦ ((jacobianFactor2D aH bH x : ℂ) •
      realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)) 1
    let f2 : Vec2 → ℂ := fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
      realDotCVec (torsionDrift2D aH bH x) (w12ComplexGrad Uhat x)
    obtain ⟨hi0, he0⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad (hc.1 0) W 0
    obtain ⟨hi1, he1⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad (hc.1 1) W 1
    obtain ⟨hi2, he2⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad hc.2.2.2.1 W 2
    have hlhs : (∫ q in straightCylinderSet R, ∑ i : Fin 3, ((jacobianFactor aH bH q : ℂ) •
          realMatMulCVec (metricMatrix aH bH q)⁻¹
            (cweakGrad (straightCylinder R) (lift2DToCylinder Uhat) q)) i *
          starRingEnd ℂ (cgrad W q i)) = ∫ q in straightCylinderSet R,
        (f0 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 0) +
          f1 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 1) +
          f2 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet] with q
        hgq hq
      obtain ⟨-, h00, h01, h10, h11, h20, h21, -, -, -⟩ := metricMatrix_inv_on_cylinder ha hR hRκ hq
      rw [hgq, jacobianFactor_eq_jacobianFactor2D ha]
      simp only [f0, f1, f2, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.smul_apply,
        realMatMulCVec_apply, realDotCVec_def, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        h00, h01, h10, h11, h20, h21]; ring
    rw [hlhs, setIntegral_add3 hi0 hi1 hi2, he0, he1, he2, show (∫ x in crossSectionDiskSet R,
          f2 x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 2)) = 0 by
        simp [integral_cgrad_two_eq_zero], add_zero,
      add_setIntegral_slice_cgrad_eq (hc.1 0) (hc.1 1) W]
    simp_rw [Fin.sum_univ_two]
  · rw [l2Inner_scalar_eq, l2Inner_scalar_eq]
    obtain ⟨-, hev⟩ := setIntegral_straightCylinder_lift_mul_conj_testFun hc.2.1 W
    have hlhs : (∫ q in straightCylinderSet R,
        ((jacobianFactor aH bH q * k ^ 2 * nhat q ^ 2 : ℝ) : ℂ) *
          lift2DToCylinder Uhat q * starRingEnd ℂ (W q)) = ∫ q in straightCylinderSet R,
        (((jacobianFactor2D aH bH (crossSectionProj q) * k ^ 2 *
          n2D (crossSectionProj q) ^ 2 : ℝ) : ℂ) *
          TauCeti.W12Complex.value Uhat (crossSectionProj q)) * starRingEnd ℂ (W q) :=
      setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q hq ↦ by
        have hx := mem_straightCylinderSet_iff_crossSectionProj.mp hq
        rw [jacobianFactor_eq_jacobianFactor2D ha, isZIndependentOnCylinder_iff.mp hn_indep hq
          (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx) (by simp) (by simp),
          lift2DToCylinder_apply]
    rw [hlhs, hev, setIntegral_mul_conj_sliceIntegralTestFun]

/-- Fubini reduction of the straightened gyroscopic sesquilinear form:
$\hat b(\hat U \circ \pi, W) = b_{2\mathrm{D}}(\hat U, \int_{\mathbb{R}} W\,d\hat z)$. -/
theorem straightenedSesqB_lift2D_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R))
    (W : 𝓓(straightCylinder R, ℂ)) : straightenedSesqB aH bH R (lift2DToCylinder Uhat) W =
      sesqB2D aH bH R Uhat (sliceIntegralW12 W) := by
  have hc := memLp_sesq2D_coeffs ha hR hRκ 0 (MemLp.zero : MemLp (0 : Vec2 → ℝ) ∞ _) Uhat
  have hg_ae := coe_straightCylinder R ▸ cweakGrad_lift2DToCylinder_ae hUhat
  rw [straightenedSesqB_def, sesqB2D_def, ← mul_sub]
  refine congrArg (Complex.I * ·) ?_; congr 1
  · rw [l2Inner_scalar_eq, l2Inner_scalar_eq]
    let g0 : Vec2 → ℂ := fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
      TauCeti.W12Complex.value Uhat x * (torsionDrift2D aH bH x 0 : ℂ)
    let g1 : Vec2 → ℂ := fun x ↦ (jacobianFactor2D aH bH x : ℂ) *
      TauCeti.W12Complex.value Uhat x * (torsionDrift2D aH bH x 1 : ℂ)
    let g2 : Vec2 → ℂ := fun x ↦ ((jacobianFactor2D aH bH x)⁻¹ : ℂ) *
      TauCeti.W12Complex.value Uhat x
    obtain ⟨hi0, he0⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad (hc.2.2.1 0) W 0
    obtain ⟨hi1, he1⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad (hc.2.2.1 1) W 1
    obtain ⟨hi2, he2⟩ := setIntegral_straightCylinder_lift_mul_conj_cgrad hc.2.2.2.2 W 2
    have hlhs : (∫ q in straightCylinderSet R,
        ((jacobianFactor aH bH q : ℂ) * lift2DToCylinder Uhat q) *
          starRingEnd ℂ (realDotCVec (metricInvEz aH bH q) (cgrad W q))) =
        ∫ q in straightCylinderSet R, (g0 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 0) +
          g1 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 1) +
          g2 (crossSectionProj q) * starRingEnd ℂ (cgrad W q 2)) := by
      refine setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun q hq ↦ ?_
      obtain ⟨hJp, -, -, -, -, -, -, hd0, hd1, hd2⟩ := metricMatrix_inv_on_cylinder ha hR hRκ hq
      let x := crossSectionProj q; let Jc : ℂ := jacobianFactor2D aH bH x
      have hJc_ne : Jc ≠ 0 := Complex.ofReal_ne_zero.mpr hJp.ne'
      rw [jacobianFactor_eq_jacobianFactor2D ha, lift2DToCylinder_apply, realDotCVec_def,
        Fin.sum_univ_three, hd0, hd1, hd2]
      simp only [g0, g1, g2, map_add, map_mul, map_pow, map_inv₀, Complex.conj_ofReal,
        Complex.ofReal_pow, Complex.ofReal_inv]
      have hsq : Jc * Jc⁻¹ ^ 2 = Jc⁻¹ := by field_simp [hJc_ne]
      calc Jc * TauCeti.W12Complex.value Uhat x *
            ((torsionDrift2D aH bH x 0 : ℂ) * starRingEnd ℂ (cgrad W q 0) +
              (torsionDrift2D aH bH x 1 : ℂ) * starRingEnd ℂ (cgrad W q 1) +
              Jc⁻¹ ^ 2 * starRingEnd ℂ (cgrad W q 2))
          = g0 x * starRingEnd ℂ (cgrad W q 0) + g1 x * starRingEnd ℂ (cgrad W q 1) +
              (Jc * Jc⁻¹ ^ 2) * TauCeti.W12Complex.value Uhat x * starRingEnd ℂ (cgrad W q 2) := by
            dsimp only [g0, g1, Jc]; ring
        _ = g0 x * starRingEnd ℂ (cgrad W q 0) + g1 x * starRingEnd ℂ (cgrad W q 1) +
              g2 x * starRingEnd ℂ (cgrad W q 2) := by rw [hsq]
    rw [hlhs, setIntegral_add3 hi0 hi1 hi2, he0, he1, he2, show (∫ x in crossSectionDiskSet R,
        g2 x * starRingEnd ℂ (∫ z : ℝ, cgrad W (crossSectionEmbed x z) 2)) = 0 by
      simp [integral_cgrad_two_eq_zero], add_zero,
      add_setIntegral_slice_cgrad_eq (hc.2.2.1 0) (hc.2.2.1 1) W]
    refine setIntegral_congr_fun (isOpen_crossSectionDiskSet R).measurableSet fun _ _ ↦ ?_
    dsimp only [g0, g1]
    simp only [realDotCVec_def, Fin.sum_univ_two, map_add, map_mul, Complex.conj_ofReal]; ring
  · rw [l2Inner_scalar_eq, l2Inner_scalar_eq]
    obtain ⟨-, hev⟩ := setIntegral_straightCylinder_lift_mul_conj_testFun hc.2.2.2.1 W
    have hlhs : (∫ q in straightCylinderSet R, ((jacobianFactor aH bH q : ℂ) *
          realDotCVec (metricInvEz aH bH q)
            (cweakGrad (straightCylinder R) (lift2DToCylinder Uhat) q)) *
          starRingEnd ℂ (W q)) = ∫ q in straightCylinderSet R,
        ((jacobianFactor2D aH bH (crossSectionProj q) : ℂ) *
          realDotCVec (torsionDrift2D aH bH (crossSectionProj q))
            (w12ComplexGrad Uhat (crossSectionProj q))) * starRingEnd ℂ (W q) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet] with q
        hgq hq
      obtain ⟨-, -, -, -, -, -, -, hd0, hd1, -⟩ := metricMatrix_inv_on_cylinder ha hR hRκ hq
      rw [hgq, jacobianFactor_eq_jacobianFactor2D ha]
      simp only [realDotCVec_def, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hd0, hd1]
      ring
    rw [hlhs, hev, setIntegral_mul_conj_sliceIntegralTestFun]

/-- Fubini reduction of the straightened quadratic mass sesquilinear form:
$\hat c(\hat U \circ \pi, W) = c_{2\mathrm{D}}(\hat U, \int_{\mathbb{R}} W\,d\hat z)$. -/
theorem straightenedSesqC_lift2D_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (Uhat : TauCeti.W12Complex volume (crossSectionDisk R))
    (W : 𝓓(straightCylinder R, ℂ)) : straightenedSesqC aH bH R (lift2DToCylinder Uhat) W =
      sesqC2D aH bH R Uhat (sliceIntegralW12 W) := by
  have hc := memLp_sesq2D_coeffs ha hR hRκ 0 (MemLp.zero : MemLp (0 : Vec2 → ℝ) ∞ _) Uhat
  obtain ⟨-, hev⟩ := setIntegral_straightCylinder_lift_mul_conj_testFun hc.2.2.2.2 W
  rw [straightenedSesqC_def, sesqC2D_def, l2Inner_scalar_eq, l2Inner_scalar_eq,
    show (∫ q in straightCylinderSet R, ((jacobianFactor aH bH q)⁻¹ : ℂ) *
        lift2DToCylinder Uhat q * starRingEnd ℂ (W q)) = ∫ q in straightCylinderSet R,
        (((jacobianFactor2D aH bH (crossSectionProj q))⁻¹ : ℂ) *
          TauCeti.W12Complex.value Uhat (crossSectionProj q)) * starRingEnd ℂ (W q) from
      setIntegral_congr_fun (isOpen_straightCylinderSet R).measurableSet fun _ _ ↦ by
        rw [jacobianFactor_eq_jacobianFactor2D ha, lift2DToCylinder_apply],
    hev, setIntegral_mul_conj_sliceIntegralTestFun]

/-- Straightened-to-2D dimension reduction equivalence: when $a_{\mathrm{H}} > 0$,
$0 < R < \kappa^{-1}$, and $\hat n$ is $\hat z$-independent and essentially bounded on the cross
section, $\hat U \in H_0^1(\hat D)$ solves the weak 2D quadratic eigenproblem if and only if
`lift2DToCylinder Uhat` solves the 3D straightened weak quadratic eigenproblem on $\hat\Omega$. -/
theorem solves2DWeakEigenproblem_iff_straightened {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (k : ℝ) {nhat : Vec3 → ℝ}
    (hn_indep : IsZIndependentOnCylinder R nhat) (hn_bdd : MemLp (fun x ↦ nhat
      (crossSectionEmbed x 0)) ∞ (volume.restrict (crossSectionDisk R))) (β : ℝ)
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH bH R k (fun x ↦ nhat (crossSectionEmbed x 0)) β Uhat ↔
      SolvesStraightenedWeakEigenproblem aH bH R k nhat β (lift2DToCylinder Uhat) := by
  rw [solves2DWeakEigenproblem_iff, solvesStraightenedWeakEigenproblem_iff]; constructor
  · rintro ⟨-, h2D⟩; refine ⟨memW12ZeroLoc_lift2DToCylinder hUhat, fun W ↦ ?_⟩
    rw [straightenedSesqA_lift2D_eq ha hR hRκ k hn_indep hn_bdd hUhat W,
      straightenedSesqB_lift2D_eq ha hR hRκ hUhat W, straightenedSesqC_lift2D_eq ha hR hRκ Uhat W]
    exact h2D (sliceIntegralW12 W) (sliceIntegralW12_mem_w12ZeroSubmodule W)
  · rintro ⟨-, h3D⟩; refine ⟨hUhat, fun Vhat hVhat ↦ ?_⟩
    refine sesqQuadratic2D_eq_zero_of_forall_testFunction ha hR hRκ k hn_bdd β (fun ψ ↦ ?_) hVhat
    obtain ⟨W, rfl⟩ := sliceIntegral2D_surjective ψ
    rw [← sliceIntegralW12_def W, ← straightenedSesqA_lift2D_eq ha hR hRκ k hn_indep hn_bdd hUhat W,
      ← straightenedSesqB_lift2D_eq ha hR hRκ hUhat W,
      ← straightenedSesqC_lift2D_eq ha hR hRκ Uhat W]; exact h3D W

end Papers.arxiv_2506_03276
