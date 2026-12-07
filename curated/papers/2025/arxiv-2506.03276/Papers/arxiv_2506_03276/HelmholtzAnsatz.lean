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
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2506_03276.HelixGeometry

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Complex Vector Calculus, Helmholtz BVP, and Curvilinear Phase Ansatz

This module formalizes the complex Euclidean vector-calculus primitives, the homogeneous Dirichlet
Helmholtz boundary value problem, and the curvilinear phase-reduction ansatz (first part of
Section 2.2, including Proposition 2.1) of Jay Gopalakrishnan and Michael Neunteufel,
*"Guided modes of helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean axioms:

1. **Complex Euclidean vector calculus and $L^2$ pairings**: complex coordinate vectors `CVec d`,
   real-to-complex vector embedding `realVecToCVec`, bilinear dot pairing `realDotCVec`, real
   matrix action `realMatMulCVec`, sesquilinear $L^2$ pairing `l2Inner` (linear in the first
   argument and conjugate-linear in the second), classical complex gradient `cgrad`, local Sobolev
   weak complex gradient `cweakGrad`, complex divergence `cdiv`, the identity
   $\mathrm{div}(\nabla u) = \Delta u$, and product rules for $e^{\mathrm{i} \beta \varphi} U$.
2. **Helmholtz boundary value problem, curvilinear phase ansatz, and Proposition 2.1**:
   homogeneous Dirichlet Helmholtz BVP `SolvesHelmholtzBVP`, phase-modulated mode ansatz
   `phaseAnsatz`, phase-reduced BVP `SolvesPhaseReducedBVP`, Proposition 2.1 (`prop_U_varphi_eqn`
   and the two-sided equivalence `solvesHelmholtzBVP_phaseAnsatz_iff`), and the arclength-phase
   quadratic BVP `SolvesHelicalCellBVP`.

## Main declarations

- `Papers.arxiv_2506_03276.CVec`, `Papers.arxiv_2506_03276.realVecToCVec`,
  `Papers.arxiv_2506_03276.realDotCVec`, `Papers.arxiv_2506_03276.realMatMulCVec`,
  `Papers.arxiv_2506_03276.l2Inner`: complex Euclidean vector operations and $L^2$ inner
  product.
- `Papers.arxiv_2506_03276.cgrad`, `Papers.arxiv_2506_03276.cweakGrad`,
  `Papers.arxiv_2506_03276.cdiv`, `Papers.arxiv_2506_03276.cdiv_cgrad_eq_laplacian`,
  `Papers.arxiv_2506_03276.cgrad_exp_phase_mul`,
  `Papers.arxiv_2506_03276.laplacian_exp_phase_mul`: complex differential operators and phase
  product rules.
- `Papers.arxiv_2506_03276.SolvesHelmholtzBVP`, `Papers.arxiv_2506_03276.phaseAnsatz`,
  `Papers.arxiv_2506_03276.SolvesPhaseReducedBVP`, `Papers.arxiv_2506_03276.prop_U_varphi_eqn`,
  `Papers.arxiv_2506_03276.solvesHelmholtzBVP_phaseAnsatz_iff`,
  `Papers.arxiv_2506_03276.SolvesHelicalCellBVP`,
  `Papers.arxiv_2506_03276.solvesHelmholtzBVP_helicalAnsatz_iff`: strong Helmholtz and
  phase-reduced boundary value problems.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - `\label{eq:helmholtz'}`, `\label{eq:helmholtz-bc-inf'}`
    (lines 386–411): `SolvesHelmholtzBVP`.
  - `\label{eq:5}`, Proposition 2.1 (`\label{prop:U-varphi-eqn}`, lines 412–450):
    `phaseAnsatz`, `SolvesPhaseReducedBVP`, `cgrad_exp_phase_mul`, `laplacian_exp_phase_mul`,
    `prop_U_varphi_eqn`, `solvesHelmholtzBVP_phaseAnsatz_iff`.
  - `\label{eq:6}`, `\label{eq:BVP-cell-2}`
    (lines 451–483): `SolvesHelicalCellBVP`, `solvesHelmholtzBVP_helicalAnsatz_iff`.
  - $L^2$ pairing (lines 485–498): `l2Inner`, `l2Inner_scalar_eq`, `l2Inner_cvec_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace Topology WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace

/-! ### Complex Euclidean Vector Calculus and $L^2$ Pairings -/

/-- Complex Euclidean $d$-space $\mathbb{C}^d$ equipped with the standard $\ell^2$ inner
product. -/
abbrev CVec (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Canonical coordinatewise embedding of $\mathbb{R}^d$ into $\mathbb{C}^d$. -/
noncomputable def realVecToCVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : CVec d :=
  WithLp.toLp 2 fun i ↦ (v i : ℂ)

theorem realVecToCVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    realVecToCVec v = WithLp.toLp 2 fun i ↦ (v i : ℂ) := by rfl

@[simp]
theorem realVecToCVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realVecToCVec v i = (v i : ℂ) := by rfl

@[simp]
theorem realVecToCVec_zero (d : ℕ) :
    realVecToCVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp

theorem realVecToCVec_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    realVecToCVec (u + v) = realVecToCVec u + realVecToCVec v := by
  ext i; simp

theorem realVecToCVec_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    realVecToCVec (u - v) = realVecToCVec u - realVecToCVec v := by
  ext i; simp

theorem realVecToCVec_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    realVecToCVec (c • v) = (c : ℂ) • realVecToCVec v := by
  ext i; simp [Complex.real_smul]

/-- `realVecToCVec` preserves the Euclidean norm. -/
@[simp]
theorem norm_realVecToCVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖realVecToCVec v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Complex inner product of embedded real vectors equals the coerced real inner product. -/
theorem inner_realVecToCVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪realVecToCVec u, realVecToCVec v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Bilinear dot pairing $r \cdot w = \sum_{i=0}^{d-1} r_i w_i$ between a real vector
$r \in \mathbb{R}^d$ and a complex vector $w \in \mathbb{C}^d$. -/
noncomputable def realDotCVec {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (w : CVec d) : ℂ :=
  ∑ i : Fin d, (r i : ℂ) * w i

theorem realDotCVec_def {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (w : CVec d) :
    realDotCVec r w = ∑ i : Fin d, (r i : ℂ) * w i := by rfl

/-- Because $r$ has real entries, `realDotCVec r w` coincides with the $\mathbb{C}$-inner product
$\langle r, w \rangle_{\mathbb{C}}$ (conjugate-linear in the first slot). -/
theorem realDotCVec_eq_inner {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (w : CVec d) :
    realDotCVec r w = ⟪realVecToCVec r, w⟫_ℂ := by
  rw [realDotCVec_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem realDotCVec_add_right {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (w₁ w₂ : CVec d) :
    realDotCVec r (w₁ + w₂) = realDotCVec r w₁ + realDotCVec r w₂ := by
  rw [realDotCVec_eq_inner, realDotCVec_eq_inner, realDotCVec_eq_inner, inner_add_right]

theorem realDotCVec_smul_right {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) (c : ℂ) (w : CVec d) :
    realDotCVec r (c • w) = c * realDotCVec r w := by
  rw [realDotCVec_eq_inner, realDotCVec_eq_inner, inner_smul_right]

theorem realDotCVec_self {d : ℕ} (r : EuclideanSpace ℝ (Fin d)) :
    realDotCVec r (realVecToCVec r) = (‖r‖ ^ 2 : ℂ) := by
  rw [realDotCVec_eq_inner, inner_self_eq_norm_sq_to_K, norm_realVecToCVec]
  rfl

/-- Action of a real $d \times d$ matrix $M$ on a complex vector $w \in \mathbb{C}^d$. -/
noncomputable def realMatMulCVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : CVec d) : CVec d :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, (M i j : ℂ) * w j

theorem realMatMulCVec_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : CVec d) :
    realMatMulCVec M w = WithLp.toLp 2 fun i ↦ ∑ j : Fin d, (M i j : ℂ) * w j := by rfl

@[simp]
theorem realMatMulCVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : CVec d) (i : Fin d) :
    realMatMulCVec M w i = ∑ j : Fin d, (M i j : ℂ) * w j := by rfl

theorem realMatMulCVec_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w₁ w₂ : CVec d) :
    realMatMulCVec M (w₁ + w₂) = realMatMulCVec M w₁ + realMatMulCVec M w₂ := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

theorem realMatMulCVec_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (w : CVec d) :
    realMatMulCVec M (c • w) = c • realMatMulCVec M w := by
  ext i
  simp only [realMatMulCVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Sesquilinear $L^2(O)$ pairing $(f, g)_O = \int_O f \cdot \overline{g}$, linear in the first
argument $f$ and conjugate-linear in the second argument $g$. -/
noncomputable def l2Inner {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (O : Set E) (f g : E → F) : ℂ :=
  ∫ x in O, ⟪g x, f x⟫_ℂ

theorem l2Inner_def {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (O : Set E) (f g : E → F) :
    l2Inner O f g = ∫ x in O, ⟪g x, f x⟫_ℂ := by rfl

/-- Scalar $L^2$ pairing formula $(f, g)_O = \int_O f(x) \overline{g(x)}\,dx$. -/
theorem l2Inner_scalar_eq {E : Type*} [MeasureSpace E] (O : Set E) (f g : E → ℂ) :
    l2Inner O f g = ∫ x in O, f x * starRingEnd ℂ (g x) := by
  rw [l2Inner_def]
  exact congrArg (integral (volume.restrict O)) (funext fun x ↦ by simp)

/-- Vector $L^2$ pairing formula $(f, g)_O = \int_O \sum_i f_i(x) \overline{g_i(x)}\,dx$ on
`CVec d`. -/
theorem l2Inner_cvec_eq {E : Type*} [MeasureSpace E] {d : ℕ} (O : Set E) (f g : E → CVec d) :
    l2Inner O f g = ∫ x in O, ∑ i : Fin d, f x i * starRingEnd ℂ (g x i) := by
  rw [l2Inner_def]
  refine congrArg (integral (volume.restrict O)) (funext fun x ↦ ?_)
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Almost-everywhere congruence for `l2Inner` on `O`. -/
theorem l2Inner_congr_ae {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {O : Set E} {f₁ f₂ g₁ g₂ : E → F}
    (hf : f₁ =ᵐ[volume.restrict O] f₂) (hg : g₁ =ᵐ[volume.restrict O] g₂) :
    l2Inner O f₁ g₁ = l2Inner O f₂ g₂ := by
  rw [l2Inner_def, l2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

@[simp]
theorem l2Inner_zero_left {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (O : Set E) (g : E → F) :
    l2Inner O 0 g = 0 := by
  simp [l2Inner_def]

@[simp]
theorem l2Inner_zero_right {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (O : Set E) (f : E → F) :
    l2Inner O f 0 = 0 := by
  simp [l2Inner_def]

theorem l2Inner_neg_left {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (O : Set E) (f g : E → F) :
    l2Inner O (-f) g = -l2Inner O f g := by
  simp [l2Inner_def, integral_neg]

theorem l2Inner_smul_left {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (O : Set E) (c : ℂ) (f g : E → F) :
    l2Inner O (fun x ↦ c • f x) g = c * l2Inner O f g := by
  simp_rw [l2Inner_def, inner_smul_right, integral_const_mul]

theorem l2Inner_smul_right {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (O : Set E) (c : ℂ) (f g : E → F) :
    l2Inner O f (fun x ↦ c • g x) = starRingEnd ℂ c * l2Inner O f g := by
  simp_rw [l2Inner_def, inner_smul_left, integral_const_mul]

theorem l2Inner_add_left {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {O : Set E} {f₁ f₂ g : E → F}
    (h₁ : IntegrableOn (fun x ↦ ⟪g x, f₁ x⟫_ℂ) O volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪g x, f₂ x⟫_ℂ) O volume) :
    l2Inner O (f₁ + f₂) g = l2Inner O f₁ g + l2Inner O f₂ g := by
  simp only [l2Inner_def, Pi.add_apply, inner_add_right]
  exact integral_add h₁ h₂

theorem l2Inner_sub_left {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {O : Set E} {f₁ f₂ g : E → F}
    (h₁ : IntegrableOn (fun x ↦ ⟪g x, f₁ x⟫_ℂ) O volume)
    (h₂ : IntegrableOn (fun x ↦ ⟪g x, f₂ x⟫_ℂ) O volume) :
    l2Inner O (f₁ - f₂) g = l2Inner O f₁ g - l2Inner O f₂ g := by
  simp only [l2Inner_def, Pi.sub_apply, inner_sub_right]
  exact integral_sub h₁ h₂

/-- The $i$-th coordinate of the Euclidean gradient $\nabla v(x)$ equals the directional Fréchet
derivative $D v(x)(e_i)$. -/
theorem gradient_coord_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := v) (x := x)
    (y := EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

/-- Classical complex gradient
$\nabla u = \nabla(\mathrm{Re}\,u) + \mathrm{i} \nabla(\mathrm{Im}\,u)$ of
$u : \mathbb{R}^d \to \mathbb{C}$. -/
noncomputable def cgrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : CVec d :=
  realVecToCVec (gradient (fun y ↦ (u y).re) x) +
    Complex.I • realVecToCVec (gradient (fun y ↦ (u y).im) x)

theorem cgrad_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cgrad u x = realVecToCVec (gradient (fun y ↦ (u y).re) x) +
      Complex.I • realVecToCVec (gradient (fun y ↦ (u y).im) x) := by rfl

/-- Unconditional coordinate formula for `cgrad` via directional Fréchet derivatives of the real
and imaginary parts. -/
theorem cgrad_apply_re_im {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cgrad u x i =
      (fderiv ℝ (fun y ↦ (u y).re) x (EuclideanSpace.single i 1) : ℂ) +
        Complex.I * (fderiv ℝ (fun y ↦ (u y).im) x (EuclideanSpace.single i 1) : ℂ) := by
  simp [cgrad_def, gradient_coord_apply]

/-- When $u$ is $\mathbb{R}$-differentiable at $x$, the $i$-th component of `cgrad u x` is the
$i$-th partial derivative $D u(x)(e_i)$. -/
theorem cgrad_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    cgrad u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [cgrad_apply_re_im]
  have hre : fderiv ℝ (fun y ↦ (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) :=
    (Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun y ↦ (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) :=
    (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [hre, him, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]

/-- Complex gradient of a coerced real-valued function coincides with `realVecToCVec (∇ f)`. -/
@[simp]
theorem cgrad_ofReal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cgrad (fun y ↦ (f y : ℂ)) x = realVecToCVec (gradient f x) := by
  simp [cgrad_def]

/-- Complex conjugation commutes coordinatewise with `cgrad`. -/
@[simp]
theorem cgrad_conj_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cgrad (fun y ↦ starRingEnd ℂ (u y)) x i = starRingEnd ℂ (cgrad u x i) := by
  rw [cgrad_apply_re_im, cgrad_apply_re_im]
  have him : (fun y ↦ (starRingEnd ℂ (u y)).im) = -(fun y ↦ (u y).im) := by
    ext y; simp
  have hre : (fun y ↦ (starRingEnd ℂ (u y)).re) = fun y ↦ (u y).re := by
    ext y; simp
  rw [hre, him, fderiv_neg]
  simp

/-- Local Sobolev weak complex gradient
$\nabla_{\mathrm{w}} u = \nabla_{\mathrm{w}}(\mathrm{Re}\,u) +
\mathrm{i} \nabla_{\mathrm{w}}(\mathrm{Im}\,u)$ on an open set $\Omega \subseteq \mathbb{R}^d$. -/
noncomputable def cweakGrad {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : CVec d :=
  realVecToCVec (MeasureTheory.weakGradRe volume Ω u x) +
    Complex.I • realVecToCVec (MeasureTheory.weakGradIm volume Ω u x)

theorem cweakGrad_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    cweakGrad Ω u = fun x ↦ realVecToCVec (MeasureTheory.weakGradRe volume Ω u x) +
      Complex.I • realVecToCVec (MeasureTheory.weakGradIm volume Ω u x) := by rfl

@[simp]
theorem cweakGrad_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cweakGrad Ω u x i =
      (MeasureTheory.weakGradRe volume Ω u x i : ℂ) +
        Complex.I * (MeasureTheory.weakGradIm volume Ω u x i : ℂ) := by
  simp [cweakGrad_def]

/-- For $u \in C^1(\Omega; \mathbb{C})$, the weak complex gradient `cweakGrad Ω u` agrees almost
everywhere on $\Omega$ with the classical complex gradient `cgrad u`. -/
theorem cweakGrad_ae_eq_cgrad_of_contDiffOn {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    cweakGrad Ω u =ᵐ[volume.restrict Ω] cgrad u := by
  have hre := (MeasureTheory.weakGrad_ae_eq_gradient_of_contDiffOn (μ := volume)
    (Complex.reCLM.contDiff.comp_contDiffOn hu)).2
  have him := (MeasureTheory.weakGrad_ae_eq_gradient_of_contDiffOn (μ := volume)
    (Complex.imCLM.contDiff.comp_contDiffOn hu)).2
  filter_upwards [hre, him] with x hxre hxim
  change MeasureTheory.weakGrad volume Ω (fun y ↦ (u y).re) x =
    gradient (fun y ↦ (u y).re) x at hxre
  change MeasureTheory.weakGrad volume Ω (fun y ↦ (u y).im) x =
    gradient (fun y ↦ (u y).im) x at hxim
  ext i
  rw [cweakGrad_apply, cgrad_def, MeasureTheory.weakGradRe_apply,
    MeasureTheory.weakGradIm_apply, hxre, hxim]
  simp

/-- Classical complex divergence $\mathrm{div}\,F(x) = \sum_{i=0}^{d-1} \partial_i F_i(x)$ of a
complex vector field $F : \mathbb{R}^d \to \mathbb{C}^d$. -/
noncomputable def cdiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → CVec d)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

theorem cdiv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → CVec d)
    (x : EuclideanSpace ℝ (Fin d)) :
    cdiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by rfl

theorem cdiv_add {d : ℕ} {F G : EuclideanSpace ℝ (Fin d) → CVec d}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    cdiv (fun y ↦ F y + G y) x = cdiv F x + cdiv G x := by
  simp only [cdiv_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ F y i + G y i) = (fun y ↦ F y i) + (fun y ↦ G y i) from rfl,
    fderiv_add (hF i) (hG i)]
  rfl

private lemma fderiv_complex_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (g : E → ℂ) (x : E) :
    fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hg : DifferentiableAt ℝ g x
    · exact (hg.hasFDerivAt.const_mul c).fderiv
    · have hcg : ¬ DifferentiableAt ℝ (fun y ↦ c * g y) x := fun h ↦ by
        have h' := h.const_mul c⁻¹
        refine hg (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
        dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hcg,
        smul_zero]

theorem cdiv_const_smul {d : ℕ} (c : ℂ) (F : EuclideanSpace ℝ (Fin d) → CVec d)
    (x : EuclideanSpace ℝ (Fin d)) :
    cdiv (fun y ↦ c • F y) x = c * cdiv F x := by
  simp only [cdiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_complex_const_mul, smul_apply, smul_eq_mul]

/-- Product rule $\mathrm{div}(f F) = f\,\mathrm{div}\,F + \nabla f \cdot F$ for a scalar field
$f$ and vector field $F$. -/
theorem cdiv_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    {F : EuclideanSpace ℝ (Fin d) → CVec d} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    cdiv (fun y ↦ f y • F y) x =
      f x * cdiv F x + ∑ i : Fin d, cgrad f x i * F x i := by
  simp only [cdiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod := (hf.hasFDerivAt.mul (hF i).hasFDerivAt).fderiv
  change fderiv ℝ (f * fun y ↦ F y i) x (EuclideanSpace.single i 1) = _
  rw [hprod, cgrad_apply hf]
  simp [mul_comm, add_comm]

/-- For a $C^2$ complex function $u$ on an open set $\Omega \subseteq \mathbb{R}^d$, the
divergence of the complex gradient coincides with the Laplacian:
$\mathrm{div}(\nabla u)(x) = \Delta u(x)$ for all $x \in \Omega$. -/
theorem cdiv_cgrad_eq_laplacian {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) :
    cdiv (cgrad u) x = Laplacian.laplacian u x := by
  have hu_nhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt hu_nhds
  have hdu_at : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu_at.hasFDerivAt_fderiv (le_refl 2)).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdu_at,
    cdiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbasis : (EuclideanSpace.basisFun (Fin d) ℝ) i = EuclideanSpace.single i 1 := by
    simp [EuclideanSpace.basisFun]; rfl
  rw [hbasis]
  have hev : (fun y ↦ cgrad u y i) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    filter_upwards [hu_nhds] with y hy
    exact cgrad_apply ((hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)) i
  exact DFunLike.congr_fun hev.fderiv_eq _

private lemma hasFDerivAt_exp_phase {d : ℕ} (β : ℂ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ)))
      ((Complex.exp (Complex.I * β * (φ x : ℂ)) * (Complex.I * β)) •
        (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := by
  have hg : HasFDerivAt (fun y ↦ Complex.I * β * (φ y : ℂ))
      ((Complex.I * β) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul (Complex.I * β)
  let z₀ : ℂ := Complex.I * β * (φ x : ℂ)
  have hexp : HasFDerivAt Complex.exp
      (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp z₀)).restrictScalars ℝ) z₀ :=
    (Complex.hasDerivAt_exp z₀).hasFDerivAt.restrictScalars ℝ
  refine (hexp.comp x hg).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, z₀]
  ring

private lemma contDiffOn_exp_phase {d : ℕ} {n : WithTop ℕ∞} (β : ℂ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffOn ℝ n φ Ω) :
    ContDiffOn ℝ n (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ))) Ω := by
  have hlin : ContDiffOn ℝ n (fun y ↦ Complex.I * β * (φ y : ℂ)) Ω :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ)
  have hexp : ContDiff ℝ n Complex.exp :=
    ContDiff.restrict_scalars (𝕜' := ℂ) ℝ Complex.contDiff_exp
  exact hexp.comp_contDiffOn hlin

/-- Gradient product rule for a phase-modulated field
$\nabla(e^{\mathrm{i} \beta \varphi} U) =
e^{\mathrm{i} \beta \varphi} (\nabla U + \mathrm{i} \beta U \nabla \varphi)$. -/
theorem cgrad_exp_phase_mul {d : ℕ} (β : ℂ) {U : EuclideanSpace ℝ (Fin d) → ℂ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hU : DifferentiableAt ℝ U x) (hφ : DifferentiableAt ℝ φ x) :
    cgrad (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ)) * U y) x =
      Complex.exp (Complex.I * β * (φ x : ℂ)) •
        (cgrad U x + (Complex.I * β * U x) • realVecToCVec (gradient φ x)) := by
  have hexp := hasFDerivAt_exp_phase β hφ
  have hmul : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ)) * U y) _ x :=
    hexp.mul hU.hasFDerivAt
  ext i
  rw [cgrad_apply hmul.differentiableAt i, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    PiLp.smul_apply, PiLp.add_apply, realVecToCVec_apply, smul_eq_mul, cgrad_apply hU i,
    gradient_coord_apply]
  ring

/-- For a $C^2$ real scalar function $\varphi$ on an open set $\Omega$, each coordinate of
$\nabla \varphi$ is $C^1$ on $\Omega$. -/
theorem contDiffOn_gradient_coord {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (i : Fin d) :
    ContDiffOn ℝ 1 (fun y ↦ gradient φ y i) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ φ) Ω := hφ.fderiv_of_isOpen hΩ (by norm_num)
  simpa only [gradient_coord_apply] using
    hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))

/-- For a $C^2$ complex scalar function $U$ on an open set $\Omega$, each coordinate of
`cgrad U` is $C^1$ on $\Omega$. -/
theorem contDiffOn_cgrad_coord {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → ℂ} (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 U Ω) (i : Fin d) :
    ContDiffOn ℝ 1 (fun y ↦ cgrad U y i) Ω := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ U) Ω := hU.fderiv_of_isOpen hΩ (by norm_num)
  refine (hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)))).congr
    fun y hy ↦ ?_
  exact cgrad_apply ((hU.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)) i

/-- Laplacian product rule for a phase-modulated field $u = e^{\mathrm{i} \beta \varphi} U$:
$\Delta(e^{\mathrm{i} \beta \varphi} U) = e^{\mathrm{i} \beta \varphi}
(\Delta U + \mathrm{i} \beta\,\mathrm{div}(U \nabla \varphi) +
\mathrm{i} \beta \nabla \varphi \cdot \nabla U - \beta^2 \|\nabla \varphi\|^2 U)$. -/
theorem laplacian_exp_phase_mul {d : ℕ} (β : ℂ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → ℂ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 U Ω) (hφ : ContDiffOn ℝ 2 φ Ω) (hx : x ∈ Ω) :
    Laplacian.laplacian (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ)) * U y) x =
      Complex.exp (Complex.I * β * (φ x : ℂ)) *
        (Laplacian.laplacian U x +
          Complex.I * β * cdiv (fun y ↦ U y • realVecToCVec (gradient φ y)) x +
          Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) -
          β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ) * U x) := by
  let Eφ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ))
  let G : EuclideanSpace ℝ (Fin d) → CVec d := fun y ↦ U y • realVecToCVec (gradient φ y)
  let W : EuclideanSpace ℝ (Fin d) → CVec d := fun y ↦ cgrad U y + (Complex.I * β) • G y
  have hnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hEφ_cd : ContDiffOn ℝ 2 Eφ Ω := contDiffOn_exp_phase β hφ
  have hu_cd : ContDiffOn ℝ 2 (fun y ↦ Eφ y * U y) Ω := hEφ_cd.mul hU
  rw [show (fun y ↦ Complex.exp (Complex.I * β * (φ y : ℂ)) * U y) = fun y ↦ Eφ y * U y from rfl,
    ← cdiv_cgrad_eq_laplacian hΩ hu_cd hx]
  have hev_cgrad : cgrad (fun y ↦ Eφ y * U y) =ᶠ[𝓝 x] fun y ↦ Eφ y • W y := by
    filter_upwards [hnhds] with y hy
    have hUy := (hU.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)
    have hφy := (hφ.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)
    rw [show (fun z ↦ Eφ z * U z) =
      (fun z ↦ Complex.exp (Complex.I * β * (φ z : ℂ)) * U z) from rfl,
      cgrad_exp_phase_mul β hUy hφy]
    ext i
    simp only [W, G, Eφ, PiLp.smul_apply, PiLp.add_apply, realVecToCVec_apply, smul_eq_mul]
    ring
  have hcdiv_congr : cdiv (cgrad (fun y ↦ Eφ y * U y)) x = cdiv (fun y ↦ Eφ y • W y) x := by
    simp only [cdiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_i : (fun y ↦ cgrad (fun z ↦ Eφ z * U z) y i) =ᶠ[𝓝 x]
        fun y ↦ (Eφ y • W y) i := by
      filter_upwards [hev_cgrad] with y hy
      exact congrArg (· i) hy
    exact DFunLike.congr_fun hev_i.fderiv_eq _
  have hU1 : ContDiffOn ℝ 1 U Ω := hU.of_le (by norm_num)
  have hφx : DifferentiableAt ℝ φ x :=
    (hφ.differentiableOn (by norm_num)).differentiableAt hnhds
  have hEφ_diff : DifferentiableAt ℝ Eφ x := (hasFDerivAt_exp_phase β hφx).differentiableAt
  have hcgradU_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ cgrad U y i) x := fun i ↦
    ((contDiffOn_cgrad_coord hΩ hU i).differentiableOn one_ne_zero).differentiableAt hnhds
  have hG_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ G y i) x := fun i ↦ by
    have hg_cd : ContDiffOn ℝ 1 (fun y ↦ U y * (gradient φ y i : ℂ)) Ω :=
      hU1.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_gradient_coord hΩ hφ i))
    simpa [G] using (hg_cd.differentiableOn one_ne_zero).differentiableAt hnhds
  have hW_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ W y i) x := fun i ↦
    DifferentiableAt.add (hcgradU_diff i) (DifferentiableAt.const_mul (hG_diff i) (Complex.I * β))
  rw [hcdiv_congr, cdiv_smul hEφ_diff hW_diff]
  have hcdivW : cdiv W x =
      Laplacian.laplacian U x + Complex.I * β * cdiv G x := by
    rw [show W = fun y ↦ cgrad U y + (Complex.I * β) • G y from rfl,
      cdiv_add hcgradU_diff (fun i ↦ DifferentiableAt.const_mul (hG_diff i) (Complex.I * β)),
      cdiv_const_smul, cdiv_cgrad_eq_laplacian hΩ hU hx]
  have hcgradEφ : ∀ i, cgrad Eφ x i = Eφ x * (Complex.I * β) * (gradient φ x i : ℂ) := fun i ↦ by
    rw [cgrad_apply hEφ_diff i, (hasFDerivAt_exp_phase β hφx).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, gradient_coord_apply, Eφ]
  have hsum : (∑ i : Fin d, cgrad Eφ x i * W x i) =
      Eφ x * (Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) -
        β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ) * U x) := by
    have hnorm : (‖gradient φ x‖ ^ 2 : ℂ) = ∑ i : Fin d, (gradient φ x i : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
      push_cast; rfl
    rw [realDotCVec_def, hnorm]
    simp only [hcgradEφ, W, G, PiLp.add_apply, PiLp.smul_apply, realVecToCVec_apply, smul_eq_mul]
    calc
      (∑ i : Fin d, Eφ x * (Complex.I * β) * (gradient φ x i : ℂ) *
          (cgrad U x i + Complex.I * β * (U x * (gradient φ x i : ℂ))))
        = ∑ i : Fin d, (Eφ x * (Complex.I * β * ((gradient φ x i : ℂ) * cgrad U x i)) +
            Eφ x * ((Complex.I ^ 2) * β ^ 2 * ((gradient φ x i : ℂ) ^ 2) * U x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Eφ x * (Complex.I * β * ∑ i : Fin d, (gradient φ x i : ℂ) * cgrad U x i) +
            Eφ x * (-β ^ 2 * (∑ i : Fin d, (gradient φ x i : ℂ) ^ 2) * U x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, Complex.I_sq, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ = _ := by ring
  rw [hcdivW, hsum]
  dsimp only [Eφ, G]
  ring

/-! ### Helmholtz Boundary Value Problem, Phase Ansatz, and Proposition 2.1 -/

/-- Homogeneous Dirichlet Helmholtz boundary value problem
$\Delta u + k^2 n^2 u = 0$ in $\Omega$, $u = 0$ on $\partial \Omega$. -/
def SolvesHelmholtzBVP (Ω : Set Vec3) (k : ℝ) (n : Vec3 → ℝ) (u : Vec3 → ℂ) : Prop :=
  (∀ x ∈ Ω, Laplacian.laplacian u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = 0) ∧
    (∀ x ∈ frontier Ω, u x = 0)

theorem solvesHelmholtzBVP_def (Ω : Set Vec3) (k : ℝ) (n : Vec3 → ℝ) (u : Vec3 → ℂ) :
    SolvesHelmholtzBVP Ω k n u =
      ((∀ x ∈ Ω, Laplacian.laplacian u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = 0) ∧
        (∀ x ∈ frontier Ω, u x = 0)) := by rfl

@[simp]
theorem solvesHelmholtzBVP_iff {Ω : Set Vec3} {k : ℝ} {n : Vec3 → ℝ} {u : Vec3 → ℂ} :
    SolvesHelmholtzBVP Ω k n u ↔
      (∀ x ∈ Ω, Laplacian.laplacian u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = 0) ∧
        (∀ x ∈ frontier Ω, u x = 0) := by rfl

/-- Curvilinear propagating-mode phase ansatz
$u(x) = e^{\mathrm{i} \beta \varphi(x)} U(x)$. -/
noncomputable def phaseAnsatz (β : ℂ) (φ : Vec3 → ℝ) (U : Vec3 → ℂ) (x : Vec3) : ℂ :=
  Complex.exp (Complex.I * β * (φ x : ℂ)) * U x

theorem phaseAnsatz_def (β : ℂ) (φ : Vec3 → ℝ) (U : Vec3 → ℂ) :
    phaseAnsatz β φ U = fun x ↦ Complex.exp (Complex.I * β * (φ x : ℂ)) * U x := by rfl

@[simp]
theorem phaseAnsatz_apply (β : ℂ) (φ : Vec3 → ℝ) (U : Vec3 → ℂ) (x : Vec3) :
    phaseAnsatz β φ U x = Complex.exp (Complex.I * β * (φ x : ℂ)) * U x := by rfl

/-- Phase-reduced boundary value problem for the amplitude $U$:
$\Delta U + \mathrm{i} \beta\,\mathrm{div}(U \nabla \varphi) +
\mathrm{i} \beta \nabla \varphi \cdot \nabla U +
(k^2 n^2 - \beta^2 \|\nabla \varphi\|^2) U = 0$ in $\Omega$, and $U = 0$ on $\partial \Omega$. -/
def SolvesPhaseReducedBVP (Ω : Set Vec3) (k : ℝ) (n : Vec3 → ℝ) (β : ℂ)
    (φ : Vec3 → ℝ) (U : Vec3 → ℂ) : Prop :=
  (∀ x ∈ Ω,
      Laplacian.laplacian U x +
        Complex.I * β * cdiv (fun y ↦ U y • realVecToCVec (gradient φ y)) x +
        Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) +
        (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ)) * U x = 0) ∧
    (∀ x ∈ frontier Ω, U x = 0)

theorem solvesPhaseReducedBVP_def (Ω : Set Vec3) (k : ℝ) (n : Vec3 → ℝ) (β : ℂ)
    (φ : Vec3 → ℝ) (U : Vec3 → ℂ) :
    SolvesPhaseReducedBVP Ω k n β φ U =
      ((∀ x ∈ Ω,
          Laplacian.laplacian U x +
            Complex.I * β * cdiv (fun y ↦ U y • realVecToCVec (gradient φ y)) x +
            Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) +
            (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ)) * U x = 0) ∧
        (∀ x ∈ frontier Ω, U x = 0)) := by rfl

@[simp]
theorem solvesPhaseReducedBVP_iff {Ω : Set Vec3} {k : ℝ} {n : Vec3 → ℝ} {β : ℂ}
    {φ : Vec3 → ℝ} {U : Vec3 → ℂ} :
    SolvesPhaseReducedBVP Ω k n β φ U ↔
      (∀ x ∈ Ω,
          Laplacian.laplacian U x +
            Complex.I * β * cdiv (fun y ↦ U y • realVecToCVec (gradient φ y)) x +
            Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) +
            (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ)) * U x = 0) ∧
        (∀ x ∈ frontier Ω, U x = 0) := by rfl

/-- Two-sided equivalence between the Helmholtz BVP for $u = e^{\mathrm{i} \beta \varphi} U$ and
the phase-reduced BVP for $U$ when $U, \varphi \in C^2(\Omega)$. -/
theorem solvesHelmholtzBVP_phaseAnsatz_iff {Ω : Set Vec3} {k : ℝ} {n : Vec3 → ℝ} {β : ℂ}
    {φ : Vec3 → ℝ} {U : Vec3 → ℂ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 U Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    SolvesHelmholtzBVP Ω k n (phaseAnsatz β φ U) ↔ SolvesPhaseReducedBVP Ω k n β φ U := by
  rw [solvesHelmholtzBVP_iff, solvesPhaseReducedBVP_iff]
  refine and_congr ⟨fun hpde x hx ↦ ?_, fun hpde x hx ↦ ?_⟩
    ⟨fun hbc x hx ↦ ?_, fun hbc x hx ↦ ?_⟩
  · have hlap := laplacian_exp_phase_mul β hΩ hU hφ hx
    have h0 := hpde x hx
    rw [phaseAnsatz_def, hlap] at h0
    have hfac : Complex.exp (Complex.I * β * (φ x : ℂ)) *
        (Laplacian.laplacian U x +
          Complex.I * β * cdiv (fun y ↦ U y • realVecToCVec (gradient φ y)) x +
          Complex.I * β * realDotCVec (gradient φ x) (cgrad U x) +
          (((k ^ 2 * n x ^ 2 : ℝ) : ℂ) - β ^ 2 * (‖gradient φ x‖ ^ 2 : ℂ)) * U x) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (Complex.exp_ne_zero _)
  · have hlap := laplacian_exp_phase_mul β hΩ hU hφ hx
    rw [phaseAnsatz_def, hlap]
    linear_combination Complex.exp (Complex.I * β * (φ x : ℂ)) * hpde x hx
  · have h0 := hbc x hx
    rw [phaseAnsatz_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  · simp [phaseAnsatz_apply, hbc x hx]

/-- Phase-reduction theorem for curvilinear waveguide modes: if
$u = e^{\mathrm{i} \beta \varphi} U$ solves the homogeneous Dirichlet Helmholtz BVP on $\Omega$,
then $U = 0$ on $\partial \Omega$ and $U$ satisfies the phase-reduced PDE in $\Omega$. -/
theorem prop_U_varphi_eqn {Ω : Set Vec3} {k : ℝ} {n : Vec3 → ℝ} {β : ℂ}
    {φ : Vec3 → ℝ} {U : Vec3 → ℂ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 U Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hu : SolvesHelmholtzBVP Ω k n (phaseAnsatz β φ U)) :
    SolvesPhaseReducedBVP Ω k n β φ U :=
  (solvesHelmholtzBVP_phaseAnsatz_iff hΩ hU hφ).mp hu

/-- Strong quadratic eigenvalue BVP on the helical waveguide with real propagation constant
$\beta \in \mathbb{R}$ and cross-sectionally constant arclength phase $S$. -/
def SolvesHelicalCellBVP (Ω : Set Vec3) (k : ℝ) (n S : Vec3 → ℝ) (β : ℝ) (U : Vec3 → ℂ) :
    Prop :=
  SolvesPhaseReducedBVP Ω k n (β : ℂ) S U

theorem solvesHelicalCellBVP_def (Ω : Set Vec3) (k : ℝ) (n S : Vec3 → ℝ) (β : ℝ)
    (U : Vec3 → ℂ) :
    SolvesHelicalCellBVP Ω k n S β U = SolvesPhaseReducedBVP Ω k n (β : ℂ) S U := by rfl

@[simp]
theorem solvesHelicalCellBVP_iff {Ω : Set Vec3} {k : ℝ} {n S : Vec3 → ℝ} {β : ℝ}
    {U : Vec3 → ℂ} :
    SolvesHelicalCellBVP Ω k n S β U ↔ SolvesPhaseReducedBVP Ω k n (β : ℂ) S U := by rfl

/-- Specialization of the phase-reduction equivalence to the arclength phase $S$ and real
propagation constant $\beta \in \mathbb{R}$. -/
theorem solvesHelmholtzBVP_helicalAnsatz_iff {Ω : Set Vec3} {k : ℝ} {n S : Vec3 → ℝ}
    {β : ℝ} {U : Vec3 → ℂ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 U Ω) (hS : ContDiffOn ℝ 2 S Ω) :
    SolvesHelmholtzBVP Ω k n (phaseAnsatz (β : ℂ) S U) ↔ SolvesHelicalCellBVP Ω k n S β U :=
  solvesHelmholtzBVP_phaseAnsatz_iff hΩ hU hS

end Papers.arxiv_2506_03276
