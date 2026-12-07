/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco
   Canini, Peter Richtárik, "Kimad: Adaptive Gradient Compression with Bandwidth Awareness",
   arXiv:2312.08053 (v1), https://arxiv.org/abs/2312.08053v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08053.KimadAlgorithm
public import Papers.arxiv_2312_08053.KimadPlus
public import Papers.arxiv_2312_08053.LayerEF21

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Synthetic Quadratic Objective and End-to-End Intended-Domain Witnesses

Lean 4 formalization of the synthetic separable quadratic benchmark from Section 4.1
(`arXiv:2312.08053v1`, Eq. `\eqref{eq:simple_quad}`):

$$f(x) = \frac{1}{2} \sum_{j=1}^d a_j x_j^2, \qquad a_j > 0,$$

and its multi-layer block formulation on `PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))`:

- **Synthetic quadratic objective and gradient**: `syntheticQuadObj`, `syntheticQuadGrad`,
  lower bound $f^{\inf} = 0$ (`syntheticQuadObj_nonneg`, `syntheticQuadObj_zero`), exact Fréchet
  derivative (`hasFDerivAt_syntheticQuadObj`), and global Lipschitz gradient smoothness
  (`hasLipschitzGrad_syntheticQuadObj`).
- **Multi-layer separable quadratic objective**: `layerQuadObj`, `layerQuadGrad`, nonnegativity
  (`layerQuadObj_nonneg`), positive layer-wise smoothness (`hasLayerSmoothness_layerQuadObj`),
  and positive global smoothness (`hasGlobalSmoothness_layerQuadObj`).
- **Joint intended-domain non-vacuity and convergence witnesses**:
  - `exists_synthetic_topK_ef21_convergence_witness`: concrete 2-layer anisotropic quadratic
    objective $f(x_0, x_1) = \frac{1}{2}(x_{0,0}^2 + 2 x_{0,1}^2 + 3 x_{1,0}^2 + 4 x_{1,1}^2)$
    with deterministic Top-1 layer-wise compression (`Optimization.topKApply (Fin 2) 1`),
    verifying all hypotheses of `HasLayerSmoothness`, `HasGlobalSmoothness`,
    `Optimization.IsDetContractiveCompressor`, `SatisfiesMainStepsize`, and `thm_main_det`
    simultaneously with strictly positive initial suboptimality $f(x^0) - f^{\inf} = 5$.
  - `exists_synthetic_bernoulli_ef21_prod_witness`: concrete 2-layer anisotropic quadratic
    witness under independent infinite-product fair-coin Bernoulli sparsifiers
    (`Optimization.bernoulliSparsifier` on `Measure.infinitePi`), jointly inhabiting all
    hypotheses of `thm_main_prod`.
  - `single_worker_kimad_synthetic_eq_ef21`: end-to-end link connecting single-worker
    `kimadIter` on `syntheticQuadObj` to `layerEF21DetIter` and `thm_main_det`.

## Main declarations

- **Flat synthetic quadratic**: `syntheticQuadObj`, `syntheticQuadObj_def`,
  `syntheticQuadObj_apply`, `syntheticQuadGrad`, `syntheticQuadGrad_def`,
  `syntheticQuadGrad_apply`, `syntheticQuadObj_nonneg`, `syntheticQuadObj_zero`,
  `hasFDerivAt_syntheticQuadObj`, `hasLipschitzGrad_syntheticQuadObj`.
- **Multi-layer synthetic quadratic**: `layerQuadObj`, `layerQuadObj_def`, `layerQuadObj_apply`,
  `layerQuadGrad`, `layerQuadGrad_def`, `layerQuadGrad_apply`, `layerQuadObj_nonneg`,
  `hasLayerSmoothness_layerQuadObj`, `hasGlobalSmoothness_layerQuadObj`.
- **Intended-domain convergence witnesses**: `exists_synthetic_topK_ef21_convergence_witness`,
  `exists_synthetic_bernoulli_ef21_prod_witness`, `single_worker_kimad_synthetic_eq_ef21`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.08053v1`):
- Section 4.1, Eq. (9) (`\eqref{eq:simple_quad}`): `syntheticQuadObj`, `syntheticQuadGrad`,
  `syntheticQuadObj_nonneg`, `hasLipschitzGrad_syntheticQuadObj`, `layerQuadObj`,
  `hasLayerSmoothness_layerQuadObj`, `hasGlobalSmoothness_layerQuadObj`.
- Section 3.3 & Section 4.1 (joint instantiation of Kimad, Top-$K$, and layer-wise EF21 on
  synthetic quadratics): `exists_synthetic_topK_ef21_convergence_witness`,
  `exists_synthetic_bernoulli_ef21_prod_witness`, `single_worker_kimad_synthetic_eq_ef21`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2312_08053

/-! ### Flat synthetic quadratic objective -/

section FlatQuadratic

/-- Synthetic diagonal quadratic objective $f(x) = \frac{1}{2} \sum_{j=1}^d a_j x_j^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
def syntheticQuadObj {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, a j * (x j) ^ 2

/-- Definitional unfolding of `syntheticQuadObj`. -/
theorem syntheticQuadObj_def {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    syntheticQuadObj a x = (1 / 2 : ℝ) * ∑ j : Fin d, a j * (x j) ^ 2 :=
  rfl

/-- Evaluation rewrite for `syntheticQuadObj`. -/
@[simp, grind =]
theorem syntheticQuadObj_apply {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    syntheticQuadObj a x = (1 / 2 : ℝ) * ∑ j : Fin d, a j * (x j) ^ 2 :=
  rfl

/-- Gradient map $\nabla f(x) = (a_1 x_1, \dots, a_d x_d)$ of `syntheticQuadObj a` on
`EuclideanSpace ℝ (Fin d)`. -/
def syntheticQuadGrad {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ a j * x j)

/-- Definitional unfolding of `syntheticQuadGrad`. -/
theorem syntheticQuadGrad_def {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    syntheticQuadGrad a x = WithLp.toLp 2 (fun j : Fin d ↦ a j * x j) :=
  rfl

/-- Coordinate evaluation of `syntheticQuadGrad`. -/
@[simp, grind =]
theorem syntheticQuadGrad_apply {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    syntheticQuadGrad a x j = a j * x j :=
  rfl

/-- The synthetic quadratic objective vanishes at the origin. -/
theorem syntheticQuadObj_zero {d : ℕ} (a : Fin d → ℝ) :
    syntheticQuadObj a 0 = 0 := by
  simp

/-- When all curvature weights $a_j$ are nonnegative, `syntheticQuadObj a` is lower bounded by
$f^{\inf} = 0$. -/
theorem syntheticQuadObj_nonneg {d : ℕ} {a : Fin d → ℝ} (ha : ∀ j : Fin d, 0 ≤ a j)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ syntheticQuadObj a x := by
  rw [syntheticQuadObj_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (sq_nonneg _))

/-- Exact Fréchet differentiability of `syntheticQuadObj a` with Riesz gradient
`syntheticQuadGrad a`. -/
theorem hasFDerivAt_syntheticQuadObj {d : ℕ} (a : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (syntheticQuadObj a) (innerSL ℝ (syntheticQuadGrad a x)) x := by
  let pj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun j ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j
  have hcoord : ∀ j : Fin d,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ((1 / 2 : ℝ) * a j) * (z j) ^ 2)
        (((1 / 2 : ℝ) * a j) • (x j • pj j + x j • pj j)) x := by
    intro j
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) (pj j) x :=
      (pj j).hasFDerivAt
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z j) ^ 2)
        (x j • pj j + x j • pj j) x := by
      refine (hp.mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [sq]
    exact hsq.const_mul ((1 / 2 : ℝ) * a j)
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d))) fun j _ ↦ hcoord j
  have hsum : HasFDerivAt (syntheticQuadObj a)
      (∑ j : Fin d, ((1 / 2 : ℝ) * a j) • (x j • pj j + x j • pj j)) x := by
    refine hsum_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [syntheticQuadObj_def, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine hsum.congr_fderiv ?_
  ext v
  simp only [pj, sum_apply, smul_apply, add_apply, PiLp.proj_apply,
    innerSL_apply_apply, PiLp.inner_apply, syntheticQuadGrad_apply, RCLike.inner_apply,
    conj_trivial, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Global gradient Lipschitz smoothness (`TauCeti.HasLipschitzGrad`) of `syntheticQuadObj a`
with modulus `Finset.univ.fold max 0 a` when all weights $a_j$ are nonnegative. -/
theorem hasLipschitzGrad_syntheticQuadObj {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 ≤ a j) :
    TauCeti.HasLipschitzGrad (Finset.univ.fold max 0 a)
      (syntheticQuadObj a) (syntheticQuadGrad a) := by
  set Lmax : ℝ := Finset.univ.fold max 0 a
  have hLmax_nn : 0 ≤ Lmax := (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  refine ⟨hLmax_nn, hasFDerivAt_syntheticQuadObj a, fun x y ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hLmax_nn (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have haj_le : a j ≤ Lmax :=
    (Finset.le_fold_max (a j)).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
  have habs : |a j * (x j - y j)| ≤ Lmax * |x j - y j| := by
    rw [abs_mul, abs_of_nonneg (ha j)]
    exact mul_le_mul_of_nonneg_right haj_le (abs_nonneg _)
  have hsq : (a j * (x j - y j)) ^ 2 ≤ Lmax ^ 2 * ((x - y) j) ^ 2 := by
    rw [PiLp.sub_apply]
    calc
      (a j * (x j - y j)) ^ 2 = |a j * (x j - y j)| ^ 2 := (sq_abs _).symm
      _ ≤ (Lmax * |x j - y j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = Lmax ^ 2 * |x j - y j| ^ 2 := mul_pow _ _ _
      _ = Lmax ^ 2 * (x j - y j) ^ 2 := by rw [sq_abs]
  have hdiff : (syntheticQuadGrad a x - syntheticQuadGrad a y) j = a j * (x j - y j) := by
    rw [PiLp.sub_apply, syntheticQuadGrad_apply, syntheticQuadGrad_apply]
    ring
  rw [hdiff]
  exact hsq

end FlatQuadratic

/-! ### Multi-layer separable quadratic objective -/

section LayerQuadratic

/-- Multi-layer separable quadratic objective
$f(x) = \sum_{i=1}^\ell \frac{1}{2} \sum_{j=1}^{d_i} a_{i, j} x_{i, j}^2$ on
`PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))`. -/
def layerQuadObj {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) : ℝ :=
  ∑ i : Fin ℓ, syntheticQuadObj (a i) (x i)

/-- Definitional unfolding of `layerQuadObj`. -/
theorem layerQuadObj_def {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    layerQuadObj a x = ∑ i : Fin ℓ, syntheticQuadObj (a i) (x i) :=
  rfl

/-- Evaluation rewrite for `layerQuadObj`. -/
@[simp, grind =]
theorem layerQuadObj_apply {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    layerQuadObj a x = ∑ i : Fin ℓ, syntheticQuadObj (a i) (x i) :=
  rfl

/-- Block gradient field of `layerQuadObj a` on
`PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))`. -/
def layerQuadGrad {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i))) :=
  WithLp.toLp 2 (fun i : Fin ℓ ↦ syntheticQuadGrad (a i) (x i))

/-- Definitional unfolding of `layerQuadGrad`. -/
theorem layerQuadGrad_def {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    layerQuadGrad a x = WithLp.toLp 2 (fun i : Fin ℓ ↦ syntheticQuadGrad (a i) (x i)) :=
  rfl

/-- Layer projection of `layerQuadGrad`. -/
@[simp, grind =]
theorem layerQuadGrad_apply {ℓ : ℕ} {d : Fin ℓ → ℕ} (a : (i : Fin ℓ) → Fin (d i) → ℝ)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) (i : Fin ℓ) :
    layerQuadGrad a x i = syntheticQuadGrad (a i) (x i) :=
  rfl

/-- Nonnegativity ($f^{\inf} = 0$) of `layerQuadObj a` when all curvature weights are
nonnegative. -/
theorem layerQuadObj_nonneg {ℓ : ℕ} {d : Fin ℓ → ℕ} {a : (i : Fin ℓ) → Fin (d i) → ℝ}
    (ha : ∀ i j, 0 ≤ a i j)
    (x : PiLp 2 (fun i : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d i)))) :
    0 ≤ layerQuadObj a x := by
  rw [layerQuadObj_def]
  exact Finset.sum_nonneg fun i _ ↦ syntheticQuadObj_nonneg (ha i) (x i)

/-- Positive layer-wise smoothness (`HasLayerSmoothness`) of `layerQuadObj a` with block moduli
$L_i = \max_{j} a_{i, j}$ when every layer dimension is positive and all weights are
strictly positive. -/
theorem hasLayerSmoothness_layerQuadObj {ℓ : ℕ} {d : Fin ℓ → ℕ} [∀ i, NeZero (d i)]
    {a : (i : Fin ℓ) → Fin (d i) → ℝ} (ha : ∀ i j, 0 < a i j) :
    HasLayerSmoothness (fun i : Fin ℓ ↦ Finset.univ.fold max 0 (a i))
      (layerQuadObj a) (layerQuadGrad a) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · let j₀ : Fin (d i) := ⟨0, NeZero.pos (d i)⟩
    exact (ha i j₀).trans_le
      ((Finset.le_fold_max (a i j₀)).2 (Or.inr ⟨j₀, Finset.mem_univ j₀, le_rfl⟩))
  · exact Optimization.isLayerSmooth_of_separable fun i ↦
      hasLipschitzGrad_syntheticQuadObj (fun j ↦ (ha i j).le)

/-- Positive global smoothness (`HasGlobalSmoothness`) of `layerQuadObj a` with global modulus
$L = \max_{i} L_i$ when $\ell \ge 1$, every layer dimension is positive, and all weights are
strictly positive. -/
theorem hasGlobalSmoothness_layerQuadObj {ℓ : ℕ} [NeZero ℓ] {d : Fin ℓ → ℕ} [∀ i, NeZero (d i)]
    {a : (i : Fin ℓ) → Fin (d i) → ℝ} (ha : ∀ i j, 0 < a i j) :
    HasGlobalSmoothness
      (Finset.univ.fold max 0 (fun i : Fin ℓ ↦ Finset.univ.fold max 0 (a i)))
      (layerQuadObj a) (layerQuadGrad a) := by
  let L_layer : Fin ℓ → ℝ := fun i ↦ Finset.univ.fold max 0 (a i)
  have hpos : 0 < Finset.univ.fold max 0 L_layer := by
    let i₀ : Fin ℓ := ⟨0, NeZero.pos ℓ⟩
    let j₀ : Fin (d i₀) := ⟨0, NeZero.pos (d i₀)⟩
    have hLi₀ : 0 < L_layer i₀ := (ha i₀ j₀).trans_le
      ((Finset.le_fold_max (a i₀ j₀)).2 (Or.inr ⟨j₀, Finset.mem_univ j₀, le_rfl⟩))
    exact hLi₀.trans_le
      ((Finset.le_fold_max (L_layer i₀)).2 (Or.inr ⟨i₀, Finset.mem_univ i₀, le_rfl⟩))
  exact ⟨hpos, Optimization.hasLipschitzGrad_of_separable fun i ↦
    hasLipschitzGrad_syntheticQuadObj (fun j ↦ (ha i j).le)⟩

end LayerQuadratic

/-! ### Joint intended-domain non-vacuity and convergence witnesses -/

section IntendedDomainWitnesses

/-- **Joint deterministic intended-domain witness**: on the 2-layer anisotropic synthetic quadratic
objective $f(x_0, x_1) = \frac{1}{2}(x_{0,0}^2 + 2 x_{0,1}^2 + 3 x_{1,0}^2 + 4 x_{1,1}^2)$ over
`PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))` with deterministic Top-1 layer-wise
compression (`Optimization.topKApply (Fin 2) 1`, contraction factor $\alpha = (1/2, 1/2)$),
all hypotheses of `HasLayerSmoothness`, `HasGlobalSmoothness`,
`Optimization.IsDetContractiveCompressor`, `SatisfiesMainStepsize`, and `thm_main_det` are
simultaneously satisfied for an explicit step size $\gamma > 0$, with $f^{\inf} = 0$,
$f(x^0) = 5 > 0$, and the $\mathcal{O}(1/K)$ convergence bound holding for every $K \ge 1$. -/
theorem exists_synthetic_topK_ef21_convergence_witness :
    let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let a : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]
    let L_layer : Fin 2 → ℝ := ![2, 4]
    let L_global : ℝ := 4
    let C : ∀ (_k : ℕ) (i : Fin 2), H₂ i → H₂ i := fun _ _ ↦ Optimization.topKApply (Fin 2) 1
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ζ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → ℝ := ![1, 1]
    let δ : Fin 2 → ℝ := ![1, 1]
    let x0 : PiLp 2 H₂ :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
    let uHat0 : PiLp 2 H₂ := 0
    HasLayerSmoothness L_layer (layerQuadObj a) (layerQuadGrad a) ∧
    HasGlobalSmoothness L_global (layerQuadObj a) (layerQuadGrad a) ∧
    (∀ y : PiLp 2 H₂, 0 ≤ layerQuadObj a y) ∧
    layerQuadObj a x0 = 5 ∧
    (∀ k i, Optimization.IsDetContractiveCompressor (C k i) (α i)) ∧
    ∃ γ : ℝ, 0 < γ ∧ SatisfiesMainStepsize L_layer L_global α ζ w δ γ ∧
      ∀ {K : ℕ}, 1 ≤ K →
        let x := (layerEF21DetIter (layerQuadGrad a) C (fun _ i ↦ γ * w i) x0 uHat0).1
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ i : Fin 2,
          w i * ‖layerQuadGrad a (x k) i‖ ^ 2 ≤
          (2 * (layerQuadObj a x0 - 0)) / (γ * (K : ℝ)) +
            ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
              weightedGradError δ (layerQuadGrad a) x0 uHat0) /
              (minThetaCoeff α ζ * (K : ℝ)) := by
  dsimp only
  let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
  let a : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]
  let L_layer : Fin 2 → ℝ := ![2, 4]
  let L_global : ℝ := 4
  let C : ∀ (_k : ℕ) (i : Fin 2), H₂ i → H₂ i := fun _ _ ↦ Optimization.topKApply (Fin 2) 1
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ζ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let w : Fin 2 → ℝ := ![1, 1]
  let δ : Fin 2 → ℝ := ![1, 1]
  let x0 : PiLp 2 H₂ :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
  let uHat0 : PiLp 2 H₂ := 0
  have ha_pos : ∀ i j, 0 < a i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a]
  have hfold_i : (fun i : Fin 2 ↦ Finset.univ.fold max 0 (a i)) = L_layer := by
    ext i
    fin_cases i
    · refine le_antisymm ?_ ?_
      · rw [Finset.fold_max_le]
        refine ⟨by norm_num [L_layer], fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [a, L_layer]
      · exact (Finset.le_fold_max (2 : ℝ)).2 (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [a]⟩)
    · refine le_antisymm ?_ ?_
      · rw [Finset.fold_max_le]
        refine ⟨by norm_num [L_layer], fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [a, L_layer]
      · exact (Finset.le_fold_max (4 : ℝ)).2 (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [a]⟩)
  have hfold_glob :
      Finset.univ.fold max 0 (fun i : Fin 2 ↦ Finset.univ.fold max 0 (a i)) = L_global := by
    rw [hfold_i]
    refine le_antisymm ?_ ?_
    · rw [Finset.fold_max_le]
      refine ⟨by norm_num [L_global], fun i _ ↦ ?_⟩
      fin_cases i <;> norm_num [L_layer, L_global]
    · exact (Finset.le_fold_max (4 : ℝ)).2
        (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [L_layer]⟩)
  have hL_layer : HasLayerSmoothness L_layer (layerQuadObj a) (layerQuadGrad a) := by
    rw [← hfold_i]
    exact hasLayerSmoothness_layerQuadObj ha_pos
  have hL_global : HasGlobalSmoothness L_global (layerQuadObj a) (layerQuadGrad a) := by
    rw [← hfold_glob]
    exact hasGlobalSmoothness_layerQuadObj ha_pos
  have hf_inf : ∀ y : PiLp 2 H₂, 0 ≤ layerQuadObj a y :=
    layerQuadObj_nonneg (fun i j ↦ (ha_pos i j).le)
  have hfx0 : layerQuadObj a x0 = 5 := by
    simp only [layerQuadObj_def, syntheticQuadObj_def, Fin.sum_univ_two, x0, a]
    norm_num
  have hC : ∀ k i, Optimization.IsDetContractiveCompressor (C k i) (α i) := by
    intro k i
    rw [Optimization.isDetContractiveCompressor_iff]
    intro u
    have htop := Optimization.norm_topKApply_sub_sq_le (ι := Fin 2) (K := 1)
      (by norm_num) (by norm_num) u
    have hratio : Optimization.topKRatio (Fin 2) 1 = 1 / 2 := by
      rw [Optimization.topKRatio_def]
      norm_num
    have hαi : α i = 1 / 2 := by
      fin_cases i <;> norm_num [α]
    rw [hαi, ← hratio]
    exact htop
  have hα_le : ∀ i : Fin 2, α i ≤ 1 := by intro i; fin_cases i <;> norm_num [α]
  have hζ_pos : ∀ i : Fin 2, 0 < ζ i := by intro i; fin_cases i <;> norm_num [ζ]
  have hθ_lt : ∀ i : Fin 2, (1 - α i) * (1 + ζ i) < 1 := by
    intro i; fin_cases i <;> norm_num [α, ζ]
  have hw_pos : ∀ i : Fin 2, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hδ_pos : ∀ i : Fin 2, 0 < δ i := by intro i; fin_cases i <;> norm_num [δ]
  obtain ⟨γ, hγ_pos, hγ⟩ := exists_mainStepsize (L_layer := L_layer) (L_global := L_global)
    (by norm_num [L_global]) hL_layer.pos hw_pos hδ_pos hα_le hζ_pos hθ_lt
  refine ⟨hL_layer, hL_global, hf_inf, hfx0, hC, γ, hγ_pos, hγ, fun hK ↦ ?_⟩
  exact thm_main_det hL_layer hL_global hf_inf hC hα_le hζ_pos hθ_lt hw_pos hδ_pos hγ_pos hγ
    x0 uHat0 hK

/-- **Joint stochastic infinite-product intended-domain witness**: on the 2-layer anisotropic
synthetic quadratic objective with independent fair-coin Bernoulli sparsifiers
`Optimization.bernoulliSparsifier` under `Measure.infinitePi`, all hypotheses of
`thm_main_prod` are simultaneously satisfied and yield the $\mathcal{O}(1/K)$ convergence
guarantee for every $K \ge 1$. -/
theorem exists_synthetic_bernoulli_ef21_prod_witness :
    let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let a : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]
    let L_layer : Fin 2 → ℝ := ![2, 4]
    let L_global : ℝ := 4
    let μ : ℕ × Fin 2 → Measure Bool := fun _ ↦ Optimization.fairCoinMeasure
    let C : ∀ (_k : ℕ) (i : Fin 2), Bool → H₂ i → H₂ i :=
      fun _ _ b u ↦ Optimization.bernoulliSparsifier b u
    let α : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
    let ζ : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
    let w : Fin 2 → ℝ := ![1, 1]
    let δ : Fin 2 → ℝ := ![1, 1]
    let x0 : PiLp 2 H₂ :=
      WithLp.toLp 2 ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
    let uHat0 : PiLp 2 H₂ := 0
    ∃ γ : ℝ, 0 < γ ∧ SatisfiesMainStepsize L_layer L_global α ζ w δ γ ∧
      ∀ {K : ℕ}, 1 ≤ K →
        let C_rand : ∀ (_k : ℕ) (i : Fin 2), ((ℕ × Fin 2) → Bool) → H₂ i → H₂ i :=
          fun k i ω u ↦ C k i (ω (k, i)) u
        let x :=
          (layerEF21Iter (layerQuadGrad a) C_rand (fun _ i ↦ γ * w i)
            (fun _ ↦ x0) (fun _ ↦ uHat0)).1
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∑ i : Fin 2,
          w i * ∫ ω, ‖layerQuadGrad a (x k ω) i‖ ^ 2 ∂(Measure.infinitePi μ) ≤
          (2 * (layerQuadObj a x0 - 0)) / (γ * (K : ℝ)) +
            ((Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w j / δ j)) *
              weightedGradError δ (layerQuadGrad a) x0 uHat0) /
              (minThetaCoeff α ζ * (K : ℝ)) := by
  dsimp only
  let H₂ : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
  let a : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![3, 4]]
  let L_layer : Fin 2 → ℝ := ![2, 4]
  let L_global : ℝ := 4
  let μ : ℕ × Fin 2 → Measure Bool := fun _ ↦ Optimization.fairCoinMeasure
  let C : ∀ (_k : ℕ) (i : Fin 2), Bool → H₂ i → H₂ i :=
    fun _ _ b u ↦ Optimization.bernoulliSparsifier b u
  let α : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let ζ : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let w : Fin 2 → ℝ := ![1, 1]
  let δ : Fin 2 → ℝ := ![1, 1]
  let x0 : PiLp 2 H₂ :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
  let uHat0 : PiLp 2 H₂ := 0
  have ha_pos : ∀ i j, 0 < a i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a]
  have hfold_i : (fun i : Fin 2 ↦ Finset.univ.fold max 0 (a i)) = L_layer := by
    ext i
    fin_cases i
    · refine le_antisymm ?_ ?_
      · rw [Finset.fold_max_le]
        refine ⟨by norm_num [L_layer], fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [a, L_layer]
      · exact (Finset.le_fold_max (2 : ℝ)).2 (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [a]⟩)
    · refine le_antisymm ?_ ?_
      · rw [Finset.fold_max_le]
        refine ⟨by norm_num [L_layer], fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [a, L_layer]
      · exact (Finset.le_fold_max (4 : ℝ)).2 (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [a]⟩)
  have hfold_glob :
      Finset.univ.fold max 0 (fun i : Fin 2 ↦ Finset.univ.fold max 0 (a i)) = L_global := by
    rw [hfold_i]
    refine le_antisymm ?_ ?_
    · rw [Finset.fold_max_le]
      refine ⟨by norm_num [L_global], fun i _ ↦ ?_⟩
      fin_cases i <;> norm_num [L_layer, L_global]
    · exact (Finset.le_fold_max (4 : ℝ)).2
        (Or.inr ⟨1, Finset.mem_univ 1, by norm_num [L_layer]⟩)
  have hL_layer : HasLayerSmoothness L_layer (layerQuadObj a) (layerQuadGrad a) := by
    rw [← hfold_i]
    exact hasLayerSmoothness_layerQuadObj ha_pos
  have hL_global : HasGlobalSmoothness L_global (layerQuadObj a) (layerQuadGrad a) := by
    rw [← hfold_glob]
    exact hasGlobalSmoothness_layerQuadObj ha_pos
  have hf_inf : ∀ y : PiLp 2 H₂, 0 ≤ layerQuadObj a y :=
    layerQuadObj_nonneg (fun i j ↦ (ha_pos i j).le)
  have hC : ∀ k i, Optimization.IsContractiveCompressor (C k i) (μ (k, i)) (α i) := by
    intro k i
    have hαi : α i = 2⁻¹ := by fin_cases i <;> norm_num [α]
    rw [hαi]
    exact Optimization.isContractiveCompressor_bernoulliSparsifier
  have hC_meas : ∀ k i, StronglyMeasurable (Function.uncurry (C k i)) :=
    fun _ _ ↦ Optimization.stronglyMeasurable_uncurry_bernoulliSparsifier
  have hα_le : ∀ i : Fin 2, α i ≤ 1 := by intro i; fin_cases i <;> norm_num [α]
  have hζ_pos : ∀ i : Fin 2, 0 < ζ i := by intro i; fin_cases i <;> norm_num [ζ]
  have hθ_lt : ∀ i : Fin 2, (1 - α i) * (1 + ζ i) < 1 := by
    intro i; fin_cases i <;> norm_num [α, ζ]
  have hw_pos : ∀ i : Fin 2, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hδ_pos : ∀ i : Fin 2, 0 < δ i := by intro i; fin_cases i <;> norm_num [δ]
  obtain ⟨γ, hγ_pos, hγ⟩ := exists_mainStepsize (L_layer := L_layer) (L_global := L_global)
    (by norm_num [L_global]) hL_layer.pos hw_pos hδ_pos hα_le hζ_pos hθ_lt
  refine ⟨γ, hγ_pos, hγ, fun hK ↦ ?_⟩
  exact thm_main_prod μ hL_layer hL_global hf_inf hC hC_meas hα_le hζ_pos hθ_lt hw_pos hδ_pos
    hγ_pos hγ x0 uHat0 hK

/-- Single-worker Kimad specialization to the synthetic quadratic objective: with $M = 1$,
$w_0 = 1$, $f_0 = \mathrm{syntheticQuadObj}\ a$, $A_0^{\mathrm{update}}(k, x) =
\mathrm{syntheticQuadGrad}\ a\ x$, and identity downlink compression, `kimadIter` matches
`distributedObjective` with value `syntheticQuadObj a` and satisfies the exact EF21 recurrence. -/
theorem single_worker_kimad_synthetic_eq_ef21 {d : ℕ} (a : Fin d → ℝ)
    (A_compress : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin 1 → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (x0 u0 : EuclideanSpace ℝ (Fin d))
    (hdown : ∀ (k : ℕ) (x xHat : EuclideanSpace ℝ (Fin d)), A_compress x xHat (B_down k) t = id) :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let A_update : Fin 1 → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ _ x ↦ syntheticQuadGrad a x
    let s₀ := KimadState.init x0 0 (fun _ : Fin 1 ↦ u0)
    let s := kimadIter w A_update A_compress B_down B_up t γ s₀
    (∀ x, distributedObjective w (fun _ ↦ syntheticQuadObj a) x = syntheticQuadObj a x) ∧
    (s 0).updateEstServer 0 = u0 ∧
    ∀ k : ℕ,
      (s (k + 1)).model = (s k).model - γ k • (s (k + 1)).updateEstServer 0 ∧
      (s (k + 2)).updateEstServer 0 =
        (s (k + 1)).updateEstServer 0 +
          A_compress (syntheticQuadGrad a (s (k + 1)).model) ((s (k + 1)).updateEstServer 0)
            (B_up (k + 1) 0) t
            (syntheticQuadGrad a (s (k + 1)).model - (s (k + 1)).updateEstServer 0) := by
  dsimp only
  have hobj :
      ∀ x, distributedObjective (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ syntheticQuadObj a) x =
        syntheticQuadObj a x := by
    intro x
    rw [distributedObjective_def, Fin.sum_univ_one, one_mul]
  have hef := kimadIter_single_worker_ef21 (fun _ : Fin 1 ↦ (1 : ℝ)) rfl
    (fun _ _ x ↦ syntheticQuadGrad a x) (syntheticQuadGrad a) (fun _ _ ↦ rfl)
    A_compress B_down B_up t γ (KimadState.init x0 0 (fun _ : Fin 1 ↦ u0)) u0 rfl rfl rfl hdown
  exact ⟨hobj, hef.1, hef.2.2⟩

end IntendedDomainWitnesses

end Papers.arxiv_2312_08053

end
