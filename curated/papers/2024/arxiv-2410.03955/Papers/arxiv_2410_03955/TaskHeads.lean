module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Matrix.Frobenius
public import Papers.arxiv_2410_03955.GramEigenvalues

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Expanded Parameter Spaces, Block Fréchet Calculus, and Regularity Improvement

This module formalizes the base and expanded Hilbert parameter spaces equipped with the canonical
Frobenius matrix inner product from `TauCeti.Analysis.Matrix.Frobenius`, exact block Fréchet
gradients of the lifted retention constraints $\hat{h}_k(W, u, \mathbf{U}, \mathbf{V}) =
h_k(W + U_k V_k^\top, u)$ and expanded quadratic penalty, and both the stronger additive sum form
and the main-text minimum form of Lemma 4 together with induced
`TauCeti.IsPolyakLojasiewicz` improvements from `arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.BaseHeadSpace`, `Papers.arxiv_2410_03955.LowRankBank`,
  `Papers.arxiv_2410_03955.ExpandedHeadSpace`, `Papers.arxiv_2410_03955.mkBaseHead`,
  `Papers.arxiv_2410_03955.mkExpandedHead`, `Papers.arxiv_2410_03955.taskShiftedPoint`,
  `Papers.arxiv_2410_03955.expandedTaskConstraint`,
  `Papers.arxiv_2410_03955.baseConstraintGrad`,
  `Papers.arxiv_2410_03955.expandedConstraintGrad`,
  `Papers.arxiv_2410_03955.baseHeadDualCLM`, `Papers.arxiv_2410_03955.expandedHeadDualCLM`,
  `Papers.arxiv_2410_03955.norm_expandedHeadSpace_sq`: base and expanded head parameter Hilbert
  spaces over canonical `Matrix` with `Matrix.Norms.Frobenius`.
* `Papers.arxiv_2410_03955.hasFDerivAt_expandedTaskConstraint`,
  `Papers.arxiv_2410_03955.hasFDerivAt_baseHeadDualCLM_iff_innerSL`,
  `Papers.arxiv_2410_03955.hasFDerivAt_expandedHeadDualCLM_iff_innerSL`,
  `Papers.arxiv_2410_03955.hasFDerivAt_expandedTaskConstraint_innerSL`,
  `Papers.arxiv_2410_03955.hasFDerivAt_quadPenaltyTerm_expanded`: exact block Fréchet
  derivatives of $\hat{h}_k$ and the expanded quadratic penalty, plus `innerSL ℝ` bridges.
* `Papers.arxiv_2410_03955.norm_jacobianLinComb_expandedConstraintGrad_sq`,
  `Papers.arxiv_2410_03955.minGramEigenvalue_add_inf_add_inf_le_expanded`,
  `Papers.arxiv_2410_03955.minGramEigenvalue_add_max_inf_le_expanded`,
  `Papers.arxiv_2410_03955.minGramEigenvalue_add_inf_min_le_expanded`,
  `Papers.arxiv_2410_03955.lemma4_expandedTaskConstraint_regularity`,
  `Papers.arxiv_2410_03955.polyak_lojasiewicz_expanded_quadPenaltyTerm_add_inf`,
  `Papers.arxiv_2410_03955.polyak_lojasiewicz_expanded_quadPenaltyTerm_inf_min`,
  `Papers.arxiv_2410_03955.isPolyakLojasiewicz_expanded_quadPenaltyTerm_of_minGramEigenvalue_ge`:
  regularity eigenvalue and `TauCeti.IsPolyakLojasiewicz` improvements under $U_k V_k^\top = 0$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * `\label{thm:regularity}` and `\label{sec:regularity}` (lines 906--919, 1495--1559):
    `BaseHeadSpace`, `LowRankBank`, `ExpandedHeadSpace`, `expandedTaskConstraint`,
    `baseConstraintGrad`, `expandedConstraintGrad`, `hasFDerivAt_expandedTaskConstraint`,
    `norm_jacobianLinComb_expandedConstraintGrad_sq`,
    `minGramEigenvalue_add_inf_add_inf_le_expanded`,
    `minGramEigenvalue_add_max_inf_le_expanded`,
    `minGramEigenvalue_add_inf_min_le_expanded`,
    `lemma4_expandedTaskConstraint_regularity`,
    `polyak_lojasiewicz_expanded_quadPenaltyTerm_add_inf`,
    `polyak_lojasiewicz_expanded_quadPenaltyTerm_inf_min`,
    `isPolyakLojasiewicz_expanded_quadPenaltyTerm_of_minGramEigenvalue_ge`.

## Formalization notes

* The proof in `\label{sec:regularity}` (lines 1554--1555) establishes the stronger additive lower
  bound $\lambda_{\min} + \min_k \|\nabla_W h_k(w) V_k\|_F^2 +
  \min_k \|\nabla_W h_k(w)^\top U_k\|_F^2$ (`minGramEigenvalue_add_inf_add_inf_le_expanded`),
  which implies both the max-of-minima form (`minGramEigenvalue_add_max_inf_le_expanded`) and the
  main-text minimum statement (`minGramEigenvalue_add_inf_min_le_expanded`,
  `lemma4_expandedTaskConstraint_regularity`).
* See `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open Real
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Expanded Parameter Spaces and Block Fréchet Calculus -/

section ParameterSpaceDefs

variable {UBack : Type*} {m d₂ d₁ r : ℕ}

/-- Base text-encoder parameter space $w = (W, u)$ combining the shared head matrix
$W \in \mathbb{R}^{d_2 \times d_1}$ (under the canonical Frobenius inner product) and the backbone
parameter $u \in \mathrm{UBack}$ via the Hilbert $L^2$ product `WithLp 2`. -/
abbrev BaseHeadSpace (d₂ d₁ : ℕ) (UBack : Type*) :=
  WithLp 2 (Matrix (Fin d₂) (Fin d₁) ℝ × UBack)

/-- Tuple of $m$ task-specific factor matrices $\mathbb{R}^{d \times r}$ equipped with the $L^2$
sum of canonical Frobenius inner products `PiLp 2`. -/
abbrev LowRankBank (m d r : ℕ) :=
  PiLp 2 (fun _ : Fin m ↦ Matrix (Fin d) (Fin r) ℝ)

/-- Expanded parameter space $\hat{w} = ((W, u), (\mathbf{U}, \mathbf{V}))$ combining the base
parameters $(W, u)$ with the task-specific low-rank factor banks
$\mathbf{U} = (U_1, \dots, U_m)$ and $\mathbf{V} = (V_1, \dots, V_m)$. -/
abbrev ExpandedHeadSpace (m d₂ d₁ r : ℕ) (UBack : Type*) :=
  WithLp 2 (BaseHeadSpace d₂ d₁ UBack × WithLp 2 (LowRankBank m d₂ r × LowRankBank m d₁ r))

/-- Constructor bundling $(W, u)$ into `BaseHeadSpace d₂ d₁ UBack`. -/
def mkBaseHead (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack) : BaseHeadSpace d₂ d₁ UBack :=
  WithLp.toLp 2 (W, u)

theorem mkBaseHead_fst (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack) :
    (mkBaseHead W u).ofLp.1 = W := by rfl

theorem mkBaseHead_snd (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack) :
    (mkBaseHead W u).ofLp.2 = u := by rfl

/-- Constructor bundling $(W, u, \mathbf{U}, \mathbf{V})$ into
`ExpandedHeadSpace m d₂ d₁ r UBack`. -/
def mkExpandedHead (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    (U : Fin m → Matrix (Fin d₂) (Fin r) ℝ) (V : Fin m → Matrix (Fin d₁) (Fin r) ℝ) :
    ExpandedHeadSpace m d₂ d₁ r UBack :=
  WithLp.toLp 2 (mkBaseHead W u, WithLp.toLp 2 (WithLp.toLp 2 U, WithLp.toLp 2 V))

theorem mkExpandedHead_base (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    (U : Fin m → Matrix (Fin d₂) (Fin r) ℝ) (V : Fin m → Matrix (Fin d₁) (Fin r) ℝ) :
    (mkExpandedHead W u U V).ofLp.1 = mkBaseHead W u := by rfl

theorem mkExpandedHead_uBank (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    (U : Fin m → Matrix (Fin d₂) (Fin r) ℝ) (V : Fin m → Matrix (Fin d₁) (Fin r) ℝ)
    (k : Fin m) :
    (mkExpandedHead W u U V).ofLp.2.ofLp.1.ofLp k = U k := by rfl

theorem mkExpandedHead_vBank (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    (U : Fin m → Matrix (Fin d₂) (Fin r) ℝ) (V : Fin m → Matrix (Fin d₁) (Fin r) ℝ)
    (k : Fin m) :
    (mkExpandedHead W u U V).ofLp.2.ofLp.2.ofLp k = V k := by rfl

/-- Task-$k$ effective base parameter $(W + U_k V_k^\top, u)$ extracted from an expanded parameter
$\hat{w} = (W, u, \mathbf{U}, \mathbf{V})$. -/
def taskShiftedPoint (k : Fin m) (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    BaseHeadSpace d₂ d₁ UBack :=
  mkBaseHead
    (taskHeadMatrix wHat.ofLp.1.ofLp.1 (wHat.ofLp.2.ofLp.1.ofLp k) (wHat.ofLp.2.ofLp.2.ofLp k))
    wHat.ofLp.1.ofLp.2

@[simp]
theorem taskShiftedPoint_mkExpandedHead (k : Fin m) (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    (U : Fin m → Matrix (Fin d₂) (Fin r) ℝ) (V : Fin m → Matrix (Fin d₁) (Fin r) ℝ) :
    taskShiftedPoint k (mkExpandedHead W u U V) = mkBaseHead (taskHeadMatrix W (U k) (V k)) u :=
  by rfl

/-- Lifted task-$k$ retention constraint $\hat{h}_k(W, u, \mathbf{U}, \mathbf{V}) =
h_k(W + U_k V_k^\top, u)$ on `ExpandedHeadSpace`. -/
def expandedTaskConstraint (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ) (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) : ℝ :=
  h k (taskShiftedPoint k wHat)

theorem expandedTaskConstraint_def (r : ℕ) (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ)
    (k : Fin m) :
    expandedTaskConstraint (r := r) h k = fun wHat ↦ h k (taskShiftedPoint k wHat) := by rfl

@[simp]
theorem expandedTaskConstraint_apply (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ) (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    expandedTaskConstraint h k wHat = h k (taskShiftedPoint k wHat) := by rfl

/-- Under $U_k V_k^\top = 0$, the lifted constraint $\hat{h}_k(\hat{w})$ coincides with the base
constraint $h_k(W, u)$. -/
theorem expandedTaskConstraint_eq_of_mul_transpose_eq_zero
    (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ) (k : Fin m) (W : Matrix (Fin d₂) (Fin d₁) ℝ)
    (u : UBack) {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ}
    {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ} (hUV : U k * (V k)ᵀ = 0) :
    expandedTaskConstraint h k (mkExpandedHead W u U V) = h k (mkBaseHead W u) := by
  rw [expandedTaskConstraint_apply, taskShiftedPoint_mkExpandedHead,
    taskHeadMatrix_eq_of_mul_transpose_eq_zero W hUV]

/-- Block Riesz gradient $\nabla h_k(w) = (\nabla_W h_k(w), \nabla_u h_k(w))$ on
`BaseHeadSpace d₂ d₁ UBack`. -/
def baseConstraintGrad (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack) (k : Fin m)
    (w : BaseHeadSpace d₂ d₁ UBack) : BaseHeadSpace d₂ d₁ UBack :=
  mkBaseHead (gradW k w) (gradU k w)

@[simp]
theorem baseConstraintGrad_apply
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack) (k : Fin m)
    (w : BaseHeadSpace d₂ d₁ UBack) :
    baseConstraintGrad gradW gradU k w = mkBaseHead (gradW k w) (gradU k w) := by rfl

/-- Block Riesz gradient $\nabla \hat{h}_k(\hat{w})$ on `ExpandedHeadSpace`, whose $\mathbf{U}$-
and $\mathbf{V}$-components vanish outside block `k` and equal $\nabla_W h_k(W + U_k V_k^\top, u)
V_k$ and $\nabla_W h_k(W + U_k V_k^\top, u)^\top U_k$ on block `k`. -/
def expandedConstraintGrad
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack) (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) : ExpandedHeadSpace m d₂ d₁ r UBack :=
  let wShift := taskShiftedPoint k wHat
  let Uk := wHat.ofLp.2.ofLp.1.ofLp k
  let Vk := wHat.ofLp.2.ofLp.2.ofLp k
  mkExpandedHead (gradW k wShift) (gradU k wShift)
    (fun j ↦ if j = k then gradW k wShift * Vk else 0)
    (fun j ↦ if j = k then (gradW k wShift)ᵀ * Uk else 0)

theorem expandedConstraintGrad_def
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack) (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    expandedConstraintGrad gradW gradU k wHat =
      mkExpandedHead (gradW k (taskShiftedPoint k wHat)) (gradU k (taskShiftedPoint k wHat))
        (fun j ↦ if j = k then
          gradW k (taskShiftedPoint k wHat) * wHat.ofLp.2.ofLp.2.ofLp k else 0)
        (fun j ↦ if j = k then
          (gradW k (taskShiftedPoint k wHat))ᵀ * wHat.ofLp.2.ofLp.1.ofLp k else 0) :=
  by rfl

end ParameterSpaceDefs

section ExpandedGradientCalculus

variable {UBack : Type*} [NormedAddCommGroup UBack] [InnerProductSpace ℝ UBack]
variable {m d₂ d₁ r : ℕ}

private lemma matrix_real_inner_smul_right {a b : ℕ} (c : ℝ)
    (G Δ : Matrix (Fin a) (Fin b) ℝ) :
    ⟪G, c • Δ⟫_ℝ = c * ⟪G, Δ⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Continuous linear functional `δ ↦ ⟪g, δ⟫_ℝ` on `BaseHeadSpace d₂ d₁ UBack` over
`WithLp.instModule`, bridging `Matrix.frobeniusInnerProductSpace` with `Matrix.module`. -/
noncomputable def baseHeadDualCLM (g : BaseHeadSpace d₂ d₁ UBack) :
    BaseHeadSpace d₂ d₁ UBack →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ ⟪g, δ⟫_ℝ
      map_add' := fun δ₁ δ₂ ↦ by simp only [WithLp.prod_inner_apply, inner_add_right]
      map_smul' := fun c δ ↦ by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul, Prod.smul_fst,
          Prod.smul_snd, matrix_real_inner_smul_right, real_inner_smul_right, RingHom.id_apply]
        ring }
    ‖g‖
    fun δ ↦ by
      change ‖⟪g, δ⟫_ℝ‖ ≤ ‖g‖ * ‖δ‖
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm g δ

@[simp]
theorem baseHeadDualCLM_apply (g δ : BaseHeadSpace d₂ d₁ UBack) :
    baseHeadDualCLM g δ = ⟪g, δ⟫_ℝ := by rfl

/-- Continuous linear functional `δ ↦ ⟪g, δ⟫_ℝ` on `ExpandedHeadSpace m d₂ d₁ r UBack` over
`WithLp.instModule`, bridging `Matrix.frobeniusInnerProductSpace` with `Matrix.module`. -/
noncomputable def expandedHeadDualCLM (g : ExpandedHeadSpace m d₂ d₁ r UBack) :
    ExpandedHeadSpace m d₂ d₁ r UBack →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun δ ↦ ⟪g, δ⟫_ℝ
      map_add' := fun δ₁ δ₂ ↦ by
        simp only [WithLp.prod_inner_apply, PiLp.inner_apply, inner_add_right]
      map_smul' := fun c δ ↦ by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
          PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          matrix_real_inner_smul_right, real_inner_smul_right, ← Finset.mul_sum,
          RingHom.id_apply]
        ring }
    ‖g‖
    fun δ ↦ by
      change ‖⟪g, δ⟫_ℝ‖ ≤ ‖g‖ * ‖δ‖
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm g δ

@[simp]
theorem expandedHeadDualCLM_apply (g δ : ExpandedHeadSpace m d₂ d₁ r UBack) :
    expandedHeadDualCLM g δ = ⟪g, δ⟫_ℝ := by rfl

private lemma withLp_ext {A : Type*} {x y : WithLp 2 A} (h : x.ofLp = y.ofLp) : x = y :=
  WithLp.ofLp_injective 2 h

private lemma norm_withLp_prod_sq {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (p : WithLp 2 (A × B)) :
    ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma norm_piLp_sq {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)] (x : PiLp 2 F) :
    ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x.ofLp i)

/-- Squared Hilbert norm decomposition on `ExpandedHeadSpace`. -/
theorem norm_expandedHeadSpace_sq (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    ‖wHat‖ ^ 2 = ‖wHat.ofLp.1‖ ^ 2 + (∑ k : Fin m, ‖wHat.ofLp.2.ofLp.1.ofLp k‖ ^ 2) +
      ∑ k : Fin m, ‖wHat.ofLp.2.ofLp.2.ofLp k‖ ^ 2 := by
  rw [norm_withLp_prod_sq wHat, norm_withLp_prod_sq wHat.ofLp.2, norm_piLp_sq, norm_piLp_sq]; ring

private lemma frob_inner_mul_transpose_right (G : Matrix (Fin d₂) (Fin d₁) ℝ)
    (A : Matrix (Fin d₂) (Fin r) ℝ) (B : Matrix (Fin d₁) (Fin r) ℝ) :
    ⟪G, A * Bᵀ⟫_ℝ = ⟪G * B, A⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  rw [← Matrix.mul_assoc Gᵀ A Bᵀ, Matrix.trace_mul_comm (Gᵀ * A) Bᵀ, ← Matrix.mul_assoc Bᵀ Gᵀ A]

private lemma frob_inner_mul_transpose_left (G : Matrix (Fin d₂) (Fin d₁) ℝ)
    (A : Matrix (Fin d₂) (Fin r) ℝ) (B : Matrix (Fin d₁) (Fin r) ℝ) :
    ⟪G, A * Bᵀ⟫_ℝ = ⟪Gᵀ * A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [← Matrix.trace_transpose (Gᵀ * (A * Bᵀ)), Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.trace_mul_comm (B * Aᵀ) G,
    ← Matrix.mul_assoc G B Aᵀ, Matrix.trace_mul_comm (G * B) Aᵀ, ← Matrix.mul_assoc Aᵀ G B]

private lemma norm_comp_le_expanded (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) (k : Fin m) :
    ‖wHat.ofLp.1.ofLp.1‖ ≤ ‖wHat‖ ∧ ‖wHat.ofLp.1.ofLp.2‖ ≤ ‖wHat‖ ∧
      ‖wHat.ofLp.2.ofLp.1.ofLp k‖ ≤ ‖wHat‖ ∧ ‖wHat.ofLp.2.ofLp.2.ofLp k‖ ≤ ‖wHat‖ := by
  have hexp := norm_expandedHeadSpace_sq wHat
  have hbase := norm_withLp_prod_sq wHat.ofLp.1
  have hu_le : ‖wHat.ofLp.2.ofLp.1.ofLp k‖ ^ 2 ≤ ∑ j : Fin m, ‖wHat.ofLp.2.ofLp.1.ofLp j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖wHat.ofLp.2.ofLp.1.ofLp j‖) (Finset.mem_univ k)
  have hv_le : ‖wHat.ofLp.2.ofLp.2.ofLp k‖ ^ 2 ≤ ∑ j : Fin m, ‖wHat.ofLp.2.ofLp.2.ofLp j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖wHat.ofLp.2.ofLp.2.ofLp j‖) (Finset.mem_univ k)
  have hsum_u : 0 ≤ ∑ j : Fin m, ‖wHat.ofLp.2.ofLp.1.ofLp j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖wHat.ofLp.2.ofLp.1.ofLp j‖
  have hsum_v : 0 ≤ ∑ j : Fin m, ‖wHat.ofLp.2.ofLp.2.ofLp j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖wHat.ofLp.2.ofLp.2.ofLp j‖
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖wHat.ofLp.1.ofLp.2‖]),
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖wHat.ofLp.1.ofLp.1‖]),
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖wHat.ofLp.1‖]),
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖wHat.ofLp.1‖])⟩

private noncomputable def taskShiftedPointFDeriv (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    ExpandedHeadSpace m d₂ d₁ r UBack →L[ℝ] BaseHeadSpace d₂ d₁ UBack :=
  let Uk := wHat.ofLp.2.ofLp.1.ofLp k
  let Vk := wHat.ofLp.2.ofLp.2.ofLp k
  let lin : ExpandedHeadSpace m d₂ d₁ r UBack →ₗ[ℝ] BaseHeadSpace d₂ d₁ UBack :=
    { toFun := fun δ ↦ mkBaseHead
        (δ.ofLp.1.ofLp.1 + δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ + Uk * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ)
        δ.ofLp.1.ofLp.2
      map_add' := fun δ₁ δ₂ ↦ by
        apply withLp_ext; ext : 1
        · simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, mkBaseHead_fst,
            Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
          abel
        · rfl
      map_smul' := fun c δ ↦ by
        apply withLp_ext; ext : 1
        · simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
            RingHom.id_apply, mkBaseHead_fst, Matrix.smul_mul, Matrix.transpose_smul,
            Matrix.mul_smul, smul_add]
        · rfl }
  lin.mkContinuous (2 + ‖Vk‖ + ‖Uk‖) fun δ ↦ by
    obtain ⟨_, hu, hdU, hdV⟩ := norm_comp_le_expanded δ k
    have h1 : ‖δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ‖ ≤ ‖Vk‖ * ‖δ‖ :=
      ((Matrix.frobenius_norm_mul (δ.ofLp.2.ofLp.1.ofLp k) Vkᵀ).trans_eq
        (by rw [Matrix.frobenius_norm_transpose, mul_comm])).trans
        (mul_le_mul_of_nonneg_left hdU (norm_nonneg _))
    have h2 : ‖Uk * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ‖ ≤ ‖Uk‖ * ‖δ‖ :=
      ((Matrix.frobenius_norm_mul Uk (δ.ofLp.2.ofLp.2.ofLp k)ᵀ).trans_eq
        (by rw [Matrix.frobenius_norm_transpose])).trans
        (mul_le_mul_of_nonneg_left hdV (norm_nonneg _))
    have hfst : ‖δ.ofLp.1.ofLp.1 + δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ +
        Uk * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ‖ ≤ (1 + ‖Vk‖ + ‖Uk‖) * ‖δ‖ := by
      linarith [norm_add_le (δ.ofLp.1.ofLp.1 + δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ)
        (Uk * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ),
        norm_add_le δ.ofLp.1.ofLp.1 (δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ)]
    set M := mkBaseHead
      (δ.ofLp.1.ofLp.1 + δ.ofLp.2.ofLp.1.ofLp k * Vkᵀ + Uk * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ)
      δ.ofLp.1.ofLp.2
    have hM_sq := norm_withLp_prod_sq M
    have hM_le : ‖M‖ ≤ ‖M.ofLp.1‖ + ‖M.ofLp.2‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by nlinarith [norm_nonneg M.ofLp.1, norm_nonneg M.ofLp.2])
    calc ‖lin δ‖ = ‖M‖ := rfl
      _ ≤ ‖M.ofLp.1‖ + ‖M.ofLp.2‖ := hM_le
      _ ≤ (1 + ‖Vk‖ + ‖Uk‖) * ‖δ‖ + ‖δ‖ := add_le_add hfst hu
      _ = (2 + ‖Vk‖ + ‖Uk‖) * ‖δ‖ := by ring

private lemma taskShiftedPointFDeriv_apply (k : Fin m)
    (wHat δ : ExpandedHeadSpace m d₂ d₁ r UBack) :
    taskShiftedPointFDeriv k wHat δ = mkBaseHead
      (δ.ofLp.1.ofLp.1 + δ.ofLp.2.ofLp.1.ofLp k * (wHat.ofLp.2.ofLp.2.ofLp k)ᵀ +
        wHat.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ)
      δ.ofLp.1.ofLp.2 := rfl

private lemma hasFDerivAt_taskShiftedPoint (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    HasFDerivAt (taskShiftedPoint k) (taskShiftedPointFDeriv k wHat) wHat := by
  refine (hasFDerivAt_iff_isLittleO_nhds_zero (f := taskShiftedPoint k)
    (f' := taskShiftedPointFDeriv k wHat) (x := wHat)).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ExpandedHeadSpace m d₂ d₁ r UBack) hc] with δ hδ
  rw [Metric.mem_ball, dist_zero_right] at hδ
  have hrem : taskShiftedPoint k (wHat + δ) - taskShiftedPoint k wHat -
      taskShiftedPointFDeriv k wHat δ =
      mkBaseHead (δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ) 0 := by
    apply withLp_ext; ext : 1
    · simp only [WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
        PiLp.add_apply, taskShiftedPoint, taskHeadMatrix_def, taskShiftedPointFDeriv_apply,
        mkBaseHead_fst, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
      abel
    · simp only [WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
        taskShiftedPoint, taskShiftedPointFDeriv_apply, mkBaseHead_snd]
      abel
  have hnorm_mk : ‖mkBaseHead
      (δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ) (0 : UBack)‖ =
      ‖δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ‖ := by
    have hsq := norm_withLp_prod_sq (mkBaseHead
      (δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ) (0 : UBack))
    simp only [mkBaseHead_fst, mkBaseHead_snd, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  obtain ⟨_, _, hdU, hdV⟩ := norm_comp_le_expanded δ k
  calc ‖taskShiftedPoint k (wHat + δ) - taskShiftedPoint k wHat -
          taskShiftedPointFDeriv k wHat δ‖
      = ‖mkBaseHead (δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ) (0 : UBack)‖ :=
        congrArg norm hrem
    _ = ‖δ.ofLp.2.ofLp.1.ofLp k * (δ.ofLp.2.ofLp.2.ofLp k)ᵀ‖ := hnorm_mk
    _ ≤ ‖δ.ofLp.2.ofLp.1.ofLp k‖ * ‖(δ.ofLp.2.ofLp.2.ofLp k)ᵀ‖ := Matrix.frobenius_norm_mul _ _
    _ = ‖δ.ofLp.2.ofLp.1.ofLp k‖ * ‖δ.ofLp.2.ofLp.2.ofLp k‖ := by
        rw [Matrix.frobenius_norm_transpose]
    _ ≤ ‖δ‖ * ‖δ‖ := mul_le_mul hdU hdV (norm_nonneg _) (norm_nonneg _)
    _ ≤ c * ‖δ‖ := mul_le_mul_of_nonneg_right hδ.le (norm_nonneg _)

/-- Exact Fréchet derivative of the lifted constraint $\hat{h}_k(W, u, \mathbf{U}, \mathbf{V}) =
h_k(W + U_k V_k^\top, u)$: if $h_k$ is Fréchet differentiable at $(W + U_k V_k^\top, u)$ with Riesz
gradient `baseConstraintGrad gradW gradU k`, then `expandedTaskConstraint h k` is Fréchet
differentiable at $\hat{w}$ with Riesz gradient `expandedConstraintGrad gradW gradU k wHat`. -/
theorem hasFDerivAt_expandedTaskConstraint {h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ}
    {gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ}
    {gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack} (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack)
    (hd : HasFDerivAt (h k)
      (baseHeadDualCLM (baseConstraintGrad gradW gradU k (taskShiftedPoint k wHat)))
      (taskShiftedPoint k wHat)) :
    HasFDerivAt (expandedTaskConstraint h k)
      (expandedHeadDualCLM (expandedConstraintGrad gradW gradU k wHat)) wHat := by
  have hcomp := hd.comp wHat (hasFDerivAt_taskShiftedPoint k wHat)
  have hfn : (h k ∘ taskShiftedPoint (r := r) k) = expandedTaskConstraint (r := r) h k := rfl
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro δ
  change baseHeadDualCLM (baseConstraintGrad gradW gradU k (taskShiftedPoint k wHat))
      (taskShiftedPointFDeriv k wHat δ) =
    expandedHeadDualCLM (expandedConstraintGrad gradW gradU k wHat) δ
  rw [baseHeadDualCLM_apply, expandedHeadDualCLM_apply, baseConstraintGrad_apply,
    expandedConstraintGrad_def, taskShiftedPointFDeriv_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [mkExpandedHead_base, mkBaseHead_fst, mkBaseHead_snd, mkExpandedHead_uBank,
    mkExpandedHead_vBank]
  set G := gradW k (taskShiftedPoint k wHat)
  set Uk := wHat.ofLp.2.ofLp.1.ofLp k
  set Vk := wHat.ofLp.2.ofLp.2.ofLp k
  have hsum_u : (∑ j : Fin m,
      ⟪if j = k then G * Vk else 0, δ.ofLp.2.ofLp.1.ofLp j⟫_ℝ) =
      ⟪G * Vk, δ.ofLp.2.ofLp.1.ofLp k⟫_ℝ := by
    have : ∀ j : Fin m, ⟪if j = k then G * Vk else 0, δ.ofLp.2.ofLp.1.ofLp j⟫_ℝ =
        if j = k then ⟪G * Vk, δ.ofLp.2.ofLp.1.ofLp j⟫_ℝ else 0 := fun j ↦ by
      split_ifs with hjk <;> simp [inner_zero_left]
    simp_rw [this]
    simp
  have hsum_v : (∑ j : Fin m,
      ⟪if j = k then Gᵀ * Uk else 0, δ.ofLp.2.ofLp.2.ofLp j⟫_ℝ) =
      ⟪Gᵀ * Uk, δ.ofLp.2.ofLp.2.ofLp k⟫_ℝ := by
    have : ∀ j : Fin m, ⟪if j = k then Gᵀ * Uk else 0, δ.ofLp.2.ofLp.2.ofLp j⟫_ℝ =
        if j = k then ⟪Gᵀ * Uk, δ.ofLp.2.ofLp.2.ofLp j⟫_ℝ else 0 := fun j ↦ by
      split_ifs with hjk <;> simp [inner_zero_left]
    simp_rw [this]
    simp
  rw [hsum_u, hsum_v, inner_add_right, inner_add_right,
    frob_inner_mul_transpose_right, frob_inner_mul_transpose_left]
  ring

private lemma hasFDerivAt_dualCLM_iff_innerSL {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (instI : InnerProductSpace ℝ E) (f : E → ℝ) (f' : E →L[ℝ] ℝ)
    (g w : E) (happly : ∀ v, f' v = @inner ℝ E instI.toInner g v) :
    HasFDerivAt f f' w ↔
      @HasFDerivAt ℝ _ E _ instI.toNormedSpace.toModule _ ℝ _ _ _
        f (@innerSL ℝ E _ _ instI g) w := by
  have heq : (fun x' ↦ ‖x' - w‖⁻¹ * ‖f x' - f w - f' (x' - w)‖) =
      fun x' ↦ ‖x' - w‖⁻¹ * ‖f x' - f w - (@innerSL ℝ E _ _ instI g) (x' - w)‖ := by
    ext x'; rw [happly, innerSL_apply_apply]
  constructor
  · intro h
    exact (@hasFDerivAt_iff_tendsto ℝ _ E _ instI.toNormedSpace ℝ _ _ f
      (@innerSL ℝ E _ _ instI g) w).mpr (heq ▸ (hasFDerivAt_iff_tendsto).mp h)
  · intro h
    exact (hasFDerivAt_iff_tendsto).mpr (heq.symm ▸
      (@hasFDerivAt_iff_tendsto ℝ _ E _ instI.toNormedSpace ℝ _ _ f
        (@innerSL ℝ E _ _ instI g) w).mp h)

/-- Bridge between `baseHeadDualCLM` (under `WithLp.instProdNormedSpace`) and `innerSL ℝ`
(under `WithLp.instProdInnerProductSpace.toNormedSpace`) for `HasFDerivAt` on `BaseHeadSpace`. -/
theorem hasFDerivAt_baseHeadDualCLM_iff_innerSL (f : BaseHeadSpace d₂ d₁ UBack → ℝ)
    (g w : BaseHeadSpace d₂ d₁ UBack) :
    HasFDerivAt f (baseHeadDualCLM g) w ↔
      let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
      @HasFDerivAt ℝ _ (BaseHeadSpace d₂ d₁ UBack) _
        instI.toNormedSpace.toModule _ ℝ _ _ _
        f (@innerSL ℝ (BaseHeadSpace d₂ d₁ UBack) _ _ instI g) w :=
  hasFDerivAt_dualCLM_iff_innerSL inferInstance f (baseHeadDualCLM g) g w
    (baseHeadDualCLM_apply g)

/-- Bridge between `expandedHeadDualCLM` (under `WithLp.instProdNormedSpace`) and `innerSL ℝ`
(under `WithLp.instProdInnerProductSpace.toNormedSpace`) for `HasFDerivAt` on
`ExpandedHeadSpace`. -/
theorem hasFDerivAt_expandedHeadDualCLM_iff_innerSL
    (f : ExpandedHeadSpace m d₂ d₁ r UBack → ℝ)
    (g wHat : ExpandedHeadSpace m d₂ d₁ r UBack) :
    HasFDerivAt f (expandedHeadDualCLM g) wHat ↔
      let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
      @HasFDerivAt ℝ _ (ExpandedHeadSpace m d₂ d₁ r UBack) _
        instI.toNormedSpace.toModule _ ℝ _ _ _
        f (@innerSL ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) _ _ instI g) wHat :=
  hasFDerivAt_dualCLM_iff_innerSL inferInstance f (expandedHeadDualCLM g) g wHat
    (expandedHeadDualCLM_apply g)

/-- `innerSL ℝ` formulation of `hasFDerivAt_expandedTaskConstraint` compatible with
`TauCeti.HasLipschitzGrad`. -/
theorem hasFDerivAt_expandedTaskConstraint_innerSL
    {h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ}
    {gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ}
    {gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack} (k : Fin m)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack)
    (hd : let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
      @HasFDerivAt ℝ _ (BaseHeadSpace d₂ d₁ UBack) _
        instI.toNormedSpace.toModule _ ℝ _ _ _
        (h k) (@innerSL ℝ (BaseHeadSpace d₂ d₁ UBack) _ _ instI
          (baseConstraintGrad gradW gradU k (taskShiftedPoint k wHat)))
        (taskShiftedPoint k wHat)) :
    let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    @HasFDerivAt ℝ _ (ExpandedHeadSpace m d₂ d₁ r UBack) _
      instI.toNormedSpace.toModule _ ℝ _ _ _
      (expandedTaskConstraint h k)
      (@innerSL ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) _ _ instI
        (expandedConstraintGrad gradW gradU k wHat))
      wHat :=
  (hasFDerivAt_expandedHeadDualCLM_iff_innerSL _ _ _).mp
    (hasFDerivAt_expandedTaskConstraint k wHat
      ((hasFDerivAt_baseHeadDualCLM_iff_innerSL _ _ _).mpr hd))

private lemma expandedHeadDualCLM_add (g₁ g₂ δ : ExpandedHeadSpace m d₂ d₁ r UBack) :
    expandedHeadDualCLM (g₁ + g₂) δ = expandedHeadDualCLM g₁ δ + expandedHeadDualCLM g₂ δ := by
  simp only [expandedHeadDualCLM_apply, WithLp.prod_inner_apply, PiLp.inner_apply, inner_add_left]

private lemma expandedHeadDualCLM_smul (c : ℝ) (g δ : ExpandedHeadSpace m d₂ d₁ r UBack) :
    expandedHeadDualCLM (c • g) δ = c * expandedHeadDualCLM g δ := by
  rw [expandedHeadDualCLM_apply, expandedHeadDualCLM_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  have hmat : ∀ {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℝ), ⟪c • M, N⟫_ℝ = c * ⟪M, N⟫_ℝ :=
    fun M N ↦ by rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, hmat,
    inner_smul_left, conj_trivial, ← Finset.mul_sum]
  ring

private lemma hasFDerivAt_sum_expandedHeadDualCLM {ι : Type*} (s : Finset ι)
    (f : ι → ExpandedHeadSpace m d₂ d₁ r UBack → ℝ)
    (g : ι → ExpandedHeadSpace m d₂ d₁ r UBack)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (expandedHeadDualCLM (g i)) wHat) :
    HasFDerivAt (fun x ↦ ∑ i ∈ s, f i x) (expandedHeadDualCLM (∑ i ∈ s, g i)) wHat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine (hasFDerivAt_const (0 : ℝ) wHat).congr_fderiv ?_
    ext v; simp [expandedHeadDualCLM_apply]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_fderiv ?_
    ext v; exact (expandedHeadDualCLM_add (g a) (∑ i ∈ s, g i) v).symm

private lemma sum_congr_addCommMonoid {ι W : Type*} (M₁ M₂ : AddCommMonoid W)
    (hzero : @Zero.zero W M₁.toZero = @Zero.zero W M₂.toZero)
    (hadd : ∀ x y : W, @HAdd.hAdd W W W (@instHAdd W M₁.toAdd) x y =
      @HAdd.hAdd W W W (@instHAdd W M₂.toAdd) x y)
    (s : Finset ι) (f : ι → W) :
    @Finset.sum ι W M₁ s f = @Finset.sum ι W M₂ s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hzero
  | @insert a s ha ih =>
    have h1 : @Finset.sum ι W M₁ (insert a s) f =
        @HAdd.hAdd W W W (@instHAdd W M₁.toAdd) (f a) (@Finset.sum ι W M₁ s f) := by
      let _instM₁ : AddCommMonoid W := M₁; exact Finset.sum_insert ha
    have h2 : @Finset.sum ι W M₂ (insert a s) f =
        @HAdd.hAdd W W W (@instHAdd W M₂.toAdd) (f a) (@Finset.sum ι W M₂ s f) := by
      let _instM₂ : AddCommMonoid W := M₂; exact Finset.sum_insert ha
    rw [h1, h2, hadd, ih]

private lemma expandedHeadSpace_zero_eq :
    let instN : NormedAddCommGroup (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    @Zero.zero (ExpandedHeadSpace m d₂ d₁ r UBack) instN.toAddCommGroup.toAddCommMonoid.toZero =
    (0 : ExpandedHeadSpace m d₂ d₁ r UBack) := by
  let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
  apply ext_inner_left ℝ; intro y
  exact (inner_zero_right y).trans (@inner_zero_right ℝ _ _ _ instI y).symm

private lemma expandedHeadSpace_add_eq (x y : ExpandedHeadSpace m d₂ d₁ r UBack) :
    let instN : NormedAddCommGroup (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    @HAdd.hAdd (ExpandedHeadSpace m d₂ d₁ r UBack) (ExpandedHeadSpace m d₂ d₁ r UBack)
      (ExpandedHeadSpace m d₂ d₁ r UBack)
      (@instHAdd _ instN.toAddCommGroup.toAddCommMonoid.toAdd) x y = x + y := by
  let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
  apply ext_inner_left ℝ; intro z
  rw [@inner_add_right ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) _ _ instI z x y]

private lemma expandedHeadSpace_smul_eq (c : ℝ) (x : ExpandedHeadSpace m d₂ d₁ r UBack) :
    let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    @HSMul.hSMul ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) (ExpandedHeadSpace m d₂ d₁ r UBack)
      (@instHSMul _ _ instI.toNormedSpace.toModule.toSMul) c x = c • x := by
  let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
  apply ext_inner_left ℝ; intro z
  rw [@inner_smul_right ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) _ _ instI z x c,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
    matrix_real_inner_smul_right, real_inner_smul_right, ← Finset.mul_sum]; ring

/-- Canonical `AddCommMonoid` / `Module ℝ` instance coincidence for `jacobianLinComb` on
`ExpandedHeadSpace`. -/
theorem jacobianLinComb_expandedHeadSpace_eq
    (gradH : Fin m → ExpandedHeadSpace m d₂ d₁ r UBack → ExpandedHeadSpace m d₂ d₁ r UBack)
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack) (α : Fin m → ℝ) :
    let instN : NormedAddCommGroup (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
    @jacobianLinComb (ExpandedHeadSpace m d₂ d₁ r UBack)
      instN.toAddCommGroup.toAddCommMonoid instI.toNormedSpace.toModule m gradH wHat α =
    jacobianLinComb gradH wHat α := by
  dsimp only
  let instN : NormedAddCommGroup (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
  let instI : InnerProductSpace ℝ (ExpandedHeadSpace m d₂ d₁ r UBack) := inferInstance
  rw [@jacobianLinComb_apply (ExpandedHeadSpace m d₂ d₁ r UBack)
      instN.toAddCommGroup.toAddCommMonoid instI.toNormedSpace.toModule m gradH wHat α,
    jacobianLinComb_apply,
    sum_congr_addCommMonoid _ _ expandedHeadSpace_zero_eq expandedHeadSpace_add_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  convert expandedHeadSpace_smul_eq (α k) (gradH k wHat)

/-- Exact Fréchet derivative of the expanded quadratic penalty
`quadPenaltyTerm β (expandedTaskConstraint h)` in terms of `quadPenaltyGrad` and
`expandedConstraintGrad`. -/
theorem hasFDerivAt_quadPenaltyTerm_expanded (β : ℝ)
    {h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ}
    {gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ}
    {gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack}
    (wHat : ExpandedHeadSpace m d₂ d₁ r UBack)
    (hd : ∀ k : Fin m, HasFDerivAt (h k)
      (baseHeadDualCLM (baseConstraintGrad gradW gradU k (taskShiftedPoint k wHat)))
      (taskShiftedPoint k wHat)) :
    HasFDerivAt (quadPenaltyTerm β (expandedTaskConstraint (r := r) h))
      (expandedHeadDualCLM (quadPenaltyGrad β (expandedTaskConstraint (r := r) h)
        (expandedConstraintGrad gradW gradU) wHat)) wHat := by
  have hterm : ∀ k : Fin m,
      HasFDerivAt (fun x ↦ (β / 2) * max (expandedTaskConstraint (r := r) h k x) 0 ^ 2)
        (expandedHeadDualCLM ((β * max (expandedTaskConstraint (r := r) h k wHat) 0) •
          expandedConstraintGrad gradW gradU k wHat)) wHat := fun k ↦ by
    have hcomp := ((hasDerivAt_posPartSqHalf
      (expandedTaskConstraint (r := r) h k wHat)).const_mul β).comp_hasFDerivAt wHat
        (hasFDerivAt_expandedTaskConstraint k wHat (hd k))
    have hfun : ((fun t : ℝ ↦ β * posPartSqHalf t) ∘ expandedTaskConstraint (r := r) h k) =
        fun x ↦ (β / 2) * max (expandedTaskConstraint (r := r) h k x) 0 ^ 2 := by
      ext x; simp [posPartSqHalf_apply]; ring
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ (expandedHeadDualCLM_smul _ _ _).symm)
  have hsum := (hasFDerivAt_sum_expandedHeadDualCLM Finset.univ
    (fun k x ↦ (β / 2) * max (expandedTaskConstraint (r := r) h k x) 0 ^ 2)
    (fun k ↦ (β * max (expandedTaskConstraint (r := r) h k wHat) 0) •
      expandedConstraintGrad gradW gradU k wHat) wHat (fun k _ ↦ hterm k)).const_mul (m : ℝ)⁻¹
  have hfn2 : (fun y ↦ (m : ℝ)⁻¹ *
      ∑ i : Fin m, (β / 2) * max (expandedTaskConstraint (r := r) h i y) 0 ^ 2) =
      quadPenaltyTerm β (expandedTaskConstraint (r := r) h) := by ext y; simp
  rw [hfn2] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  have h2 : (m : ℝ)⁻¹ • ∑ k : Fin m,
      (β * max (expandedTaskConstraint (r := r) h k wHat) 0) •
        expandedConstraintGrad gradW gradU k wHat =
    quadPenaltyGrad β (expandedTaskConstraint (r := r) h)
      (expandedConstraintGrad gradW gradU) wHat := by
    rw [quadPenaltyGrad_apply, jacobianLinComb_expandedHeadSpace_eq, expandedHeadSpace_smul_eq,
      jacobianLinComb_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  exact (expandedHeadDualCLM_smul _ _ _).symm.trans (congrArg (fun g ↦ expandedHeadDualCLM g v) h2)

end ExpandedGradientCalculus

/-! ### 2. Regularity Eigenvalue Improvement Under `U_k * V_kᵀ = 0` -/

section RegularityImprovement

variable {UBack : Type*} [NormedAddCommGroup UBack] [InnerProductSpace ℝ UBack]
variable {m d₂ d₁ r : ℕ}

private lemma sum_ofLp_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : Fin m → WithLp 2 (A × B)) : (∑ k : Fin m, f k).ofLp.1 = ∑ k : Fin m, (f k).ofLp.1 := by
  rw [WithLp.ofLp_sum, Prod.fst_sum]

private lemma sum_ofLp_snd {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : Fin m → WithLp 2 (A × B)) : (∑ k : Fin m, f k).ofLp.2 = ∑ k : Fin m, (f k).ofLp.2 := by
  rw [WithLp.ofLp_sum, Prod.snd_sum]

private lemma sum_piLp_apply {ι : Type*} {F : ι → Type*} [∀ j, AddCommGroup (F j)]
    (f : Fin m → PiLp 2 F) (j : ι) : (∑ k : Fin m, f k).ofLp j = ∑ k : Fin m, (f k).ofLp j := by
  simp

private lemma baseHeadSpace_zero_eq :
    let instN : NormedAddCommGroup (BaseHeadSpace d₂ d₁ UBack) := inferInstance
    @Zero.zero (BaseHeadSpace d₂ d₁ UBack) instN.toAddCommGroup.toAddCommMonoid.toZero =
    (0 : BaseHeadSpace d₂ d₁ UBack) := by
  let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
  apply ext_inner_left ℝ; intro y; rw [inner_zero_right]
  exact @inner_zero_right ℝ (BaseHeadSpace d₂ d₁ UBack) _ _ instI y

private lemma baseHeadSpace_add_eq (x y : BaseHeadSpace d₂ d₁ UBack) :
    let instN : NormedAddCommGroup (BaseHeadSpace d₂ d₁ UBack) := inferInstance
    @HAdd.hAdd (BaseHeadSpace d₂ d₁ UBack) (BaseHeadSpace d₂ d₁ UBack) (BaseHeadSpace d₂ d₁ UBack)
      (@instHAdd _ instN.toAddCommGroup.toAddCommMonoid.toAdd) x y = x + y := by
  let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
  apply ext_inner_left ℝ; intro z
  rw [@inner_add_right ℝ (BaseHeadSpace d₂ d₁ UBack) _ _ instI z x y]

private lemma baseHeadSpace_smul_eq (c : ℝ) (x : BaseHeadSpace d₂ d₁ UBack) :
    let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
    @HSMul.hSMul ℝ (BaseHeadSpace d₂ d₁ UBack) (BaseHeadSpace d₂ d₁ UBack)
      (@instHSMul _ _ instI.toNormedSpace.toModule.toSMul) c x = c • x := by
  let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
  apply ext_inner_left ℝ; intro z
  rw [@inner_smul_right ℝ (BaseHeadSpace d₂ d₁ UBack) _ _ instI z x c, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    matrix_real_inner_smul_right, real_inner_smul_right]; ring

/-- Canonical `AddCommMonoid` / `Module ℝ` instance coincidence for `jacobianLinComb` on
`BaseHeadSpace`. -/
theorem jacobianLinComb_baseHeadSpace_eq (gradH : Fin m → BaseHeadSpace d₂ d₁ UBack →
    BaseHeadSpace d₂ d₁ UBack) (w : BaseHeadSpace d₂ d₁ UBack) (α : Fin m → ℝ) :
    let instN : NormedAddCommGroup (BaseHeadSpace d₂ d₁ UBack) := inferInstance
    let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
    @jacobianLinComb (BaseHeadSpace d₂ d₁ UBack)
      instN.toAddCommGroup.toAddCommMonoid instI.toNormedSpace.toModule m gradH w α =
    jacobianLinComb gradH w α := by
  dsimp only
  let instN : NormedAddCommGroup (BaseHeadSpace d₂ d₁ UBack) := inferInstance
  let instI : InnerProductSpace ℝ (BaseHeadSpace d₂ d₁ UBack) := inferInstance
  rw [@jacobianLinComb_apply (BaseHeadSpace d₂ d₁ UBack)
      instN.toAddCommGroup.toAddCommMonoid instI.toNormedSpace.toModule m gradH w α,
    jacobianLinComb_apply,
    sum_congr_addCommMonoid _ _ baseHeadSpace_zero_eq baseHeadSpace_add_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  convert baseHeadSpace_smul_eq (α k) (gradH k w)

private lemma sum_smul_ite_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    (α : Fin m → ℝ) (g : Fin m → M) (j : Fin m) :
    (∑ k : Fin m, α k • (if j = k then g k else 0)) = α j • g j := by
  have hterm : ∀ k : Fin m, α k • (if j = k then g k else 0) =
      if k = j then α j • g j else 0 := fun k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ne_comm.mp hjk, ↓reduceIte, smul_zero]
  simp_rw [hterm]; simp

/-- Under $U_k V_k^\top = 0$ for all $k$, the squared norm of any linear combination of the
expanded constraint gradients decomposes into the base Jacobian linear combination plus the
weighted Frobenius norms of $\nabla_W h_k(w) V_k$ and $\nabla_W h_k(w)^\top U_k$. -/
theorem norm_jacobianLinComb_expandedConstraintGrad_sq
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) (α : Fin m → ℝ) :
    ‖jacobianLinComb (expandedConstraintGrad gradW gradU) (mkExpandedHead W u U V) α‖ ^ 2 =
      ‖jacobianLinComb (baseConstraintGrad gradW gradU) (mkBaseHead W u) α‖ ^ 2 +
        (∑ k : Fin m, α k ^ 2 * ‖gradW k (mkBaseHead W u) * V k‖ ^ 2) +
        ∑ k : Fin m, α k ^ 2 * ‖(gradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2 := by
  let w := mkBaseHead W u
  let wHat := mkExpandedHead W u U V
  have hshift : ∀ k : Fin m, taskShiftedPoint k wHat = w := fun k ↦ by
    rw [taskShiftedPoint_mkExpandedHead, taskHeadMatrix_eq_of_mul_transpose_eq_zero W (hzero k)]
  rw [norm_expandedHeadSpace_sq]
  have hbase_eq :
      (jacobianLinComb (expandedConstraintGrad gradW gradU) wHat α).ofLp.1 =
        jacobianLinComb (baseConstraintGrad gradW gradU) w α := by
    rw [jacobianLinComb_apply, jacobianLinComb_apply, sum_ofLp_fst]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [WithLp.ofLp_smul, Prod.smul_fst, expandedConstraintGrad_def, hshift k,
      mkExpandedHead_base, baseConstraintGrad_apply]
  have hu_block : ∀ j : Fin m,
      (jacobianLinComb (expandedConstraintGrad gradW gradU) wHat α).ofLp.2.ofLp.1.ofLp j =
        α j • (gradW j w * V j) := fun j ↦ by
    rw [jacobianLinComb_apply, sum_ofLp_snd, sum_ofLp_fst, sum_piLp_apply]
    simp only [WithLp.ofLp_smul, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
      expandedConstraintGrad_def, hshift, wHat, mkExpandedHead_vBank]
    exact sum_smul_ite_eq α (fun k ↦ gradW k w * V k) j
  have hv_block : ∀ j : Fin m,
      (jacobianLinComb (expandedConstraintGrad gradW gradU) wHat α).ofLp.2.ofLp.2.ofLp j =
        α j • ((gradW j w)ᵀ * U j) := fun j ↦ by
    rw [jacobianLinComb_apply, sum_ofLp_snd, sum_ofLp_snd, sum_piLp_apply]
    simp only [WithLp.ofLp_smul, Prod.smul_snd, Pi.smul_apply, expandedConstraintGrad_def,
      hshift, wHat, mkExpandedHead_uBank]
    exact sum_smul_ite_eq α (fun k ↦ (gradW k w)ᵀ * U k) j
  rw [hbase_eq]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu_block j, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_block j, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma sum_sq_mul_inf_le (hne : (Finset.univ : Finset (Fin m)).Nonempty)
    {a f : Fin m → ℝ} (ha : ∑ k : Fin m, a k ^ 2 = 1) :
    Finset.univ.inf' hne f ≤ ∑ k : Fin m, a k ^ 2 * f k := by
  calc Finset.univ.inf' hne f
      = (∑ k : Fin m, a k ^ 2) * Finset.univ.inf' hne f := by rw [ha, one_mul]
    _ = ∑ k : Fin m, a k ^ 2 * Finset.univ.inf' hne f := Finset.sum_mul _ _ _
    _ ≤ ∑ k : Fin m, a k ^ 2 * f k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le f (Finset.mem_univ k)) (sq_nonneg _)

/-- **Additive regularity-eigenvalue improvement**: when $U_k V_k^\top = 0$ for all $k$,
$\lambda_{\min}(\nabla \widehat{\mathbf{h}}(\hat{w})^\top \nabla \widehat{\mathbf{h}}(\hat{w})) \ge
\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) +
\min_k \|\nabla_W h_k(w) V_k\|_F^2 + \min_k \|\nabla_W h_k(w)^\top U_k\|_F^2$. -/
theorem minGramEigenvalue_add_inf_add_inf_le_expanded (hm : 0 < m)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) :
    let w := mkBaseHead W u
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    minGramEigenvalue hm (baseConstraintGrad gradW gradU) w +
        (Finset.univ.inf' hne fun k ↦ ‖gradW k w * V k‖ ^ 2) +
        (Finset.univ.inf' hne fun k ↦ ‖(gradW k w)ᵀ * U k‖ ^ 2) ≤
      minGramEigenvalue hm (expandedConstraintGrad gradW gradU) (mkExpandedHead W u U V) := by
  dsimp only
  have hexp_all := norm_jacobianLinComb_expandedConstraintGrad_sq gradW gradU W u hzero
  set w := mkBaseHead W u
  set wHat := mkExpandedHead W u U V
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  obtain ⟨α, hα_norm, hα_eq⟩ :=
    exists_unit_norm_jacobianLinComb_sq_eq_minGramEigenvalue hm
      (expandedConstraintGrad gradW gradU) wHat
  have hsum_sq : ∑ k : Fin m, (α.ofLp k) ^ 2 = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by rw [hα_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hdot : α.ofLp ⬝ᵥ α.ofLp = 1 := by simpa only [dotProduct, sq] using hsum_sq
  have hbase_le : minGramEigenvalue hm (baseConstraintGrad gradW gradU) w ≤
      ‖jacobianLinComb (baseConstraintGrad gradW gradU) w α.ofLp‖ ^ 2 := by
    have h := minGramEigenvalue_mul_dotProduct_le_norm_jacobianLinComb_sq hm
      (baseConstraintGrad gradW gradU) w α.ofLp
    rwa [hdot, mul_one, jacobianLinComb_baseHeadSpace_eq] at h
  have hcV := sum_sq_mul_inf_le hne (f := fun k ↦ ‖gradW k w * V k‖ ^ 2) hsum_sq
  have hcU := sum_sq_mul_inf_le hne (f := fun k ↦ ‖(gradW k w)ᵀ * U k‖ ^ 2) hsum_sq
  have hexp := hexp_all α.ofLp
  rw [jacobianLinComb_expandedHeadSpace_eq] at hα_eq
  linarith

/-- Maximum-of-minima corollary of `minGramEigenvalue_add_inf_add_inf_le_expanded`, retaining
nontrivial improvement when either $\mathbf{U} = 0$ or $\mathbf{V} = 0$. -/
theorem minGramEigenvalue_add_max_inf_le_expanded (hm : 0 < m)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) :
    let w := mkBaseHead W u
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    minGramEigenvalue hm (baseConstraintGrad gradW gradU) w +
        max (Finset.univ.inf' hne fun k ↦ ‖gradW k w * V k‖ ^ 2)
          (Finset.univ.inf' hne fun k ↦ ‖(gradW k w)ᵀ * U k‖ ^ 2) ≤
      minGramEigenvalue hm (expandedConstraintGrad gradW gradU) (mkExpandedHead W u U V) := by
  dsimp only
  let hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hsum := minGramEigenvalue_add_inf_add_inf_le_expanded hm gradW gradU W u hzero
  dsimp only at hsum
  have hV_nn : 0 ≤ Finset.univ.inf' hne fun k ↦ ‖gradW k (mkBaseHead W u) * V k‖ ^ 2 :=
    Finset.le_inf' hne _ fun _ _ ↦ sq_nonneg _
  have hU_nn : 0 ≤ Finset.univ.inf' hne fun k ↦ ‖(gradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2 :=
    Finset.le_inf' hne _ fun _ _ ↦ sq_nonneg _
  have hmax := max_le (le_add_of_nonneg_right hU_nn) (le_add_of_nonneg_left hV_nn)
  linarith

/-- **Main-text minimum form of regularity improvement**: under $U_k V_k^\top = 0$ for all $k$,
$\lambda_{\min}(\nabla \widehat{\mathbf{h}}(\hat{w})^\top \nabla \widehat{\mathbf{h}}(\hat{w})) \ge
\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) +
\min_k \min\{\|\nabla_W h_k(w) V_k\|_F^2, \|\nabla_W h_k(w)^\top U_k\|_F^2\}$. -/
theorem minGramEigenvalue_add_inf_min_le_expanded (hm : 0 < m)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) :
    let w := mkBaseHead W u
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    minGramEigenvalue hm (baseConstraintGrad gradW gradU) w +
        (Finset.univ.inf' hne fun k ↦
          min (‖gradW k w * V k‖ ^ 2) (‖(gradW k w)ᵀ * U k‖ ^ 2)) ≤
      minGramEigenvalue hm (expandedConstraintGrad gradW gradU) (mkExpandedHead W u U V) := by
  dsimp only
  let hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hmax := minGramEigenvalue_add_max_inf_le_expanded hm gradW gradU W u hzero
  dsimp only at hmax
  have hle_V : (Finset.univ.inf' hne fun k ↦
      min (‖gradW k (mkBaseHead W u) * V k‖ ^ 2) (‖(gradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2)) ≤
      Finset.univ.inf' hne fun k ↦ ‖gradW k (mkBaseHead W u) * V k‖ ^ 2 :=
    Finset.le_inf' hne _ fun k _ ↦ (Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_left _ _)
  linarith [hle_V.trans (le_max_left _
    (Finset.univ.inf' hne fun k ↦ ‖(gradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2))]

/-- **Joint Fréchet gradient identity and regularity improvement**: when $U_k V_k^\top = 0$ for
all $k$ and each base constraint $h_k$ is Fréchet differentiable at $w = (W, u)$ with Riesz
gradient $(\nabla_W h_k(w), \nabla_u h_k(w))$, each lifted constraint
$\hat{h}_k(\hat{w}) = h_k(W + U_k V_k^\top, u)$ is Fréchet differentiable at
$\hat{w} = (W, u, \mathbf{U}, \mathbf{V})$ with block gradient $\nabla \hat{h}_k(\hat{w})$, and
$\lambda_{\min}(\nabla \widehat{\mathbf{h}}(\hat{w})^\top \nabla \widehat{\mathbf{h}}(\hat{w})) \ge
\lambda_{\min}(\nabla \mathbf{h}(w)^\top \nabla \mathbf{h}(w)) +
\min_k \min\{\|\nabla_W h_k(w) V_k\|_F^2, \|\nabla_W h_k(w)^\top U_k\|_F^2\}$. -/
theorem lemma4_expandedTaskConstraint_regularity (hm : 0 < m)
    (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0)
    (hd : ∀ k : Fin m, HasFDerivAt (h k)
      (baseHeadDualCLM (baseConstraintGrad gradW gradU k (mkBaseHead W u)))
      (mkBaseHead W u)) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    (∀ k : Fin m, HasFDerivAt (expandedTaskConstraint h k)
      (expandedHeadDualCLM (expandedConstraintGrad gradW gradU k (mkExpandedHead W u U V)))
      (mkExpandedHead W u U V)) ∧
      minGramEigenvalue hm (baseConstraintGrad gradW gradU) (mkBaseHead W u) +
        (Finset.univ.inf' hne fun k ↦
          min (‖gradW k (mkBaseHead W u) * V k‖ ^ 2)
            (‖(gradW k (mkBaseHead W u))ᵀ * U k‖ ^ 2)) ≤
        minGramEigenvalue hm (expandedConstraintGrad gradW gradU) (mkExpandedHead W u U V) := by
  refine ⟨fun k ↦ ?_, minGramEigenvalue_add_inf_min_le_expanded hm gradW gradU W u hzero⟩
  have hshift : taskShiftedPoint k (mkExpandedHead W u U V) = mkBaseHead W u := by
    rw [taskShiftedPoint_mkExpandedHead, taskHeadMatrix_eq_of_mul_transpose_eq_zero W (hzero k)]
  exact hasFDerivAt_expandedTaskConstraint k (mkExpandedHead W u U V) (hshift ▸ hd k)

/-- **Additive Polyak--Łojasiewicz improvement** for the lifted quadratic penalty under
$U_k V_k^\top = 0$: at $\hat{w} = (W, u, \mathbf{U}, \mathbf{V})$, $\hat{H}(\hat{w}) = H(w)$ and
$\hat{H}$ satisfies the PL inequality at $\hat{w}$ with improved constant
$(\lambda_{\min}(G(w)) + \min_k \|\nabla_W h_k(w) V_k\|_F^2 +
\min_k \|\nabla_W h_k(w)^\top U_k\|_F^2) \beta / m$. -/
theorem polyak_lojasiewicz_expanded_quadPenaltyTerm_add_inf (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) :
    let w := mkBaseHead W u
    let wHat := mkExpandedHead W u U V
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let lamPlus := minGramEigenvalue hm (baseConstraintGrad gradW gradU) w +
      (Finset.univ.inf' hne fun k ↦ ‖gradW k w * V k‖ ^ 2) +
      (Finset.univ.inf' hne fun k ↦ ‖(gradW k w)ᵀ * U k‖ ^ 2)
    quadPenaltyTerm β (expandedTaskConstraint h) wHat = quadPenaltyTerm β h w ∧
      2 * (lamPlus * β / (m : ℝ)) * quadPenaltyTerm β (expandedTaskConstraint h) wHat ≤
        ‖quadPenaltyGrad β (expandedTaskConstraint h)
          (expandedConstraintGrad gradW gradU) wHat‖ ^ 2 := by
  intro w wHat hne lamPlus
  refine ⟨?_, ?_⟩
  · rw [quadPenaltyTerm_apply, quadPenaltyTerm_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [expandedTaskConstraint_eq_of_mul_transpose_eq_zero h k W u (hzero k)]
  · have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlam_le := minGramEigenvalue_add_inf_add_inf_le_expanded hm gradW gradU W u hzero
    dsimp only at hlam_le
    have hcoef : 2 * (lamPlus * β / (m : ℝ)) ≤ 2 * (minGramEigenvalue hm
        (expandedConstraintGrad gradW gradU) wHat * β / (m : ℝ)) := by gcongr
    exact (mul_le_mul_of_nonneg_right hcoef (quadPenaltyTerm_nonneg hβ.le _ _)).trans
      (polyak_lojasiewicz_quadPenaltyTerm_of_minGramEigenvalue hm hβ
        (expandedTaskConstraint h) (expandedConstraintGrad gradW gradU) wHat)

/-- **Minimum-form Polyak--Łojasiewicz improvement** for the lifted quadratic penalty under
$U_k V_k^\top = 0$: $\hat{H}$ satisfies the PL inequality at $\hat{w}$ with constant
$(\lambda_{\min}(G(w)) + \min_k \min\{\|\nabla_W h_k(w) V_k\|_F^2,
\|\nabla_W h_k(w)^\top U_k\|_F^2\}) \beta / m$. -/
theorem polyak_lojasiewicz_expanded_quadPenaltyTerm_inf_min (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) (u : UBack)
    {U : Fin m → Matrix (Fin d₂) (Fin r) ℝ} {V : Fin m → Matrix (Fin d₁) (Fin r) ℝ}
    (hzero : ∀ k : Fin m, U k * (V k)ᵀ = 0) :
    let w := mkBaseHead W u
    let wHat := mkExpandedHead W u U V
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let lamPlus := minGramEigenvalue hm (baseConstraintGrad gradW gradU) w +
      Finset.univ.inf' hne fun k ↦ min (‖gradW k w * V k‖ ^ 2) (‖(gradW k w)ᵀ * U k‖ ^ 2)
    2 * (lamPlus * β / (m : ℝ)) * quadPenaltyTerm β (expandedTaskConstraint h) wHat ≤
      ‖quadPenaltyGrad β (expandedTaskConstraint h)
        (expandedConstraintGrad gradW gradU) wHat‖ ^ 2 := by
  intro w wHat hne lamPlus
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlam_le := minGramEigenvalue_add_inf_min_le_expanded hm gradW gradU W u hzero
  dsimp only at hlam_le
  have hcoef : 2 * (lamPlus * β / (m : ℝ)) ≤ 2 * (minGramEigenvalue hm
      (expandedConstraintGrad gradW gradU) wHat * β / (m : ℝ)) := by gcongr
  exact (mul_le_mul_of_nonneg_right hcoef (quadPenaltyTerm_nonneg hβ.le _ _)).trans
    (polyak_lojasiewicz_quadPenaltyTerm_of_minGramEigenvalue hm hβ
      (expandedTaskConstraint h) (expandedConstraintGrad gradW gradU) wHat)

/-- Global `TauCeti.IsPolyakLojasiewicz` condition for the expanded quadratic penalty
`quadPenaltyTerm β (expandedTaskConstraint h)` from a uniform positive lower bound on the expanded
smallest Gram eigenvalue. -/
theorem isPolyakLojasiewicz_expanded_quadPenaltyTerm_of_minGramEigenvalue_ge (hm : 0 < m)
    {β lamMin : ℝ} (hβ : 0 < β) (hlam : 0 < lamMin)
    (h : Fin m → BaseHeadSpace d₂ d₁ UBack → ℝ)
    (gradW : Fin m → BaseHeadSpace d₂ d₁ UBack → Matrix (Fin d₂) (Fin d₁) ℝ)
    (gradU : Fin m → BaseHeadSpace d₂ d₁ UBack → UBack)
    (hbound : ∀ wHat : ExpandedHeadSpace m d₂ d₁ r UBack,
      lamMin ≤ minGramEigenvalue hm (expandedConstraintGrad gradW gradU) wHat) :
    TauCeti.IsPolyakLojasiewicz (lamMin * β / (m : ℝ)) 0
      (quadPenaltyTerm β (expandedTaskConstraint (r := r) h))
      (quadPenaltyGrad β (expandedTaskConstraint (r := r) h)
        (expandedConstraintGrad gradW gradU)) :=
  isPolyakLojasiewicz_quadPenaltyTerm_of_minGramEigenvalue_ge hm hβ hlam
    (expandedTaskConstraint (r := r) h) (expandedConstraintGrad gradW gradU) hbound

end RegularityImprovement

end Papers.arxiv_2410_03955
