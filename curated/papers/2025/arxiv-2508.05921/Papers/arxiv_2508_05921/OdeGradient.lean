module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Rout, "Fast, Convex and
   Conditioned Network for Multi-Fidelity Vectors and Stiff Univariate Differential Equations",
   arXiv:2508.05921 (v1), https://arxiv.org/abs/2508.05921. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_05921.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear $n$-th Order ODE Residuals, Losses, and Weight-Gradient Analysis

This module formalizes Section 5.1 (`\label{orderOfscales}`, Eqs. (5)–(8)) of `arXiv:2508.05921v1`:
general $n$-th order linear ODE operators and collocation residual losses, mixed-partial
commutation $\partial_{\mathbf{w}} \partial_x^m N = \partial_x^m \partial_{\mathbf{w}} N$,
joint $(\beta, x)$ smoothness of ELMs and Shifted Gaussian Encoded ELMs, exact Fréchet/coordinate
derivatives and gradient-descent updates for squared and unsquared residual losses, and universal
refutations plus a standing-hypothesis non-vacuity witness for Eq. (8).

## Main declarations

- `Papers.«arxiv-2508.05921».linearOdeOp`, `Papers.«arxiv-2508.05921».linearOdeResidual`,
  `Papers.«arxiv-2508.05921».odeCollocationResidual`,
  `Papers.«arxiv-2508.05921».odeResidualNormLoss`, `Papers.«arxiv-2508.05921».odeResidualSqLoss`,
  `Papers.«arxiv-2508.05921».odeGradDescentStep`,
  `Papers.«arxiv-2508.05921».fderiv_iteratedDeriv_comm`,
  `Papers.«arxiv-2508.05921».deriv_update_iteratedDeriv_comm`,
  `Papers.«arxiv-2508.05921».fderiv_odeResidualSqLoss`,
  `Papers.«arxiv-2508.05921».deriv_update_odeResidualSqLoss`,
  `Papers.«arxiv-2508.05921».fderiv_odeResidualNormLoss`,
  `Papers.«arxiv-2508.05921».fderiv_odeResidualNormLoss_singleton`,
  `Papers.«arxiv-2508.05921».odeGradDescentStep_odeResidualSqLoss`,
  `Papers.«arxiv-2508.05921».odeGradDescentStep_odeResidualNormLoss`,
  `Papers.«arxiv-2508.05921».contDiff_uncurry_elmEval`,
  `Papers.«arxiv-2508.05921».contDiff_uncurry_shiftedGaussianElmEval`,
  `Papers.«arxiv-2508.05921».paperOdeGradFormula`,
  `Papers.«arxiv-2508.05921».odeGradCounterexampleNet`,
  `Papers.«arxiv-2508.05921».not_forall_fderiv_odeResidualNormLoss_eq_paperOdeGradFormula`,
  `Papers.«arxiv-2508.05921».not_forall_fderiv_odeResidualSqLoss_eq_paperOdeGradFormula`,
  `Papers.«arxiv-2508.05921».not_forall_elmEval_odeResidualNormLoss_eq_paperOdeGradFormula`,
  `Papers.«arxiv-2508.05921».exists_odeGrad_nonvacuous_witness`
  (`arXiv:2508.05921v1`, Section 5.1, `\label{orderOfscales}`, Eqs. (5)–(8)).

## Formalization Notes

- In Eq. (8) (`arxiv.tex:207`), the $\sqrt{L}$ prefactor differs from the unsquared residual loss
  prefactor $L(\mathbf{w}, x)^{-1} r(\mathbf{w}, x)$ and squared-loss prefactor
  $2 r(\mathbf{w}, x)$; see `Papers/arxiv-2508.05921/README.md`.
-/

public section

namespace Papers.arxiv_2508_05921

open Filter Matrix Topology
open scoped RealInnerProductSpace

/-! ### Linear $n$-th Order ODE Residual, Losses, and Weight Gradients -/

/-- General $n$-th order univariate linear differential operator
$\mathcal{A}[u](x) = \sum_{m=0}^n a_m(x) u^{(m)}(x)$. -/
noncomputable def linearOdeOp {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (n + 1), a m x * iteratedDeriv m u x

lemma linearOdeOp_def {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    linearOdeOp a u = fun x ↦ ∑ m : Fin (n + 1), a m x * iteratedDeriv m u x := by rfl

@[simp, grind =]
lemma linearOdeOp_apply {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    linearOdeOp a u x = ∑ m : Fin (n + 1), a m x * iteratedDeriv m u x := by rfl

/-- Linearity of `linearOdeOp` over finite linear combinations $\sum_k \psi_k(x) \beta_k$ of $C^n$
basis functions. -/
theorem linearOdeOp_sum_mul {n M : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    {ψ : Fin M → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ (n : ℕ) (ψ k))
    (β : Fin M → ℝ) (x : ℝ) :
    linearOdeOp a (fun y ↦ ∑ k : Fin M, ψ k y * β k) x =
      ∑ k : Fin M, linearOdeOp a (ψ k) x * β k := by
  rw [linearOdeOp_apply]
  have hterm : ∀ m : Fin (n + 1),
      a m x * iteratedDeriv m (fun y ↦ ∑ k : Fin M, ψ k y * β k) x =
        ∑ k : Fin M, a m x * iteratedDeriv m (ψ k) x * β k := by
    intro m
    have hm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
        ContDiffAt ℝ (m : ℕ) (fun y ↦ ψ k y * β k) x := fun k _ ↦
      ((hψ k).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ m.isLt))).contDiffAt.mul contDiffAt_const
    rw [iteratedDeriv_fun_sum hm]
    simp only [iteratedDeriv_mul_const_field, Finset.mul_sum, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← linearOdeOp_apply]

/-- Pointwise residual $\mathcal{A}[u](x) - b(x)$ of an $n$-th order linear univariate ODE. -/
noncomputable def linearOdeResidual {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  linearOdeOp a u x - rhs x

lemma linearOdeResidual_def {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ) (u : ℝ → ℝ) :
    linearOdeResidual a rhs u = fun x ↦ linearOdeOp a u x - rhs x := by rfl

@[simp, grind =]
lemma linearOdeResidual_apply {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (u : ℝ → ℝ) (x : ℝ) :
    linearOdeResidual a rhs u x = linearOdeOp a u x - rhs x := by rfl

/-- Zero-residual characterization of `linearOdeResidual` as $\mathcal{A}[u](x) = b(x)$. -/
theorem linearOdeResidual_eq_zero_iff {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (u : ℝ → ℝ) (x : ℝ) :
    linearOdeResidual a rhs u x = 0 ↔ linearOdeOp a u x = rhs x :=
  sub_eq_zero

/-- Collocation residual vector in `EuclideanSpace ℝ (Fin Q)` evaluating `linearOdeResidual` of a
parameterized network $N(\mathbf{w}, \cdot)$ at collocation points `pts : Fin Q → ℝ`. -/
noncomputable def odeCollocationResidual {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 (fun q ↦ linearOdeResidual a rhs (N w) (pts q))

lemma odeCollocationResidual_def {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) :
    odeCollocationResidual a rhs N pts =
      fun w ↦ WithLp.toLp 2 (fun q ↦ linearOdeResidual a rhs (N w) (pts q)) := by rfl

@[simp, grind =]
lemma odeCollocationResidual_apply {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) (q : Fin Q) :
    odeCollocationResidual a rhs N pts w q = linearOdeResidual a rhs (N w) (pts q) := by rfl

/-- Unsquared Euclidean $L_2$ collocation residual loss
$\|\mathcal{A}[N(\mathbf{w}, \cdot)](\mathbf{x}) - \mathbf{b}\|_2$. -/
noncomputable def odeResidualNormLoss {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) : ℝ :=
  ‖odeCollocationResidual a rhs N pts w‖

lemma odeResidualNormLoss_def {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) :
    odeResidualNormLoss a rhs N pts = fun w ↦ ‖odeCollocationResidual a rhs N pts w‖ := by rfl

@[simp, grind =]
lemma odeResidualNormLoss_apply {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) :
    odeResidualNormLoss a rhs N pts w = ‖odeCollocationResidual a rhs N pts w‖ := by rfl

/-- Squared Euclidean $L_2$ collocation residual loss
$\|\mathcal{A}[N(\mathbf{w}, \cdot)](\mathbf{x}) - \mathbf{b}\|_2^2$. -/
noncomputable def odeResidualSqLoss {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) : ℝ :=
  ‖odeCollocationResidual a rhs N pts w‖ ^ 2

lemma odeResidualSqLoss_def {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) :
    odeResidualSqLoss a rhs N pts = fun w ↦ ‖odeCollocationResidual a rhs N pts w‖ ^ 2 := by rfl

@[simp, grind =]
lemma odeResidualSqLoss_apply {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) :
    odeResidualSqLoss a rhs N pts w = ‖odeCollocationResidual a rhs N pts w‖ ^ 2 := by rfl

/-- Explicit sum-of-squares expansion of `odeResidualSqLoss`. -/
theorem odeResidualSqLoss_eq_sum {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (pts : Fin Q → ℝ) (w : Fin P → ℝ) :
    odeResidualSqLoss a rhs N pts w =
      ∑ q : Fin Q, (linearOdeResidual a rhs (N w) (pts q)) ^ 2 := by
  simp [odeResidualSqLoss, EuclideanSpace.real_norm_sq_eq]

/-- Gradient-descent parameter update
$\mathbf{w}_{k+1} = \mathbf{w}_k - \eta \nabla L(\mathbf{w}_k)$ with step size
$\eta \in \mathbb{R}$. -/
def odeGradDescentStep {P : ℕ} (η : ℝ) (gradL : (Fin P → ℝ) → (Fin P → ℝ))
    (w : Fin P → ℝ) : Fin P → ℝ :=
  w - η • gradL w

lemma odeGradDescentStep_def {P : ℕ} (η : ℝ) (gradL : (Fin P → ℝ) → (Fin P → ℝ)) :
    odeGradDescentStep η gradL = fun w ↦ w - η • gradL w := by rfl

@[simp, grind =]
lemma odeGradDescentStep_apply {P : ℕ} (η : ℝ) (gradL : (Fin P → ℝ) → (Fin P → ℝ))
    (w : Fin P → ℝ) (p : Fin P) :
    odeGradDescentStep η gradL w p = w p - η * gradL w p := by
  simp [odeGradDescentStep]

private lemma fderiv_slice_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {w : E} {y : ℝ}
    (hg : DifferentiableAt ℝ g (w, y)) (v : E) :
    fderiv ℝ (fun w' ↦ g (w', y)) w v = fderiv ℝ g (w, y) (v, 0) := by
  have hmk : HasFDerivAt (fun w' : E ↦ (w', y)) (ContinuousLinearMap.inl ℝ E ℝ) w :=
    hasFDerivAt_prodMk_left w y
  simpa [Function.comp_def] using congrArg (fun L ↦ L v) (hg.hasFDerivAt.comp w hmk).fderiv

private lemma deriv_slice_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} {w : E} {y : ℝ}
    (hg : DifferentiableAt ℝ g (w, y)) :
    deriv (fun y' ↦ g (w, y')) y = fderiv ℝ g (w, y) (0, 1) := by
  have hmk : HasFDerivAt (fun y' : ℝ ↦ (w, y')) (ContinuousLinearMap.inr ℝ E ℝ) y :=
    hasFDerivAt_prodMk_right w y
  simpa [Function.comp_def] using (hg.hasFDerivAt.comp y hmk).hasDerivAt.deriv

private lemma fderiv_iteratedDeriv_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {g : E × ℝ → ℝ}, ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g →
      ∀ (w : E) (x : ℝ),
        DifferentiableAt ℝ (fun w' ↦ iteratedDeriv m (fun y ↦ g (w', y)) x) w ∧
          ∀ v : E, fderiv ℝ (fun w' ↦ iteratedDeriv m (fun y ↦ g (w', y)) x) w v =
            iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ g (w', y)) w v) x
  | 0, g, hg, w, x => by
      have hdiff : DifferentiableAt ℝ g (w, x) := hg.contDiffAt.differentiableAt one_ne_zero
      refine ⟨hdiff.comp w (differentiableAt_id.prodMk (differentiableAt_const x)), ?_⟩
      intro v; simp
  | m + 1, g, hg, w, x => by
      let g₁ : E × ℝ → ℝ := fun p ↦ fderiv ℝ g p (0, 1)
      have hfg : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ g) :=
        hg.fderiv_right (m := ((m + 1 : ℕ) : WithTop ℕ∞)) (by norm_cast)
      have hg₁ : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g₁ :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).contDiff.comp hfg
      have hderiv_g : ∀ w' : E, deriv (fun y ↦ g (w', y)) = fun y ↦ g₁ (w', y) := fun w' ↦
        funext fun y ↦ deriv_slice_right (hg.contDiffAt.differentiableAt (by positivity))
      have hfn_eq : (fun w' ↦ iteratedDeriv (m + 1) (fun y ↦ g (w', y)) x) =
          (fun w' ↦ iteratedDeriv m (fun y ↦ g₁ (w', y)) x) :=
        funext fun w' ↦ by rw [iteratedDeriv_succ', hderiv_g w']
      obtain ⟨hd₁, hfd₁⟩ := fderiv_iteratedDeriv_prod_aux m hg₁ w x
      rw [hfn_eq]
      refine ⟨hd₁, fun v ↦ ?_⟩
      rw [hfd₁ v, iteratedDeriv_succ']
      congr 1
      ext y
      have hdf_at : DifferentiableAt ℝ (fderiv ℝ g) (w, y) :=
        hfg.contDiffAt.differentiableAt (by positivity)
      have h_lhs : fderiv ℝ (fun w' ↦ g₁ (w', y)) w v =
          fderiv ℝ (fderiv ℝ g) (w, y) (v, 0) (0, 1) := by
        have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).hasFDerivAt.comp w
          (hdf_at.hasFDerivAt.comp w (hasFDerivAt_prodMk_left w y))
        simpa [Function.comp_def, g₁] using congrArg (fun L ↦ L v) hclm.fderiv
      have hslice_w : (fun z ↦ fderiv ℝ (fun w' ↦ g (w', z)) w v) =
          (fun z ↦ fderiv ℝ g (w, z) (v, 0)) := funext fun z ↦
        fderiv_slice_left (hg.contDiffAt.differentiableAt (by positivity)) v
      have h_rhs : deriv (fun z ↦ fderiv ℝ g (w, z) (v, 0)) y =
          fderiv ℝ (fderiv ℝ g) (w, y) (0, 1) (v, 0) := by
        have hclm := (ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt.comp y
          (hdf_at.hasFDerivAt.comp y (hasFDerivAt_prodMk_right w y))
        simpa [Function.comp_def] using hclm.hasDerivAt.deriv
      have h2le : minSmoothness ℝ 2 ≤ ((m + 1 + 1 : ℕ) : WithTop ℕ∞) := by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact (Nat.cast_le (α := WithTop ℕ∞)).mpr (Nat.le_add_left 2 m)
      rw [h_lhs, hslice_w, h_rhs]
      exact (hg.contDiffAt.isSymmSndFDerivAt h2le).eq (v, 0) (0, 1)

/-- Differentiability with respect to network weights $\mathbf{w}$ of the $m$-th spatial derivative
$N^{(m)}(\mathbf{w}, x)$ for a $C^{n+1}$ parameterized network $N$ and $m \le n$. -/
theorem differentiableAt_iteratedDeriv_network {n P m : ℕ} {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (hm : m ≤ n) (w : Fin P → ℝ) (x : ℝ) :
    DifferentiableAt ℝ (fun w' ↦ iteratedDeriv m (N w') x) w :=
  (fderiv_iteratedDeriv_prod_aux m
    (hN.of_le (Nat.cast_le.mpr (Nat.add_le_add_right hm 1))) w x).1

/-- Mixed-partial commutation $\partial_{\mathbf{w}} (\partial_x^m N) =
\partial_x^m (\partial_{\mathbf{w}} N)$ along any weight direction $\mathbf{v} \in \mathbb{R}^P$
for a $C^{n+1}$ parameterized network $N$ and $m \le n$. -/
theorem fderiv_iteratedDeriv_comm {n P m : ℕ} {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (hm : m ≤ n) (w v : Fin P → ℝ) (x : ℝ) :
    fderiv ℝ (fun w' ↦ iteratedDeriv m (N w') x) w v =
      iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) x :=
  (fderiv_iteratedDeriv_prod_aux m
    (hN.of_le (Nat.cast_le.mpr (Nat.add_le_add_right hm 1))) w x).2 v

private lemma hasDerivAt_functionUpdate {P : ℕ} (w : Fin P → ℝ) (p : Fin P) :
    HasDerivAt (Function.update w p) (Pi.single p (1 : ℝ)) (w p) := by
  rw [hasDerivAt_pi]
  intro q
  by_cases hpq : q = p
  · subst hpq
    have hfn : (fun t : ℝ ↦ Function.update w q t q) = id :=
      funext fun t ↦ Function.update_self q t w
    rw [hfn, Pi.single_eq_same]
    exact hasDerivAt_id' (w q)
  · have hfn : (fun t : ℝ ↦ Function.update w p t q) = fun _ ↦ w q :=
      funext fun t ↦ Function.update_of_ne hpq t w
    rw [hfn, Pi.single_eq_of_ne hpq]
    exact hasDerivAt_const (w p) (w q)

private lemma deriv_update_eq_fderiv {n P : ℕ} {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (w : Fin P → ℝ) (p : Fin P) :
    (fun y : ℝ ↦ deriv (fun t : ℝ ↦ N (Function.update w p t) y) (w p)) =
      (fun y : ℝ ↦ fderiv ℝ (fun w' ↦ N w' y) w (Pi.single p 1)) := by
  ext y
  have hd0 := differentiableAt_iteratedDeriv_network hN (Nat.zero_le n) w y
  have hfat : HasFDerivAt (fun w' ↦ N w' y)
      (fderiv ℝ (fun w' ↦ N w' y) w) (Function.update w p (w p)) := by
    simpa [Function.update_eq_self] using hd0.hasFDerivAt
  exact (hfat.comp_hasDerivAt (w p) (hasDerivAt_functionUpdate w p)).deriv

/-- Coordinate partial-derivative commutation
$\frac{\partial}{\partial w_p} \frac{\partial^m N}{\partial x^m} =
\frac{\partial^m}{\partial x^m} \frac{\partial N}{\partial w_p}$ via `Function.update`. -/
theorem deriv_update_iteratedDeriv_comm {n P m : ℕ} {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (hm : m ≤ n) (w : Fin P → ℝ) (p : Fin P) (x : ℝ) :
    deriv (fun t : ℝ ↦ iteratedDeriv m (N (Function.update w p t)) x) (w p) =
      iteratedDeriv m (fun y : ℝ ↦ deriv (fun t : ℝ ↦ N (Function.update w p t) y) (w p)) x := by
  have hd_lhs := differentiableAt_iteratedDeriv_network hN hm w x
  have h_lhs : deriv (fun t : ℝ ↦ iteratedDeriv m (N (Function.update w p t)) x) (w p) =
      fderiv ℝ (fun w' ↦ iteratedDeriv m (N w') x) w (Pi.single p 1) := by
    have hfat : HasFDerivAt (fun w' ↦ iteratedDeriv m (N w') x)
        (fderiv ℝ (fun w' ↦ iteratedDeriv m (N w') x) w) (Function.update w p (w p)) := by
      simpa [Function.update_eq_self] using hd_lhs.hasFDerivAt
    exact (hfat.comp_hasDerivAt (w p) (hasDerivAt_functionUpdate w p)).deriv
  rw [h_lhs, deriv_update_eq_fderiv hN w p]
  exact fderiv_iteratedDeriv_comm hN hm w (Pi.single p 1) x

/-- Differentiability of the pointwise ODE residual $N \mapsto \mathcal{A}[N(\mathbf{w}, \cdot)](x)
- b(x)$ with respect to network weights $\mathbf{w}$. -/
theorem differentiableAt_linearOdeResidual {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (w : Fin P → ℝ) (x : ℝ) :
    DifferentiableAt ℝ (fun w' ↦ linearOdeResidual a rhs (N w') x) w :=
  (DifferentiableAt.fun_sum fun m _ ↦
    (differentiableAt_iteratedDeriv_network hN (Nat.le_of_lt_succ m.isLt) w x).const_mul
      (a m x)).sub (differentiableAt_const (rhs x))

/-- Directional derivative of `linearOdeResidual` with respect to network weights $\mathbf{w}$. -/
theorem fderiv_linearOdeResidual {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (w v : Fin P → ℝ) (x : ℝ) :
    fderiv ℝ (fun w' ↦ linearOdeResidual a rhs (N w') x) w v =
      ∑ m : Fin (n + 1), a m x * iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) x := by
  have hsum_has : HasFDerivAt (fun w' ↦ ∑ m : Fin (n + 1), a m x * iteratedDeriv m (N w') x)
      (∑ m : Fin (n + 1), fderiv ℝ (fun w' ↦ a m x * iteratedDeriv m (N w') x) w) w :=
    HasFDerivAt.fun_sum fun m _ ↦
      ((differentiableAt_iteratedDeriv_network hN
        (Nat.le_of_lt_succ m.isLt) w x).const_mul (a m x)).hasFDerivAt
  have hres_has : HasFDerivAt (fun w' ↦ linearOdeResidual a rhs (N w') x)
      ((∑ m : Fin (n + 1), fderiv ℝ (fun w' ↦ a m x * iteratedDeriv m (N w') x) w) - 0) w :=
    hsum_has.sub (hasFDerivAt_const (rhs x) w)
  rw [sub_zero] at hres_has
  rw [hres_has.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdm := differentiableAt_iteratedDeriv_network hN (Nat.le_of_lt_succ m.isLt) w x
  rw [(hdm.hasFDerivAt.const_mul (a m x)).fderiv, smul_apply, smul_eq_mul,
    fderiv_iteratedDeriv_comm hN (Nat.le_of_lt_succ m.isLt) w v x]

private lemma differentiableAt_odeCollocationResidual {n P Q : ℕ}
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ) {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) (w : Fin P → ℝ) :
    DifferentiableAt ℝ (odeCollocationResidual a rhs N pts) w :=
  differentiableAt_euclidean.mpr fun q ↦ differentiableAt_linearOdeResidual a rhs hN w (pts q)

private lemma fderiv_odeCollocationResidual_apply {n P Q : ℕ}
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ) {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) (w v : Fin P → ℝ) (q : Fin Q) :
    fderiv ℝ (odeCollocationResidual a rhs N pts) w v q =
      fderiv ℝ (fun w' ↦ linearOdeResidual a rhs (N w') (pts q)) w v := by
  have hd := differentiableAt_odeCollocationResidual a rhs hN pts w
  have hproj := (PiLp.proj 2 (fun _ : Fin Q ↦ ℝ) q).hasFDerivAt.comp w hd.hasFDerivAt
  simpa [Function.comp_def] using (congrArg (fun L ↦ L v) hproj.fderiv).symm

/-- Repaired squared-loss weight directional derivative: for any $C^{n+1}$ network $N$,
$D_{\mathbf{w}}(\|\mathbf{r}(\mathbf{w})\|_2^2)[\mathbf{v}] = 2 \sum_{q} r_q(\mathbf{w})
\sum_{m=0}^n a_m(x_q) \partial_x^m (\partial_{\mathbf{w}} N[\mathbf{v}])(x_q)$. -/
theorem fderiv_odeResidualSqLoss {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) (w v : Fin P → ℝ) :
    fderiv ℝ (odeResidualSqLoss a rhs N pts) w v =
      2 * ∑ q : Fin Q, linearOdeResidual a rhs (N w) (pts q) *
        (∑ m : Fin (n + 1), a m (pts q) *
          iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) (pts q)) := by
  have hd := differentiableAt_odeCollocationResidual a rhs hN pts w
  have hsq : HasFDerivAt (odeResidualSqLoss a rhs N pts)
      (2 • (innerSL ℝ (odeCollocationResidual a rhs N pts w)).comp
        (fderiv ℝ (odeCollocationResidual a rhs N pts) w)) w := hd.hasFDerivAt.norm_sq
  rw [hsq.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
    Nat.cast_ofNat, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [odeCollocationResidual_apply, fderiv_odeCollocationResidual_apply a rhs hN pts w v q,
    fderiv_linearOdeResidual a rhs hN w v (pts q), mul_comm]

/-- Single-point specialization of `fderiv_odeResidualSqLoss`: the exact prefactor on the squared
residual loss is $2 r(\mathbf{w}, x)$ (carrying the sign of the residual), rather than $\sqrt{L}$.
-/
theorem fderiv_odeResidualSqLoss_singleton {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (x : ℝ) (w v : Fin P → ℝ) :
    fderiv ℝ (odeResidualSqLoss a rhs N ![x]) w v =
      2 * linearOdeResidual a rhs (N w) x *
        (∑ m : Fin (n + 1), a m x *
          iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) x) := by
  rw [fderiv_odeResidualSqLoss a rhs hN ![x] w v, Fin.sum_univ_one]
  simp [mul_assoc]

/-- Coordinate partial derivative of the squared ODE collocation residual loss via
`Function.update`. -/
theorem deriv_update_odeResidualSqLoss {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) (w : Fin P → ℝ) (p : Fin P) :
    deriv (fun t : ℝ ↦ odeResidualSqLoss a rhs N pts (Function.update w p t)) (w p) =
      2 * ∑ q : Fin Q, linearOdeResidual a rhs (N w) (pts q) *
        (∑ m : Fin (n + 1), a m (pts q) *
          iteratedDeriv m
            (fun y : ℝ ↦ deriv (fun t : ℝ ↦ N (Function.update w p t) y) (w p)) (pts q)) := by
  have hd := differentiableAt_odeCollocationResidual a rhs hN pts w
  have hsq_at : DifferentiableAt ℝ (odeResidualSqLoss a rhs N pts) w := hd.norm_sq ℝ
  have h_lhs : deriv (fun t : ℝ ↦ odeResidualSqLoss a rhs N pts (Function.update w p t)) (w p) =
      fderiv ℝ (odeResidualSqLoss a rhs N pts) w (Pi.single p 1) := by
    have hfat : HasFDerivAt (odeResidualSqLoss a rhs N pts)
        (fderiv ℝ (odeResidualSqLoss a rhs N pts) w) (Function.update w p (w p)) := by
      rw [Function.update_eq_self]
      exact hsq_at.hasFDerivAt
    exact (hfat.comp_hasDerivAt (w p) (hasDerivAt_functionUpdate w p)).deriv
  rw [h_lhs, deriv_update_eq_fderiv hN w p, fderiv_odeResidualSqLoss a rhs hN pts w (Pi.single p 1)]

/-- Repaired unsquared Euclidean-norm residual loss weight directional derivative: away from zero
residual, $D_{\mathbf{w}}(\|\mathbf{r}(\mathbf{w})\|_2)[\mathbf{v}] =
\|\mathbf{r}(\mathbf{w})\|_2^{-1} \sum_q r_q(\mathbf{w}) \sum_{m=0}^n a_m(x_q)
\partial_x^m (\partial_{\mathbf{w}} N[\mathbf{v}])(x_q)$. -/
theorem fderiv_odeResidualNormLoss {n P Q : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) {w : Fin P → ℝ}
    (hres : odeCollocationResidual a rhs N pts w ≠ 0) (v : Fin P → ℝ) :
    fderiv ℝ (odeResidualNormLoss a rhs N pts) w v =
      (odeResidualNormLoss a rhs N pts w)⁻¹ *
        ∑ q : Fin Q, linearOdeResidual a rhs (N w) (pts q) *
          (∑ m : Fin (n + 1), a m (pts q) *
            iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) (pts q)) := by
  have hd := differentiableAt_odeCollocationResidual a rhs hN pts w
  have hsq_has : HasFDerivAt (odeResidualSqLoss a rhs N pts)
      (fderiv ℝ (odeResidualSqLoss a rhs N pts) w) w :=
    (hd.norm_sq ℝ).hasFDerivAt
  have hsq_ne : odeResidualSqLoss a rhs N pts w ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hres)
  have hnorm_eq : odeResidualNormLoss a rhs N pts =
      fun w' ↦ √(odeResidualSqLoss a rhs N pts w') :=
    funext fun w' ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  have hsqrt_has := hsq_has.sqrt hsq_ne
  rw [← hnorm_eq] at hsqrt_has
  rw [hsqrt_has.fderiv, smul_apply, smul_eq_mul, odeResidualSqLoss_apply,
    Real.sqrt_sq (norm_nonneg _), ← odeResidualNormLoss_apply,
    fderiv_odeResidualSqLoss a rhs hN pts w v]
  have hnorm_ne : odeResidualNormLoss a rhs N pts w ≠ 0 := norm_ne_zero_iff.mpr hres
  field_simp [hnorm_ne]

/-- Single-point specialization of `fderiv_odeResidualNormLoss`. -/
theorem fderiv_odeResidualNormLoss_singleton {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
    {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (x : ℝ) {w : Fin P → ℝ} (hres : linearOdeResidual a rhs (N w) x ≠ 0) (v : Fin P → ℝ) :
    fderiv ℝ (odeResidualNormLoss a rhs N ![x]) w v =
      (odeResidualNormLoss a rhs N ![x] w)⁻¹ * linearOdeResidual a rhs (N w) x *
        (∑ m : Fin (n + 1), a m x *
          iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w v) x) := by
  have hres_vec : odeCollocationResidual a rhs N ![x] w ≠ 0 := fun h0 ↦ hres <| by
    simpa [odeCollocationResidual_apply] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
  rw [fderiv_odeResidualNormLoss a rhs hN ![x] hres_vec v, Fin.sum_univ_one]
  simp [mul_assoc]

/-- Coordinate gradient-descent step on the squared ODE collocation residual loss (Eqs. (6)–(7),
`arxiv.tex:195-203`). -/
theorem odeGradDescentStep_odeResidualSqLoss {n P Q : ℕ} (η : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ) {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) (w : Fin P → ℝ) (p : Fin P) :
    odeGradDescentStep η
        (fun w' q ↦ fderiv ℝ (odeResidualSqLoss a rhs N pts) w' (Pi.single q 1)) w p =
      w p - η * (2 * ∑ q : Fin Q, linearOdeResidual a rhs (N w) (pts q) *
        (∑ m : Fin (n + 1), a m (pts q) *
          iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w (Pi.single p 1)) (pts q))) := by
  rw [odeGradDescentStep_apply, fderiv_odeResidualSqLoss a rhs hN pts w (Pi.single p 1)]

/-- Coordinate gradient-descent step on the unsquared Euclidean norm ODE residual loss
(Eqs. (6)–(7), `arxiv.tex:195-203`). -/
theorem odeGradDescentStep_odeResidualNormLoss {n P Q : ℕ} (η : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ) {N : (Fin P → ℝ) → ℝ → ℝ}
    (hN : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N))
    (pts : Fin Q → ℝ) {w : Fin P → ℝ}
    (hres : odeCollocationResidual a rhs N pts w ≠ 0) (p : Fin P) :
    odeGradDescentStep η
        (fun w' q ↦ fderiv ℝ (odeResidualNormLoss a rhs N pts) w' (Pi.single q 1)) w p =
      w p - η * ((odeResidualNormLoss a rhs N pts w)⁻¹ *
        ∑ q : Fin Q, linearOdeResidual a rhs (N w) (pts q) *
          (∑ m : Fin (n + 1), a m (pts q) *
            iteratedDeriv m
              (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w (Pi.single p 1)) (pts q))) := by
  rw [odeGradDescentStep_apply, fderiv_odeResidualNormLoss a rhs hN pts hres (Pi.single p 1)]

/-- Joint $(\beta, x)$ smoothness of a 1D standard ELM `elmEval φ layer β ![x]` for a $C^k$
activation $\phi$. -/
theorem contDiff_uncurry_elmEval {φ : ℝ → ℝ} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    {L : ℕ} (layer : NeuralNetwork.AffineLayer 1 L) :
    ContDiff ℝ k (Function.uncurry fun (β : Fin L → ℝ) (x : ℝ) ↦ elmEval φ layer β ![x]) := by
  have hvec : ContDiff ℝ k (fun x : ℝ ↦ (![x] : Fin 1 → ℝ)) :=
    contDiff_pi.mpr fun r ↦ by fin_cases r; exact contDiff_fun_id
  have hfn : (Function.uncurry fun (β : Fin L → ℝ) (x : ℝ) ↦ elmEval φ layer β ![x]) =
      fun p : (Fin L → ℝ) × ℝ ↦ ∑ m : Fin L, elmBasis φ layer m ![p.2] * p.1 m :=
    funext fun ⟨β, x⟩ ↦ elmEval_eq_sum φ layer β ![x]
  rw [hfn]
  exact ContDiff.sum fun m _ ↦
    ((contDiff_elmBasis hφ layer m).comp (hvec.comp contDiff_snd)).mul
      ((contDiff_apply ℝ (fun _ : Fin L ↦ ℝ) m).comp contDiff_fst)

/-- Joint $(\beta, x)$ smoothness of a Shifted Gaussian Encoded ELM `shiftedGaussianElmEval` for
a $C^k$ activation $\phi$. -/
theorem contDiff_uncurry_shiftedGaussianElmEval {φ : ℝ → ℝ} {k : WithTop ℕ∞}
    (hφ : ContDiff ℝ k φ) {L : ℕ} (w b : Fin (L + 1) → ℝ) (d : ℝ) :
    ContDiff ℝ k (Function.uncurry (shiftedGaussianElmEval φ w b d)) := by
  have hfn : Function.uncurry (shiftedGaussianElmEval φ w b d) =
      fun p : (Fin (L + 1) → ℝ) × ℝ ↦
        ∑ i : Fin (L + 1), shiftedGaussianElmBasis φ w b d i p.2 * p.1 i :=
    funext fun ⟨β, x⟩ ↦ shiftedGaussianElmEval_def φ w b d β x
  rw [hfn]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_shiftedGaussianElmBasis hφ w b d i).comp contDiff_snd).mul
      ((contDiff_apply ℝ (fun _ : Fin (L + 1) ↦ ℝ) i).comp contDiff_fst)

/-! ### Counterexamples and Disproofs for Equation (8) (`arxiv.tex:207`) -/

/-- Candidate single-point coordinate gradient formula multiplying the mixed-partial sum
$\sum_{m=0}^n a_m(x) \partial_x^m (\partial_{w_p} N)(w, x)$ by the nonnegative prefactor
$\sqrt{L}$. -/
noncomputable def paperOdeGradFormula {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (L_val : ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (w : Fin P → ℝ) (x : ℝ) (p : Fin P) : ℝ :=
  √L_val * ∑ m : Fin (n + 1), a m x *
    iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w (Pi.single p 1)) x

lemma paperOdeGradFormula_def {n P : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (L_val : ℝ)
    (N : (Fin P → ℝ) → ℝ → ℝ) (w : Fin P → ℝ) (x : ℝ) (p : Fin P) :
    paperOdeGradFormula a L_val N w x p =
      √L_val * ∑ m : Fin (n + 1), a m x *
        iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) w (Pi.single p 1)) x := by rfl

/-- Smooth single-weight exponential network $N(w, x) = w_0 e^x$ witnessing the mismatch of
`paperOdeGradFormula` on both unsquared and squared residual losses. -/
noncomputable def odeGradCounterexampleNet (w : Fin 1 → ℝ) (x : ℝ) : ℝ :=
  w 0 * Real.exp x

lemma odeGradCounterexampleNet_def :
    odeGradCounterexampleNet = fun w x ↦ w 0 * Real.exp x := by rfl

@[simp, grind =]
lemma odeGradCounterexampleNet_apply (w : Fin 1 → ℝ) (x : ℝ) :
    odeGradCounterexampleNet w x = w 0 * Real.exp x := by rfl

/-- Joint $C^\infty$ smoothness of `odeGradCounterexampleNet` in $(w, x)$. -/
theorem contDiff_odeGradCounterexampleNet {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry odeGradCounterexampleNet) :=
  ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst).mul
    (Real.contDiff_exp.comp contDiff_snd)

/-- Realization of `odeGradCounterexampleNet` as a canonical 1-node exponential ELM
(`elmEval`). -/
theorem odeGradCounterexampleNet_eq_elmEval (w : Fin 1 → ℝ) (x : ℝ) :
    odeGradCounterexampleNet w x =
      elmEval Real.exp ⟨Matrix.of ![![(1 : ℝ)]], ![0]⟩ w ![x] := by
  rw [odeGradCounterexampleNet_apply, elmEval_eq_sum, Fin.sum_univ_one]
  simp only [elmBasis_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, one_mul, add_zero]
  exact mul_comm (w 0) (Real.exp x)

private lemma odeGradCounterexample_fderiv_net (w : Fin 1 → ℝ) (y : ℝ) :
    fderiv ℝ (fun w' : Fin 1 → ℝ ↦ odeGradCounterexampleNet w' y) w (Pi.single 0 1) =
      Real.exp y := by
  have hclm : HasFDerivAt (fun w' : Fin 1 → ℝ ↦ odeGradCounterexampleNet w' y)
      (Real.exp y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.mul_const
      (Real.exp y)
  simpa using congrArg (fun L ↦ L (Pi.single 0 1)) hclm.fderiv

private lemma odeGradCounterexample_residual (c : ℝ) :
    linearOdeResidual (n := 1) (fun _ _ ↦ 1) 0
      (odeGradCounterexampleNet ![c]) 0 = 2 * c := by
  have h1 : deriv (odeGradCounterexampleNet ![c]) 0 = c := by
    have hd := (Real.hasDerivAt_exp 0).const_mul c
    simp [odeGradCounterexampleNet_def, hd.deriv]
  simp [linearOdeResidual_apply, linearOdeOp_apply, Fin.sum_univ_two, h1]
  ring

private lemma odeGradCounterexample_mixed_sum (w : Fin 1 → ℝ) :
    (∑ m : Fin 2, (1 : ℝ) *
      iteratedDeriv m (fun y ↦
        fderiv ℝ (fun w' ↦ odeGradCounterexampleNet w' y) w (Pi.single 0 1)) 0) = 2 := by
  have hfn : (fun y ↦ fderiv ℝ (fun w' ↦ odeGradCounterexampleNet w' y) w (Pi.single 0 1)) =
      Real.exp := funext (odeGradCounterexample_fderiv_net w)
  rw [hfn, Fin.sum_univ_two]
  simp
  norm_num

private lemma odeGradCounterexample_res2 :
    linearOdeResidual (n := 1) (fun _ _ ↦ 1) 0
      (odeGradCounterexampleNet ![(2 : ℝ)]) 0 = 4 :=
  (odeGradCounterexample_residual 2).trans (by norm_num)

/-- Counterexample for the unsquared Euclidean norm loss: at $w = (2)$, the true weight derivative
of `odeResidualNormLoss` is $2$, whereas `paperOdeGradFormula` evaluates to $4$. -/
theorem odeResidualNormLoss_grad_ne_paperOdeGradFormula :
    let a : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let w : Fin 1 → ℝ := ![(2 : ℝ)]
    fderiv ℝ (odeResidualNormLoss a 0 odeGradCounterexampleNet ![0]) w (Pi.single 0 1) ≠
      paperOdeGradFormula a
        (odeResidualNormLoss a 0 odeGradCounterexampleNet ![0] w)
        odeGradCounterexampleNet w 0 0 := by
  intro a w
  have hnorm_val : odeResidualNormLoss a 0 odeGradCounterexampleNet ![0] w = 4 := by
    rw [odeResidualNormLoss_apply, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [odeCollocationResidual_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [odeGradCounterexample_res2, show (4 : ℝ) ^ 2 = 4 ^ 2 by rfl, Real.sqrt_sq (by norm_num)]
  have hres_ne : odeCollocationResidual a 0 odeGradCounterexampleNet ![0] w ≠ 0 := by
    rw [← norm_ne_zero_iff, ← odeResidualNormLoss_apply, hnorm_val]; norm_num
  have hlhs :
      fderiv ℝ (odeResidualNormLoss a 0 odeGradCounterexampleNet ![0]) w (Pi.single 0 1) = 2 := by
    rw [fderiv_odeResidualNormLoss a 0 contDiff_odeGradCounterexampleNet ![0] hres_ne,
      hnorm_val, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [odeGradCounterexample_mixed_sum w, odeGradCounterexample_res2]; norm_num
  have hrhs : paperOdeGradFormula a (odeResidualNormLoss a 0 odeGradCounterexampleNet ![0] w)
      odeGradCounterexampleNet w 0 0 = 4 := by
    rw [paperOdeGradFormula_def, hnorm_val, odeGradCounterexample_mixed_sum w,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- Counterexample for the squared residual loss: at $w = (2)$, the true weight derivative of
`odeResidualSqLoss` is $16$, whereas `paperOdeGradFormula` with `odeResidualSqLoss` evaluates to
$8$. -/
theorem odeResidualSqLoss_grad_ne_paperOdeGradFormula :
    let a : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let w : Fin 1 → ℝ := ![(2 : ℝ)]
    fderiv ℝ (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0]) w (Pi.single 0 1) ≠
      paperOdeGradFormula a (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w)
        odeGradCounterexampleNet w 0 0 := by
  intro a w
  have hlhs :
      fderiv ℝ (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0]) w (Pi.single 0 1) = 16 := by
    rw [fderiv_odeResidualSqLoss_singleton a 0 contDiff_odeGradCounterexampleNet 0 w
      (Pi.single 0 1), odeGradCounterexample_res2, odeGradCounterexample_mixed_sum w]; norm_num
  have hsq_val : odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w = 16 := by
    rw [odeResidualSqLoss_eq_sum, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [odeGradCounterexample_res2]; norm_num
  have hrhs : paperOdeGradFormula a (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w)
      odeGradCounterexampleNet w 0 0 = 8 := by
    rw [paperOdeGradFormula_def, hsq_val, odeGradCounterexample_mixed_sum w,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- Sign-reversal counterexample for the squared residual loss: at $w' = (-1)$, the true
squared-loss weight derivative is strictly negative ($-8 < 0$), whereas `paperOdeGradFormula` is
strictly positive ($+4 > 0$) because $\sqrt{L} \ge 0$ discards the residual sign. -/
theorem odeResidualSqLoss_grad_opposite_sign_paperOdeGradFormula :
    let a : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let w' : Fin 1 → ℝ := ![(-1 : ℝ)]
    fderiv ℝ (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0]) w' (Pi.single 0 1) < 0 ∧
      0 < paperOdeGradFormula a (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w')
        odeGradCounterexampleNet w' 0 0 := by
  intro a w'
  have hres_val : linearOdeResidual a 0 (odeGradCounterexampleNet w') 0 = -2 :=
    (odeGradCounterexample_residual (-1)).trans (by norm_num)
  have hlhs :
      fderiv ℝ (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0]) w' (Pi.single 0 1) = -8 := by
    rw [fderiv_odeResidualSqLoss_singleton a 0 contDiff_odeGradCounterexampleNet 0 w'
      (Pi.single 0 1), hres_val, odeGradCounterexample_mixed_sum w']; norm_num
  have hsq_val : odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w' = 4 := by
    rw [odeResidualSqLoss_eq_sum, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [hres_val]; norm_num
  have hrhs : paperOdeGradFormula a (odeResidualSqLoss a 0 odeGradCounterexampleNet ![0] w')
      odeGradCounterexampleNet w' 0 0 = 4 := by
    rw [paperOdeGradFormula_def, hsq_val, odeGradCounterexample_mixed_sum w',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hlhs, hrhs]; constructor <;> norm_num

private lemma odeGradCounterexample_collocation_ne_zero :
    odeCollocationResidual (n := 1) (fun _ _ ↦ 1) 0
      odeGradCounterexampleNet ![0] ![(2 : ℝ)] ≠ 0 := fun h0 ↦ by
  have hq := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
  simp only [odeCollocationResidual_apply, Matrix.cons_val_zero, PiLp.zero_apply] at hq
  linarith [odeGradCounterexample_res2]

/-- Universally quantified disproof of Eq. (8) (`arxiv.tex:207`) for the unsquared
Euclidean residual loss on $C^{n+1}$ networks. -/
theorem not_forall_fderiv_odeResidualNormLoss_eq_paperOdeGradFormula :
    ¬ ∀ (n P : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
        (N : (Fin P → ℝ) → ℝ → ℝ),
        ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N) →
        ∀ (w : Fin P → ℝ) (x : ℝ) (p : Fin P),
          odeCollocationResidual a rhs N ![x] w ≠ 0 →
          fderiv ℝ (odeResidualNormLoss a rhs N ![x]) w (Pi.single p 1) =
            paperOdeGradFormula a (odeResidualNormLoss a rhs N ![x] w) N w x p := fun h ↦
  odeResidualNormLoss_grad_ne_paperOdeGradFormula
    (h 1 1 (fun _ _ ↦ 1) 0 odeGradCounterexampleNet contDiff_odeGradCounterexampleNet
      ![2] 0 0 odeGradCounterexample_collocation_ne_zero)

/-- Universally quantified disproof of Eq. (8) (`arxiv.tex:207`) for the squared Euclidean
residual loss on $C^{n+1}$ networks. -/
theorem not_forall_fderiv_odeResidualSqLoss_eq_paperOdeGradFormula :
    ¬ ∀ (n P : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
        (N : (Fin P → ℝ) → ℝ → ℝ),
        ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry N) →
        ∀ (w : Fin P → ℝ) (x : ℝ) (p : Fin P),
          odeCollocationResidual a rhs N ![x] w ≠ 0 →
          fderiv ℝ (odeResidualSqLoss a rhs N ![x]) w (Pi.single p 1) =
            paperOdeGradFormula a (odeResidualSqLoss a rhs N ![x] w) N w x p := fun h ↦
  odeResidualSqLoss_grad_ne_paperOdeGradFormula
    (h 1 1 (fun _ _ ↦ 1) 0 odeGradCounterexampleNet contDiff_odeGradCounterexampleNet
      ![2] 0 0 odeGradCounterexample_collocation_ne_zero)

/-- Universal refutation of Eq. (8) (`arxiv.tex:207`) specialized to canonical 1-node exponential
ELMs `elmEval Real.exp layer β ![x]` ($P = 1$, $n = 1$, $a_0 = a_1 = 1$, nonzero residual). -/
theorem not_forall_elmEval_odeResidualNormLoss_eq_paperOdeGradFormula :
    ¬ ∀ (layer : NeuralNetwork.AffineLayer 1 1) (rhs : ℝ → ℝ)
        (β : Fin 1 → ℝ) (x : ℝ) (p : Fin 1),
        let N : (Fin 1 → ℝ) → ℝ → ℝ := fun w y ↦ elmEval Real.exp layer w ![y]
        let a : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
        odeCollocationResidual a rhs N ![x] β ≠ 0 →
        fderiv ℝ (odeResidualNormLoss a rhs N ![x]) β (Pi.single p 1) =
          paperOdeGradFormula a (odeResidualNormLoss a rhs N ![x] β) N β x p := by
  intro h
  let layer₀ : NeuralNetwork.AffineLayer 1 1 := ⟨Matrix.of ![![(1 : ℝ)]], ![0]⟩
  have hNet_pt : ∀ w y, elmEval Real.exp layer₀ w ![y] = odeGradCounterexampleNet w y :=
    fun w y ↦ (odeGradCounterexampleNet_eq_elmEval w y).symm
  have hspec := h layer₀ 0 ![2] 0 0
  dsimp only at hspec
  simp only [hNet_pt] at hspec
  exact odeResidualNormLoss_grad_ne_paperOdeGradFormula
    (hspec odeGradCounterexample_collocation_ne_zero)

/-- Standing-hypothesis non-vacuity witness for Section 5.1: exhibits a non-degenerate canonical
1-node exponential ELM ($n = 1 > 0$, $P = 1 > 0$, $a_0 = a_1 = 1$) satisfying joint $C^\infty$
smoothness (`contDiff_uncurry_elmEval`), nonzero collocation residual, both exact gradient formulas
(`fderiv_odeResidualNormLoss_singleton` and `fderiv_odeResidualSqLoss_singleton`), and strict
refutation of `paperOdeGradFormula`. -/
theorem exists_odeGrad_nonvacuous_witness :
    ∃ (n P : ℕ) (a : Fin (n + 1) → ℝ → ℝ) (rhs : ℝ → ℝ)
      (layer : NeuralNetwork.AffineLayer 1 P) (β : Fin P → ℝ) (x : ℝ) (p : Fin P),
      0 < n ∧ 0 < P ∧ (∀ m : Fin (n + 1), a m x = 1) ∧
      ContDiff ℝ ⊤
        (Function.uncurry fun (w : Fin P → ℝ) (y : ℝ) ↦ elmEval Real.exp layer w ![y]) ∧
      let N : (Fin P → ℝ) → ℝ → ℝ := fun w y ↦ elmEval Real.exp layer w ![y]
      odeCollocationResidual a rhs N ![x] β ≠ 0 ∧
      linearOdeResidual a rhs (N β) x ≠ 0 ∧
      fderiv ℝ (odeResidualNormLoss a rhs N ![x]) β (Pi.single p 1) =
        (odeResidualNormLoss a rhs N ![x] β)⁻¹ * linearOdeResidual a rhs (N β) x *
          (∑ m : Fin (n + 1), a m x *
            iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) β (Pi.single p 1)) x) ∧
      fderiv ℝ (odeResidualSqLoss a rhs N ![x]) β (Pi.single p 1) =
        2 * linearOdeResidual a rhs (N β) x *
          (∑ m : Fin (n + 1), a m x *
            iteratedDeriv m (fun y ↦ fderiv ℝ (fun w' ↦ N w' y) β (Pi.single p 1)) x) ∧
      fderiv ℝ (odeResidualNormLoss a rhs N ![x]) β (Pi.single p 1) ≠
        paperOdeGradFormula a (odeResidualNormLoss a rhs N ![x] β) N β x p ∧
      fderiv ℝ (odeResidualSqLoss a rhs N ![x]) β (Pi.single p 1) ≠
        paperOdeGradFormula a (odeResidualSqLoss a rhs N ![x] β) N β x p := by
  let layer₀ : NeuralNetwork.AffineLayer 1 1 := ⟨Matrix.of ![![(1 : ℝ)]], ![0]⟩
  refine ⟨1, 1, fun _ _ ↦ 1, 0, layer₀, ![2], 0, 0, Nat.one_pos, Nat.one_pos,
    fun _ ↦ rfl, contDiff_uncurry_elmEval (k := ⊤) Real.contDiff_exp layer₀, ?_⟩
  dsimp only
  have hNet_pt : ∀ w y, elmEval Real.exp layer₀ w ![y] = odeGradCounterexampleNet w y :=
    fun w y ↦ (odeGradCounterexampleNet_eq_elmEval w y).symm
  simp only [hNet_pt]
  have hres_ne : linearOdeResidual (n := 1) (fun _ _ ↦ 1) 0
      (odeGradCounterexampleNet ![(2 : ℝ)]) 0 ≠ 0 := by
    rw [odeGradCounterexample_res2]; norm_num
  refine ⟨odeGradCounterexample_collocation_ne_zero, hres_ne,
    fderiv_odeResidualNormLoss_singleton (n := 1) (fun _ _ ↦ 1) 0
      contDiff_odeGradCounterexampleNet 0 hres_ne (Pi.single 0 1),
    fderiv_odeResidualSqLoss_singleton (n := 1) (fun _ _ ↦ 1) 0
      contDiff_odeGradCounterexampleNet 0 ![2] (Pi.single 0 1),
    odeResidualNormLoss_grad_ne_paperOdeGradFormula,
    odeResidualSqLoss_grad_ne_paperOdeGradFormula⟩

end Papers.arxiv_2508_05921

end
