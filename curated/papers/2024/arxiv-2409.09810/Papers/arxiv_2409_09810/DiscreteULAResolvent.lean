module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.DiscreteULAContraction

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Discrete ULA Resolvent for Block-Dominant Stein–Poisson Equations

Smooth-RHS existence and block-`ℓ₁` gradient control for the whole-space elliptic Stein–Poisson
equation `Δ u - ⟪∇ V, ∇ u⟫_ℝ = φ` under uniform block-diagonal Hessian dominance, via the
iterated Euler–ULA semigroup `P_h^k φ`, its discrete resolvent
`u_h(x) = -h ∑' k, (P_h^k φ(x) - P_h^k φ(0))`, uniform-in-`h` `C³` bounds, Taylor expansion of
`(P_h u_h - u_h) / h`, and global `C²` diagonal compactness (`h → 0+`).

## Main declarations

* `Papers.«arxiv-2409.09810».exists_smooth_stein_poisson_solution_of_block_dominance`: global `C²`
  existence, bounded second derivative, globally Lipschitz Hessian, and block-`ℓ₁` gradient bound
  `∑ j, B j ≤ κ⁻¹ * ∑ j, g j` for `C³` mean-zero observables `φ` with blockwise bounded gradients
  and bounded `D² φ, D³ φ`.

## Source correspondence

* `arXiv:2409.09810v2` (`final.tex`), Appendix B.1.1 (`\label{lem:PoisGrad}`, lines 1054–1133):
  iterated ULA contraction, higher-order derivative summation, resolvent identity, and zero
  step-size limit.

## Formalization notes

None.
-/

public section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 1: Geometric Polynomial Sums and `ulaOp` Linearity -/

section GeometricSeriesAndLinearity

private lemma sum_geometric_le_inv_self {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq hq1.ne N, show q ^ N - 1 = -(1 - q ^ N) by ring,
    show q - 1 = -(1 - q) by ring, neg_div_neg_eq, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith [pow_nonneg hq0 N])

private lemma sum_range_geom_identity (q : ℝ) (N : ℕ) :
    (1 - q) * ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k + (N : ℝ) * q ^ N =
      ∑ k ∈ Finset.range N, q ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ← ih]; push_cast; ring

private lemma sum_range_sq_geom_identity (q : ℝ) (N : ℕ) :
    (1 - q) * ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * q ^ k + (N : ℝ) ^ 2 * q ^ N =
      ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * q ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ← ih]; push_cast; ring

private lemma sum_range_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum_geom : ∑ k ∈ Finset.range N, q ^ (k + 1) ≤ (1 - q)⁻¹ := by
    calc ∑ k ∈ Finset.range N, q ^ (k + 1) = q * ∑ k ∈ Finset.range N, q ^ k := by
          simp_rw [pow_succ', ← Finset.mul_sum]
      _ ≤ 1 * (1 - q)⁻¹ := mul_le_mul hq1.le (sum_geometric_le_inv_self hq0 hq1 N)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) zero_le_one
      _ = (1 - q)⁻¹ := one_mul _
  have hid := sum_range_geom_identity q N
  have hnn : 0 ≤ (N : ℝ) * q ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hq0 N)
  have h1 : (1 - q) * ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k ≤ (1 - q)⁻¹ := by linarith
  exact ((le_inv_mul_iff₀ h1q).mpr (by linarith)).trans_eq (sq _).symm

private lemma sum_range_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * q ^ k ≤ 3 * (1 - q)⁻¹ ^ 3 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv_ge : 1 ≤ (1 - q)⁻¹ := one_le_inv₀ h1q |>.mpr (by linarith)
  have hinv_le : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ 2 := by nlinarith
  have hrhs : ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * q ^ (k + 1) ≤ 3 * (1 - q)⁻¹ ^ 2 := by
    calc ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * q ^ (k + 1)
        = 2 * q * ∑ k ∈ Finset.range N, (k : ℝ) * q ^ k + q * ∑ k ∈ Finset.range N, q ^ k := by
          simp_rw [add_mul, Finset.sum_add_distrib, pow_succ', Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 2 * 1 * (1 - q)⁻¹ ^ 2 + 1 * (1 - q)⁻¹ := add_le_add
          (mul_le_mul (by linarith) (sum_range_mul_pow_le hq0 hq1 N)
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hq0 k))
            (by positivity))
          (mul_le_mul hq1.le (sum_geometric_le_inv_self hq0 hq1 N)
            (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq0 k) zero_le_one)
      _ ≤ 3 * (1 - q)⁻¹ ^ 2 := by linarith
  have hid := sum_range_sq_geom_identity q N
  have hnn : 0 ≤ (N : ℝ) ^ 2 * q ^ N := mul_nonneg (sq_nonneg _) (pow_nonneg hq0 N)
  have h1 : (1 - q) * ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * q ^ k ≤ 3 * (1 - q)⁻¹ ^ 2 := by
    linarith
  calc ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * q ^ k
      ≤ (1 - q)⁻¹ * (3 * (1 - q)⁻¹ ^ 2) := (le_inv_mul_iff₀ h1q).mpr h1
    _ = 3 * (1 - q)⁻¹ ^ 3 := by ring

private lemma tsum_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) ∧ ∑' k : ℕ, (k : ℝ) * q ^ k ≤ (1 - q)⁻¹ ^ 2 :=
  ⟨summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hq0 k))
      (sum_range_mul_pow_le hq0 hq1),
    Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hq0 k))
      (sum_range_mul_pow_le hq0 hq1)⟩

private lemma tsum_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * q ^ k) ∧
      ∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k ≤ 3 * (1 - q)⁻¹ ^ 3 :=
  ⟨summable_of_sum_range_le (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq0 k))
      (sum_range_sq_mul_pow_le hq0 hq1),
    Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq0 k))
      (sum_range_sq_mul_pow_le hq0 hq1)⟩

private lemma integrable_norm_stdGaussian {n : ℕ} :
    Integrable (fun ξ : GridSpace n ↦ ‖ξ‖) (stdGaussian (GridSpace n)) :=
  (integrable_norm_pow_stdGaussian 1).congr (Eventually.of_forall fun ξ ↦ by simp)

private lemma ulaOp_integrable_of_linear_growth {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ)
    {f : GridSpace n → ℝ} (hf_cont : Continuous f) {A B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ x, |f x| ≤ A + B * ‖x‖) (x : GridSpace n) :
    Integrable (fun ξ : GridSpace n ↦ f (ulaMap V h x ξ)) (stdGaussian (GridSpace n)) := by
  have hm : AEStronglyMeasurable (fun ξ : GridSpace n ↦ f (ulaMap V h x ξ))
      (stdGaussian (GridSpace n)) := by
    have hcu : Continuous (fun ξ : GridSpace n ↦ ulaMap V h x ξ) := by
      simp_rw [ulaMap_def]
      exact continuous_const.add (continuous_const_smul (Real.sqrt (2 * h)))
    exact (hf_cont.comp hcu).aestronglyMeasurable
  have hmaj : Integrable (fun ξ : GridSpace n ↦
      A + B * ‖x - h • ∇ V x‖ + B * Real.sqrt (2 * h) * ‖ξ‖) (stdGaussian (GridSpace n)) :=
    (integrable_const _).add (integrable_norm_stdGaussian.const_mul (B * Real.sqrt (2 * h)))
  refine hmaj.mono' hm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hula : ‖ulaMap V h x ξ‖ ≤ ‖x - h • ∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
    rw [ulaMap_def]
    calc ‖x - h • ∇ V x + Real.sqrt (2 * h) • ξ‖
        ≤ ‖x - h • ∇ V x‖ + ‖Real.sqrt (2 * h) • ξ‖ := norm_add_le _ _
      _ = ‖x - h • ∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc |f (ulaMap V h x ξ)| ≤ A + B * ‖ulaMap V h x ξ‖ := hf_bd _
    _ ≤ A + B * (‖x - h • ∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖) := by gcongr
    _ = A + B * ‖x - h • ∇ V x‖ + B * Real.sqrt (2 * h) * ‖ξ‖ := by ring

private lemma integrable_of_fderiv_le {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ)
    {f : GridSpace n → ℝ} (hf : Differentiable ℝ f) {B₁ : ℝ} (hB1 : 0 ≤ B₁)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (x : GridSpace n) :
    Integrable (fun ξ : GridSpace n ↦ f (ulaMap V h x ξ)) (stdGaussian (GridSpace n)) := by
  have hbd : ∀ y, |f y| ≤ |f 0| + B₁ * ‖y‖ := fun y ↦ by
    have hdiff := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z)
      (fun z _ ↦ hf1 z) (mem_univ 0) (mem_univ y)
    rw [sub_zero, Real.norm_eq_abs] at hdiff
    linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]
  exact ulaOp_integrable_of_linear_growth V h hf.continuous hB1 hbd x

private lemma ulaOp_const {n : ℕ} (V : GridSpace n → ℝ) (h c : ℝ) (x : GridSpace n) :
    ulaOp V h (fun _ ↦ c) x = c := by
  simp [ulaOp_def]

private lemma ulaOp_const_mul {n : ℕ} (V : GridSpace n → ℝ) (h c : ℝ) (f : GridSpace n → ℝ)
    (x : GridSpace n) : ulaOp V h (fun y ↦ c * f y) x = c * ulaOp V h f x := by
  simp [ulaOp_def, integral_const_mul]

private lemma ulaOp_sub {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) {f g : GridSpace n → ℝ}
    (x : GridSpace n)
    (hf : Integrable (fun ξ ↦ f (ulaMap V h x ξ)) (stdGaussian (GridSpace n)))
    (hg : Integrable (fun ξ ↦ g (ulaMap V h x ξ)) (stdGaussian (GridSpace n))) :
    ulaOp V h (fun y ↦ f y - g y) x = ulaOp V h f x - ulaOp V h g x := by
  simp only [ulaOp_def]
  exact integral_sub hf hg

private lemma ulaOp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (V : GridSpace n → ℝ) (h : ℝ)
    (f : ι → GridSpace n → ℝ) (x : GridSpace n)
    (hf : ∀ i ∈ s, Integrable (fun ξ ↦ f i (ulaMap V h x ξ)) (stdGaussian (GridSpace n))) :
    ulaOp V h (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, ulaOp V h (f i) x := by
  simp only [ulaOp_def]
  exact integral_finsetSum s hf

end GeometricSeriesAndLinearity

/-! ### Section 2: Iterated ULA Powers and Uniform-in-`h` Resolvent Bounds -/

section IteratedULA

private noncomputable def ulaPow {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) :
    ℕ → (GridSpace n → ℝ) → GridSpace n → ℝ
  | 0, f => f
  | k + 1, f => ulaOp V h (ulaPow V h k f)

private lemma ulaPow_zero {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) (f : GridSpace n → ℝ) :
    ulaPow V h 0 f = f := rfl

private lemma ulaPow_succ {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) (k : ℕ)
    (f : GridSpace n → ℝ) :
    ulaPow V h (k + 1) f = ulaOp V h (ulaPow V h k f) := rfl

private noncomputable def blockGradStep {n m : ℕ}
    (M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ)
    (h : ℝ) (g : Fin (n / m) × Fin (n / m) → ℝ) :
    ℕ → Fin (n / m) × Fin (n / m) → ℝ
  | 0 => g
  | k + 1 => fun j ↦
      (1 - h * M j j) * blockGradStep M h g k j +
        ∑ i ∈ Finset.univ.erase j, h * M i j * blockGradStep M h g k i

private lemma blockGradStep_nonneg {n m : ℕ}
    {L₂ : ℝ} {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ}
    (hMsym : M.IsSymm) (hMnn : ∀ j k, j ≠ k → 0 ≤ M j k) (hMdiag : ∀ j, M j j ≤ L₂)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j) (k : ℕ)
    (j : Fin (n / m) × Fin (n / m)) :
    0 ≤ blockGradStep M h g k j := by
  induction k generalizing j with
  | zero => exact hg_nn j
  | succ k ih =>
    dsimp [blockGradStep]
    have hdiag_nn : 0 ≤ 1 - h * M j j := by have := hMdiag j; nlinarith
    refine add_nonneg (mul_nonneg hdiag_nn (ih j)) (Finset.sum_nonneg fun i hi ↦ ?_)
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hsym : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym i) j
    have hMij : 0 ≤ M i j := by rw [← hsym]; exact hMnn j i hij.symm
    exact mul_nonneg (mul_nonneg hh0 hMij) (ih i)

private lemma sum_blockGradStep_le {n m : ℕ}
    {κ L₂ : ℝ} {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ}
    (hMsym : M.IsSymm) (hMnn : ∀ j k, j ≠ k → 0 ≤ M j k) (hMdiag : ∀ j, κ ≤ M j j ∧ M j j ≤ L₂)
    (hrow : ∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (hκ_le : h * κ ≤ 1)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j) (k : ℕ) :
    ∑ j, blockGradStep M h g k j ≤ (1 - h * κ) ^ k * ∑ j, g j := by
  induction k with
  | zero => simp [blockGradStep]
  | succ k ih =>
    have h1κ : 0 ≤ 1 - h * κ := by linarith
    have hswap : ∑ j, ∑ i ∈ Finset.univ.erase j, h * M i j * blockGradStep M h g k i =
        ∑ i, (∑ j ∈ Finset.univ.erase i, h * M i j) * blockGradStep M h g k i := by
      have h1 : ∀ j, ∑ i ∈ Finset.univ.erase j, h * M i j * blockGradStep M h g k i =
          ∑ i, if i = j then 0 else h * M i j * blockGradStep M h g k i := fun j ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1).symm
      have h2 : ∀ i, ∑ j, (if i = j then 0 else h * M i j * blockGradStep M h g k i) =
          (∑ j ∈ Finset.univ.erase i, h * M i j) * blockGradStep M h g k i := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_mul]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp [(Finset.mem_erase.mp hj).1.symm]
      simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [h2]
    calc ∑ j, blockGradStep M h g (k + 1) j
        = ∑ j, (1 - h * M j j) * blockGradStep M h g k j +
            ∑ j, ∑ i ∈ Finset.univ.erase j, h * M i j * blockGradStep M h g k i := by
            simp_rw [blockGradStep, Finset.sum_add_distrib]
      _ = ∑ i, ((1 - h * M i i) + ∑ j ∈ Finset.univ.erase i, h * M i j) *
              blockGradStep M h g k i := by
            rw [hswap, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, (1 - h * κ) * blockGradStep M h g k i := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
              (blockGradStep_nonneg hMsym hMnn (fun j ↦ (hMdiag j).2) hh0 hhL hg_nn k i)
            rw [← Finset.mul_sum]
            nlinarith [hrow i]
      _ = (1 - h * κ) * ∑ i, blockGradStep M h g k i := by rw [Finset.mul_sum]
      _ ≤ (1 - h * κ) * ((1 - h * κ) ^ k * ∑ j, g j) :=
            mul_le_mul_of_nonneg_left ih h1κ
      _ = (1 - h * κ) ^ (k + 1) * ∑ j, g j := by ring

private lemma norm_gradient_le_sum_imageBlock_bound {n m : ℕ} {hm : m ∣ n} {f : GridSpace n → ℝ}
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg : ∀ x j, ‖imageBlock hm j (∇ f x)‖ ≤ g j)
    (x : GridSpace n) :
    ‖fderiv ℝ f x‖ ≤ ∑ j, g j := by
  rw [← TauCeti.norm_gradient_eq_norm_fderiv]
  calc ‖∇ f x‖ = ‖∑ j, embedImageBlock hm j (imageBlock hm j (∇ f x))‖ := by
        rw [sum_embedImageBlock_imageBlock]
    _ ≤ ∑ j, ‖embedImageBlock hm j (imageBlock hm j (∇ f x))‖ := norm_sum_le _ _
    _ = ∑ j, ‖imageBlock hm j (∇ f x)‖ := by simp [norm_embedImageBlock]
    _ ≤ ∑ j, g j := Finset.sum_le_sum fun j _ ↦ hg x j

private lemma ulaPow_bounds {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ} (hMsym : M.IsSymm)
    (hMnn : ∀ j k, j ≠ k → 0 ≤ M j k) (hMdiag : ∀ j, κ ≤ M j j ∧ M j j ≤ L₂)
    (hdiag : ∀ x j (u : GridSpace m),
      M j j * ‖u‖ ^ 2 ≤ ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ)
    (hoff : ∀ x j k, j ≠ k → ∀ (u : GridSpace m),
      ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖)
    (hrow : ∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1 / 2)
    {φ : GridSpace n → ℝ} (hφ : ContDiff ℝ 3 φ)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hg_blk : ∀ x j, ‖imageBlock hm j (∇ φ x)‖ ≤ g j)
    {B₂ B₃ : ℝ} (hB2 : 0 ≤ B₂) (hB3 : 0 ≤ B₃)
    (hφ2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B₂) (hφ3 : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ B₃)
    (k : ℕ) :
    let r := 1 - h * κ
    let G := ∑ j, g j
    let b₂ := r ^ k * (B₂ + 2 * (k : ℝ) * h * L₃ * G)
    let b₃ := r ^ k * (B₃ + 2 * (k : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
      6 * (k : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G)
    ContDiff ℝ 3 (ulaPow V h k φ) ∧
      (∀ x j, ‖imageBlock hm j (∇ (ulaPow V h k φ) x)‖ ≤ blockGradStep M h g k j) ∧
      (∀ x, ‖fderiv ℝ (ulaPow V h k φ) x‖ ≤ r ^ k * G) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (ulaPow V h k φ) x‖ ≤ b₂) ∧
      (∀ x, ‖iteratedFDeriv ℝ 3 (ulaPow V h k φ) x‖ ≤ b₃) := by
  obtain ⟨_, hκ, _, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  have hhL1 : h * L₂ ≤ 1 := by linarith
  have hκ_le : h * κ ≤ 1 / 2 := by
    obtain ⟨hm_pos, _, _, _, _, hMd, _, _, _⟩ := kappa_le_compMat_diag_le_L2 hn hV
    have hq : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
    let j₀ : Fin (n / m) × Fin (n / m) := (⟨0, hq⟩, ⟨0, hq⟩)
    nlinarith [(hMd j₀).1.trans (hMd j₀).2]
  have hκ_le1 : h * κ ≤ 1 := by linarith
  have hr_ge : 1 / 2 ≤ 1 - h * κ := by linarith
  have hr_nn : 0 ≤ 1 - h * κ := by linarith
  have hG_nn : 0 ≤ ∑ j, g j := Finset.sum_nonneg fun j _ ↦ hg_nn j
  induction k with
  | zero =>
    refine ⟨hφ, fun x j ↦ hg_blk x j, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simpa [ulaPow_zero] using norm_gradient_le_sum_imageBlock_bound hg_blk x
    · simpa [ulaPow_zero] using hφ2 x
    · simpa [ulaPow_zero] using hφ3 x
  | succ k ih =>
    rcases ih with ⟨hcd_k, hblk_k, hf1_k, hf2_k, hf3_k⟩
    set r : ℝ := 1 - h * κ
    set G : ℝ := ∑ j, g j
    set b₂k : ℝ := r ^ k * (B₂ + 2 * (k : ℝ) * h * L₃ * G)
    set b₃k : ℝ := r ^ k * (B₃ + 2 * (k : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
      6 * (k : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G)
    have hb1_nn : 0 ≤ r ^ k * G := by positivity
    have hb2_nn : 0 ≤ b₂k := by positivity
    have hb3_nn : 0 ≤ b₃k := by positivity
    have hg_nn_k : ∀ j, 0 ≤ blockGradStep M h g k j :=
      blockGradStep_nonneg hMsym hMnn (fun j ↦ (hMdiag j).2) hh0 hhL1 hg_nn k
    have hcd_next : ContDiff ℝ 3 (ulaPow V h (k + 1) φ) :=
      (ulaOp_contDiff_and_iteratedFDeriv hV hh0 hhL1 hn hcd_k hb1_nn hf1_k hf2_k hf3_k).1
    have hblk_next : ∀ x j,
        ‖imageBlock hm j (∇ (ulaPow V h (k + 1) φ) x)‖ ≤ blockGradStep M h g (k + 1) j :=
      fun x j ↦ ulaOp_block_grad_le hn hV hMsym hMdiag hdiag hoff hh0 hhL1 hcd_k
        hg_nn_k hblk_k hf2_k hf3_k x j
    have hf1_next : ∀ x, ‖fderiv ℝ (ulaPow V h (k + 1) φ) x‖ ≤ r ^ (k + 1) * G := fun x ↦
      (norm_gradient_le_sum_imageBlock_bound hblk_next x).trans
        (sum_blockGradStep_le hMsym hMnn hMdiag hrow hh0 hhL1 hκ_le1 hg_nn (k + 1))
    have hf2_next : ∀ x, ‖iteratedFDeriv ℝ 2 (ulaPow V h (k + 1) φ) x‖ ≤
        r ^ (k + 1) * (B₂ + 2 * ((k + 1 : ℕ) : ℝ) * h * L₃ * G) := fun x ↦ by
      have hstep := ulaOp_hess_norm_le hn hV hh0 hhL1 hcd_k hb1_nn hb2_nn hf1_k hf2_k hf3_k x
      have h12r : r ^ k ≤ 2 * r ^ (k + 1) := by
        calc r ^ k = 1 * r ^ k := (one_mul _).symm
          _ ≤ (2 * r) * r ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_nn k)
          _ = 2 * r ^ (k + 1) := by rw [pow_succ']; ring
      have hterm : h * L₃ * (r ^ k * G) ≤ 2 * h * L₃ * G * r ^ (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left h12r (by positivity : 0 ≤ h * L₃ * G)
        linarith
      calc ‖iteratedFDeriv ℝ 2 (ulaPow V h (k + 1) φ) x‖
          ≤ r * b₂k + h * L₃ * (r ^ k * G) := hstep
        _ ≤ r * b₂k + 2 * h * L₃ * G * r ^ (k + 1) := add_le_add le_rfl hterm
        _ = r ^ (k + 1) * (B₂ + 2 * ((k + 1 : ℕ) : ℝ) * h * L₃ * G) := by
            simp only [b₂k, Nat.cast_add, Nat.cast_one, pow_succ']; ring
    have hf3_next : ∀ x, ‖iteratedFDeriv ℝ 3 (ulaPow V h (k + 1) φ) x‖ ≤
        r ^ (k + 1) * (B₃ + 2 * ((k + 1 : ℕ) : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
          6 * ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G) := fun x ↦ by
      have hstep := ulaOp_third_norm_le hn hV hh0 hhL1 hcd_k hb1_nn hb2_nn hb3_nn
        hf1_k hf2_k hf3_k x
      have h12r : r ^ k ≤ 2 * r ^ (k + 1) :=
        (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * r)
          (pow_nonneg hr_nn k)).trans_eq (by rw [pow_succ']; ring) |>.trans_eq' (one_mul _)
      have hC1 : h * (3 * L₃ * B₂ + L₄ * G) * r ^ k ≤
          2 * h * (3 * L₃ * B₂ + L₄ * G) * r ^ (k + 1) :=
        (mul_le_mul_of_nonneg_left h12r (by positivity)).trans_eq (by ring)
      have hC2 : 6 * (k : ℝ) * h ^ 2 * L₃ ^ 2 * G * r ^ k ≤
          12 * (k : ℝ) * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1) :=
        (mul_le_mul_of_nonneg_left h12r (by positivity)).trans_eq (by ring)
      have hsplit : h * (3 * L₃ * b₂k + L₄ * (r ^ k * G)) =
          h * (3 * L₃ * B₂ + L₄ * G) * r ^ k + 6 * (k : ℝ) * h ^ 2 * L₃ ^ 2 * G * r ^ k := by
        simp only [b₂k]; ring
      have hksq : ((k : ℝ) ^ 2 + 2 * (k : ℝ)) * (6 * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1)) ≤
          ((k : ℝ) + 1) ^ 2 * (6 * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      calc ‖iteratedFDeriv ℝ 3 (ulaPow V h (k + 1) φ) x‖
          ≤ r * b₃k + h * (3 * L₃ * b₂k + L₄ * (r ^ k * G)) := hstep
        _ = r * b₃k + h * (3 * L₃ * B₂ + L₄ * G) * r ^ k +
              6 * (k : ℝ) * h ^ 2 * L₃ ^ 2 * G * r ^ k := by rw [hsplit]; ring
        _ ≤ r * b₃k + 2 * h * (3 * L₃ * B₂ + L₄ * G) * r ^ (k + 1) +
              12 * (k : ℝ) * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1) := by linarith
        _ = r ^ (k + 1) * (B₃ + 2 * ((k : ℝ) + 1) * h * (3 * L₃ * B₂ + L₄ * G)) +
              ((k : ℝ) ^ 2 + 2 * (k : ℝ)) * (6 * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1)) := by
            simp only [b₃k, pow_succ']; ring
        _ ≤ r ^ (k + 1) * (B₃ + 2 * ((k : ℝ) + 1) * h * (3 * L₃ * B₂ + L₄ * G)) +
              ((k : ℝ) + 1) ^ 2 * (6 * h ^ 2 * L₃ ^ 2 * G * r ^ (k + 1)) :=
            add_le_add le_rfl hksq
        _ = r ^ (k + 1) * (B₃ + 2 * ((k + 1 : ℕ) : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
              6 * ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G) := by push_cast; ring
    exact ⟨hcd_next, hblk_next, hf1_next, hf2_next, hf3_next⟩

end IteratedULA

/-! ### Section 3: Fixed-`h` Discrete Resolvent Solution and ULA Taylor Generator -/

section FixedStepResolvent

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private noncomputable def ulaResolventPartial {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ)
    (φ : GridSpace n → ℝ) (N : ℕ) (x : GridSpace n) : ℝ :=
  ∑ k ∈ Finset.range N, (-h) * (ulaPow V h k φ x - ulaPow V h k φ 0)

private noncomputable def ulaResolvent {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ)
    (φ : GridSpace n → ℝ) (x : GridSpace n) : ℝ :=
  ∑' k : ℕ, (-h) * (ulaPow V h k φ x - ulaPow V h k φ 0)

private lemma exists_fixed_step_resolvent {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {φ : GridSpace n → ℝ} (hφ : ContDiff ℝ 3 φ)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hg_blk : ∀ x j, ‖imageBlock hm j (∇ φ x)‖ ≤ g j)
    {B₂ B₃ : ℝ} (hB2 : 0 ≤ B₂) (hB3 : 0 ≤ B₃)
    (hφ2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B₂) (hφ3 : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ B₃)
    {h : ℝ} (hh0 : 0 < h) (hhL : h * L₂ ≤ 1 / 2) :
    let G := ∑ j, g j
    let C₂ := κ⁻¹ * B₂ + 2 * L₃ * G * κ⁻¹ ^ 2
    let C₃ := κ⁻¹ * B₃ + 2 * (3 * L₃ * B₂ + L₄ * G) * κ⁻¹ ^ 2 + 18 * L₃ ^ 2 * G * κ⁻¹ ^ 3
    ∃ (B : Fin (n / m) × Fin (n / m) → ℝ) (c_h : ℝ),
      ContDiff ℝ 3 (ulaResolvent V h φ) ∧
      ulaResolvent V h φ 0 = 0 ∧
      (∀ j, 0 ≤ B j) ∧
      (∑ j, B j ≤ κ⁻¹ * G) ∧
      (∀ x j, ‖imageBlock hm j (∇ (ulaResolvent V h φ) x)‖ ≤ B j) ∧
      (∀ x, ‖∇ (ulaResolvent V h φ) x‖ ≤ κ⁻¹ * G) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (ulaResolvent V h φ) x‖ ≤ C₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaResolvent V h φ))) x‖ ≤ C₃) ∧
      (∀ x, ulaOp V h (ulaResolvent V h φ) x - ulaResolvent V h φ x = h * (φ x - c_h)) := by
  obtain ⟨_, hκ, _, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  obtain ⟨_, _, M, hMsym, hMnn, hMdiag, hdiag, hoff, hrow⟩ := kappa_le_compMat_diag_le_L2 hn hV
  have hhL1 : h * L₂ ≤ 1 := by linarith
  have hG_nn : 0 ≤ ∑ j, g j := Finset.sum_nonneg fun j _ ↦ hg_nn j
  have hκ_le : h * κ ≤ 1 / 2 := by
    obtain ⟨hm_pos, _, _, _, _, hMd, _, _, _⟩ := kappa_le_compMat_diag_le_L2 hn hV
    have hq : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
    let j₀ : Fin (n / m) × Fin (n / m) := (⟨0, hq⟩, ⟨0, hq⟩)
    nlinarith [(hMd j₀).1.trans (hMd j₀).2]
  have hκ_le1 : h * κ ≤ 1 := by linarith
  set r : ℝ := 1 - h * κ
  set G : ℝ := ∑ j, g j
  have hr_nn : 0 ≤ r := by simp only [r]; linarith
  have hr_lt : r < 1 := by simp only [r]; linarith [mul_pos hh0 hκ]
  have h1r : 1 - r = h * κ := by simp only [r]; ring
  have hPow : ∀ k, ContDiff ℝ 3 (ulaPow V h k φ) ∧
      (∀ x j, ‖imageBlock hm j (∇ (ulaPow V h k φ) x)‖ ≤ blockGradStep M h g k j) ∧
      (∀ x, ‖fderiv ℝ (ulaPow V h k φ) x‖ ≤ r ^ k * G) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (ulaPow V h k φ) x‖ ≤ r ^ k * (B₂ + 2 * (k : ℝ) * h * L₃ * G)) ∧
      (∀ x, ‖iteratedFDeriv ℝ 3 (ulaPow V h k φ) x‖ ≤
        r ^ k * (B₃ + 2 * (k : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
          6 * (k : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G)) := fun k ↦
    ulaPow_bounds hn hV hMsym hMnn hMdiag hdiag hoff hrow hh0.le hhL hφ hg_nn hg_blk hB2 hB3
      hφ2 hφ3 k
  let term (k : ℕ) (x : GridSpace n) : ℝ := (-h) * (ulaPow V h k φ x - ulaPow V h k φ 0)
  have hterm_cd : ∀ k, ContDiff ℝ 3 (term k) := fun k ↦
    ((hPow k).1.sub contDiff_const).const_smul (-h)
  have hterm_f1 : ∀ k x, fderiv ℝ (term k) x = (-h) • fderiv ℝ (ulaPow V h k φ) x := fun k x ↦ by
    have hd : DifferentiableAt ℝ (ulaPow V h k φ) x :=
      (hPow k).1.differentiable (by norm_num) x
    exact ((hd.hasFDerivAt.sub_const (ulaPow V h k φ 0)).const_smul (-h)).fderiv
  have hterm_f2 : ∀ k x, fderiv ℝ (fderiv ℝ (term k)) x =
      (-h) • fderiv ℝ (fderiv ℝ (ulaPow V h k φ)) x := fun k x ↦ by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (ulaPow V h k φ)) x :=
      ((contDiff_succ_iff_fderiv (n := 2)).mp (hPow k).1).2.2.differentiable (by norm_num) x
    rw [show fderiv ℝ (term k) = fun y ↦ (-h) • fderiv ℝ (ulaPow V h k φ) y from
        funext (hterm_f1 k)]
    exact (hd2.hasFDerivAt.const_smul (-h)).fderiv
  have hterm_f3 : ∀ k x, fderiv ℝ (fderiv ℝ (fderiv ℝ (term k))) x =
      (-h) • fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaPow V h k φ))) x := fun k x ↦ by
    have h2cd : ContDiff ℝ 2 (fderiv ℝ (ulaPow V h k φ)) :=
      ((contDiff_succ_iff_fderiv (n := 2)).mp (hPow k).1).2.2
    have hd3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (ulaPow V h k φ))) x :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp h2cd).2.2.differentiable one_ne_zero x
    rw [show fderiv ℝ (fderiv ℝ (term k)) = fun y ↦ (-h) • fderiv ℝ (fderiv ℝ (ulaPow V h k φ)) y
        from funext (hterm_f2 k)]
    exact (hd3.hasFDerivAt.const_smul (-h)).fderiv
  -- Summable bounds at orders 1, 2, 3
  let u₁ (k : ℕ) : ℝ := h * r ^ k * G
  let u₂ (k : ℕ) : ℝ := h * (r ^ k * (B₂ + 2 * (k : ℝ) * h * L₃ * G))
  let u₃ (k : ℕ) : ℝ := h * (r ^ k * (B₃ + 2 * (k : ℝ) * h * (3 * L₃ * B₂ + L₄ * G) +
    6 * (k : ℝ) ^ 2 * h ^ 2 * L₃ ^ 2 * G))
  have hsum_r : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_nn hr_lt
  obtain ⟨hsum_kr, htsum_kr⟩ := tsum_mul_pow_le hr_nn hr_lt
  obtain ⟨hsum_k2r, htsum_k2r⟩ := tsum_sq_mul_pow_le hr_nn hr_lt
  have hu₁_sum : Summable u₁ := (hsum_r.mul_left h).mul_right G
  have hu₂_eq : u₂ = fun k : ℕ ↦ (h * B₂) * r ^ k + (2 * h ^ 2 * L₃ * G) * ((k : ℝ) * r ^ k) :=
    funext fun k ↦ by simp only [u₂]; ring
  have hu₂_sum : Summable u₂ := hu₂_eq ▸ (hsum_r.mul_left _).add (hsum_kr.mul_left _)
  have hu₃_eq : u₃ = fun k : ℕ ↦ (h * B₃) * r ^ k +
      (2 * h ^ 2 * (3 * L₃ * B₂ + L₄ * G)) * ((k : ℝ) * r ^ k) +
      (6 * h ^ 3 * L₃ ^ 2 * G) * ((k : ℝ) ^ 2 * r ^ k) := funext fun k ↦ by simp only [u₃]; ring
  have hu₃_sum : Summable u₃ :=
    hu₃_eq ▸ ((hsum_r.mul_left _).add (hsum_kr.mul_left _)).add (hsum_k2r.mul_left _)
  have htsum_u1 : ∑' k : ℕ, u₁ k = κ⁻¹ * G := by
    rw [show u₁ = fun k : ℕ ↦ (h * G) * r ^ k from funext fun k ↦ by simp only [u₁]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, h1r]
    field_simp
  have htsum_u2 : ∑' k : ℕ, u₂ k ≤ κ⁻¹ * B₂ + 2 * L₃ * G * κ⁻¹ ^ 2 := by
    rw [hu₂_eq, Summable.tsum_add (hsum_r.mul_left _) (hsum_kr.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, h1r]
    have h1 : (h * B₂) * (h * κ)⁻¹ = κ⁻¹ * B₂ := by field_simp
    have h2 : (2 * h ^ 2 * L₃ * G) * ∑' k : ℕ, (k : ℝ) * r ^ k ≤ 2 * L₃ * G * κ⁻¹ ^ 2 :=
      (mul_le_mul_of_nonneg_left (h1r ▸ htsum_kr) (by positivity)).trans_eq (by field_simp)
    linarith
  have htsum_u3 : ∑' k : ℕ, u₃ k ≤
      κ⁻¹ * B₃ + 2 * (3 * L₃ * B₂ + L₄ * G) * κ⁻¹ ^ 2 + 18 * L₃ ^ 2 * G * κ⁻¹ ^ 3 := by
    rw [hu₃_eq, Summable.tsum_add ((hsum_r.mul_left _).add (hsum_kr.mul_left _))
        (hsum_k2r.mul_left _),
      Summable.tsum_add (hsum_r.mul_left _) (hsum_kr.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, h1r]
    have h1 : (h * B₃) * (h * κ)⁻¹ = κ⁻¹ * B₃ := by field_simp
    have h2 : (2 * h ^ 2 * (3 * L₃ * B₂ + L₄ * G)) * ∑' k : ℕ, (k : ℝ) * r ^ k ≤
        2 * (3 * L₃ * B₂ + L₄ * G) * κ⁻¹ ^ 2 :=
      (mul_le_mul_of_nonneg_left (h1r ▸ htsum_kr) (by positivity)).trans_eq (by field_simp)
    have h3 : (6 * h ^ 3 * L₃ ^ 2 * G) * ∑' k : ℕ, (k : ℝ) ^ 2 * r ^ k ≤
        18 * L₃ ^ 2 * G * κ⁻¹ ^ 3 :=
      (mul_le_mul_of_nonneg_left (h1r ▸ htsum_k2r) (by positivity)).trans_eq (by field_simp; ring)
    linarith
  have hu₁_bd : ∀ k x, ‖fderiv ℝ (term k) x‖ ≤ u₁ k := fun k x ↦ by
    rw [hterm_f1 k x, norm_smul, norm_neg, Real.norm_of_nonneg hh0.le]
    simpa only [u₁, mul_assoc] using mul_le_mul_of_nonneg_left ((hPow k).2.2.1 x) hh0.le
  have hu₂_bd : ∀ k x, ‖fderiv ℝ (fderiv ℝ (term k)) x‖ ≤ u₂ k := fun k x ↦ by
    rw [hterm_f2 k x, norm_smul, norm_neg, Real.norm_of_nonneg hh0.le,
      norm_fderiv_fderiv_eq_iteratedFDeriv_two']
    exact mul_le_mul_of_nonneg_left ((hPow k).2.2.2.1 x) hh0.le
  have hu₃_bd : ∀ k x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (term k))) x‖ ≤ u₃ k := fun k x ↦ by
    rw [hterm_f3 k x, norm_smul, norm_neg, Real.norm_of_nonneg hh0.le,
      norm_fderiv_third_eq_iteratedFDeriv_three (hPow k).1 x]
    exact mul_le_mul_of_nonneg_left ((hPow k).2.2.2.2 x) hh0.le
  -- 3-fold differentiation of `ulaResolvent V h φ`
  have hterm0 : Summable fun k ↦ term k 0 := by simp [term]
  have hf1_eq : ∀ x, HasFDerivAt (ulaResolvent V h φ) (∑' k, fderiv ℝ (term k) x) x := fun x ↦
    hasFDerivAt_tsum hu₁_sum
      (fun k y ↦ ((hterm_cd k).differentiable (by norm_num) y).hasFDerivAt) hu₁_bd hterm0 x
  have hres_f1 : ∀ x, fderiv ℝ (ulaResolvent V h φ) x = ∑' k, fderiv ℝ (term k) x :=
    fun x ↦ (hf1_eq x).fderiv
  have hf1_0 : Summable fun k ↦ fderiv ℝ (term k) 0 :=
    .of_norm_bounded hu₁_sum fun k ↦ hu₁_bd k 0
  have hf2_eq : ∀ x, HasFDerivAt (fderiv ℝ (ulaResolvent V h φ))
      (∑' k, fderiv ℝ (fderiv ℝ (term k)) x) x := fun x ↦ by
    rw [show fderiv ℝ (ulaResolvent V h φ) = fun y ↦ ∑' k, fderiv ℝ (term k) y from
        funext hres_f1]
    exact hasFDerivAt_tsum hu₂_sum (fun k y ↦
      (((contDiff_succ_iff_fderiv (n := 2)).mp (hterm_cd k)).2.2.differentiable
        (by norm_num) y).hasFDerivAt) hu₂_bd hf1_0 x
  have hres_f2 : ∀ x, fderiv ℝ (fderiv ℝ (ulaResolvent V h φ)) x =
      ∑' k, fderiv ℝ (fderiv ℝ (term k)) x := fun x ↦ (hf2_eq x).fderiv
  have hf2_0 : Summable fun k ↦ fderiv ℝ (fderiv ℝ (term k)) 0 :=
    .of_norm_bounded hu₂_sum fun k ↦ hu₂_bd k 0
  have hf3_eq : ∀ x, HasFDerivAt (fderiv ℝ (fderiv ℝ (ulaResolvent V h φ)))
      (∑' k, fderiv ℝ (fderiv ℝ (fderiv ℝ (term k))) x) x := fun x ↦ by
    rw [show fderiv ℝ (fderiv ℝ (ulaResolvent V h φ)) =
        fun y ↦ ∑' k, fderiv ℝ (fderiv ℝ (term k)) y from funext hres_f2]
    refine hasFDerivAt_tsum hu₃_sum (fun k y ↦ ?_) hu₃_bd hf2_0 x
    have h2cd := ((contDiff_succ_iff_fderiv (n := 2)).mp (hterm_cd k)).2.2
    exact (((contDiff_succ_iff_fderiv (n := 1)).mp h2cd).2.2.differentiable
      one_ne_zero y).hasFDerivAt
  have hres_f3 : ∀ x, fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaResolvent V h φ))) x =
      ∑' k, fderiv ℝ (fderiv ℝ (fderiv ℝ (term k))) x := fun x ↦ (hf3_eq x).fderiv
  have hres_f3_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaResolvent V h φ))) x‖ ≤
      κ⁻¹ * B₃ + 2 * (3 * L₃ * B₂ + L₄ * G) * κ⁻¹ ^ 2 + 18 * L₃ ^ 2 * G * κ⁻¹ ^ 3 := fun x ↦ by
    rw [hres_f3 x]
    exact (norm_tsum_le_tsum_norm (hu₃_sum.of_norm_bounded_eventually
        (Eventually.of_forall fun k ↦ by simpa using hu₃_bd k x))).trans
      ((Summable.tsum_le_tsum (fun k ↦ hu₃_bd k x)
        (hu₃_sum.of_norm_bounded_eventually
          (Eventually.of_forall fun k ↦ by simpa using hu₃_bd k x)) hu₃_sum).trans htsum_u3)
  have hres_cd : ContDiff ℝ 3 (ulaResolvent V h φ) := by
    rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hf1_eq x).differentiableAt, by simp, ?_⟩
    rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hf2_eq x).differentiableAt, by simp, ?_⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hf3_eq x).differentiableAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero,
      show fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaResolvent V h φ))) =
        fun x ↦ ∑' k, fderiv ℝ (fderiv ℝ (fderiv ℝ (term k))) x from funext hres_f3]
    refine continuous_tsum (fun k ↦ ?_) hu₃_sum hu₃_bd
    have h2cd := ((contDiff_succ_iff_fderiv (n := 2)).mp (hterm_cd k)).2.2
    have h1cd := ((contDiff_succ_iff_fderiv (n := 1)).mp h2cd).2.2
    exact ((contDiff_succ_iff_fderiv (n := 0)).mp h1cd).2.2.continuous
  have hres_0 : ulaResolvent V h φ 0 = 0 := by simp [ulaResolvent]
  have hres_f2_bd : ∀ x, ‖iteratedFDeriv ℝ 2 (ulaResolvent V h φ) x‖ ≤
      κ⁻¹ * B₂ + 2 * L₃ * G * κ⁻¹ ^ 2 := fun x ↦ by
    rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two', hres_f2 x]
    exact (norm_tsum_le_tsum_norm (hu₂_sum.of_norm_bounded_eventually
        (Eventually.of_forall fun k ↦ by simpa using hu₂_bd k x))).trans
      ((Summable.tsum_le_tsum (fun k ↦ hu₂_bd k x)
        (hu₂_sum.of_norm_bounded_eventually
          (Eventually.of_forall fun k ↦ by simpa using hu₂_bd k x)) hu₂_sum).trans htsum_u2)
  let B : Fin (n / m) × Fin (n / m) → ℝ := fun j ↦ ∑' k : ℕ, h * blockGradStep M h g k j
  have hB_sum : ∀ j, Summable (fun k : ℕ ↦ h * blockGradStep M h g k j) := fun j ↦ by
    refine .of_nonneg_of_le (fun k ↦ mul_nonneg hh0.le
        (blockGradStep_nonneg hMsym hMnn (fun i ↦ (hMdiag i).2) hh0.le hhL1 hg_nn k j))
      (fun k ↦ ?_) hu₁_sum
    have hle := (Finset.single_le_sum (fun i _ ↦
        blockGradStep_nonneg hMsym hMnn (fun i ↦ (hMdiag i).2) hh0.le hhL1 hg_nn k i)
        (Finset.mem_univ j)).trans
      (sum_blockGradStep_le hMsym hMnn hMdiag hrow hh0.le hhL1 hκ_le1 hg_nn k)
    exact (mul_le_mul_of_nonneg_left hle hh0.le).trans_eq (by dsimp only [u₁, r, G]; ring)
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ tsum_nonneg fun k ↦
    mul_nonneg hh0.le
      (blockGradStep_nonneg hMsym hMnn (fun i ↦ (hMdiag i).2) hh0.le hhL1 hg_nn k j)
  have hB_total : ∑ j, B j ≤ κ⁻¹ * G := by
    calc ∑ j, B j = ∑' k : ℕ, ∑ j, h * blockGradStep M h g k j :=
          (Summable.tsum_finsetSum fun j _ ↦ hB_sum j).symm
      _ ≤ ∑' k : ℕ, u₁ k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_sum fun j _ ↦ hB_sum j) hu₁_sum
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left
            (sum_blockGradStep_le hMsym hMnn hMdiag hrow hh0.le hhL1 hκ_le1 hg_nn k)
            hh0.le).trans_eq (by dsimp only [u₁, r, G]; ring)
      _ = κ⁻¹ * G := htsum_u1
  have hres_blk : ∀ x j, ‖imageBlock hm j (∇ (ulaResolvent V h φ) x)‖ ≤ B j := fun x j ↦ by
    have hgrad_eq : ∇ (ulaResolvent V h φ) x =
        ∑' k : ℕ, (-h) • ∇ (ulaPow V h k φ) x := by
      let S : StrongDual ℝ (GridSpace n) ≃ₗᵢ⋆[ℝ] GridSpace n := (toDual ℝ (GridSpace n)).symm
      have hmap : S (∑' k, fderiv ℝ (term k) x) = ∑' k, S (fderiv ℝ (term k) x) :=
        S.toContinuousLinearEquiv.map_tsum
      change S (fderiv ℝ (ulaResolvent V h φ) x) = _
      rw [hres_f1 x, hmap]
      refine tsum_congr fun k ↦ ?_
      rw [hterm_f1 k x, map_smul]; rfl
    have hblk_eq : imageBlock hm j (∇ (ulaResolvent V h φ) x) =
        ∑' k : ℕ, (-h) • imageBlock hm j (∇ (ulaPow V h k φ) x) := by
      rw [hgrad_eq]
      have hterm_grad_sum : Summable (fun k : ℕ ↦ (-h) • ∇ (ulaPow V h k φ) x) := by
        refine .of_norm_bounded hu₁_sum fun k ↦ ?_
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hh0.le, TauCeti.norm_gradient_eq_norm_fderiv]
        simpa only [u₁, mul_assoc] using mul_le_mul_of_nonneg_left ((hPow k).2.2.1 x) hh0.le
      rw [(imageBlock hm j).map_tsum hterm_grad_sum]
      exact tsum_congr fun k ↦ map_smul _ _ _
    rw [hblk_eq]
    have hblk_sum : Summable (fun k : ℕ ↦ ‖(-h) • imageBlock hm j (∇ (ulaPow V h k φ) x)‖) := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hB_sum j)
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hh0.le]
      exact mul_le_mul_of_nonneg_left ((hPow k).2.1 x j) hh0.le
    refine (norm_tsum_le_tsum_norm hblk_sum).trans
      (Summable.tsum_le_tsum (fun k ↦ ?_) hblk_sum (hB_sum j))
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hh0.le]
    exact mul_le_mul_of_nonneg_left ((hPow k).2.1 x j) hh0.le
  have hres_grad : ∀ x, ‖∇ (ulaResolvent V h φ) x‖ ≤ κ⁻¹ * G := fun x ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact (norm_gradient_le_sum_imageBlock_bound hres_blk x).trans hB_total
  -- Convergence of `ulaPow V h N φ 0 → c_h` and resolvent equation `P_h u_h - u_h = h (φ - c_h)`
  have hstep0_bd : ∀ k : ℕ, |ulaPow V h (k + 1) φ 0 - ulaPow V h k φ 0| ≤ r ^ k * G *
      (h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ∫ ξ : GridSpace n, ‖ξ‖ ∂stdGaussian (GridSpace n)) :=
    fun k ↦ by
      have hint1 : Integrable (fun ξ : GridSpace n ↦ ulaPow V h k φ (ulaMap V h 0 ξ))
          (stdGaussian (GridSpace n)) :=
        integrable_of_fderiv_le V h ((hPow k).1.differentiable (by norm_num)) (by positivity)
          (hPow k).2.2.1 0
      have hconst : ulaPow V h k φ 0 =
          ∫ _ : GridSpace n, ulaPow V h k φ 0 ∂stdGaussian (GridSpace n) := by simp
      rw [ulaPow_succ, ulaOp_def, hconst, ← integral_sub hint1 (integrable_const _)]
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ ξ : GridSpace n, |ulaPow V h k φ (ulaMap V h 0 ξ) - ulaPow V h k φ 0| ≤
          r ^ k * G * (h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ‖ξ‖) := fun ξ ↦ by
        have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hPow k).1.differentiable (by norm_num) z)
          (fun z _ ↦ (hPow k).2.2.1 z) (mem_univ 0) (mem_univ (ulaMap V h 0 ξ))
        rw [sub_zero, Real.norm_eq_abs] at hlip
        have hula : ‖ulaMap V h 0 ξ‖ ≤ h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
          rw [ulaMap_def]
          calc ‖0 - h • ∇ V 0 + Real.sqrt (2 * h) • ξ‖
              ≤ ‖0 - h • ∇ V 0‖ + ‖Real.sqrt (2 * h) • ξ‖ := norm_add_le _ _
            _ = h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
                rw [zero_sub, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hh0.le,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hlip.trans (mul_le_mul_of_nonneg_left hula (by positivity))
      have hint_abs : Integrable (fun ξ : GridSpace n ↦
          |ulaPow V h k φ (ulaMap V h 0 ξ) - ulaPow V h k φ 0|) (stdGaussian (GridSpace n)) :=
        (hint1.sub (integrable_const _)).abs
      have hint_maj : Integrable (fun ξ : GridSpace n ↦
          r ^ k * G * (h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ‖ξ‖)) (stdGaussian (GridSpace n)) :=
        ((integrable_const _).add
          (integrable_norm_stdGaussian.const_mul (Real.sqrt (2 * h)))).const_mul _
      calc ∫ ξ : GridSpace n, |ulaPow V h k φ (ulaMap V h 0 ξ) - ulaPow V h k φ 0|
            ∂stdGaussian (GridSpace n)
          ≤ ∫ ξ : GridSpace n, r ^ k * G * (h * ‖∇ V 0‖ + Real.sqrt (2 * h) * ‖ξ‖)
              ∂stdGaussian (GridSpace n) := integral_mono hint_abs hint_maj hpt
        _ = r ^ k * G * (h * ‖∇ V 0‖ + Real.sqrt (2 * h) *
              ∫ ξ : GridSpace n, ‖ξ‖ ∂stdGaussian (GridSpace n)) := by
            rw [integral_const_mul, integral_add (integrable_const _)
              (integrable_norm_stdGaussian.const_mul (Real.sqrt (2 * h))),
              integral_const, probReal_univ, one_smul, integral_const_mul]
  let c₀_sum : ℝ := ∑' k : ℕ, (ulaPow V h (k + 1) φ 0 - ulaPow V h k φ 0)
  let c_h : ℝ := φ 0 + c₀_sum
  have hc_summable : Summable (fun k : ℕ ↦ ulaPow V h (k + 1) φ 0 - ulaPow V h k φ 0) := by
    set Cξ := G * (h * ‖∇ V 0‖ + Real.sqrt (2 * h) *
      ∫ ξ : GridSpace n, ‖ξ‖ ∂stdGaussian (GridSpace n))
    refine .of_norm_bounded (hsum_r.mul_right Cξ) fun k ↦ ?_
    rw [Real.norm_eq_abs]; exact (hstep0_bd k).trans_eq (by ring)
  have hc_lim0 : Tendsto (fun N : ℕ ↦ ulaPow V h N φ 0) atTop (𝓝 c_h) := by
    have hsum := hc_summable.hasSum.tendsto_sum_nat
    have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (ulaPow V h (k + 1) φ 0 - ulaPow V h k φ 0) =
        ulaPow V h N φ 0 - φ 0 := fun N ↦ by
      simpa [ulaPow_zero] using Finset.sum_range_sub (fun k ↦ ulaPow V h k φ 0) N
    simp_rw [htel] at hsum
    simpa [c_h] using hsum.const_add (φ 0)
  have hc_lim : ∀ x, Tendsto (fun N : ℕ ↦ ulaPow V h N φ x) atTop (𝓝 c_h) := fun x ↦ by
    have hdiff_lim : Tendsto (fun N : ℕ ↦ ulaPow V h N φ x - ulaPow V h N φ 0) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ r ^ N * (G * ‖x‖))
        (Eventually.of_forall fun N ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hPow N).1.differentiable (by norm_num) z)
          (fun z _ ↦ (hPow N).2.2.1 z) (mem_univ 0) (mem_univ x)
        rw [sub_zero, Real.norm_eq_abs] at hlip
        exact hlip.trans_eq (by ring)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const (G * ‖x‖)
    simpa using hc_lim0.add hdiff_lim
  have hpart_lim : ∀ x, Tendsto (fun N : ℕ ↦ ulaResolventPartial V h φ N x) atTop
      (𝓝 (ulaResolvent V h φ x)) := fun x ↦ by
    have hsum_x : Summable (fun k : ℕ ↦ term k x) :=
      summable_of_summable_hasFDerivAt hu₁_sum
        (fun k y ↦ ((hterm_cd k).differentiable (by norm_num) y).hasFDerivAt) hu₁_bd hterm0 x
    exact hsum_x.hasSum.tendsto_sum_nat
  have hpart_bd : ∀ N y, |ulaResolventPartial V h φ N y| ≤ κ⁻¹ * G * ‖y‖ := fun N y ↦ by
    calc |ulaResolventPartial V h φ N y|
        ≤ ∑ k ∈ Finset.range N, |(-h) * (ulaPow V h k φ y - ulaPow V h k φ 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, u₁ k * ‖y‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_neg, abs_of_pos hh0]
          have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ (hPow k).1.differentiable (by norm_num) z)
            (fun z _ ↦ (hPow k).2.2.1 z) (mem_univ 0) (mem_univ y)
          rw [sub_zero, Real.norm_eq_abs] at hlip
          exact (mul_le_mul_of_nonneg_left hlip hh0.le).trans_eq (by simp [u₁, mul_assoc])
      _ = (∑ k ∈ Finset.range N, u₁ k) * ‖y‖ := by rw [Finset.sum_mul]
      _ ≤ (∑' k : ℕ, u₁ k) * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (hu₁_sum.sum_le_tsum (Finset.range N) fun k _ ↦ by simp only [u₁]; positivity)
            (norm_nonneg y)
      _ = κ⁻¹ * G * ‖y‖ := by rw [htsum_u1]
  have htel_part : ∀ N x,
      ulaOp V h (ulaResolventPartial V h φ N) x - ulaResolventPartial V h φ N x =
        h * (φ x - ulaPow V h N φ x) := fun N x ↦ by
    have hula_part : ulaOp V h (ulaResolventPartial V h φ N) x =
        ∑ k ∈ Finset.range N, (-h) * (ulaPow V h (k + 1) φ x - ulaPow V h k φ 0) := by
      have hint_term : ∀ k ∈ Finset.range N, Integrable (fun ξ : GridSpace n ↦
          (-h) * (ulaPow V h k φ (ulaMap V h x ξ) - ulaPow V h k φ 0))
          (stdGaussian (GridSpace n)) := fun k _ ↦
        ((integrable_of_fderiv_le V h ((hPow k).1.differentiable (by norm_num)) (by positivity)
          (hPow k).2.2.1 x).sub (integrable_const _)).const_mul (-h)
      rw [show ulaResolventPartial V h φ N = fun y ↦ ∑ k ∈ Finset.range N, term k y from rfl,
        ulaOp_sum (Finset.range N) V h term x hint_term]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint_k := integrable_of_fderiv_le V h ((hPow k).1.differentiable (by norm_num))
        (by positivity) (hPow k).2.2.1 x
      rw [show term k = fun y ↦ (-h) * (ulaPow V h k φ y - ulaPow V h k φ 0) from rfl,
        ulaOp_const_mul, ulaOp_sub V h x hint_k (integrable_const _), ulaOp_const, ulaPow_succ]
    rw [hula_part, ulaResolventPartial, ← Finset.sum_sub_distrib]
    have hterm_sub : ∀ k, (-h) * (ulaPow V h (k + 1) φ x - ulaPow V h k φ 0) -
        (-h) * (ulaPow V h k φ x - ulaPow V h k φ 0) =
        (-h) * (ulaPow V h (k + 1) φ x - ulaPow V h k φ x) := fun k ↦ by ring
    simp_rw [hterm_sub, ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ ulaPow V h k φ x) N,
      ulaPow_zero]
    ring
  have hres_eq : ∀ x,
      ulaOp V h (ulaResolvent V h φ) x - ulaResolvent V h φ x = h * (φ x - c_h) := by
    intro x
    have hula_lim : Tendsto (fun N : ℕ ↦ ulaOp V h (ulaResolventPartial V h φ N) x) atTop
        (𝓝 (ulaOp V h (ulaResolvent V h φ) x)) := by
      simp_rw [ulaOp_def]
      refine tendsto_integral_of_dominated_convergence
        (fun ξ ↦ κ⁻¹ * G * (‖x - h • ∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖))
        (fun N ↦ ?_) ?_ (fun N ↦ Eventually.of_forall fun ξ ↦ ?_)
        (Eventually.of_forall fun ξ ↦ hpart_lim (ulaMap V h x ξ))
      · have hcont : Continuous (ulaResolventPartial V h φ N) :=
          continuous_finsetSum _ fun k _ ↦
            continuous_const.mul ((hPow k).1.continuous.sub continuous_const)
        have hcu : Continuous (fun ξ : GridSpace n ↦ ulaMap V h x ξ) := by
          simp_rw [ulaMap_def]
          exact continuous_const.add (continuous_const_smul (Real.sqrt (2 * h)))
        exact (hcont.comp hcu).aestronglyMeasurable
      · exact ((integrable_const _).add
          (integrable_norm_stdGaussian.const_mul (Real.sqrt (2 * h)))).const_mul _
      · rw [Real.norm_eq_abs]
        refine (hpart_bd N (ulaMap V h x ξ)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [ulaMap_def]
        calc ‖x - h • ∇ V x + Real.sqrt (2 * h) • ξ‖
            ≤ ‖x - h • ∇ V x‖ + ‖Real.sqrt (2 * h) • ξ‖ := norm_add_le _ _
          _ = ‖x - h • ∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h_lhs : Tendsto (fun N : ℕ ↦ ulaOp V h (ulaResolventPartial V h φ N) x -
        ulaResolventPartial V h φ N x) atTop
        (𝓝 (ulaOp V h (ulaResolvent V h φ) x - ulaResolvent V h φ x)) :=
      hula_lim.sub (hpart_lim x)
    have h_rhs : Tendsto (fun N : ℕ ↦ h * (φ x - ulaPow V h N φ x)) atTop (𝓝 (h * (φ x - c_h))) :=
      (tendsto_const_nhds.sub (hc_lim x)).const_mul h
    exact tendsto_nhds_unique (h_lhs.congr (fun N ↦ htel_part N x)) h_rhs
  exact ⟨B, c_h, hres_cd, hres_0, hB_nn, hB_total, hres_blk, hres_grad, hres_f2_bd,
    hres_f3_bd, hres_eq⟩

private lemma cov_coord_stdGaussian {n : ℕ} (α β : Fin n × Fin n) :
    ∫ ξ : GridSpace n, ξ.ofLp α * ξ.ofLp β ∂stdGaussian (GridSpace n) =
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) α β := by
  have hmem : ∀ γ : Fin n × Fin n, MemLp (fun ξ : GridSpace n ↦ ξ.ofLp γ) 2
      (stdGaussian (GridSpace n)) := fun γ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) γ).comp_memLp'
      (IsGaussian.memLp_id (stdGaussian (GridSpace n)) 2 (by simp))
  have hmean : ∀ γ : Fin n × Fin n,
      (∫ ξ : GridSpace n, ξ.ofLp γ ∂stdGaussian (GridSpace n)) = 0 := fun γ ↦
    integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) γ)
  have hcov := covariance_eq_sub (hmem α) (hmem β)
  rw [hmean α, hmean β, mul_zero, sub_zero] at hcov
  have heq : cov[fun ξ : GridSpace n ↦ ξ.ofLp α, fun ξ ↦ ξ.ofLp β; stdGaussian (GridSpace n)] =
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) α β := by
    rw [← multivariateGaussian_zero_one]
    exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one α β
  exact hcov.symm.trans heq

private lemma laplacian_eq_sum_fderiv_fderiv {n : ℕ}
    (e : OrthonormalBasis (Fin n × Fin n) ℝ (GridSpace n))
    {u : GridSpace n → ℝ} {x : GridSpace n} (hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) x) :
    Δ u x = ∑ α : Fin n × Fin n, fderiv ℝ (fderiv ℝ u) x (e α) (e α) := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdiff2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h : HasFDerivAt (fun y ↦ fderiv ℝ u y (e α))
      ((ContinuousLinearMap.apply ℝ ℝ (e α)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e α)).hasFDerivAt.comp x hdiff2.hasFDerivAt
  rw [h.fderiv]; rfl

private lemma integral_fderiv_fderiv_stdGaussian_eq_laplacian {n : ℕ} {u : GridSpace n → ℝ}
    (hu : ContDiff ℝ 2 u) (x : GridSpace n) :
    ∫ ξ : GridSpace n, fderiv ℝ (fderiv ℝ u) x ξ ξ ∂stdGaussian (GridSpace n) = Δ u x := by
  let H := fderiv ℝ (fderiv ℝ u) x
  let e := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
  have hξ_rep : ∀ ξ : GridSpace n, ξ = ∑ α : Fin n × Fin n, ξ.ofLp α • e α := fun ξ ↦ by
    ext p
    simp only [e, EuclideanSpace.basisFun_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
    rw [Finset.sum_eq_single p (fun α _ hα ↦ by simp [Pi.single_eq_of_ne hα.symm])
      (fun hp ↦ absurd (Finset.mem_univ p) hp), Pi.single_eq_same, mul_one]
  have hH_expand : ∀ ξ : GridSpace n, H ξ ξ =
      ∑ α : Fin n × Fin n, ∑ β : Fin n × Fin n, (ξ.ofLp α * ξ.ofLp β) * H (e α) (e β) :=
    fun ξ ↦ by
      calc H ξ ξ = H (∑ α, ξ.ofLp α • e α) ξ := by rw [← hξ_rep ξ]
        _ = ∑ α, ξ.ofLp α * H (e α) ξ := by simp [sum_apply, smul_apply]
        _ = ∑ α, ξ.ofLp α * H (e α) (∑ β, ξ.ofLp β • e β) :=
            Finset.sum_congr rfl fun α _ ↦ by rw [← hξ_rep ξ]
        _ = ∑ α, ∑ β, (ξ.ofLp α * ξ.ofLp β) * H (e α) (e β) :=
            Finset.sum_congr rfl fun α _ ↦ by simp [map_sum, map_smul, Finset.mul_sum, mul_assoc]
  have hmem : ∀ γ : Fin n × Fin n, MemLp (fun ξ : GridSpace n ↦ ξ.ofLp γ) 2
      (stdGaussian (GridSpace n)) := fun γ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) γ).comp_memLp'
      (IsGaussian.memLp_id (stdGaussian (GridSpace n)) 2 (by simp))
  have hint_prod : ∀ α β : Fin n × Fin n,
      Integrable (fun ξ : GridSpace n ↦ (ξ.ofLp α * ξ.ofLp β) * H (e α) (e β))
        (stdGaussian (GridSpace n)) := fun α β ↦
    ((hmem α).integrable_mul (hmem β)).mul_const _
  change ∫ ξ : GridSpace n, H ξ ξ ∂stdGaussian (GridSpace n) = Δ u x
  simp_rw [hH_expand]
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint_prod α β]
  have hsum_eq : ∑ α : Fin n × Fin n,
      ∫ ξ : GridSpace n, ∑ β : Fin n × Fin n, (ξ.ofLp α * ξ.ofLp β) * H (e α) (e β)
        ∂stdGaussian (GridSpace n) = ∑ α : Fin n × Fin n, H (e α) (e α) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum _ fun β _ ↦ hint_prod α β]
    simp_rw [integral_mul_const, cov_coord_stdGaussian]
    rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα.symm])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    simp
  rw [hsum_eq]
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero x
  exact (laplacian_eq_sum_fderiv_fderiv e hdiff2).symm

private lemma abs_ulaOp_sub_div_sub_laplacian_le {n : ℕ} (V : GridSpace n → ℝ)
    {u : GridSpace n → ℝ} (hu : ContDiff ℝ 3 u)
    {C₂ C₃ : ℝ} (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃)
    (hu2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂)
    (hu3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C₃)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (x : GridSpace n) :
    |(ulaOp V h u x - u x) / h - (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)| ≤
      ((1 / 2 : ℝ) * C₂ * ‖∇ V x‖ ^ 2 + (2 / 3 : ℝ) * C₃ * ‖∇ V x‖ ^ 3 +
        (4 / 3 : ℝ) * C₃ * Real.sqrt 2 *
          ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n)) * Real.sqrt h := by
  have hu1_d : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2_cd : ContDiff ℝ 2 (fderiv ℝ u) := ((contDiff_succ_iff_fderiv (n := 2)).mp hu).2.2
  have hu2_d : Differentiable ℝ (fderiv ℝ u) := hu2_cd.differentiable (by norm_num)
  have hu3_d : Differentiable ℝ (fderiv ℝ (fderiv ℝ u)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu2_cd).2.2.differentiable one_ne_zero
  let w (ξ : GridSpace n) : GridSpace n := (-h) • ∇ V x + Real.sqrt (2 * h) • ξ
  have hula_w : ∀ ξ, ulaMap V h x ξ = x + w ξ := fun ξ ↦ by
    simp only [ulaMap_def, w, neg_smul, sub_eq_add_neg, add_assoc]
  let H : GridSpace n →L[ℝ] GridSpace n →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) x
  have hTaylor : ∀ ξ : GridSpace n,
      |u (x + w ξ) - (u x + fderiv ℝ u x (w ξ) + (1 / 2 : ℝ) * H (w ξ) (w ξ))| ≤
      (C₃ / 6) * ‖w ξ‖ ^ 3 := fun ξ ↦ by
    let g : ℝ → ℝ := fun t ↦ u (x + t • w ξ)
    have hg_cd : ContDiff ℝ 3 g := hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hd_line : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • w ξ) (w ξ) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const (w ξ)).const_add x
    let ev₁ : (GridSpace n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (w ξ)
    let ev₂ : (GridSpace n →L[ℝ] GridSpace n →L[ℝ] ℝ) →L[ℝ] (GridSpace n →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (GridSpace n →L[ℝ] ℝ) (w ξ)
    have hg1 : ∀ t : ℝ, HasDerivAt g (fderiv ℝ u (x + t • w ξ) (w ξ)) t := fun t ↦
      (hu1_d (x + t • w ξ)).hasFDerivAt.comp_hasDerivAt t (hd_line t)
    have h_deriv1 : deriv g = fun t ↦ ev₁ (fderiv ℝ u (x + t • w ξ)) :=
      funext fun t ↦ (hg1 t).deriv
    have hg2 : ∀ t : ℝ, HasDerivAt (deriv g)
        (fderiv ℝ (fderiv ℝ u) (x + t • w ξ) (w ξ) (w ξ)) t := fun t ↦ by
      rw [h_deriv1]
      exact ev₁.hasFDerivAt.comp_hasDerivAt t ((hu2_d _).hasFDerivAt.comp_hasDerivAt t (hd_line t))
    have h_deriv2 : deriv (deriv g) = fun t ↦ ev₁ (ev₂ (fderiv ℝ (fderiv ℝ u) (x + t • w ξ))) :=
      funext fun t ↦ (hg2 t).deriv
    have hg3 : ∀ t : ℝ, HasDerivAt (deriv (deriv g))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ) (w ξ) (w ξ) (w ξ)) t := fun t ↦ by
      rw [h_deriv2]
      exact (ev₁.comp ev₂).hasFDerivAt.comp_hasDerivAt t
        ((hu3_d _).hasFDerivAt.comp_hasDerivAt t (hd_line t))
    have hd3_bd : ∀ t ∈ uIoo (0 : ℝ) 1, |iteratedDeriv 3 g t| ≤ C₃ * ‖w ξ‖ ^ 3 := fun t _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, (hg3 t).deriv]
      change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ) (w ξ) (w ξ) (w ξ)‖ ≤ C₃ * ‖w ξ‖ ^ 3
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ) (w ξ) (w ξ) (w ξ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ) (w ξ) (w ξ)‖ * ‖w ξ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ) (w ξ)‖ * ‖w ξ‖) * ‖w ξ‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (x + t • w ξ)‖ * ‖w ξ‖) * ‖w ξ‖) * ‖w ξ‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((C₃ * ‖w ξ‖) * ‖w ξ‖) * ‖w ξ‖ := by gcongr; exact hu3 _
        _ = C₃ * ‖w ξ‖ ^ 3 := by ring
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 2) (x₀ := 0) (x := 1)
      (fun t _ ↦ hg_cd.contDiffAt) hd3_bd
    rw [TauCeti.taylorWithinEval_univ_two, show g 1 = u (x + w ξ) by simp [g],
      show g 0 = u x by simp [g], (hg1 0).deriv, (hg2 0).deriv] at hrem
    simp only [zero_smul, add_zero, sub_zero, one_pow, mul_one,
      show Nat.factorial (2 + 1) = (6 : ℕ) by decide] at hrem
    exact hrem.trans_eq (by ring)
  let a : GridSpace n := (-h) • ∇ V x
  let b : ℝ := Real.sqrt (2 * h)
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = 2 * h := Real.sq_sqrt (by positivity)
  let Q : GridSpace n → ℝ := fun ξ ↦ u x + fderiv ℝ u x (w ξ) + (1 / 2 : ℝ) * H (w ξ) (w ξ)
  have hw_norm : ∀ ξ : GridSpace n, ‖w ξ‖ ≤ ‖a‖ + b * ‖ξ‖ := fun ξ ↦ by
    calc ‖a + b • ξ‖ ≤ ‖a‖ + ‖b • ξ‖ := norm_add_le _ _
      _ = ‖a‖ + b * ‖ξ‖ := by congr 1; rw [norm_smul, Real.norm_of_nonneg hb_nn]
  have hw_cube : ∀ ξ : GridSpace n, ‖w ξ‖ ^ 3 ≤ 4 * (‖a‖ ^ 3 + b ^ 3 * ‖ξ‖ ^ 3) := fun ξ ↦ by
    have h1 : ‖w ξ‖ ^ 3 ≤ (‖a‖ + b * ‖ξ‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hw_norm ξ) 3
    have h2 : (‖a‖ + b * ‖ξ‖) ^ 3 ≤ 4 * (‖a‖ ^ 3 + (b * ‖ξ‖) ^ 3) := by
      have ha_nn : 0 ≤ ‖a‖ := norm_nonneg _
      have hbξ_nn : 0 ≤ b * ‖ξ‖ := mul_nonneg hb_nn (norm_nonneg _)
      nlinarith [mul_nonneg (add_nonneg ha_nn hbξ_nn) (sq_nonneg (‖a‖ - b * ‖ξ‖))]
    exact h1.trans (h2.trans_eq (by ring))
  have hw_sq : ∀ ξ : GridSpace n, ‖w ξ‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + b ^ 2 * ‖ξ‖ ^ 2) := fun ξ ↦ by
    have h1 : ‖w ξ‖ ^ 2 ≤ (‖a‖ + b * ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hw_norm ξ) 2
    nlinarith [sq_nonneg (‖a‖ - b * ‖ξ‖)]
  have hint_Q : Integrable Q (stdGaussian (GridSpace n)) := by
    have hcont : Continuous Q := by
      have hw_cont : Continuous w := continuous_const.add (continuous_const_smul b)
      exact (continuous_const.add ((fderiv ℝ u x).continuous.comp hw_cont)).add
        (continuous_const.mul ((H.isBoundedBilinearMap.continuous).comp (hw_cont.prodMk hw_cont)))
    set C₀ := |u x| + ‖fderiv ℝ u x‖ * ‖a‖ + ‖H‖ * ‖a‖ ^ 2
    set C₁ := ‖fderiv ℝ u x‖ * b
    set C₂' := ‖H‖ * b ^ 2
    have hmaj : Integrable (fun ξ : GridSpace n ↦ C₀ + C₁ * ‖ξ‖ + C₂' * ‖ξ‖ ^ 2)
        (stdGaussian (GridSpace n)) :=
      ((integrable_const _).add (integrable_norm_stdGaussian.const_mul C₁)).add
        ((integrable_norm_pow_stdGaussian 2).const_mul C₂')
    refine hmaj.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |fderiv ℝ u x (w ξ)| ≤ ‖fderiv ℝ u x‖ * (‖a‖ + b * ‖ξ‖) := by
      calc |fderiv ℝ u x (w ξ)| = ‖fderiv ℝ u x (w ξ)‖ := rfl
        _ ≤ ‖fderiv ℝ u x‖ * ‖w ξ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ u x‖ * (‖a‖ + b * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (hw_norm ξ) (norm_nonneg _)
    have h2 : |(1 / 2 : ℝ) * H (w ξ) (w ξ)| ≤ ‖H‖ * (‖a‖ ^ 2 + b ^ 2 * ‖ξ‖ ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hH : ‖H (w ξ) (w ξ)‖ ≤ ‖H‖ * ‖w ξ‖ ^ 2 :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans_eq
          (by ring)
      calc (1 / 2 : ℝ) * ‖H (w ξ) (w ξ)‖ ≤ (1 / 2 : ℝ) * (‖H‖ * ‖w ξ‖ ^ 2) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (‖H‖ * (2 * (‖a‖ ^ 2 + b ^ 2 * ‖ξ‖ ^ 2))) := by gcongr; exact hw_sq ξ
        _ = ‖H‖ * (‖a‖ ^ 2 + b ^ 2 * ‖ξ‖ ^ 2) := by ring
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2)
      |>.trans_eq (by simp only [C₀, C₁, C₂']; ring)
  have hint_maj3 : Integrable (fun ξ : GridSpace n ↦
      (C₃ / 6) * (4 * (‖a‖ ^ 3 + b ^ 3 * ‖ξ‖ ^ 3))) (stdGaussian (GridSpace n)) := by
    have h := ((integrable_const (μ := stdGaussian (GridSpace n)) (‖a‖ ^ 3)).add
      ((integrable_norm_pow_stdGaussian 3).const_mul (b ^ 3))).const_mul (4 * (C₃ / 6))
    exact h.congr (Eventually.of_forall fun ξ ↦ by dsimp; ring)
  have hint_u : Integrable (fun ξ : GridSpace n ↦ u (ulaMap V h x ξ))
      (stdGaussian (GridSpace n)) := by
    simp_rw [hula_w]
    have hcont : Continuous (fun ξ : GridSpace n ↦ u (x + w ξ)) :=
      hu1_d.continuous.comp (continuous_const.add (continuous_const.add (continuous_const_smul b)))
    refine (hint_Q.abs.add hint_maj3).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    have hle := (abs_sub_abs_le_abs_sub (u (x + w ξ)) (Q ξ)).trans (hTaylor ξ)
    have hle3 : (C₃ / 6) * ‖w ξ‖ ^ 3 ≤ (C₃ / 6) * (4 * (‖a‖ ^ 3 + b ^ 3 * ‖ξ‖ ^ 3)) :=
      mul_le_mul_of_nonneg_left (hw_cube ξ) (by positivity)
    linarith
  have hint_id : Integrable (fun ξ : GridSpace n ↦ ξ) (stdGaussian (GridSpace n)) :=
    IsGaussian.integrable_id
  have hint_lin : Integrable (fun ξ : GridSpace n ↦ fderiv ℝ u x ξ) (stdGaussian (GridSpace n)) :=
    (fderiv ℝ u x).integrable_comp hint_id
  have hint_Ha : Integrable (fun ξ : GridSpace n ↦ H a ξ) (stdGaussian (GridSpace n)) :=
    (H a).integrable_comp hint_id
  have hint_Hflip : Integrable (fun ξ : GridSpace n ↦ H ξ a) (stdGaussian (GridSpace n)) :=
    (H.flip a).integrable_comp hint_id
  have hint_Hxx : Integrable (fun ξ : GridSpace n ↦ H ξ ξ) (stdGaussian (GridSpace n)) := by
    refine ((integrable_norm_pow_stdGaussian 2).const_mul ‖H‖).mono'
      ((H.isBoundedBilinearMap.continuous).comp
        (continuous_id.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans_eq
      (by ring)
  have hQ_int_eq : ∫ ξ : GridSpace n, Q ξ ∂stdGaussian (GridSpace n) =
      u x - h * ⟪∇ V x, ∇ u x⟫_ℝ + h * Δ u x + (1 / 2 : ℝ) * H a a := by
    let Q₀ : ℝ := u x + fderiv ℝ u x a + (1 / 2 : ℝ) * H a a
    let Q₁ : GridSpace n → ℝ := fun ξ ↦ b * fderiv ℝ u x ξ + (b / 2 : ℝ) * H a ξ +
      (b / 2 : ℝ) * H ξ a
    let Q₂ : GridSpace n → ℝ := fun ξ ↦ ((1 / 2 : ℝ) * b ^ 2) * H ξ ξ
    have hQ_eq : Q = fun ξ ↦ Q₀ + Q₁ ξ + Q₂ ξ := funext fun ξ ↦ by
      have hw_eq : w ξ = a + b • ξ := rfl
      simp only [Q, Q₀, Q₁, Q₂, hw_eq, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    have hint1 : Integrable Q₁ (stdGaussian (GridSpace n)) :=
      ((hint_lin.const_mul b).add (hint_Ha.const_mul (b / 2))).add (hint_Hflip.const_mul (b / 2))
    have hint2 : Integrable Q₂ (stdGaussian (GridSpace n)) := hint_Hxx.const_mul (1 / 2 * b ^ 2)
    have hI1 : ∫ ξ : GridSpace n, Q₁ ξ ∂stdGaussian (GridSpace n) = 0 := by
      have hi_lin : ∫ ξ : GridSpace n, b * fderiv ℝ u x ξ ∂stdGaussian (GridSpace n) = 0 := by
        rw [integral_const_mul, (fderiv ℝ u x).integral_comp_id_comm hint_id,
          integral_id_stdGaussian, map_zero, mul_zero]
      have hi_Ha : ∫ ξ : GridSpace n, (b / 2 : ℝ) * H a ξ ∂stdGaussian (GridSpace n) = 0 := by
        rw [integral_const_mul, (H a).integral_comp_id_comm hint_id,
          integral_id_stdGaussian, map_zero, mul_zero]
      have hi_Hf : ∫ ξ : GridSpace n, (b / 2 : ℝ) * H ξ a ∂stdGaussian (GridSpace n) = 0 := by
        rw [integral_const_mul]
        change (b / 2) * ∫ ξ : GridSpace n, H.flip a ξ ∂stdGaussian (GridSpace n) = 0
        rw [(H.flip a).integral_comp_id_comm hint_id, integral_id_stdGaussian, map_zero, mul_zero]
      have hint12 : Integrable (fun ξ : GridSpace n ↦ b * fderiv ℝ u x ξ + b / 2 * H a ξ)
          (stdGaussian (GridSpace n)) := (hint_lin.const_mul b).add (hint_Ha.const_mul (b / 2))
      have h12 : ∫ ξ, (b * fderiv ℝ u x ξ + b / 2 * H a ξ) ∂stdGaussian (GridSpace n) = 0 := by
        rw [integral_add (hint_lin.const_mul _) (hint_Ha.const_mul _), hi_lin, hi_Ha, add_zero]
      exact (integral_add hint12 (hint_Hflip.const_mul (b / 2))).trans
        (by rw [h12, hi_Hf, add_zero])
    have hI2 : ∫ ξ : GridSpace n, Q₂ ξ ∂stdGaussian (GridSpace n) = h * Δ u x := by
      rw [integral_const_mul,
        integral_fderiv_fderiv_stdGaussian_eq_laplacian (hu.of_le (by norm_num)) x, hb_sq]; ring
    have hgrad_a : fderiv ℝ u x a = -h * ⟪∇ V x, ∇ u x⟫_ℝ := by
      simp only [a, map_smul, smul_eq_mul]; rw [← inner_gradient_left, real_inner_comm]
    have hQ01 : Integrable (fun ξ ↦ Q₀ + Q₁ ξ) (stdGaussian (GridSpace n)) :=
      (integrable_const Q₀).add hint1
    rw [hQ_eq, integral_add hQ01 hint2, integral_add (integrable_const Q₀) hint1,
      integral_const, probReal_univ, one_smul, hI1, hI2]
    dsimp only [Q₀]; rw [hgrad_a]; ring
  have hdiff_eq : ulaOp V h u x - u x - h * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ) =
      ∫ ξ : GridSpace n, (u (x + w ξ) - Q ξ) ∂stdGaussian (GridSpace n) + (1 / 2 : ℝ) * H a a := by
    have hu_w_int : Integrable (fun ξ : GridSpace n ↦ u (x + w ξ)) (stdGaussian (GridSpace n)) := by
      simpa only [← hula_w] using hint_u
    rw [ulaOp_def]; simp_rw [hula_w]; rw [integral_sub hu_w_int hint_Q, hQ_int_eq]; ring
  have ha_norm : ‖a‖ = h * ‖∇ V x‖ := by
    simp only [a, norm_smul, norm_neg, Real.norm_of_nonneg hh0.le]
  have hHaa_le : |(1 / 2 : ℝ) * H a a| ≤ (1 / 2 : ℝ) * C₂ * h ^ 2 * ‖∇ V x‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hH2 : ‖H‖ ≤ C₂ := by
      dsimp only [H]; rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two']; exact hu2 x
    calc (1 / 2 : ℝ) * ‖H a a‖
        ≤ (1 / 2 : ℝ) * ((‖H‖ * ‖a‖) * ‖a‖) := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * ((C₂ * (h * ‖∇ V x‖)) * (h * ‖∇ V x‖)) := by rw [ha_norm]; gcongr
      _ = (1 / 2 : ℝ) * C₂ * h ^ 2 * ‖∇ V x‖ ^ 2 := by ring
  have hrem_int : |∫ ξ : GridSpace n, (u (x + w ξ) - Q ξ) ∂stdGaussian (GridSpace n)| ≤
      (2 / 3 : ℝ) * C₃ * h ^ 3 * ‖∇ V x‖ ^ 3 + (4 / 3 : ℝ) * C₃ * Real.sqrt 2 * h * Real.sqrt h *
        ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hint_abs : Integrable (fun ξ : GridSpace n ↦ |u (x + w ξ) - Q ξ|)
        (stdGaussian (GridSpace n)) := by
      have hu_w_int : Integrable (fun ξ : GridSpace n ↦ u (x + w ξ))
          (stdGaussian (GridSpace n)) := by simpa only [← hula_w] using hint_u
      exact (hu_w_int.sub hint_Q).abs
    have h1 := integral_mono hint_abs hint_maj3 fun ξ ↦
      (hTaylor ξ).trans (mul_le_mul_of_nonneg_left (hw_cube ξ) (by positivity))
    have hb_cube : b ^ 3 = 2 * Real.sqrt 2 * h * Real.sqrt h := by
      calc b ^ 3 = b ^ 2 * b := by ring
        _ = (2 * h) * (Real.sqrt 2 * Real.sqrt h) := by
            rw [hb_sq]; simp only [b, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
        _ = 2 * Real.sqrt 2 * h * Real.sqrt h := by ring
    calc ∫ ξ : GridSpace n, |u (x + w ξ) - Q ξ| ∂stdGaussian (GridSpace n)
        ≤ ∫ ξ : GridSpace n, (C₃ / 6) * (4 * (‖a‖ ^ 3 + b ^ 3 * ‖ξ‖ ^ 3))
            ∂stdGaussian (GridSpace n) := h1
      _ = (C₃ / 6) * (4 * (‖a‖ ^ 3 + b ^ 3 *
            ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n))) := by
          rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _)
            ((integrable_norm_pow_stdGaussian 3).const_mul _), integral_const, probReal_univ,
            one_smul, integral_const_mul]
      _ = (2 / 3 : ℝ) * C₃ * h ^ 3 * ‖∇ V x‖ ^ 3 + (4 / 3 : ℝ) * C₃ * Real.sqrt 2 * h *
            Real.sqrt h * ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n) := by
          rw [ha_norm, hb_cube]; ring
  have htot : |ulaOp V h u x - u x - h * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)| ≤
      ((1 / 2 : ℝ) * C₂ * h ^ 2 * ‖∇ V x‖ ^ 2 + (2 / 3 : ℝ) * C₃ * h ^ 3 * ‖∇ V x‖ ^ 3 +
        (4 / 3 : ℝ) * C₃ * Real.sqrt 2 * h * Real.sqrt h *
          ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n)) := by
    rw [hdiff_eq]; exact (abs_add_le _ _).trans (by linarith)
  have h_le_sqrt : h ≤ Real.sqrt h :=
    (Real.sqrt_sq hh0.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have h2_le_sqrt : h ^ 2 ≤ Real.sqrt h := (by nlinarith : h ^ 2 ≤ h).trans h_le_sqrt
  have hdiv : |(ulaOp V h u x - u x) / h - (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)| =
      |ulaOp V h u x - u x - h * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)| / h := by
    rw [show (ulaOp V h u x - u x) / h - (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ) =
      (ulaOp V h u x - u x - h * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)) / h by field_simp [hh0.ne'],
      abs_div, abs_of_pos hh0]
  rw [hdiv, div_le_iff₀ hh0]
  have hI3_nn : 0 ≤ ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have ht1 : (1 / 2 : ℝ) * C₂ * h ^ 2 * ‖∇ V x‖ ^ 2 ≤
      (1 / 2 : ℝ) * C₂ * ‖∇ V x‖ ^ 2 * Real.sqrt h * h := by
    calc (1 / 2 : ℝ) * C₂ * h ^ 2 * ‖∇ V x‖ ^ 2 = (1 / 2 : ℝ) * C₂ * ‖∇ V x‖ ^ 2 * h * h := by ring
      _ ≤ (1 / 2 : ℝ) * C₂ * ‖∇ V x‖ ^ 2 * Real.sqrt h * h := by gcongr
  have ht2 : (2 / 3 : ℝ) * C₃ * h ^ 3 * ‖∇ V x‖ ^ 3 ≤
      (2 / 3 : ℝ) * C₃ * ‖∇ V x‖ ^ 3 * Real.sqrt h * h := by
    calc (2 / 3 : ℝ) * C₃ * h ^ 3 * ‖∇ V x‖ ^ 3 =
          (2 / 3 : ℝ) * C₃ * ‖∇ V x‖ ^ 3 * h ^ 2 * h := by ring
      _ ≤ (2 / 3 : ℝ) * C₃ * ‖∇ V x‖ ^ 3 * Real.sqrt h * h := by gcongr
  have ht3 : (4 / 3 : ℝ) * C₃ * Real.sqrt 2 * h * Real.sqrt h *
        ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n) =
      (4 / 3 : ℝ) * C₃ * Real.sqrt 2 *
        (∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n)) * Real.sqrt h * h := by ring
  linarith

end FixedStepResolvent

/-! ### Section 4: Zero Step-Size Limit and Main Smooth Stein–Poisson Theorem -/

section SmoothSteinPoissonLimit

private lemma abs_laplacian_le_of_iteratedFDeriv_two_le {n : ℕ} {u : GridSpace n → ℝ}
    (hu : ContDiff ℝ 2 u) {C₂ : ℝ} (hu2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂)
    (x : GridSpace n) : |Δ u x| ≤ (n * n : ℝ) * C₂ := by
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero x
  let e := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
  rw [laplacian_eq_sum_fderiv_fderiv e hdiff2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α : Fin n × Fin n, |fderiv ℝ (fderiv ℝ u) x (e α) (e α)| ≤ C₂ := fun α ↦ by
    have he1 : ‖e α‖ = 1 := e.norm_eq_one α
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ u) x (e α) (e α)‖
        ≤ ‖fderiv ℝ (fderiv ℝ u) x (e α)‖ * ‖e α‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖e α‖) * ‖e α‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 u x‖ := by
          rw [he1, mul_one, mul_one, norm_fderiv_fderiv_eq_iteratedFDeriv_two']
      _ ≤ C₂ := hu2 x
  calc ∑ α : Fin n × Fin n, |fderiv ℝ (fderiv ℝ u) x (e α) (e α)|
      ≤ ∑ _α : Fin n × Fin n, C₂ := Finset.sum_le_sum fun α _ ↦ hterm α
    _ = (n * n : ℝ) * C₂ := by simp [nsmul_eq_mul]

private lemma hessian_lipschitz_of_third_bound {n : ℕ} {u : GridSpace n → ℝ} (hu : ContDiff ℝ 3 u)
    {C₃ : ℝ} (hC3 : 0 ≤ C₃) (hu3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C₃) :
    LipschitzWith C₃.toNNReal (iteratedFDeriv ℝ 2 u) := by
  have hu2_diff : Differentiable ℝ (iteratedFDeriv ℝ 2 u) :=
    hu.differentiable_iteratedFDeriv (by decide : (2 : WithTop ℕ∞) < 3)
  have hu2_bd : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 2 u) x‖ ≤ C₃ := fun x ↦ by
    rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    change ‖iteratedFDeriv ℝ 3 u x‖ ≤ C₃
    rw [← norm_fderiv_third_eq_iteratedFDeriv_three hu x]
    exact hu3 x
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C₃ hC3]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hu2_diff z)
    (fun z _ ↦ hu2_bd z) (mem_univ y) (mem_univ x)

/-- Smooth-RHS existence and block-`ℓ₁` gradient control for the whole-space elliptic
Stein–Poisson equation `Δ u - ⟪∇ V, ∇ u⟫_ℝ = φ` under uniform block-diagonal Hessian dominance. -/
theorem exists_smooth_stein_poisson_solution_of_block_dominance
    {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {φ : GridSpace n → ℝ} (hφ_cd : ContDiff ℝ 3 φ)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hg_blk : ∀ x j, ‖imageBlock hm j (∇ φ x)‖ ≤ g j)
    {B₂ B₃ : ℝ} (hB2 : 0 ≤ B₂) (hB3 : 0 ≤ B₃)
    (hφ2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B₂) (hφ3 : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ B₃)
    (hφ_int : ∫ x, φ x ∂(normalizedDensityMeasure volume
      (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) = 0) :
    ∃ (u : GridSpace n → ℝ) (B : Fin (n / m) × Fin (n / m) → ℝ) (C₂ L_H : ℝ),
      ContDiff ℝ 2 u ∧
      u 0 = 0 ∧
      (∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = φ x) ∧
      (∀ j, 0 ≤ B j) ∧
      (∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B j) ∧
      (∑ j, B j ≤ κ⁻¹ * ∑ j, g j) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂) ∧
      LipschitzWith L_H.toNNReal (iteratedFDeriv ℝ 2 u) := by
  obtain ⟨hVcd, hκ, _, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  obtain ⟨_, hL2_pos, _⟩ := kappa_le_compMat_diag_le_L2 hn hV
  set G : ℝ := ∑ j, g j
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ ↦ hg_nn j
  set C₁ : ℝ := κ⁻¹ * G
  set C₂ : ℝ := κ⁻¹ * B₂ + 2 * L₃ * G * κ⁻¹ ^ 2
  set C₃ : ℝ := κ⁻¹ * B₃ + 2 * (3 * L₃ * B₂ + L₄ * G) * κ⁻¹ ^ 2 + 18 * L₃ ^ 2 * G * κ⁻¹ ^ 3
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hC2_nn : 0 ≤ C₂ := by positivity
  have hC3_nn : 0 ≤ C₃ := by positivity
  set h₀ : ℝ := min 1 (1 / (2 * L₂))
  have hh0_pos : 0 < h₀ := lt_min zero_lt_one (by positivity)
  have hh0_le1 : h₀ ≤ 1 := min_le_left _ _
  have hh0_L2 : h₀ * L₂ ≤ 1 / 2 := by
    calc h₀ * L₂ ≤ (1 / (2 * L₂)) * L₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hL2_pos.le
      _ = 1 / 2 := by field_simp
  let hSeq (k : ℕ) : ℝ := h₀ / ((k : ℝ) + 1)
  have hhSeq_pos : ∀ k, 0 < hSeq k := fun k ↦ div_pos hh0_pos (by positivity)
  have hhSeq_le1 : ∀ k, hSeq k ≤ 1 := fun k ↦
    (div_le_self hh0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hh0_le1
  have hhSeq_L2 : ∀ k, hSeq k * L₂ ≤ 1 / 2 := fun k ↦ by
    have hk_le : hSeq k ≤ h₀ := div_le_self hh0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (mul_le_mul_of_nonneg_right hk_le hL2_pos.le).trans hh0_L2
  let uSeq (k : ℕ) : GridSpace n → ℝ := ulaResolvent V (hSeq k) φ
  have hRes : ∀ k, ∃ (B : Fin (n / m) × Fin (n / m) → ℝ) (c_k : ℝ),
      ContDiff ℝ 3 (uSeq k) ∧ uSeq k 0 = 0 ∧
      (∀ j, 0 ≤ B j) ∧ (∑ j, B j ≤ C₁) ∧
      (∀ x j, ‖imageBlock hm j (∇ (uSeq k) x)‖ ≤ B j) ∧
      (∀ x, ‖∇ (uSeq k) x‖ ≤ C₁) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ C₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uSeq k))) x‖ ≤ C₃) ∧
      (∀ x, ulaOp V (hSeq k) (uSeq k) x - uSeq k x = hSeq k * (φ x - c_k)) := fun k ↦
    exists_fixed_step_resolvent hn hV hφ_cd hg_nn hg_blk hB2 hB3 hφ2 hφ3
      (hhSeq_pos k) (hhSeq_L2 k)
  let BSeq (k : ℕ) : Fin (n / m) × Fin (n / m) → ℝ := Classical.choose (hRes k)
  let cSeq (k : ℕ) : ℝ := Classical.choose (Classical.choose_spec (hRes k))
  have hSpec : ∀ k,
      ContDiff ℝ 3 (uSeq k) ∧ uSeq k 0 = 0 ∧
      (∀ j, 0 ≤ BSeq k j) ∧ (∑ j, BSeq k j ≤ C₁) ∧
      (∀ x j, ‖imageBlock hm j (∇ (uSeq k) x)‖ ≤ BSeq k j) ∧
      (∀ x, ‖∇ (uSeq k) x‖ ≤ C₁) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ C₂) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (uSeq k))) x‖ ≤ C₃) ∧
      (∀ x, ulaOp V (hSeq k) (uSeq k) x - uSeq k x = hSeq k * (φ x - cSeq k)) := fun k ↦
    Classical.choose_spec (Classical.choose_spec (hRes k))
  let K_err (x : GridSpace n) : ℝ :=
    (1 / 2 : ℝ) * C₂ * ‖∇ V x‖ ^ 2 + (2 / 3 : ℝ) * C₃ * ‖∇ V x‖ ^ 3 +
      (4 / 3 : ℝ) * C₃ * Real.sqrt 2 * ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n)
  have hPDE_approx : ∀ k x,
      |(φ x - cSeq k) - (Δ (uSeq k) x - ⟪∇ V x, ∇ (uSeq k) x⟫_ℝ)| ≤
        K_err x * Real.sqrt (hSeq k) := fun k x ↦ by
    have h1 := abs_ulaOp_sub_div_sub_laplacian_le V (hSpec k).1 hC2_nn hC3_nn
      (hSpec k).2.2.2.2.2.2.1 (hSpec k).2.2.2.2.2.2.2.1 (hhSeq_pos k) (hhSeq_le1 k) x
    have h2 := (hSpec k).2.2.2.2.2.2.2.2 x
    rwa [h2, mul_div_cancel_left₀ _ (hhSeq_pos k).ne'] at h1
  set M_c : ℝ := |φ 0| + K_err 0 + (n * n : ℝ) * C₂ + ‖∇ V 0‖ * C₁
  have hc_bd : ∀ k, |cSeq k| ≤ M_c := fun k ↦ by
    have h0 := hPDE_approx k 0
    have hΔ0 : |Δ (uSeq k) 0| ≤ (n * n : ℝ) * C₂ :=
      abs_laplacian_le_of_iteratedFDeriv_two_le ((hSpec k).1.of_le (by norm_num))
        (hSpec k).2.2.2.2.2.2.1 0
    have hV0 : |⟪∇ V 0, ∇ (uSeq k) 0⟫_ℝ| ≤ ‖∇ V 0‖ * C₁ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hSpec k).2.2.2.2.2.1 0) (norm_nonneg _))
    have hK0 : K_err 0 * Real.sqrt (hSeq k) ≤ K_err 0 := by
      have hK_nn : 0 ≤ K_err 0 := by
        have hI3 : 0 ≤ ∫ ξ : GridSpace n, ‖ξ‖ ^ 3 ∂stdGaussian (GridSpace n) :=
          integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
        simp only [K_err]; positivity
      exact mul_le_of_le_one_right hK_nn (Real.sqrt_le_one.mpr (hhSeq_le1 k))
    let d₀ : ℝ := (φ 0 - cSeq k) - (Δ (uSeq k) 0 - ⟪∇ V 0, ∇ (uSeq k) 0⟫_ℝ)
    have hc_eq : cSeq k = (φ 0 - d₀) + (⟪∇ V 0, ∇ (uSeq k) 0⟫_ℝ - Δ (uSeq k) 0) := by
      dsimp only [d₀]; ring
    calc |cSeq k| ≤ |φ 0 - d₀| + |⟪∇ V 0, ∇ (uSeq k) 0⟫_ℝ - Δ (uSeq k) 0| := by
          rw [hc_eq]; exact abs_add_le _ _
      _ ≤ (|φ 0| + |d₀|) + (|⟪∇ V 0, ∇ (uSeq k) 0⟫_ℝ| + |Δ (uSeq k) 0|) :=
          add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ M_c := by linarith
  let M_R (R : ℕ) : ℝ≥0 := (C₁ * ((R : ℝ) + 1) + C₁ + C₂ + C₃).toNNReal
  have hM_R : ∀ R : ℕ, (C₁ * ((R : ℝ) + 1) + C₁ + C₂ + C₃ : ℝ) ≤ M_R R := fun R ↦ le_max_left _ _
  have hu_cd : ∀ k, ContDiff ℝ 2 (uSeq k) := fun k ↦ (hSpec k).1.of_le (by norm_num)
  have hu_0 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      |uSeq k x| ≤ M_R R := fun R k x hx ↦ by
    have hx_norm : ‖x‖ ≤ (R : ℝ) + 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hSpec k).1.differentiable (by norm_num) z)
      (fun z _ ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hSpec k).2.2.2.2.2.1 z)
      (mem_univ 0) (mem_univ x)
    rw [(hSpec k).2.1, sub_zero, sub_zero, Real.norm_eq_abs] at hlip
    exact hlip.trans ((mul_le_mul_of_nonneg_left hx_norm hC1_nn).trans (by linarith [hM_R R]))
  have hu_1 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      ‖fderiv ℝ (uSeq k) x‖ ≤ M_R R := fun R k x _ ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact ((hSpec k).2.2.2.2.2.1 x).trans
      (by linarith [hM_R R, show 0 ≤ C₁ * ((R : ℝ) + 1) by positivity])
  have hu_2 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      ‖iteratedFDeriv ℝ 2 (uSeq k) x‖ ≤ M_R R := fun R k x _ ↦
    ((hSpec k).2.2.2.2.2.2.1 x).trans
      (by linarith [hM_R R, show 0 ≤ C₁ * ((R : ℝ) + 1) by positivity])
  have hu_hol : ∀ R : ℕ, ∀ k, HolderOnWith (M_R R) 1 (iteratedFDeriv ℝ 2 (uSeq k))
      (closedBall (0 : GridSpace n) ((R : ℝ) + 1)) := fun R k ↦ by
    have hlip := hessian_lipschitz_of_third_bound (hSpec k).1 hC3_nn (hSpec k).2.2.2.2.2.2.2.1
    refine ((hlip.weaken (show C₃.toNNReal ≤ M_R R by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal C₃ hC3_nn]
      linarith [hM_R R, show 0 ≤ C₁ * ((R : ℝ) + 1) by positivity])).holderWith).holderOnWith _
  obtain ⟨ψ, u, hψ_mono, hu_cd_lim, hlim0, hlim1, hlim2⟩ :=
    exists_c2_subseq_global_of_uniform_c2alpha hn zero_lt_one hu_cd hu_0 hu_1 hu_2 hu_hol
  let K_prod : Set (ℝ × (Fin (n / m) × Fin (n / m) → ℝ)) :=
    (Icc (-M_c) M_c) ×ˢ (Set.univ.pi fun _ ↦ Icc 0 C₁)
  have hK_mem : ∀ k, (cSeq (ψ k), BSeq (ψ k)) ∈ K_prod := fun k ↦ by
    refine ⟨abs_le.mp (hc_bd (ψ k)), fun j _ ↦ ⟨(hSpec (ψ k)).2.2.1 j, ?_⟩⟩
    exact (Finset.single_le_sum (fun i _ ↦ (hSpec (ψ k)).2.2.1 i) (Finset.mem_univ j)).trans
      (hSpec (ψ k)).2.2.2.1
  obtain ⟨⟨c_lim, B_lim⟩, -, σ, hσ_mono, hpair_lim⟩ :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq hK_mem
  have hc_lim : Tendsto (fun m ↦ cSeq (ψ (σ m))) atTop (𝓝 c_lim) :=
    (continuous_fst.tendsto _).comp hpair_lim
  have hB_lim : ∀ j, Tendsto (fun m ↦ BSeq (ψ (σ m)) j) atTop (𝓝 (B_lim j)) := fun j ↦
    ((continuous_apply j).comp continuous_snd).tendsto _ |>.comp hpair_lim
  let χ : ℕ → ℕ := ψ ∘ σ
  have hχ_mono : StrictMono χ := hψ_mono.comp hσ_mono
  have hu_at : ∀ x, Tendsto (fun m ↦ uSeq (χ m) x) atTop (𝓝 (u x)) := fun x ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ((hlim0 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
      hσ_mono.tendsto_atTop
  have hf1_at : ∀ x, Tendsto (fun m ↦ fderiv ℝ (uSeq (χ m)) x) atTop (𝓝 (fderiv ℝ u x)) :=
    fun x ↦ by
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      exact ((hlim1 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
        hσ_mono.tendsto_atTop
  have hf2_at : ∀ x, Tendsto (fun m ↦ fderiv ℝ (fderiv ℝ (uSeq (χ m))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ u) x)) := fun x ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    exact ((hlim2 R).tendsto_at (by simp [mem_closedBall, dist_zero_right]; linarith)).comp
      hσ_mono.tendsto_atTop
  have hgrad_at : ∀ x, Tendsto (fun m ↦ ∇ (uSeq (χ m)) x) atTop (𝓝 (∇ u x)) := fun x ↦
    ((toDual ℝ (GridSpace n)).symm.continuous.tendsto _).comp (hf1_at x)
  have hu0 : u 0 = 0 := tendsto_nhds_unique (hu_at 0)
    (by simp [fun m ↦ (hSpec (χ m)).2.1])
  have hB_nn : ∀ j, 0 ≤ B_lim j := fun j ↦
    ge_of_tendsto (hB_lim j) (Eventually.of_forall fun m ↦ (hSpec (χ m)).2.2.1 j)
  have hB_sum : ∑ j, B_lim j ≤ C₁ :=
    le_of_tendsto (tendsto_finsetSum Finset.univ fun j _ ↦ hB_lim j)
      (Eventually.of_forall fun m ↦ (hSpec (χ m)).2.2.2.1)
  have hu_blk : ∀ x j, ‖imageBlock hm j (∇ u x)‖ ≤ B_lim j := fun x j ↦
    le_of_tendsto_of_tendsto (((imageBlock hm j).continuous.norm.tendsto _).comp (hgrad_at x))
      (hB_lim j) (Eventually.of_forall fun m ↦ (hSpec (χ m)).2.2.2.2.1 x j)
  have hu_grad : ∀ x, ‖∇ u x‖ ≤ C₁ := fun x ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact (norm_gradient_le_sum_imageBlock_bound hu_blk x).trans hB_sum
  have hu_f2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₂ := fun x ↦ by
    rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two']
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hf2_at x))
      (Eventually.of_forall fun m ↦ ?_)
    change ‖fderiv ℝ (fderiv ℝ (uSeq (χ m))) x‖ ≤ C₂
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two']
    exact (hSpec (χ m)).2.2.2.2.2.2.1 x
  have hu_lip : LipschitzWith C₃.toNNReal (iteratedFDeriv ℝ 2 u) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C₃ hC3_nn]
    have hnorm_lim : Tendsto (fun m ↦ ‖fderiv ℝ (fderiv ℝ (uSeq (χ m))) x -
        fderiv ℝ (fderiv ℝ (uSeq (χ m))) y‖) atTop
        (𝓝 ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖) :=
      (continuous_norm.tendsto _).comp ((hf2_at x).sub (hf2_at y))
    have h2_eq : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ =
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
        have heq : (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) v =
            (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (v 0) (v 1) := by
          simp [iteratedFDeriv_two_apply]
        rw [heq]
        calc ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (v 0) (v 1)‖
            ≤ ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (v 0)‖ * ‖v 1‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖v 0‖) * ‖v 1‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ∏ i : Fin 2, ‖v i‖ := by
              simp [Fin.prod_univ_two, mul_assoc]
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
        have hev : (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) a b =
            (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) ![a, b] := by
          simp [iteratedFDeriv_two_apply]
        rw [hev]
        calc ‖(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) ![a, b]‖
            ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ * ∏ i : Fin 2, ‖![a, b] i‖ :=
              (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ * ‖a‖ * ‖b‖ := by
              simp [Fin.prod_univ_two, mul_assoc]
    rw [h2_eq]
    refine le_of_tendsto hnorm_lim (Eventually.of_forall fun m ↦ ?_)
    have hdiff2 : Differentiable ℝ (fderiv ℝ (fderiv ℝ (uSeq (χ m)))) :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp
        ((contDiff_succ_iff_fderiv (n := 2)).mp (hSpec (χ m)).1).2.2).2.2).differentiable
        one_ne_zero
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff2 z)
      (fun z _ ↦ (hSpec (χ m)).2.2.2.2.2.2.2.1 z) (mem_univ y) (mem_univ x)
  have hPDE_c : ∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = φ x - c_lim := fun x ↦ by
    have hΔ_at : Tendsto (fun m ↦ Δ (uSeq (χ m)) x) atTop (𝓝 (Δ u x)) := by
      let e := EuclideanSpace.basisFun (Fin n × Fin n) ℝ
      have hdiff2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hu_cd_lim).2.2.differentiable one_ne_zero x
      have hdiff2_m : ∀ m, DifferentiableAt ℝ (fderiv ℝ (uSeq (χ m))) x := fun m ↦
        ((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd (χ m))).2.2.differentiable one_ne_zero x
      rw [laplacian_eq_sum_fderiv_fderiv e hdiff2]
      simp_rw [fun m ↦ laplacian_eq_sum_fderiv_fderiv e (hdiff2_m m)]
      exact tendsto_finsetSum Finset.univ fun α _ ↦
        ((ContinuousLinearMap.apply ℝ ℝ (e α)).continuous.comp
          (ContinuousLinearMap.apply ℝ (GridSpace n →L[ℝ] ℝ) (e α)).continuous).tendsto _ |>.comp
          (hf2_at x)
    have hL_at : Tendsto (fun m ↦ Δ (uSeq (χ m)) x - ⟪∇ V x, ∇ (uSeq (χ m)) x⟫_ℝ) atTop
        (𝓝 (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)) :=
      hΔ_at.sub ((continuous_const.inner continuous_id).tendsto _ |>.comp (hgrad_at x))
    have h_err0 : Tendsto (fun m ↦ K_err x * Real.sqrt (hSeq (χ m))) atTop (𝓝 0) := by
      have hdiv0 : Tendsto (fun m : ℕ ↦ h₀ / ((χ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hχ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hdiv0).const_mul (K_err x)
    have hdiff_lim : Tendsto (fun m ↦ (φ x - cSeq (χ m)) -
        (Δ (uSeq (χ m)) x - ⟪∇ V x, ∇ (uSeq (χ m)) x⟫_ℝ)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun m ↦ K_err x * Real.sqrt (hSeq (χ m)))
        (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs]; exact hPDE_approx (χ m) x) h_err0
    exact (sub_eq_zero.mp (tendsto_nhds_unique ((tendsto_const_nhds.sub hc_lim).sub hL_at)
      hdiff_lim)).symm
  have hc_zero : c_lim = 0 := by
    let ν := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    have hV_coercive := quadratic_coercivity_of_blockDominance hV
    have hV_grad : ∃ L₀ ≥ 0, ∀ x, ‖∇ V x‖ ≤ L₀ * (1 + ‖x‖) := by
      refine ⟨‖∇ V 0‖ + L₂, by positivity, fun x ↦ ?_⟩
      calc ‖∇ V x‖ ≤ ‖∇ V 0‖ + L₂ * ‖x‖ := norm_gradient_le_linear_of_blockDominance hV x
        _ ≤ (‖∇ V 0‖ + L₂) * (1 + ‖x‖) := by
            nlinarith [norm_nonneg (∇ V 0), norm_nonneg x,
              (hasUniformBlockHessianDominance_data hV).2.2.1]
    have hu_lap : ∃ B₂', ∀ x, |Δ u x| ≤ B₂' * (1 + ‖x‖ ^ 2) :=
      ⟨(n * n : ℝ) * C₂, fun x ↦
        (abs_laplacian_le_of_iteratedFDeriv_two_le hu_cd_lim hu_f2 x).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖]))⟩
    have hIBP := integral_laplacian_sub_inner_gradient_boltzmann_eq_zero
      (hVcd.of_le (by norm_num)) hV_coercive hV_grad hu_cd_lim ⟨C₁, hu_grad⟩ hu_lap
    obtain ⟨c₀, hc₀, C₀, hV_low⟩ := hV_coercive
    have hφ_int_ν : Integrable φ ν := by
      have hφ_growth : ∀ x, |φ x| ≤ (|φ 0| + G) * (1 + ‖x‖ ^ 1) := fun x ↦ by
        have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hφ_cd.differentiable (by norm_num) z)
          (fun z _ ↦ norm_gradient_le_sum_imageBlock_bound hg_blk z) (mem_univ 0) (mem_univ x)
        rw [sub_zero, Real.norm_eq_abs] at hlip
        have h1 : |φ x| ≤ |φ 0| + G * ‖x‖ := by linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]
        nlinarith [pow_one ‖x‖, norm_nonneg x, abs_nonneg (φ 0)]
      exact integrable_boltzmann_of_poly_growth hVcd.continuous.measurable hc₀ hV_low
        hφ_cd.continuous.aestronglyMeasurable hφ_growth
    have : IsProbabilityMeasure ν :=
      isProbabilityMeasure_boltzmann hVcd.continuous ⟨c₀, hc₀, C₀, hV_low⟩
    have h_eq0 : ∫ x, (φ x - c_lim) ∂ν = 0 := by simpa only [hPDE_c] using hIBP
    rw [integral_sub hφ_int_ν (integrable_const _), integral_const, probReal_univ, one_smul,
      hφ_int, zero_sub, neg_eq_zero] at h_eq0
    exact h_eq0
  refine ⟨u, B_lim, C₂, C₃, hu_cd_lim, hu0, fun x ↦ ?_, hB_nn, hu_blk, hB_sum, hu_f2, hu_lip⟩
  rw [hPDE_c x, hc_zero, sub_zero]

end SmoothSteinPoissonLimit

end Papers.arxiv_2409_09810
