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

public import Papers.arxiv_2409_09810.BlockPartition
public import Papers.arxiv_2409_09810.WholeSpaceIBP

import PaperLib.Analysis.EllipticPDE.SchauderDrift
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Uniform Block Hessian Dominance and Global `C²` Compactness

Uniform block-diagonal Hessian dominance predicate for `C⁴` potentials on `GridSpace n`,
implied quadratic coercivity and linear gradient growth bounds, comparison-matrix diagonal bounds,
and a Cantor-diagonal global `C²` subsequential compactness theorem on concentric Euclidean balls.

## Main declarations

* `Papers.«arxiv-2409.09810».HasUniformBlockHessianDominance`: predicate for a `C⁴` potential `V`
  with symmetric block comparison matrix `M`, uniform margin `κ > 0`, and derivative bounds
  `L₂, L₃, L₄`.
* `Papers.«arxiv-2409.09810».quadratic_coercivity_of_blockDominance`,
  `Papers.«arxiv-2409.09810».norm_gradient_le_linear_of_blockDominance`: quadratic coercivity and
  linear gradient growth from uniform block Hessian dominance.
* `Papers.«arxiv-2409.09810».exists_c2_subseq_global_of_uniform_c2alpha`: Cantor-diagonal global
  `C²` compactness theorem from uniform `C^{2,α}` bounds on concentric closed balls.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 3 / Appendix A.1 (`\label{lem:PoisGrad}`,
  lines 1054–1133): uniform block-diagonal Hessian dominance and `C^{2,α}` precompactness.
-/

public section

open Filter Gradient InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 1: Uniform Block-Dominance Predicate and Coercivity Helpers -/

/-- Uniform block-diagonal Hessian dominance for a `C⁴` potential `V` on `GridSpace n` with
block size `m` (`hm : m ∣ n`), dominance margin `κ > 0`, and global bounds `L₂, L₃, L₄`. -/
def HasUniformBlockHessianDominance {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ)
    (κ L₂ L₃ L₄ : ℝ) : Prop :=
  ContDiff ℝ 4 V ∧ 0 < κ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ ∧ 0 ≤ L₄ ∧
    (∀ x, ‖fderiv ℝ (∇ V) x‖ ≤ L₂) ∧
    (∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ L₃) ∧
    (∀ x, ‖iteratedFDeriv ℝ 4 V x‖ ≤ L₄) ∧
    ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
      (∀ x j (u : GridSpace m),
        M j j * ‖u‖ ^ 2 ≤
          ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ) ∧
      (∀ x j k, j ≠ k → ∀ (u : GridSpace m),
        ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖) ∧
      (∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j)

/-- Defining formula for `HasUniformBlockHessianDominance`. -/
theorem hasUniformBlockHessianDominance_def {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ)
    (κ L₂ L₃ L₄ : ℝ) :
    HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄ =
      (ContDiff ℝ 4 V ∧ 0 < κ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ ∧ 0 ≤ L₄ ∧
        (∀ x, ‖fderiv ℝ (∇ V) x‖ ≤ L₂) ∧
        (∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ L₃) ∧
        (∀ x, ‖iteratedFDeriv ℝ 4 V x‖ ≤ L₄) ∧
        ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
          (∀ x j (u : GridSpace m),
            M j j * ‖u‖ ^ 2 ≤
              ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ) ∧
          (∀ x j k, j ≠ k → ∀ (u : GridSpace m),
            ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖) ∧
          (∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j)) := by rfl

@[simp, grind =] theorem hasUniformBlockHessianDominance_iff {n m : ℕ} (hm : m ∣ n)
    (V : GridSpace n → ℝ) (κ L₂ L₃ L₄ : ℝ) :
    HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄ ↔
      (ContDiff ℝ 4 V ∧ 0 < κ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ ∧ 0 ≤ L₄ ∧
        (∀ x, ‖fderiv ℝ (∇ V) x‖ ≤ L₂) ∧
        (∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ L₃) ∧
        (∀ x, ‖iteratedFDeriv ℝ 4 V x‖ ≤ L₄) ∧
        ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
          (∀ x j (u : GridSpace m),
            M j j * ‖u‖ ^ 2 ≤
              ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ) ∧
          (∀ x j k, j ≠ k → ∀ (u : GridSpace m),
            ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖) ∧
          (∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j)) := by rfl

theorem isSymmetric_fderiv_gradient {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ ι) :
    ((fderiv ℝ (∇ f) x : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgrad : Differentiable ℝ (∇ f) :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall fun y ↦ hf1 y)
    (hgrad x).hasFDerivAt

theorem opNorm_le_max_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {a b : ℝ} (ha : ∀ v, a * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (hb : ∀ v, ⟪T v, v⟫_ℝ ≤ b * ‖v‖ ^ 2) :
    ‖T‖ ≤ max |a| |b| := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, abs_div, abs_sq, div_le_iff₀ hv2]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := ha v
      have h2 : -(max |a| |b|) ≤ a := by linarith [neg_le_abs a, le_max_left |a| |b|]
      nlinarith [sq_nonneg ‖v‖]
    · have h1 := hb v
      have h2 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      nlinarith [sq_nonneg ‖v‖]

theorem compMat_offdiag_nonneg {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ}
    (hoff : ∀ x j k, j ≠ k → ∀ (u : GridSpace m),
      ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖)
    {j k : Fin (n / m) × Fin (n / m)} (hjk : j ≠ k) : 0 ≤ M j k := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; exact j.1.elim0
    · exact hpos
  let u₀ : GridSpace m := EuclideanSpace.single (⟨0, hm_pos⟩, ⟨0, hm_pos⟩) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  have h1 := (norm_nonneg _).trans (hoff 0 j k hjk u₀)
  rwa [hu₀, mul_one] at h1

theorem inner_fderiv_gradient_ge_of_blockDominance {n m : ℕ} {hm : m ∣ n}
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄) (x v : GridSpace n) :
    κ * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) x v⟫_ℝ := by
  rcases hV with ⟨_, _, _, _, _, _, _, _, M, hMsym, hdiag_ge, hoff_le, hrow⟩
  let vb := fun j ↦ imageBlock hm j v
  have hdiag : ∀ j, M j j * ‖vb j‖ ^ 2 ≤
      ⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j (vb j)))⟫_ℝ :=
    fun j ↦ hdiag_ge x j (vb j)
  have hoff : ∀ j, ∀ k ∈ Finset.univ.erase j,
      -((1 / 2 : ℝ) * M j k * ‖vb j‖ ^ 2 + (1 / 2 : ℝ) * M j k * ‖vb k‖ ^ 2) ≤
        ⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))⟫_ℝ := by
    intro j k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hMjk : 0 ≤ M j k := compMat_offdiag_nonneg hoff_le hjk
    have hcs : |⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))⟫_ℝ| ≤
        M j k * (‖vb j‖ * ‖vb k‖) := by
      calc |⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))⟫_ℝ|
          ≤ ‖vb j‖ * ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖vb j‖ * (M j k * ‖vb k‖) :=
            mul_le_mul_of_nonneg_left (hoff_le x j k hjk (vb k)) (norm_nonneg _)
        _ = M j k * (‖vb j‖ * ‖vb k‖) := by ring
    nlinarith [sq_nonneg (‖vb j‖ - ‖vb k‖), (abs_le.mp hcs).1]
  have hswap : ∑ j, ∑ k ∈ Finset.univ.erase j, M j k * ‖vb k‖ ^ 2 =
      ∑ j, (∑ k ∈ Finset.univ.erase j, M j k) * ‖vb j‖ ^ 2 := by
    have h1 : ∀ j, ∑ k ∈ Finset.univ.erase j, M j k * ‖vb k‖ ^ 2 =
        ∑ k, if k = j then 0 else M j k * ‖vb k‖ ^ 2 := fun j ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ if k = j then 0 else M j k * ‖vb k‖ ^ 2)
        (Finset.mem_univ j)]; simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_erase.mp hk).1).symm
    have h2 : ∀ k, ∑ j, (if k = j then 0 else M j k * ‖vb k‖ ^ 2) =
        (∑ j ∈ Finset.univ.erase k, M k j) * ‖vb k‖ ^ 2 := fun k ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if k = j then 0 else M j k * ‖vb k‖ ^ 2)
        (Finset.mem_univ k), Finset.sum_mul]; simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hsym : M j k = M k j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym k) j
      simp [hkj, hsym]
    simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [h2]
  have hexpand : ⟪v, fderiv ℝ (∇ V) x v⟫_ℝ =
      ∑ j, ⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j (vb j)))⟫_ℝ +
        ∑ j, ∑ k ∈ Finset.univ.erase j,
          ⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))⟫_ℝ := by
    rw [inner_eq_sum_inner_imageBlock hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_sum : v = ∑ k, embedImageBlock hm k (vb k) := (sum_embedImageBlock_imageBlock hm v).symm
    conv_lhs => rhs; rhs; rw [hv_sum, map_sum]
    rw [map_sum, inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hexpand, ← sum_norm_imageBlock_sq hm v, Finset.mul_sum]
  have hsum_off : -(∑ j, (∑ k ∈ Finset.univ.erase j, M j k) * ‖vb j‖ ^ 2) ≤
      ∑ j, ∑ k ∈ Finset.univ.erase j,
        ⟪vb j, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k (vb k)))⟫_ℝ := by
    refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum (hoff j))
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul]
    linarith [congr_arg (fun t : ℝ ↦ (1 / 2 : ℝ) * t) hswap]
  have hsum_diag := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdiag j
  have hsum_k : ∑ j, κ * ‖vb j‖ ^ 2 ≤
      ∑ j, M j j * ‖vb j‖ ^ 2 - ∑ j, (∑ k ∈ Finset.univ.erase j, M j k) * ‖vb j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by have := hrow j; nlinarith [sq_nonneg ‖vb j‖]
  linarith

/-- Uniform block-diagonal Hessian dominance implies quadratic coercivity of `V`. -/
theorem quadratic_coercivity_of_blockDominance {n m : ℕ} {hm : m ∣ n}
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄) :
    ∃ c₀ > 0, ∃ C₀, ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x := by
  have hV_c2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_num)
  have hV1 : Differentiable ℝ V := hV_c2.differentiable (by norm_num)
  have hVg : Differentiable ℝ (∇ V) :=
    (hV_c2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hκ : 0 < κ := hV.2.1
  refine ⟨κ / 4, by positivity, ‖∇ V 0‖ ^ 2 / κ - V 0, fun x ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ V (t • x)
  have hg_c2 : ContDiff ℝ 2 g := hV_c2.comp (contDiff_id.smul contDiff_const)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪∇ V (t • x), x⟫_ℝ t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    have hcomp := (hV1 (t • x)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t ht
    exact hcomp.congr_deriv (by simp)
  have hg_deriv2 : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪∇ V (s • x), x⟫_ℝ)
      ⟪fderiv ℝ (∇ V) (t • x) x, x⟫_ℝ t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ s • x) x t := by simpa using (hasDerivAt_id t).smul_const x
    simpa using (((hVg (t • x)).hasFDerivAt.comp_hasDerivAt t ht).inner ℝ (hasDerivAt_const t x))
  have hTaylor : ∃ t ∈ Ioo (0 : ℝ) 1,
      g 1 - (g 0 + deriv g 0 * (1 - 0)) = iteratedDeriv 2 g t * (1 - 0) ^ 2 / 2 := by
    have h1 := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
      zero_ne_one (n := 1) ((hg_c2.contDiffOn).mono (subset_univ _))
    have hpoly : taylorWithinEval g 1 (uIcc 0 1) 0 1 = g 0 + deriv g 0 * (1 - 0) := by
      rw [TauCeti.taylorWithinEval_uIcc_eq_univ zero_ne_one (hg_c2.contDiffAt.of_le (by norm_num))]
      simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, mul_comm]
    rw [hpoly] at h1
    simpa [uIoo_of_le zero_le_one] using h1
  obtain ⟨t, -, ht⟩ := hTaylor
  have hg1 : g 1 = V x := by simp [g]
  have hg0 : g 0 = V 0 := by simp [g]
  have hdg0 : deriv g 0 = ⟪∇ V 0, x⟫_ℝ := by simpa using (hg_deriv 0).deriv
  have hd2g : iteratedDeriv 2 g t = ⟪fderiv ℝ (∇ V) (t • x) x, x⟫_ℝ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_eq : deriv g = fun s ↦ ⟪∇ V (s • x), x⟫_ℝ := funext fun s ↦ (hg_deriv s).deriv
    rw [hderiv_eq]; exact (hg_deriv2 t).deriv
  have hlb := inner_fderiv_gradient_ge_of_blockDominance hV (t • x) x
  rw [real_inner_comm] at hlb
  have hVx : V x ≥ V 0 + ⟪∇ V 0, x⟫_ℝ + (κ / 2) * ‖x‖ ^ 2 := by
    rw [hg1, hg0, hdg0, hd2g] at ht; linarith
  have hcs : -⟪∇ V 0, x⟫_ℝ ≤ ‖∇ V 0‖ * ‖x‖ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (∇ V 0) x)).1]
  have hsq : ‖∇ V 0‖ * ‖x‖ ≤ (κ / 4) * ‖x‖ ^ 2 + ‖∇ V 0‖ ^ 2 / κ := by
    refine le_of_mul_le_mul_left ?_ hκ
    have h2 : κ * (‖∇ V 0‖ * ‖x‖) ≤ (κ ^ 2 / 4) * ‖x‖ ^ 2 + ‖∇ V 0‖ ^ 2 := by
      nlinarith [sq_nonneg (κ * ‖x‖ - 2 * ‖∇ V 0‖)]
    calc κ * (‖∇ V 0‖ * ‖x‖) ≤ (κ ^ 2 / 4) * ‖x‖ ^ 2 + ‖∇ V 0‖ ^ 2 := h2
      _ = κ * (κ / 4 * ‖x‖ ^ 2 + ‖∇ V 0‖ ^ 2 / κ) := by field_simp
  linarith

/-- Linear gradient growth `‖∇ V x‖ ≤ ‖∇ V 0‖ + L₂ * ‖x‖` under uniform block Hessian
dominance. -/
theorem norm_gradient_le_linear_of_blockDominance {n m : ℕ} {hm : m ∣ n}
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄) (x : GridSpace n) :
    ‖∇ V x‖ ≤ ‖∇ V 0‖ + L₂ * ‖x‖ := by
  have hVg : Differentiable ℝ (∇ V) :=
    ((hV.1.of_le (by norm_num)).gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hdiff := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hVg z)
    (fun z _ ↦ hV.2.2.2.2.2.1 z) (mem_univ 0) (mem_univ x)
  rw [sub_zero] at hdiff
  have htri : ‖∇ V x‖ ≤ ‖∇ V x - ∇ V 0‖ + ‖∇ V 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (∇ V x - ∇ V 0) (∇ V 0)
  linarith

theorem kappa_le_compMat_diag_le_L2 {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄) :
    0 < m ∧ 0 < L₂ ∧
      ∃ M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ, M.IsSymm ∧
        (∀ j k, j ≠ k → 0 ≤ M j k) ∧
        (∀ j, κ ≤ M j j ∧ M j j ≤ L₂) ∧
        (∀ x j (u : GridSpace m),
          M j j * ‖u‖ ^ 2 ≤
            ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ) ∧
        (∀ x j k, j ≠ k → ∀ (u : GridSpace m),
          ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖) ∧
        (∀ j, ∑ k ∈ Finset.univ.erase j, M j k + κ ≤ M j j) := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rcases zero_dvd_iff.mp hm with rfl; omega
    · exact hpos
  rcases hV with ⟨_, hκ, _, _, _, hhess, _, _, M, hMsym, hdiag, hoff, hrow⟩
  have hMnn : ∀ j k, j ≠ k → 0 ≤ M j k := fun j k hjk ↦ compMat_offdiag_nonneg hoff hjk
  have hMdiag : ∀ j, κ ≤ M j j ∧ M j j ≤ L₂ := fun j ↦ by
    have hlow : κ ≤ M j j := by
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, M j k :=
        Finset.sum_nonneg fun k hk ↦ hMnn j k (Finset.mem_erase.mp hk).1.symm
      linarith [hrow j]
    have hup : M j j ≤ L₂ := by
      let u₀ : GridSpace m := EuclideanSpace.single (⟨0, hm_pos⟩, ⟨0, hm_pos⟩) 1
      have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
      have h1 := hdiag 0 j u₀
      have h2 : ⟪u₀, imageBlock hm j (fderiv ℝ (∇ V) 0 (embedImageBlock hm j u₀))⟫_ℝ ≤ L₂ := by
        calc ⟪u₀, imageBlock hm j (fderiv ℝ (∇ V) 0 (embedImageBlock hm j u₀))⟫_ℝ
            ≤ ‖u₀‖ * ‖imageBlock hm j (fderiv ℝ (∇ V) 0 (embedImageBlock hm j u₀))‖ :=
              real_inner_le_norm _ _
          _ ≤ 1 * ‖fderiv ℝ (∇ V) 0 (embedImageBlock hm j u₀)‖ := by
              rw [hu₀, one_mul]
              simpa [one_mul] using
                norm_imageBlock_le hm j (fderiv ℝ (∇ V) 0 (embedImageBlock hm j u₀))
          _ ≤ ‖fderiv ℝ (∇ V) 0‖ * ‖embedImageBlock hm j u₀‖ := by
              rw [one_mul]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ L₂ * 1 := by
              rw [norm_embedImageBlock, hu₀]
              exact mul_le_mul_of_nonneg_right (hhess 0) zero_le_one
          _ = L₂ := mul_one L₂
      rw [hu₀, one_pow, mul_one] at h1
      exact h1.trans h2
    exact ⟨hlow, hup⟩
  have hL2_pos : 0 < L₂ := by
    have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
    let j₀ : Fin (n / m) × Fin (n / m) := (⟨0, hq_pos⟩, ⟨0, hq_pos⟩)
    exact lt_of_lt_of_le hκ ((hMdiag j₀).1.trans (hMdiag j₀).2)
  exact ⟨hm_pos, hL2_pos, M, hMsym, hMnn, hMdiag, hdiag, hoff, hrow⟩

/-! ### Section 2: Cantor-Diagonal Global `C²` Compactness on `GridSpace n` -/

section GlobalC2Compactness

private noncomputable def precomp1CLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.comp L
      map_add' := fun T₁ T₂ ↦ by ext a; simp
      map_smul' := fun c T ↦ by ext a; simp }
    ‖L‖
    (fun T ↦ by
      refine (ContinuousLinearMap.opNorm_comp_le T L).trans_eq (mul_comm _ _))

private lemma precomp1CLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (T : F →L[ℝ] ℝ) :
    precomp1CLM L T = T.comp L := rfl

private lemma fderiv_fderiv_comp_linearIsometryEquiv_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {r : ℝ}
    {w : F → ℝ} (hw : ContDiffOn ℝ 2 w (ball 0 r)) {x : E} (hx : x ∈ ball (0 : E) r)
    (D₂ : F →L[ℝ] F →L[ℝ] ℝ) (hD2 : HasFDerivAt (fderiv ℝ w) D₂ (e x)) (a b : E) :
    fderiv ℝ (fderiv ℝ (w ∘ e)) x a b = D₂ (e a) (e b) := by
  let L : E →L[ℝ] F := e
  have hev : fderiv ℝ (w ∘ e) =ᶠ[𝓝 x] (precomp1CLM L ∘ (fderiv ℝ w) ∘ e) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy_ball : e y ∈ ball (0 : F) r := by simpa [mem_ball, dist_zero_right] using hy
    have hdw : HasFDerivAt w (fderiv ℝ w (e y)) (e y) :=
      ((hw.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hy_ball)).hasFDerivAt
    exact (hdw.comp y L.hasFDerivAt).fderiv.trans (precomp1CLM_apply L _).symm
  have hd := (precomp1CLM L).hasFDerivAt.comp x (hD2.comp x L.hasFDerivAt)
  rw [hev.fderiv_eq, hd.fderiv]; rfl

private lemma fderiv_fderiv_comp_linearIsometryEquiv_global {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {g : F → ℝ} (hg : ContDiff ℝ 2 g) (x a b : E) :
    fderiv ℝ (fderiv ℝ (g ∘ e)) x a b = fderiv ℝ (fderiv ℝ g) (e x) (e a) (e b) := by
  have hg2 : Differentiable ℝ (fderiv ℝ g) :=
    (((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2).differentiable one_ne_zero
  exact fderiv_fderiv_comp_linearIsometryEquiv_ball e hg.contDiffOn
    (mem_ball_zero_iff.mpr (lt_add_one ‖x‖)) (fderiv ℝ (fderiv ℝ g) (e x))
    (hg2 (e x)).hasFDerivAt a b

private lemma norm_precomp_bilinear_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hL : ‖L‖ ≤ 1)
    {A B : E →L[ℝ] E →L[ℝ] ℝ} {C D : F →L[ℝ] F →L[ℝ] ℝ}
    (hA : ∀ a b, A a b = C (L a) (L b)) (hB : ∀ a b, B a b = D (L a) (L b)) :
    ‖A - B‖ ≤ ‖C - D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  change ‖A a b - B a b‖ ≤ ‖C - D‖ * ‖a‖ * ‖b‖
  rw [hA a b, hB a b]
  have hsub : C (L a) (L b) - D (L a) (L b) = (C - D) (L a) (L b) := rfl
  rw [hsub]
  calc ‖(C - D) (L a) (L b)‖ ≤ ‖(C - D) (L a)‖ * ‖L b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖C - D‖ * ‖L a‖) * (‖L‖ * ‖b‖) :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) (by positivity)
    _ ≤ (‖C - D‖ * (1 * ‖a‖)) * (1 * ‖b‖) := by
        have hLa : ‖L a‖ ≤ 1 * ‖a‖ := (ContinuousLinearMap.le_opNorm L a).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg a))
        have hLb : ‖L‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg b)
        gcongr
    _ = ‖C - D‖ * ‖a‖ * ‖b‖ := by ring

private lemma fderiv_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {g : F → ℝ}
    (hg : Differentiable ℝ g) (x : E) :
    fderiv ℝ (g ∘ e) x = (fderiv ℝ g (e x)).comp (e : E →L[ℝ] F) :=
  ((hg (e x)).hasFDerivAt.comp x (e : E →L[ℝ] F).hasFDerivAt).fderiv

private lemma extract_ball_subseq {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α)
    (R : ℕ) (M : ℝ≥0) {u : ℕ → GridSpace n → ℝ}
    (hu_cd : ∀ k, ContDiff ℝ 2 (u k))
    (hu_0 : ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), |u k x| ≤ M)
    (hu_1 : ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), ‖fderiv ℝ (u k) x‖ ≤ M)
    (hu_2 : ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M)
    (hu_hol : ∀ k, HolderOnWith M α (iteratedFDeriv ℝ 2 (u k))
      (closedBall (0 : GridSpace n) ((R : ℝ) + 1))) :
    ∃ (φ : ℕ → ℕ) (v : GridSpace n → ℝ),
      StrictMono φ ∧ ContDiffOn ℝ 2 v (ball 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) (fderiv ℝ v) atTop
        (ball 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) (fderiv ℝ (fderiv ℝ v)) atTop
        (ball 0 ((R : ℝ) + 1)) := by
  let d : ℕ := n * n - 1
  have hd : n * n = d + 1 := by have : 0 < n * n := Nat.mul_pos hn hn; omega
  let e : GridSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv.trans (finCongr hd))
  let L_symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GridSpace n := e.symm
  let L_fwd : GridSpace n →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := e
  have hL_symm_le : ‖L_symm‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [L_symm]
  have hL_fwd_le : ‖L_fwd‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [L_fwd]
  let g : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun k y ↦ u k (e.symm y)
  have hg_cd : ∀ k, ContDiffOn ℝ 2 (g k) (ball 0 (2 * ((R : ℝ) + 1))) := fun k ↦
    ((hu_cd k).comp L_symm.contDiff).contDiffOn
  have he_mem : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1),
      e.symm y ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1) := fun y hy ↦ by
    simpa [mem_closedBall, dist_zero_right] using hy
  have hg_0 : ∀ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1),
      |g k y| ≤ M := fun k y hy ↦ hu_0 k (e.symm y) (he_mem y hy)
  have hg_1 : ∀ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1),
      ‖fderiv ℝ (g k) y‖ ≤ M := fun k y hy ↦ by
    have hcomp : fderiv ℝ (g k) y = (fderiv ℝ (u k) (e.symm y)).comp L_symm :=
      ((hu_cd k).differentiable (by norm_num) (e.symm y)).hasFDerivAt.comp y
        L_symm.hasFDerivAt |>.fderiv
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ (u k) (e.symm y)‖ * ‖L_symm‖
        ≤ M * 1 := mul_le_mul (hu_1 k (e.symm y) (he_mem y hy)) hL_symm_le (norm_nonneg _)
            M.coe_nonneg
      _ = M := mul_one _
  have hiter_eq : ∀ k y, iteratedFDeriv ℝ 2 (g k) y =
      (iteratedFDeriv ℝ 2 (u k) (e.symm y)).compContinuousLinearMap (fun _ ↦ L_symm) := fun k y ↦
    L_symm.iteratedFDeriv_comp_right_of_rightInverse L_fwd (fun z ↦ e.symm_apply_apply z) (u k) y
  have hcomp_le : ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ GridSpace n) ℝ),
      ‖T.compContinuousLinearMap (fun _ ↦ L_symm)‖ ≤ ‖T‖ := fun T ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun m ↦ ?_
    calc ‖T (fun i ↦ L_symm (m i))‖ ≤ ‖T‖ * ∏ i : Fin 2, ‖L_symm (m i)‖ := T.le_opNorm _
      _ = ‖T‖ * ∏ i : Fin 2, ‖m i‖ := by simp [L_symm]
  have hg_2 : ∀ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1),
      ‖iteratedFDeriv ℝ 2 (g k) y‖ ≤ M := fun k y hy ↦ by
    rw [hiter_eq k y]; exact (hcomp_le _).trans (hu_2 k (e.symm y) (he_mem y hy))
  have hg_hol : ∀ k, HolderOnWith M α (iteratedFDeriv ℝ 2 (g k))
      (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1)) := fun k ↦
    HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [dist_eq_norm, hiter_eq k y₁, hiter_eq k y₂]
      have hsub :
          (iteratedFDeriv ℝ 2 (u k) (e.symm y₁)).compContinuousLinearMap (fun _ ↦ L_symm) -
            (iteratedFDeriv ℝ 2 (u k) (e.symm y₂)).compContinuousLinearMap (fun _ ↦ L_symm) =
          (iteratedFDeriv ℝ 2 (u k) (e.symm y₁) -
            iteratedFDeriv ℝ 2 (u k) (e.symm y₂)).compContinuousLinearMap (fun _ ↦ L_symm) := by
        ext m; simp
      rw [hsub]
      refine (hcomp_le _).trans ?_
      have hd_u := (hu_hol k).dist_le (he_mem y₁ hy₁) (he_mem y₂ hy₂)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, e.symm.norm_map] at hd_u
      exact hd_u
  obtain ⟨φ, w, w₁, w₂, hφ, _, hw_cd, hlim0, hlim1, hlim2, hw_deriv⟩ :=
    TauCeti.PDE.exists_c2_subseq_of_uniform_c2alpha_ball hα (by positivity : (0 : ℝ) < (R : ℝ) + 1)
      hg_cd hg_0 hg_1 hg_2 hg_hol
  let v : GridSpace n → ℝ := w ∘ e
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 ((R : ℝ) + 1)) := by
    refine hw_cd.comp L_fwd.contDiff.contDiffOn fun x hx ↦ ?_
    simpa [mem_ball, dist_zero_right, L_fwd] using hx
  refine ⟨φ, v, hφ, hv_cd, ?_, ?_, ?_⟩
  · rw [tendstoUniformlyOn_iff] at hlim0 ⊢
    intro ε hε
    filter_upwards [hlim0 ε hε] with k hk x hx
    have hex : e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1) := by
      simpa [mem_closedBall, dist_zero_right] using hx
    simpa only [v, g, Function.comp_apply, e.symm_apply_apply] using hk (e x) hex
  · rw [tendstoUniformlyOn_iff] at hlim1 ⊢
    intro ε hε
    filter_upwards [hlim1 ε hε] with k hk x hx
    have hx_ball : e x ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1) := by
      simpa [mem_ball, dist_zero_right] using hx
    have hdw : HasFDerivAt w (fderiv ℝ w (e x)) (e x) :=
      ((hw_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hx_ball)).hasFDerivAt
    have hdv : fderiv ℝ v x = (w₁ (e x)).comp L_fwd := by
      rw [(hdw.comp x L_fwd.hasFDerivAt).fderiv, (hw_deriv (e x) hx_ball).1]
    have hdu : fderiv ℝ (u (φ k)) x = (fderiv ℝ (g (φ k)) (e x)).comp L_fwd := by
      have h_eq : u (φ k) = g (φ k) ∘ e := by ext z; simp [g]
      have hg_diff : Differentiable ℝ (g (φ k)) :=
        ((hu_cd (φ k)).comp L_symm.contDiff).differentiable (by norm_num)
      rw [h_eq]; exact fderiv_comp_linearIsometryEquiv e hg_diff x
    rw [dist_eq_norm, hdv, hdu, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    calc ‖w₁ (e x) - fderiv ℝ (g (φ k)) (e x)‖ * ‖L_fwd‖
        ≤ dist (w₁ (e x)) (fderiv ℝ (g (φ k)) (e x)) * 1 := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left hL_fwd_le (norm_nonneg _)
      _ < ε * 1 := by
          rw [mul_one, mul_one]; exact hk (e x) (ball_subset_closedBall hx_ball)
      _ = ε := mul_one ε
  · rw [tendstoUniformlyOn_iff] at hlim2 ⊢
    intro ε hε
    filter_upwards [hlim2 ε hε] with k hk x hx
    have hx_ball : e x ∈ ball (0 : EuclideanSpace ℝ (Fin (d + 1))) ((R : ℝ) + 1) := by
      simpa [mem_ball, dist_zero_right] using hx
    have hw_diff2 : HasFDerivAt (fderiv ℝ w) (w₂ (e x)) (e x) := by
      have hfw : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (e x)) (e x) :=
        (((hw_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx_ball)).hasFDerivAt
      rwa [(hw_deriv (e x) hx_ball).2] at hfw
    have h_lhs : ∀ a b, fderiv ℝ (fderiv ℝ v) x a b = w₂ (e x) (L_fwd a) (L_fwd b) :=
      fderiv_fderiv_comp_linearIsometryEquiv_ball e hw_cd hx (w₂ (e x)) hw_diff2
    have h_rhs : ∀ a b, fderiv ℝ (fderiv ℝ (u (φ k))) x a b =
        fderiv ℝ (fderiv ℝ (g (φ k))) (e x) (L_fwd a) (L_fwd b) := fun a b ↦ by
      have hdu : u (φ k) = g (φ k) ∘ e := by ext z; simp [g]
      have hg_cd2 : ContDiff ℝ 2 (g (φ k)) := (hu_cd (φ k)).comp L_symm.contDiff
      rw [hdu]
      exact fderiv_fderiv_comp_linearIsometryEquiv_global e hg_cd2 x a b
    rw [dist_eq_norm]
    exact (norm_precomp_bilinear_le hL_fwd_le h_lhs h_rhs).trans_lt
      (by simpa [dist_eq_norm] using hk (e x) (ball_subset_closedBall hx_ball))

private lemma tendstoUniformlyOn_shift_nat {X Y : Type*} [PseudoMetricSpace Y]
    {F : ℕ → X → Y} {G : X → Y} {s : Set X} (N : ℕ) :
    TendstoUniformlyOn (fun d ↦ F (N + d)) G atTop s → TendstoUniformlyOn F G atTop s := by
  intro h
  rw [tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨D, hD⟩ := eventually_atTop.mp (h ε hε)
  rw [eventually_atTop]
  refine ⟨N + D, fun k hk x hx ↦ ?_⟩
  have heq : N + (k - N) = k := by omega
  rw [← heq]
  exact hD (k - N) (by omega) x hx

private lemma tendstoUniformlyOn_comp_subseq {X Y : Type*} [PseudoMetricSpace Y]
    {F : ℕ → X → Y} {G : X → Y} {s : Set X} {φ : ℕ → ℕ}
    (hlim : TendstoUniformlyOn F G atTop s) (hφ : Tendsto φ atTop atTop) :
    TendstoUniformlyOn (fun d ↦ F (φ d)) G atTop s := by
  rw [tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  exact hφ.eventually (hlim ε hε)

private noncomputable def diagTower
    (step : ℕ → {f : ℕ → ℕ // StrictMono f} → {σ : ℕ → ℕ // StrictMono σ}) :
    ℕ → {f : ℕ → ℕ // StrictMono f}
  | 0 => ⟨id, strictMono_id⟩
  | R + 1 =>
    let prev := diagTower step R
    let σ := step R prev
    ⟨prev.1 ∘ σ.1, prev.2.comp σ.2⟩

private noncomputable def diagTrans (stepσ : ℕ → ℕ → ℕ) (R : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | d + 1 => diagTrans stepσ R d ∘ stepσ (R + d)

private lemma diagTrans_strictMono {stepσ : ℕ → ℕ → ℕ}
    (hstep : ∀ r, StrictMono (stepσ r)) (R d : ℕ) : StrictMono (diagTrans stepσ R d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih => exact ih.comp (hstep (R + d))

private lemma diagTower_add
    (step : ℕ → {f : ℕ → ℕ // StrictMono f} → {σ : ℕ → ℕ // StrictMono σ})
    (R d : ℕ) :
    (diagTower step (R + d)).1 =
      (diagTower step R).1 ∘ diagTrans (fun r ↦ (step r (diagTower step r)).1) R d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hsucc : R + (d + 1) = (R + d) + 1 := by omega
    rw [hsucc]
    ext k
    change (diagTower step (R + d)).1 ((step (R + d) (diagTower step (R + d))).1 k) =
      (diagTower step R).1 (diagTrans _ R d ((step (R + d) (diagTower step (R + d))).1 k))
    rw [ih]; rfl

/-- Cantor-diagonal global `C²` subsequential compactness on `GridSpace n` (`0 < n`) from
uniform `C^{2,α}` bounds (`α > 0`) on every closed ball `closedBall 0 ((R : ℝ) + 1)`. -/
theorem exists_c2_subseq_global_of_uniform_c2alpha {n : ℕ} (hn : 0 < n)
    {α : ℝ≥0} (hα : 0 < α) {u : ℕ → GridSpace n → ℝ} {M : ℕ → ℝ≥0}
    (hu_cd : ∀ k, ContDiff ℝ 2 (u k))
    (hu_0 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), |u k x| ≤ M R)
    (hu_1 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      ‖fderiv ℝ (u k) x‖ ≤ M R)
    (hu_2 : ∀ R : ℕ, ∀ k, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1),
      ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M R)
    (hu_hol : ∀ R : ℕ, ∀ k, HolderOnWith (M R) α (iteratedFDeriv ℝ 2 (u k))
      (closedBall (0 : GridSpace n) ((R : ℝ) + 1))) :
    ∃ (ψ : ℕ → ℕ) (v : GridSpace n → ℝ),
      StrictMono ψ ∧ ContDiff ℝ 2 v ∧
      (∀ R : ℕ, TendstoUniformlyOn (fun m ↦ u (ψ m)) v atTop (closedBall 0 ((R : ℝ) + 1))) ∧
      (∀ R : ℕ, TendstoUniformlyOn (fun m ↦ fderiv ℝ (u (ψ m))) (fderiv ℝ v) atTop
        (closedBall 0 ((R : ℝ) + 1))) ∧
      (∀ R : ℕ, TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (u (ψ m))))
        (fderiv ℝ (fderiv ℝ v)) atTop (closedBall 0 ((R : ℝ) + 1))) := by
  classical
  have hstep : ∀ (R : ℕ) (p : {f : ℕ → ℕ // StrictMono f}),
      ∃ (σ : ℕ → ℕ) (v : GridSpace n → ℝ),
        StrictMono σ ∧ ContDiffOn ℝ 2 v (ball 0 ((R : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun k ↦ u (p.1 (σ k))) v atTop (closedBall 0 ((R : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (p.1 (σ k)))) (fderiv ℝ v) atTop
          (ball 0 ((R : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (p.1 (σ k)))))
          (fderiv ℝ (fderiv ℝ v)) atTop (ball 0 ((R : ℝ) + 1)) := fun R p ↦
    extract_ball_subseq hn hα R (M R) (fun k ↦ hu_cd (p.1 k)) (fun k ↦ hu_0 R (p.1 k))
      (fun k ↦ hu_1 R (p.1 k)) (fun k ↦ hu_2 R (p.1 k)) (fun k ↦ hu_hol R (p.1 k))
  let stepσ : ℕ → {f : ℕ → ℕ // StrictMono f} → {σ : ℕ → ℕ // StrictMono σ} := fun R p ↦
    ⟨Classical.choose (hstep R p), (Classical.choose_spec (Classical.choose_spec (hstep R p))).1⟩
  let tower := diagTower stepσ
  let vR : ℕ → GridSpace n → ℝ := fun R ↦
    Classical.choose (Classical.choose_spec (hstep R (tower R)))
  have hvR_spec : ∀ R,
      ContDiffOn ℝ 2 (vR R) (ball 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ u ((tower (R + 1)).1 k)) (vR R) atTop
        (closedBall 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u ((tower (R + 1)).1 k))) (fderiv ℝ (vR R)) atTop
        (ball 0 ((R : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u ((tower (R + 1)).1 k))))
        (fderiv ℝ (fderiv ℝ (vR R))) atTop (ball 0 ((R : ℝ) + 1)) := fun R ↦ by
    have hsp := (Classical.choose_spec (Classical.choose_spec (hstep R (tower R)))).2
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
  let ψ : ℕ → ℕ := fun m ↦ (tower m).1 m
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
    rw [show ψ (m + 1) = (tower m).1 ((stepσ m (tower m)).1 (m + 1)) from rfl,
      show ψ m = (tower m).1 m from rfl]
    exact (tower m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) ((stepσ m (tower m)).2.id_le (m + 1)))
  let tailIdx (R d : ℕ) : ℕ :=
    diagTrans (fun r ↦ (stepσ r (tower r)).1) (R + 1) d (R + 1 + d)
  have htail_mono : ∀ R, StrictMono (tailIdx R) := fun R ↦
    strictMono_nat_of_lt_succ fun d ↦ by
      dsimp [tailIdx]
      refine diagTrans_strictMono (fun r ↦ (stepσ r (tower r)).2) (R + 1) d ?_
      have hid := (stepσ (R + 1 + d) (tower (R + 1 + d))).2.id_le (R + 1 + (d + 1))
      exact lt_of_lt_of_le (Nat.lt_succ_self _) hid
  have hψ_shift : ∀ R d, ψ (R + 1 + d) = (tower (R + 1)).1 (tailIdx R d) := fun R d ↦ by
    rw [show ψ (R + 1 + d) = (tower (R + 1 + d)).1 (R + 1 + d) from rfl,
      diagTower_add stepσ (R + 1) d]
    rfl
  let v : GridSpace n → ℝ := fun x ↦ limUnder atTop fun m ↦ u (ψ m) x
  have htail_lim0 : ∀ R : ℕ,
      TendstoUniformlyOn (fun m ↦ u (ψ m)) (vR R) atTop (closedBall 0 ((R : ℝ) + 1)) := by
    intro R
    refine tendstoUniformlyOn_shift_nat (R + 1) ?_
    have hcomp := tendstoUniformlyOn_comp_subseq (hvR_spec R).2.1 (htail_mono R).tendsto_atTop
    exact hcomp.congr (Eventually.of_forall fun d x _ ↦ by rw [← hψ_shift R d])
  have hv_eq : ∀ R : ℕ, ∀ x ∈ closedBall (0 : GridSpace n) ((R : ℝ) + 1), v x = vR R x :=
    fun R x hx ↦ ((htail_lim0 R).tendsto_at hx).limUnder_eq
  have hv_cd : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    have hx_ball : x ∈ ball (0 : GridSpace n) ((R : ℝ) + 1) := by
      simp only [mem_ball, dist_zero_right]; linarith
    have heq_ball : EqOn v (vR R) (ball 0 ((R : ℝ) + 1)) := fun y hy ↦
      hv_eq R y (ball_subset_closedBall hy)
    exact ((hvR_spec R).1.congr heq_ball).contDiffAt (isOpen_ball.mem_nhds hx_ball)
  have htail_lim1 : ∀ R : ℕ, TendstoUniformlyOn (fun m ↦ fderiv ℝ (u (ψ m))) (fderiv ℝ v) atTop
      (closedBall 0 ((R : ℝ) + 1)) := by
    intro R
    have hsub : closedBall (0 : GridSpace n) ((R : ℝ) + 1) ⊆ ball 0 (((R + 1 : ℕ) : ℝ) + 1) :=
      closedBall_subset_ball (by push_cast; linarith)
    refine tendstoUniformlyOn_shift_nat (R + 2) ?_
    have h1 := (tendstoUniformlyOn_comp_subseq (hvR_spec (R + 1)).2.2.1
      (htail_mono (R + 1)).tendsto_atTop).mono hsub
    have h_eq : EqOn (fderiv ℝ (vR (R + 1))) (fderiv ℝ v) (closedBall 0 ((R : ℝ) + 1)) :=
      fun x hx ↦ by
        have hx_open : ball (0 : GridSpace n) (((R + 1 : ℕ) : ℝ) + 1) ∈ 𝓝 x :=
          isOpen_ball.mem_nhds (hsub hx)
        have hev : vR (R + 1) =ᶠ[𝓝 x] v := by
          filter_upwards [hx_open] with y hy
          exact (hv_eq (R + 1) y (ball_subset_closedBall hy)).symm
        exact hev.fderiv_eq
    refine (h1.congr_right fun x hx ↦ h_eq hx).congr (Eventually.of_forall fun d x _ ↦ ?_)
    rw [show R + 2 + d = (R + 1) + 1 + d by omega, hψ_shift (R + 1) d]
  have htail_lim2 : ∀ R : ℕ, TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (u (ψ m))))
      (fderiv ℝ (fderiv ℝ v)) atTop (closedBall 0 ((R : ℝ) + 1)) := by
    intro R
    have hsub : closedBall (0 : GridSpace n) ((R : ℝ) + 1) ⊆ ball 0 (((R + 1 : ℕ) : ℝ) + 1) :=
      closedBall_subset_ball (by push_cast; linarith)
    refine tendstoUniformlyOn_shift_nat (R + 2) ?_
    have h2 := (tendstoUniformlyOn_comp_subseq (hvR_spec (R + 1)).2.2.2
      (htail_mono (R + 1)).tendsto_atTop).mono hsub
    have h_eq : EqOn (fderiv ℝ (fderiv ℝ (vR (R + 1)))) (fderiv ℝ (fderiv ℝ v))
        (closedBall 0 ((R : ℝ) + 1)) := fun x hx ↦ by
      have hx_open : ball (0 : GridSpace n) (((R + 1 : ℕ) : ℝ) + 1) ∈ 𝓝 x :=
        isOpen_ball.mem_nhds (hsub hx)
      have hev : fderiv ℝ (vR (R + 1)) =ᶠ[𝓝 x] fderiv ℝ v := by
        filter_upwards [hx_open] with y hy
        have hev_v : vR (R + 1) =ᶠ[𝓝 y] v := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          exact (hv_eq (R + 1) z (ball_subset_closedBall hz)).symm
        exact hev_v.fderiv_eq
      exact hev.fderiv_eq
    refine (h2.congr_right fun x hx ↦ h_eq hx).congr (Eventually.of_forall fun d x _ ↦ ?_)
    rw [show R + 2 + d = (R + 1) + 1 + d by omega, hψ_shift (R + 1) d]
  refine ⟨ψ, v, hψ_mono, hv_cd, fun R ↦ ?_, htail_lim1, htail_lim2⟩
  exact (htail_lim0 R).congr_right fun x hx ↦ (hv_eq R x hx).symm

end GlobalC2Compactness

end Papers.arxiv_2409_09810
