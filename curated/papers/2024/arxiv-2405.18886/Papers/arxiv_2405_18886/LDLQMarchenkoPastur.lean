module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Naomi Sagan, Varun
   Srivastava, Andrea J. Goldsmith, Mert Pilanci, "Compressing Large Language Models using Low
   Rank and Low Precision Decomposition", arXiv:2405.18886 (v1),
   https://arxiv.org/abs/2405.18886. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Papers.arxiv_2405_18886.Quantizer
public import Papers.arxiv_2405_18886.SpectralBounds
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Affine

/-!
# LDLQ Column-Wise Feedback Quantization and Marchenko–Pastur Tail Analysis

Formalizes the column-recursive LDLQ quantizer with strictly upper-triangular feedback, its error
identities, Fubini-adapted unbiasedness and orthogonality, the QuIP Frobenius expectation bound,
the `η D ηᵀ` sorted-eigenvalue comparison, and the variance-scaled Marchenko–Pastur inverse-CDF
and trailing-eigenvalue integral bounds for `arXiv:2405.18886v1`.

## Source correspondence

* `main.tex` (`arXiv:2405.18886v1`):
  `\label{eq:LDLQ-update}` (lines 399--411), `\label{eq:quip_upper_bound}` (lines 594--597),
  `\label{eq:ldlq-error-in-terms-of-quantizer-error}` (lines 1722--1747),
  `\label{eq:upper_bound_eigenvalue_eta_D_eta.T}` (lines 1755--1760),
  `\label{eq:MP_upper_bound_trailing_singular_values}` and
  `\label{eq:inverse_cdf_MP_upper_bound}` (lines 1766--1792).

## Formalization Notes

* In `\label{eq:MP_upper_bound_trailing_singular_values}` (`arXiv:2405.18886v1`,
  `main.tex:1774-1776`), the trailing-eigenvalue bound
  `(Δ² / π) * (1 - k / n) * (n - k / 2)` holds at unit aspect ratio `γ = 1` (`n = d`,
  `mpTrailingTail_le_unit_aspect`), while for general aspect ratios `γ = n / d > 0` the universal
  bound `(Δ² / π) * (n - k / 2)` holds (`mpTrailingTail_le_universal`). For small aspect ratios
  `γ = 1 / 100`, the literal `(1 - k / n)`-factored right-hand side is exceeded by the exact
  Marchenko–Pastur trailing integral (`mpTrailingTail_gt_paper_bound_small_aspect`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_18886

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

/-! ### 1. Column-Recursive LDLQ Quantization and Algebraic Error Identities -/

private def ldlqCol {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) : (k : ℕ) → Fin n → ℝ
  | k => fun i ↦
      if hk : k < d then
        let fb : ℝ := ∑ j : Fin k,
          (W i ⟨j.1, j.2.trans hk⟩ - ldlqCol R B W M U j.1 i) * M ⟨j.1, j.2.trans hk⟩ ⟨k, hk⟩
        ditheredScalarQuantize R B (W i ⟨k, hk⟩ + fb) (U i ⟨k, hk⟩)
      else 0

private lemma ldlqCol_eq_of_lt {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : k < d)
    (i : Fin n) :
    ldlqCol R B W M U k i = ditheredScalarQuantize R B
      (W i ⟨k, hk⟩ + ∑ j : Fin k,
        (W i ⟨j.1, j.2.trans hk⟩ - ldlqCol R B W M U j.1 i) * M ⟨j.1, j.2.trans hk⟩ ⟨k, hk⟩)
      (U i ⟨k, hk⟩) := by
  rw [ldlqCol]; simp [hk]

/-- Column-recursive LDLQ quantization `Q = LDLQ(W, M, U)` with strictly upper-triangular feedback
matrix `M`, dynamic range `R`, bit-budget `B`, and dither matrix `U`. -/
def ldlqQuantize {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i k ↦ ldlqCol R B W M U k.1 i

/-- Feedback-adjusted input matrix `W + (W - Q) * M` fed to the scalar quantizer in LDLQ. -/
def ldlqInput {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  W + (W - ldlqQuantize R B W M U) * M

theorem ldlqInput_def {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqInput R B W M U = W + (W - ldlqQuantize R B W M U) * M := by rfl

/-- Quantizer error matrix `η = Q - (W + (W - Q) * M)` produced by the scalar quantizer in LDLQ. -/
def ldlqError {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  ldlqQuantize R B W M U - ldlqInput R B W M U

theorem ldlqError_def {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqError R B W M U = ldlqQuantize R B W M U - ldlqInput R B W M U := by rfl

/-- Column-`k` feedback input depends only on strictly earlier columns `j < k` when `M` is strictly
upper triangular. -/
theorem ldlqInput_apply {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (k : Fin d) :
    ldlqInput R B W M U i k = W i k + ∑ j : Fin k.1,
      (W i ⟨j.1, j.2.trans k.2⟩ - ldlqQuantize R B W M U i ⟨j.1, j.2.trans k.2⟩) *
        M ⟨j.1, j.2.trans k.2⟩ k := by
  rw [ldlqInput_def, Matrix.add_apply, Matrix.mul_apply]; congr 1
  have hzero : ∀ j : Fin d, ¬ j.1 < k.1 →
      (W - ldlqQuantize R B W M U) i j * M j k = 0 := fun j hj ↦ by
    rw [hM (show ¬ j < k from hj), mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < k.1),
    Finset.sum_eq_zero (fun j hj ↦ hzero j (Finset.mem_filter.mp hj).2), add_zero]
  symm
  refine Finset.sum_bij (fun (j : Fin k.1) _ ↦ (⟨j.1, j.2.trans k.2⟩ : Fin d))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ by simp [Matrix.sub_apply])

/-- Column-recursive update identity `Q_{ik} = Q_{R,B}(W_{ik} + ∑_{j<k} (W_{ij} - Q_{ij}) M_{jk})`
for strictly upper-triangular `M`. -/
theorem ldlqQuantize_apply {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (k : Fin d) :
    ldlqQuantize R B W M U i k =
      ditheredScalarQuantize R B (ldlqInput R B W M U i k) (U i k) := by
  rw [ldlqInput_apply R B W hM U i k]
  change ldlqCol R B W M U k.1 i = _
  rw [ldlqCol_eq_of_lt R B W M U k.2 i]; rfl

/-- Exact LDLQ fixed-point identity `Q = ditheredMatrixQuantize R B (W + (W - Q) * M) U` for
strictly upper-triangular `M`. -/
theorem ldlqQuantize_eq_fixed_point {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqQuantize R B W M U = ditheredMatrixQuantize R B (ldlqInput R B W M U) U := by
  ext i k; rw [ldlqQuantize_apply R B W hM U i k, ditheredMatrixQuantize_apply]

/-- Every entry of `ldlqQuantize R B W M U` belongs to `quantizerCodebook R B` when `0 ≤ R`,
`1 ≤ B`, and `M` is strictly upper triangular. -/
theorem ldlqQuantize_mem_codebook {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (U : Matrix (Fin n) (Fin d) ℝ) :
    IsMatrixInCodebook (quantizerCodebook R B) (ldlqQuantize R B W M U) := by
  rw [ldlqQuantize_eq_fixed_point R B W hM U]; exact ditheredMatrixQuantize_mem_codebook hR hB _ U

/-- The LDLQ error matrix equals `ditheredMatrixError R B (ldlqInput R B W M U) U`. -/
theorem ldlqError_eq_ditheredMatrixError {n d : ℕ} (R : ℝ) (B : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqError R B W M U = ditheredMatrixError R B (ldlqInput R B W M U) U := by
  rw [ldlqError_def, ditheredMatrixError_def, ldlqQuantize_eq_fixed_point R B W hM U]

/-- Linear error identity `(Q - W) * (M + I) = η`. -/
theorem ldlqQuantize_sub_mul_add_one {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) :
    (ldlqQuantize R B W M U - W) * (M + 1) = ldlqError R B W M U := by
  rw [ldlqError_def, ldlqInput_def, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  abel

/-- Exact LDLQ error inversion identity `Q - W = η * (M + I)⁻¹` for strictly upper-triangular
`M`. -/
theorem ldlqQuantize_sub_eq_error_mul_inv {n d : ℕ} (R : ℝ) (B : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (U : Matrix (Fin n) (Fin d) ℝ) :
    ldlqQuantize R B W M U - W = ldlqError R B W M U * (M + 1)⁻¹ := by
  rw [← ldlqQuantize_sub_mul_add_one R B W M U, Matrix.mul_assoc,
    mul_inv_add_one_of_isStrictlyUpperTriangular hM, Matrix.mul_one]

/-- Sufficient dynamic-range condition guaranteeing that `ldlqInput R B W M U` is unsaturated for
every dither realization `U`: if `‖W‖_∞ + (‖W‖_∞ + R) * ∑_j |M_{jk}| ≤ R` for every column `k`,
then `|ldlqInput_{ik}| ≤ R` everywhere. -/
theorem isMatrixUnsaturated_ldlqInput_of_entryMaxNorm_le {n d : ℕ} {R : ℝ} (hR : 0 ≤ R) (B : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hR_suff : ∀ k : Fin d, W.entryMaxNorm + (W.entryMaxNorm + R) * ∑ j : Fin d, |M j k| ≤ R)
    (U : Matrix (Fin n) (Fin d) ℝ) :
    IsMatrixUnsaturated R (ldlqInput R B W M U) := by
  rw [isMatrixUnsaturated_iff]; intro i k; rw [ldlqInput_apply R B W hM U i k]
  have hQ_le : ∀ j : Fin d, |ldlqQuantize R B W M U i j| ≤ R := fun j ↦ by
    rw [ldlqQuantize_apply R B W hM U i j]
    simpa [max_eq_left hR] using
      abs_ditheredScalarQuantize_le_max R B (ldlqInput R B W M U i j) (U i j)
  have hW_le : ∀ j : Fin d, |W i j| ≤ W.entryMaxNorm := fun j ↦ W.abs_entry_le_entryMaxNorm i j
  have hfb : |∑ j : Fin k.1,
      (W i ⟨j.1, j.2.trans k.2⟩ - ldlqQuantize R B W M U i ⟨j.1, j.2.trans k.2⟩) *
        M ⟨j.1, j.2.trans k.2⟩ k| ≤ (W.entryMaxNorm + R) * ∑ j : Fin d, |M j k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin k.1,
          |(W i ⟨j.1, j.2.trans k.2⟩ - ldlqQuantize R B W M U i ⟨j.1, j.2.trans k.2⟩) *
            M ⟨j.1, j.2.trans k.2⟩ k|
        ≤ ∑ j : Fin k.1, (W.entryMaxNorm + R) * |M ⟨j.1, j.2.trans k.2⟩ k| :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (add_le_add (hW_le _) (hQ_le _))) (abs_nonneg _)
      _ = (W.entryMaxNorm + R) * ∑ j : Fin k.1, |M ⟨j.1, j.2.trans k.2⟩ k| := by
          rw [Finset.mul_sum]
      _ ≤ (W.entryMaxNorm + R) * ∑ j : Fin d, |M j k| := by
          refine mul_le_mul_of_nonneg_left ?_ (add_nonneg W.entryMaxNorm_nonneg hR)
          rw [← Finset.sum_image (f := fun j : Fin d ↦ |M j k|)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  exact ((abs_add_le _ _).trans (add_le_add (hW_le k) hfb)).trans (hR_suff k)

/-! ### 2. Measurability, Adaptedness, and Fubini Moments of LDLQ Errors -/

private lemma measurable_ldlqCol {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (k : ℕ) (i : Fin n),
      Measurable fun U : Matrix (Fin n) (Fin d) ℝ ↦ ldlqCol R B W M U k i := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i; by_cases hk : k < d
    · simp_rw [ldlqCol_eq_of_lt R B W M _ hk i]
      have hfb : Measurable fun U : Matrix (Fin n) (Fin d) ℝ ↦
          ∑ j : Fin k, (W i ⟨j.1, j.2.trans hk⟩ - ldlqCol R B W M U j.1 i) *
            M ⟨j.1, j.2.trans hk⟩ ⟨k, hk⟩ :=
        Finset.measurable_sum _ fun j _ ↦
          (measurable_const.sub (ih j.1 j.2 i)).mul measurable_const
      exact (measurable_uncurry_ditheredScalarQuantize R B).comp
        ((measurable_const.add hfb).prodMk Matrix.measurable_apply)
    · simp_rw [show ∀ U : Matrix (Fin n) (Fin d) ℝ, ldlqCol R B W M U k i = 0 from
        fun U ↦ by rw [ldlqCol]; simp [hk]]
      exact measurable_const

/-- Measurability of `U ↦ ldlqQuantize R B W M U`. -/
@[fun_prop]
theorem measurable_ldlqQuantize {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Measurable (ldlqQuantize R B W M) :=
  Matrix.measurable_iff.mpr fun i k ↦ measurable_ldlqCol R B W M k.1 i

/-- Measurability of `U ↦ ldlqInput R B W M U`. -/
@[fun_prop]
theorem measurable_ldlqInput {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Measurable (ldlqInput R B W M) := by
  refine Matrix.measurable_iff.mpr fun i k ↦ ?_
  rw [show (fun U ↦ ldlqInput R B W M U i k) =
      fun U ↦ W i k + ∑ j : Fin d, (W i j - ldlqQuantize R B W M U i j) * M j k by
    ext U; simp [ldlqInput_def, Matrix.mul_apply]]
  exact measurable_const.add <| Finset.measurable_sum _ fun _ _ ↦
    (measurable_const.sub (Matrix.measurable_apply.comp
      (measurable_ldlqQuantize R B W M))).mul measurable_const

/-- Measurability of `U ↦ ldlqError R B W M U`. -/
@[fun_prop]
theorem measurable_ldlqError {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Measurable (ldlqError R B W M) :=
  Matrix.measurable_iff.mpr fun _ _ ↦
    (Matrix.measurable_apply.comp (measurable_ldlqQuantize R B W M)).sub
      (Matrix.measurable_apply.comp (measurable_ldlqInput R B W M))

private lemma ldlqCol_congr_of_le {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) {U₁ U₂ : Matrix (Fin n) (Fin d) ℝ} {k : ℕ}
    (hU : ∀ (i : Fin n) (j : Fin d), j.1 ≤ k → U₁ i j = U₂ i j) :
    ∀ (m : ℕ), m ≤ k → ∀ i : Fin n, ldlqCol R B W M U₁ m i = ldlqCol R B W M U₂ m i := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk i; by_cases hm : m < d
    · rw [ldlqCol_eq_of_lt R B W M U₁ hm i, ldlqCol_eq_of_lt R B W M U₂ hm i, hU i ⟨m, hm⟩ hmk]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j.1 j.2 (j.2.le.trans hmk) i]
    · rw [ldlqCol, ldlqCol]; simp [hm]

private lemma ldlqInput_congr_update {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) (i₀ i : Fin n) (k₀ k : Fin d) (hk : k ≤ k₀) (u : ℝ) :
    ldlqInput R B W M (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else U a b) i k =
      ldlqInput R B W M U i k := by
  rw [ldlqInput_apply R B W hM _ i k, ldlqInput_apply R B W hM U i k]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < k₀.1 := lt_of_lt_of_le j.2 (Fin.le_iff_val_le_val.mp hk)
  have hcol : ldlqCol R B W M (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else U a b) j.1 i =
      ldlqCol R B W M U j.1 i :=
    ldlqCol_congr_of_le R B W M (k := j.1)
      (fun a b hbj ↦ by
        have hne : b ≠ k₀ := fun h ↦ by subst h; omega
        simp [hne]) j.1 le_rfl i
  exact congrArg (fun t ↦ (W i ⟨j.1, j.2.trans k.2⟩ - t) * M ⟨j.1, j.2.trans k.2⟩ k) hcol

private lemma ldlqError_congr_update_ne {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) {i₁ i₂ : Fin n} {k₁ k₂ : Fin d}
    (hle : k₁ ≤ k₂) (hne : (i₁, k₁) ≠ (i₂, k₂)) (u : ℝ) :
    ldlqError R B W M (Matrix.of fun a b ↦ if (a, b) = (i₂, k₂) then u else U a b) i₁ k₁ =
      ldlqError R B W M U i₁ k₁ := by
  rw [ldlqError_eq_ditheredMatrixError R B W hM, ldlqError_eq_ditheredMatrixError R B W hM,
    ditheredMatrixError_apply, ditheredMatrixError_apply,
    ldlqInput_congr_update R B W hM U i₂ i₁ k₂ k₁ hle u, Matrix.of_apply, ite_eq_right hne]

private lemma ldlqError_update_self {n d : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular)
    (U : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (k : Fin d) (u : ℝ) :
    ldlqError R B W M (Matrix.of fun a b ↦ if (a, b) = (i, k) then u else U a b) i k =
      ditheredScalarError R B (ldlqInput R B W M U i k) u := by
  rw [ldlqError_eq_ditheredMatrixError R B W hM, ditheredMatrixError_apply,
    ldlqInput_congr_update R B W hM U i i k k le_rfl u, Matrix.of_apply, ite_eq_left rfl]

private lemma integral_uniformMatrixMeasure_resample {n d : ℕ} (i₀ : Fin n) (k₀ : Fin d)
    {g : Matrix (Fin n) (Fin d) ℝ → ℝ}
    (hg : Integrable g (uniformMatrixMeasure (Fin n) (Fin d))) :
    ∫ U, g U ∂uniformMatrixMeasure (Fin n) (Fin d) =
      ∫ U, (∫ u, g (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else U a b)
        ∂(TauCeti.Probability.uniformMeasure 0 1)) ∂uniformMatrixMeasure (Fin n) (Fin d) := by
  let μ01 : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μpi : Measure (Fin n × Fin d → ℝ) := Measure.pi fun _ : Fin n × Fin d ↦ μ01
  let matOf : (Fin n × Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ := fun f ↦ Matrix.of fun a b ↦ f (a, b)
  let unMat : Matrix (Fin n) (Fin d) ℝ → (Fin n × Fin d → ℝ) := fun U p ↦ U p.1 p.2
  have hmatOf : Measurable matOf := Matrix.measurable_iff.mpr fun _ _ ↦ measurable_pi_apply _
  have hunMat : Measurable unMat := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hmp_mat : MeasurePreserving matOf μpi (uniformMatrixMeasure (Fin n) (Fin d)) :=
    ⟨hmatOf, (uniformMatrixMeasure_def (Fin n) (Fin d)).symm⟩
  have hmp_comp : MeasurePreserving
      (fun p : (Fin n × Fin d → ℝ) × ℝ ↦ matOf (Function.update p.1 (i₀, k₀) p.2))
      (μpi.prod μ01) (uniformMatrixMeasure (Fin n) (Fin d)) :=
    hmp_mat.comp (TauCeti.measurePreserving_update_prod_pi _ (i₀, k₀))
  have hg_prod : Integrable (fun p : (Fin n × Fin d → ℝ) × ℝ ↦
      g (matOf (Function.update p.1 (i₀, k₀) p.2))) (μpi.prod μ01) :=
    hmp_comp.integrable_comp_of_integrable hg
  have h1 : ∫ U, g U ∂uniformMatrixMeasure (Fin n) (Fin d) =
      ∫ p, g (matOf (Function.update p.1 (i₀, k₀) p.2)) ∂(μpi.prod μ01) := by
    rw [← hmp_comp.map_eq, integral_map hmp_comp.measurable.aemeasurable
      (hmp_comp.map_eq.symm ▸ hg.aestronglyMeasurable)]
  rw [h1, integral_prod _ hg_prod]
  have heq : ∀ f : Fin n × Fin d → ℝ,
      ∫ u, g (matOf (Function.update f (i₀, k₀) u)) ∂μ01 =
        ∫ u, g (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else matOf f a b)
          ∂μ01 := fun f ↦ by
    congr 1; ext u; congr 1; ext a b
    by_cases h : (a, b) = (i₀, k₀)
    · rw [Matrix.of_apply, ite_eq_left h]; simp [matOf, Function.update, h]
    · rw [Matrix.of_apply, ite_eq_right h]; simp [matOf, Function.update_of_ne h]
  simp_rw [heq]
  have hmp_inv : MeasurePreserving unMat (uniformMatrixMeasure (Fin n) (Fin d)) μpi :=
    ⟨hunMat, by rw [uniformMatrixMeasure_def, Measure.map_map hunMat hmatOf]; exact Measure.map_id⟩
  have hmeas_inner : AEStronglyMeasurable (fun U : Matrix (Fin n) (Fin d) ℝ ↦
      ∫ u, g (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else U a b) ∂μ01)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
    have hcomp : (fun U : Matrix (Fin n) (Fin d) ℝ ↦
        ∫ u, g (Matrix.of fun a b ↦ if (a, b) = (i₀, k₀) then u else U a b) ∂μ01) =
        (fun f ↦ ∫ u, g (matOf (Function.update f (i₀, k₀) u)) ∂μ01) ∘ unMat := by
      ext U; exact (heq (unMat U)).symm
    rw [hcomp]
    exact hg_prod.aestronglyMeasurable.integral_prod_right'.comp_measurePreserving hmp_inv
  rw [← hmp_mat.map_eq, integral_map hmatOf.aemeasurable (hmp_mat.map_eq.symm ▸ hmeas_inner)]

private lemma abs_ldlqError_le_of_unsaturated {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {W : Matrix (Fin n) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) {U : Matrix (Fin n) (Fin d) ℝ}
    (hunsat : IsMatrixUnsaturated R (ldlqInput R B W M U)) (i : Fin n) (k : Fin d) :
    |ldlqError R B W M U i k| ≤ quantizerResolution R B := by
  rw [ldlqError_eq_ditheredMatrixError R B W hM U]
  exact abs_ditheredMatrixError_le hR hB hunsat U i k

private lemma integrable_ldlqError {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {W : Matrix (Fin n) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) (i : Fin n) (k : Fin d) :
    Integrable (fun U ↦ ldlqError R B W M U i k) (uniformMatrixMeasure (Fin n) (Fin d)) :=
  Integrable.of_bound
    (Matrix.measurable_apply.comp (measurable_ldlqError R B W M)).aestronglyMeasurable
    (quantizerResolution R B) (.of_forall fun U ↦ by
      simpa only [Real.norm_eq_abs] using abs_ldlqError_le_of_unsaturated hR hB hM (hunsat U) i k)

private lemma integrable_ldlqError_mul {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    {W : Matrix (Fin n) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) (i₁ i₂ : Fin n) (k₁ k₂ : Fin d) :
    Integrable (fun U ↦ ldlqError R B W M U i₁ k₁ * ldlqError R B W M U i₂ k₂)
      (uniformMatrixMeasure (Fin n) (Fin d)) :=
  Integrable.of_bound
    ((Matrix.measurable_apply.comp (measurable_ldlqError R B W M)).mul
      (Matrix.measurable_apply.comp (measurable_ldlqError R B W M))).aestronglyMeasurable
    (quantizerResolution R B ^ 2) (.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (abs_ldlqError_le_of_unsaturated hR hB hM (hunsat U) i₁ k₁)
        (abs_ldlqError_le_of_unsaturated hR hB hM (hunsat U) i₂ k₂)
        (abs_nonneg _) (quantizerResolution_nonneg hR hB))

/-- Entrywise unbiasedness `𝔼[η_{ik}] = 0` for unsaturated LDLQ quantization via column-adapted
Fubini conditioning on the fresh dither `U_{ik}`. -/
theorem integral_ldlqError_eq_zero {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) (i : Fin n) (k : Fin d) :
    ∫ U, ldlqError R B W M U i k ∂uniformMatrixMeasure (Fin n) (Fin d) = 0 := by
  rw [integral_uniformMatrixMeasure_resample i k (integrable_ldlqError hR hB hM hunsat i k)]
  have hinner : ∀ U : Matrix (Fin n) (Fin d) ℝ, ∫ u, ldlqError R B W M
      (Matrix.of fun a b ↦ if (a, b) = (i, k) then u else U a b) i k
      ∂(TauCeti.Probability.uniformMeasure 0 1) = 0 := by
    intro U; simp_rw [ldlqError_update_self R B W hM U i k]
    exact integral_ditheredScalarError_eq_zero hR hB (isMatrixUnsaturated_iff.mp (hunsat U) i k)
  simp_rw [hinner]; exact integral_zero _ _

/-- Entrywise second-moment bound `𝔼[η_{ik}²] ≤ R² / (2^B - 1)²` for unsaturated LDLQ
quantization. -/
theorem integral_ldlqError_sq_le {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) (i : Fin n) (k : Fin d) :
    ∫ U, ldlqError R B W M U i k ^ 2 ∂uniformMatrixMeasure (Fin n) (Fin d) ≤
      R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2 := by
  have hint : Integrable (fun U ↦ ldlqError R B W M U i k ^ 2)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
    simpa only [← sq] using integrable_ldlqError_mul hR hB hM hunsat i i k k
  rw [← quantizerResolution_sq_div_four, integral_uniformMatrixMeasure_resample i k hint]
  simp_rw [ldlqError_update_self R B W hM _ i k]
  calc ∫ U, (∫ u, ditheredScalarError R B (ldlqInput R B W M U i k) u ^ 2
          ∂(TauCeti.Probability.uniformMeasure 0 1)) ∂uniformMatrixMeasure (Fin n) (Fin d)
      ≤ ∫ _U, (quantizerResolution R B ^ 2 / 4) ∂uniformMatrixMeasure (Fin n) (Fin d) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (integrable_const _) (.of_forall fun U ↦
            integral_ditheredScalarError_sq_le hR hB (isMatrixUnsaturated_iff.mp (hunsat U) i k))
    _ = quantizerResolution R B ^ 2 / 4 := by simp

/-- Pairwise entrywise orthogonality `𝔼[η_{i₁ k₁} η_{i₂ k₂}] = 0` for distinct coordinates
`(i₁, k₁) ≠ (i₂, k₂)` under unsaturated LDLQ quantization. -/
theorem integral_ldlqError_mul_eq_zero {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R) (hB : 1 ≤ B)
    (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U))
    {i₁ i₂ : Fin n} {k₁ k₂ : Fin d} (hne : (i₁, k₁) ≠ (i₂, k₂)) :
    ∫ U, ldlqError R B W M U i₁ k₁ * ldlqError R B W M U i₂ k₂
      ∂uniformMatrixMeasure (Fin n) (Fin d) = 0 := by
  have hstep : ∀ {a₁ a₂ : Fin n} {b₁ b₂ : Fin d}, b₁ ≤ b₂ → (a₁, b₁) ≠ (a₂, b₂) →
      ∫ U, ldlqError R B W M U a₁ b₁ * ldlqError R B W M U a₂ b₂
        ∂uniformMatrixMeasure (Fin n) (Fin d) = 0 := fun {a₁ a₂ b₁ b₂} hle hne' ↦ by
    rw [integral_uniformMatrixMeasure_resample a₂ b₂
      (integrable_ldlqError_mul hR hB hM hunsat a₁ a₂ b₁ b₂)]
    have hinner : ∀ U : Matrix (Fin n) (Fin d) ℝ, ∫ u,
        ldlqError R B W M (Matrix.of fun a b ↦ if (a, b) = (a₂, b₂) then u else U a b) a₁ b₁ *
        ldlqError R B W M (Matrix.of fun a b ↦ if (a, b) = (a₂, b₂) then u else U a b) a₂ b₂
        ∂(TauCeti.Probability.uniformMeasure 0 1) = 0 := fun U ↦ by
      simp_rw [ldlqError_congr_update_ne R B W hM U hle hne',
        ldlqError_update_self R B W hM U a₂ b₂]
      rw [integral_const_mul,
        integral_ditheredScalarError_eq_zero hR hB (isMatrixUnsaturated_iff.mp (hunsat U) a₂ b₂),
        mul_zero]
    simp_rw [hinner]; exact integral_zero _ _
  rcases le_total k₁ k₂ with hle | hle
  · exact hstep hle hne
  · simp_rw [mul_comm (ldlqError R B W M _ i₁ k₁)]; exact hstep hle hne.symm

/-! ### 3. Gram & Singular-Value Identities, QuIP Bound, and `η D ηᵀ` Eigenvalue Comparison -/

/-- Exact LDLQ error Gram identity: when `Xᵀ X = (M + I) D (M + I)ᵀ` with `M` strictly upper
triangular, `((Q - W) Xᵀ) ((Q - W) Xᵀ)ᵀ = η D ηᵀ`. -/
theorem ldlq_error_gram_eq {n d m : ℕ} (R : ℝ) (B : ℕ) (W : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (U : Matrix (Fin n) (Fin d) ℝ) :
    ((ldlqQuantize R B W M U - W) * Xᵀ) * ((ldlqQuantize R B W M U - W) * Xᵀ)ᵀ =
      ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ := by
  have hQ := ldlqQuantize_sub_eq_error_mul_inv R B W hM U
  have hinv_t : (M + 1)ᵀ * ((M + 1)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, inv_add_one_mul_of_isStrictlyUpperTriangular hM,
      Matrix.transpose_one]
  calc ((ldlqQuantize R B W M U - W) * Xᵀ) * ((ldlqQuantize R B W M U - W) * Xᵀ)ᵀ
      = (ldlqQuantize R B W M U - W) * (Xᵀ * X) * (ldlqQuantize R B W M U - W)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ldlqError R B W M U * ((M + 1)⁻¹ * (M + 1)) * Matrix.diagonal D *
          ((M + 1)ᵀ * ((M + 1)⁻¹)ᵀ) * (ldlqError R B W M U)ᵀ := by
          rw [hLDL, hQ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ := by
          rw [inv_add_one_mul_of_isStrictlyUpperTriangular hM, hinv_t, Matrix.mul_one,
            Matrix.mul_one]

/-- Positive semidefiniteness of `η D ηᵀ` for any nonnegative diagonal `D`. -/
theorem posSemidef_eta_diagonal_mul_transpose {n d : ℕ} (η : Matrix (Fin n) (Fin d) ℝ)
    {D : Fin d → ℝ} (hD : ∀ j, 0 ≤ D j) : (η * Matrix.diagonal D * ηᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal hD).mul_mul_conjTranspose_same η

/-- Squared singular values of `(Q - W) Xᵀ` coincide with the sorted eigenvalues of `η D ηᵀ` for
every index `i < n`. -/
theorem sq_singularValues_ldlq_mul_transpose_eq_eigenvalues₀ {n d m : ℕ} (R : ℝ) (B : ℕ)
    (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular) {D : Fin d → ℝ}
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (U : Matrix (Fin n) (Fin d) ℝ)
    (hHerm : (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).IsHermitian)
    (i : Fin n) :
    (((ldlqQuantize R B W M U - W) * Xᵀ).toEuclideanLin).singularValues i.1 ^ 2 =
      hHerm.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩ := by
  let A : Matrix (Fin n) (Fin m) ℝ := (ldlqQuantize R B W M U - W) * Xᵀ
  have hgram : A * Aᵀ = ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ :=
    ldlq_error_gram_eq R B W X hM D hLDL U
  have hfn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hhi : i.1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact i.2
  rw [LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint A.toEuclideanLin hfn hhi]
  have hcomp : A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin =
      (A * Aᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (hcomp.trans (congrArg _ hgram))
    A.toEuclideanLin.isSymmetric_self_comp_adjoint hsym hfn) ⟨i.1, hhi⟩

private lemma trace_eta_diagonal_mul_transpose_eq {n d : ℕ} (η : Matrix (Fin n) (Fin d) ℝ)
    (D : Fin d → ℝ) :
    (η * Matrix.diagonal D * ηᵀ).trace = ∑ i : Fin n, ∑ j : Fin d, D j * η i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_eigenvalues₀_eq_trace_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ ↦ (hA.eigenvalues_apply_equivOfCardEq i).symm

private lemma measurable_eigenvalues₀_comp {n : ℕ} {α : Type*} [MeasurableSpace α]
    {G : α → Matrix (Fin n) (Fin n) ℝ} (hG : Measurable G) (hH : ∀ x, (G x).IsHermitian)
    (i : Fin (Fintype.card (Fin n))) : Measurable fun x ↦ (hH x).eigenvalues₀ i := by
  have hsub : Measurable (fun x ↦
      (⟨G x, hH x⟩ : {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian})) := hG.subtype_mk
  exact (measurable_pi_apply i).comp (Matrix.measurable_eigenvalues₀.comp hsub)

private lemma integrable_eigenvalues₀_ldlqError {n d : ℕ} {R : ℝ} {B : ℕ} (hR : 0 ≤ R)
    (hB : 1 ≤ B) (W : Matrix (Fin n) (Fin d) ℝ) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) {D : Fin d → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U))
    (i : Fin (Fintype.card (Fin n))) :
    Integrable (fun U ↦ (posSemidef_eta_diagonal_mul_transpose
        (ldlqError R B W M U) hD).isHermitian.eigenvalues₀ i)
      (uniformMatrixMeasure (Fin n) (Fin d)) := by
  have hG_meas : Measurable (fun U ↦
      ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ) :=
    Matrix.measurable_iff.mpr fun a b ↦ by
      have heq : (fun U ↦ (ldlqError R B W M U * Matrix.diagonal D *
          (ldlqError R B W M U)ᵀ) a b) = fun U ↦ ∑ j : Fin d,
          (ldlqError R B W M U a j * D j) * ldlqError R B W M U b j := by
        ext U
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [heq]
      exact Finset.measurable_sum _ fun _ _ ↦
        ((Matrix.measurable_apply.comp (measurable_ldlqError R B W M)).mul measurable_const).mul
          (Matrix.measurable_apply.comp (measurable_ldlqError R B W M))
  have hmeas_i := measurable_eigenvalues₀_comp hG_meas
    (fun U ↦ (posSemidef_eta_diagonal_mul_transpose (ldlqError R B W M U) hD).isHermitian) i
  refine Integrable.of_bound hmeas_i.aestronglyMeasurable
    ((n : ℝ) * (∑ j : Fin d, D j) * quantizerResolution R B ^ 2) (.of_forall fun U ↦ ?_)
  have hpsd := posSemidef_eta_diagonal_mul_transpose (ldlqError R B W M U) hD
  rw [Real.norm_eq_abs, abs_of_nonneg (hpsd.eigenvalues₀_nonneg i)]
  have hle_tr : hpsd.isHermitian.eigenvalues₀ i ≤
      (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).trace := by
    rw [← sum_eigenvalues₀_eq_trace_real hpsd.isHermitian]
    exact Finset.single_le_sum (fun k _ ↦ hpsd.eigenvalues₀_nonneg k) (Finset.mem_univ i)
  refine hle_tr.trans ?_
  rw [trace_eta_diagonal_mul_transpose_eq]
  calc ∑ a : Fin n, ∑ j : Fin d, D j * ldlqError R B W M U a j ^ 2
      ≤ ∑ _a : Fin n, ∑ j : Fin d, D j * quantizerResolution R B ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_ldlqError_le_of_unsaturated hR hB hM (hunsat U) a j) 2) (hD j)
    _ = (n : ℝ) * (∑ j : Fin d, D j) * quantizerResolution R B ^ 2 := by
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- QuIP baseline exact trace & eigenvalue expectation identity (Eq. `eq:quip_upper_bound`):
`𝔼 ‖(Q - W) Xᵀ‖_F² = 𝔼[Tr(η D ηᵀ)] = ∑_i 𝔼 λ_i(η D ηᵀ)`. -/
theorem quip_expected_frobeniusNorm_sq_eq_sum_eigenvalues₀ {n d m : ℕ} {R : ℝ} {B : ℕ}
    (hR : 0 ≤ R) (hB : 1 ≤ B) (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) :
    let hD : ∀ j, 0 ≤ D j :=
      (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
    let hHerm : ∀ U,
        (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).IsHermitian :=
      fun U ↦ (posSemidef_eta_diagonal_mul_transpose (ldlqError R B W M U) hD).isHermitian
    ∫ U, Matrix.frobNorm ((ldlqQuantize R B W M U - W) * Xᵀ) ^ 2
        ∂uniformMatrixMeasure (Fin n) (Fin d) =
      ∫ U, (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).trace
        ∂uniformMatrixMeasure (Fin n) (Fin d) ∧
    ∫ U, (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).trace
        ∂uniformMatrixMeasure (Fin n) (Fin d) =
      ∑ i : Fin (Fintype.card (Fin n)),
        ∫ U, (hHerm U).eigenvalues₀ i ∂uniformMatrixMeasure (Fin n) (Fin d) := by
  intro hD hHerm
  have hfrob : ∀ U, Matrix.frobNorm ((ldlqQuantize R B W M U - W) * Xᵀ) ^ 2 =
      (ldlqError R B W M U * Matrix.diagonal D * (ldlqError R B W M U)ᵀ).trace := fun U ↦ by
    rw [← ldlq_error_gram_eq R B W X hM D hLDL U, Matrix.frobNorm_sq_eq_sum_sq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, sq]
  refine ⟨by simp_rw [hfrob], ?_⟩
  simp_rw [← sum_eigenvalues₀_eq_trace_real (hHerm _)]
  exact integral_finsetSum _ fun i _ ↦ integrable_eigenvalues₀_ldlqError hR hB W hM hD hunsat i

/-- QuIP baseline Frobenius expectation upper bound (Eq. `eq:quip_upper_bound`):
`𝔼 ‖(Q - W) Xᵀ‖_F² ≤ n * (∑_j D_j) * R² / (2^B - 1)²`. -/
theorem quip_expected_frobeniusNorm_sq_le {n d m : ℕ} {R : ℝ} {B : ℕ}
    (hR : 0 ≤ R) (hB : 1 ≤ B) (W : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ)
    (hunsat : ∀ U, IsMatrixUnsaturated R (ldlqInput R B W M U)) :
    ∫ U, Matrix.frobNorm ((ldlqQuantize R B W M U - W) * Xᵀ) ^ 2
        ∂uniformMatrixMeasure (Fin n) (Fin d) ≤
      (n : ℝ) * (∑ j : Fin d, D j) * (R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2) := by
  have hD : ∀ j, 0 ≤ D j :=
    (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
  rw [(quip_expected_frobeniusNorm_sq_eq_sum_eigenvalues₀ hR hB W X hM D hLDL hunsat).1]
  simp_rw [trace_eta_diagonal_mul_transpose_eq]
  have hint : ∀ (i : Fin n) (j : Fin d),
      Integrable (fun U ↦ D j * ldlqError R B W M U i j ^ 2)
        (uniformMatrixMeasure (Fin n) (Fin d)) := fun i j ↦ by
    simpa only [← sq] using (integrable_ldlqError_mul hR hB hM hunsat i i j j).const_mul (D j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  calc ∑ i : Fin n, ∫ U, ∑ j : Fin d, D j * ldlqError R B W M U i j ^ 2
          ∂uniformMatrixMeasure (Fin n) (Fin d)
      ≤ ∑ _i : Fin n, ∑ j : Fin d, D j * (R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_ldlqError_sq_le hR hB W hM hunsat i j) (hD j)
    _ = (n : ℝ) * (∑ j : Fin d, D j) * (R ^ 2 / ((2 : ℝ) ^ B - 1) ^ 2) := by
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

private lemma eigenvalues₀_smul_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hcA : (c • A).IsHermitian)
    (i : Fin (Fintype.card (Fin n))) : hcA.eigenvalues₀ i = c * hA.eigenvalues₀ i := by
  have hfn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymC := Matrix.isSymmetric_toEuclideanLin_iff.mpr hcA
  let b := hsymA.eigenvectorBasis hfn
  have hanti : Antitone fun k ↦ c * hsymA.eigenvalues hfn k :=
    fun _ _ hjk ↦ mul_le_mul_of_nonneg_left (hsymA.eigenvalues_antitone hfn hjk) hc
  have hdiag : ∀ k, (c • A).toEuclideanLin (b k) = (c * hsymA.eigenvalues hfn k) • b k := fun k ↦ by
    dsimp only [b]
    rw [map_smul, LinearMap.smul_apply, hsymA.apply_eigenvectorBasis hfn k, smul_smul]; rfl
  exact congrFun (hsymC.eigenvalues_eq_of_eigenbasis hfn b hanti hdiag) i

/-- Sorted-eigenvalue comparison Eq. `eq:upper_bound_eigenvalue_eta_D_eta.T`: when
`0 ≤ D j ≤ D_max` for all `j` and `d ≥ 1`,
`λ_i(η D ηᵀ) ≤ d * D_max * λ_i((1/d) η ηᵀ)` for every `i`. -/
theorem eigenvalues₀_eta_diagonal_mul_transpose_le {n d : ℕ} (hd : 0 < d)
    (η : Matrix (Fin n) (Fin d) ℝ) {D : Fin d → ℝ} {D_max : ℝ}
    (hD0 : ∀ j, 0 ≤ D j) (hDle : ∀ j, D j ≤ D_max)
    (h1 : (η * Matrix.diagonal D * ηᵀ).IsHermitian :=
      (posSemidef_eta_diagonal_mul_transpose η hD0).isHermitian)
    (h2 : (((1 : ℝ) / (d : ℝ)) • (η * ηᵀ)).IsHermitian :=
      (((posSemidef_transpose_mul_self ηᵀ).smul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))) |>
        fun h ↦ by simpa [Matrix.transpose_transpose] using h.isHermitian))
    (i : Fin (Fintype.card (Fin n))) :
    h1.eigenvalues₀ i ≤ (d : ℝ) * D_max * h2.eigenvalues₀ i := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDmax_nn : 0 ≤ D_max := (hD0 ⟨0, hd⟩).trans (hDle ⟨0, hd⟩)
  have hA : (D_max • (η * ηᵀ)).IsHermitian := by
    have hpsd := (posSemidef_transpose_mul_self ηᵀ).smul hDmax_nn
    simpa [Matrix.transpose_transpose] using hpsd.isHermitian
  have hfn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      RCLike.re ⟪(η * Matrix.diagonal D * ηᵀ).toEuclideanLin x, x⟫_ℝ ≤
        RCLike.re ⟪(D_max • (η * ηᵀ)).toEuclideanLin x, x⟫_ℝ := fun x ↦ by
    have hinner : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        RCLike.re ⟪M.toEuclideanLin x, x⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := fun M ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, hinner]
    have hL : x.ofLp ⬝ᵥ ((η * Matrix.diagonal D * ηᵀ) *ᵥ x.ofLp) =
        ∑ j : Fin d, D j * (ηᵀ *ᵥ x.ofLp) j ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.transpose_transpose η, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      simp only [Matrix.transpose_transpose, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : x.ofLp ⬝ᵥ ((D_max • (η * ηᵀ)) *ᵥ x.ofLp) =
        ∑ j : Fin d, D_max * (ηᵀ *ᵥ x.ofLp) j ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose η, Matrix.vecMul_transpose,
        Matrix.transpose_transpose]
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hDle j) (sq_nonneg _)
  have hmono : h1.eigenvalues₀ i ≤ hA.eigenvalues₀ i :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1).eigenvalue_mono
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hfn hquad i
  have hscale : D_max • (η * ηᵀ) = ((d : ℝ) * D_max) • (((1 : ℝ) / (d : ℝ)) • (η * ηᵀ)) := by
    rw [smul_smul]; congr 1; field_simp [hd_pos.ne']
  have hA' : (((d : ℝ) * D_max) • (((1 : ℝ) / (d : ℝ)) • (η * ηᵀ))).IsHermitian := hscale ▸ hA
  exact hmono.trans_eq <|
    (congrFun (LinearMap.IsSymmetric.eigenvalues_congr (congrArg _ hscale)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA') hfn) i).trans
      (eigenvalues₀_smul_of_nonneg h2 (mul_nonneg hd_pos.le hDmax_nn) hA' i)

/-- Combined LDL + eigenvalue comparison (Eq. `eq:upper_bound_eigenvalue_eta_D_eta.T` with Lemma
F.3): when `Xᵀ X = m H = (M + I) D (M + I)ᵀ`,
`λ_i(η D ηᵀ) ≤ m * d * λ_max(H) * λ_i((1/d) η ηᵀ)`. -/
theorem eigenvalues₀_eta_diagonal_le_ldl_max_eigenvalue {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (η : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin m) (Fin d) ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ)
    (hLDL : Xᵀ * X = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ)
    (hH : (((1 : ℝ) / (m : ℝ)) • (Xᵀ * X)).PosSemidef :=
      (posSemidef_transpose_mul_self X).smul (by positivity))
    (h1 : (η * Matrix.diagonal D * ηᵀ).IsHermitian :=
      (posSemidef_eta_diagonal_mul_transpose η
        ((posSemidef_unitUpper_ldl_iff hM D).mp
          (hLDL ▸ posSemidef_transpose_mul_self X))).isHermitian)
    (h2 : (((1 : ℝ) / (d : ℝ)) • (η * ηᵀ)).IsHermitian :=
      (((posSemidef_transpose_mul_self ηᵀ).smul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))) |>
        fun h ↦ by simpa [Matrix.transpose_transpose] using h.isHermitian))
    (i : Fin (Fintype.card (Fin n))) :
    h1.eigenvalues₀ i ≤
      (m : ℝ) * (d : ℝ) * hH.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ *
        h2.eigenvalues₀ i := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD0 : ∀ j, 0 ≤ D j :=
    (posSemidef_unitUpper_ldl_iff hM D).mp (hLDL ▸ posSemidef_transpose_mul_self X)
  have hH_ldl : ((1 : ℝ) / (m : ℝ)) • (Xᵀ * X) =
      (M + 1) * Matrix.diagonal (fun j ↦ (1 / (m : ℝ)) * D j) * (M + 1)ᵀ := by
    rw [hLDL, ← show ((1 : ℝ) / (m : ℝ)) • Matrix.diagonal D =
      Matrix.diagonal (fun j ↦ (1 / (m : ℝ)) * D j) by
        ext a b; by_cases h : a = b <;> simp [h], Matrix.mul_smul, Matrix.smul_mul]
  have hDle : ∀ j : Fin d,
      D j ≤ (m : ℝ) * hH.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ := by
    intro j
    have hmul := mul_le_mul_of_nonneg_left (ldl_diag_le_max_eigenvalue hH hM hH_ldl j) hm_pos.le
    have hlhs : (m : ℝ) * ((1 / (m : ℝ)) * D j) = D j := by field_simp [hm_pos.ne']
    linarith
  have hcomp := eigenvalues₀_eta_diagonal_mul_transpose_le hd η hD0 hDle h1 h2 i
  linarith

/-! ### 4. Variance-Scaled Marchenko–Pastur Law, Quantile Bound, and Trailing Integral -/

/-- Lower spectral edge `λ_- = τ² (1 - √γ)²` of the variance-scaled Marchenko–Pastur law. -/
def scaledMPLowerEdge (γ τ_sq : ℝ) : ℝ := τ_sq * marchenkoPasturLowerEdge γ

theorem scaledMPLowerEdge_def (γ τ_sq : ℝ) :
    scaledMPLowerEdge γ τ_sq = τ_sq * marchenkoPasturLowerEdge γ := by rfl

/-- Upper spectral edge `λ_+ = τ² (1 + √γ)²` of the variance-scaled Marchenko–Pastur law. -/
def scaledMPUpperEdge (γ τ_sq : ℝ) : ℝ := τ_sq * marchenkoPasturUpperEdge γ

theorem scaledMPUpperEdge_def (γ τ_sq : ℝ) :
    scaledMPUpperEdge γ τ_sq = τ_sq * marchenkoPasturUpperEdge γ := by rfl

/-- Bulk density of the variance-scaled Marchenko–Pastur law `f_{γ, τ²}(x) = τ⁻² f_γ(x / τ²)`. -/
def scaledMPDensity (γ τ_sq x : ℝ) : ℝ :=
  if 0 < τ_sq then τ_sq⁻¹ * marchenkoPasturDensity γ (x / τ_sq) else 0

theorem scaledMPDensity_def (γ τ_sq x : ℝ) :
    scaledMPDensity γ τ_sq x =
      if 0 < τ_sq then τ_sq⁻¹ * marchenkoPasturDensity γ (x / τ_sq) else 0 := by rfl

/-- Variance-scaled Marchenko–Pastur measure pushed forward by `x ↦ τ² * x`. -/
def scaledMarchenkoPasturMeasure (γ τ_sq : ℝ) : Measure ℝ :=
  (marchenkoPasturMeasure γ).map (fun x ↦ τ_sq * x)

theorem scaledMarchenkoPasturMeasure_def (γ τ_sq : ℝ) :
    scaledMarchenkoPasturMeasure γ τ_sq = (marchenkoPasturMeasure γ).map (fun x ↦ τ_sq * x) := by
  rfl

/-- For `0 ≤ γ`, `scaledMarchenkoPasturMeasure γ τ_sq` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scaledMarchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) (τ_sq : ℝ) :
    IsProbabilityMeasure (scaledMarchenkoPasturMeasure γ τ_sq) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul τ_sq).aemeasurable).mpr this

/-- Positive scaling law for quantiles of `scaledMarchenkoPasturMeasure`: for `0 ≤ γ`, `0 ≤ τ_sq`,
and `u ∈ (0, 1)`, `quantile (MP_{γ, τ²}) u = τ² * quantile (MP_γ) u`. -/
theorem quantile_scaledMarchenkoPasturMeasure {γ τ_sq u : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ_sq)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (scaledMarchenkoPasturMeasure γ τ_sq).quantile u =
      τ_sq * (marchenkoPasturMeasure γ).quantile u := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  rw [scaledMarchenkoPasturMeasure_def, show (fun x : ℝ ↦ τ_sq * x) = fun x ↦ 0 + τ_sq * x by
    ext x; ring]
  rcases hτ.eq_or_lt with rfl | hτpos
  · rw [TauCeti.Probability.quantile_map_affine hu0 hu1]; simp
  · simpa using TauCeti.Probability.quantile_map_affine_pos (μ := marchenkoPasturMeasure γ)
      (a := 0) hτpos hu0 hu1

private lemma one_sub_cdf_marchenkoPasturMeasure_eq {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    1 - cdf (marchenkoPasturMeasure γ) x = ∫ t in Ioi x, marchenkoPasturDensity γ t := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, measureReal_def,
    marchenkoPasturMeasure_of_pos hγ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi,
    indicator_of_notMem (by simp [hx]), mul_zero, zero_add, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_marchenkoPasturDensity γ).integrableOn
      (ae_of_all _ (marchenkoPasturDensity_nonneg γ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      marchenkoPasturDensity_nonneg γ t)]

private lemma quantile_marchenkoPasturMeasure_le {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u)
    (hu1 : u < 1) :
    (marchenkoPasturMeasure γ).quantile u ≤
      marchenkoPasturUpperEdge γ -
        ((marchenkoPasturUpperEdge γ - marchenkoPasturLowerEdge γ) / 2) * (1 - u) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  set aLo := marchenkoPasturLowerEdge γ
  set aHi := marchenkoPasturUpperEdge γ
  set R := 2 * Real.sqrt γ
  have hR_pos : 0 < R := by positivity
  have hdiff : (aHi - aLo) / 2 = R := by
    dsimp only [aLo, aHi, R]; rw [marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring
  set x := aHi - R * (1 - u)
  rw [hdiff, Measure.quantile_le_iff _ hu0 hu1]
  have hmid : aHi - R = 1 + γ := by
    dsimp only [aHi, R]; rw [marchenkoPasturUpperEdge_eq_of_nonneg hγ.le]; ring
  have hx_gt_mid : 1 + γ < x := by
    have : R * (1 - u) < R := by nlinarith
    dsimp only [x]; linarith
  have hx_lt_up : x < aHi := by dsimp only [x]; nlinarith
  have htail_eq : 1 - cdf (marchenkoPasturMeasure γ) x =
      ∫ t in Ioo x aHi, marchenkoPasturDensity γ t := by
    have hdisj : Disjoint (Ioo x aHi) (Ici aHi) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2
    have hzero : ∫ t in Ici aHi, marchenkoPasturDensity γ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        marchenkoPasturDensity_of_notMem_Ioo fun hmem ↦ not_lt.mpr ht hmem.2
    rw [one_sub_cdf_marchenkoPasturMeasure_eq hγ (by linarith),
      ← Set.Ioo_union_Ici_eq_Ioi hx_lt_up, setIntegral_union hdisj measurableSet_Ici
        (integrable_marchenkoPasturDensity γ).integrableOn
        (integrable_marchenkoPasturDensity γ).integrableOn, hzero, add_zero]
  have hbound : ∫ t in Ioo x aHi, marchenkoPasturDensity γ t ≤
      (2 * Real.sqrt 2 / Real.pi) * (1 - u) * Real.sqrt (1 - u) := by
    have hden_pos : 0 < 2 * Real.pi * γ * (1 + γ) := by positivity
    have hC_bound : ∀ t ∈ Ioo x aHi, marchenkoPasturDensity γ t ≤
        Real.sqrt (2 * R * (R * (1 - u))) / (2 * Real.pi * γ * (1 + γ)) := fun t ht ↦ by
      have ha_lt_t : aLo < t := by
        have : aLo ≤ 1 + γ := by
          dsimp only [aLo]; rw [marchenkoPasturLowerEdge_def]
          nlinarith [Real.sq_sqrt hγ.le, Real.sqrt_nonneg γ]
        linarith [ht.1]
      rw [marchenkoPasturDensity_of_mem_Ioo hγ ⟨ha_lt_t, ht.2⟩]
      have hrad_le : (t - aLo) * (aHi - t) ≤ 2 * R * (R * (1 - u)) :=
        mul_le_mul (by linarith [ht.2]) (by dsimp only [x] at ht; linarith [ht.1])
          (sub_nonneg.mpr ht.2.le) (by positivity)
      exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hrad_le) hden_pos
        (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
    calc ∫ t in Ioo x aHi, marchenkoPasturDensity γ t
        ≤ ∫ _t in Ioo x aHi, Real.sqrt (2 * R * (R * (1 - u))) / (2 * Real.pi * γ * (1 + γ)) :=
          setIntegral_mono_on (integrable_marchenkoPasturDensity γ).integrableOn
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioo hC_bound
      _ = (R * (1 - u)) * (Real.sqrt (2 * R * (R * (1 - u))) / (2 * Real.pi * γ * (1 + γ))) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            show aHi - x = R * (1 - u) by dsimp only [x]; ring,
            ENNReal.toReal_ofReal (by nlinarith)]
      _ ≤ (2 * Real.sqrt 2 / Real.pi) * (1 - u) * Real.sqrt (1 - u) := by
          have hsqrt : Real.sqrt (2 * R * (R * (1 - u))) = Real.sqrt 2 * R * Real.sqrt (1 - u) := by
            rw [show 2 * R * (R * (1 - u)) = 2 * R ^ 2 * (1 - u) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le]
          have hR_sq : R ^ 2 = 4 * γ := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hγ.le]; ring
          rw [hsqrt]
          have hfrac : R * (Real.sqrt 2 * R) / (2 * Real.pi * γ * (1 + γ)) ≤
              2 * Real.sqrt 2 / Real.pi := by
            rw [show R * (Real.sqrt 2 * R) = 4 * γ * Real.sqrt 2 by
                linear_combination Real.sqrt 2 * hR_sq,
              show 4 * γ * Real.sqrt 2 / (2 * Real.pi * γ * (1 + γ)) =
                2 * Real.sqrt 2 / (Real.pi * (1 + γ)) by field_simp [hγ.ne', Real.pi_ne_zero]; ring]
            exact div_le_div_of_nonneg_left (by positivity) Real.pi_pos
              (le_mul_of_one_le_right Real.pi_pos.le (by linarith))
          calc (R * (1 - u)) * (Real.sqrt 2 * R * Real.sqrt (1 - u) /
                  (2 * Real.pi * γ * (1 + γ)))
              = (R * (Real.sqrt 2 * R) / (2 * Real.pi * γ * (1 + γ))) *
                  ((1 - u) * Real.sqrt (1 - u)) := by ring
            _ ≤ (2 * Real.sqrt 2 / Real.pi) * ((1 - u) * Real.sqrt (1 - u)) :=
                mul_le_mul_of_nonneg_right hfrac (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
            _ = (2 * Real.sqrt 2 / Real.pi) * (1 - u) * Real.sqrt (1 - u) := by ring
  have hconst_le : (2 * Real.sqrt 2 / Real.pi) * Real.sqrt (1 - u) ≤ 1 := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsqrt1u : Real.sqrt (1 - u) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have h1 : 2 * Real.sqrt 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    nlinarith [Real.sqrt_nonneg (1 - u)]
  have htail_le : 1 - cdf (marchenkoPasturMeasure γ) x ≤ 1 - u := by
    rw [htail_eq]; nlinarith [mul_le_mul_of_nonneg_right hconst_le (show 0 ≤ 1 - u by linarith)]
  linarith

/-- **Marchenko–Pastur inverse-CDF linear upper bound** (Eq. `eq:inverse_cdf_MP_upper_bound`):
for all `0 < γ`, `0 ≤ τ_sq`, and `u ∈ (0, 1)`,
`F_{γ, τ²}^{-1}(u) ≤ λ_+ - ((λ_+ - λ_-) / 2) * (1 - u)`. -/
theorem quantile_scaledMarchenkoPasturMeasure_le {γ τ_sq u : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ_sq)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (scaledMarchenkoPasturMeasure γ τ_sq).quantile u ≤
      scaledMPUpperEdge γ τ_sq -
        ((scaledMPUpperEdge γ τ_sq - scaledMPLowerEdge γ τ_sq) / 2) * (1 - u) := by
  rw [quantile_scaledMarchenkoPasturMeasure hγ.le hτ hu0 hu1, scaledMPUpperEdge_def,
    scaledMPLowerEdge_def]
  linarith [mul_le_mul_of_nonneg_left (quantile_marchenkoPasturMeasure_le hγ hu0 hu1) hτ]

/-- Trailing-eigenvalue Marchenko–Pastur integral:
`n * ∫_{s ∈ (0, 1 - k/n)} F_{γ, τ²}^{-1}(s) ds`. -/
def mpTrailingTail (γ τ_sq : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) * ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)),
    (scaledMarchenkoPasturMeasure γ τ_sq).quantile s

theorem mpTrailingTail_def (γ τ_sq : ℝ) (n k : ℕ) :
    mpTrailingTail γ τ_sq n k =
      (n : ℝ) * ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)),
        (scaledMarchenkoPasturMeasure γ τ_sq).quantile s := by rfl

/-- Scaling identity `mpTrailingTail γ τ_sq n k = τ_sq * mpTrailingTail γ 1 n k` for `0 ≤ γ` and
`0 ≤ τ_sq`. -/
theorem mpTrailingTail_eq_mul_one {γ τ_sq : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ_sq) (n k : ℕ) :
    mpTrailingTail γ τ_sq n k = τ_sq * mpTrailingTail γ 1 n k := by
  rw [mpTrailingTail_def, mpTrailingTail_def]
  have hu_le : 1 - (k : ℝ) / (n : ℝ) ≤ 1 := by
    have : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
    linarith
  have hcongr : ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)),
        (scaledMarchenkoPasturMeasure γ τ_sq).quantile s =
      ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)),
        τ_sq * (scaledMarchenkoPasturMeasure γ 1).quantile s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [quantile_scaledMarchenkoPasturMeasure hγ hτ hs.1 (hs.2.trans_le hu_le),
        quantile_scaledMarchenkoPasturMeasure hγ zero_le_one hs.1 (hs.2.trans_le hu_le), one_mul]
  rw [hcongr, integral_const_mul]; ring

private lemma integrableOn_quantile_marchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) {b : ℝ}
    (hb : b ≤ 1) : IntegrableOn (marchenkoPasturMeasure γ).quantile (Ioo 0 b) volume := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ
  exact ((Measure.integrableOn_quantile_iff (marchenkoPasturMeasure γ)).mpr
    (integrable_id_marchenkoPasturMeasure γ)).mono_set (Ioo_subset_Ioo_right hb)

private lemma ae_mem_bulk_marchenkoPasturMeasure {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ᵐ x ∂marchenkoPasturMeasure γ,
      x ∈ Icc (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ) := by
  let y : ℝ≥0 := ⟨γ, hγ⟩
  have h1 : ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y,
      x ∈ Icc ((1 - Real.sqrt (y : ℝ)) ^ 2) ((1 + Real.sqrt (y : ℝ)) ^ 2) := by
    filter_upwards [(TauCeti.Probability.marchenkoPastur y).support_mem_ae] with x hx
    rwa [TauCeti.Probability.support_marchenkoPastur_of_le_one (show y ≤ 1 from hγ1)] at hx
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hγ, marchenkoPasturLowerEdge_def,
    marchenkoPasturUpperEdge_def]; exact h1

private lemma continuous_cdf_marchenkoPasturMeasure_of_le_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Continuous (cdf (marchenkoPasturMeasure γ)) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  have hno : NullSingletonClass (marchenkoPasturMeasure γ) := ⟨fun x ↦ by
    rw [marchenkoPasturMeasure_of_pos hγ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, show ENNReal.ofReal (max 0 (1 - γ⁻¹)) = 0 by
        rw [ENNReal.ofReal_eq_zero, max_le_iff]
        exact ⟨le_rfl, sub_nonpos.mpr ((one_le_inv₀ hγ).mpr hγ1)⟩,
      zero_mul, zero_add, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]⟩
  exact Measure.continuous_cdf_of_noAtoms (marchenkoPasturMeasure γ)

private lemma setIntegral_quantile_eq_integral_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ s in Ioo (0 : ℝ) u, μ.quantile s = ∫ x in Iic (μ.quantile u), x ∂μ := by
  have hset : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
      (s ∈ Ioo (0 : ℝ) u) ↔ (μ.quantile s ∈ Iic (μ.quantile u)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [Set.Countable.ae_notMem (Set.countable_singleton u) volume] with s hsu hs
    simp only [Set.mem_Ioo, Set.mem_Iic]
    rw [Measure.quantile_le_iff μ hs.1 hs.2, Measure.cdf_quantile μ hcont hu0 hu1]
    exact ⟨fun h ↦ h.2.le, fun h ↦ ⟨hs.1, lt_of_le_of_ne h hsu⟩⟩
  have h1 : ∫ s in Ioo (0 : ℝ) u, μ.quantile s =
      ∫ s in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) u).indicator μ.quantile s := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hu1.le)]
  have h2 : ∫ s in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) u).indicator μ.quantile s =
      ∫ s in Ioo (0 : ℝ) 1, (Iic (μ.quantile u)).indicator id (μ.quantile s) := by
    refine integral_congr_ae ?_
    filter_upwards [hset] with s hs
    by_cases hmem : s ∈ Ioo (0 : ℝ) u
    · simp [hmem, hs.mp hmem]
    · simp [hmem, mt hs.mpr hmem]
  have hmap := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) (φ := μ.quantile)
    (f := (Iic (μ.quantile u)).indicator id) (Measure.measurable_quantile μ).aemeasurable
    (aestronglyMeasurable_id.indicator measurableSet_Iic)
  rw [Measure.map_quantile_volume_Ioo μ, integral_indicator measurableSet_Iic] at hmap
  rw [h1, h2, ← hmap]; rfl

/-- Density-integral equivalence for `mpTrailingTail` (`0 < γ ≤ 1`, `0 < τ_sq`, `0 < k < n`):
`mpTrailingTail γ τ_sq n k = n * ∫ x in Icc λ_- q, x * scaledMPDensity γ τ_sq x`,
where `q = (scaledMarchenkoPasturMeasure γ τ_sq).quantile (1 - k / n)`. -/
theorem mpTrailingTail_eq_integral_density {γ τ_sq : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hτ : 0 < τ_sq) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    mpTrailingTail γ τ_sq n k = (n : ℝ) *
      ∫ x in Icc (scaledMPLowerEdge γ τ_sq)
        ((scaledMarchenkoPasturMeasure γ τ_sq).quantile (1 - (k : ℝ) / (n : ℝ))),
        x * scaledMPDensity γ τ_sq x := by
  have hn : 0 < n := hk0.trans hkn
  have hu0 : 0 < 1 - (k : ℝ) / (n : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hkn
  have hu1 : 1 - (k : ℝ) / (n : ℝ) < 1 := by
    have : 0 < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hn)
    linarith
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  set q₀ := (marchenkoPasturMeasure γ).quantile (1 - (k : ℝ) / (n : ℝ))
  have hq_scaled : (scaledMarchenkoPasturMeasure γ τ_sq).quantile (1 - (k : ℝ) / (n : ℝ)) =
      τ_sq * q₀ := quantile_scaledMarchenkoPasturMeasure hγ.le hτ.le hu0 hu1
  have hq0_ge : marchenkoPasturLowerEdge γ ≤ q₀ :=
    (ordConnected_Icc.quantile_mem (ae_mem_bulk_marchenkoPasturMeasure hγ.le hγ1) hu0 hu1).1
  rw [mpTrailingTail_eq_mul_one hγ.le hτ.le n k, mpTrailingTail_def]
  have hcongr1 : ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)),
        (scaledMarchenkoPasturMeasure γ 1).quantile s =
      ∫ s in Ioo (0 : ℝ) (1 - (k : ℝ) / (n : ℝ)), (marchenkoPasturMeasure γ).quantile s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [quantile_scaledMarchenkoPasturMeasure hγ.le zero_le_one hs.1 (hs.2.trans hu1), one_mul]
  rw [hcongr1, setIntegral_quantile_eq_integral_Iic
    (continuous_cdf_marchenkoPasturMeasure_of_le_one hγ hγ1) hu0 hu1]
  have hdens_eq : ∫ x in Iic q₀, x ∂marchenkoPasturMeasure γ =
      ∫ x in Icc (marchenkoPasturLowerEdge γ) q₀, x * marchenkoPasturDensity γ x := by
    rw [marchenkoPasturMeasure_of_pos hγ, show ENNReal.ofReal (max 0 (1 - γ⁻¹)) = 0 by
        rw [ENNReal.ofReal_eq_zero, max_le_iff]
        exact ⟨le_rfl, sub_nonpos.mpr ((one_le_inv₀ hγ).mpr hγ1)⟩,
      zero_smul, zero_add, restrict_withDensity measurableSet_Iic,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [show ∀ x, (ENNReal.ofReal (marchenkoPasturDensity γ x)).toReal • x =
        x * marchenkoPasturDensity γ x from fun x ↦ by
      rw [ENNReal.toReal_ofReal (marchenkoPasturDensity_nonneg γ x), smul_eq_mul, mul_comm]]
    have hint_prod : Integrable (fun x ↦ x * marchenkoPasturDensity γ x) volume :=
      ((integrable_marchenkoPasturDensity γ).const_mul (marchenkoPasturUpperEdge γ)).mono'
        (measurable_id.mul (measurable_marchenkoPasturDensity γ)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          by_cases hx : x ∈ Ioo (marchenkoPasturLowerEdge γ) (marchenkoPasturUpperEdge γ)
          · have hx0 : 0 ≤ x := (marchenkoPasturLowerEdge_nonneg γ).trans hx.1.le
            have hnn := mul_nonneg hx0 (marchenkoPasturDensity_nonneg γ x)
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right hx.2.le (marchenkoPasturDensity_nonneg γ x)
          · rw [marchenkoPasturDensity_of_notMem_Ioo hx, mul_zero, mul_zero, norm_zero])
    have hdisj : Disjoint (Iio (marchenkoPasturLowerEdge γ))
        (Icc (marchenkoPasturLowerEdge γ) q₀) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1
    have hzero : ∫ x in Iio (marchenkoPasturLowerEdge γ), x * marchenkoPasturDensity γ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [marchenkoPasturDensity_of_notMem_Ioo fun hmem ↦ not_lt.mpr hmem.1.le hx, mul_zero]
    rw [← Set.Iio_union_Icc_eq_Iic hq0_ge, setIntegral_union hdisj measurableSet_Icc
        hint_prod.integrableOn hint_prod.integrableOn, hzero, zero_add]
  change τ_sq * ((n : ℝ) * ∫ x in Iic q₀, x ∂marchenkoPasturMeasure γ) = _
  rw [hdens_eq, hq_scaled, scaledMPLowerEdge_def]
  have hchange : ∫ x in Icc (τ_sq * marchenkoPasturLowerEdge γ) (τ_sq * q₀),
        x * scaledMPDensity γ τ_sq x =
      τ_sq * ∫ y in Icc (marchenkoPasturLowerEdge γ) q₀, y * marchenkoPasturDensity γ y := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hq0_ge hτ.le),
      ← intervalIntegral.integral_of_le hq0_ge,
      ← intervalIntegral.mul_integral_comp_mul_left (f := fun x ↦ x * scaledMPDensity γ τ_sq x)]
    congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [scaledMPDensity_def, ite_eq_left hτ, mul_div_cancel_left₀ _ hτ.ne']; field_simp [hτ.ne']
  rw [hchange]; ring

/-- **Universal trailing-eigenvalue bound for all aspect ratios `γ = n / d > 0`**:
for `1 ≤ n`, `1 ≤ d`, `k ≤ n`, and `0 ≤ τ_sq ≤ Δ² / 4`,
`mpTrailingTail (n / d) τ_sq n k ≤ (Δ² / π) * (n - k / 2)`. -/
theorem mpTrailingTail_le_universal {n d k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : k ≤ n)
    {τ_sq Δ : ℝ} (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ Δ ^ 2 / 4) :
    mpTrailingTail ((n : ℝ) / (d : ℝ)) τ_sq n k ≤ (Δ ^ 2 / Real.pi) * ((n : ℝ) - (k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr hd)
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ_pos.le
  set u : ℝ := 1 - (k : ℝ) / (n : ℝ)
  have hu_nn : 0 ≤ u := by dsimp only [u]; rw [sub_nonneg, div_le_one hn_pos]; exact hk_le
  have hu_le : u ≤ 1 := by dsimp only [u]; linarith [div_nonneg (Nat.cast_nonneg k) hn_pos.le]
  have hq_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile s :=
    fun s hs ↦ ordConnected_Ici.quantile_mem
      ((ae_mem_Icc_marchenkoPasturMeasure _).mono fun _ hx ↦ hx.1) hs.1 hs.2
  have htail_le_u : ∫ s in Ioo (0 : ℝ) u,
        (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile s ≤ u := by
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0]; simp
    · rcases eq_or_lt_of_le hu_le with hu1 | hu_lt1
      · rw [hu1, Measure.setIntegral_quantile_eq_integral,
          integral_id_marchenkoPasturMeasure hγ_pos.le]
      · have hint1 := integrableOn_quantile_marchenkoPasturMeasure hγ_pos.le le_rfl
        have hsub_hi : Ico u 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hu_pos.trans_le hx.1, hx.2⟩
        have hdisj : Disjoint (Ioo (0 : ℝ) u) (Ico u 1) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        set L := ∫ s in Ioo (0 : ℝ) u, (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile s
        set R := ∫ s in Ico u 1, (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile s
        have hsplit : L + R = 1 := by
          dsimp only [L, R]
          rw [← setIntegral_union hdisj measurableSet_Ico
            (hint1.mono_set (Ioo_subset_Ioo_right hu_lt1.le)) (hint1.mono_set hsub_hi),
            Set.Ioo_union_Ico_eq_Ioo hu_pos hu_lt1.le, Measure.setIntegral_quantile_eq_integral,
            integral_id_marchenkoPasturMeasure hγ_pos.le]
        have hmono_q := Measure.monotoneOn_quantile (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ)))
        set q := (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile u
        have hlo_ub : L ≤ u * q := by
          have h1 := setIntegral_mono_on (hint1.mono_set (Ioo_subset_Ioo_right hu_lt1.le))
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioo fun s hs ↦ hmono_q ⟨hs.1, hs.2.trans hu_lt1⟩ ⟨hu_pos, hu_lt1⟩ hs.2.le
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hu_pos.le] at h1; exact h1
        have hhi_lb : (1 - u) * q ≤ R := by
          have h1 := setIntegral_mono_on
            (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
            (hint1.mono_set hsub_hi) measurableSet_Ico
            fun s hs ↦ hmono_q ⟨hu_pos, hu_lt1⟩ ⟨hu_pos.trans_le hs.1, hs.2⟩ hs.1
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
            ENNReal.toReal_ofReal (by linarith)] at h1; exact h1
        have h1 : (1 - u) * L ≤ u * R :=
          (mul_le_mul_of_nonneg_left hlo_ub (by linarith)).trans <|
            (show (1 - u) * (u * q) = u * ((1 - u) * q) by ring).le.trans
              (mul_le_mul_of_nonneg_left hhi_lb hu_pos.le)
        have h2 : (1 - u) * L - u * R = L - u * (L + R) := by ring
        rw [hsplit, mul_one] at h2; linarith
  have htail1 : mpTrailingTail ((n : ℝ) / (d : ℝ)) 1 n k ≤ (n : ℝ) * u := by
    rw [mpTrailingTail_def]
    have hcongr : ∫ s in Ioo (0 : ℝ) u,
          (scaledMarchenkoPasturMeasure ((n : ℝ) / (d : ℝ)) 1).quantile s =
        ∫ s in Ioo (0 : ℝ) u, (marchenkoPasturMeasure ((n : ℝ) / (d : ℝ))).quantile s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [quantile_scaledMarchenkoPasturMeasure hγ_pos.le zero_le_one hs.1 (hs.2.trans_le hu_le),
          one_mul]
    change (n : ℝ) * ∫ s in Ioo (0 : ℝ) u,
        (scaledMarchenkoPasturMeasure ((n : ℝ) / (d : ℝ)) 1).quantile s ≤ _
    rw [hcongr]; exact mul_le_mul_of_nonneg_left htail_le_u hn_pos.le
  have hnn1 : 0 ≤ mpTrailingTail ((n : ℝ) / (d : ℝ)) 1 n k := by
    rw [mpTrailingTail_def]
    refine mul_nonneg hn_pos.le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    rw [quantile_scaledMarchenkoPasturMeasure hγ_pos.le zero_le_one hs.1 (hs.2.trans_le hu_le),
      one_mul]; exact hq_nn s ⟨hs.1, hs.2.trans_le hu_le⟩
  rw [mpTrailingTail_eq_mul_one hγ_pos.le hτ0 n k]
  have hnu : (n : ℝ) * u = (n : ℝ) - (k : ℝ) := by dsimp only [u]; field_simp [hn_pos.ne']
  have hfac : ((n : ℝ) - (k : ℝ)) / 4 ≤ ((n : ℝ) - (k : ℝ) / 2) / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith [Real.pi_lt_four, hk_le, Nat.cast_nonneg (α := ℝ) k]
  calc τ_sq * mpTrailingTail ((n : ℝ) / (d : ℝ)) 1 n k
      ≤ (Δ ^ 2 / 4) * ((n : ℝ) - (k : ℝ)) :=
        (mul_le_mul_of_nonneg_right hτ_le hnn1).trans
          (mul_le_mul_of_nonneg_left (htail1.trans_eq hnu) (by positivity))
    _ = Δ ^ 2 * (((n : ℝ) - (k : ℝ)) / 4) := by ring
    _ ≤ Δ ^ 2 * (((n : ℝ) - (k : ℝ) / 2) / Real.pi) :=
        mul_le_mul_of_nonneg_left hfac (sq_nonneg Δ)
    _ = (Δ ^ 2 / Real.pi) * ((n : ℝ) - (k : ℝ) / 2) := by ring

/-! ### 5. Exact Unit-Aspect (`γ = 1`) Bound and Small-Aspect Counterexample -/

private lemma mp_one_density_trig_val {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi) :
    marchenkoPasturDensity 1 (4 * Real.sin (φ / 2) ^ 2) * (2 * Real.sin φ) =
      (1 + Real.cos φ) / Real.pi := by
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_lt : Real.sin (φ / 2) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hlo : marchenkoPasturLowerEdge 1 = 0 := by simp [marchenkoPasturLowerEdge_def]
  have hhi : marchenkoPasturUpperEdge 1 = 4 := by rw [marchenkoPasturUpperEdge_def]; norm_num
  have hx_mem : 4 * Real.sin (φ / 2) ^ 2 ∈
      Ioo (marchenkoPasturLowerEdge 1) (marchenkoPasturUpperEdge 1) := by
    rw [hlo, hhi]; exact ⟨by positivity, by nlinarith⟩
  rw [marchenkoPasturDensity_of_mem_Ioo zero_lt_one hx_mem, hlo, hhi, sub_zero]
  have hrad : 4 * Real.sin (φ / 2) ^ 2 * (4 - 4 * Real.sin (φ / 2) ^ 2) =
      (4 * Real.sin (φ / 2) * Real.cos (φ / 2)) ^ 2 := by
    linear_combination -16 * Real.sin (φ / 2) ^ 2 * Real.sin_sq_add_cos_sq (φ / 2)
  rw [hrad, Real.sqrt_sq (by positivity),
    show Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (φ / 2),
    show 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 by
      have h := Real.cos_two_mul (φ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h; linarith]
  field_simp [hsin_pos.ne', Real.pi_ne_zero]

private lemma mp_one_interval_sub (h : ℝ → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∫ φ in (0 : ℝ)..α, h (4 * Real.sin (φ / 2) ^ 2) * (2 * Real.sin φ) =
      ∫ x in (0 : ℝ)..(4 * Real.sin (α / 2) ^ 2), h x := by
  let g : ℝ → ℝ := fun φ ↦ 4 * Real.sin (φ / 2) ^ 2
  have hg_eq : g = fun t ↦ 2 - 2 * Real.cos t := by
    ext t; dsimp only [g]
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
  have hg_deriv : ∀ φ, HasDerivAt g (2 * Real.sin φ) φ := fun φ ↦ by
    rw [hg_eq]; simpa using (((Real.hasDerivAt_cos φ).const_mul 2).const_sub 2)
  have hres := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := g)
    (f' := fun φ ↦ 2 * Real.sin φ) (g := h) (a := 0) (b := α)
    (by rw [hg_eq]; fun_prop) (fun φ _ ↦ hg_deriv φ)
    (fun φ hφ ↦ by
      rw [min_eq_left hα0, max_eq_right hα0] at hφ
      exact mul_nonneg zero_le_two (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2.le.trans hαπ⟩))
  simpa only [g, zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero, Function.comp_apply]
    using hres

private lemma mp_one_cdf_trig (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    cdf (marchenkoPasturMeasure 1) (4 * Real.sin (α / 2) ^ 2) = (α + Real.sin α) / Real.pi := by
  have := isProbabilityMeasure_marchenkoPasturMeasure zero_le_one
  have hcdf_int : cdf (marchenkoPasturMeasure 1) (4 * Real.sin (α / 2) ^ 2) =
      ∫ x in (0 : ℝ)..(4 * Real.sin (α / 2) ^ 2), marchenkoPasturDensity 1 x := by
    have hzero : ∫ t in Iic (0 : ℝ), marchenkoPasturDensity 1 t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        marchenkoPasturDensity_of_notMem_Ioo fun hmem ↦ by
          have : marchenkoPasturLowerEdge 1 = 0 := by simp [marchenkoPasturLowerEdge_def]
          linarith [hmem.1, Set.mem_Iic.mp ht]
    rw [cdf_eq_real, measureReal_def, marchenkoPasturMeasure_of_pos zero_lt_one, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show ENNReal.ofReal (max 0 (1 - (1 : ℝ)⁻¹)) = 0 by norm_num, zero_mul, zero_add,
      withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_marchenkoPasturDensity 1).integrableOn
        (ae_of_all _ (marchenkoPasturDensity_nonneg 1)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
        marchenkoPasturDensity_nonneg 1 t),
      ← Set.Iic_union_Ioc_eq_Iic (by positivity : (0 : ℝ) ≤ 4 * Real.sin (α / 2) ^ 2),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrable_marchenkoPasturDensity 1).integrableOn
        (integrable_marchenkoPasturDensity 1).integrableOn,
      hzero, zero_add, intervalIntegral.integral_of_le (by positivity)]
  rw [hcdf_int, ← mp_one_interval_sub (marchenkoPasturDensity 1) hα0 hαπ]
  have htrig : ∫ φ in (0 : ℝ)..α, marchenkoPasturDensity 1 (4 * Real.sin (φ / 2) ^ 2) *
        (2 * Real.sin φ) = ∫ φ in (0 : ℝ)..α, (1 + Real.cos φ) / Real.pi := by
    rw [intervalIntegral.integral_of_le hα0, intervalIntegral.integral_of_le hα0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦
      mp_one_density_trig_val hφ.1 (hφ.2.trans_le hαπ)
  rw [htrig, intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
    (Real.continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    integral_cos, sub_zero, mul_one, Real.sin_zero, sub_zero]

private lemma mp_one_first_moment_trig (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∫ x in Icc (0 : ℝ) (4 * Real.sin (α / 2) ^ 2), x * marchenkoPasturDensity 1 x =
      (α - Real.sin α * Real.cos α) / Real.pi := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    ← mp_one_interval_sub (fun x ↦ x * marchenkoPasturDensity 1 x) hα0 hαπ]
  have htrig : ∫ φ in (0 : ℝ)..α, (4 * Real.sin (φ / 2) ^ 2 *
        marchenkoPasturDensity 1 (4 * Real.sin (φ / 2) ^ 2)) * (2 * Real.sin φ) =
      ∫ φ in (0 : ℝ)..α, (2 * Real.sin φ ^ 2) / Real.pi := by
    rw [intervalIntegral.integral_of_le hα0, intervalIntegral.integral_of_le hα0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hval := mp_one_density_trig_val hφ.1 (hφ.2.trans_le hαπ)
    have hcos : 4 * Real.sin (φ / 2) ^ 2 = 2 * (1 - Real.cos φ) := by
      rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
    calc 4 * Real.sin (φ / 2) ^ 2 * marchenkoPasturDensity 1 (4 * Real.sin (φ / 2) ^ 2) *
            (2 * Real.sin φ)
        = 4 * Real.sin (φ / 2) ^ 2 * (marchenkoPasturDensity 1 (4 * Real.sin (φ / 2) ^ 2) *
            (2 * Real.sin φ)) := by ring
      _ = 2 * (1 - Real.cos φ) * ((1 + Real.cos φ) / Real.pi) := by rw [hval, hcos]
      _ = (2 * Real.sin φ ^ 2) / Real.pi := by
          linear_combination -(2 / Real.pi) * Real.sin_sq_add_cos_sq φ
  rw [htrig, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, mul_one, sub_zero]; ring

private lemma trig_ineq_unit_aspect {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    Real.pi ^ 2 * (α - Real.sin α * Real.cos α) ≤
      2 * (α + Real.sin α) * (Real.pi + α + Real.sin α) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα0, hαπ⟩
  rcases le_or_gt α (Real.pi / 2) with hhalf | hhalf
  · have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩
    have hlhs : α - Real.sin α * Real.cos α ≤ (2 / 3) * α ^ 3 := by
      have hprod : (α - α ^ 3 / 6) * (1 - α ^ 2 / 2) ≤ Real.sin α * Real.cos α := by
        rcases le_or_gt 0 (1 - α ^ 2 / 2) with h2 | h2
        · exact mul_le_mul (Real.sin_ge_sub_cube hα0) Real.one_sub_sq_div_two_le_cos h2 hsin_nn
        · exact (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) h2.le).trans
            (mul_nonneg hsin_nn hcos_nn)
      have h5 : 0 ≤ α ^ 5 / 12 := by positivity
      linarith [hprod, show (α - α ^ 3 / 6) * (1 - α ^ 2 / 2) =
        α - (2 / 3) * α ^ 3 + α ^ 5 / 12 by ring]
    have h1 : (1.6 : ℝ) * α ≤ α + Real.sin α := by
      have hsin_jord := Real.mul_le_sin hα0 hhalf
      have hc : (0.6 : ℝ) ≤ 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
      nlinarith
    have h2 : 2 * (1.6 * α) * (Real.pi + 1.6 * α) ≤
        2 * (α + Real.sin α) * (Real.pi + α + Real.sin α) := by
      linarith [mul_le_mul h1 (by linarith : Real.pi + 1.6 * α ≤ Real.pi + α + Real.sin α)
        (by linarith) (by linarith)]
    have hquad : (2 / 3 : ℝ) * 10 * α ^ 2 ≤ 2 * 1.6 * 3.14 + 2 * 1.6 ^ 2 * α := by
      have : α ^ 2 ≤ 1.575 * α := by nlinarith
      nlinarith
    have h3 : Real.pi ^ 2 * ((2 / 3) * α ^ 3) ≤ 2 * (1.6 * α) * (Real.pi + 1.6 * α) := by
      have hpi10 : Real.pi ^ 2 ≤ 10 := by nlinarith
      have h10 : Real.pi ^ 2 * ((2 / 3) * α ^ 2) ≤ (2 / 3 : ℝ) * 10 * α ^ 2 := by
        nlinarith [sq_nonneg α]
      have ha : Real.pi ^ 2 * ((2 / 3) * α ^ 3) ≤ ((2 / 3 : ℝ) * 10 * α ^ 2) * α := by
        linarith [mul_le_mul_of_nonneg_right h10 hα0]
      linarith [mul_le_mul_of_nonneg_right hquad hα0,
        show (2 * 1.6 * 3.14 + 2 * 1.6 ^ 2 * α) * α ≤ 2 * (1.6 * α) * (Real.pi + 1.6 * α) by
          nlinarith]
    linarith [mul_le_mul_of_nonneg_left hlhs (sq_nonneg Real.pi)]
  · have hsc : -Real.sin α * Real.cos α ≤ Real.sin α := by nlinarith [Real.neg_one_le_cos α]
    have hlhs : Real.pi ^ 2 * (α - Real.sin α * Real.cos α) ≤ Real.pi ^ 2 * (α + Real.sin α) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hrhs : Real.pi ^ 2 ≤ 2 * (Real.pi + α + Real.sin α) := by
      have hpi_sq_le : Real.pi ^ 2 < 9.93 := by nlinarith
      rcases le_or_gt α (3 * Real.pi / 4) with hq | hq
      · have hsin_q := Real.mul_le_sin (x := Real.pi - α) (by linarith) (by linarith)
        rw [Real.sin_pi_sub] at hsin_q
        have : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi - α) := by
          rw [show (2 / Real.pi) * (Real.pi - α) = 2 * (Real.pi - α) / Real.pi by ring,
            le_div_iff₀ Real.pi_pos]; linarith
        linarith
      · linarith
    calc Real.pi ^ 2 * (α - Real.sin α * Real.cos α)
        ≤ Real.pi ^ 2 * (α + Real.sin α) := hlhs
      _ ≤ (2 * (Real.pi + α + Real.sin α)) * (α + Real.sin α) :=
          mul_le_mul_of_nonneg_right hrhs (by linarith)
      _ = 2 * (α + Real.sin α) * (Real.pi + α + Real.sin α) := by ring

private lemma strictMonoOn_cdf_marchenkoPasturMeasure_one :
    StrictMonoOn (cdf (marchenkoPasturMeasure 1)) (Icc (0 : ℝ) 4) := by
  intro a ha b hb hab
  have hdiff : cdf (marchenkoPasturMeasure 1) b - cdf (marchenkoPasturMeasure 1) a =
      ∫ x in Ioo a b, marchenkoPasturDensity 1 x := by
    have h1 := one_sub_cdf_marchenkoPasturMeasure_eq zero_lt_one ha.1
    have h2 := one_sub_cdf_marchenkoPasturMeasure_eq zero_lt_one (ha.1.trans hab.le)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (integrable_marchenkoPasturDensity 1).integrableOn
      (integrable_marchenkoPasturDensity 1).integrableOn, integral_Ioc_eq_integral_Ioo] at h1
    linarith
  let c := (a + b) / 2; let δ := (b - a) / 4
  have hc_pos : 0 < c - δ := by dsimp only [c, δ]; linarith [ha.1]
  have hc_hi : c + δ < 4 := by dsimp only [c, δ]; linarith [hb.2]
  have hsub : Ioo (c - δ) (c + δ) ⊆ Ioo a b := fun x hx ↦
    ⟨by dsimp only [c, δ] at hx; linarith [hx.1], by dsimp only [c, δ] at hx; linarith [hx.2]⟩
  let m := Real.sqrt ((c - δ) * (4 - (c + δ))) / (2 * Real.pi * 4)
  have hm_pos : 0 < m := by
    have : 0 < (c - δ) * (4 - (c + δ)) := mul_pos hc_pos (by linarith)
    dsimp only [m]; positivity
  have hlb : ∀ x ∈ Ioo (c - δ) (c + δ), m ≤ marchenkoPasturDensity 1 x := fun x hx ↦ by
    have hlo : marchenkoPasturLowerEdge 1 = 0 := by simp [marchenkoPasturLowerEdge_def]
    have hhi : marchenkoPasturUpperEdge 1 = 4 := by rw [marchenkoPasturUpperEdge_def]; norm_num
    rw [marchenkoPasturDensity_of_mem_Ioo zero_lt_one (by rw [hlo, hhi]; exact
      ⟨hc_pos.trans hx.1, hx.2.trans hc_hi⟩), hlo, hhi, sub_zero]
    exact div_le_div₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (mul_le_mul hx.1.le (by linarith [hx.2]) (by linarith)
        (hc_pos.trans hx.1).le))
      (by have := hc_pos.trans hx.1; positivity)
      (by have : x ≤ 4 := (hx.2.trans hc_hi).le; nlinarith [Real.pi_pos])
  have hstep1 := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    (integrable_marchenkoPasturDensity 1).integrableOn measurableSet_Ioo hlb
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    show c + δ - (c - δ) = 2 * δ by ring, ENNReal.toReal_ofReal (by dsimp only [δ]; linarith)]
    at hstep1
  have hstep2 := setIntegral_mono_set (integrable_marchenkoPasturDensity 1).integrableOn
    (.of_forall (marchenkoPasturDensity_nonneg 1)) (.of_forall hsub)
  have h2δ : 0 < 2 * δ := by dsimp only [δ]; linarith
  linarith [mul_pos h2δ hm_pos]

/-- **Exact paper bound at square aspect ratio `γ = 1`** (`n = d`, `main.tex:1776`):
for `1 ≤ n`, `k ≤ n`, and `0 ≤ τ_sq ≤ Δ² / 4`,
`mpTrailingTail 1 τ_sq n k ≤ (Δ² / π) * (1 - k / n) * (n - k / 2)`. -/
theorem mpTrailingTail_le_unit_aspect {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {τ_sq Δ : ℝ}
    (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ Δ ^ 2 / 4) :
    mpTrailingTail 1 τ_sq n k ≤
      (Δ ^ 2 / Real.pi) * (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · have htail1 : mpTrailingTail 1 1 n 0 = (n : ℝ) := by
      rw [mpTrailingTail_def]; simp only [Nat.cast_zero, zero_div, sub_zero]
      have hcongr : ∫ s in Ioo (0 : ℝ) 1, (scaledMarchenkoPasturMeasure 1 1).quantile s =
          ∫ s in Ioo (0 : ℝ) 1, (marchenkoPasturMeasure 1).quantile s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [quantile_scaledMarchenkoPasturMeasure zero_le_one zero_le_one hs.1 hs.2, one_mul]
      have := isProbabilityMeasure_marchenkoPasturMeasure zero_le_one
      rw [hcongr, Measure.setIntegral_quantile_eq_integral (marchenkoPasturMeasure 1),
        integral_id_marchenkoPasturMeasure zero_le_one, mul_one]
    rw [mpTrailingTail_eq_mul_one zero_le_one hτ0 n 0, htail1]
    simp only [Nat.cast_zero, zero_div, sub_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hτ_le hn_pos.le).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg Δ) Real.pi_pos Real.pi_lt_four.le) hn_pos.le)
  · rcases eq_or_lt_of_le hk with rfl | hkn
    · rw [mpTrailingTail_def, div_self hn_pos.ne', sub_self]; simp
    · set u : ℝ := 1 - (k : ℝ) / (n : ℝ)
      have hu0 : 0 < u := by dsimp only [u]; rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hkn
      have hu1 : u < 1 := by dsimp only [u]; linarith [div_pos (Nat.cast_pos.mpr hk0) hn_pos]
      let f : ℝ → ℝ := fun α ↦ (α + Real.sin α) / Real.pi
      have hu_mem : u ∈ Icc (f 0) (f Real.pi) := by
        simp only [f, Real.sin_zero, add_zero, zero_div, Real.sin_pi, div_self Real.pi_ne_zero]
        exact ⟨hu0.le, hu1.le⟩
      obtain ⟨α, ⟨hα0, hαπ⟩, hα_eq⟩ :=
        intermediate_value_Icc Real.pi_pos.le (by fun_prop : Continuous f).continuousOn hu_mem
      have hq_eq : (scaledMarchenkoPasturMeasure 1 1).quantile u = 4 * Real.sin (α / 2) ^ 2 := by
        rw [quantile_scaledMarchenkoPasturMeasure zero_le_one zero_le_one hu0 hu1, one_mul]
        have := isProbabilityMeasure_marchenkoPasturMeasure zero_le_one
        have hsupp : ∀ᵐ y ∂marchenkoPasturMeasure 1, y ∈ Icc (0 : ℝ) 4 := by
          have h1 := ae_mem_Icc_marchenkoPasturMeasure 1
          rwa [show marchenkoPasturUpperEdge 1 = 4 by rw [marchenkoPasturUpperEdge_def]; norm_num]
            at h1
        have hcont1 := continuous_cdf_marchenkoPasturMeasure_of_le_one zero_lt_one le_rfl
        exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (marchenkoPasturMeasure 1)
          ordConnected_Icc hsupp hcont1 strictMonoOn_cdf_marchenkoPasturMeasure_one ⟨hu0, hu1⟩).mpr
          ⟨⟨by positivity, by nlinarith [Real.sin_sq_le_one (α / 2)]⟩,
            (mp_one_cdf_trig α hα0 hαπ).trans hα_eq⟩
      have htail1 : mpTrailingTail 1 1 n k =
          (n : ℝ) * ((α - Real.sin α * Real.cos α) / Real.pi) := by
        rw [mpTrailingTail_eq_integral_density zero_lt_one le_rfl zero_lt_one hk0 hkn]
        change (n : ℝ) * ∫ x in Icc (scaledMPLowerEdge 1 1)
            ((scaledMarchenkoPasturMeasure 1 1).quantile u), x * scaledMPDensity 1 1 x = _
        have hlo : scaledMPLowerEdge 1 1 = 0 := by
          simp [scaledMPLowerEdge_def, marchenkoPasturLowerEdge_def]
        have hdens : ∀ x, x * scaledMPDensity 1 1 x = x * marchenkoPasturDensity 1 x := fun _ ↦ by
          simp [scaledMPDensity_def]
        simp_rw [hlo, hq_eq, hdens]; rw [mp_one_first_moment_trig α hα0 hαπ]
      have htrig := trig_ineq_unit_aspect hα0 hαπ
      have hbound1 : mpTrailingTail 1 1 n k ≤ (4 / Real.pi) * u * ((n : ℝ) - (k : ℝ) / 2) := by
        rw [htail1, show (n : ℝ) - (k : ℝ) / 2 = (n : ℝ) * (1 + u) / 2 by
          dsimp only [u]; field_simp [hn_pos.ne']; ring]
        have hu_form : Real.pi * u = α + Real.sin α := by
          dsimp only [f] at hα_eq; field_simp [Real.pi_ne_zero] at hα_eq; linarith
        have hkey : (α - Real.sin α * Real.cos α) / Real.pi ≤
            (4 / Real.pi) * u * ((1 + u) / 2) := by
          rw [show (4 / Real.pi) * u * ((1 + u) / 2) =
              2 * (Real.pi * u) * (Real.pi + Real.pi * u) / Real.pi ^ 3 by
            field_simp [Real.pi_ne_zero]; ring,
            hu_form, div_le_div_iff₀ Real.pi_pos (pow_pos Real.pi_pos 3)]
          nlinarith [Real.pi_pos]
        calc (n : ℝ) * ((α - Real.sin α * Real.cos α) / Real.pi)
            ≤ (n : ℝ) * ((4 / Real.pi) * u * ((1 + u) / 2)) :=
              mul_le_mul_of_nonneg_left hkey hn_pos.le
          _ = (4 / Real.pi) * u * ((n : ℝ) * (1 + u) / 2) := by ring
      have hnn1 : 0 ≤ mpTrailingTail 1 1 n k := by
        rw [htail1]; refine mul_nonneg hn_pos.le (div_nonneg ?_ Real.pi_pos.le)
        nlinarith [Real.sin_le hα0, Real.cos_le_one α, Real.sin_nonneg_of_mem_Icc ⟨hα0, hαπ⟩]
      rw [mpTrailingTail_eq_mul_one zero_le_one hτ0 n k]
      calc τ_sq * mpTrailingTail 1 1 n k
          ≤ (Δ ^ 2 / 4) * ((4 / Real.pi) * u * ((n : ℝ) - (k : ℝ) / 2)) :=
            (mul_le_mul_of_nonneg_right hτ_le hnn1).trans
              (mul_le_mul_of_nonneg_left hbound1 (by positivity))
        _ = (Δ ^ 2 / Real.pi) * u * ((n : ℝ) - (k : ℝ) / 2) := by ring

/-- Squared-factor corollary at square aspect ratio `γ = 1` (`main.tex:577`):
`mpTrailingTail 1 τ_sq n k ≤ (Δ² / π) * n * (1 - k / (2 n))²`. -/
theorem mpTrailingTail_le_unit_aspect_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {τ_sq Δ : ℝ}
    (hτ0 : 0 ≤ τ_sq) (hτ_le : τ_sq ≤ Δ ^ 2 / 4) :
    mpTrailingTail 1 τ_sq n k ≤
      (Δ ^ 2 / Real.pi) * (n : ℝ) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (mpTrailingTail_le_unit_aspect hn hk hτ0 hτ_le).trans ?_
  have hdiff : (n : ℝ) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 -
      (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) =
      (k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
  have hle : (1 - (k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ) / 2) ≤
      (n : ℝ) * (1 - (k : ℝ) / (2 * (n : ℝ))) ^ 2 := by
    have hnn : 0 ≤ (k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) / (4 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by positivity)
    linarith
  linarith [mul_le_mul_of_nonneg_left hle (div_nonneg (sq_nonneg Δ) Real.pi_pos.le)]

/-- **Small-aspect-ratio counterexample** to the literal `(1 - k / n)`-factored Marchenko–Pastur
trailing-eigenvalue bound in Eq. `eq:MP_upper_bound_trailing_singular_values` (`main.tex:1776`):
at `n = 4, d = 400` (`γ = 1 / 100`), `k = 3`, `Δ = 2`, `τ_sq = 1`, the exact Marchenko–Pastur
trailing integral strictly exceeds `(Δ² / π) * (1 - k / n) * (n - k / 2)`. -/
theorem mpTrailingTail_gt_paper_bound_small_aspect :
    ((2 : ℝ) ^ 2 / Real.pi) * (1 - (3 : ℝ) / (4 : ℝ)) * ((4 : ℝ) - (3 : ℝ) / 2) <
      mpTrailingTail ((4 : ℝ) / (400 : ℝ)) 1 4 3 := by
  have hγ : (0 : ℝ) < (4 : ℝ) / (400 : ℝ) := by norm_num
  have := isProbabilityMeasure_marchenkoPasturMeasure hγ.le
  have hsupp := ae_mem_bulk_marchenkoPasturMeasure hγ.le (by norm_num)
  have hlo_val : marchenkoPasturLowerEdge ((4 : ℝ) / (400 : ℝ)) = 81 / 100 := by
    rw [marchenkoPasturLowerEdge_def, show Real.sqrt ((4 : ℝ) / (400 : ℝ)) = 1 / 10 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]; norm_num
  have hq_ge : ∀ s ∈ Ioo (0 : ℝ) (1 - (3 : ℝ) / (4 : ℝ)),
      (81 / 100 : ℝ) ≤ (scaledMarchenkoPasturMeasure ((4 : ℝ) / (400 : ℝ)) 1).quantile s := by
    intro s hs; have hs1 : s < 1 := by linarith [hs.2]
    rw [quantile_scaledMarchenkoPasturMeasure hγ.le zero_le_one hs.1 hs1, one_mul, ← hlo_val]
    exact (ordConnected_Icc.quantile_mem hsupp hs.1 hs1).1
  have hlhs_ge : (81 / 100 : ℝ) ≤ mpTrailingTail ((4 : ℝ) / (400 : ℝ)) 1 4 3 := by
    rw [mpTrailingTail_def]
    have hint_s : IntegrableOn (scaledMarchenkoPasturMeasure ((4 : ℝ) / (400 : ℝ)) 1).quantile
        (Ioo (0 : ℝ) (1 - (3 : ℝ) / (4 : ℝ))) volume :=
      (integrableOn_quantile_marchenkoPasturMeasure hγ.le (by norm_num)).congr_fun
        (fun s hs ↦ by
          rw [quantile_scaledMarchenkoPasturMeasure hγ.le zero_le_one hs.1 (by linarith [hs.2]),
            one_mul]) measurableSet_Ioo
    have hmono := setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      hint_s measurableSet_Ioo hq_ge
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      show 1 - (3 : ℝ) / (4 : ℝ) - 0 = 1 / 4 by norm_num,
      ENNReal.toReal_ofReal (by norm_num)] at hmono
    push_cast; linarith
  have hrhs_lt : ((2 : ℝ) ^ 2 / Real.pi) * (1 - (3 : ℝ) / (4 : ℝ)) * ((4 : ℝ) - (3 : ℝ) / 2) <
      81 / 100 := by
    rw [show ((2 : ℝ) ^ 2 / Real.pi) * (1 - (3 : ℝ) / (4 : ℝ)) * ((4 : ℝ) - (3 : ℝ) / 2) =
        5 / (2 * Real.pi) by ring, div_lt_iff₀ (by positivity)]
    linarith [Real.pi_gt_d2]
  exact hrhs_lt.trans_le hlhs_ge

end Papers.arxiv_2405_18886
