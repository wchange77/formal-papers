module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Tian, Misha E. Kilmer, Eric Miller,
   Abani Patra, "Tensor BM-Decomposition for Compression and Analysis of Video Data",
   arXiv:2306.09201 (v1), https://arxiv.org/abs/2306.09201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2306_09201.RegularizedSubproblems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Kurdyka–Łojasiewicz Convergence of Regularized BMD-ALS

This module formalizes the global convergence analysis of the Tikhonov-regularized BMD alternating
least-squares (ALS) algorithm from Supplement Section 1.1 (`rals_convergence.tex`) and Section 8 of
Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra, *Tensor BM-Decomposition for Compression
and Analysis of Video Data* (`arXiv:2306.09201v1`), proving sufficient decrease, iterate
boundedness, semialgebraic Kurdyka–Łojasiewicz regularity, gradient/subdifferential relative error,
and finite-length global convergence to a critical point from any initial guess, together with an
intended-domain `3 × 3 × 3` surveillance video witness. All results are proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2306_09201.regDecreaseConst`,
  `Papers.arxiv_2306_09201.regBmdObj_regUpdateB_le_sub`,
  `Papers.arxiv_2306_09201.regBmdObj_regUpdateC_le_sub`,
  `Papers.arxiv_2306_09201.regBmdObj_regUpdateA_le_sub`,
  `Papers.arxiv_2306_09201.regAlsIterParam_sufficient_decrease`,
  `Papers.arxiv_2306_09201.regAlsIterParam_isBounded`: single-block quadratic decrease bounds,
  full-sweep sufficient decrease, square-summable step differences, and coercive iterate
  boundedness.
- `Papers.arxiv_2306_09201.regIdxA`, `Papers.arxiv_2306_09201.regIdxB`,
  `Papers.arxiv_2306_09201.regIdxC`, `Papers.arxiv_2306_09201.regParamPoly`,
  `Papers.arxiv_2306_09201.contDiff_regParamObj`,
  `Papers.arxiv_2306_09201.isSubdiffKLFun_regParamObj`: polynomial representation, smoothness,
  and subdifferential Kurdyka–Łojasiewicz property of `regParamObj`.
- `Papers.arxiv_2306_09201.regAlsIterParam_relative_error`,
  `Papers.arxiv_2306_09201.regAlsIterParam_converges_to_critical_point`: relative error bound on
  the gradient and limiting subdifferential and global finite-length convergence to a critical
  point.
- `Papers.arxiv_2306_09201.benchmarkVideoTensor`,
  `Papers.arxiv_2306_09201.bmRank_benchmarkVideoTensor`,
  `Papers.arxiv_2306_09201.exists_intended_domain_regAlsIterParam_convergence`: exact BM-rank-`2`
  `3 × 3 × 3` synthetic surveillance video witness instantiating the global convergence theorem
  with `lam = ![1 / 100, 1]` and `β = γ = 1`.

## Source correspondence

- `rals_convergence.tex`, lines 56–101 (Supplement Section 1.1, single-block decrease lemma,
  Theorem `\label{thm:decrease}`, and boundedness remark): `regBmdObj_regUpdateB_le_sub`,
  `regBmdObj_regUpdateC_le_sub`, `regBmdObj_regUpdateA_le_sub`,
  `regAlsIterParam_sufficient_decrease`, and `regAlsIterParam_isBounded`.
- `rals_convergence.tex`, lines 103–145 (Supplement Section 1.1, Theorem `\label{thm:re_cond}`,
  KL property of polynomial `Ψ`, and global critical-point convergence theorem): `regParamPoly`,
  `isSubdiffKLFun_regParamObj`, `regAlsIterParam_relative_error`, and
  `regAlsIterParam_converges_to_critical_point`.
- `bmp_paper.tex`, lines 538–539 (Section 8 regularization weights `λ₁ = 0.01`, `λ_t = 1`,
  `β = γ = 1`): `benchmarkVideoTensor`, `bmRank_benchmarkVideoTensor`, and
  `exists_intended_domain_regAlsIterParam_convergence`.

## Formalization Notes

All convergence theorems in this module assume strictly positive regularization weights
`(∀ t, 0 < lam t)`, `0 < β`, `0 < γ` so that the strong-convexity modulus `regDecreaseConst lam β γ`
is strictly positive; see `RegularizedSubproblems.lean` and `README.md#formalization-notes` for
the `λ₁ = 0` counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open Filter Set Topology
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

/-! ### Sufficient Decrease, Boundedness, Relative Error, and KL Convergence -/

section Convergence

/-- Uniform full-sweep quadratic decrease constant
`min (regMinSq lam / 2) (min (β ^ 2 / 2) (γ ^ 2 / 2))`. -/
noncomputable def regDecreaseConst {ℓ : ℕ} (lam : Fin ℓ → ℝ) (β γ : ℝ) : ℝ :=
  min (regMinSq lam / 2) (min (β ^ 2 / 2) (γ ^ 2 / 2))
/-- Definitional formula for `regDecreaseConst`. -/
theorem regDecreaseConst_def {ℓ : ℕ} (lam : Fin ℓ → ℝ) (β γ : ℝ) :
    regDecreaseConst lam β γ = min (regMinSq lam / 2) (min (β ^ 2 / 2) (γ ^ 2 / 2)) := rfl
/-- Strict positivity of `regDecreaseConst lam β γ` under `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`. -/
theorem regDecreaseConst_pos {ℓ : ℕ} {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) : 0 < regDecreaseConst lam β γ :=
  lt_min (half_pos (regMinSq_pos hlam))
    (lt_min (half_pos (sq_pos_of_pos hβ)) (half_pos (sq_pos_of_pos hγ)))

private lemma regDecreaseConst_le_A {ℓ : ℕ} (lam : Fin ℓ → ℝ) (β γ : ℝ) :
    regDecreaseConst lam β γ ≤ regMinSq lam / 2 := min_le_left _ _
private lemma regDecreaseConst_le_B {ℓ : ℕ} (lam : Fin ℓ → ℝ) (β γ : ℝ) :
    regDecreaseConst lam β γ ≤ β ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
private lemma regDecreaseConst_le_C {ℓ : ℕ} (lam : Fin ℓ → ℝ) (β γ : ℝ) :
    regDecreaseConst lam β γ ≤ γ ^ 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)

/-- Single-block quadratic sufficient decrease for updating `B` when `0 < β`. -/
theorem regBmdObj_regUpdateB_le_sub {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    {β : ℝ} (hβ : 0 < β) (γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : (β ^ 2 / 2) * frobNormSq3 (B - regUpdateB T β A C) ≤
      regBmdObj T lam β γ A B C - regBmdObj T lam β γ A (regUpdateB T β A C) C := by
  rw [regBmdObj_sub_regUpdateB_eq T lam hβ γ A B C]
  exact le_add_of_nonneg_left (frobNormSq3_nonneg _)

/-- Single-block quadratic sufficient decrease for updating `C` when `0 < γ`. -/
theorem regBmdObj_regUpdateC_le_sub {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β : ℝ) {γ : ℝ} (hγ : 0 < γ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : (γ ^ 2 / 2) * frobNormSq3 (C - regUpdateC T γ A B) ≤
      regBmdObj T lam β γ A B C - regBmdObj T lam β γ A B (regUpdateC T γ A B) := by
  rw [regBmdObj_sub_regUpdateC_eq T lam β hγ A B C]
  exact le_add_of_nonneg_left (frobNormSq3_nonneg _)

/-- Single-block quadratic sufficient decrease for updating `A` when `∀ t, 0 < lam t`. -/
theorem regBmdObj_regUpdateA_le_sub {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) (β γ : ℝ) (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) : (regMinSq lam / 2) * frobNormSq3 (A - regUpdateA T lam B C) ≤
      regBmdObj T lam β γ A B C - regBmdObj T lam β γ (regUpdateA T lam B C) B C := by
  rw [regBmdObj_sub_regUpdateA_eq T hlam β γ A B C]
  linarith [frobNormSq3_nonneg (bmp (A - regUpdateA T lam B C) B C),
    regMinSq_mul_frobNormSq3_le_regOpA lam (A - regUpdateA T lam B C)]

private lemma regDecreaseConst_step {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω : RegParamSpace m p n ℓ) : regDecreaseConst lam β γ * ‖ω - regAlsStepParam T lam β γ ω‖ ^ 2 ≤
      regParamObj T lam β γ ω - regParamObj T lam β γ (regAlsStepParam T lam β γ ω) := by
  set A := regUnpackA ω; set B := regUnpackB ω; set C := regUnpackC ω
  set B' := regUpdateB T β A C; set C' := regUpdateC T γ A B'; set A' := regUpdateA T lam B' C'
  rw [norm_sub_sq_regUnpack, regAlsStepParam_def, regParamObj_def]; dsimp only
  rw [regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack, regParamObj_regPack]
  linarith [regBmdObj_regUpdateB_le_sub T lam hβ γ A B C,
    regBmdObj_regUpdateC_le_sub T lam β hγ A B' C, regBmdObj_regUpdateA_le_sub T hlam β γ A B' C',
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_A lam β γ) (frobNormSq3_nonneg (A - A')),
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_B lam β γ) (frobNormSq3_nonneg (B - B')),
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_C lam β γ) (frobNormSq3_nonneg (C - C'))]

/-- Full-sweep sufficient decrease and square-summable step differences for regularized BMD-ALS
under strictly positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`. -/
theorem regAlsIterParam_sufficient_decrease {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) :
    let ω := regAlsIterParam T lam β γ ω₀
    ∃ ρ > 0, (∀ k, regParamObj T lam β γ (ω k) - regParamObj T lam β γ (ω (k + 1)) ≥
        ρ * ‖ω k - ω (k + 1)‖ ^ 2) ∧ Summable (fun k ↦ ‖ω k - ω (k + 1)‖ ^ 2) := by
  intro ω; have hρ := regDecreaseConst_pos hlam hβ hγ
  refine ⟨regDecreaseConst lam β γ, hρ, fun k ↦ regDecreaseConst_step T hlam hβ hγ (ω k), ?_⟩
  refine summable_of_sum_range_le (c := regParamObj T lam β γ ω₀ / regDecreaseConst lam β γ)
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have htel : ∑ k ∈ Finset.range N, (regParamObj T lam β γ (ω k) -
      regParamObj T lam β γ (ω (k + 1))) = regParamObj T lam β γ ω₀ - regParamObj T lam β γ (ω N) :=
    by induction N with | zero => simp [ω] | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hle_sum : ∑ k ∈ Finset.range N, regDecreaseConst lam β γ * ‖ω k - ω (k + 1)‖ ^ 2 ≤
      regParamObj T lam β γ ω₀ := by
    calc _ ≤ ∑ k ∈ Finset.range N,
            (regParamObj T lam β γ (ω k) - regParamObj T lam β γ (ω (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ regDecreaseConst_step T hlam hβ hγ (ω k)
      _ = regParamObj T lam β γ ω₀ - regParamObj T lam β γ (ω N) := htel
      _ ≤ regParamObj T lam β γ ω₀ := by linarith [regParamObj_nonneg T lam β γ (ω N)]
  rw [← Finset.mul_sum] at hle_sum; exact (le_div_iff₀' hρ).mpr hle_sum

private lemma regDecreaseConst_mul_norm_sq_le_regParamObj {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    (lam : Fin ℓ → ℝ) (β γ : ℝ) (ω : RegParamSpace m p n ℓ) :
    regDecreaseConst lam β γ * ‖ω‖ ^ 2 ≤ regParamObj T lam β γ ω := by
  have hnorm : ‖ω‖ ^ 2 = frobNormSq3 (regUnpackA ω) + frobNormSq3 (regUnpackB ω) +
      frobNormSq3 (regUnpackC ω) := by
    conv_lhs => rw [← regPack_regUnpack ω]; exact norm_regPack_sq _ _ _
  have hB : ‖WithLp.toLp 2 (regOpB m p ℓ β *ᵥ tvec (regUnpackB ω))‖ ^ 2 =
      β ^ 2 * frobNormSq3 (regUnpackB ω) := by
    rw [regOpB_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← tvecEuclidean_def, norm_tvecEuclidean_sq]
  have hC : ‖WithLp.toLp 2 (regOpC p n ℓ γ *ᵥ tvec (transpose3 (regUnpackC ω)))‖ ^ 2 =
      γ ^ 2 * frobNormSq3 (regUnpackC ω) := by
    rw [regOpC_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← tvecEuclidean_def, norm_tvecEuclidean_sq, frobNormSq3_transpose3]
  rw [hnorm, regParamObj_def, regBmdObj_def]
  linarith [frobNormSq3_nonneg (T - bmp (regUnpackA ω) (regUnpackB ω) (regUnpackC ω)),
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_A lam β γ) (frobNormSq3_nonneg (regUnpackA ω)),
    regMinSq_mul_frobNormSq3_le_regOpA lam (regUnpackA ω),
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_B lam β γ) (frobNormSq3_nonneg (regUnpackB ω)),
    mul_le_mul_of_nonneg_right (regDecreaseConst_le_C lam β γ) (frobNormSq3_nonneg (regUnpackC ω))]

private lemma regParamObj_regAlsIterParam_anti {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) :
    Antitone (fun k ↦ regParamObj T lam β γ (regAlsIterParam T lam β γ ω₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h := regDecreaseConst_step T hlam hβ hγ (regAlsIterParam T lam β γ ω₀ k)
    have hnn : 0 ≤ regDecreaseConst lam β γ *
        ‖regAlsIterParam T lam β γ ω₀ k - regAlsIterParam T lam β γ ω₀ (k + 1)‖ ^ 2 :=
      mul_nonneg (regDecreaseConst_pos hlam hβ hγ).le (sq_nonneg _)
    simp only [regAlsIterParam_succ] at hnn ⊢; linarith

/-- Under strictly positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`, the
regularized BMD-ALS iterate sequence `regAlsIterParam T lam β γ ω₀` is bounded in `RegParamSpace`.
-/
theorem regAlsIterParam_isBounded {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) {lam : Fin ℓ → ℝ}
    (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) : Bornology.IsBounded (Set.range (regAlsIterParam T lam β γ ω₀)) :=
  isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (regParamObj T lam β γ ω₀ / regDecreaseConst lam β γ),
    by rintro _ ⟨k, rfl⟩
       have h1 := regDecreaseConst_mul_norm_sq_le_regParamObj T lam β γ
         (regAlsIterParam T lam β γ ω₀ k)
       have h2 := regParamObj_regAlsIterParam_anti T hlam hβ hγ ω₀ (Nat.zero_le k)
       dsimp only at h2; rw [regAlsIterParam_zero] at h2
       exact Real.le_sqrt_of_sq_le
         ((le_div_iff₀' (regDecreaseConst_pos hlam hβ hγ)).mpr (h1.trans h2))⟩

/-- Linear coordinate index of `A i t k` inside `RegParamSpace m p n ℓ`. -/
def regIdxA {m p n ℓ : ℕ} (i : Fin m) (t : Fin ℓ) (k : Fin n) :
    Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ) :=
  Fin.castAdd (p * n * ℓ) (Fin.castAdd (m * p * ℓ) (rowMajor3Equiv n m ℓ ((k, i), t)))
/-- Linear coordinate index of `B i j t` inside `RegParamSpace m p n ℓ`. -/
def regIdxB {m p n ℓ : ℕ} (i : Fin m) (j : Fin p) (t : Fin ℓ) :
    Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ) :=
  Fin.castAdd (p * n * ℓ) (Fin.natAdd (n * m * ℓ) (rowMajor3Equiv m p ℓ ((i, j), t)))
/-- Linear coordinate index of `C t j k` inside `RegParamSpace m p n ℓ`. -/
def regIdxC {m p n ℓ : ℕ} (t : Fin ℓ) (j : Fin p) (k : Fin n) :
    Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ) :=
  Fin.natAdd (n * m * ℓ + m * p * ℓ) (rowMajor3Equiv p n ℓ ((j, k), t))

private lemma regParamObj_eq_coordSum {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) (ω : RegParamSpace m p n ℓ) : regParamObj T lam β γ ω =
      (∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n,
        (T i j k - ∑ t : Fin ℓ, ω (regIdxA i t k) * ω (regIdxB i j t) * ω (regIdxC t j k)) ^ 2) +
      (1 / 2) * ((∑ k : Fin n, ∑ i : Fin m, ∑ t : Fin ℓ, (lam t * ω (regIdxA i t k)) ^ 2) +
        (∑ i : Fin m, ∑ j : Fin p, ∑ t : Fin ℓ, (β * ω (regIdxB i j t)) ^ 2) +
        (∑ j : Fin p, ∑ k : Fin n, ∑ t : Fin ℓ, (γ * ω (regIdxC t j k)) ^ 2)) := by
  rw [regParamObj_def, regBmdObj_def]; congr 1
  · rw [frobNormSq3_def]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, bmp_apply]
    rw [regUnpackA_def, regUnpackB_def, regUnpackC_def]; rfl
  · congr 1; congr 1
    · congr 1
      · rw [norm_regOpA_mulVec_tvec_sq]; refine Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [WithLp.ofLp_toLp, regDiagMat_def, Matrix.mulVec_diagonal, regUnpackA_def]; rfl
      · rw [regOpB_def, norm_smul_one_mulVec_tvec_sq]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.one_mulVec, regUnpackB_def]; rfl
    · rw [regOpC_def, norm_smul_one_mulVec_tvec_sq]; refine Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.one_mulVec, regUnpackC_def]; rfl

/-- Multivariate polynomial representing `regParamObj T lam β γ` in coordinates. -/
noncomputable def regParamPoly {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) : MvPolynomial (Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ)) ℝ :=
  (∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, (MvPolynomial.C (T i j k) -
    ∑ t : Fin ℓ, MvPolynomial.X (regIdxA i t k) * MvPolynomial.X (regIdxB i j t) *
      MvPolynomial.X (regIdxC t j k)) ^ 2) + MvPolynomial.C (1 / 2 : ℝ) *
    ((∑ k : Fin n, ∑ i : Fin m, ∑ t : Fin ℓ,
        (MvPolynomial.C (lam t) * MvPolynomial.X (regIdxA i t k)) ^ 2) +
      (∑ i : Fin m, ∑ j : Fin p, ∑ t : Fin ℓ,
        (MvPolynomial.C β * MvPolynomial.X (regIdxB i j t)) ^ 2) +
      (∑ j : Fin p, ∑ k : Fin n, ∑ t : Fin ℓ,
        (MvPolynomial.C γ * MvPolynomial.X (regIdxC t j k)) ^ 2))

/-- Evaluating `regParamPoly T lam β γ` at `ω.ofLp` recovers `regParamObj T lam β γ ω`. -/
theorem eval_regParamPoly {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ) (β γ : ℝ)
    (ω : RegParamSpace m p n ℓ) :
    MvPolynomial.eval ω.ofLp (regParamPoly T lam β γ) = regParamObj T lam β γ ω := by
  rw [regParamObj_eq_coordSum, regParamPoly]
  simp only [map_add, map_mul, map_sub, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Smoothness (`C^∞`) of `regParamObj T lam β γ` on `RegParamSpace m p n ℓ`. -/
theorem contDiff_regParamObj {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) : ContDiff ℝ ⊤ (regParamObj T lam β γ) := by
  have hcoord : ∀ idx : Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ),
      ContDiff ℝ ⊤ (fun ω : RegParamSpace m p n ℓ ↦ ω idx) := fun idx ↦ by
    simpa [PiLp.proj_apply] using (PiLp.proj 2
      (fun _ : Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ) ↦ ℝ) idx :
        RegParamSpace m p n ℓ →L[ℝ] ℝ).contDiff
  rw [show regParamObj T lam β γ = fun ω ↦
      (∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n,
        (T i j k - ∑ t : Fin ℓ, ω (regIdxA i t k) * ω (regIdxB i j t) * ω (regIdxC t j k)) ^ 2) +
      (1 / 2) * ((∑ k : Fin n, ∑ i : Fin m, ∑ t : Fin ℓ, (lam t * ω (regIdxA i t k)) ^ 2) +
        (∑ i : Fin m, ∑ j : Fin p, ∑ t : Fin ℓ, (β * ω (regIdxB i j t)) ^ 2) +
        (∑ j : Fin p, ∑ k : Fin n, ∑ t : Fin ℓ, (γ * ω (regIdxC t j k)) ^ 2)) from
    funext (regParamObj_eq_coordSum T lam β γ)]; fun_prop

/-- The regularized BMD objective `x ↦ (regParamObj T lam β γ x : EReal)` satisfies the
subdifferential Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_regParamObj {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ) (lam : Fin ℓ → ℝ)
    (β γ : ℝ) : VariationalAnalysis.IsSubdiffKLFun
      (fun x : RegParamSpace m p n ℓ ↦ (regParamObj T lam β γ x : EReal)) := by
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    ((PiLp.continuousLinearEquiv 2 ℝ _).symm :
      (Fin (n * m * ℓ + m * p * ℓ + p * n * ℓ) → ℝ) ≃L[ℝ] RegParamSpace m p n ℓ) ?_
  convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (regParamPoly T lam β γ) using 1
  ext x; change ((regParamObj T lam β γ (WithLp.toLp 2 x) : ℝ) : EReal) = _
  rw [← eval_regParamPoly]

private noncomputable def packACLM (m p n ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (n * m * ℓ)) →L[ℝ] RegParamSpace m p n ℓ :=
  ({ toFun := fun a ↦ regPack (transpose3 (tfold n m ℓ a.ofLp)) 0 0
     map_add' := fun _ _ ↦ by simp only [← regPack_add, add_zero]; rfl
     map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← regPack_smul, smul_zero]; rfl } :
    EuclideanSpace ℝ (Fin (n * m * ℓ)) →ₗ[ℝ] RegParamSpace m p n ℓ).toContinuousLinearMap
private noncomputable def packBCLM (m p n ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (m * p * ℓ)) →L[ℝ] RegParamSpace m p n ℓ :=
  ({ toFun := fun b ↦ regPack 0 (tfold m p ℓ b.ofLp) 0
     map_add' := fun _ _ ↦ by simp only [← regPack_add, add_zero]; rfl
     map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← regPack_smul, smul_zero]; rfl } :
    EuclideanSpace ℝ (Fin (m * p * ℓ)) →ₗ[ℝ] RegParamSpace m p n ℓ).toContinuousLinearMap
private noncomputable def packCCLM (m p n ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (p * n * ℓ)) →L[ℝ] RegParamSpace m p n ℓ :=
  ({ toFun := fun c ↦ regPack 0 0 (transpose3Sq (tfold p n ℓ c.ofLp))
     map_add' := fun _ _ ↦ by simp only [← regPack_add, add_zero]; rfl
     map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← regPack_smul, smul_zero]; rfl } :
    EuclideanSpace ℝ (Fin (p * n * ℓ)) →ₗ[ℝ] RegParamSpace m p n ℓ).toContinuousLinearMap
private lemma packACLM_apply {m p n ℓ : ℕ} (a) :
    packACLM m p n ℓ a = regPack (transpose3 (tfold n m ℓ a.ofLp)) 0 0 := rfl
private lemma packBCLM_apply {m p n ℓ : ℕ} (b) :
    packBCLM m p n ℓ b = regPack 0 (tfold m p ℓ b.ofLp) 0 := rfl
private lemma packCCLM_apply {m p n ℓ : ℕ} (c) :
    packCCLM m p n ℓ c = regPack 0 0 (transpose3Sq (tfold p n ℓ c.ofLp)) := rfl

private lemma fderiv_comp_zero_of_isMin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : Differentiable ℝ f)
    (ι : F →L[ℝ] E) {u p : E} {x₀ : F} (hp : u + ι x₀ = p)
    (hmin : ∀ x : F, f p ≤ f (u + ι x)) : (fderiv ℝ f p).comp ι = 0 := by
  subst hp; exact IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hmin)
    ((hf (u + ι x₀)).hasFDerivAt.comp x₀ (ι.hasFDerivAt.const_add u))

/-- Relative error bound for regularized BMD-ALS: under `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`, there
exists `ν > 0` such that `‖∇Ψ(ω^{k+1})‖ ≤ ν * ‖ω^k - ω^{k+1}‖` (and similarly in the limiting
subdifferential) at every iteration `k : ℕ`. -/
theorem regAlsIterParam_relative_error {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) :
    let ω := regAlsIterParam T lam β γ ω₀
    ∃ ν > 0, ∀ k : ℕ, ‖gradient (regParamObj T lam β γ) (ω (k + 1))‖ ≤ ν * ‖ω k - ω (k + 1)‖ ∧
      ∃ η ∈ VariationalAnalysis.limitingSubdiff
          (fun x : RegParamSpace m p n ℓ ↦ (regParamObj T lam β γ x : EReal)) (ω (k + 1)),
        ‖η‖ ≤ ν * ‖ω k - ω (k + 1)‖ := by
  intro ω; let ρ := regDecreaseConst lam β γ; have hρ := regDecreaseConst_pos hlam hβ hγ
  let R := Real.sqrt (regParamObj T lam β γ ω₀ / ρ)
  have hmem_ball : ∀ x : RegParamSpace m p n ℓ,
      regParamObj T lam β γ x ≤ regParamObj T lam β γ ω₀ → x ∈ Metric.closedBall 0 R :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le
        ((le_div_iff₀' hρ).mpr ((regDecreaseConst_mul_norm_sq_le_regParamObj T lam β γ x).trans hx))
  have hcd := contDiff_regParamObj T lam β γ; have hdiff_obj := hcd.differentiable (by simp)
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ (regParamObj T lam β γ)) := (contDiff_succ_iff_fderiv.mp
    (hcd.of_le le_top : ContDiff ℝ ((1 : ℕ∞) + 1 : ℕ∞) (regParamObj T lam β γ))).2.2
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : RegParamSpace m p n ℓ) R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (Real.sqrt_nonneg _))
    (hcd1.continuous_fderiv (by simp)).norm.continuousOn
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ (regParamObj T lam β γ)) x_max‖
  have hlip : ∀ x ∈ Metric.closedBall (0 : RegParamSpace m p n ℓ) R,
      ∀ y ∈ Metric.closedBall (0 : RegParamSpace m p n ℓ) R,
      ‖fderiv ℝ (regParamObj T lam β γ) y - fderiv ℝ (regParamObj T lam β γ) x‖ ≤ M * ‖y - x‖ :=
    fun x hx y hy ↦
      (convex_closedBall (0 : RegParamSpace m p n ℓ) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hcd1.differentiable (by simp) z) (fun z hz ↦ hx_max hz) hx hy
  refine ⟨2 * M + 1, by linarith [norm_nonneg (fderiv ℝ (fderiv ℝ (regParamObj T lam β γ)) x_max)],
    fun k ↦ ?_⟩
  let Ak := regUnpackA (ω k); let Bk := regUnpackB (ω k); let Ck := regUnpackC (ω k)
  let Ak1 := regUnpackA (ω (k + 1)); let Bk1 := regUnpackB (ω (k + 1))
  let Ck1 := regUnpackC (ω (k + 1)); let ωBk := regPack Ak Bk1 Ck; let ωCk := regPack Ak Bk1 Ck1
  obtain ⟨hBmin, hCmin, hAmin⟩ :=
    (isRegAlsSeq_iff.mp (isRegAlsSeq_regAlsIterParam T hlam hβ hγ ω₀)) k
  have hobj_B : regParamObj T lam β γ ωBk ≤ regParamObj T lam β γ ω₀ :=
    (regParamObj_regPack T lam β γ Ak Bk1 Ck ▸ hBmin Bk).trans (by
      rw [← regParamObj_def]; simpa [ω] using
        regParamObj_regAlsIterParam_anti T hlam hβ hγ ω₀ (Nat.zero_le k))
  have hobj_C : regParamObj T lam β γ ωCk ≤ regParamObj T lam β γ ω₀ := by
    dsimp only [ωCk, ωBk] at hobj_B ⊢; rw [regParamObj_regPack] at hobj_B ⊢
    exact (hCmin Ck).trans hobj_B
  have hmk1 := hmem_ball (ω (k + 1)) (by
    simpa [ω] using regParamObj_regAlsIterParam_anti T hlam hβ hγ ω₀ (Nat.zero_le (k + 1)))
  have hcompA := fderiv_comp_zero_of_isMin hdiff_obj (packACLM m p n ℓ) (p := ω (k + 1))
    (u := regPack 0 Bk1 Ck1) (x₀ := WithLp.toLp 2 (tvec (transpose3Sq Ak1))) (by
      rw [packACLM_apply, tfold_tvec, transpose3_transpose3Sq, ← regPack_add]
      simp only [zero_add, add_zero]; exact regPack_regUnpack (ω (k + 1))) fun a ↦ by
        rw [packACLM_apply, ← regPack_add, zero_add, add_zero, add_zero, regParamObj_regPack,
          regParamObj_def]; exact hAmin _
  have hcompB := fderiv_comp_zero_of_isMin hdiff_obj (packBCLM m p n ℓ) (p := ωBk)
    (u := regPack Ak 0 Ck) (x₀ := WithLp.toLp 2 (tvec Bk1)) (by
      rw [packBCLM_apply, tfold_tvec, ← regPack_add]; simp only [add_zero, zero_add]; rfl)
    fun b ↦ by rw [packBCLM_apply, ← regPack_add, add_zero, zero_add, add_zero,
      regParamObj_regPack, regParamObj_regPack]; exact hBmin _
  have hcompC := fderiv_comp_zero_of_isMin hdiff_obj (packCCLM m p n ℓ) (p := ωCk)
    (u := regPack Ak Bk1 0) (x₀ := WithLp.toLp 2 (tvec (transpose3 Ck1))) (by
      rw [packCCLM_apply, tfold_tvec, transpose3Sq_transpose3, ← regPack_add]
      simp only [add_zero, zero_add]; rfl) fun c ↦ by rw [packCCLM_apply, ← regPack_add,
        add_zero, add_zero, zero_add, regParamObj_regPack, regParamObj_regPack]; exact hCmin _
  have hsym : ∀ {d₁ d₂ d₃ : ℕ} (X Y : Tensor3 d₁ d₂ d₃ ℝ),
      frobNormSq3 (X - Y) = frobNormSq3 (Y - X) := fun X Y ↦ by rw [← frobNormSq3_neg, neg_sub]
  have hdistB : ‖ω (k + 1) - ωBk‖ ≤ ‖ω k - ω (k + 1)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sub_sq_regUnpack, norm_sub_sq_regUnpack]; dsimp only [ωBk, Ak, Bk, Ck, Ak1, Bk1, Ck1]
      simp only [regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack, sub_self,
        frobNormSq3_zero, add_zero]
      rw [hsym (regUnpackA (ω (k + 1))), hsym (regUnpackC (ω (k + 1)))]
      linarith [frobNormSq3_nonneg (Bk - Bk1)]
  have hdistC : ‖ω (k + 1) - ωCk‖ ≤ ‖ω k - ω (k + 1)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sub_sq_regUnpack, norm_sub_sq_regUnpack]; dsimp only [ωCk, Ak, Bk, Ck, Ak1, Bk1, Ck1]
      simp only [regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack, sub_self,
        frobNormSq3_zero, add_zero]
      rw [hsym (regUnpackA (ω (k + 1)))]
      linarith [frobNormSq3_nonneg (Bk - Bk1), frobNormSq3_nonneg (Ck - Ck1)]
  set φ := fderiv ℝ (regParamObj T lam β γ) (ω (k + 1))
  set φB := fderiv ℝ (regParamObj T lam β γ) ωBk; set φC := fderiv ℝ (regParamObj T lam β γ) ωCk
  have hφ_bound : ‖φ‖ ≤ (2 * M + 1) * ‖ω k - ω (k + 1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith [norm_nonneg (fderiv ℝ
      (fderiv ℝ (regParamObj T lam β γ)) x_max)]) (norm_nonneg _)) fun v ↦ ?_
    let pA : EuclideanSpace ℝ (Fin (n * m * ℓ)) :=
      WithLp.toLp 2 (tvec (transpose3Sq (regUnpackA v)))
    let pB : EuclideanSpace ℝ (Fin (m * p * ℓ)) := WithLp.toLp 2 (tvec (regUnpackB v))
    let pC : EuclideanSpace ℝ (Fin (p * n * ℓ)) :=
      WithLp.toLp 2 (tvec (transpose3 (regUnpackC v)))
    have hιA : packACLM m p n ℓ pA = regPack (regUnpackA v) 0 0 := by
      dsimp [pA]; rw [packACLM_apply, tfold_tvec, transpose3_transpose3Sq]
    have hιB : packBCLM m p n ℓ pB = regPack 0 (regUnpackB v) 0 := by
      dsimp [pB]; rw [packBCLM_apply, tfold_tvec]
    have hιC : packCCLM m p n ℓ pC = regPack 0 0 (regUnpackC v) := by
      dsimp [pC]; rw [packCCLM_apply, tfold_tvec, transpose3Sq_transpose3]
    have hsplit : φ v = (φ - φB) (packBCLM m p n ℓ pB) + (φ - φC) (packCCLM m p n ℓ pC) := by
      conv_lhs => rw [← show packACLM m p n ℓ pA + packBCLM m p n ℓ pB + packCCLM m p n ℓ pC = v
        by rw [hιA, hιB, hιC, ← regPack_add, ← regPack_add]; simp]
      have hA0 : φ (packACLM m p n ℓ pA) = 0 := by simpa using DFunLike.congr_fun hcompA pA
      have hB0 : φB (packBCLM m p n ℓ pB) = 0 := by simpa using DFunLike.congr_fun hcompB pB
      have hC0 : φC (packCCLM m p n ℓ pC) = 0 := by simpa using DFunLike.congr_fun hcompC pC
      rw [map_add, map_add, hA0, zero_add, sub_apply, sub_apply, hB0, hC0, sub_zero, sub_zero]
    have hnv : ‖v‖ ^ 2 = frobNormSq3 (regUnpackA v) + frobNormSq3 (regUnpackB v) +
        frobNormSq3 (regUnpackC v) := by
      conv_lhs => rw [← regPack_regUnpack v]; exact norm_regPack_sq _ _ _
    have hnB : ‖packBCLM m p n ℓ pB‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hιB, norm_regPack_sq, hnv]; linarith [frobNormSq3_zero (m := m) (p := ℓ) (n := n)
        (𝕜 := ℝ), frobNormSq3_zero (m := ℓ) (p := p) (n := n) (𝕜 := ℝ),
        frobNormSq3_nonneg (regUnpackA v), frobNormSq3_nonneg (regUnpackC v)]
    have hnC : ‖packCCLM m p n ℓ pC‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hιC, norm_regPack_sq, hnv]; linarith [frobNormSq3_zero (m := m) (p := ℓ) (n := n)
        (𝕜 := ℝ), frobNormSq3_zero (m := m) (p := p) (n := ℓ) (𝕜 := ℝ),
        frobNormSq3_nonneg (regUnpackA v), frobNormSq3_nonneg (regUnpackB v)]
    have hlipB : ‖φ - φB‖ ≤ M * ‖ω k - ω (k + 1)‖ := (hlip ωBk (hmem_ball ωBk hobj_B) (ω (k + 1))
      hmk1).trans (mul_le_mul_of_nonneg_left hdistB (norm_nonneg _))
    have hlipC : ‖φ - φC‖ ≤ M * ‖ω k - ω (k + 1)‖ := (hlip ωCk (hmem_ball ωCk hobj_C) (ω (k + 1))
      hmk1).trans (mul_le_mul_of_nonneg_left hdistC (norm_nonneg _))
    calc ‖φ v‖ ≤ ‖(φ - φB) (packBCLM m p n ℓ pB)‖ + ‖(φ - φC) (packCCLM m p n ℓ pC)‖ :=
          hsplit ▸ norm_add_le _ _
      _ ≤ ‖φ - φB‖ * ‖v‖ + ‖φ - φC‖ * ‖v‖ := add_le_add
          (((φ - φB).le_opNorm _).trans (mul_le_mul_of_nonneg_left hnB (norm_nonneg _)))
          (((φ - φC).le_opNorm _).trans (mul_le_mul_of_nonneg_left hnC (norm_nonneg _)))
      _ ≤ ((2 * M + 1) * ‖ω k - ω (k + 1)‖) * ‖v‖ := by
          nlinarith [norm_nonneg v, norm_nonneg (ω k - ω (k + 1))]
  have hgrad_norm : ‖gradient (regParamObj T lam β γ) (ω (k + 1))‖ = ‖φ‖ := by
    dsimp only [φ]; rw [← toDual_gradient (𝕜 := ℝ) (f := regParamObj T lam β γ) (x := ω (k + 1))]
    exact (InnerProductSpace.toDual ℝ (RegParamSpace m p n ℓ)).norm_map _ |>.symm
  exact ⟨hgrad_norm ▸ hφ_bound, φ, by rw [
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (hcd.of_le le_top).contDiffAt]; rfl, hφ_bound⟩

/-- Global critical-point convergence of regularized BMD-ALS: for any data tensor `T`, strictly
positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`, `0 < γ`, and arbitrary initial guess
`ω₀`, the sequence `ω := regAlsIterParam T lam β γ ω₀` has finite trajectory length
`Summable (fun k ↦ ‖ω (k + 1) - ω k‖)` and converges to a critical point `ωStar` of
`regParamObj T lam β γ`. -/
theorem regAlsIterParam_converges_to_critical_point {m p n ℓ : ℕ} (T : Tensor3 m p n ℝ)
    {lam : Fin ℓ → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ω₀ : RegParamSpace m p n ℓ) :
    let ω := regAlsIterParam T lam β γ ω₀
    Summable (fun k ↦ ‖ω (k + 1) - ω k‖) ∧ ∃ ωStar : RegParamSpace m p n ℓ,
      Tendsto ω atTop (𝓝 ωStar) ∧ gradient (regParamObj T lam β γ) ωStar = 0 ∧
      fderiv ℝ (regParamObj T lam β γ) ωStar = 0 ∧ (0 : RegParamSpace m p n ℓ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun x : RegParamSpace m p n ℓ ↦ (regParamObj T lam β γ x : EReal)) ωStar := by
  intro ω; let φ : RegParamSpace m p n ℓ → EReal := fun x ↦ (regParamObj T lam β γ x : EReal)
  have hcd := contDiff_regParamObj T lam β γ
  obtain ⟨ρ, hρ, hdec, _⟩ := regAlsIterParam_sufficient_decrease T hlam hβ hγ ω₀
  obtain ⟨ν, hν, hre⟩ := regAlsIterParam_relative_error T hlam hβ hγ ω₀
  obtain ⟨_, _, hsumm, ωStar, hlim, hcrit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (fun x ↦ EReal.coe_ne_bot _) (isSubdiffKLFun_regParamObj T lam β γ)
      (regAlsIterParam_isBounded T hlam hβ hγ ω₀) (fun k ↦ EReal.coe_ne_top _)
      ⟨ρ, hρ, fun k ↦ by
        rw [show φ (ω (k + 1)) + ((ρ * ‖ω (k + 1) - ω k‖ ^ 2 : ℝ) : EReal) =
            ((regParamObj T lam β γ (ω (k + 1)) + ρ * ‖ω (k + 1) - ω k‖ ^ 2 : ℝ) : EReal) from
          (EReal.coe_add _ _).symm, EReal.coe_le_coe_iff, norm_sub_rev]
        linarith [hdec k]⟩
      ⟨ν, hν, fun k ↦ by
        obtain ⟨w, hm, hn⟩ := (hre k).2; rw [norm_sub_rev] at hn; exact ⟨w, hm, hn⟩⟩
      fun x σ _ hσ ↦ ⟨EReal.coe_ne_top _, by
        simpa [φ, EReal.toReal_coe, Function.comp_def] using (hcd.continuous.tendsto x).comp hσ⟩
  have hfderiv0 : fderiv ℝ (regParamObj T lam β γ) ωStar = 0 := (Set.mem_singleton_iff.mp <|
    (VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (hcd.of_le le_top).contDiffAt (x := ωStar)) ▸ hcrit).symm
  exact ⟨hsumm, ωStar, hlim, (InnerProductSpace.toDual ℝ (RegParamSpace m p n ℓ)).injective
    (by rw [toDual_gradient, hfderiv0, map_zero]), hfderiv0, hcrit⟩

end Convergence

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section BenchmarkWitness

/-- Concrete `3 × 3 × 3` synthetic surveillance video tensor (`1` stationary background plus a
moving foreground feature along `i = k` at frame `j = 0`). -/
def benchmarkVideoTensor : Tensor3 3 3 3 ℝ := fun i j k ↦ 1 + if i = k ∧ j = 0 then 1 else 0
/-- Definitional formula for `benchmarkVideoTensor`. -/
theorem benchmarkVideoTensor_def :
    benchmarkVideoTensor = fun i j k ↦ 1 + if i = k ∧ j = 0 then (1 : ℝ) else 0 := rfl
/-- `benchmarkVideoTensor` is nonzero. -/
theorem benchmarkVideoTensor_ne_zero : benchmarkVideoTensor ≠ 0 := fun h0 ↦ by
  simpa [benchmarkVideoTensor] using congrFun (congrFun (congrFun h0 0) 0) 0

/-- `benchmarkVideoTensor` has exact BM-rank `2` (`1 < bmRank benchmarkVideoTensor`). -/
theorem bmRank_benchmarkVideoTensor : bmRank benchmarkVideoTensor = 2 := by
  have hle : bmRank benchmarkVideoTensor ≤ 2 := by
    rw [bmRank_eq_sInf_bmOuter]; refine Nat.sInf_le ⟨![onesMat 3 3 ℝ,
      Matrix.of fun i k ↦ if i = k then 1 else 0], ![onesMat 3 3 ℝ,
      Matrix.of fun _ j ↦ if j = 0 then 1 else 0], ![onesMat 3 3 ℝ,
      Matrix.of fun j _ ↦ if j = 0 then 1 else 0], ?_⟩; ext i j k
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hik : i = k <;> by_cases hj0 : j = 0 <;> simp [benchmarkVideoTensor, hik, hj0]
  have hnot1 : ¬ bmRank benchmarkVideoTensor ≤ 1 := by
    intro h1; rw [bmRank_le_iff] at h1; rcases h1 with ⟨A, B, C, hEq⟩
    have hval : ∀ i j k : Fin 3, benchmarkVideoTensor i j k = A i 0 k * B i j 0 * C 0 j k :=
      fun i j k ↦ by simpa [bmp_apply] using congrFun (congrFun (congrFun hEq i) j) k
    have hid : benchmarkVideoTensor 0 0 0 * benchmarkVideoTensor 0 1 1 *
          benchmarkVideoTensor 1 0 1 * benchmarkVideoTensor 1 1 0 =
        benchmarkVideoTensor 0 0 1 * benchmarkVideoTensor 0 1 0 *
          benchmarkVideoTensor 1 0 0 * benchmarkVideoTensor 1 1 1 := by
      rw [hval 0 0 0, hval 0 1 1, hval 1 0 1, hval 1 1 0,
        hval 0 0 1, hval 0 1 0, hval 1 0 0, hval 1 1 1]; ring
    simp [benchmarkVideoTensor] at hid; norm_num at hid
  omega

/-- Concrete `3 × 3 × 3` surveillance video witness instantiating
`regAlsIterParam_converges_to_critical_point` with `T = benchmarkVideoTensor ≠ 0`, `bmRank T = 2`,
ordered positive weights `lam = ![1 / 100, 1]`, and `β = γ = 1`. -/
theorem exists_intended_domain_regAlsIterParam_convergence :
    let T : Tensor3 3 3 3 ℝ := benchmarkVideoTensor
    let lam : Fin 2 → ℝ := ![1 / 100, 1]; let β : ℝ := 1; let γ : ℝ := 1
    T ≠ 0 ∧ 1 < bmRank T ∧ (∀ t, 0 < lam t) ∧ lam 0 < lam 1 ∧ 0 < β ∧ 0 < γ ∧
      ∀ ω₀ : RegParamSpace 3 3 3 2,
        let ω := regAlsIterParam T lam β γ ω₀
        Summable (fun k ↦ ‖ω (k + 1) - ω k‖) ∧ ∃ ωStar : RegParamSpace 3 3 3 2,
          Tendsto ω atTop (𝓝 ωStar) ∧ gradient (regParamObj T lam β γ) ωStar = 0 ∧
          fderiv ℝ (regParamObj T lam β γ) ωStar = 0 ∧
          (0 : RegParamSpace 3 3 3 2 →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
            (fun x : RegParamSpace 3 3 3 2 ↦ (regParamObj T lam β γ x : EReal)) ωStar := by
  intro T lam β γ
  have hlam : ∀ t : Fin 2, 0 < lam t := fun t ↦ by fin_cases t <;> norm_num [lam]
  exact ⟨benchmarkVideoTensor_ne_zero, by dsimp [T]; rw [bmRank_benchmarkVideoTensor]; norm_num,
    hlam, by norm_num [lam], one_pos, one_pos,
    fun ω₀ ↦ regAlsIterParam_converges_to_critical_point T hlam one_pos one_pos ω₀⟩

end BenchmarkWitness

end Papers.arxiv_2306_09201
