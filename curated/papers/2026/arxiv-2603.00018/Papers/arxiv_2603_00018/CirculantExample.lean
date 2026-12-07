module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sebek, "Computing Left Eigenvalues
   of Quaternion Matrices", arXiv:2603.00018, https://arxiv.org/abs/2603.00018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.LeftEigenvalue
public import Papers.arxiv_2603_00018.Basic
public import Papers.arxiv_2603_00018.NewtonSystem
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Four-by-Four Dense Quaternion Circulant Benchmark (`ex:PanNg2024_circ4`)

This module formalizes Example 17 (Section 5.3) of Sebek's paper on computing left eigenvalues of
quaternion matrices (`arXiv:2603.00018`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00018.panNgFirstRow`, `Papers.arxiv_2603_00018.matPanNgCirc4`,
  `Papers.arxiv_2603_00018.matPanNgCirc4_rows`: dense $4 \times 4$ quaternion circulant matrix
  from Pan and Ng (2024).
* `Papers.arxiv_2603_00018.panNgSphereCenter`, `Papers.arxiv_2603_00018.panNgSphereCoeff`,
  `Papers.arxiv_2603_00018.panNgSphereSet`,
  `Papers.arxiv_2603_00018.matPanNgCirc4_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.infinite_matPanNgCirc4_quatLeftSpectrum`: exact spectral decomposition
  $\sigma_\ell(A) = \{\lambda_0, \lambda_2\} \cup \mathcal{S}$ via real Fourier similarity,
  showing the $2$-sphere component $\mathcal{S} = \{(-3 - 2\mathbf{i} - \mathbf{j} + 2\mathbf{k})
  + (3 + 2\mathbf{i} - \mathbf{j} - 2\mathbf{k}) w \mid \mathrm{Re}(w) = 0,\, \|w\| = 1\}$.
* `Papers.arxiv_2603_00018.isQuatLeftEigenpair_matPanNgCirc4_zero`,
  `Papers.arxiv_2603_00018.isQuatLeftEigenpair_matPanNgCirc4_two`,
  `Papers.arxiv_2603_00018.isQuatLeftEigenpair_matPanNgCirc4_sphere`: exact unit positive-pivot
  gauged left eigenpairs for both isolated modes and the entire $2$-sphere.
* `Papers.arxiv_2603_00018.lamPanNgOne`, `Papers.arxiv_2603_00018.lamPanNgThree`,
  `Papers.arxiv_2603_00018.lamPanNgFour`,
  `Papers.arxiv_2603_00018.panNgCirc4_reported_eigenvalues_certified`: exact rational points on
  $\mathcal{S}$ verifying all four printed left eigenvalues $\lambda_1, \lambda_2, \lambda_3,
  \lambda_4$ (with $\lambda_1, \lambda_3, \lambda_4$ within Euclidean distance $< 3 / 50$ of the
  paper's two-significant-digit approximations), together with pairwise distinctness.

## Source correspondence

* `main.tex` (`arXiv:2603.00018`), Section 5.3
  (`\label{subsec_examples_4x4}`, lines 1395–1428).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2603_00018

/-! ### Four-by-four dense quaternion circulant matrix and Fourier modes -/

/-- First row of Pan and Ng's $4 \times 4$ dense quaternion circulant test matrix. -/
def panNgFirstRow : Fin 4 → ℍ[ℝ] :=
  ![⟨-2, 1, 1, 4⟩, ⟨2, 4, 1, 1⟩, ⟨1, 3, 2, 2⟩, ⟨-1, 2, 2, 3⟩]

/-- Defining equation for `panNgFirstRow`. -/
theorem panNgFirstRow_def :
    panNgFirstRow = ![(⟨-2, 1, 1, 4⟩ : ℍ[ℝ]), ⟨2, 4, 1, 1⟩, ⟨1, 3, 2, 2⟩, ⟨-1, 2, 2, 3⟩] := (rfl)

@[simp, grind =] theorem panNgFirstRow_zero : panNgFirstRow 0 = ⟨-2, 1, 1, 4⟩ := (rfl)
@[simp, grind =] theorem panNgFirstRow_one : panNgFirstRow 1 = ⟨2, 4, 1, 1⟩ := (rfl)
@[simp, grind =] theorem panNgFirstRow_two : panNgFirstRow 2 = ⟨1, 3, 2, 2⟩ := (rfl)
@[simp, grind =] theorem panNgFirstRow_three : panNgFirstRow 3 = ⟨-1, 2, 2, 3⟩ := (rfl)

/-- Dense $4 \times 4$ quaternion circulant matrix $A_{i, j} = c_{(j - i) \bmod 4}$. -/
def matPanNgCirc4 : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of fun i j ↦ panNgFirstRow (j - i)

/-- Defining equation for `matPanNgCirc4`. -/
theorem matPanNgCirc4_def :
    matPanNgCirc4 = Matrix.of fun i j : Fin 4 ↦ panNgFirstRow (j - i) := (rfl)

@[simp, grind =]
theorem matPanNgCirc4_apply (i j : Fin 4) : matPanNgCirc4 i j = panNgFirstRow (j - i) := (rfl)

/-- Explicit row-by-row verification of all sixteen entries of `matPanNgCirc4`. -/
theorem matPanNgCirc4_rows :
    matPanNgCirc4 0 = ![⟨-2, 1, 1, 4⟩, ⟨2, 4, 1, 1⟩, ⟨1, 3, 2, 2⟩, ⟨-1, 2, 2, 3⟩] ∧
      matPanNgCirc4 1 = ![⟨-1, 2, 2, 3⟩, ⟨-2, 1, 1, 4⟩, ⟨2, 4, 1, 1⟩, ⟨1, 3, 2, 2⟩] ∧
      matPanNgCirc4 2 = ![⟨1, 3, 2, 2⟩, ⟨-1, 2, 2, 3⟩, ⟨-2, 1, 1, 4⟩, ⟨2, 4, 1, 1⟩] ∧
      matPanNgCirc4 3 = ![⟨2, 4, 1, 1⟩, ⟨1, 3, 2, 2⟩, ⟨-1, 2, 2, 3⟩, ⟨-2, 1, 1, 4⟩] := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  all_goals fin_cases j <;> rfl

/-- Exact alternating-Fourier-mode left eigenvalue $\lambda_2 = -2 - 2\mathbf{i} + 2\mathbf{k}$ of
`matPanNgCirc4`. -/
def lamPanNgTwo : ℍ[ℝ] := ⟨-2, -2, 0, 2⟩

/-- Defining equation for `lamPanNgTwo`. -/
theorem lamPanNgTwo_def : lamPanNgTwo = ⟨-2, -2, 0, 2⟩ := (rfl)

/-- Positive-pivot unit gauged left eigenvector $\frac{1}{2}(1, -1, 1, -1)^{\mathsf{T}}$ of
`matPanNgCirc4` associated with `lamPanNgTwo`. -/
noncomputable def vecPanNgTwo : Fin 4 → ℍ[ℝ] := (1 / 2 : ℝ) • ![1, -1, 1, -1]

/-- Defining equation for `vecPanNgTwo`. -/
theorem vecPanNgTwo_def : vecPanNgTwo = (1 / 2 : ℝ) • ![(1 : ℍ[ℝ]), -1, 1, -1] := (rfl)

/-- Exact constant-Fourier-mode left eigenvalue $\lambda_0 = 10\mathbf{i} + 6\mathbf{j} +
10\mathbf{k}$ of `matPanNgCirc4`. -/
def lamPanNgZero : ℍ[ℝ] := ⟨0, 10, 6, 10⟩

/-- Defining equation for `lamPanNgZero`. -/
theorem lamPanNgZero_def : lamPanNgZero = ⟨0, 10, 6, 10⟩ := (rfl)

/-- Positive-pivot unit gauged left eigenvector $\frac{1}{2}(1, 1, 1, 1)^{\mathsf{T}}$ of
`matPanNgCirc4` associated with `lamPanNgZero`. -/
noncomputable def vecPanNgZero : Fin 4 → ℍ[ℝ] := (1 / 2 : ℝ) • ![1, 1, 1, 1]

/-- Defining equation for `vecPanNgZero`. -/
theorem vecPanNgZero_def : vecPanNgZero = (1 / 2 : ℝ) • ![(1 : ℍ[ℝ]), 1, 1, 1] := (rfl)

/-- Center $c_0 - c_2 = -3 - 2\mathbf{i} - \mathbf{j} + 2\mathbf{k}$ of the $2$-spherical
component in the left spectrum of `matPanNgCirc4`. -/
def panNgSphereCenter : ℍ[ℝ] := ⟨-3, -2, -1, 2⟩

/-- Defining equation for `panNgSphereCenter`. -/
theorem panNgSphereCenter_def : panNgSphereCenter = ⟨-3, -2, -1, 2⟩ := (rfl)

/-- Direction coefficient $c_1 - c_3 = 3 + 2\mathbf{i} - \mathbf{j} - 2\mathbf{k}$ of the
$2$-spherical component in the left spectrum of `matPanNgCirc4`. -/
def panNgSphereCoeff : ℍ[ℝ] := ⟨3, 2, -1, -2⟩

/-- Defining equation for `panNgSphereCoeff`. -/
theorem panNgSphereCoeff_def : panNgSphereCoeff = ⟨3, 2, -1, -2⟩ := (rfl)

/-- Exact $2$-sphere component $\{(-3 - 2\mathbf{i} - \mathbf{j} + 2\mathbf{k}) +
(3 + 2\mathbf{i} - \mathbf{j} - 2\mathbf{k}) w \mid \mathrm{Re}(w) = 0,\, \|w\| = 1\}$
of `matPanNgCirc4.quatLeftSpectrum`. -/
def panNgSphereSet : Set ℍ[ℝ] :=
  {q | ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ = 1 ∧ q = panNgSphereCenter + panNgSphereCoeff * w}

/-- Defining equation for `panNgSphereSet`. -/
theorem panNgSphereSet_def :
    panNgSphereSet =
      {q | ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ = 1 ∧ q = panNgSphereCenter + panNgSphereCoeff * w} := (rfl)

@[simp, grind =]
theorem mem_panNgSphereSet_iff {q : ℍ[ℝ]} :
    q ∈ panNgSphereSet ↔
      ∃ w : ℍ[ℝ], w.re = 0 ∧ ‖w‖ = 1 ∧ q = panNgSphereCenter + panNgSphereCoeff * w := Iff.rfl

/-- Parameterized positive-pivot unit gauged left eigenvector
$\frac{1}{2}(1, w, -1, -w)^{\mathsf{T}}$ for `panNgSphereCenter + panNgSphereCoeff * w` when
$\mathrm{Re}(w) = 0$ and $\|w\| = 1$. -/
noncomputable def vecPanNgSphere (w : ℍ[ℝ]) : Fin 4 → ℍ[ℝ] :=
  (1 / 2 : ℝ) • ![1, w, -1, -w]

/-- Defining equation for `vecPanNgSphere`. -/
theorem vecPanNgSphere_def (w : ℍ[ℝ]) :
    vecPanNgSphere w = (1 / 2 : ℝ) • ![(1 : ℍ[ℝ]), w, -1, -w] := (rfl)

private theorem quat_sq_eq_neg_one_iff {w : ℍ[ℝ]} :
    w * w = -1 ↔ w.re = 0 ∧ ‖w‖ = 1 := by
  have hnsq : Quaternion.normSq w = w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := by
    rw [Quaternion.normSq_def']
  constructor
  · intro hsq
    have hi : 2 * w.re * w.imI = 0 := by
      have h := congr_arg QuaternionAlgebra.imI hsq; simp at h; linarith
    have hj : 2 * w.re * w.imJ = 0 := by
      have h := congr_arg QuaternionAlgebra.imJ hsq; simp at h; linarith
    have hk : 2 * w.re * w.imK = 0 := by
      have h := congr_arg QuaternionAlgebra.imK hsq; simp at h; linarith
    have hre_sq : w.re ^ 2 - w.imI ^ 2 - w.imJ ^ 2 - w.imK ^ 2 = -1 := by
      have h := congr_arg QuaternionAlgebra.re hsq; simp [sq] at h ⊢; linarith
    have hre : w.re = 0 := by_contra fun hne ↦ by
      have h2 : 2 * w.re ≠ 0 := mul_ne_zero two_ne_zero hne
      have := (mul_eq_zero.mp hi).resolve_left h2
      have := (mul_eq_zero.mp hj).resolve_left h2
      have := (mul_eq_zero.mp hk).resolve_left h2
      nlinarith [sq_nonneg w.re]
    have hnormSq : Quaternion.normSq w = 1 := by rw [hnsq, hre]; nlinarith
    rw [Quaternion.normSq_eq_norm_mul_self] at hnormSq
    exact ⟨hre, by nlinarith [norm_nonneg w]⟩
  · rintro ⟨hre, hnorm⟩
    have hnormSq : Quaternion.normSq w = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]
    rw [hnsq, hre] at hnormSq
    ext <;> simp [hre] <;> nlinarith

/-! ### Exact spectral decomposition via real Fourier similarity -/

private def panNgFourierMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 1, 0], ![1, -1, 0, 1], ![1, 1, -1, 0], ![1, -1, 0, -1]]

private noncomputable def panNgFourierInvMat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of ![![1, 1, 1, 1], ![1, -1, 1, -1], ![2, 0, -2, 0], ![0, 2, 0, -2]]

private noncomputable def panNgFourierUnits : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := panNgFourierMat
  inv := panNgFourierInvMat
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [panNgFourierMat, panNgFourierInvMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [panNgFourierMat, panNgFourierInvMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private def panNgBottomBlock : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![panNgSphereCenter, panNgSphereCoeff], ![-panNgSphereCoeff, panNgSphereCenter]]

private def panNgBlockDiagMat : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  Matrix.of ![
    ![lamPanNgZero, 0, 0, 0],
    ![0, lamPanNgTwo, 0, 0],
    ![0, 0, panNgSphereCenter, panNgSphereCoeff],
    ![0, 0, -panNgSphereCoeff, panNgSphereCenter]]

private theorem conj_matPanNgCirc4_eq :
    (panNgFourierUnits⁻¹ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ).1.map Quaternion.coe *
        matPanNgCirc4 * panNgFourierUnits.1.map Quaternion.coe =
      panNgBlockDiagMat := by
  have hap : matPanNgCirc4 * panNgFourierUnits.1.map Quaternion.coe = Matrix.of ![
      ![⟨0, 10, 6, 10⟩, ⟨-2, -2, 0, 2⟩, ⟨-3, -2, -1, 2⟩, ⟨3, 2, -1, -2⟩],
      ![⟨0, 10, 6, 10⟩, ⟨2, 2, 0, -2⟩, ⟨-3, -2, 1, 2⟩, ⟨-3, -2, -1, 2⟩],
      ![⟨0, 10, 6, 10⟩, ⟨-2, -2, 0, 2⟩, ⟨3, 2, 1, -2⟩, ⟨-3, -2, 1, 2⟩],
      ![⟨0, 10, 6, 10⟩, ⟨2, 2, 0, -2⟩, ⟨3, 2, -1, -2⟩, ⟨3, 2, 1, -2⟩]] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, matPanNgCirc4_apply, panNgFirstRow_def,
        panNgFourierUnits, panNgFourierMat] <;> norm_num
  rw [Matrix.mul_assoc, hap]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [-Quaternion.coe_inv, -Quaternion.coe_div, Matrix.mul_apply, Fin.sum_univ_four,
      panNgFourierUnits, panNgFourierInvMat, panNgBlockDiagMat, lamPanNgZero_def, lamPanNgTwo_def,
      panNgSphereCenter_def, panNgSphereCoeff_def] <;> norm_num

private theorem panNgBottomBlock_quatLeftSpectrum :
    panNgBottomBlock.quatLeftSpectrum = panNgSphereSet := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Matrix.isQuatLeftEigenpair_iff,
    mem_panNgSphereSet_iff]
  have hcoeff_ne : panNgSphereCoeff ≠ 0 := fun h ↦ by
    have hr := congr_arg QuaternionAlgebra.re h; norm_num [panNgSphereCoeff_def] at hr
  constructor
  · rintro ⟨x, hx0, hx⟩
    have hx0_ne : x 0 ≠ 0 := fun hz ↦ by
      have h0 := congr_fun hx 0
      simp only [panNgBottomBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hz, mul_zero,
        zero_add] at h0
      have hx1 : x 1 = 0 := (mul_eq_zero.mp h0).resolve_left hcoeff_ne
      exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
    let w : ℍ[ℝ] := x 1 * (x 0)⁻¹
    have hrow0 : panNgSphereCenter * x 0 + panNgSphereCoeff * x 1 = lam * x 0 := by
      simpa [panNgBottomBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 0
    have hrow1 : -panNgSphereCoeff * x 0 + panNgSphereCenter * x 1 = lam * x 1 := by
      simpa [panNgBottomBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 1
    have hlam : lam = panNgSphereCenter + panNgSphereCoeff * w := by
      have hmul := congr_arg (· * (x 0)⁻¹) hrow0
      simp only [add_mul, mul_assoc, mul_inv_cancel₀ hx0_ne, mul_one] at hmul
      exact hmul.symm
    have hw_mul : panNgSphereCenter * w + (-panNgSphereCoeff) =
        panNgSphereCenter * w + panNgSphereCoeff * (w * w) := by
      have hmul := congr_arg (· * (x 0)⁻¹) hrow1
      simp only [add_mul, neg_mul, mul_assoc, mul_inv_cancel₀ hx0_ne, mul_one] at hmul
      rw [hlam, add_mul, mul_assoc] at hmul
      rwa [add_comm (-panNgSphereCoeff)] at hmul
    have hq_sq : panNgSphereCoeff * (w * w) = panNgSphereCoeff * (-1) := by
      rw [mul_neg_one]; exact (add_left_cancel hw_mul).symm
    obtain ⟨hw_re, hw_norm⟩ := quat_sq_eq_neg_one_iff.mp (mul_left_cancel₀ hcoeff_ne hq_sq)
    exact ⟨w, hw_re, hw_norm, hlam⟩
  · rintro ⟨w, hw_re, hw_norm, rfl⟩
    have hw_sq : w * w = -1 := quat_sq_eq_neg_one_iff.mpr ⟨hw_re, hw_norm⟩
    refine ⟨![1, w], fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩
    fin_cases i
    · simp [panNgBottomBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · dsimp only
      have h1 : (panNgBottomBlock *ᵥ ![1, w]) 1 = -panNgSphereCoeff + panNgSphereCenter * w := by
        simp [panNgBottomBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h2 : ((panNgSphereCenter + panNgSphereCoeff * w) • ![1, w]) 1 =
          (panNgSphereCenter + panNgSphereCoeff * w) * w := by simp
      change (panNgBottomBlock *ᵥ ![1, w]) 1 =
        ((panNgSphereCenter + panNgSphereCoeff * w) • ![1, w]) 1
      rw [h1, h2, add_mul, mul_assoc, hw_sq, mul_neg_one, add_comm]

/-- Complete exact left spectrum of `matPanNgCirc4`: the two isolated Fourier modes `lamPanNgZero`
and `lamPanNgTwo` together with the $2$-sphere `panNgSphereSet`. -/
theorem matPanNgCirc4_quatLeftSpectrum :
    matPanNgCirc4.quatLeftSpectrum = {lamPanNgZero, lamPanNgTwo} ∪ panNgSphereSet := by
  rw [← Matrix.quatLeftSpectrum_conj_real_units matPanNgCirc4 panNgFourierUnits,
    conj_matPanNgCirc4_eq, ← panNgBottomBlock_quatLeftSpectrum]
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Matrix.isQuatLeftEigenpair_iff,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx0, hx⟩
    by_cases hx_zero : x 0 ≠ 0
    · left; left
      have h0 := congr_fun hx 0
      simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
      exact (h0.resolve_right hx_zero).symm
    · push Not at hx_zero
      by_cases hx_one : x 1 ≠ 0
      · left; right
        have h1 := congr_fun hx 1
        simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
        exact (h1.resolve_right hx_one).symm
      · push Not at hx_one
        right
        refine ⟨![x 2, x 3], fun hbot ↦ hx0 <| funext fun i ↦ ?_, funext fun i ↦ ?_⟩
        · fin_cases i <;> [exact hx_zero; exact hx_one; exact congr_fun hbot 0;
            exact congr_fun hbot 1]
        · fin_cases i
          · simpa [panNgBlockDiagMat, panNgBottomBlock, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four, Fin.sum_univ_two, hx_zero, hx_one] using congr_fun hx 2
          · simpa [panNgBlockDiagMat, panNgBottomBlock, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four, Fin.sum_univ_two, hx_zero, hx_one] using congr_fun hx 3
  · rintro ((rfl | rfl) | ⟨y, hy0, hy⟩)
    · refine ⟨![1, 0, 0, 0], fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine ⟨![0, 1, 0, 0], fun h0 ↦ one_ne_zero (congr_fun h0 1), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine ⟨![0, 0, y 0, y 1], fun h0 ↦ hy0 <| funext fun i ↦ by
        fin_cases i <;> [exact congr_fun h0 2; exact congr_fun h0 3], funext fun i ↦ ?_⟩
      fin_cases i
      · simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simp [panNgBlockDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · simpa [panNgBlockDiagMat, panNgBottomBlock, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun hy 0
      · simpa [panNgBlockDiagMat, panNgBottomBlock, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, Fin.sum_univ_two] using congr_fun hy 1

/-- The quaternionic left spectrum of `matPanNgCirc4` is infinite because it contains the
$2$-sphere `panNgSphereSet`. -/
theorem infinite_matPanNgCirc4_quatLeftSpectrum : matPanNgCirc4.quatLeftSpectrum.Infinite := by
  rw [matPanNgCirc4_quatLeftSpectrum]
  let f : ℕ → ℍ[ℝ] := fun k ↦
    let t : ℝ := (k : ℝ) + 1
    panNgSphereCenter + panNgSphereCoeff * ⟨0, (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0⟩
  have hcoeff_ne : panNgSphereCoeff ≠ 0 := fun h ↦ by
    have hr := congr_arg QuaternionAlgebra.re h; norm_num [panNgSphereCoeff_def] at hr
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · dsimp [f] at heq
    have hw_eq := mul_left_cancel₀ hcoeff_ne (add_left_cancel heq)
    have hre := congr_arg QuaternionAlgebra.imI hw_eq
    dsimp only at hre
    set t₁ : ℝ := (k₁ : ℝ) + 1
    set t₂ : ℝ := (k₂ : ℝ) + 1
    have h1 : 0 < 1 + t₁ ^ 2 := by positivity
    have h2 : 0 < 1 + t₂ ^ 2 := by positivity
    have hfrac : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) :=
      (div_eq_div_iff h1.ne' h2.ne').mp hre
    have htsq : (t₁ - t₂) * (t₁ + t₂) = 0 := by nlinarith
    have ht_pos : 0 < t₁ + t₂ := by positivity
    exact Nat.cast_injective (by linarith [(mul_eq_zero.mp htsq).resolve_right ht_pos.ne'] :
      (k₁ : ℝ) = k₂)
  · right
    set t : ℝ := (k : ℝ) + 1
    have hpos : (1 + t ^ 2) ≠ 0 := by positivity
    refine ⟨⟨0, (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0⟩, rfl, ?_, rfl⟩
    have hnsq : Quaternion.normSq (⟨0, (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0⟩ : ℍ[ℝ]) =
        1 := by
      rw [Quaternion.normSq_def']; dsimp only; field_simp [hpos]; ring
    rw [Quaternion.normSq_eq_norm_mul_self] at hnsq
    nlinarith [norm_nonneg (⟨0, (1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0⟩ : ℍ[ℝ])]

/-! ### Exact gauged left eigenpairs and certification of reported numerical candidates -/

/-- `(lamPanNgTwo, vecPanNgTwo)` is an exact unit positive-pivot gauged left eigenpair of
`matPanNgCirc4` with zero residual defect. -/
theorem isQuatLeftEigenpair_matPanNgCirc4_two :
    matPanNgCirc4.IsQuatLeftEigenpair lamPanNgTwo vecPanNgTwo ∧
      lamPanNgTwo ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm vecPanNgTwo = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgTwo vecPanNgTwo = 0 ∧
      gaugeMap 0 vecPanNgTwo = 0 ∧ 0 < (vecPanNgTwo 0).re := by
  have heig : matPanNgCirc4 *ᵥ vecPanNgTwo = lamPanNgTwo • vecPanNgTwo := by
    rw [vecPanNgTwo_def, Matrix.mulVec_smul, smul_comm lamPanNgTwo]
    congr 1; funext i; fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matPanNgCirc4_apply,
        Pi.smul_apply, smul_eq_mul, lamPanNgTwo_def]
       ext <;> simp [panNgFirstRow_def] <;> norm_num)
  have hg : gaugeMap 0 vecPanNgTwo = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp [gaugeMap_apply_zero, Fin.sum_univ_four, vecPanNgTwo_def, Quaternion.normSq_smul]
      norm_num
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecPanNgTwo_def]
  have hnorm : quatVecNorm vecPanNgTwo = 1 := by
    rw [quatVecNorm_def]; exact ((gaugeMap_eq_zero_iff 0 vecPanNgTwo).mp hg).1
  have hne : vecPanNgTwo ≠ 0 := fun h0 ↦ by
    rw [h0, quatVecNorm_zero] at hnorm; exact zero_ne_one hnorm
  have hpair : matPanNgCirc4.IsQuatLeftEigenpair lamPanNgTwo vecPanNgTwo :=
    Matrix.isQuatLeftEigenpair_iff.mpr ⟨hne, heig⟩
  exact ⟨hpair, Matrix.mem_quatLeftSpectrum_iff.mpr ⟨vecPanNgTwo, hpair⟩, hnorm,
    (eigenDefect_eq_zero_iff _ _ _).mpr heig, hg, by simp [vecPanNgTwo_def]⟩

/-- `(lamPanNgZero, vecPanNgZero)` is an exact unit positive-pivot gauged left eigenpair of
`matPanNgCirc4` with zero residual defect, distinct from `lamPanNgTwo`. -/
theorem isQuatLeftEigenpair_matPanNgCirc4_zero :
    matPanNgCirc4.IsQuatLeftEigenpair lamPanNgZero vecPanNgZero ∧
      lamPanNgZero ∈ matPanNgCirc4.quatLeftSpectrum ∧
      lamPanNgTwo ≠ lamPanNgZero ∧
      quatVecNorm vecPanNgZero = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgZero vecPanNgZero = 0 ∧
      gaugeMap 0 vecPanNgZero = 0 ∧ 0 < (vecPanNgZero 0).re := by
  have heig : matPanNgCirc4 *ᵥ vecPanNgZero = lamPanNgZero • vecPanNgZero := by
    rw [vecPanNgZero_def, Matrix.mulVec_smul, smul_comm lamPanNgZero]
    congr 1; funext i; fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matPanNgCirc4_apply,
        Pi.smul_apply, smul_eq_mul, lamPanNgZero_def]
       ext <;> simp [panNgFirstRow_def] <;> norm_num)
  have hg : gaugeMap 0 vecPanNgZero = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp [gaugeMap_apply_zero, Fin.sum_univ_four, vecPanNgZero_def, Quaternion.normSq_smul]
      norm_num
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecPanNgZero_def]
  have hnorm : quatVecNorm vecPanNgZero = 1 := by
    rw [quatVecNorm_def]; exact ((gaugeMap_eq_zero_iff 0 vecPanNgZero).mp hg).1
  have hne : vecPanNgZero ≠ 0 := fun h0 ↦ by
    rw [h0, quatVecNorm_zero] at hnorm; exact zero_ne_one hnorm
  have hpair : matPanNgCirc4.IsQuatLeftEigenpair lamPanNgZero vecPanNgZero :=
    Matrix.isQuatLeftEigenpair_iff.mpr ⟨hne, heig⟩
  have hlam_ne : lamPanNgTwo ≠ lamPanNgZero := fun h ↦ by
    have hr := congr_arg QuaternionAlgebra.re h
    norm_num [lamPanNgTwo_def, lamPanNgZero_def] at hr
  exact ⟨hpair, Matrix.mem_quatLeftSpectrum_iff.mpr ⟨vecPanNgZero, hpair⟩, hlam_ne, hnorm,
    (eigenDefect_eq_zero_iff _ _ _).mpr heig, hg, by simp [vecPanNgZero_def]⟩

/-- For every pure-imaginary unit quaternion $w$, `(panNgSphereCenter + panNgSphereCoeff * w,
vecPanNgSphere w)` is an exact unit positive-pivot gauged left eigenpair of `matPanNgCirc4`. -/
theorem isQuatLeftEigenpair_matPanNgCirc4_sphere {w : ℍ[ℝ]} (hw_re : w.re = 0) (hw_norm : ‖w‖ = 1) :
    matPanNgCirc4.IsQuatLeftEigenpair (panNgSphereCenter + panNgSphereCoeff * w)
        (vecPanNgSphere w) ∧
      (panNgSphereCenter + panNgSphereCoeff * w) ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm (vecPanNgSphere w) = 1 ∧
      eigenDefect matPanNgCirc4 (panNgSphereCenter + panNgSphereCoeff * w) (vecPanNgSphere w) = 0 ∧
      gaugeMap 0 (vecPanNgSphere w) = 0 ∧ 0 < (vecPanNgSphere w 0).re := by
  have hw_sq : w * w = -1 := quat_sq_eq_neg_one_iff.mpr ⟨hw_re, hw_norm⟩
  have hw_nsq : Quaternion.normSq w = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hw_norm, mul_one]
  have hw_mul (q : ℍ[ℝ]) : (q * w) * w = -q := by rw [mul_assoc, hw_sq, mul_neg_one]
  have heig : matPanNgCirc4 *ᵥ vecPanNgSphere w =
      (panNgSphereCenter + panNgSphereCoeff * w) • vecPanNgSphere w := by
    rw [vecPanNgSphere_def, Matrix.mulVec_smul, smul_comm]
    congr 1; funext i; fin_cases i
    · have hrow0 : matPanNgCirc4 0 0 + matPanNgCirc4 0 1 * w - matPanNgCirc4 0 2 -
          matPanNgCirc4 0 3 * w = panNgSphereCenter + panNgSphereCoeff * w := by
        ext <;> simp [matPanNgCirc4_apply, panNgFirstRow_def, panNgSphereCenter_def,
          panNgSphereCoeff_def] <;> ring
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg, add_assoc] using hrow0
    · have hrow1_pre : matPanNgCirc4 1 0 + matPanNgCirc4 1 1 * w - matPanNgCirc4 1 2 -
          matPanNgCirc4 1 3 * w = -panNgSphereCoeff + panNgSphereCenter * w := by
        ext <;> simp [matPanNgCirc4_apply, panNgFirstRow_def, panNgSphereCenter_def,
          panNgSphereCoeff_def] <;> ring
      have hrhs : (panNgSphereCenter + panNgSphereCoeff * w) * w =
          -panNgSphereCoeff + panNgSphereCenter * w := by
        rw [add_mul, hw_mul, add_comm]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg, add_assoc, hrhs] using
        hrow1_pre
    · have hrow2 : matPanNgCirc4 2 0 + matPanNgCirc4 2 1 * w - matPanNgCirc4 2 2 -
          matPanNgCirc4 2 3 * w = -(panNgSphereCenter + panNgSphereCoeff * w) := by
        ext <;> simp [matPanNgCirc4_apply, panNgFirstRow_def, panNgSphereCenter_def,
          panNgSphereCoeff_def] <;> ring
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg, add_assoc, mul_neg] using
        hrow2
    · have hrow3_pre : matPanNgCirc4 3 0 + matPanNgCirc4 3 1 * w - matPanNgCirc4 3 2 -
          matPanNgCirc4 3 3 * w = panNgSphereCoeff - panNgSphereCenter * w := by
        ext <;> simp [matPanNgCirc4_apply, panNgFirstRow_def, panNgSphereCenter_def,
          panNgSphereCoeff_def] <;> ring
      have hrhs : (panNgSphereCenter + panNgSphereCoeff * w) * (-w) =
          panNgSphereCoeff - panNgSphereCenter * w := by
        rw [mul_neg, add_mul, hw_mul, neg_add, neg_neg, add_comm, sub_eq_add_neg]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg, add_assoc, hrhs] using
        hrow3_pre
  have hg : gaugeMap 0 (vecPanNgSphere w) = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp [gaugeMap_apply_zero, Fin.sum_univ_four, vecPanNgSphere_def, Quaternion.normSq_smul,
        hw_nsq]
      norm_num
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecPanNgSphere_def]
  have hnorm : quatVecNorm (vecPanNgSphere w) = 1 := by
    rw [quatVecNorm_def]; exact ((gaugeMap_eq_zero_iff 0 (vecPanNgSphere w)).mp hg).1
  have hne : vecPanNgSphere w ≠ 0 := fun h0 ↦ by
    rw [h0, quatVecNorm_zero] at hnorm; exact zero_ne_one hnorm
  have hpair : matPanNgCirc4.IsQuatLeftEigenpair (panNgSphereCenter + panNgSphereCoeff * w)
      (vecPanNgSphere w) := Matrix.isQuatLeftEigenpair_iff.mpr ⟨hne, heig⟩
  exact ⟨hpair, Matrix.mem_quatLeftSpectrum_iff.mpr ⟨vecPanNgSphere w, hpair⟩, hnorm,
    (eigenDefect_eq_zero_iff _ _ _).mpr heig, hg, by simp [vecPanNgSphere_def]⟩

/-- Printed two-significant-digit numerical estimate $\lambda_1 \approx -1.5 - 0.43\mathbf{i} +
1.5\mathbf{j} + 4.6\mathbf{k}$ from Example 17. -/
noncomputable def lamPanNgOneApprox : ℍ[ℝ] := ⟨-15 / 10, -43 / 100, 15 / 10, 46 / 10⟩

/-- Printed two-significant-digit numerical estimate $\lambda_3 \approx -2.9 + 0.85\mathbf{i} -
1.2\mathbf{j} + 5.1\mathbf{k}$ from Example 17. -/
noncomputable def lamPanNgThreeApprox : ℍ[ℝ] := ⟨-29 / 10, 85 / 100, -12 / 10, 51 / 10⟩

/-- Printed two-significant-digit numerical estimate $\lambda_4 \approx -5.2 + 1.5\mathbf{i} -
0.25\mathbf{j} + 1.9\mathbf{k}$ from Example 17. -/
noncomputable def lamPanNgFourApprox : ℍ[ℝ] := ⟨-52 / 10, 15 / 10, -25 / 100, 19 / 10⟩

/-- Rational pure-imaginary unit parameter $w_1 = \frac{-1}{33}\mathbf{i} +
\frac{32}{33}\mathbf{j} + \frac{8}{33}\mathbf{k}$ on the $2$-sphere near $\lambda_1$. -/
noncomputable def panNgSphereParamOne : ℍ[ℝ] := ⟨0, -1 / 33, 32 / 33, 8 / 33⟩

/-- Rational pure-imaginary unit parameter $w_3 = \frac{97}{147}\mathbf{i} +
\frac{94}{147}\mathbf{j} + \frac{58}{147}\mathbf{k}$ on the $2$-sphere near $\lambda_3$. -/
noncomputable def panNgSphereParamThree : ℍ[ℝ] := ⟨0, 97 / 147, 94 / 147, 58 / 147⟩

/-- Rational pure-imaginary unit parameter $w_4 = \frac{190}{255}\mathbf{i} +
\frac{98}{255}\mathbf{j} - \frac{139}{255}\mathbf{k}$ on the $2$-sphere near $\lambda_4$. -/
noncomputable def panNgSphereParamFour : ℍ[ℝ] := ⟨0, 190 / 255, 98 / 255, -139 / 255⟩

/-- Exact left eigenvalue $\lambda_1^{\mathrm{exact}} \in \mathcal{S}$ certifying the reported
estimate `lamPanNgOneApprox`. -/
noncomputable def lamPanNgOne : ℍ[ℝ] :=
  panNgSphereCenter + panNgSphereCoeff * panNgSphereParamOne

/-- Exact left eigenvalue $\lambda_3^{\mathrm{exact}} \in \mathcal{S}$ certifying the reported
estimate `lamPanNgThreeApprox`. -/
noncomputable def lamPanNgThree : ℍ[ℝ] :=
  panNgSphereCenter + panNgSphereCoeff * panNgSphereParamThree

/-- Exact left eigenvalue $\lambda_4^{\mathrm{exact}} \in \mathcal{S}$ certifying the reported
estimate `lamPanNgFourApprox`. -/
noncomputable def lamPanNgFour : ℍ[ℝ] :=
  panNgSphereCenter + panNgSphereCoeff * panNgSphereParamFour

/-- Defining equation for `lamPanNgOneApprox`. -/
theorem lamPanNgOneApprox_def :
    lamPanNgOneApprox = ⟨-15 / 10, -43 / 100, 15 / 10, 46 / 10⟩ := (rfl)
/-- Defining equation for `lamPanNgThreeApprox`. -/
theorem lamPanNgThreeApprox_def :
    lamPanNgThreeApprox = ⟨-29 / 10, 85 / 100, -12 / 10, 51 / 10⟩ := (rfl)
/-- Defining equation for `lamPanNgFourApprox`. -/
theorem lamPanNgFourApprox_def :
    lamPanNgFourApprox = ⟨-52 / 10, 15 / 10, -25 / 100, 19 / 10⟩ := (rfl)
/-- Defining equation for `panNgSphereParamOne`. -/
theorem panNgSphereParamOne_def :
    panNgSphereParamOne = ⟨0, -1 / 33, 32 / 33, 8 / 33⟩ := (rfl)
/-- Defining equation for `panNgSphereParamThree`. -/
theorem panNgSphereParamThree_def :
    panNgSphereParamThree = ⟨0, 97 / 147, 94 / 147, 58 / 147⟩ := (rfl)
/-- Defining equation for `panNgSphereParamFour`. -/
theorem panNgSphereParamFour_def :
    panNgSphereParamFour = ⟨0, 190 / 255, 98 / 255, -139 / 255⟩ := (rfl)
/-- Defining equation for `lamPanNgOne`. -/
theorem lamPanNgOne_def :
    lamPanNgOne = panNgSphereCenter + panNgSphereCoeff * panNgSphereParamOne := (rfl)
/-- Defining equation for `lamPanNgThree`. -/
theorem lamPanNgThree_def :
    lamPanNgThree = panNgSphereCenter + panNgSphereCoeff * panNgSphereParamThree := (rfl)
/-- Defining equation for `lamPanNgFour`. -/
theorem lamPanNgFour_def :
    lamPanNgFour = panNgSphereCenter + panNgSphereCoeff * panNgSphereParamFour := (rfl)

private theorem norm_panNgSphereParamOne : ‖panNgSphereParamOne‖ = 1 := by
  have hsq : Quaternion.normSq panNgSphereParamOne = 1 := by
    rw [Quaternion.normSq_def']; norm_num [panNgSphereParamOne_def]
  rw [Quaternion.normSq_eq_norm_mul_self] at hsq
  nlinarith [norm_nonneg panNgSphereParamOne]

private theorem norm_panNgSphereParamThree : ‖panNgSphereParamThree‖ = 1 := by
  have hsq : Quaternion.normSq panNgSphereParamThree = 1 := by
    rw [Quaternion.normSq_def']; norm_num [panNgSphereParamThree_def]
  rw [Quaternion.normSq_eq_norm_mul_self] at hsq
  nlinarith [norm_nonneg panNgSphereParamThree]

private theorem norm_panNgSphereParamFour : ‖panNgSphereParamFour‖ = 1 := by
  have hsq : Quaternion.normSq panNgSphereParamFour = 1 := by
    rw [Quaternion.normSq_def']; norm_num [panNgSphereParamFour_def]
  rw [Quaternion.normSq_eq_norm_mul_self] at hsq
  nlinarith [norm_nonneg panNgSphereParamFour]

/-- Certification of all four reported left eigenvalues $\lambda_1, \lambda_2, \lambda_3,
\lambda_4$ in Example 17 (together with $\lambda_0$): exact unit positive-pivot gauged left
eigenpairs on `matPanNgCirc4`, pairwise distinctness of all five eigenvalues, and Euclidean
distance bounds $< 3 / 50$ ($0.06$) to the paper's two-significant-digit estimates. -/
theorem panNgCirc4_reported_eigenvalues_certified :
    (matPanNgCirc4.IsQuatLeftEigenpair lamPanNgOne (vecPanNgSphere panNgSphereParamOne) ∧
      lamPanNgOne ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm (vecPanNgSphere panNgSphereParamOne) = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgOne (vecPanNgSphere panNgSphereParamOne) = 0 ∧
      gaugeMap 0 (vecPanNgSphere panNgSphereParamOne) = 0 ∧
      0 < (vecPanNgSphere panNgSphereParamOne 0).re ∧
      ‖lamPanNgOne - lamPanNgOneApprox‖ < 3 / 50) ∧
    (matPanNgCirc4.IsQuatLeftEigenpair lamPanNgTwo vecPanNgTwo ∧
      lamPanNgTwo ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm vecPanNgTwo = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgTwo vecPanNgTwo = 0 ∧
      gaugeMap 0 vecPanNgTwo = 0 ∧ 0 < (vecPanNgTwo 0).re) ∧
    (matPanNgCirc4.IsQuatLeftEigenpair lamPanNgThree (vecPanNgSphere panNgSphereParamThree) ∧
      lamPanNgThree ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm (vecPanNgSphere panNgSphereParamThree) = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgThree (vecPanNgSphere panNgSphereParamThree) = 0 ∧
      gaugeMap 0 (vecPanNgSphere panNgSphereParamThree) = 0 ∧
      0 < (vecPanNgSphere panNgSphereParamThree 0).re ∧
      ‖lamPanNgThree - lamPanNgThreeApprox‖ < 3 / 50) ∧
    (matPanNgCirc4.IsQuatLeftEigenpair lamPanNgFour (vecPanNgSphere panNgSphereParamFour) ∧
      lamPanNgFour ∈ matPanNgCirc4.quatLeftSpectrum ∧
      quatVecNorm (vecPanNgSphere panNgSphereParamFour) = 1 ∧
      eigenDefect matPanNgCirc4 lamPanNgFour (vecPanNgSphere panNgSphereParamFour) = 0 ∧
      gaugeMap 0 (vecPanNgSphere panNgSphereParamFour) = 0 ∧
      0 < (vecPanNgSphere panNgSphereParamFour 0).re ∧
      ‖lamPanNgFour - lamPanNgFourApprox‖ < 3 / 50) ∧
    (lamPanNgZero ∈ matPanNgCirc4.quatLeftSpectrum ∧
      [lamPanNgZero, lamPanNgOne, lamPanNgTwo, lamPanNgThree, lamPanNgFour].Nodup) := by
  have h1 := isQuatLeftEigenpair_matPanNgCirc4_sphere (w := panNgSphereParamOne) rfl
    norm_panNgSphereParamOne
  have h2 := isQuatLeftEigenpair_matPanNgCirc4_two
  have h3 := isQuatLeftEigenpair_matPanNgCirc4_sphere (w := panNgSphereParamThree) rfl
    norm_panNgSphereParamThree
  have h4 := isQuatLeftEigenpair_matPanNgCirc4_sphere (w := panNgSphereParamFour) rfl
    norm_panNgSphereParamFour
  have h0 := isQuatLeftEigenpair_matPanNgCirc4_zero
  have hd1 : ‖lamPanNgOne - lamPanNgOneApprox‖ < 3 / 50 := by
    have hsq : Quaternion.normSq (lamPanNgOne - lamPanNgOneApprox) < (3 / 50 : ℝ) ^ 2 := by
      rw [Quaternion.normSq_def']
      norm_num [lamPanNgOne_def, lamPanNgOneApprox_def, panNgSphereCenter_def,
        panNgSphereCoeff_def, panNgSphereParamOne_def]
    rw [Quaternion.normSq_eq_norm_mul_self] at hsq
    nlinarith [norm_nonneg (lamPanNgOne - lamPanNgOneApprox)]
  have hd3 : ‖lamPanNgThree - lamPanNgThreeApprox‖ < 3 / 50 := by
    have hsq : Quaternion.normSq (lamPanNgThree - lamPanNgThreeApprox) < (3 / 50 : ℝ) ^ 2 := by
      rw [Quaternion.normSq_def']
      norm_num [lamPanNgThree_def, lamPanNgThreeApprox_def, panNgSphereCenter_def,
        panNgSphereCoeff_def, panNgSphereParamThree_def]
    rw [Quaternion.normSq_eq_norm_mul_self] at hsq
    nlinarith [norm_nonneg (lamPanNgThree - lamPanNgThreeApprox)]
  have hd4 : ‖lamPanNgFour - lamPanNgFourApprox‖ < 3 / 50 := by
    have hsq : Quaternion.normSq (lamPanNgFour - lamPanNgFourApprox) < (3 / 50 : ℝ) ^ 2 := by
      rw [Quaternion.normSq_def']
      norm_num [lamPanNgFour_def, lamPanNgFourApprox_def, panNgSphereCenter_def,
        panNgSphereCoeff_def, panNgSphereParamFour_def]
    rw [Quaternion.normSq_eq_norm_mul_self] at hsq
    nlinarith [norm_nonneg (lamPanNgFour - lamPanNgFourApprox)]
  have hnodup :
      [lamPanNgZero, lamPanNgOne, lamPanNgTwo, lamPanNgThree, lamPanNgFour].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals intro heq; have hre := congr_arg QuaternionAlgebra.re heq
    all_goals norm_num [lamPanNgZero_def, lamPanNgOne_def, lamPanNgTwo_def, lamPanNgThree_def,
      lamPanNgFour_def, panNgSphereCenter_def, panNgSphereCoeff_def, panNgSphereParamOne_def,
      panNgSphereParamThree_def, panNgSphereParamFour_def] at hre
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, hd1⟩,
    h2, ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2, hd3⟩,
    ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2, hd4⟩, h0.2.1, hnodup⟩

end Papers.arxiv_2603_00018
