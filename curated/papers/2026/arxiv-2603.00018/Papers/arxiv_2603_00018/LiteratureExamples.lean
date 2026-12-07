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
public import Papers.arxiv_2603_00018.NewtonConvergence
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Illustrative Literature Examples for Quaternionic Left Eigenvalues

This module formalizes the $2 \times 2$ Huang--So and $3 \times 3$ Mac\'ias-Virg\'os--Pereira-S\'aez
benchmark quaternionic left-eigenvalue examples (Sections 5.1--5.2) analyzed in Sebek's paper on
computing left eigenvalues of quaternion matrices (`arXiv:2603.00018`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00018.matHS25`, `Papers.arxiv_2603_00018.matHS25_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.isSimpleGaugedLeftEigenpair_matHS25_pos`,
  `Papers.arxiv_2603_00018.isSimpleGaugedLeftEigenpair_matHS25_neg`: $2 \times 2$ matrix with
  real left spectrum $\{+\sqrt{2}, -\sqrt{2}\}$ and simple gauged left eigenpairs.
* `Papers.arxiv_2603_00018.matHS26`, `Papers.arxiv_2603_00018.matHS26_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.matHS27`, `Papers.arxiv_2603_00018.matHS27_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.matHS27_quatLeftSpectrum_eq_sphere`,
  `Papers.arxiv_2603_00018.infinite_matHS27_quatLeftSpectrum`: $2 \times 2$ matrices with two
  non-real left eigenvalues and with an infinite $2$-spherical left spectrum.
* `Papers.arxiv_2603_00018.matMVPS19`, `Papers.arxiv_2603_00018.matMVPS19_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.matMVPS38`,
  `Papers.arxiv_2603_00018.neg_i_not_mem_matMVPS38_quatLeftSpectrum`: $3 \times 3$ triangular
  spectrum $\{\mathbf{i}, \mathbf{j}, \mathbf{k}\}$ and non-membership of the pole $-\mathbf{i}$.
* `Papers.arxiv_2603_00018.matMVPS52`, `Papers.arxiv_2603_00018.charMapMVPS52`,
  `Papers.arxiv_2603_00018.mem_matMVPS52_quatLeftSpectrum_iff_charMap`,
  `Papers.arxiv_2603_00018.zero_mem_matMVPS52_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.finrank_range_fderiv_charMapMVPS52_zero`: polynomial characteristic
  map characterization and real differential rank $3$ at $\lambda = 0$.
* `Papers.arxiv_2603_00018.matMVPS55`, `Papers.arxiv_2603_00018.matMVPS55_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.matMVPS55_all_eigenvalues_maximal_rank`: $3 \times 3$ matrix with
  left spectrum $\{\mathbf{k}, 0, -\mathbf{i} - \mathbf{j}\}$ and simple gauged eigenpairs at all
  three left eigenvalues.
* `Papers.arxiv_2603_00018.matMVPS56`, `Papers.arxiv_2603_00018.matMVPS56_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.card_matMVPS56_quatLeftSpectrum`,
  `Papers.arxiv_2603_00018.isSimpleGaugedLeftEigenpair_matMVPS56_zero`,
  `Papers.arxiv_2603_00018.mem_rightRange_matMVPS56_neg_ij`,
  `Papers.arxiv_2603_00018.finrank_ker_gaugedJacobian_matMVPS56_neg_ij`: left-spectrum
  deficiency ($\#\sigma_\ell = 2 < 3$), maximal rank at $0$, and four-real-dimensional Jacobian
  kernel at $-\mathbf{i} - \mathbf{j}$.

## Source correspondence

* `main.tex` (`arXiv:2603.00018`), Sections 5.1--5.2
  (`\label{sec:illustrative_literature_examples}`, lines 1131--1394):
  - Examples 9--11 (`\label{ex:HS_25}`, lines 1142--1245).
  - Examples 12--16 (`\label{ex:MVPS_19}`, lines 1251--1392).

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2603_00018

private theorem two_quat_eq : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
  rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast]; rfl

private theorem three_quat_eq : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := by
  rw [show (3 : ℍ[ℝ]) = ((3 : ℝ) : ℍ[ℝ]) by norm_cast]; rfl

private theorem quat_components_eq {p q : ℍ[ℝ]} (h : p = q) :
    p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 := by
  simp [quatCoordEquiv.finrank_eq]

private theorem sub_diag_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (lam : ℍ[ℝ]) (v : n → ℍ[ℝ]) :
    (A - Matrix.diagonal fun _ ↦ lam) *ᵥ v = A *ᵥ v - lam • v := by
  rw [← eigenDefect_eq_sub_diagonal_mulVec, eigenDefect_def]

/-! ### Two-by-two examples of Huang and So -/

/-- Two-by-two Hermitian quaternion test matrix
$\begin{bmatrix} 0 & 1 + \mathbf{i} \\ 1 - \mathbf{i} & 0 \end{bmatrix}$ having two real left
eigenvalues $\pm \sqrt{2}$. -/
def matHS25 : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![0, ⟨1, 1, 0, 0⟩], ![⟨1, -1, 0, 0⟩, 0]]

/-- Defining equation for `matHS25`. -/
theorem matHS25_def :
    matHS25 = Matrix.of ![![(0 : ℍ[ℝ]), ⟨1, 1, 0, 0⟩], ![⟨1, -1, 0, 0⟩, 0]] := (rfl)

@[simp, grind =] theorem matHS25_zero_zero : matHS25 0 0 = 0 := (rfl)
@[simp, grind =] theorem matHS25_zero_one : matHS25 0 1 = ⟨1, 1, 0, 0⟩ := (rfl)
@[simp, grind =] theorem matHS25_one_zero : matHS25 1 0 = ⟨1, -1, 0, 0⟩ := (rfl)
@[simp, grind =] theorem matHS25_one_one : matHS25 1 1 = 0 := (rfl)

private theorem matHS25_mulVec (v : Fin 2 → ℍ[ℝ]) :
    matHS25 *ᵥ v = ![⟨1, 1, 0, 0⟩ * v 1, ⟨1, -1, 0, 0⟩ * v 0] := by
  funext i; fin_cases i <;> simp [matHS25_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive-pivot gauged left eigenvector of `matHS25` for $+\sqrt{2}$. -/
noncomputable def vecHS25Pos : Fin 2 → ℍ[ℝ] :=
  ![⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩]

/-- Defining equation for `vecHS25Pos`. -/
theorem vecHS25Pos_def :
    vecHS25Pos = ![⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩] := (rfl)

@[simp, grind =] theorem vecHS25Pos_zero : vecHS25Pos 0 = ⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩ := (rfl)
@[simp, grind =] theorem vecHS25Pos_one : vecHS25Pos 1 = ⟨1 / 2, -1 / 2, 0, 0⟩ := (rfl)

/-- Positive-pivot gauged left eigenvector of `matHS25` for $-\sqrt{2}$. -/
noncomputable def vecHS25Neg : Fin 2 → ℍ[ℝ] :=
  ![⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩, ⟨-1 / 2, 1 / 2, 0, 0⟩]

/-- Defining equation for `vecHS25Neg`. -/
theorem vecHS25Neg_def :
    vecHS25Neg = ![⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩, ⟨-1 / 2, 1 / 2, 0, 0⟩] := (rfl)

@[simp, grind =] theorem vecHS25Neg_zero : vecHS25Neg 0 = ⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩ := (rfl)
@[simp, grind =] theorem vecHS25Neg_one : vecHS25Neg 1 = ⟨-1 / 2, 1 / 2, 0, 0⟩ := (rfl)

/-- The two real left eigenvalues $+\sqrt{2}$ and $-\sqrt{2}$ of `matHS25` are distinct. -/
theorem matHS25_eigenvalues_ne : (Real.sqrt 2 : ℍ[ℝ]) ≠ -(Real.sqrt 2 : ℍ[ℝ]) := fun h ↦ by
  have hre := congr_arg QuaternionAlgebra.re h
  simp only [Quaternion.re_neg, Quaternion.re_coe] at hre
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

private theorem isSimpleGaugedLeftEigenpair_matHS25_aux {s : ℝ} (hs_sq : s ^ 2 = 2)
    (hs_ne : s ≠ 0) (v : Fin 2 → ℍ[ℝ])
    (hv : v = ![⟨(Real.sqrt 2)⁻¹, 0, 0, 0⟩, (s * (Real.sqrt 2)⁻¹ / 2 : ℝ) • ⟨1, -1, 0, 0⟩]) :
    IsSimpleGaugedLeftEigenpair matHS25 0 (s : ℍ[ℝ]) v := by
  rw [isSimpleGaugedLeftEigenpair_iff]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_mul : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2.ne'
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have heig : matHS25 *ᵥ v = (s : ℍ[ℝ]) • v := by
    rw [matHS25_mulVec]; (funext i; fin_cases i <;> ext <;> simp [hv]) <;> nlinarith
  have hg : gaugeMap 0 v = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp [gaugeMap_apply_zero, Fin.sum_univ_two, hv, Quaternion.normSq_def']; nlinarith
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [hv]
  refine ⟨heig, hg, by simp [hv, hs2], fun u ↦ ?_, fun mu hmu hmem ↦ ?_⟩
  · refine ⟨fun hu ↦ ?_, fun ⟨q, hq⟩ ↦ by
      rw [hq, mulVec_op_smul, sub_diag_mulVec, heig, sub_self, smul_zero]⟩
    rw [sub_diag_mulVec, matHS25_mulVec] at hu
    have hu1 : ⟨1, -1, 0, 0⟩ * u 0 - (s : ℍ[ℝ]) * u 1 = 0 := congr_fun hu 1
    have hu1_eq : u 1 = (s⁻¹ : ℝ) • (⟨1, -1, 0, 0⟩ * u 0) := by
      have hmul : (s : ℍ[ℝ]) * u 1 = ⟨1, -1, 0, 0⟩ * u 0 := (sub_eq_zero.mp hu1).symm
      calc u 1 = (s⁻¹ : ℝ) • ((s : ℍ[ℝ]) * u 1) := by ext <;> simp [inv_mul_cancel_left₀ hs_ne]
        _ = (s⁻¹ : ℝ) • (⟨1, -1, 0, 0⟩ * u 0) := by rw [hmul]
    have hs_inv : Real.sqrt 2 * (s * (Real.sqrt 2)⁻¹ / 2) = s⁻¹ :=
      eq_inv_of_mul_eq_one_left (by nlinarith)
    refine ⟨Real.sqrt 2 • u 0, funext fun i ↦ ?_⟩
    fin_cases i
    · ext <;> simp [hv, MulOpposite.smul_eq_mul_unop]
    · change u 1 = v 1 * (Real.sqrt 2 • u 0)
      have hv1 : v 1 = (s * (Real.sqrt 2)⁻¹ / 2 : ℝ) • ⟨1, -1, 0, 0⟩ := by rw [hv]; rfl
      rw [hv1, hu1_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_comm _ (Real.sqrt 2), hs_inv]
  · obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
    rw [sub_diag_mulVec, matHS25_mulVec] at hw
    have hw0 : ⟨1, 1, 0, 0⟩ * w 1 - (s : ℍ[ℝ]) * w 0 = mu * v 0 := congr_fun hw 0
    have hw1 : ⟨1, -1, 0, 0⟩ * w 0 - (s : ℍ[ℝ]) * w 1 = mu * v 1 := congr_fun hw 1
    have hs_q : (s : ℍ[ℝ]) * (s : ℍ[ℝ]) = 2 := by
      rw [← Quaternion.coe_mul, ← sq, hs_sq]; norm_cast
    have h11 : (⟨1, -1, 0, 0⟩ : ℍ[ℝ]) * ⟨1, 1, 0, 0⟩ = 2 := by
      (ext <;> simp [two_quat_eq]); norm_num
    have hs_comm : (s : ℍ[ℝ]) * ⟨1, -1, 0, 0⟩ = ⟨1, -1, 0, 0⟩ * (s : ℍ[ℝ]) := by
      ext <;> simp
    have hcomb : ⟨1, -1, 0, 0⟩ * (⟨1, 1, 0, 0⟩ * w 1 - (s : ℍ[ℝ]) * w 0) +
        (s : ℍ[ℝ]) * (⟨1, -1, 0, 0⟩ * w 0 - (s : ℍ[ℝ]) * w 1) = 0 := by
      rw [mul_sub, mul_sub, ← mul_assoc, h11, ← mul_assoc, ← mul_assoc, hs_comm, ← mul_assoc, hs_q]
      abel
    rw [hw0, hw1] at hcomb
    have hv0_eq : mu * v 0 = (Real.sqrt 2)⁻¹ • mu := by rw [hv]; ext <;> simp <;> ring
    have hsc : s * (s * (Real.sqrt 2)⁻¹ / 2) = (Real.sqrt 2)⁻¹ := by nlinarith
    have hv1_eq : (s : ℍ[ℝ]) * (mu * v 1) = (Real.sqrt 2)⁻¹ • (mu * ⟨1, -1, 0, 0⟩) := by
      have hv1 : v 1 = (s * (Real.sqrt 2)⁻¹ / 2 : ℝ) • ⟨1, -1, 0, 0⟩ := by rw [hv]; rfl
      have hms : (s : ℍ[ℝ]) * ((s * (Real.sqrt 2)⁻¹ / 2 : ℝ) • (mu * ⟨1, -1, 0, 0⟩)) =
          (s * (s * (Real.sqrt 2)⁻¹ / 2)) • (mu * ⟨1, -1, 0, 0⟩) := by ext <;> simp <;> ring
      rw [hv1, Algebra.mul_smul_comm, hms, hsc]
    rw [hv0_eq, hv1_eq, mul_smul_comm, ← smul_add] at hcomb
    have hanti := (smul_eq_zero.mp hcomb).resolve_left (inv_ne_zero hs2.ne')
    rcases quat_components_eq hanti with ⟨hre, himI, himJ, himK⟩
    simp at hre himI himJ himK
    exact hmu (by ext <;> simp <;> linarith)

/-- `(Real.sqrt 2, vecHS25Pos)` is a simple gauged left eigenpair of `matHS25` at pivot $0$. -/
theorem isSimpleGaugedLeftEigenpair_matHS25_pos :
    IsSimpleGaugedLeftEigenpair matHS25 0 (Real.sqrt 2 : ℍ[ℝ]) vecHS25Pos := by
  refine isSimpleGaugedLeftEigenpair_matHS25_aux (Real.sq_sqrt (by norm_num))
    (Real.sqrt_pos.mpr (by norm_num)).ne' vecHS25Pos (funext fun i ↦ ?_)
  fin_cases i
  · rfl
  · have h1 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext <;> simp; linarith

/-- `(-Real.sqrt 2, vecHS25Neg)` is a simple gauged left eigenpair of `matHS25` at pivot $0$. -/
theorem isSimpleGaugedLeftEigenpair_matHS25_neg :
    IsSimpleGaugedLeftEigenpair matHS25 0 (-(Real.sqrt 2 : ℍ[ℝ])) vecHS25Neg := by
  rw [show (-(Real.sqrt 2 : ℍ[ℝ])) = ((-Real.sqrt 2 : ℝ) : ℍ[ℝ]) by simp]
  refine isSimpleGaugedLeftEigenpair_matHS25_aux (by rw [neg_sq, Real.sq_sqrt (by norm_num)])
    (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') vecHS25Neg (funext fun i ↦ ?_)
  fin_cases i
  · rfl
  · have h1 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext <;> simp; linarith

/-- The quaternionic left spectrum of `matHS25` is $\{+\sqrt{2}, -\sqrt{2}\}$. -/
theorem matHS25_quatLeftSpectrum :
    matHS25.quatLeftSpectrum = {(Real.sqrt 2 : ℍ[ℝ]), -(Real.sqrt 2 : ℍ[ℝ])} := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, h⟩ ↦ ?_, ?_⟩
  · have h12 := Matrix.isQuatLeftEigenpair_iff.mp h
    have hx0 : x 0 ≠ 0 := fun hz ↦ h12.1 <| funext fun i ↦ by
      have hr0 : ⟨1, 1, 0, 0⟩ * x 1 = 0 := by
        simpa [matHS25_mulVec, hz] using congr_fun h12.2 0
      have hx1 : x 1 = 0 :=
        (mul_eq_zero.mp hr0).resolve_left (fun hc ↦ by simpa using congr_arg (·.re) hc)
      fin_cases i <;> simp [hz, hx1]
    have hy := Matrix.isQuatLeftEigenpair_iff.mp (h.op_smul (inv_ne_zero hx0))
    set y := MulOpposite.op (x 0)⁻¹ • x
    have hy0 : y 0 = 1 := by simp [y, MulOpposite.smul_eq_mul_unop, mul_inv_cancel₀ hx0]
    have hr0 : ⟨1, 1, 0, 0⟩ * y 1 = lam := by
      simpa [matHS25_mulVec, hy0] using congr_fun hy.2 0
    have hr1 : ⟨1, -1, 0, 0⟩ = lam * y 1 := by
      simpa [matHS25_mulVec, hy0] using congr_fun hy.2 1
    have hy1_two : (2 : ℍ[ℝ]) * y 1 = ⟨1, -1, 0, 0⟩ * lam := by
      calc (2 : ℍ[ℝ]) * y 1 = (⟨1, -1, 0, 0⟩ * ⟨1, 1, 0, 0⟩) * y 1 := by
            congr 1; (ext <;> simp [two_quat_eq]); norm_num
        _ = ⟨1, -1, 0, 0⟩ * lam := by rw [mul_assoc, hr0]
    have hquad : lam * (⟨1, -1, 0, 0⟩ * lam) = ⟨2, -2, 0, 0⟩ := by
      calc lam * (⟨1, -1, 0, 0⟩ * lam) = lam * ((2 : ℍ[ℝ]) * y 1) := by rw [← hy1_two]
        _ = (lam * y 1) * (2 : ℍ[ℝ]) := by ext <;> simp [two_quat_eq] <;> ring
        _ = ⟨1, -1, 0, 0⟩ * (2 : ℍ[ℝ]) := by rw [← hr1]
        _ = ⟨2, -2, 0, 0⟩ := by ext <;> simp [two_quat_eq]
    rcases quat_components_eq hquad with ⟨hre, himI, himJ, himK⟩
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] at hre himI himJ himK
    have hab_sq : lam.re ^ 2 - lam.imI ^ 2 = 2 := by nlinarith
    have hab_ne : lam.re + lam.imI ≠ 0 := fun hsum ↦ by
      have h1 : lam.re = -lam.imI := eq_neg_of_add_eq_zero_left hsum
      rw [h1, neg_sq, sub_self] at hab_sq
      norm_num at hab_sq
    have hc0 : lam.imJ = 0 :=
      (mul_eq_zero.mp (show 2 * (lam.re + lam.imI) * lam.imJ = 0 by nlinarith)).resolve_left
        fun h1 ↦ hab_ne (by linarith)
    have hd0 : lam.imK = 0 :=
      (mul_eq_zero.mp (show 2 * (lam.re + lam.imI) * lam.imK = 0 by nlinarith)).resolve_left
        fun h1 ↦ hab_ne (by linarith)
    have hb0 : lam.imI = 0 := by
      rcases mul_eq_zero.mp (show lam.re * lam.imI = 0 by nlinarith) with ha0 | hb0
      · exfalso; nlinarith [sq_nonneg lam.imI]
      · exact hb0
    have ha_sq : (lam.re - Real.sqrt 2) * (lam.re + Real.sqrt 2) = 0 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rcases mul_eq_zero.mp ha_sq with hpos | hneg
    · left; (ext <;> simp [hc0, hd0, hb0]); linarith
    · right; (ext <;> simp [hc0, hd0, hb0]); linarith
  · rintro (rfl | rfl)
    · exact ⟨vecHS25Pos, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matHS25_pos.pivot_ne_zero (congr_fun h0 0),
          isSimpleGaugedLeftEigenpair_matHS25_pos.mulVec_eq⟩⟩
    · exact ⟨vecHS25Neg, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matHS25_neg.pivot_ne_zero (congr_fun h0 0),
          isSimpleGaugedLeftEigenpair_matHS25_neg.mulVec_eq⟩⟩

/-- Two-by-two quaternion test matrix
$\begin{bmatrix} 0 & \mathbf{i} \\ \mathbf{j} & 1 \end{bmatrix}$ having two non-real left
eigenvalues. -/
def matHS26 : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![0, ⟨0, 1, 0, 0⟩], ![⟨0, 0, 1, 0⟩, 1]]

/-- Defining equation for `matHS26`. -/
theorem matHS26_def :
    matHS26 = Matrix.of ![![(0 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩], ![⟨0, 0, 1, 0⟩, 1]] := (rfl)

@[simp, grind =] theorem matHS26_zero_zero : matHS26 0 0 = 0 := (rfl)
@[simp, grind =] theorem matHS26_zero_one : matHS26 0 1 = ⟨0, 1, 0, 0⟩ := (rfl)
@[simp, grind =] theorem matHS26_one_zero : matHS26 1 0 = ⟨0, 0, 1, 0⟩ := (rfl)
@[simp, grind =] theorem matHS26_one_one : matHS26 1 1 = 1 := (rfl)

/-- First non-real left eigenvalue $(1 + \mathbf{i} + \mathbf{j} - \mathbf{k}) / 2$ of `matHS26`. -/
noncomputable def lamHS26Pos : ℍ[ℝ] := ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩

/-- Defining equation for `lamHS26Pos`. -/
theorem lamHS26Pos_def : lamHS26Pos = ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩ := (rfl)

/-- Second non-real left eigenvalue $(1 - \mathbf{i} - \mathbf{j} - \mathbf{k}) / 2$ of
`matHS26`. -/
noncomputable def lamHS26Neg : ℍ[ℝ] := ⟨1 / 2, -1 / 2, -1 / 2, -1 / 2⟩

/-- Defining equation for `lamHS26Neg`. -/
theorem lamHS26Neg_def : lamHS26Neg = ⟨1 / 2, -1 / 2, -1 / 2, -1 / 2⟩ := (rfl)

/-- The two left eigenvalues `lamHS26Pos` and `lamHS26Neg` of `matHS26` are distinct. -/
theorem lamHS26Pos_ne_lamHS26Neg : lamHS26Pos ≠ lamHS26Neg := fun h ↦ by
  have hi := congr_arg QuaternionAlgebra.imI h
  norm_num [lamHS26Pos_def, lamHS26Neg_def] at hi

/-- The quaternionic left spectrum of `matHS26` equals `{lamHS26Pos, lamHS26Neg}`. -/
theorem matHS26_quatLeftSpectrum :
    matHS26.quatLeftSpectrum = {lamHS26Pos, lamHS26Neg} := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, h⟩ ↦ ?_, ?_⟩
  · have h12 := Matrix.isQuatLeftEigenpair_iff.mp h
    have hx0 : x 0 ≠ 0 := fun hz ↦ h12.1 <| funext fun i ↦ by
      have hr0 : ⟨0, 1, 0, 0⟩ * x 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz] using congr_fun h12.2 0
      have hx1 : x 1 = 0 :=
        (mul_eq_zero.mp hr0).resolve_left (fun hc ↦ by simpa using congr_arg (·.imI) hc)
      fin_cases i <;> simp [hz, hx1]
    have hy := Matrix.isQuatLeftEigenpair_iff.mp (h.op_smul (inv_ne_zero hx0))
    set y := MulOpposite.op (x 0)⁻¹ • x
    have hy0 : y 0 = 1 := by simp [y, MulOpposite.smul_eq_mul_unop, mul_inv_cancel₀ hx0]
    have hr0 : ⟨0, 1, 0, 0⟩ * y 1 = lam := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0] using congr_fun hy.2 0
    have hy1 : y 1 = ⟨0, -1, 0, 0⟩ * lam := by
      calc y 1 = (⟨0, -1, 0, 0⟩ * ⟨0, 1, 0, 0⟩) * y 1 := by
            rw [show (⟨0, -1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = 1 by ext <;> norm_num, one_mul]
        _ = ⟨0, -1, 0, 0⟩ * lam := by rw [mul_assoc, hr0]
    have hr1 : ⟨0, 0, 1, 0⟩ + ⟨0, -1, 0, 0⟩ * lam = lam * (⟨0, -1, 0, 0⟩ * lam) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0, hy1] using congr_fun hy.2 1
    rcases quat_components_eq hr1 with ⟨hre, himI, himJ, himK⟩
    simp only [QuaternionAlgebra.re_add, Quaternion.re_mul, zero_mul, neg_mul, one_mul,
      sub_neg_eq_add, zero_add, sub_zero, Quaternion.imI_mul, add_zero, mul_neg,
      Quaternion.imJ_mul, Quaternion.imK_mul, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add] at hre himI himJ himK
    have hb_ne : lam.imI ≠ 0 := fun hb0 ↦ by
      have hc0 : lam.imJ = 0 := by nlinarith
      have hd1 : lam.imK = -1 := by nlinarith
      nlinarith [sq_nonneg (lam.re - 1 / 2)]
    have ha : lam.re = 1 / 2 := by
      linarith [(mul_eq_zero.mp (show lam.imI * (2 * lam.re - 1) = 0 by nlinarith)).resolve_left
        hb_ne]
    have hc_sq : lam.imJ ^ 2 = 4 * lam.imI ^ 2 * lam.imK ^ 2 := by
      rw [show lam.imJ = -2 * lam.imI * lam.imK by nlinarith]; ring
    have hd_sq : (1 + 4 * lam.imI ^ 2) * (lam.imK ^ 2 - 1 / 4) = 0 := by nlinarith
    have hpos_b : 1 + 4 * lam.imI ^ 2 ≠ 0 := by positivity
    have hd_val : lam.imK = -1 / 2 := by
      have hsq0 := (mul_eq_zero.mp hd_sq).resolve_left hpos_b
      rcases mul_eq_zero.mp (show (lam.imK - 1 / 2) * (lam.imK + 1 / 2) = 0 by nlinarith) with
        hp | hn
      · exfalso; nlinarith [sq_nonneg lam.imI]
      · linarith
    rcases mul_eq_zero.mp (show (lam.imI - 1 / 2) * (lam.imI + 1 / 2) = 0 by nlinarith) with
      hbp | hbn
    · left; ext <;> simp [lamHS26Pos_def, ha, hd_val] <;> nlinarith
    · right; ext <;> simp [lamHS26Neg_def, ha, hd_val] <;> nlinarith
  · rintro (rfl | rfl)
    · refine ⟨![1, ⟨0, -1, 0, 0⟩ * lamHS26Pos], Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩⟩
      fin_cases i <;>
        (ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lamHS26Pos_def] <;> norm_num)
    · refine ⟨![1, ⟨0, -1, 0, 0⟩ * lamHS26Neg], Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩⟩
      fin_cases i <;>
        (ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lamHS26Neg_def] <;> norm_num)

/-- Two-by-two quaternion test matrix
$\begin{bmatrix} 2 & \mathbf{i} \\ -\mathbf{i} & 2 \end{bmatrix}$ having a spherical left
spectrum. -/
def matHS27 : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![2, ⟨0, 1, 0, 0⟩], ![⟨0, -1, 0, 0⟩, 2]]

/-- Defining equation for `matHS27`. -/
theorem matHS27_def :
    matHS27 = Matrix.of ![![(2 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩], ![⟨0, -1, 0, 0⟩, 2]] := (rfl)

@[simp, grind =] theorem matHS27_zero_zero : matHS27 0 0 = 2 := (rfl)
@[simp, grind =] theorem matHS27_zero_one : matHS27 0 1 = ⟨0, 1, 0, 0⟩ := (rfl)
@[simp, grind =] theorem matHS27_one_zero : matHS27 1 0 = ⟨0, -1, 0, 0⟩ := (rfl)
@[simp, grind =] theorem matHS27_one_one : matHS27 1 1 = 2 := (rfl)

/-- Parametric $2$-sphere formula for the quaternionic left spectrum of `matHS27`. -/
theorem matHS27_quatLeftSpectrum :
    matHS27.quatLeftSpectrum =
      {lam : ℍ[ℝ] | ∃ β γ δ : ℝ, β ^ 2 + γ ^ 2 + δ ^ 2 = 1 ∧ lam = ⟨2 - β, 0, -δ, γ⟩} := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Set.mem_ofPred]
  refine ⟨fun ⟨x, h⟩ ↦ ?_, fun ⟨β, γ, δ, hsph, hlam⟩ ↦ ?_⟩
  · have h12 := Matrix.isQuatLeftEigenpair_iff.mp h
    have hx0 : x 0 ≠ 0 := fun hz ↦ h12.1 <| funext fun i ↦ by
      have hr0 : ⟨0, 1, 0, 0⟩ * x 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz] using congr_fun h12.2 0
      have hx1 : x 1 = 0 :=
        (mul_eq_zero.mp hr0).resolve_left (fun hc ↦ by simpa using congr_arg (·.imI) hc)
      fin_cases i <;> simp [hz, hx1]
    have hy := Matrix.isQuatLeftEigenpair_iff.mp (h.op_smul (inv_ne_zero hx0))
    set y := MulOpposite.op (x 0)⁻¹ • x
    have hy0 : y 0 = 1 := by simp [y, MulOpposite.smul_eq_mul_unop, mul_inv_cancel₀ hx0]
    set w : ℍ[ℝ] := lam - 2
    have hr0 : ⟨0, 1, 0, 0⟩ * y 1 = w :=
      eq_sub_of_add_eq' (by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0] using congr_fun hy.2 0)
    have hy1 : y 1 = ⟨0, -1, 0, 0⟩ * w := by
      calc y 1 = (⟨0, -1, 0, 0⟩ * ⟨0, 1, 0, 0⟩) * y 1 := by
            rw [show (⟨0, -1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = 1 by ext <;> norm_num, one_mul]
        _ = ⟨0, -1, 0, 0⟩ * w := by rw [mul_assoc, hr0]
    have hquad : w * (⟨0, -1, 0, 0⟩ * w) = ⟨0, -1, 0, 0⟩ := by
      have h1 : ⟨0, -1, 0, 0⟩ + (2 : ℍ[ℝ]) * y 1 = lam * y 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0] using congr_fun hy.2 1
      have hsub : w * y 1 = ⟨0, -1, 0, 0⟩ := by rw [sub_mul, ← h1, add_sub_cancel_right]
      rwa [hy1] at hsub
    rcases quat_components_eq hquad with ⟨hre, himI, himJ, himK⟩
    simp only [Quaternion.re_mul, zero_mul, neg_mul, one_mul, sub_neg_eq_add, zero_add, sub_zero,
      Quaternion.imI_mul, add_zero, mul_neg, Quaternion.imJ_mul,
      Quaternion.imK_mul] at hre himI himJ himK
    have hb0 : w.imI = 0 := by
      by_contra hb_ne
      have hu0 : w.re = 0 :=
        (mul_eq_zero.mp (show w.imI * w.re = 0 by nlinarith)).resolve_left hb_ne
      have hc0 : w.imJ = 0 :=
        (mul_eq_zero.mp (show w.imI * w.imJ = 0 by nlinarith)).resolve_left hb_ne
      have hd0 : w.imK = 0 :=
        (mul_eq_zero.mp (show w.imI * w.imK = 0 by nlinarith)).resolve_left hb_ne
      nlinarith [sq_nonneg w.imI]
    refine ⟨-w.re, w.imK, -w.imJ, by nlinarith, ?_⟩
    rw [(sub_add_cancel lam 2).symm]
    change w + 2 = ⟨2 - -w.re, 0, - -w.imJ, w.imK⟩
    ext <;> simp [hb0, two_quat_eq, add_comm]
  · subst hlam
    refine ⟨![1, ⟨0, -1, 0, 0⟩ * ⟨-β, 0, -δ, γ⟩], Matrix.isQuatLeftEigenpair_iff.mpr
      ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0), funext fun i ↦ ?_⟩⟩
    fin_cases i
    · (ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, two_quat_eq]); ring
    · (ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, two_quat_eq]) <;> nlinarith

/-- Geometric characterization of `matHS27.quatLeftSpectrum` as the unit $2$-sphere centered at
$2$ in the hyperplane $\{q \in \mathbb{H} \mid q.\mathrm{imI} = 0\}$. -/
theorem matHS27_quatLeftSpectrum_eq_sphere :
    matHS27.quatLeftSpectrum = {lam : ℍ[ℝ] | lam.imI = 0 ∧ ‖lam - 2‖ = 1} := by
  rw [matHS27_quatLeftSpectrum]
  ext lam; simp only [Set.mem_ofPred]
  refine ⟨fun ⟨β, γ, δ, hsph, hlam⟩ ↦ ?_, fun ⟨himI, hnorm⟩ ↦ ?_⟩
  · subst hlam
    refine ⟨rfl, ?_⟩
    have hnsq : Quaternion.normSq ((⟨2 - β, 0, -δ, γ⟩ : ℍ[ℝ]) - 2) = 1 := by
      rw [Quaternion.normSq_def']; simp [two_quat_eq]; nlinarith
    rw [Quaternion.normSq_eq_norm_mul_self] at hnsq
    nlinarith [norm_nonneg ((⟨2 - β, 0, -δ, γ⟩ : ℍ[ℝ]) - 2)]
  · have hnsq : Quaternion.normSq (lam - 2) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]
    rw [Quaternion.normSq_def'] at hnsq
    simp only [two_quat_eq, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, himI] at hnsq
    exact ⟨2 - lam.re, lam.imK, -lam.imJ, by nlinarith, by ext <;> simp [himI]⟩

/-- The quaternionic left spectrum of `matHS27` is infinite. -/
theorem infinite_matHS27_quatLeftSpectrum : matHS27.quatLeftSpectrum.Infinite := by
  rw [matHS27_quatLeftSpectrum]
  let f : ℕ → ℍ[ℝ] := fun k ↦
    let t : ℝ := (k : ℝ) + 1
    ⟨2 - (1 - t ^ 2) / (1 + t ^ 2), 0, 0, 2 * t / (1 + t ^ 2)⟩
  refine Set.infinite_of_injective_forall_mem (f := f) (fun k₁ k₂ heq ↦ ?_) (fun k ↦ ?_)
  · dsimp [f] at heq
    set t₁ : ℝ := (k₁ : ℝ) + 1
    set t₂ : ℝ := (k₂ : ℝ) + 1
    have h1 : 0 < 1 + t₁ ^ 2 := by positivity
    have h2 : 0 < 1 + t₂ ^ 2 := by positivity
    have hre := congr_arg QuaternionAlgebra.re heq
    simp only at hre
    have hfrac : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) :=
      (div_eq_div_iff h1.ne' h2.ne').mp (by linarith)
    have htsq : (t₁ - t₂) * (t₁ + t₂) = 0 := by nlinarith
    have ht_pos : 0 < t₁ + t₂ := by positivity
    have ht_eq : t₁ = t₂ := by linarith [(mul_eq_zero.mp htsq).resolve_right ht_pos.ne']
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂)
  · set t : ℝ := (k : ℝ) + 1
    have hpos : (1 + t ^ 2) ≠ 0 := by positivity
    refine ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0, ?_, by simp [f, t]⟩
    field_simp [hpos]; ring

/-! ### Three-by-three examples: triangularity and rational-elimination poles -/

/-- Three-by-three lower-triangular quaternion matrix with diagonal $(\mathbf{i}, \mathbf{j},
\mathbf{k})$. -/
def matMVPS19 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![⟨0, 1, 0, 0⟩, 0, 0],
              ![⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0],
              ![⟨0, -3, 0, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 0, 1⟩]]

/-- Defining equation for `matMVPS19`. -/
theorem matMVPS19_def :
    matMVPS19 = Matrix.of ![![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), 0, 0],
                            ![⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, 0],
                            ![⟨0, -3, 0, 0⟩, ⟨0, 0, 0, 2⟩, ⟨0, 0, 0, 1⟩]] := (rfl)

/-- `matMVPS19` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem matMVPS19_lowerTriangular : matMVPS19.BlockTriangular OrderDual.toDual := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals rfl

/-- The quaternionic left spectrum of `matMVPS19` is $\{\mathbf{i}, \mathbf{j}, \mathbf{k}\}$. -/
theorem matMVPS19_quatLeftSpectrum :
    matMVPS19.quatLeftSpectrum = {⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩} := by
  rw [Matrix.quatLeftSpectrum_eq_range_diag_of_lowerTriangular matMVPS19_lowerTriangular]
  ext μ; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `matMVPS19` has exactly three distinct left eigenvalues. -/
theorem card_matMVPS19_quatLeftSpectrum : Nat.card matMVPS19.quatLeftSpectrum = 3 := by
  classical
  rw [matMVPS19_quatLeftSpectrum]
  have hij : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ≠ ⟨0, 0, 1, 0⟩ := fun h ↦ by
    simpa using congr_arg QuaternionAlgebra.imI h
  have hik : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ≠ ⟨0, 0, 0, 1⟩ := fun h ↦ by
    simpa using congr_arg QuaternionAlgebra.imI h
  have hjk : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ ⟨0, 0, 0, 1⟩ := fun h ↦ by
    simpa using congr_arg QuaternionAlgebra.imJ h
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · simp [hjk]
  · simp [hij, hik]

/-- Three-by-three quaternion matrix whose rational-elimination pole $\pi_A = -\mathbf{i}$ is not
a left eigenvalue. -/
def matMVPS38 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![0, ⟨0, 1, 0, 0⟩, 1],
              ![⟨0, 3, 0, -1⟩, 0, 1],
              ![⟨0, 0, 0, 1⟩, ⟨-1, 0, 1, 1⟩, 0]]

/-- Defining equation for `matMVPS38`. -/
theorem matMVPS38_def :
    matMVPS38 = Matrix.of ![![(0 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩, 1],
                            ![⟨0, 3, 0, -1⟩, 0, 1],
                            ![⟨0, 0, 0, 1⟩, ⟨-1, 0, 1, 1⟩, 0]] := (rfl)

private theorem matMVPS38_mulVec (v : Fin 3 → ℍ[ℝ]) :
    matMVPS38 *ᵥ v =
      ![⟨0, 1, 0, 0⟩ * v 1 + v 2,
        ⟨0, 3, 0, -1⟩ * v 0 + v 2,
        ⟨0, 0, 0, 1⟩ * v 0 + ⟨-1, 0, 1, 1⟩ * v 1] := by
  funext i; fin_cases i <;> simp [matMVPS38_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The pole $-\mathbf{i}$ does not belong to `matMVPS38.quatLeftSpectrum`. -/
theorem neg_i_not_mem_matMVPS38_quatLeftSpectrum :
    (⟨0, -1, 0, 0⟩ : ℍ[ℝ]) ∉ matMVPS38.quatLeftSpectrum := by
  rw [Matrix.mem_quatLeftSpectrum_iff]
  rintro ⟨x, h⟩
  obtain ⟨hx_ne, hx⟩ := Matrix.isQuatLeftEigenpair_iff.mp h
  rw [matMVPS38_mulVec] at hx
  have hr0 : ⟨0, 1, 0, 0⟩ * x 1 + x 2 = ⟨0, -1, 0, 0⟩ * x 0 := congr_fun hx 0
  have hr1 : ⟨0, 3, 0, -1⟩ * x 0 + x 2 = ⟨0, -1, 0, 0⟩ * x 1 := congr_fun hx 1
  have hr2 : ⟨0, 0, 0, 1⟩ * x 0 + ⟨-1, 0, 1, 1⟩ * x 1 = ⟨0, -1, 0, 0⟩ * x 2 := congr_fun hx 2
  have hx0_mul : (⟨0, 2, 0, -1⟩ : ℍ[ℝ]) * x 0 = 0 := by
    have hdiff : (⟨0, 3, 0, -1⟩ * x 0 + x 2) - (⟨0, 1, 0, 0⟩ * x 1 + x 2) =
        ⟨0, -1, 0, 0⟩ * x 1 - ⟨0, -1, 0, 0⟩ * x 0 := by rw [hr1, hr0]
    ext <;>
      (have hc := congr_arg QuaternionAlgebra.re hdiff
       have hi := congr_arg QuaternionAlgebra.imI hdiff
       have hj := congr_arg QuaternionAlgebra.imJ hdiff
       have hk := congr_arg QuaternionAlgebra.imK hdiff
       simp at hc hi hj hk ⊢; linarith)
  have hx0 : x 0 = 0 :=
    (mul_eq_zero.mp hx0_mul).resolve_left (fun hc ↦ by simpa using congr_arg (·.imI) hc)
  have hx2_eq : x 2 = -⟨0, 1, 0, 0⟩ * x 1 := by
    rw [hx0, mul_zero] at hr0; rw [neg_mul]; exact eq_neg_of_add_eq_zero_right hr0
  rw [hx0, hx2_eq, mul_zero, zero_add] at hr2
  have hx1_mul : (⟨0, 0, 1, 1⟩ : ℍ[ℝ]) * x 1 = 0 := by
    ext <;>
      (have hc := congr_arg QuaternionAlgebra.re hr2
       have hi := congr_arg QuaternionAlgebra.imI hr2
       have hj := congr_arg QuaternionAlgebra.imJ hr2
       have hk := congr_arg QuaternionAlgebra.imK hr2
       simp at hc hi hj hk ⊢; linarith)
  have hx1 : x 1 = 0 :=
    (mul_eq_zero.mp hx1_mul).resolve_left (fun hc ↦ by simpa using congr_arg (·.imJ) hc)
  have hx2 : x 2 = 0 := by rw [hx2_eq, hx1, mul_zero]
  exact hx_ne <| funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2]

/-- Equivalently, $A_{38} + \mathbf{i} I_3$ is invertible in $M_3(\mathbb{H})$. -/
theorem isUnit_matMVPS38_sub_neg_i :
    IsUnit (matMVPS38 - Matrix.diagonal fun _ ↦ (⟨0, -1, 0, 0⟩ : ℍ[ℝ])) :=
  not_not.mp (Matrix.mem_quatLeftSpectrum_iff_not_isUnit.not.mp
    neg_i_not_mem_matMVPS38_quatLeftSpectrum)

/-! ### Three-by-three example with rank-3 characteristic differential at zero -/

/-- Three-by-three quaternion companion-like matrix with $\lambda = 0$ in its left spectrum and a
characteristic map differential of real rank $3$ at $\lambda = 0$. -/
def matMVPS52 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![⟨0, 0, 1, 0⟩, 1, 0],
              ![⟨0, 2, 0, 0⟩, ⟨0, 0, 0, -1⟩, 1],
              ![⟨2, -1, -2, 0⟩, ⟨-1, 0, -1, 1⟩, ⟨0, -1, 0, -1⟩]]

/-- Defining equation for `matMVPS52`. -/
theorem matMVPS52_def :
    matMVPS52 = Matrix.of ![![(⟨0, 0, 1, 0⟩ : ℍ[ℝ]), 1, 0],
                            ![⟨0, 2, 0, 0⟩, ⟨0, 0, 0, -1⟩, 1],
                            ![⟨2, -1, -2, 0⟩, ⟨-1, 0, -1, 1⟩, ⟨0, -1, 0, -1⟩]] := (rfl)

private theorem matMVPS52_mulVec (v : Fin 3 → ℍ[ℝ]) :
    matMVPS52 *ᵥ v =
      ![⟨0, 0, 1, 0⟩ * v 0 + v 1,
        ⟨0, 2, 0, 0⟩ * v 0 + ⟨0, 0, 0, -1⟩ * v 1 + v 2,
        ⟨2, -1, -2, 0⟩ * v 0 + ⟨-1, 0, -1, 1⟩ * v 1 + ⟨0, -1, 0, -1⟩ * v 2] := by
  funext i; fin_cases i <;> simp [matMVPS52_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Cubic polynomial characteristic map obtained by exact elimination of $x_1$ and $x_2$ in
$(A_{52} - \lambda I_3) x = 0$. -/
def charMapMVPS52 (lam : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨2, -1, -2, 0⟩ + ⟨-1, 0, -1, 1⟩ * (lam - ⟨0, 0, 1, 0⟩) +
    (⟨0, -1, 0, -1⟩ - lam) *
      (⟨0, -2, 0, 0⟩ + (lam + ⟨0, 0, 0, 1⟩) * (lam - ⟨0, 0, 1, 0⟩))

/-- Defining equation for `charMapMVPS52`. -/
theorem charMapMVPS52_def (lam : ℍ[ℝ]) :
    charMapMVPS52 lam =
      ⟨2, -1, -2, 0⟩ + ⟨-1, 0, -1, 1⟩ * (lam - ⟨0, 0, 1, 0⟩) +
        (⟨0, -1, 0, -1⟩ - lam) *
          (⟨0, -2, 0, 0⟩ + (lam + ⟨0, 0, 0, 1⟩) * (lam - ⟨0, 0, 1, 0⟩)) := (rfl)

@[simp, grind =]
theorem charMapMVPS52_zero : charMapMVPS52 0 = 0 := by
  rw [charMapMVPS52_def]; ext <;> norm_num

/-- Explicit right-kernel generator $(1, -\mathbf{j}, -\mathbf{i})^{\mathsf{T}}$ of `matMVPS52`
at $\lambda = 0$. -/
def kerGenMVPS52Zero : Fin 3 → ℍ[ℝ] := ![1, ⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩]

/-- Defining equation for `kerGenMVPS52Zero`. -/
theorem kerGenMVPS52Zero_def :
    kerGenMVPS52Zero = ![(1 : ℍ[ℝ]), ⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩] := (rfl)

/-- Exact elimination characterization of `matMVPS52.quatLeftSpectrum` via `charMapMVPS52`. -/
theorem mem_matMVPS52_quatLeftSpectrum_iff_charMap (lam : ℍ[ℝ]) :
    lam ∈ matMVPS52.quatLeftSpectrum ↔ charMapMVPS52 lam = 0 := by
  rw [Matrix.mem_quatLeftSpectrum_iff]
  set p₁ : ℍ[ℝ] := lam - ⟨0, 0, 1, 0⟩
  set p₂ : ℍ[ℝ] := ⟨0, -2, 0, 0⟩ + (lam + ⟨0, 0, 0, 1⟩) * p₁
  refine ⟨fun ⟨x, h⟩ ↦ ?_, fun hchar ↦ ?_⟩
  · obtain ⟨hx_ne, hx⟩ := Matrix.isQuatLeftEigenpair_iff.mp h
    rw [matMVPS52_mulVec] at hx
    have hr0 : ⟨0, 0, 1, 0⟩ * x 0 + x 1 = lam * x 0 := congr_fun hx 0
    have hr1 : ⟨0, 2, 0, 0⟩ * x 0 + ⟨0, 0, 0, -1⟩ * x 1 + x 2 = lam * x 1 := congr_fun hx 1
    have hr2 : ⟨2, -1, -2, 0⟩ * x 0 + ⟨-1, 0, -1, 1⟩ * x 1 + ⟨0, -1, 0, -1⟩ * x 2 =
        lam * x 2 := congr_fun hx 2
    have hx1 : x 1 = p₁ * x 0 := by rw [sub_mul]; exact eq_sub_of_add_eq' hr0
    have hx2 : x 2 = p₂ * x 0 := by
      rw [eq_sub_of_add_eq' hr1, hx1]; ext <;> simp [p₂, p₁] <;> ring
    have hx0 : x 0 ≠ 0 := fun hz ↦ hx_ne <| funext fun i ↦ by fin_cases i <;> simp [hx1, hx2, hz]
    have hmul0 : charMapMVPS52 lam * x 0 = 0 := by
      have hid : charMapMVPS52 lam * x 0 =
          (⟨2, -1, -2, 0⟩ * x 0 + ⟨-1, 0, -1, 1⟩ * (p₁ * x 0) +
            ⟨0, -1, 0, -1⟩ * (p₂ * x 0)) - lam * (p₂ * x 0) := by
        rw [charMapMVPS52_def]; simp only [p₂, p₁, add_mul, sub_mul, mul_assoc]; abel
      rw [hid, ← hx1, ← hx2, hr2, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_right hx0
  · refine ⟨![1, p₁, p₂], Matrix.isQuatLeftEigenpair_iff.mpr
      ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0), ?_⟩⟩
    rw [matMVPS52_mulVec]
    funext i; fin_cases i
    · simp [p₁]
    · change ⟨0, 2, 0, 0⟩ * 1 + ⟨0, 0, 0, -1⟩ * p₁ + p₂ = lam * p₁
      ext <;> simp [p₂, p₁] <;> ring
    · change ⟨2, -1, -2, 0⟩ * 1 + ⟨-1, 0, -1, 1⟩ * p₁ + ⟨0, -1, 0, -1⟩ * p₂ = lam * p₂
      have hid : ⟨2, -1, -2, 0⟩ * 1 + ⟨-1, 0, -1, 1⟩ * p₁ + ⟨0, -1, 0, -1⟩ * p₂ - lam * p₂ =
          charMapMVPS52 lam := by
        rw [charMapMVPS52_def, mul_one]; simp only [p₂, p₁, sub_mul]; abel
      exact sub_eq_zero.mp (hid.trans hchar)

/-- `(0, kerGenMVPS52Zero)` is an exact left eigenpair of `matMVPS52`. -/
theorem isQuatLeftEigenpair_matMVPS52_zero :
    matMVPS52.IsQuatLeftEigenpair 0 kerGenMVPS52Zero := by
  rw [Matrix.isQuatLeftEigenpair_iff]
  refine ⟨fun h0 ↦ one_ne_zero (congr_fun h0 0), ?_⟩
  rw [matMVPS52_mulVec, kerGenMVPS52Zero_def]
  funext i; fin_cases i <;> (ext <;> norm_num)

/-- Zero belongs to the quaternionic left spectrum of `matMVPS52`. -/
theorem zero_mem_matMVPS52_quatLeftSpectrum : (0 : ℍ[ℝ]) ∈ matMVPS52.quatLeftSpectrum :=
  Matrix.mem_quatLeftSpectrum_iff.mpr ⟨kerGenMVPS52Zero, isQuatLeftEigenpair_matMVPS52_zero⟩

/-- Continuous $\mathbb{R}$-linear differential of `charMapMVPS52` at $\lambda = 0$. -/
noncomputable def charDerivMVPS52Zero : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦
        ⟨0, 0, 0, 1⟩ * δ + δ * ⟨0, 1, 0, 0⟩ + ⟨0, 1, 0, 1⟩ * δ * ⟨0, 0, 1, 0⟩
      map_add' := fun u v ↦ by simp [mul_add, add_mul]; abel
      map_smul' := fun r u ↦ by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add] }

/-- Defining formula for `charDerivMVPS52Zero`. -/
@[simp, grind =]
theorem charDerivMVPS52Zero_apply (δ : ℍ[ℝ]) :
    charDerivMVPS52Zero δ =
      ⟨0, 0, 0, 1⟩ * δ + δ * ⟨0, 1, 0, 0⟩ + ⟨0, 1, 0, 1⟩ * δ * ⟨0, 0, 1, 0⟩ := (rfl)

private theorem charDerivMVPS52Zero_coords (δ : ℍ[ℝ]) :
    charDerivMVPS52Zero δ = ⟨-2 * δ.imI, -2 * δ.imJ, 0, 2 * δ.re - 2 * δ.imJ⟩ := by
  rw [charDerivMVPS52Zero_apply]; ext <;> simp <;> ring

/-- Exact Fréchet derivative of `charMapMVPS52` at $\lambda = 0$. -/
theorem hasFDerivAt_charMapMVPS52_zero :
    HasFDerivAt charMapMVPS52 charDerivMVPS52Zero 0 := by
  have hf1 : HasFDerivAt (fun lam : ℍ[ℝ] ↦ lam - ⟨0, 0, 1, 0⟩) (ContinuousLinearMap.id ℝ ℍ[ℝ]) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℍ[ℝ])).sub_const ⟨0, 0, 1, 0⟩
  have hf2 : HasFDerivAt (fun lam : ℍ[ℝ] ↦ lam + ⟨0, 0, 0, 1⟩) (ContinuousLinearMap.id ℝ ℍ[ℝ]) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℍ[ℝ])).add_const ⟨0, 0, 0, 1⟩
  have hf3 := (isBoundedBilinearMap_mul.hasFDerivAt
      ((0 : ℍ[ℝ]) + ⟨0, 0, 0, 1⟩, (0 : ℍ[ℝ]) - ⟨0, 0, 1, 0⟩)).comp (0 : ℍ[ℝ]) (hf2.prodMk hf1)
  have hf4 := (hasFDerivAt_const (𝕜 := ℝ) (⟨0, -2, 0, 0⟩ : ℍ[ℝ]) (0 : ℍ[ℝ])).add hf3
  have hf5 : HasFDerivAt (fun lam : ℍ[ℝ] ↦ ⟨0, -1, 0, -1⟩ - lam)
      (-ContinuousLinearMap.id ℝ ℍ[ℝ]) 0 :=
    (((hasFDerivAt_const (𝕜 := ℝ) (⟨0, -1, 0, -1⟩ : ℍ[ℝ]) (0 : ℍ[ℝ])).sub
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℍ[ℝ]))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by ext x : 1; simp)
  have hf6 := (isBoundedBilinearMap_mul.hasFDerivAt
      (⟨0, -1, 0, -1⟩ - (0 : ℍ[ℝ]),
        ⟨0, -2, 0, 0⟩ + ((0 : ℍ[ℝ]) + ⟨0, 0, 0, 1⟩) * ((0 : ℍ[ℝ]) - ⟨0, 0, 1, 0⟩))).comp
      (0 : ℍ[ℝ]) (hf5.prodMk hf4)
  have hf7 := (isBoundedBilinearMap_mul.hasFDerivAt
      ((⟨-1, 0, -1, 1⟩ : ℍ[ℝ]), (0 : ℍ[ℝ]) - ⟨0, 0, 1, 0⟩)).comp (0 : ℍ[ℝ])
      ((hasFDerivAt_const (𝕜 := ℝ) (⟨-1, 0, -1, 1⟩ : ℍ[ℝ]) (0 : ℍ[ℝ])).prodMk hf1)
  have hf := ((hasFDerivAt_const (𝕜 := ℝ) (⟨2, -1, -2, 0⟩ : ℍ[ℝ]) (0 : ℍ[ℝ])).add hf7).add hf6
  refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext δ : 1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.id_apply, zero_apply, IsBoundedBilinearMap.deriv_apply,
    charDerivMVPS52Zero_apply]
  ext <;> simp <;> ring

/-- The real kernel of `fderiv ℝ charMapMVPS52 0` is the $1$-dimensional line
$\mathbb{R}\mathbf{k}$. -/
theorem ker_fderiv_charMapMVPS52_zero :
    LinearMap.ker (fderiv ℝ charMapMVPS52 0).toLinearMap = ℝ ∙ (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
  rw [hasFDerivAt_charMapMVPS52_zero.fderiv]
  ext δ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, charDerivMVPS52Zero_coords,
    Submodule.mem_span_singleton]
  refine ⟨fun h0 ↦ ⟨δ.imK, ?_⟩, fun ⟨r, hr⟩ ↦ by subst hr; ext <;> simp⟩
  have hre := congr_arg QuaternionAlgebra.re h0
  have himI := congr_arg QuaternionAlgebra.imI h0
  have himK := congr_arg QuaternionAlgebra.imK h0
  simp only [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imK_zero] at hre himI himK
  ext <;> simp <;> linarith

/-- The differential of `charMapMVPS52` at $\lambda = 0$ has real rank $3$. -/
theorem finrank_range_fderiv_charMapMVPS52_zero :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ charMapMVPS52 0).toLinearMap) = 3 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ charMapMVPS52 0).toLinearMap
  have hker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ charMapMVPS52 0).toLinearMap) = 1 := by
    rw [ker_fderiv_charMapMVPS52_zero]
    exact finrank_span_singleton (fun h ↦ by simpa using congr_arg QuaternionAlgebra.imK h)
  rw [hker, finrank_real_quaternion] at hrn
  omega

/-! ### Three-by-three examples: maximal Jacobian rank versus left-spectrum deficiency -/

private theorem mvps_block_eigen_or {lam u₁ u₂ : ℍ[ℝ]}
    (h1 : ⟨0, -1, 0, 0⟩ * u₁ + ⟨0, 1, 0, 0⟩ * u₂ = lam * u₁)
    (h2 : ⟨0, 0, 1, 0⟩ * u₁ + ⟨0, 0, -1, 0⟩ * u₂ = lam * u₂)
    (hne : u₁ ≠ 0 ∨ u₂ ≠ 0) :
    lam = 0 ∨ lam = ⟨0, -1, -1, 0⟩ := by
  set w : ℍ[ℝ] := u₂ - u₁
  have hw1 : ⟨0, 1, 0, 0⟩ * w = lam * u₁ := by rw [mul_sub, ← h1]; ext <;> simp <;> ring
  have hw2 : ⟨0, 0, -1, 0⟩ * w = lam * u₂ := by rw [mul_sub, ← h2]; ext <;> simp <;> ring
  by_cases hw : w = 0
  · left
    have hu21 : u₂ = u₁ := sub_eq_zero.mp hw
    have hu1_ne : u₁ ≠ 0 := by rcases hne with h | h <;> [exact h; rwa [← hu21]]
    rw [hw, mul_zero] at hw1
    exact (mul_eq_zero.mp hw1.symm).resolve_right hu1_ne
  · right
    have hmul : (lam - ⟨0, -1, -1, 0⟩) * w = 0 := by
      have hid : (lam - ⟨0, -1, -1, 0⟩) * w =
          (lam * u₂ - lam * u₁) - (⟨0, 0, -1, 0⟩ * w - ⟨0, 1, 0, 0⟩ * w) := by
        simp only [w, sub_mul, mul_sub]; ext <;> simp <;> ring
      rw [hid, ← hw1, ← hw2, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hw)

private theorem mvps_block_ker_neg_ij {u₁ u₂ : ℍ[ℝ]}
    (h : (⟨0, -1, 0, 0⟩ * u₁ + ⟨0, 1, 0, 0⟩ * u₂) - ⟨0, -1, -1, 0⟩ * u₁ = 0) :
    u₂ = ⟨0, 0, 0, 1⟩ * u₁ := by
  rcases quat_components_eq h with ⟨hr, hi, hj, hk⟩
  simp at hr hi hj hk
  ext <;> simp <;> linarith

/-- Three-by-three block lower-triangular quaternion matrix with distinct left spectrum
$\{\mathbf{k}, 0, -\mathbf{i} - \mathbf{j}\}$ and maximal differential rank at all three
eigenvalues. -/
def matMVPS55 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![⟨0, 0, 0, 1⟩, 0, 0],
              ![⟨0, 3, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩],
              ![⟨1, 0, 0, -2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩]]

/-- Defining equation for `matMVPS55`. -/
theorem matMVPS55_def :
    matMVPS55 = Matrix.of ![![(⟨0, 0, 0, 1⟩ : ℍ[ℝ]), 0, 0],
                            ![⟨0, 3, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩],
                            ![⟨1, 0, 0, -2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩]] := (rfl)

private theorem matMVPS55_mulVec (v : Fin 3 → ℍ[ℝ]) :
    matMVPS55 *ᵥ v =
      ![⟨0, 0, 0, 1⟩ * v 0,
        ⟨0, 3, -1, 0⟩ * v 0 + ⟨0, -1, 0, 0⟩ * v 1 + ⟨0, 1, 0, 0⟩ * v 2,
        ⟨1, 0, 0, -2⟩ * v 0 + ⟨0, 0, 1, 0⟩ * v 1 + ⟨0, 0, -1, 0⟩ * v 2] := by
  funext i; fin_cases i <;> simp [matMVPS55_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Positive-pivot gauged left eigenvector of `matMVPS55` at $\lambda = \mathbf{k}$ and pivot $0$.
-/
noncomputable def vecMVPS55K : Fin 3 → ℍ[ℝ] :=
  (Real.sqrt 108)⁻¹ • ![3, ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩]

/-- Defining equation for `vecMVPS55K`. -/
theorem vecMVPS55K_def :
    vecMVPS55K = (Real.sqrt 108)⁻¹ • ![(3 : ℍ[ℝ]), ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩] := (rfl)

/-- Positive-pivot gauged left eigenvector shared by `matMVPS55` and `matMVPS56` at $\lambda = 0$
and pivot $1$. -/
noncomputable def vecMVPSZero : Fin 3 → ℍ[ℝ] :=
  (Real.sqrt 2)⁻¹ • ![0, 1, 1]

/-- Defining equation for `vecMVPSZero`. -/
theorem vecMVPSZero_def : vecMVPSZero = (Real.sqrt 2)⁻¹ • ![(0 : ℍ[ℝ]), 1, 1] := (rfl)

/-- Positive-pivot gauged left eigenvector shared by `matMVPS55` and `matMVPS56` at
$\lambda = -\mathbf{i} - \mathbf{j}$ and pivot $1$. -/
noncomputable def vecMVPSNegIJ : Fin 3 → ℍ[ℝ] :=
  (Real.sqrt 2)⁻¹ • ![0, 1, ⟨0, 0, 0, 1⟩]

/-- Defining equation for `vecMVPSNegIJ`. -/
theorem vecMVPSNegIJ_def :
    vecMVPSNegIJ = (Real.sqrt 2)⁻¹ • ![(0 : ℍ[ℝ]), 1, ⟨0, 0, 0, 1⟩] := (rfl)

private theorem gaugeMap_vecMVPSZero :
    gaugeMap 1 vecMVPSZero = 0 ∧ 0 < (vecMVPSZero 1).re := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, by simp [vecMVPSZero_def, hs2]⟩
  ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp [gaugeMap_apply_zero, Fin.sum_univ_three, vecMVPSZero_def, Quaternion.normSq_smul]
    norm_num
  · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecMVPSZero_def]

private theorem gaugeMap_vecMVPSNegIJ :
    gaugeMap 1 vecMVPSNegIJ = 0 ∧ 0 < (vecMVPSNegIJ 1).re := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, by simp [vecMVPSNegIJ_def, hs2]⟩
  ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp [gaugeMap_apply_zero, Fin.sum_univ_three, vecMVPSNegIJ_def, Quaternion.normSq_def']
    norm_num
  · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecMVPSNegIJ_def]

private theorem eq_op_smul_vecMVPSNegIJ {u : Fin 3 → ℍ[ℝ]} (hu0 : u 0 = 0)
    (hu2 : u 2 = ⟨0, 0, 0, 1⟩ * u 1) :
    u = MulOpposite.op (Real.sqrt 2 • u 1) • vecMVPSNegIJ := funext fun i ↦ by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i
  · simp [hu0, vecMVPSNegIJ_def]
  · simp [vecMVPSNegIJ_def, MulOpposite.smul_eq_mul_unop, smul_smul]
  · change u 2 = ((Real.sqrt 2)⁻¹ • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) * (Real.sqrt 2 • u 1)
    rw [hu2, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      inv_mul_cancel₀ hs2.ne', one_smul]

private theorem isSimpleGauged_mvps_zero_of_mulVec (A : Matrix (Fin 3) (Fin 3) ℍ[ℝ])
    {d₀ c₁ c₂ : ℍ[ℝ]} (hd₀ : d₀ ≠ 0)
    (hmul : ∀ v : Fin 3 → ℍ[ℝ], A *ᵥ v =
      ![d₀ * v 0,
        c₁ * v 0 + ⟨0, -1, 0, 0⟩ * v 1 + ⟨0, 1, 0, 0⟩ * v 2,
        c₂ * v 0 + ⟨0, 0, 1, 0⟩ * v 1 + ⟨0, 0, -1, 0⟩ * v 2]) :
    IsSimpleGaugedLeftEigenpair A 1 0 vecMVPSZero := by
  rw [isSimpleGaugedLeftEigenpair_iff]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig : A *ᵥ vecMVPSZero = (0 : ℍ[ℝ]) • vecMVPSZero := by
    rw [vecMVPSZero_def, Matrix.mulVec_smul, zero_smul, hmul]
    funext i; fin_cases i <;> (ext <;> simp)
  refine ⟨heig, gaugeMap_vecMVPSZero.1, gaugeMap_vecMVPSZero.2, fun v ↦ ?_, fun mu hmu hmem ↦ ?_⟩
  · refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ by
      rw [hq, mulVec_op_smul, sub_diag_mulVec, heig, sub_self, smul_zero]⟩
    rw [sub_diag_mulVec, zero_smul, sub_zero, hmul] at hv
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (congr_fun hv 0)).resolve_left hd₀
    have hv12 : v 2 = v 1 := by
      have h1 : c₁ * v 0 + ⟨0, -1, 0, 0⟩ * v 1 + ⟨0, 1, 0, 0⟩ * v 2 = 0 := congr_fun hv 1
      rw [hv0, mul_zero, zero_add] at h1
      rcases quat_components_eq h1 with ⟨hr, hi, hj, hk⟩
      simp at hr hi hj hk; ext <;> linarith
    refine ⟨Real.sqrt 2 • v 1, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [hv0, vecMVPSZero_def]
    · simp [vecMVPSZero_def, MulOpposite.smul_eq_mul_unop, smul_smul]
    · simp [hv12, vecMVPSZero_def, MulOpposite.smul_eq_mul_unop, smul_smul]
  · obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
    rw [sub_diag_mulVec, zero_smul, sub_zero, hmul] at hw
    have hw0 : w 0 = 0 := by
      have h0 : d₀ * w 0 = 0 := by simpa [vecMVPSZero_def] using congr_fun hw 0
      exact (mul_eq_zero.mp h0).resolve_left hd₀
    have hw1 : ⟨0, -1, 0, 0⟩ * w 1 + ⟨0, 1, 0, 0⟩ * w 2 = (Real.sqrt 2)⁻¹ • mu := by
      simpa [hw0, vecMVPSZero_def, Algebra.mul_smul_comm] using congr_fun hw 1
    have hw2 : ⟨0, 0, 1, 0⟩ * w 1 + ⟨0, 0, -1, 0⟩ * w 2 = (Real.sqrt 2)⁻¹ • mu := by
      simpa [hw0, vecMVPSZero_def, Algebra.mul_smul_comm] using congr_fun hw 2
    have hdiff : ⟨0, -1, 0, 0⟩ * (⟨0, -1, 0, 0⟩ * w 1 + ⟨0, 1, 0, 0⟩ * w 2) -
        ⟨0, 0, 1, 0⟩ * (⟨0, 0, 1, 0⟩ * w 1 + ⟨0, 0, -1, 0⟩ * w 2) = 0 := by
      ext <;> simp <;> ring
    rw [hw1, hw2, mul_smul_comm, mul_smul_comm, ← smul_sub, ← sub_mul] at hdiff
    have hsmul0 := (smul_eq_zero.mp hdiff).resolve_left (inv_ne_zero hs2.ne')
    exact hmu ((mul_eq_zero.mp hsmul0).resolve_left (fun hc ↦ by simpa using congr_arg (·.imI) hc))

/-- `(0, vecMVPSZero)` is a simple gauged left eigenpair of `matMVPS55` at pivot $1$. -/
theorem isSimpleGaugedLeftEigenpair_matMVPS55_zero :
    IsSimpleGaugedLeftEigenpair matMVPS55 1 0 vecMVPSZero :=
  isSimpleGauged_mvps_zero_of_mulVec matMVPS55
    (fun h ↦ by simpa using congr_arg QuaternionAlgebra.imK h) matMVPS55_mulVec

/-- `(-i - j, vecMVPSNegIJ)` is a simple gauged left eigenpair of `matMVPS55` at pivot $1$. -/
theorem isSimpleGaugedLeftEigenpair_matMVPS55_neg_ij :
    IsSimpleGaugedLeftEigenpair matMVPS55 1 ⟨0, -1, -1, 0⟩ vecMVPSNegIJ := by
  rw [isSimpleGaugedLeftEigenpair_iff]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig : matMVPS55 *ᵥ vecMVPSNegIJ = (⟨0, -1, -1, 0⟩ : ℍ[ℝ]) • vecMVPSNegIJ := by
    rw [vecMVPSNegIJ_def, Matrix.mulVec_smul, smul_comm (⟨0, -1, -1, 0⟩ : ℍ[ℝ]), matMVPS55_mulVec]
    congr 1; funext i; fin_cases i <;> (ext <;> norm_num)
  refine ⟨heig, gaugeMap_vecMVPSNegIJ.1, gaugeMap_vecMVPSNegIJ.2, fun v ↦ ?_,
    fun mu hmu hmem ↦ ?_⟩
  · refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ by
      rw [hq, mulVec_op_smul, sub_diag_mulVec, heig, sub_self, smul_zero]⟩
    rw [sub_diag_mulVec, matMVPS55_mulVec] at hv
    have hv0 : v 0 = 0 := by
      have h0 : (⟨0, 0, 0, 1⟩ - ⟨0, -1, -1, 0⟩) * v 0 = 0 := by
        rw [sub_mul]; exact congr_fun hv 0
      exact (mul_eq_zero.mp h0).resolve_left (fun hc ↦ by simpa using congr_arg (·.imK) hc)
    have hv12 : v 2 = ⟨0, 0, 0, 1⟩ * v 1 := by
      have h1 : (⟨0, 3, -1, 0⟩ * v 0 + ⟨0, -1, 0, 0⟩ * v 1 + ⟨0, 1, 0, 0⟩ * v 2) -
          ⟨0, -1, -1, 0⟩ * v 1 = 0 := congr_fun hv 1
      rw [hv0, mul_zero, zero_add] at h1
      exact mvps_block_ker_neg_ij h1
    exact ⟨Real.sqrt 2 • v 1, eq_op_smul_vecMVPSNegIJ hv0 hv12⟩
  · obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
    rw [sub_diag_mulVec, matMVPS55_mulVec] at hw
    have hw0 : w 0 = 0 := by
      have h0 : (⟨0, 0, 0, 1⟩ - ⟨0, -1, -1, 0⟩) * w 0 = 0 := by
        rw [sub_mul]; simpa [vecMVPSNegIJ_def] using congr_fun hw 0
      exact (mul_eq_zero.mp h0).resolve_left (fun hc ↦ by simpa using congr_arg (·.imK) hc)
    have h1 : (⟨0, 3, -1, 0⟩ * w 0 + ⟨0, -1, 0, 0⟩ * w 1 + ⟨0, 1, 0, 0⟩ * w 2) -
        ⟨0, -1, -1, 0⟩ * w 1 = (Real.sqrt 2)⁻¹ • mu := by
      simpa [vecMVPSNegIJ_def, Algebra.mul_smul_comm] using congr_fun hw 1
    have h2 : (⟨1, 0, 0, -2⟩ * w 0 + ⟨0, 0, 1, 0⟩ * w 1 + ⟨0, 0, -1, 0⟩ * w 2) -
        ⟨0, -1, -1, 0⟩ * w 2 = (Real.sqrt 2)⁻¹ • (mu * ⟨0, 0, 0, 1⟩) :=
      (congr_fun hw 2).trans (by rw [vecMVPSNegIJ_def]; ext <;> simp <;> ring)
    rw [hw0, mul_zero, zero_add] at h1 h2
    have hsame : (⟨0, -1, 0, 0⟩ * w 1 + ⟨0, 1, 0, 0⟩ * w 2 - ⟨0, -1, -1, 0⟩ * w 1) =
        (⟨0, 0, 1, 0⟩ * w 1 + ⟨0, 0, -1, 0⟩ * w 2 - ⟨0, -1, -1, 0⟩ * w 2) := by
      ext <;> simp <;> ring
    rw [h1, h2] at hsame
    have hmu_eq := smul_right_injective ℍ[ℝ] (inv_ne_zero hs2.ne') hsame
    have hsub : mu * (1 - ⟨0, 0, 0, 1⟩) = 0 := by rw [mul_sub, mul_one, ← hmu_eq, sub_self]
    exact hmu ((mul_eq_zero.mp hsub).resolve_right (fun hc ↦ by simpa using congr_arg (·.re) hc))

/-- `(k, vecMVPS55K)` is a simple gauged left eigenpair of `matMVPS55` at pivot $0$. -/
theorem isSimpleGaugedLeftEigenpair_matMVPS55_k :
    IsSimpleGaugedLeftEigenpair matMVPS55 0 ⟨0, 0, 0, 1⟩ vecMVPS55K := by
  rw [isSimpleGaugedLeftEigenpair_iff]
  have hs108 : 0 < Real.sqrt 108 := Real.sqrt_pos.mpr (by norm_num)
  have hinv108_sq : ((Real.sqrt 108)⁻¹) ^ 2 = 1 / 108 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let v₀ : Fin 3 → ℍ[ℝ] := ![(3 : ℍ[ℝ]), ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩]
  have hv₀_eig : matMVPS55 *ᵥ v₀ = (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) • v₀ := by
    rw [matMVPS55_mulVec]
    (funext i; fin_cases i <;> ext <;> simp [v₀, three_quat_eq]) <;> norm_num
  have heig : matMVPS55 *ᵥ vecMVPS55K = (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) • vecMVPS55K := by
    rw [vecMVPS55K_def, Matrix.mulVec_smul, hv₀_eig, smul_comm]
  have hg : gaugeMap 0 vecMVPS55K = 0 := by
    ext a; refine Fin.cases ?_ (fun i ↦ ?_) a
    · simp only [gaugeMap_apply_zero, Fin.sum_univ_three, vecMVPS55K_def, Pi.smul_apply,
        Quaternion.normSq_smul, Pi.zero_apply]
      have h0 : Quaternion.normSq (![(3 : ℍ[ℝ]), ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩] 0) = 9 := by
        change Quaternion.normSq (3 : ℍ[ℝ]) = 9
        rw [Quaternion.normSq_def', three_quat_eq]; norm_num
      have h1 : Quaternion.normSq (![(3 : ℍ[ℝ]), ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩] 1) = 33 := by
        change Quaternion.normSq (⟨0, 2, -5, 2⟩ : ℍ[ℝ]) = 33
        rw [Quaternion.normSq_def']; norm_num
      have h2 : Quaternion.normSq (![(3 : ℍ[ℝ]), ⟨0, 2, -5, 2⟩, ⟨-4, 4, -5, -3⟩] 2) = 66 := by
        change Quaternion.normSq (⟨-4, 4, -5, -3⟩ : ℍ[ℝ]) = 66
        rw [Quaternion.normSq_def']; norm_num
      rw [h0, h1, h2]; nlinarith
    · rw [gaugeMap_apply_succ]; fin_cases i <;> simp [vecMVPS55K_def, three_quat_eq]
  have hpos : 0 < (vecMVPS55K 0).re := by simp [vecMVPS55K_def, three_quat_eq, hs108]
  refine ⟨heig, hg, hpos, fun v ↦ ?_, fun mu hmu hmem ↦ ?_⟩
  · have hMv₀ : (matMVPS55 - Matrix.diagonal fun _ ↦ (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) *ᵥ v₀ = 0 := by
      rw [sub_diag_mulVec, hv₀_eig, sub_self]
    refine ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ by
      rw [hq, mulVec_op_smul, sub_diag_mulVec, heig, sub_self, smul_zero]⟩
    set q₀ : ℍ[ℝ] := (3⁻¹ : ℝ) • v 0
    set u : Fin 3 → ℍ[ℝ] := v - MulOpposite.op q₀ • v₀
    have hu_ker : (matMVPS55 - Matrix.diagonal fun _ ↦ (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) *ᵥ u = 0 := by
      rw [Matrix.mulVec_sub, hv, mulVec_op_smul, hMv₀, smul_zero, sub_self]
    have hu0 : u 0 = 0 := by
      change v 0 - (3 : ℍ[ℝ]) * ((3⁻¹ : ℝ) • v 0) = 0
      ext <;> simp [three_quat_eq]
    have hu12 : u 1 = 0 ∧ u 2 = 0 := by
      by_contra hnot
      have hne : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_cases h1 : u 1 = 0
        · exact Or.inr fun h2 ↦ hnot ⟨h1, h2⟩
        · exact Or.inl h1
      rw [sub_diag_mulVec, matMVPS55_mulVec] at hu_ker
      have hr1 : ⟨0, -1, 0, 0⟩ * u 1 + ⟨0, 1, 0, 0⟩ * u 2 = ⟨0, 0, 0, 1⟩ * u 1 :=
        sub_eq_zero.mp (by simpa [hu0] using congr_fun hu_ker 1)
      have hr2 : ⟨0, 0, 1, 0⟩ * u 1 + ⟨0, 0, -1, 0⟩ * u 2 = ⟨0, 0, 0, 1⟩ * u 2 :=
        sub_eq_zero.mp (by simpa [hu0] using congr_fun hu_ker 2)
      rcases mvps_block_eigen_or hr1 hr2 hne with hk0 | hkij
      · exact absurd (congr_arg QuaternionAlgebra.imK hk0) (by norm_num)
      · exact absurd (congr_arg QuaternionAlgebra.imK hkij) (by norm_num)
    have hv_eq : v = MulOpposite.op q₀ • v₀ := sub_eq_zero.mp <| funext fun i ↦ by
      change u i = 0; fin_cases i <;> [exact hu0; exact hu12.1; exact hu12.2]
    refine ⟨Real.sqrt 108 • q₀, ?_⟩
    rw [hv_eq, vecMVPS55K_def]
    funext i
    change v₀ i * q₀ = ((Real.sqrt 108)⁻¹ • v₀ i) * (Real.sqrt 108 • q₀)
    rw [Algebra.smul_mul_assoc (Real.sqrt 108)⁻¹, Algebra.mul_smul_comm (Real.sqrt 108),
      smul_smul, inv_mul_cancel₀ hs108.ne', one_smul]
  · obtain ⟨w, hw⟩ := mem_rightRange_iff.mp hmem
    rw [sub_diag_mulVec, matMVPS55_mulVec] at hw
    have h0 : (0 : ℍ[ℝ]) = mu * vecMVPS55K 0 := by simpa using congr_fun hw 0
    have h3ne : vecMVPS55K 0 ≠ 0 := fun hz ↦ by
      have hp := hpos; rw [hz, Quaternion.re_zero] at hp; exact lt_irrefl 0 hp
    exact hmu ((mul_eq_zero.mp h0.symm).resolve_right h3ne)

/-- The quaternionic left spectrum of `matMVPS55` is $\{\mathbf{k}, 0, -\mathbf{i} - \mathbf{j}\}$.
-/
theorem matMVPS55_quatLeftSpectrum :
    matMVPS55.quatLeftSpectrum = {⟨0, 0, 0, 1⟩, 0, ⟨0, -1, -1, 0⟩} := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨hx_ne, hx⟩ := Matrix.isQuatLeftEigenpair_iff.mp h
    rw [matMVPS55_mulVec] at hx
    by_cases hx0 : x 0 = 0
    · have hne : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hnot; push Not at hnot
        exact hx_ne <| funext fun i ↦ by fin_cases i <;> simp [hx0, hnot.1, hnot.2]
      have hr1 : ⟨0, -1, 0, 0⟩ * x 1 + ⟨0, 1, 0, 0⟩ * x 2 = lam * x 1 := by
        simpa [hx0] using congr_fun hx 1
      have hr2 : ⟨0, 0, 1, 0⟩ * x 1 + ⟨0, 0, -1, 0⟩ * x 2 = lam * x 2 := by
        simpa [hx0] using congr_fun hx 2
      exact Or.inr (mvps_block_eigen_or hr1 hr2 hne)
    · left
      exact (mul_right_cancel₀ hx0 (congr_fun hx 0)).symm
  · rintro (rfl | rfl | rfl)
    · exact ⟨vecMVPS55K, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matMVPS55_k.pivot_ne_zero (congr_fun h0 0),
          isSimpleGaugedLeftEigenpair_matMVPS55_k.mulVec_eq⟩⟩
    · exact ⟨vecMVPSZero, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matMVPS55_zero.pivot_ne_zero (congr_fun h0 1),
          isSimpleGaugedLeftEigenpair_matMVPS55_zero.mulVec_eq⟩⟩
    · exact ⟨vecMVPSNegIJ, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matMVPS55_neg_ij.pivot_ne_zero (congr_fun h0 1),
          isSimpleGaugedLeftEigenpair_matMVPS55_neg_ij.mulVec_eq⟩⟩

/-- Every left eigenvalue of `matMVPS55` admits a simple gauged left eigenpair with invertible
real Newton block Jacobian. -/
theorem matMVPS55_all_eigenvalues_maximal_rank :
    ∀ lam ∈ matMVPS55.quatLeftSpectrum,
      ∃ (j : Fin 3) (xStar : Fin 3 → ℍ[ℝ]),
        IsSimpleGaugedLeftEigenpair matMVPS55 j lam xStar ∧
          IsUnit (newtonRealMatrix matMVPS55 j lam xStar) := by
  intro lam hlam
  rw [matMVPS55_quatLeftSpectrum] at hlam
  rcases hlam with rfl | rfl | rfl
  · exact ⟨0, vecMVPS55K, isSimpleGaugedLeftEigenpair_matMVPS55_k,
      isSimpleGaugedLeftEigenpair_matMVPS55_k.isUnit_newtonRealMatrix⟩
  · exact ⟨1, vecMVPSZero, isSimpleGaugedLeftEigenpair_matMVPS55_zero,
      isSimpleGaugedLeftEigenpair_matMVPS55_zero.isUnit_newtonRealMatrix⟩
  · exact ⟨1, vecMVPSNegIJ, isSimpleGaugedLeftEigenpair_matMVPS55_neg_ij,
      isSimpleGaugedLeftEigenpair_matMVPS55_neg_ij.isUnit_newtonRealMatrix⟩

/-- Three-by-three block lower-triangular quaternion matrix exhibiting left-spectrum deficiency
$\sigma_\ell(A_{56}) = \{0, -\mathbf{i} - \mathbf{j}\}$ together with maximal differential rank at
$0$ and a four-real-dimensional null-rank degeneracy at $-\mathbf{i} - \mathbf{j}$. -/
def matMVPS56 : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![⟨0, -1, -1, 0⟩, 0, 0],
              ![⟨0, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩],
              ![⟨1, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩]]

/-- Defining equation for `matMVPS56`. -/
theorem matMVPS56_def :
    matMVPS56 = Matrix.of ![![(⟨0, -1, -1, 0⟩ : ℍ[ℝ]), 0, 0],
                            ![⟨0, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩],
                            ![⟨1, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩]] := (rfl)

private theorem matMVPS56_mulVec (v : Fin 3 → ℍ[ℝ]) :
    matMVPS56 *ᵥ v =
      ![⟨0, -1, -1, 0⟩ * v 0,
        ⟨0, 0, 0, 1⟩ * v 0 + ⟨0, -1, 0, 0⟩ * v 1 + ⟨0, 1, 0, 0⟩ * v 2,
        ⟨1, -1, 0, 0⟩ * v 0 + ⟨0, 0, 1, 0⟩ * v 1 + ⟨0, 0, -1, 0⟩ * v 2] := by
  funext i; fin_cases i <;> simp [matMVPS56_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- At $\lambda = 0$ and pivot $1$, `(0, vecMVPSZero)` is a simple gauged left eigenpair of
`matMVPS56` (hence `newtonRealMatrix` is invertible). -/
theorem isSimpleGaugedLeftEigenpair_matMVPS56_zero :
    IsSimpleGaugedLeftEigenpair matMVPS56 1 0 vecMVPSZero :=
  isSimpleGauged_mvps_zero_of_mulVec matMVPS56
    (fun h ↦ by simpa using congr_arg QuaternionAlgebra.imI h) matMVPS56_mulVec

/-- At $\lambda = -\mathbf{i} - \mathbf{j}$ and pivot $1$, `vecMVPSNegIJ` is a positive-pivot
gauged left eigenvector of `matMVPS56`. -/
theorem gaugedDefectMap_matMVPS56_neg_ij :
    gaugedDefectMap matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ) = 0 ∧
      0 < (vecMVPSNegIJ 1).re := by
  have heig : matMVPS56 *ᵥ vecMVPSNegIJ = (⟨0, -1, -1, 0⟩ : ℍ[ℝ]) • vecMVPSNegIJ := by
    rw [vecMVPSNegIJ_def, Matrix.mulVec_smul, smul_comm (⟨0, -1, -1, 0⟩ : ℍ[ℝ]), matMVPS56_mulVec]
    congr 1; funext i; fin_cases i <;> (ext <;> norm_num)
  exact ⟨(gaugedDefectMap_eq_zero_iff _ _ _ _).mpr ⟨heig, gaugeMap_vecMVPSNegIJ.1⟩,
    gaugeMap_vecMVPSNegIJ.2⟩

/-- The quaternionic left spectrum of `matMVPS56` is $\{0, -\mathbf{i} - \mathbf{j}\}$. -/
theorem matMVPS56_quatLeftSpectrum :
    matMVPS56.quatLeftSpectrum = {0, ⟨0, -1, -1, 0⟩} := by
  ext lam
  simp only [Matrix.mem_quatLeftSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, h⟩ ↦ ?_, ?_⟩
  · obtain ⟨hx_ne, hx⟩ := Matrix.isQuatLeftEigenpair_iff.mp h
    rw [matMVPS56_mulVec] at hx
    by_cases hx0 : x 0 = 0
    · have hne : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hnot; push Not at hnot
        exact hx_ne <| funext fun i ↦ by fin_cases i <;> simp [hx0, hnot.1, hnot.2]
      have hr1 : ⟨0, -1, 0, 0⟩ * x 1 + ⟨0, 1, 0, 0⟩ * x 2 = lam * x 1 := by
        simpa [hx0] using congr_fun hx 1
      have hr2 : ⟨0, 0, 1, 0⟩ * x 1 + ⟨0, 0, -1, 0⟩ * x 2 = lam * x 2 := by
        simpa [hx0] using congr_fun hx 2
      exact mvps_block_eigen_or hr1 hr2 hne
    · right
      exact (mul_right_cancel₀ hx0 (congr_fun hx 0)).symm
  · rintro (rfl | rfl)
    · exact ⟨vecMVPSZero, Matrix.isQuatLeftEigenpair_iff.mpr
        ⟨fun h0 ↦ isSimpleGaugedLeftEigenpair_matMVPS56_zero.pivot_ne_zero (congr_fun h0 1),
          isSimpleGaugedLeftEigenpair_matMVPS56_zero.mulVec_eq⟩⟩
    · obtain ⟨heig, _⟩ := (gaugedDefectMap_eq_zero_iff _ _ _ _).mp
        gaugedDefectMap_matMVPS56_neg_ij.1
      refine ⟨vecMVPSNegIJ, Matrix.isQuatLeftEigenpair_iff.mpr ⟨fun h0 ↦ ?_, heig⟩⟩
      have hp := gaugedDefectMap_matMVPS56_neg_ij.2
      rw [h0, Pi.zero_apply, Quaternion.re_zero] at hp
      exact lt_irrefl 0 hp

/-- `matMVPS56` is left-spectrum deficient: its left spectrum has cardinality $2 < 3$. -/
theorem card_matMVPS56_quatLeftSpectrum : Nat.card matMVPS56.quatLeftSpectrum = 2 := by
  classical
  rw [matMVPS56_quatLeftSpectrum]
  have hne : (0 : ℍ[ℝ]) ≠ ⟨0, -1, -1, 0⟩ := fun h ↦ by
    simpa using congr_arg QuaternionAlgebra.imI h
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  simp [hne]

/-- At $\lambda = -\mathbf{i} - \mathbf{j}$, every left quaternion multiple `dlam • vecMVPSNegIJ`
lies in `rightRange (matMVPS56 - diag(-i - j))`, witnessing total breakdown of the left-line range
transversality condition in all four real directions of $\Delta\lambda \in \mathbb{H}$. -/
theorem mem_rightRange_matMVPS56_neg_ij (dlam : ℍ[ℝ]) :
    dlam • vecMVPSNegIJ ∈
      rightRange (matMVPS56 - Matrix.diagonal fun _ ↦ (⟨0, -1, -1, 0⟩ : ℍ[ℝ])) := by
  rw [mem_rightRange_iff]
  have hc_ne : (⟨1, -1, 0, -1⟩ : ℍ[ℝ]) ≠ 0 := fun h ↦ by simpa using congr_arg (·.re) h
  let w₀ : ℍ[ℝ] :=
    (⟨1, -1, 0, -1⟩ : ℍ[ℝ])⁻¹ * ((Real.sqrt 2)⁻¹ • (dlam * ⟨-1, 0, 0, 1⟩))
  let w₂ : ℍ[ℝ] := ⟨0, -1, 0, 0⟩ * ((Real.sqrt 2)⁻¹ • dlam - ⟨0, 0, 0, 1⟩ * w₀)
  have hw₀_mul : (⟨1, -1, 0, -1⟩ : ℍ[ℝ]) * w₀ = (Real.sqrt 2)⁻¹ • (dlam * ⟨-1, 0, 0, 1⟩) :=
    mul_inv_cancel_left₀ hc_ne _
  have hi_inv : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * w₂ = (Real.sqrt 2)⁻¹ • dlam - ⟨0, 0, 0, 1⟩ * w₀ := by
    dsimp [w₂]; rw [← mul_assoc]
    rw [show (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, -1, 0, 0⟩ = 1 by ext <;> norm_num, one_mul]
  refine ⟨![w₀, 0, w₂], ?_⟩
  rw [sub_diag_mulVec, matMVPS56_mulVec]
  funext i; fin_cases i
  · simp [vecMVPSNegIJ_def]
  · change (⟨0, 0, 0, 1⟩ * w₀ + ⟨0, -1, 0, 0⟩ * 0 + ⟨0, 1, 0, 0⟩ * w₂) - ⟨0, -1, -1, 0⟩ * 0 =
      dlam * ((Real.sqrt 2)⁻¹ • 1)
    rw [mul_zero, add_zero, mul_zero, sub_zero, hi_inv, add_sub_cancel, Algebra.mul_smul_comm,
      mul_one]
  · change (⟨1, -1, 0, 0⟩ * w₀ + ⟨0, 0, 1, 0⟩ * 0 + ⟨0, 0, -1, 0⟩ * w₂) - ⟨0, -1, -1, 0⟩ * w₂ =
      dlam * ((Real.sqrt 2)⁻¹ • ⟨0, 0, 0, 1⟩)
    rw [mul_zero, add_zero]
    have hi_sub : ⟨0, 0, -1, 0⟩ * w₂ - ⟨0, -1, -1, 0⟩ * w₂ = ⟨0, 1, 0, 0⟩ * w₂ := by
      rw [← sub_mul]; congr 1; ext <;> norm_num
    have hlhs : ⟨1, -1, 0, 0⟩ * w₀ + ⟨0, 0, -1, 0⟩ * w₂ - ⟨0, -1, -1, 0⟩ * w₂ =
        (⟨1, -1, 0, -1⟩ : ℍ[ℝ]) * w₀ + (Real.sqrt 2)⁻¹ • dlam := by
      rw [add_sub_assoc, hi_sub, hi_inv]
      calc ⟨1, -1, 0, 0⟩ * w₀ + ((Real.sqrt 2)⁻¹ • dlam - ⟨0, 0, 0, 1⟩ * w₀)
          = (⟨1, -1, 0, 0⟩ - ⟨0, 0, 0, 1⟩) * w₀ + (Real.sqrt 2)⁻¹ • dlam := by rw [sub_mul]; abel
        _ = (⟨1, -1, 0, -1⟩ : ℍ[ℝ]) * w₀ + (Real.sqrt 2)⁻¹ • dlam := by
          congr 2; ext <;> norm_num
    rw [hlhs, hw₀_mul, ← smul_add, Algebra.mul_smul_comm]
    congr 1
    calc dlam * ⟨-1, 0, 0, 1⟩ + dlam
        = dlam * (⟨-1, 0, 0, 1⟩ + 1) := by rw [mul_add, mul_one]
      _ = dlam * ⟨0, 0, 0, 1⟩ := by congr 1; ext <;> norm_num

/-- For every $\Delta\lambda \in \mathbb{H}$, there is a unique $\Delta x \in \mathbb{H}^3$ such
that `gaugedJacobian matMVPS56 1 (-i - j, vecMVPSNegIJ) (dlam, dx) = 0`. -/
theorem exists_gaugedJacobian_eq_zero_matMVPS56_neg_ij (dlam : ℍ[ℝ]) :
    ∃! dx : Fin 3 → ℍ[ℝ],
      gaugedJacobian matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ) (dlam, dx) = 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨heig, hg⟩ := (gaugedDefectMap_eq_zero_iff _ _ _ _).mp
    gaugedDefectMap_matMVPS56_neg_ij.1
  have hMx : (matMVPS56 - Matrix.diagonal fun _ ↦ (⟨0, -1, -1, 0⟩ : ℍ[ℝ])) *ᵥ vecMVPSNegIJ = 0 := by
    rw [sub_diag_mulVec, heig, sub_self]
  obtain ⟨hnorm, hreal⟩ := (gaugeMap_eq_zero_iff 1 vecMVPSNegIJ).mp hg
  have hr_ne : (vecMVPSNegIJ 1).re ≠ 0 := by simp [vecMVPSNegIJ_def, hs2.ne']
  have hlin_op : ∀ q : ℍ[ℝ],
      linearizedGauge 1 vecMVPSNegIJ (MulOpposite.op q • vecMVPSNegIJ) =
        Fin.cons (2 * q.re) ((vecMVPSNegIJ 1).re • quatImVec q) := fun q ↦ by
    have hdot : star vecMVPSNegIJ ⬝ᵥ (MulOpposite.op q • vecMVPSNegIJ) = q := by
      rw [← quatInner_def, quatInner_op_smul_right, quatInner_self_eq_norm_sq, quatVecNorm_def,
        hnorm, one_pow, Quaternion.coe_one, one_mul]
    have him : quatImVec ((MulOpposite.op q • vecMVPSNegIJ) 1) =
        (vecMVPSNegIJ 1).re • quatImVec q := by
      rw [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      conv_lhs => rw [hreal]
      exact quatImVec_coe_mul _ q
    rw [linearizedGauge_apply, hdot, him]
  obtain ⟨w, hw⟩ := mem_rightRange_iff.mp (mem_rightRange_matMVPS56_neg_ij dlam)
  let r : ℝ := (vecMVPSNegIJ 1).re
  let q₀ : ℍ[ℝ] :=
    ⟨(star vecMVPSNegIJ ⬝ᵥ w).re, r⁻¹ * (w 1).imI, r⁻¹ * (w 1).imJ, r⁻¹ * (w 1).imK⟩
  let dx₀ : Fin 3 → ℍ[ℝ] := w - MulOpposite.op q₀ • vecMVPSNegIJ
  have hdx₀ : gaugedJacobian matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ) (dlam, dx₀) = 0 := by
    rw [gaugedJacobian_apply_diagonal, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨by rw [Matrix.mulVec_sub, hw, mulVec_op_smul, hMx, smul_zero, sub_zero, sub_self], ?_⟩
    rw [map_sub, sub_eq_zero, hlin_op q₀, linearizedGauge_apply]
    congr 1; ext i; fin_cases i <;> simp [q₀, r, mul_inv_cancel_left₀ hr_ne]
  refine ⟨dx₀, hdx₀, fun dx hdx ↦ ?_⟩
  have hdiff : gaugedJacobian matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ) (0, dx - dx₀) = 0 := by
    have hp : ((0 : ℍ[ℝ]), dx - dx₀) = (dlam, dx) - (dlam, dx₀) :=
      Prod.ext (sub_self dlam).symm rfl
    rw [hp, map_sub, hdx, hdx₀, sub_self]
  rw [gaugedJacobian_apply_diagonal, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, zero_smul,
    sub_zero] at hdiff
  obtain ⟨hker_u, hlin_u⟩ := hdiff
  set u := dx - dx₀
  rw [sub_diag_mulVec, matMVPS56_mulVec] at hker_u
  have hu0 : u 0 = 0 := by
    have h1 : (⟨0, 0, 0, 1⟩ * u 0 + ⟨0, -1, 0, 0⟩ * u 1 + ⟨0, 1, 0, 0⟩ * u 2) -
        ⟨0, -1, -1, 0⟩ * u 1 = 0 := congr_fun hker_u 1
    have h2 : (⟨1, -1, 0, 0⟩ * u 0 + ⟨0, 0, 1, 0⟩ * u 1 + ⟨0, 0, -1, 0⟩ * u 2) -
        ⟨0, -1, -1, 0⟩ * u 2 = 0 := congr_fun hker_u 2
    have hsub : (⟨1, -1, 0, -1⟩ : ℍ[ℝ]) * u 0 =
        ((⟨1, -1, 0, 0⟩ * u 0 + ⟨0, 0, 1, 0⟩ * u 1 + ⟨0, 0, -1, 0⟩ * u 2) -
          ⟨0, -1, -1, 0⟩ * u 2) -
        ((⟨0, 0, 0, 1⟩ * u 0 + ⟨0, -1, 0, 0⟩ * u 1 + ⟨0, 1, 0, 0⟩ * u 2) -
          ⟨0, -1, -1, 0⟩ * u 1) := by ext <;> simp <;> ring
    rw [h1, h2, sub_zero] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (fun hc ↦ by simpa using congr_arg (·.re) hc)
  have hu2 : u 2 = ⟨0, 0, 0, 1⟩ * u 1 := by
    have h1 : (⟨0, 0, 0, 1⟩ * u 0 + ⟨0, -1, 0, 0⟩ * u 1 + ⟨0, 1, 0, 0⟩ * u 2) -
        ⟨0, -1, -1, 0⟩ * u 1 = 0 := congr_fun hker_u 1
    rw [hu0, mul_zero, zero_add] at h1
    exact mvps_block_ker_neg_ij h1
  have hu_op : u = MulOpposite.op (Real.sqrt 2 • u 1) • vecMVPSNegIJ :=
    eq_op_smul_vecMVPSNegIJ hu0 hu2
  rw [hu_op, hlin_op] at hlin_u
  set q := Real.sqrt 2 • u 1
  have hq_re : q.re = 0 := by
    have h0 := congr_fun hlin_u 0; simp only [Fin.cons_zero, Pi.zero_apply] at h0; linarith
  have hq_im : quatImVec q = 0 := funext fun i ↦ by
    have hi := congr_fun hlin_u i.succ
    simp only [Fin.cons_succ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hi
    exact hi.resolve_left hr_ne
  have hq0 : q = 0 := by rw [quatImVec_eq_zero_iff.mp hq_im, hq_re, Quaternion.coe_zero]
  rw [hq0, MulOpposite.op_zero, zero_smul] at hu_op
  exact sub_eq_zero.mp hu_op

/-- The kernel of `gaugedJacobian matMVPS56 1 (-i - j, vecMVPSNegIJ)` has real dimension $4$
(corresponding to a null $4 \times 4$ characteristic differential). -/
theorem finrank_ker_gaugedJacobian_matMVPS56_neg_ij :
    Module.finrank ℝ
      (LinearMap.ker
        (gaugedJacobian matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ)).toLinearMap) = 4 := by
  let K := LinearMap.ker (gaugedJacobian matMVPS56 1 (⟨0, -1, -1, 0⟩, vecMVPSNegIJ)).toLinearMap
  let proj : K →ₗ[ℝ] ℍ[ℝ] := (LinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp K.subtype
  have hbij : Function.Bijective proj := by
    refine ⟨fun ⟨⟨lam₁, x₁⟩, h₁⟩ ⟨⟨lam₂, x₂⟩, h₂⟩ heq ↦ ?_, fun dlam ↦ ?_⟩
    · change lam₁ = lam₂ at heq; subst heq
      obtain ⟨_, _, huniq⟩ := exists_gaugedJacobian_eq_zero_matMVPS56_neg_ij lam₁
      have hx : x₁ = x₂ := (huniq x₁ h₁).trans (huniq x₂ h₂).symm
      subst hx; rfl
    · obtain ⟨dx, hdx, _⟩ := exists_gaugedJacobian_eq_zero_matMVPS56_neg_ij dlam
      exact ⟨⟨(dlam, dx), hdx⟩, rfl⟩
  rw [(LinearEquiv.ofBijective proj hbij).finrank_eq, finrank_real_quaternion]

/-- Consequently, the real Newton matrix at $(-\mathbf{i} - \mathbf{j}, x_\star)$ for `matMVPS56`
is singular. -/
theorem not_isUnit_newtonRealMatrix_matMVPS56_neg_ij :
    ¬ IsUnit (newtonRealMatrix matMVPS56 1 ⟨0, -1, -1, 0⟩ vecMVPSNegIJ) := by
  rw [isUnit_newtonRealMatrix_iff_bijective_gaugedJacobian]
  intro hbij
  obtain ⟨dx, hdx, _⟩ := exists_gaugedJacobian_eq_zero_matMVPS56_neg_ij 1
  have h0 : ((1 : ℍ[ℝ]), dx) = (0, 0) :=
    hbij.injective (by rw [hdx, show ((0 : ℍ[ℝ]), (0 : Fin 3 → ℍ[ℝ])) = 0 from rfl, map_zero])
  exact one_ne_zero (congr_arg Prod.fst h0)

end Papers.arxiv_2603_00018
