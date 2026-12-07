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

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Probability.RandomMatrix.SubgaussianSpectralNorm
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sub-Gaussian Spectral Bounds, LDL Diagonal Bounds, Loewner Products, and Weyl Bounds

Formalizes Appendix F.1 (`main.tex:2154-2208`) of Rajarshi Saha, Naomi Sagan, Varun Srivastava,
Andrea J. Goldsmith, and Mert Pilanci, *"Compressing Large Language Models using Low Rank and Low
Precision Decomposition"* (`arXiv:2405.18886v1`), together with the trace, Frobenius-norm, and Gram
eigenvalue consequences invoked in Appendix C:

1. **Sub-Gaussian matrix spectral norm & bounded-entry remark**
   (`\label{lem:spectral-norm-subgaussian-matrices}`, `main.tex:2154-2170`, `1449-1458`):
   bounded random variables satisfy $\|X\|_{\psi_2} \le M / \sqrt{\log 2} \le M / \log 2$, and a
   $d \times m$ random matrix with independent centered $\psi_2$-entries satisfies
   $\mathbb{P}(\|X\|_2 \le 18 K(\sqrt{d} + \sqrt{m} + t)) \ge 1 - 2 e^{-t^2}$ for $t \ge 0$.
2. **Unit upper-triangular LDL decomposition & diagonal eigenvalue bound**
   (`\label{lem:upper_bound_LDL_decomposition_eigenvalue}`, `main.tex:2171-2192`):
   strictly upper-triangular matrices $M$ satisfy $\det(M + I) = 1$, $H = (M + I) D (M + I)^\top$
   is positive semidefinite iff $D_{ii} \ge 0$ for all $i$, canonical basis vectors satisfy
   $e_j^\top H e_j = D_{jj} + \sum_{i > j} D_{ii} M_{ji}^2$, and
   $\max_j D_{jj} \le \lambda_{\max}(H)$ for positive semidefinite $H$.
3. **Loewner ordering for matrix products**
   (`\label{lemma:loewner_order-matrix-product}`, `main.tex:2194-2202`):
   $\sigma_{\min}^2(A)\, B^\top B \preccurlyeq B^\top A^\top A B \preccurlyeq \|A\|_2^2\, B^\top B$,
   with positive-semidefinite trace and Frobenius submultiplicativity corollaries.
4. **Singular-value Weyl perturbation & Gram eigenvalue identities**
   (`\label{lem:lower-bound-minimum-singular-value-matrix-sum}`, `main.tex:2204-2208`):
   $\sigma_i(A + B) \ge \sigma_i(A) - \|B\|_2$ for all $i \in \mathbb{N}$,
   $\sigma_{\min}(A + B) \ge \sigma_{\min}(A) - \|B\|_2$, and Gram spectral identities for
   $X^\top X$, $X X^\top$, and $\frac{1}{m} X^\top X$.

## Main declarations

* `Papers.arxiv_2405_18886.subgaussianNorm_le_div_sqrt_log_two`,
  `Papers.arxiv_2405_18886.subgaussianNorm_le_div_log_two`,
  `Papers.arxiv_2405_18886.spectral_norm_subgaussian_matrix_tail`,
  `Papers.arxiv_2405_18886.spectral_norm_subgaussian_matrix_prob_ge`,
  `Papers.arxiv_2405_18886.exists_const_spectral_norm_subgaussian_matrix`,
  `Papers.arxiv_2405_18886.spectral_norm_bounded_subgaussian_matrix_tail`,
  `Papers.arxiv_2405_18886.spectral_norm_bounded_subgaussian_matrix_prob_ge`.
* `Papers.arxiv_2405_18886.det_add_one_eq_one_of_isStrictlyUpperTriangular`,
  `Papers.arxiv_2405_18886.isUnit_add_one_of_isStrictlyUpperTriangular`,
  `Papers.arxiv_2405_18886.posSemidef_unitUpper_ldl_iff`,
  `Papers.arxiv_2405_18886.diag_unitUpper_ldl_eq`,
  `Papers.arxiv_2405_18886.ldl_diag_le_max_eigenvalue`,
  `Papers.arxiv_2405_18886.ldl_sup_diag_le_max_eigenvalue`,
  `Papers.arxiv_2405_18886.exists_not_ldl_diag_le_max_eigenvalue_of_not_posSemidef`.
* `Papers.arxiv_2405_18886.loewner_order_matrix_product`,
  `Papers.arxiv_2405_18886.trace_loewner_mono`,
  `Papers.arxiv_2405_18886.trace_mul_posSemidef_le_opNorm_mul_trace`,
  `Papers.arxiv_2405_18886.frobeniusNorm_mul_sq_le_opNorm_sq_mul_frobeniusNorm_sq`,
  `Papers.arxiv_2405_18886.frobeniusNorm_mul_sq_le_opNorm_sq_left`.
* `Papers.arxiv_2405_18886.singularValues_add_ge_sub_opNorm`,
  `Papers.arxiv_2405_18886.minSingularValue_add_ge`,
  `Papers.arxiv_2405_18886.minSingularValue_sub_ge`,
  `Papers.arxiv_2405_18886.posSemidef_transpose_mul_self`,
  `Papers.arxiv_2405_18886.l2_opNorm_transpose_mul_self`,
  `Papers.arxiv_2405_18886.l2_opNorm_self_mul_transpose`,
  `Papers.arxiv_2405_18886.l2_opNorm_scaledGram_eq`,
  `Papers.arxiv_2405_18886.maxEigenvalue_scaledGram_eq`.

## Source correspondence

* `arXiv:2405.18886v1`, `main.tex:2154-2170`:
  `subgaussianNorm_le_div_log_two`, `spectral_norm_subgaussian_matrix_tail`,
  `spectral_norm_subgaussian_matrix_prob_ge`, `exists_const_spectral_norm_subgaussian_matrix`,
  `spectral_norm_bounded_subgaussian_matrix_tail`,
  `spectral_norm_bounded_subgaussian_matrix_prob_ge`.
* `arXiv:2405.18886v1`, `main.tex:2171-2192`:
  `posSemidef_unitUpper_ldl_iff`, `diag_unitUpper_ldl_eq`,
  `ldl_diag_le_max_eigenvalue`, `ldl_sup_diag_le_max_eigenvalue`.
* `arXiv:2405.18886v1`, `main.tex:2194-2202`:
  `loewner_order_matrix_product`, `trace_mul_posSemidef_le_opNorm_mul_trace`,
  `frobeniusNorm_mul_sq_le_opNorm_sq_mul_frobeniusNorm_sq`.
* `arXiv:2405.18886v1`, `main.tex:2204-2208`:
  `singularValues_add_ge_sub_opNorm`, `minSingularValue_add_ge`, `minSingularValue_sub_ge`.

## Formalization Notes

* In `\label{lem:upper_bound_LDL_decomposition_eigenvalue}` (`arXiv:2405.18886v1`,
  `main.tex:2171-2192`), throughout the paper $H = \frac{1}{m} X^\top X$ is positive semidefinite,
  which ensures $D_{ii} \ge 0$ in the exact identity
  $e_j^\top H e_j = D_{jj} + \sum_{i > j} D_{ii} M_{ji}^2$ (written without the $D_{ii}$ factor on
  `main.tex:2184`). Without positive semidefiniteness of $H$, a negative entry $D_{ii} < 0$
  ($i > j$) can violate $D_{jj} \le \lambda_{\max}(H)$
  (`exists_not_ldl_diag_le_max_eigenvalue_of_not_posSemidef`).
-/

public section
noncomputable section

namespace Papers.arxiv_2405_18886

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

universe u

/-! ### 1. Sub-Gaussian Matrix Spectral Norm and Bounded-Entry Bridge (Lemma F.2) -/

/-- Almost-everywhere bounded real random variables belong to $L^{\psi_2}(P)$ and satisfy the sharp
bound $\|X\|_{\psi_2, P} \le M / \sqrt{\log 2}$. -/
theorem subgaussianNorm_le_div_sqrt_log_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    MeasureTheory.MemOrlicz (expPowerYoung 2) X P ∧
      orliczPsiNorm 2 X P ≤ M / Real.sqrt (Real.log 2) := by
  have hbdd' : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M := hbdd.mono fun _ h ↦ by rwa [Real.norm_eq_abs]
  exact ⟨memOrlicz_expPowerYoung_two_of_ae_norm_le hX hM hbdd',
    orliczPsiNorm_two_le_div_sqrt_log_two hX hM hbdd'⟩

/-- Sub-Gaussian norm bound $\|X\|_{\psi_2, P} \le M / \log 2$ for almost-everywhere bounded random
variables $|X| \le M$ ($M \ge 0$). -/
theorem subgaussianNorm_le_div_log_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} (hX : AEStronglyMeasurable X P) (hM : 0 ≤ M)
    (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    orliczPsiNorm 2 X P ≤ M / Real.log 2 :=
  orliczPsiNorm_two_le_div_log_two hX hM (hbdd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Set Ω) :
    1 - P.real Sᶜ ≤ P.real S := by
  have huniv : P.real Set.univ = 1 := probReal_univ
  have hunion : P.real (S ∪ Sᶜ) ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
  rw [Set.union_compl_self, huniv] at hunion
  linarith

/-- Explicit-constant ($C = 18$) spectral-norm tail bound for a $d \times m$ random matrix with
independent, zero-mean, $\psi_2$-sub-Gaussian entries bounded in $\psi_2$-norm by $K \ge 0$. -/
theorem spectral_norm_subgaussian_matrix_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {X : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω ↦ X ω p.1 p.2) P)
    (hmem : ∀ i j, MeasureTheory.MemOrlicz (expPowerYoung 2) (fun ω ↦ X ω i j) P)
    (hmean : ∀ i j, ∫ ω, X ω i j ∂P = 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, orliczPsiNorm 2 (fun ω ↦ X ω i j) P ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 18 * K * (Real.sqrt d + Real.sqrt m + t) < ‖X ω‖} ≤ 2 * Real.exp (-t ^ 2) := by
  simpa only [Fintype.card_fin] using
    measureReal_l2_opNorm_gt_le_of_orliczPsiNorm_two_le hindep hmem hmean hK0 hK ht

/-- Complementary high-probability spectral-norm bound ($C = 18$): with probability at least
$1 - 2 \exp(-t^2)$, $\|X\|_2 \le 18 K (\sqrt{d} + \sqrt{m} + t)$. -/
theorem spectral_norm_subgaussian_matrix_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} {X : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω ↦ X ω p.1 p.2) P)
    (hmem : ∀ i j, MeasureTheory.MemOrlicz (expPowerYoung 2) (fun ω ↦ X ω i j) P)
    (hmean : ∀ i j, ∫ ω, X ω i j ∂P = 0)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, orliczPsiNorm 2 (fun ω ↦ X ω i j) P ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2) ≤
      P.real {ω | ‖X ω‖ ≤ 18 * K * (Real.sqrt d + Real.sqrt m + t)} := by
  have hcompl : ({ω | ‖X ω‖ ≤ 18 * K * (Real.sqrt d + Real.sqrt m + t)})ᶜ =
      {ω | 18 * K * (Real.sqrt d + Real.sqrt m + t) < ‖X ω‖} := by
    ext ω; simp [not_le]
  have htail := spectral_norm_subgaussian_matrix_tail hindep hmem hmean hK0 hK ht
  linarith [one_sub_measureReal_compl_le P {ω | ‖X ω‖ ≤ 18 * K * (Real.sqrt d + Real.sqrt m + t)},
    hcompl ▸ htail]

/-- Absolute-constant formulation of the sub-Gaussian random matrix spectral-norm bound: there
exists $C > 0$ (witnessed by $C = 18$) such that for every $d \times m$ random matrix $X$ with
independent centered $\psi_2$-sub-Gaussian entries of norm at most $K \ge 0$ and every $t > 0$,
$\mathbb{P}(\|X\|_2 \le C K (\sqrt{d} + \sqrt{m} + t)) \ge 1 - 2 \exp(-t^2)$. -/
theorem exists_const_spectral_norm_subgaussian_matrix :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (d m : ℕ) (X : Ω → Matrix (Fin d) (Fin m) ℝ) (K t : ℝ),
      iIndepFun (fun p : Fin d × Fin m ↦ fun ω ↦ X ω p.1 p.2) P →
      (∀ i j, MeasureTheory.MemOrlicz (expPowerYoung 2) (fun ω ↦ X ω i j) P) →
      (∀ i j, ∫ ω, X ω i j ∂P = 0) →
      0 ≤ K → (∀ i j, orliczPsiNorm 2 (fun ω ↦ X ω i j) P ≤ K) →
      0 < t →
      1 - 2 * Real.exp (-t ^ 2) ≤
        P.real {ω | ‖X ω‖ ≤ C * K * (Real.sqrt d + Real.sqrt m + t)} := by
  refine ⟨18, by norm_num, ?_⟩
  intro Ω _ P _ d m X K t hindep hmem hmean hK0 hK ht
  exact spectral_norm_subgaussian_matrix_prob_ge hindep hmem hmean hK0 hK ht.le

/-- Bounded-entry spectral-norm tail bound: if $E : \Omega \to \mathbb{R}^{d \times m}$ has
independent, zero-mean entries satisfying $|E_{ij}| \le \Delta$ almost surely ($\Delta \ge 0$),
then $\mathbb{P}(\|E\|_2 > 18 (\Delta / \log 2)(\sqrt{d} + \sqrt{m} + t)) \le 2 \exp(-t^2)$. -/
theorem spectral_norm_bounded_subgaussian_matrix_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {E : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω ↦ E ω p.1 p.2) P)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ E ω i j) P)
    (hmean : ∀ i j, ∫ ω, E ω i j ∂P = 0)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hbdd : ∀ i j, ∀ᵐ ω ∂P, |E ω i j| ≤ Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 18 * (Δ / Real.log 2) * (Real.sqrt d + Real.sqrt m + t) < ‖E ω‖} ≤
      2 * Real.exp (-t ^ 2) := by
  simpa only [Fintype.card_fin] using
    measureReal_l2_opNorm_gt_le_of_ae_abs_le hindep hmeas hmean hΔ hbdd ht

/-- Complementary high-probability spectral-norm bound for bounded centered independent entries
$|E_{ij}| \le \Delta$ ($\Delta \ge 0$). -/
theorem spectral_norm_bounded_subgaussian_matrix_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {E : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hindep : iIndepFun (fun p : Fin d × Fin m ↦ fun ω ↦ E ω p.1 p.2) P)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ E ω i j) P)
    (hmean : ∀ i j, ∫ ω, E ω i j ∂P = 0)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hbdd : ∀ i j, ∀ᵐ ω ∂P, |E ω i j| ≤ Δ)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2) ≤
      P.real {ω | ‖E ω‖ ≤ 18 * (Δ / Real.log 2) * (Real.sqrt d + Real.sqrt m + t)} := by
  have hcompl : ({ω | ‖E ω‖ ≤ 18 * (Δ / Real.log 2) * (Real.sqrt d + Real.sqrt m + t)})ᶜ =
      {ω | 18 * (Δ / Real.log 2) * (Real.sqrt d + Real.sqrt m + t) < ‖E ω‖} := by
    ext ω; simp [not_le]
  have htail := spectral_norm_bounded_subgaussian_matrix_tail hindep hmeas hmean hΔ hbdd ht
  linarith [one_sub_measureReal_compl_le P
    {ω | ‖E ω‖ ≤ 18 * (Δ / Real.log 2) * (Real.sqrt d + Real.sqrt m + t)}, hcompl ▸ htail]

/-! ### 2. Unit Upper-Triangular LDL Decomposition and Diagonal Eigenvalue Bound (Lemma F.3) -/

/-- If $M$ is strictly upper triangular, then $M + I$ is upper triangular. -/
theorem isUpperTriangular_add_one_of_isStrictlyUpperTriangular {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsStrictlyUpperTriangular) :
    (M + 1).IsUpperTriangular := by
  intro i j hij
  have hij' : j < i := hij
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) i j = 0 := Matrix.one_apply_ne hij'.ne'
  rw [Matrix.add_apply M (1 : Matrix (Fin d) (Fin d) ℝ) i j,
    Matrix.isStrictlyUpperTriangular_iff_le.mp hM hij'.le, h1, zero_add]

/-- If $M$ is strictly upper triangular, then $\det(M + I) = 1$. -/
theorem det_add_one_eq_one_of_isStrictlyUpperTriangular {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) : (M + 1).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_add_one_of_isStrictlyUpperTriangular hM)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) i i = 1 := Matrix.one_apply_eq i
  rw [Matrix.add_apply M (1 : Matrix (Fin d) (Fin d) ℝ) i i, hM.diag_eq_zero i, h1, zero_add]

/-- If $M$ is strictly upper triangular, then $M + I$ is invertible. -/
theorem isUnit_add_one_of_isStrictlyUpperTriangular {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) : IsUnit (M + 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_add_one_eq_one_of_isStrictlyUpperTriangular hM]
  exact isUnit_one

/-- Right inverse identity $(M + I)(M + I)^{-1} = I$ for strictly upper-triangular $M$. -/
theorem mul_inv_add_one_of_isStrictlyUpperTriangular {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) : (M + 1) * (M + 1)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (M + 1)
    (by rw [det_add_one_eq_one_of_isStrictlyUpperTriangular hM]; exact isUnit_one)

/-- Left inverse identity $(M + I)^{-1}(M + I) = I$ for strictly upper-triangular $M$. -/
theorem inv_add_one_mul_of_isStrictlyUpperTriangular {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) : (M + 1)⁻¹ * (M + 1) = 1 :=
  Matrix.nonsing_inv_mul (M + 1)
    (by rw [det_add_one_eq_one_of_isStrictlyUpperTriangular hM]; exact isUnit_one)

/-- For strictly upper-triangular $M$ and $D : \mathrm{Fin}\, d \to \mathbb{R}$, the unit
upper-triangular LDL matrix $(M + I)\,\mathrm{diag}(D)\,(M + I)^\top$ is positive semidefinite if
and only if $D_i \ge 0$ for every $i$. -/
theorem posSemidef_unitUpper_ldl_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ) :
    ((M + 1) * Matrix.diagonal D * (M + 1)ᵀ).PosSemidef ↔ ∀ i : Fin d, 0 ≤ D i := by
  constructor
  · intro hH i
    have hinv : Matrix.diagonal D =
        (M + 1)⁻¹ * ((M + 1) * Matrix.diagonal D * (M + 1)ᵀ) * ((M + 1)⁻¹)ᵀ := by
      have h1 := inv_add_one_mul_of_isStrictlyUpperTriangular hM
      calc Matrix.diagonal D
          = 1 * Matrix.diagonal D * 1ᵀ := by simp
        _ = ((M + 1)⁻¹ * (M + 1)) * Matrix.diagonal D * ((M + 1)⁻¹ * (M + 1))ᵀ := by rw [h1]
        _ = (M + 1)⁻¹ * ((M + 1) * Matrix.diagonal D * (M + 1)ᵀ) * ((M + 1)⁻¹)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hD_psd : (Matrix.diagonal D).PosSemidef := by
      rw [hinv, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hH.mul_mul_conjTranspose_same (M + 1)⁻¹
    have hdiag := hD_psd.diag_nonneg (i := i)
    rwa [Matrix.diagonal_apply_eq] at hdiag
  · intro hD
    have hD_psd : (Matrix.diagonal D).PosSemidef := Matrix.PosSemidef.diagonal hD
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hD_psd.mul_mul_conjTranspose_same (M + 1)

/-- Canonical-basis diagonal expansion $e_j^\top H e_j = D_j + \sum_{i > j} D_i M_{ji}^2$ for
$H = (M + I)\,\mathrm{diag}(D)\,(M + I)^\top$ with $M$ strictly upper triangular. -/
theorem diag_unitUpper_ldl_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsStrictlyUpperTriangular) (D : Fin d → ℝ) (j : Fin d) :
    ((M + 1) * Matrix.diagonal D * (M + 1)ᵀ : Matrix (Fin d) (Fin d) ℝ) j j =
      D j + ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j < i), D i * (M j i) ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℝ := M + 1
  let H : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal D * Uᵀ
  change H j j = D j + ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j < i), D i * (M j i) ^ 2
  have hexp : H j j = ∑ i : Fin d, D i * (U j i) ^ 2 := by
    dsimp only [H]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ j < i), add_comm]
  congr 1
  · have hle : Finset.univ.filter (fun i : Fin d ↦ ¬j < i) =
        insert j (Finset.univ.filter (fun i : Fin d ↦ i < j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      omega
    rw [hle, Finset.sum_insert (by simp)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i < j), D i * (U j i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hij : i < j := (Finset.mem_filter.1 hi).2
        have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) j i = 0 := Matrix.one_apply_ne hij.ne'
        have hU0 : U j i = 0 := by
          dsimp only [U]
          rw [Matrix.add_apply M (1 : Matrix (Fin d) (Fin d) ℝ) j i,
            Matrix.isStrictlyUpperTriangular_iff_le.mp hM hij.le, h1, zero_add]
        rw [hU0, zero_pow two_ne_zero, mul_zero]
    have h1j : (1 : Matrix (Fin d) (Fin d) ℝ) j j = 1 := Matrix.one_apply_eq j
    have hUjj : U j j = 1 := by
      dsimp only [U]
      rw [Matrix.add_apply M (1 : Matrix (Fin d) (Fin d) ℝ) j j, hM.diag_eq_zero j, h1j, zero_add]
    rw [hrest, add_zero, hUjj, one_pow, mul_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hji : j < i := (Finset.mem_filter.1 hi).2
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) j i = 0 := Matrix.one_apply_ne hji.ne
    have hUji : U j i = M j i := by
      dsimp only [U]
      rw [Matrix.add_apply M (1 : Matrix (Fin d) (Fin d) ℝ) j i, h1, add_zero]
    rw [hUji]

/-- **LDL diagonal eigenvalue upper bound**: if $H = (M + I)\,\mathrm{diag}(D)\,(M + I)^\top$ is
positive semidefinite with $M$ strictly upper triangular, then every diagonal entry $D_j$ is bounded
above by the largest eigenvalue $\lambda_{\max}(H) = \|H\|_2$. -/
theorem ldl_diag_le_max_eigenvalue {d : ℕ} {H M : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ}
    (hH : H.PosSemidef) (hM : M.IsStrictlyUpperTriangular)
    (hLDL : H = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) (j : Fin d) :
    D j ≤ hH.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact j.pos⟩ := by
  have : Nonempty (Fin d) := ⟨j⟩
  have hD_nn : ∀ i : Fin d, 0 ≤ D i := (posSemidef_unitUpper_ldl_iff hM D).1 (hLDL ▸ hH)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j < i), D i * (M j i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD_nn i) (sq_nonneg _)
  have hDj_le_Hjj : D j ≤ H j j := by
    rw [hLDL, diag_unitUpper_ldl_eq hM D j]; linarith
  have hHjj_le_norm : H j j ≤ ‖H‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm H j j)
  rw [← hH.l2_opNorm_eq_eigenvalues₀_zero]
  exact hDj_le_Hjj.trans hHjj_le_norm

/-- Maximum-over-index formulation $\max_j D_j \le \lambda_{\max}(H)$ for $d \ge 1$. -/
theorem ldl_sup_diag_le_max_eigenvalue {d : ℕ} [Nonempty (Fin d)]
    {H M : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ}
    (hH : H.PosSemidef) (hM : M.IsStrictlyUpperTriangular)
    (hLDL : H = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ) :
    Finset.univ.sup' Finset.univ_nonempty D ≤
      hH.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  Finset.sup'_le Finset.univ_nonempty D fun j _ ↦ ldl_diag_le_max_eigenvalue hH hM hLDL j

/-- Counterexample showing that without positive semidefiniteness of $H$, a symmetric matrix
$H = (M + I)\,\mathrm{diag}(D)\,(M + I)^\top$ with strictly upper-triangular $M$ can violate
$D_0 \le \lambda_{\max}(H)$. -/
theorem exists_not_ldl_diag_le_max_eigenvalue_of_not_posSemidef :
    ∃ (H M : Matrix (Fin 2) (Fin 2) ℝ) (D : Fin 2 → ℝ) (hH : H.IsHermitian),
      M.IsStrictlyUpperTriangular ∧
      H = (M + 1) * Matrix.diagonal D * (M + 1)ᵀ ∧
      hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < D 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  let D : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -10
  let H : Matrix (Fin 2) (Fin 2) ℝ := (M + 1) * Matrix.diagonal D * (M + 1)ᵀ
  have hM : M.IsStrictlyUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [H]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨H, M, D, hH, hM, rfl, ?_⟩
  let idx0 : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
  let u : EuclideanSpace ℝ (Fin 2) := hH.eigenvectorBasis (Fintype.equivOfCardEq
    (Fintype.card_fin (Fintype.card (Fin 2))) idx0)
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one _
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have heig_vec : H *ᵥ u.ofLp = (hH.eigenvalues₀ idx0) • u.ofLp := by
    simpa [u, Matrix.IsHermitian.eigenvalues] using hH.mulVec_eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) idx0)
  have hquad : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) = hH.eigenvalues₀ idx0 := by
    rw [heig_vec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_two, ← sq]
    rw [hu_sq, mul_one]
  have hH00 : H 0 0 = -39 := by
    simp only [H, M, D, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hH01 : H 0 1 = -20 := by
    simp only [H, M, D, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hH10 : H 1 0 = -20 := by
    simp only [H, M, D, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hH11 : H 1 1 = -10 := by
    simp only [H, M, D, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hquad_val : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) =
      -39 * u.ofLp 0 ^ 2 - 40 * u.ofLp 0 * u.ofLp 1 - 10 * u.ofLp 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hH00, hH01, hH10, hH11]
    ring
  have hneg : u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) < 1 := by
    rw [hquad_val]
    have hsq1 : 0 ≤ (6 * u.ofLp 0 + (10 / 3 : ℝ) * u.ofLp 1) ^ 2 := sq_nonneg _
    nlinarith [hu_sq, sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  rw [← hquad]
  simpa [D] using hneg

/-! ### 3. Loewner Ordering for Matrix Products and Trace Bounds (Lemma F.4) -/

/-- For any real matrix $X$, the right Gram matrix $X^\top X$ is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {m d : Type*} [Fintype m] [Finite d] (X : Matrix m d ℝ) :
    (Xᵀ * X).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self X

private lemma loewner_gram_sandwich {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (A : Matrix m d ℝ) :
    (A.minSingularValue ^ 2) • (1 : Matrix d d ℝ) ≤ Aᵀ * A ∧
      Aᵀ * A ≤ (‖A‖ ^ 2) • (1 : Matrix d d ℝ) := by
  have hinner : ∀ (u : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ d),
      ⟪u, A.toEuclideanLin w⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := fun u w ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  have hquad_A : ∀ y : d → ℝ,
      y ⬝ᵥ ((Aᵀ * A) *ᵥ y) = ‖A.toEuclideanLin (WithLp.toLp 2 y)‖ ^ 2 := fun y ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← real_inner_self_eq_norm_sq, hinner]
    rfl
  have hquad_one : ∀ y : d → ℝ,
      y ⬝ᵥ ((1 : Matrix d d ℝ) *ᵥ y) = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ d)‖ ^ 2 := fun y ↦ by
    have h1 : ∀ u w : EuclideanSpace ℝ d,
        ⟪u, (1 : Matrix d d ℝ).toEuclideanLin w⟫_ℝ = u.ofLp ⬝ᵥ ((1 : Matrix d d ℝ) *ᵥ w.ofLp) :=
      fun u w ↦ by
        simp [Matrix.toEuclideanLin, PiLp.inner_apply, dotProduct, mul_comm]
    have h2 := h1 (WithLp.toLp 2 y) (WithLp.toLp 2 y)
    have h3 : (1 : Matrix d d ℝ).toEuclideanLin (WithLp.toLp 2 y) = WithLp.toLp 2 y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [h3, real_inner_self_eq_norm_sq] at h2
    exact h2.symm
  have hsym_AA : (Aᵀ * A).IsHermitian := (posSemidef_transpose_mul_self A).isHermitian
  have hsym_smul : ∀ c : ℝ, (c • (1 : Matrix d d ℝ)).IsHermitian := fun c ↦ by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hsym_AA.sub (hsym_smul _)) fun y ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hquad_A, hquad_one, sub_nonneg]
    exact A.sq_minSingularValue_mul_norm_sq_le (WithLp.toLp 2 y)
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hsym_smul _).sub hsym_AA) fun y ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hquad_A, hquad_one, sub_nonneg]
    let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := d)).trans
      LinearMap.toContinuousLinearMap A
    have hL : ‖L‖ = ‖A‖ := (Matrix.l2_opNorm_def A).symm
    have hbound : ‖A.toEuclideanLin (WithLp.toLp 2 y)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 y :
        EuclideanSpace ℝ d)‖ := by
      calc ‖A.toEuclideanLin (WithLp.toLp 2 y)‖ = ‖L (WithLp.toLp 2 y)‖ := rfl
        _ ≤ ‖L‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ d)‖ := L.le_opNorm _
        _ = ‖A‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ d)‖ := by rw [hL]
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (mul_pow _ _ 2)

/-- **Loewner ordering for matrix products**: for any $A \in \mathbb{R}^{m \times d}$ and
$B \in \mathbb{R}^{d \times k}$,
$\sigma_{\min}^2(A)\, B^\top B \preccurlyeq B^\top A^\top A B \preccurlyeq \|A\|_2^2\, B^\top B$. -/
theorem loewner_order_matrix_product {m d k : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    [Finite k] (A : Matrix m d ℝ) (B : Matrix d k ℝ) :
    (A.minSingularValue ^ 2) • (Bᵀ * B) ≤ Bᵀ * Aᵀ * A * B ∧
      Bᵀ * Aᵀ * A * B ≤ (‖A‖ ^ 2) • (Bᵀ * B) := by
  obtain ⟨hlow, hupp⟩ := loewner_gram_sandwich A
  rw [Matrix.le_iff] at hlow hupp ⊢
  rw [Matrix.le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := hlow.conjTranspose_mul_mul_same B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have heq : Bᵀ * (Aᵀ * A - A.minSingularValue ^ 2 • (1 : Matrix d d ℝ)) * B =
        Bᵀ * Aᵀ * A * B - A.minSingularValue ^ 2 • (Bᵀ * B) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rwa [heq] at h1
  · have h1 := hupp.conjTranspose_mul_mul_same B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have heq : Bᵀ * (‖A‖ ^ 2 • (1 : Matrix d d ℝ) - Aᵀ * A) * B =
        ‖A‖ ^ 2 • (Bᵀ * B) - Bᵀ * Aᵀ * A * B := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rwa [heq] at h1

/-- Matrix trace is monotone with respect to the Loewner partial order. -/
theorem trace_loewner_mono {k : Type*} [Fintype k] {P Q : Matrix k k ℝ} (hPQ : P ≤ Q) :
    P.trace ≤ Q.trace := by
  rw [Matrix.le_iff] at hPQ
  have hsub : 0 ≤ (Q - P).trace :=
    Finset.sum_nonneg fun i _ ↦ hPQ.diag_nonneg (i := i)
  rw [Matrix.trace_sub] at hsub
  linarith

private lemma trace_mul_transpose_eq_frobeniusNorm_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    (M * Mᵀ).trace = Matrix.frobNorm M ^ 2 := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, sq]

/-- For any positive-semidefinite $H \in \mathbb{R}^{d \times d}$ and
$B \in \mathbb{R}^{k \times d}$,
$\mathrm{tr}(B H B^\top) \le \|H\|_2\, \mathrm{tr}(B B^\top) = \|H\|_2 \|B\|_F^2$. -/
theorem trace_mul_posSemidef_le_opNorm_mul_trace {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] {H : Matrix d d ℝ} (hH : H.PosSemidef) (B : Matrix k d ℝ) :
    (B * H * Bᵀ).trace ≤ ‖H‖ * (B * Bᵀ).trace ∧
      (B * H * Bᵀ).trace ≤ ‖H‖ * Matrix.frobNorm B ^ 2 := by
  let S : Matrix d d ℝ := CFC.sqrt H
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)
  have hS_sym : Sᵀ = S := by
    have h1 := hS_psd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hS_sq : Sᵀ * S = H := by
    rw [hS_sym, ← sq, CFC.sq_sqrt H (Matrix.nonneg_iff_posSemidef.2 hH)]
  have hS_norm : ‖S‖ ^ 2 = ‖H‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_sq, ← sq] at h1
    exact h1.symm
  have hloew := (loewner_order_matrix_product S Bᵀ).2
  simp only [Matrix.transpose_transpose] at hloew
  have hprod : B * Sᵀ * S * Bᵀ = B * H * Bᵀ := by
    calc B * Sᵀ * S * Bᵀ = B * (Sᵀ * S) * Bᵀ := by simp [Matrix.mul_assoc]
      _ = B * H * Bᵀ := by rw [hS_sq]
  rw [hprod, hS_norm] at hloew
  have htr := trace_loewner_mono hloew
  rw [Matrix.trace_smul, smul_eq_mul] at htr
  refine ⟨htr, ?_⟩
  rwa [trace_mul_transpose_eq_frobeniusNorm_sq B] at htr

private lemma l2_opNorm_transpose {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Frobenius-spectral submultiplicativity $\|B A\|_F^2 \le \|A\|_2^2 \|B\|_F^2$. -/
theorem frobeniusNorm_mul_sq_le_opNorm_sq_mul_frobeniusNorm_sq {m d k : Type*} [Fintype m]
    [Fintype d] [DecidableEq d] [Fintype k] (A : Matrix m d ℝ) (B : Matrix k m ℝ) :
    Matrix.frobNorm (B * A) ^ 2 ≤ ‖A‖ ^ 2 * Matrix.frobNorm B ^ 2 := by
  classical
  have hloew := (loewner_order_matrix_product Aᵀ Bᵀ).2
  simp only [Matrix.transpose_transpose] at hloew
  rw [l2_opNorm_transpose A] at hloew
  have hprod : B * A * Aᵀ * Bᵀ = (B * A) * (B * A)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hprod] at hloew
  have htr := trace_loewner_mono hloew
  rw [Matrix.trace_smul, smul_eq_mul, trace_mul_transpose_eq_frobeniusNorm_sq (B * A),
    trace_mul_transpose_eq_frobeniusNorm_sq B] at htr
  exact htr

/-- Left-factor Frobenius-spectral submultiplicativity $\|A C\|_F^2 \le \|A\|_2^2 \|C\|_F^2$. -/
theorem frobeniusNorm_mul_sq_le_opNorm_sq_left {m d k : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] [Fintype k] (A : Matrix m d ℝ) (C : Matrix d k ℝ) :
    Matrix.frobNorm (A * C) ^ 2 ≤ ‖A‖ ^ 2 * Matrix.frobNorm C ^ 2 := by
  classical
  rw [← Matrix.frobNorm_transpose (A * C), Matrix.transpose_mul]
  have h1 := frobeniusNorm_mul_sq_le_opNorm_sq_mul_frobeniusNorm_sq Aᵀ Cᵀ
  rwa [l2_opNorm_transpose A, Matrix.frobNorm_transpose C] at h1

/-! ### 4. Singular-Value Weyl Perturbation (Lemma F.5) and Gram Eigenvalues -/

/-- **Weyl singular-value perturbation inequality**: for rectangular matrices
$A, B \in \mathbb{R}^{m \times n}$ and every index $i \in \mathbb{N}$,
$\sigma_i(A + B) \ge \sigma_i(A) - \|B\|_2$. -/
theorem singularValues_add_ge_sub_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (i : ℕ) :
    (A.toEuclideanLin).singularValues i - ‖B‖ ≤ ((A + B).toEuclideanLin).singularValues i := by
  set T := A.toEuclideanLin
  set S := (A + B).toEuclideanLin
  rcases lt_or_ge i (Module.finrank ℝ (EuclideanSpace ℝ n)) with hi | hi
  · obtain ⟨V, hV, hTV⟩ :=
      T.isSymmetric_adjoint_comp_self.exists_submodule_forall_unit_eigenvalue_le_re_inner rfl
        ⟨i, hi⟩
    obtain ⟨x, hxV, hx_norm, hSx⟩ :=
      S.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue rfl ⟨i, hi⟩ V hV
    have hTx := hTV x hxV hx_norm
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      RCLike.re_to_real] at hTx hSx
    rw [← T.sq_singularValues_of_lt rfl hi] at hTx
    rw [← S.sq_singularValues_of_lt rfl hi] at hSx
    have hT_le : T.singularValues i ≤ ‖T x‖ :=
      (pow_le_pow_iff_left₀ (T.singularValues_nonneg i) (norm_nonneg _) two_ne_zero).1 hTx
    have hS_ge : ‖S x‖ ≤ S.singularValues i :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (S.singularValues_nonneg i) two_ne_zero).1 hSx
    have hBx : ‖B.toEuclideanLin x‖ ≤ ‖B‖ := by
      let LB := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap B
      have hLB : ‖LB‖ = ‖B‖ := (Matrix.l2_opNorm_def B).symm
      calc ‖B.toEuclideanLin x‖ = ‖LB x‖ := rfl
        _ ≤ ‖LB‖ * ‖x‖ := LB.le_opNorm x
        _ = ‖B‖ := by rw [hLB, hx_norm, mul_one]
    have hdiff : T x = S x - B.toEuclideanLin x := by
      simp [T, S, map_add, add_sub_cancel_right]
    have htri : ‖T x‖ ≤ ‖S x‖ + ‖B.toEuclideanLin x‖ := by
      rw [hdiff]; exact norm_sub_le _ _
    linarith
  · rw [T.singularValues_of_finrank_le hi]
    linarith [norm_nonneg B, S.singularValues_nonneg i]

/-- **Minimum singular value perturbation bound**:
$\sigma_{\min}(A + B) \ge \sigma_{\min}(A) - \|B\|_2$. -/
theorem minSingularValue_add_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    A.minSingularValue - ‖B‖ ≤ (A + B).minSingularValue := by
  rw [Matrix.minSingularValue_def, Matrix.minSingularValue_def]
  exact singularValues_add_ge_sub_opNorm A B (Fintype.card n - 1)

/-- Subtraction corollary $\sigma_{\min}(A - B) \ge \sigma_{\min}(A) - \|B\|_2$. -/
theorem minSingularValue_sub_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    A.minSingularValue - ‖B‖ ≤ (A - B).minSingularValue := by
  simpa [sub_eq_add_neg, norm_neg] using minSingularValue_add_ge A (-B)

/-- Spectral norm of the right Gram matrix: $\|X^\top X\|_2 = \|X\|_2^2$. -/
theorem l2_opNorm_transpose_mul_self {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (X : Matrix m d ℝ) :
    ‖Xᵀ * X‖ = ‖X‖ ^ 2 := by
  simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose_mul_self X

/-- Spectral norm of the left Gram matrix: $\|X X^\top\|_2 = \|X\|_2^2$. -/
theorem l2_opNorm_self_mul_transpose {m d : Type*} [Fintype m] [DecidableEq m] [Fintype d]
    [DecidableEq d] (X : Matrix m d ℝ) :
    ‖X * Xᵀ‖ = ‖X‖ ^ 2 := by
  have h1 := l2_opNorm_transpose_mul_self Xᵀ
  rwa [Matrix.transpose_transpose, l2_opNorm_transpose X] at h1

/-- Scaled Gram Hessian spectral norm identity: for $H = \frac{1}{m} X^\top X$,
$\|H\|_2 = \frac{1}{m} \|X\|_2^2$. -/
theorem l2_opNorm_scaledGram_eq {m d : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
    ‖((1 : ℝ) / (m : ℝ)) • (Xᵀ * X)‖ = (1 / (m : ℝ)) * ‖X‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), l2_opNorm_transpose_mul_self]

/-- Largest sorted eigenvalue of the scaled Gram matrix $H = \frac{1}{m} X^\top X$ equals
$\frac{1}{m} \|X\|_2^2$ when $d > 0$. -/
theorem maxEigenvalue_scaledGram_eq {m d : ℕ} [Nonempty (Fin d)]
    (X : Matrix (Fin m) (Fin d) ℝ)
    (hH : (((1 : ℝ) / (m : ℝ)) • (Xᵀ * X)).PosSemidef :=
      (posSemidef_transpose_mul_self X).smul (by positivity)) :
    hH.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (1 / (m : ℝ)) * ‖X‖ ^ 2 := by
  rw [← hH.l2_opNorm_eq_eigenvalues₀_zero, l2_opNorm_scaledGram_eq X]

end Papers.arxiv_2405_18886
