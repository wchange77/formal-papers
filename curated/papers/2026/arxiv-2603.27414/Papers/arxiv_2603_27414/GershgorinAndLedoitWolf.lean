module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.EmpiricalCovarianceConcentration
public import PaperLib.Statistics.Multivariate.LedoitWolf
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.FiniteSampleBounds
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gershgorin Eigenvalue Bounds and Ledoit-Wolf Excess Risk for MultiPPI

Congruence-rescaled Gershgorin circle eigenvalue bounds for symmetric covariance matrices with
exponentially decaying off-diagonal correlations, dimension-free asymptotic excess-risk vanishing
(`Filter.Tendsto ... atTop (𝓝 0)`) for sub-Gaussian and bounded observations, finite-sample
Ledoit-Wolf shrinkage excess-risk and Frobenius tail bounds, errata counterexamples (Errata 5(c)
and 6), and a non-degenerate
`k = 3, m = 2` joint domain witness for `arXiv:2603.27414v1`.

## Source correspondence & errata
* `sections/appendix/additional_theory.tex`: `\label{cor:gersch}` (54–62), `\label{thm:ledoit}`
  (64–73); `sections/appendix/proofs.tex`: 208–269.
* Erratum 5(c) (`additional_theory.tex:57`): absolute value `|Corr(X_t, X_s)|` and `ρ < 1 / 2`
  (two-sided geometric sum factor of 2) are essential in `\label{cor:gersch}` (`proofs.tex:210`);
  without coordinate independence, the bounded `[0, 1]^k` reading retains `Real.log (2 * k + 2)`
  from covariance concentration (`k * Real.log (2 * k + 2) / N → 0`), while the sub-Gaussian
  reading (`tendsto_setIntegral_multiPPIRisk_sub_of_isSubgaussianVec`,
  `cor_gersch_subgaussian_corr_decay`) keeps `k / N → 0`.
* Erratum 6 (`additional_theory.tex:65–72`, `proofs.tex:265`): unconditional expectation fails on
  singular `ledoitWolfEstimator = 0` (`N = 1`), and `γ_max` vs. `γ_max^4` scaling discrepancy.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Congruence Gershgorin Bounds, and Erratum 4(c) -/

section GershgorinBounds

private lemma exists_unit_eigenvector_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (r : Fin (Fintype.card ι)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ u.ofLp ≠ 0 ∧
      B *ᵥ u.ofLp = hB.eigenvalues₀ r • u.ofLp ∧
      ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ r := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hnorm : ‖b r‖ = 1 := b.orthonormal.1 r
  have hne : (b r).ofLp ≠ 0 := by
    intro h0; have : b r = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hnorm; exact zero_ne_one hnorm
  have heig : B.toEuclideanLin (b r) = hB.eigenvalues₀ r • b r :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace r
  have hmul : B *ᵥ (b r).ofLp = hB.eigenvalues₀ r • (b r).ofLp := by
    ext i; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) heig
  have hinn : ⟪b r, B.toEuclideanLin (b r)⟫_ℝ = hB.eigenvalues₀ r := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  exact ⟨b r, hnorm, hne, hmul, hinn⟩

private lemma eigenvalues₀_congruence_corr_bounds {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i) {θ : ℝ}
    (hcorr : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ θ) :
    let d : Fin k → ℝ := fun i ↦ Real.sqrt (S i i)
    let C : Matrix (Fin k) (Fin k) ℝ :=
      diagonal (fun i ↦ (d i)⁻¹) * S * diagonal (fun i ↦ (d i)⁻¹)
    ∃ hC : C.IsHermitian, S = diagonal d * C * diagonal d ∧
      ∀ r : Fin (Fintype.card (Fin k)), 1 - θ ≤ hC.eigenvalues₀ r ∧ hC.eigenvalues₀ r ≤ 1 + θ := by
  intro d C
  have hd_pos : ∀ i : Fin k, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hv_min.trans_le (hdiag i))
  have hC : C.IsHermitian := by
    dsimp only [C]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_diagonal _).eq, hS.eq, mul_assoc]
  have hS_eq : S = diagonal d * C * diagonal d := by
    ext i j
    simp only [C, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [(hd_pos i).ne', (hd_pos j).ne']
  have hC_diag : ∀ i : Fin k, C i i = 1 := fun i ↦ by
    simp only [C, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d]
    calc (Real.sqrt (S i i))⁻¹ * S i i * (Real.sqrt (S i i))⁻¹
        = S i i / (Real.sqrt (S i i) * Real.sqrt (S i i)) := by ring
      _ = S i i / S i i := by rw [Real.mul_self_sqrt (hv_min.trans_le (hdiag i)).le]
      _ = 1 := div_self (hv_min.trans_le (hdiag i)).ne'
  have hC_off : ∀ i : Fin k, C.offDiagRowSum i ≤ θ := fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le (hcorr i)
    simp only [C, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, d]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hd_pos i)),
      abs_of_pos (inv_pos.mpr (hd_pos j))]
    calc (Real.sqrt (S i i))⁻¹ * |S i j| * (Real.sqrt (S j j))⁻¹
        = |S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j)) := by ring
      _ = |S i j| / Real.sqrt (S i i * S j j) := by
          rw [Real.sqrt_mul (hv_min.trans_le (hdiag i)).le]
  refine ⟨hC, hS_eq, fun r ↦ ?_⟩
  obtain ⟨u, _, hu_ne, hmul, _⟩ := exists_unit_eigenvector_mulVec hC r
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hmul hu_ne
  rw [Matrix.mem_gershgorinRowDisk_iff, Real.norm_eq_abs, hC_diag i] at hi
  exact abs_sub_le_iff.mp (hi.trans (hC_off i)) |>
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩

/-- **Congruence Gershgorin eigenvalue localization**: for a symmetric matrix `S` whose diagonal
variances lie in `[v_min, v_max]` (`0 < v_min`) and whose off-diagonal correlation row sums satisfy
`∑ j ≠ i, |S i j| / √(S i i * S j j) ≤ θ`, every eigenvalue `λ` satisfies `λ ≤ v_max * (1 + θ)`,
and when `θ ≤ 1`, `v_min * (1 - θ) ≤ λ`. -/
theorem eigenvalues₀_bounds_of_offDiagCorr_sum {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min v_max θ : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i ∧ S i i ≤ v_max)
    (hcorr : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ θ) :
    (θ ≤ 1 → ∀ r : Fin (Fintype.card (Fin k)), v_min * (1 - θ) ≤ hS.eigenvalues₀ r) ∧
      (∀ r : Fin (Fintype.card (Fin k)), hS.eigenvalues₀ r ≤ v_max * (1 + θ)) := by
  let d : Fin k → ℝ := fun i ↦ Real.sqrt (S i i)
  obtain ⟨hC, hS_eq, hC_eig⟩ :=
    eigenvalues₀_congruence_corr_bounds hS hv_min (fun i ↦ (hdiag i).1) hcorr
  have hθ_nn : 0 ≤ θ := (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _)).trans (hcorr 0)
  have hquad (x : EuclideanSpace ℝ (Fin k)) :
      let y := (diagonal d).toEuclideanLin x
      ⟪x, S.toEuclideanLin x⟫_ℝ = ⟪y, _root_.id ((diagonal (fun i ↦ (d i)⁻¹) * S *
        diagonal (fun i ↦ (d i)⁻¹)).toEuclideanLin y)⟫_ℝ ∧
        v_min * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ v_max * ‖x‖ ^ 2 := by
    intro y
    have hD_sym : (diagonal d)ᴴ = diagonal d := isHermitian_diagonal d
    have hcongr : ⟪x, S.toEuclideanLin x⟫_ℝ =
        ⟪y, (diagonal (fun i ↦ (d i)⁻¹) * S * diagonal (fun i ↦ (d i)⁻¹)).toEuclideanLin y⟫_ℝ := by
      have h := (diagonal d).inner_toEuclideanLin_toEuclideanLin
        (diagonal (fun i ↦ (d i)⁻¹) * S * diagonal (fun i ↦ (d i)⁻¹)) x
      rw [hD_sym, ← hS_eq] at h; exact h.symm
    have hy_norm : ‖y‖ ^ 2 = ∑ i : Fin k, S i i * ‖x i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : y i = d i * x i := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, y] using mulVec_diagonal d x.ofLp i
      rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt
        (hv_min.trans_le (hdiag i).1).le]
    have hlo : v_min * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hy_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag i).1 (sq_nonneg _)
    have hhi : ‖y‖ ^ 2 ≤ v_max * ‖x‖ ^ 2 := by
      rw [hy_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag i).2 (sq_nonneg _)
    exact ⟨hcongr, hlo, hhi⟩
  refine ⟨fun hθ1 r ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨u, hu_norm, _, _, hu_eq⟩ := exists_unit_eigenvector_mulVec hS r
    obtain ⟨hcongr, hlo, _⟩ := hquad u
    set y := (diagonal d).toEuclideanLin u
    have hC_last := (hC_eig ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).1
    have h1 : v_min * (1 - θ) ≤ (1 - θ) * ‖y‖ ^ 2 := by
      nlinarith [show v_min * 1 ≤ ‖y‖ ^ 2 by simpa [hu_norm] using hlo, sub_nonneg.mpr hθ1]
    have h2 : (1 - θ) * ‖y‖ ^ 2 ≤ hC.eigenvalues₀
        ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC_last (sq_nonneg _)
    exact h1.trans (h2.trans ((hC.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin y).trans_eq
      (hcongr.symm.trans hu_eq)))
  · obtain ⟨u, hu_norm, _, _, hu_eq⟩ := exists_unit_eigenvector_mulVec hS r
    obtain ⟨hcongr, _, hhi⟩ := hquad u
    set y := (diagonal d).toEuclideanLin u
    have hC_zero := (hC_eig ⟨0, Fintype.card_pos⟩).2
    have h1 : ⟪y, _root_.id ((diagonal (fun i ↦ (d i)⁻¹) * S *
        diagonal (fun i ↦ (d i)⁻¹)).toEuclideanLin y)⟫_ℝ ≤ (1 + θ) * ‖y‖ ^ 2 :=
      (hC.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq y).trans
        (mul_le_mul_of_nonneg_right hC_zero (sq_nonneg _))
    have h2 : (1 + θ) * ‖y‖ ^ 2 ≤ v_max * (1 + θ) := by
      nlinarith [show ‖y‖ ^ 2 ≤ v_max * 1 by simpa [hu_norm] using hhi]
    exact (hu_eq.symm.trans hcongr).le.trans (h1.trans h2)

/-- Positive definiteness criterion from off-diagonal correlation row sums `< 1`. -/
theorem posDef_of_offDiagCorr_sum_lt_one {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min θ : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i) (hθ : θ < 1)
    (hcorr : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ θ) :
    S.PosDef := by
  have hbd := (eigenvalues₀_bounds_of_offDiagCorr_sum hS hv_min
    (v_max := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ S j j))
    (fun i ↦ ⟨hdiag i, Finset.le_sup' (fun j ↦ S j j) (Finset.mem_univ i)⟩) hcorr).1 hθ.le
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  exact hS.posDef_of_eigenvalues₀_last_pos
    (lt_of_lt_of_le (mul_pos hv_min (sub_pos.mpr hθ)) hbd)

private lemma sum_pow_shift_le_div {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    ∑ d ∈ Finset.range M, ρ ^ (d + 1) ≤ ρ / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [le_div_iff₀ h1, Finset.sum_mul]
  have htel : ∑ d ∈ Finset.range M, ρ ^ (d + 1) * (1 - ρ) = ρ - ρ ^ (M + 1) := by
    simp_rw [show ∀ d, ρ ^ (d + 1) * (1 - ρ) = ρ ^ (d + 1) - ρ ^ (d + 1 + 1) by intro d; ring]
    exact (Finset.sum_range_sub' (fun d ↦ ρ ^ (d + 1)) M).trans (by simp)
  rw [htel]
  linarith [pow_nonneg hρ0 (M + 1)]

/-- Finite two-sided geometric decay bound `∑ j ≠ i, ρ ^ |i - j| ≤ 2 * ρ / (1 - ρ)`. -/
theorem sum_erase_pow_dist_le {k : ℕ} (i : Fin k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑ j ∈ Finset.univ.erase i, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) ≤ 2 * ρ / (1 - ρ) := by
  let L := (Finset.univ.erase i).filter (fun j : Fin k ↦ j.1 < i.1)
  let R := (Finset.univ.erase i).filter (fun j : Fin k ↦ i.1 < j.1)
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun j hjL hjR ↦
    lt_asymm (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjR).2
  have hunion : Finset.univ.erase i = L ∪ R := by
    ext j; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun hne ↦ by cases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with
      | inl h => exact Or.inl ⟨hne, h⟩ | inr h => exact Or.inr ⟨hne, h⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hL_le : ∑ j ∈ L, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) ≤ ρ / (1 - ρ) := by
    let φ : Fin k → ℕ := fun j ↦ i.1 - j.1 - 1
    have hcongr : ∑ j ∈ L, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) = ∑ j ∈ L, ρ ^ (φ j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji := (Finset.mem_filter.mp hj).2
        dsimp only [φ]; rw [show Int.natAbs ((i.1 : ℤ) - j.1) = i.1 - j.1 - 1 + 1 by omega]
    have hinj : Set.InjOn φ L := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      ext; dsimp only [φ] at heq; omega
    have hsub : L.image φ ⊆ Finset.range k := fun d hd ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hji := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; dsimp only [φ]; omega
    rw [hcongr, ← Finset.sum_image (f := fun d ↦ ρ ^ (d + 1)) (fun j₁ hj₁ j₂ hj₂ ↦ hinj hj₁ hj₂)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _).trans
      (sum_pow_shift_le_div hρ0 hρ1 k)
  have hR_le : ∑ j ∈ R, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) ≤ ρ / (1 - ρ) := by
    let ψ : Fin k → ℕ := fun j ↦ j.1 - i.1 - 1
    have hcongr : ∑ j ∈ R, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) = ∑ j ∈ R, ρ ^ (ψ j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hij := (Finset.mem_filter.mp hj).2
        dsimp only [ψ]; rw [show Int.natAbs ((i.1 : ℤ) - j.1) = j.1 - i.1 - 1 + 1 by omega]
    have hinj : Set.InjOn ψ R := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      ext; dsimp only [ψ] at heq; omega
    have hsub : R.image ψ ⊆ Finset.range k := fun d hd ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hij := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; dsimp only [ψ]; omega
    rw [hcongr, ← Finset.sum_image (f := fun d ↦ ρ ^ (d + 1)) (fun j₁ hj₁ j₂ hj₂ ↦ hinj hj₁ hj₂)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _).trans
      (sum_pow_shift_le_div hρ0 hρ1 k)
  rw [hunion, Finset.sum_union hdisj]
  linarith [show 2 * ρ / (1 - ρ) = ρ / (1 - ρ) + ρ / (1 - ρ) by ring]

private lemma corr_sum_le_of_decay_mul {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {v_min α ρ θ : ℝ}
    (hv_min : 0 < v_min) (hdiag : ∀ i : Fin k, v_min ≤ S i i) (hα : 0 ≤ α) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hbd : ∀ i j : Fin k, i ≠ j →
      |S i j| ≤ Real.sqrt (S i i * S j j) * (α * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)))
    (hαθ : α * (2 * ρ / (1 - ρ)) ≤ θ) (i : Fin k) :
    ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ θ := by
  have hsum : ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤
      α * ∑ j ∈ Finset.univ.erase i, ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hsq : 0 < Real.sqrt (S i i * S j j) :=
      Real.sqrt_pos.mpr (mul_pos (hv_min.trans_le (hdiag i)) (hv_min.trans_le (hdiag j)))
    exact (div_le_iff₀ hsq).mpr ((hbd i j hij).trans_eq (by ring))
  exact hsum.trans ((mul_le_mul_of_nonneg_left (sum_erase_pow_dist_le i hρ0 hρ1) hα).trans hαθ)

/-- **Gershgorin eigenvalue localization under `((1 - ρ) / 2) * ρ ^ |i - j|` decay (`0 ≤ ρ < 1`)**:
all eigenvalues lie in `[v_min * (1 - ρ), v_max * (1 + ρ)]` and `S.PosDef`. -/
theorem eigenvalues₀_bounds_of_corr_decay_half {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min v_max ρ : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i ∧ S i i ≤ v_max) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcorr : ∀ i j : Fin k, i ≠ j →
      |S i j| ≤
        Real.sqrt (S i i * S j j) * (((1 - ρ) / 2) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1))) :
    S.PosDef ∧ (∀ r : Fin (Fintype.card (Fin k)), v_min * (1 - ρ) ≤ hS.eigenvalues₀ r) ∧
      (∀ r : Fin (Fintype.card (Fin k)), hS.eigenvalues₀ r ≤ v_max * (1 + ρ)) := by
  have h1ρ : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ1).ne'
  have hsum : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ ρ :=
    corr_sum_le_of_decay_mul hv_min (fun i ↦ (hdiag i).1) (by linarith) hρ0 hρ1 hcorr
      (by rw [show (1 - ρ) / 2 * (2 * ρ / (1 - ρ)) = ρ by field_simp [h1ρ]])
  have hbd := eigenvalues₀_bounds_of_offDiagCorr_sum hS hv_min hdiag hsum
  exact ⟨posDef_of_offDiagCorr_sum_lt_one hS hv_min (fun i ↦ (hdiag i).1) hρ1 hsum,
    hbd.1 hρ1.le, hbd.2⟩

/-- **Gershgorin eigenvalue localization under `(1 - ρ) * ρ ^ |i - j|` decay (`0 ≤ ρ < 1 / 2`)**:
all eigenvalues lie in `[v_min * (1 - 2 * ρ), v_max * (1 + 2 * ρ)]` and `S.PosDef`. -/
theorem eigenvalues₀_bounds_of_corr_decay {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min v_max ρ : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i ∧ S i i ≤ v_max) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hcorr : ∀ i j : Fin k, i ≠ j →
      |S i j| ≤
        Real.sqrt (S i i * S j j) * ((1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1))) :
    S.PosDef ∧ (∀ r : Fin (Fintype.card (Fin k)), v_min * (1 - 2 * ρ) ≤ hS.eigenvalues₀ r) ∧
      (∀ r : Fin (Fintype.card (Fin k)), hS.eigenvalues₀ r ≤ v_max * (1 + 2 * ρ)) := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have hsum : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ 2 * ρ :=
    corr_sum_le_of_decay_mul hv_min (fun i ↦ (hdiag i).1) (by linarith) hρ0 (by linarith) hcorr
      (by rw [show (1 - ρ) * (2 * ρ / (1 - ρ)) = 2 * ρ by field_simp [h1ρ]])
  have hbd := eigenvalues₀_bounds_of_offDiagCorr_sum hS hv_min hdiag hsum
  exact ⟨posDef_of_offDiagCorr_sum_lt_one hS hv_min (fun i ↦ (hdiag i).1) (by linarith) hsum,
    hbd.1 (by linarith), hbd.2⟩

/-- **Gershgorin eigenvalue localization under pure `ρ ^ |i - j|` AR(1) decay (`0 ≤ ρ < 1 / 3`)**:
all eigenvalues lie in `[v_min * (1 - 2*ρ/(1-ρ)), v_max * (1 + 2*ρ/(1-ρ))]` and `S.PosDef`. -/
theorem eigenvalues₀_bounds_of_ar1_decay {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) {v_min v_max ρ : ℝ} (hv_min : 0 < v_min)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i ∧ S i i ≤ v_max) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 3)
    (hcorr : ∀ i j : Fin k, i ≠ j →
      |S i j| ≤ Real.sqrt (S i i * S j j) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)) :
    S.PosDef ∧
      (∀ r : Fin (Fintype.card (Fin k)), v_min * (1 - 2 * ρ / (1 - ρ)) ≤ hS.eigenvalues₀ r) ∧
      (∀ r : Fin (Fintype.card (Fin k)), hS.eigenvalues₀ r ≤ v_max * (1 + 2 * ρ / (1 - ρ))) := by
  have hθ : 2 * ρ / (1 - ρ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, |S i j| / Real.sqrt (S i i * S j j) ≤ 2 * ρ / (1 - ρ) :=
    corr_sum_le_of_decay_mul hv_min (fun i ↦ (hdiag i).1) zero_le_one hρ0 (by linarith)
      (fun i j hij ↦ (hcorr i j hij).trans_eq (by ring)) (by rw [one_mul])
  have hbd := eigenvalues₀_bounds_of_offDiagCorr_sum hS hv_min hdiag hsum
  exact ⟨posDef_of_offDiagCorr_sum_lt_one hS hv_min (fun i ↦ (hdiag i).1) hθ hsum,
    hbd.1 hθ.le, hbd.2⟩

end GershgorinBounds

section GershgorinAsymptotics
open scoped Matrix.Norms.L2Operator

private lemma nullMeasurableSet_l2_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {S_hat : Ω → Matrix (Fin k) (Fin k) ℝ} (hS_hat_meas : AEMeasurable S_hat P)
    (S : Matrix (Fin k) (Fin k) ℝ) (τ : ℝ) :
    NullMeasurableSet {ω | ‖S_hat ω - S‖ ≤ τ} P := by
  have hcont : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ ↦ ‖A‖) := by
    simp_rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact continuous_norm.comp Matrix.continuous_toEuclideanCLM
  exact (hcont.measurable.comp_aemeasurable
    (hS_hat_meas.sub_const S)).aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const

private lemma classicalBaselineVar_le_of_eigenvalues₀_zero {k : ℕ} [NeZero k]
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsHermitian) (a : Fin k → ℝ) {n₀ : ℕ}
    {M : ℝ} (hM : hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ M) :
    classicalBaselineVar S a n₀ ≤ M * ((a ⬝ᵥ a) / (n₀ : ℝ)) := by
  rw [classicalBaselineVar_def]
  let aE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 a
  have hsq : ‖aE‖ ^ 2 = a ⬝ᵥ a := by rw [EuclideanSpace.norm_sq_eq]; simp [aE, dotProduct, sq]
  have hin : ⟪aE, S.toEuclideanLin aE⟫_ℝ = a ⬝ᵥ S *ᵥ a := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.inner_toEuclideanCLM S aE aE
  have haa : 0 ≤ a ⬝ᵥ a := hsq ▸ sq_nonneg ‖aE‖
  have hquad : a ⬝ᵥ S *ᵥ a ≤ M * (a ⬝ᵥ a) :=
    hin.symm.le.trans ((hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq aE).trans
      (by rw [hsq]; exact mul_le_mul_of_nonneg_right hM haa))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hquad (Nat.cast_nonneg n₀)

private lemma setIntegral_multiAllocate_excessRisk_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k m : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {S_hat : Ω → Matrix (Fin k) (Fin k) ℝ} (hS_hat_herm : ∀ ω, (S_hat ω).IsHermitian)
    (hS_hat_meas : AEMeasurable S_hat P)
    {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 ≤ ∫ ω in {ω | ‖S_hat ω - S‖ ≤ γ_min / 2},
      multiAllocateExcessRisk ℐ c B a S (S_hat ω) ∂P := by
  intro γ_min
  let E := {ω | ‖S_hat ω - S‖ ≤ γ_min / 2}
  have hE_ae : ∀ᵐ ω ∂(P.restrict E), ω ∈ E :=
    ae_restrict_mem₀ (nullMeasurableSet_l2_opNorm_le hS_hat_meas S (γ_min / 2))
  refine integral_nonneg_of_ae (hE_ae.mono fun ω hω ↦ ?_)
  have hgood := multiAllocate_feasible_and_min hc_nonneg hc_pos B a
    ⟨fun I ↦ if I = I₀ then n₀ else 0, hB₀, coversSupport_single_subset hI₀ hn₀ ha⟩
    (posDef_of_opNorm_sub_le_half hS (hS_hat_herm ω) hω).2
  change 0 ≤ multiAllocateExcessRisk ℐ c B a S (S_hat ω)
  rw [multiAllocateExcessRisk_def]
  exact sub_nonneg.mpr ((optimalVariance_le_allocMinVar hS.posSemidef hgood.1
    ((exists_isAlgUnbiased_iff ℐ a (multiAllocateAlloc ℐ c B a (S_hat ω))).mp
      ⟨_, hgood.2.2.1⟩)).trans (allocMinVar_le_multiPPIRisk hS hgood.2.2.1))

private lemma tendsto_zero_of_bound_sqrt_add {f u : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ t, 0 ≤ f t) (hle : ∀ t, f t ≤ C * (Real.sqrt (u t) + u t))
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hcont : Continuous fun x : ℝ ↦ C * (Real.sqrt x + x) := by fun_prop
  have htop : Tendsto (fun t ↦ C * (Real.sqrt (u t) + u t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (hcont.tendsto 0).comp hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop h0 hle

private lemma offDiagCorr_classical_bounds {k : ℕ} [NeZero k] {S : Matrix (Fin k) (Fin k) ℝ}
    (hSh : S.IsHermitian) {v_min v_max θ C_a : ℝ} (hv_min : 0 < v_min) (hθ : θ < 1)
    (hdiag : ∀ i : Fin k, v_min ≤ S i i ∧ S i i ≤ v_max)
    (hcorr : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      |S i j| / Real.sqrt (S i i * S j j) ≤ θ)
    (a : Fin k → ℝ) (n₀ : ℕ) (ha_bd : (a ⬝ᵥ a) / (n₀ : ℝ) ≤ C_a) :
    let hS := posDef_of_offDiagCorr_sum_lt_one hSh hv_min (fun i ↦ (hdiag i).1) hθ hcorr
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    0 ≤ θ ∧ 0 ≤ v_max ∧ v_min * (1 - θ) ≤ γ_min ∧ γ_max ≤ v_max * (1 + θ) ∧
      0 ≤ classicalBaselineVar S a n₀ ∧ classicalBaselineVar S a n₀ ≤ v_max * (1 + θ) * C_a := by
  intro hS γ_min γ_max
  have hθ_nn : 0 ≤ θ := (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _)).trans (hcorr 0)
  have hv_max_nn : 0 ≤ v_max := hv_min.le.trans ((hdiag 0).1.trans (hdiag 0).2)
  have hbd := eigenvalues₀_bounds_of_offDiagCorr_sum hSh hv_min hdiag hcorr
  have hγ_lo : v_min * (1 - θ) ≤ γ_min := hbd.1 hθ.le _
  have hγ_hi : γ_max ≤ v_max * (1 + θ) := hbd.2 ⟨0, Fintype.card_pos⟩
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ := by
    rw [classicalBaselineVar_def]
    exact div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  have hcls : classicalBaselineVar S a n₀ ≤ v_max * (1 + θ) * C_a :=
    (classicalBaselineVar_le_of_eigenvalues₀_zero hS.isHermitian a hγ_hi).trans
      (mul_le_mul_of_nonneg_left ha_bd (mul_nonneg hv_max_nn (by linarith)))
  exact ⟨hθ_nn, hv_max_nn, hγ_lo, hγ_hi, hcls_nn, hcls⟩

private lemma tendsto_of_offDiagCorr_scaled_bound {k m N : ℕ → ℕ} [∀ t, NeZero (k t)]
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    (ℐ : ∀ t, Finset (Finset (Fin (k t)))) (c : ∀ t, Finset (Fin (k t)) → Fin (m t) → ℝ)
    (hc_nonneg : ∀ t, ∀ I ∈ ℐ t, ∀ ℓ : Fin (m t), 0 ≤ c t I ℓ)
    (hc_pos : ∀ t, ∀ I ∈ ℐ t, ∃ ℓ : Fin (m t), 0 < c t I ℓ)
    (B : ∀ t, Fin (m t) → ℝ) (a : ∀ t, Fin (k t) → ℝ)
    (X : ∀ t, Fin (N t) → Ω t → EuclideanSpace ℝ (Fin (k t)))
    (X₀ : ∀ t, Ω t → EuclideanSpace ℝ (Fin (k t)))
    (hd : ∀ t, ∀ j : Fin (N t), IdentDistrib (X t j) (X₀ t) (P t) (P t))
    {v_min v_max θ C_a c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hv_min : 0 < v_min) (hθ : θ < 1)
    (hdiag : ∀ t, ∀ i : Fin (k t),
      v_min ≤ TauCeti.covMatrix ((P t).map (X₀ t)) i i ∧
        TauCeti.covMatrix ((P t).map (X₀ t)) i i ≤ v_max)
    (hcorr : ∀ t, ∀ i : Fin (k t),
      ∑ j ∈ Finset.univ.erase i, |TauCeti.covMatrix ((P t).map (X₀ t)) i j| /
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) ≤ θ)
    (I₀ : ∀ t, Finset (Fin (k t))) (hI₀ : ∀ t, I₀ t ∈ ℐ t)
    (n₀ : ℕ → ℕ) (hn₀ : ∀ t, 0 < n₀ t)
    (hB₀ : ∀ t, SatisfiesBudget (ℐ t) (c t) (B t) (fun I ↦ if I = I₀ t then n₀ t else 0))
    (ha : ∀ t, ∀ i : Fin (k t), a t i ≠ 0 → i ∈ I₀ t)
    (ha_bd : ∀ t, (a t ⬝ᵥ a t) / (n₀ t : ℝ) ≤ C_a)
    (hbound : ∀ t,
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t) ≤
        c₀ / γ_min * (Real.sqrt ((k t : ℝ) / N t) + (k t : ℝ) / N t) *
          classicalBaselineVar S (a t) (n₀ t))
    (hlim : Tendsto (fun t ↦ (k t : ℝ) / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t)) atTop (𝓝 0) := by
  let C_const : ℝ := c₀ / (v_min * (1 - θ)) * (v_max * (1 + θ) * C_a)
  refine tendsto_zero_of_bound_sqrt_add (C := C_const) (fun t ↦ ?_) (fun t ↦ ?_) hlim
  · exact setIntegral_multiAllocate_excessRisk_nonneg (ℐ t) (hc_nonneg t) (hc_pos t) (B t) (a t)
      (posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)) (fun _ ↦ isHermitian_empiricalCovMatrix _)
      (aemeasurable_empiricalCovMatrix (hd t)) (hI₀ t) (hn₀ t) (hB₀ t) (ha t)
  · set S := TauCeti.covMatrix ((P t).map (X₀ t))
    set hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
      (fun i ↦ (hdiag t i).1) hθ (hcorr t)
    set γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨_, _, hγ_lo, _, hcls_nn, hcls⟩ := offDiagCorr_classical_bounds
      (TauCeti.isHermitian_covMatrix ((P t).map (X₀ t))) hv_min hθ (hdiag t) (hcorr t)
      (a t) (n₀ t) (ha_bd t)
    have hv_pos : 0 < v_min * (1 - θ) := mul_pos hv_min (sub_pos.mpr hθ)
    have hfac : c₀ / γ_min ≤ c₀ / (v_min * (1 - θ)) :=
      div_le_div_of_nonneg_left hc₀ hv_pos hγ_lo
    refine (hbound t).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hcls hcls_nn
      (by positivity)).trans_eq (by dsimp [C_const]; ring)

/-- **Asymptotic Gershgorin excess-risk theorem (`\label{cor:gersch}`, sub-Gaussian case)**:
under uniform diagonal variance bounds `[v_min, v_max]` (`0 < v_min`), off-diagonal correlation
row sums `≤ θ < 1`, sub-Gaussian proxy `Ksq`, and `k t / N t → 0`, the good-event excess risk
of `MultiAllocate` vanishes as `t → ∞`. -/
theorem tendsto_setIntegral_multiPPIRisk_sub_of_isSubgaussianVec
    {k m N : ℕ → ℕ} [∀ t, NeZero (k t)] (hN : ∀ t, 0 < N t)
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)]
    (ℐ : ∀ t, Finset (Finset (Fin (k t)))) (c : ∀ t, Finset (Fin (k t)) → Fin (m t) → ℝ)
    (hc_nonneg : ∀ t, ∀ I ∈ ℐ t, ∀ ℓ : Fin (m t), 0 ≤ c t I ℓ)
    (hc_pos : ∀ t, ∀ I ∈ ℐ t, ∃ ℓ : Fin (m t), 0 < c t I ℓ)
    (B : ∀ t, Fin (m t) → ℝ) (a : ∀ t, Fin (k t) → ℝ)
    (X : ∀ t, Fin (N t) → Ω t → EuclideanSpace ℝ (Fin (k t)))
    (X₀ : ∀ t, Ω t → EuclideanSpace ℝ (Fin (k t))) (Ksq : ℝ≥0)
    (hi : ∀ t, iIndepFun (X t) (P t))
    (hd : ∀ t, ∀ j : Fin (N t), IdentDistrib (X t j) (X₀ t) (P t) (P t))
    (hg : ∀ t, IsSubgaussianVec (fun ω ↦ X₀ t ω - ∫ ω', X₀ t ω' ∂(P t)) Ksq (P t))
    {v_min v_max θ C_a : ℝ} (hv_min : 0 < v_min) (hθ : θ < 1)
    (hdiag : ∀ t, ∀ i : Fin (k t),
      v_min ≤ TauCeti.covMatrix ((P t).map (X₀ t)) i i ∧
        TauCeti.covMatrix ((P t).map (X₀ t)) i i ≤ v_max)
    (hcorr : ∀ t, ∀ i : Fin (k t),
      ∑ j ∈ Finset.univ.erase i, |TauCeti.covMatrix ((P t).map (X₀ t)) i j| /
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) ≤ θ)
    (I₀ : ∀ t, Finset (Fin (k t))) (hI₀ : ∀ t, I₀ t ∈ ℐ t)
    (n₀ : ℕ → ℕ) (hn₀ : ∀ t, 0 < n₀ t)
    (hB₀ : ∀ t, SatisfiesBudget (ℐ t) (c t) (B t) (fun I ↦ if I = I₀ t then n₀ t else 0))
    (ha : ∀ t, ∀ i : Fin (k t), a t i ≠ 0 → i ∈ I₀ t)
    (ha_bd : ∀ t, (a t ⬝ᵥ a t) / (n₀ t : ℝ) ≤ C_a)
    (hlim : Tendsto (fun t ↦ (k t : ℝ) / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t)) atTop (𝓝 0) :=
  tendsto_of_offDiagCorr_scaled_bound ℐ c hc_nonneg hc_pos B a X X₀ hd (by positivity) hv_min hθ
    hdiag hcorr I₀ hI₀ n₀ hn₀ hB₀ ha ha_bd
    (fun t ↦ (setIntegral_multiPPIRisk_sub_le_of_isSubgaussianVec (ℐ t) (hc_nonneg t) (hc_pos t)
      (B t) (a t) (hN t) (hi t) (hd t) (hg t)
      (posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t))
      (hI₀ t) (hn₀ t) (hB₀ t) (ha t)).2)
    hlim

/-- **Asymptotic Gershgorin excess-risk theorem (`\label{cor:gersch}`, general bounded
`[0, 1]^k`)**: without coordinate independence (`proofs.tex:210`), covariance concentration
retains `Real.log (2 * k + 2)`, so if `k t * Real.log (2 * k t + 2) / N t → 0` then the
good-event excess risk vanishes (while the sub-Gaussian reading keeps `k t / N t → 0`). -/
theorem tendsto_setIntegral_multiPPIRisk_sub_of_mem_Icc_zero_one
    {k m N : ℕ → ℕ} [∀ t, NeZero (k t)] (hN : ∀ t, 0 < N t)
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)]
    (ℐ : ∀ t, Finset (Finset (Fin (k t)))) (c : ∀ t, Finset (Fin (k t)) → Fin (m t) → ℝ)
    (hc_nonneg : ∀ t, ∀ I ∈ ℐ t, ∀ ℓ : Fin (m t), 0 ≤ c t I ℓ)
    (hc_pos : ∀ t, ∀ I ∈ ℐ t, ∃ ℓ : Fin (m t), 0 < c t I ℓ)
    (B : ∀ t, Fin (m t) → ℝ) (a : ∀ t, Fin (k t) → ℝ)
    (X : ∀ t, Fin (N t) → Ω t → EuclideanSpace ℝ (Fin (k t)))
    (X₀ : ∀ t, Ω t → EuclideanSpace ℝ (Fin (k t)))
    (hi : ∀ t, iIndepFun (X t) (P t))
    (hd : ∀ t, ∀ j : Fin (N t), IdentDistrib (X t j) (X₀ t) (P t) (P t))
    (hb : ∀ t, ∀ᵐ ω ∂(P t), ∀ i : Fin (k t), (X₀ t ω).ofLp i ∈ Set.Icc (0 : ℝ) 1)
    {v_min v_max θ C_a : ℝ} (hv_min : 0 < v_min) (hθ : θ < 1)
    (hdiag : ∀ t, ∀ i : Fin (k t),
      v_min ≤ TauCeti.covMatrix ((P t).map (X₀ t)) i i ∧
        TauCeti.covMatrix ((P t).map (X₀ t)) i i ≤ v_max)
    (hcorr : ∀ t, ∀ i : Fin (k t),
      ∑ j ∈ Finset.univ.erase i, |TauCeti.covMatrix ((P t).map (X₀ t)) i j| /
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) ≤ θ)
    (I₀ : ∀ t, Finset (Fin (k t))) (hI₀ : ∀ t, I₀ t ∈ ℐ t)
    (n₀ : ℕ → ℕ) (hn₀ : ∀ t, 0 < n₀ t)
    (hB₀ : ∀ t, SatisfiesBudget (ℐ t) (c t) (B t) (fun I ↦ if I = I₀ t then n₀ t else 0))
    (ha : ∀ t, ∀ i : Fin (k t), a t i ≠ 0 → i ∈ I₀ t)
    (ha_bd : ∀ t, (a t ⬝ᵥ a t) / (n₀ t : ℝ) ≤ C_a)
    (hlim : Tendsto (fun t ↦ (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t)) atTop (𝓝 0) := by
  let M : ℝ := v_max * (1 + θ)
  let g : ℝ := v_min * (1 - θ)
  let C_const : ℝ := 120 * max (Real.sqrt M / g) (1 / g) * (M * C_a)
  refine tendsto_zero_of_bound_sqrt_add (C := C_const) (fun t ↦ ?_) (fun t ↦ ?_) hlim
  · exact setIntegral_multiAllocate_excessRisk_nonneg (ℐ t) (hc_nonneg t) (hc_pos t) (B t) (a t)
      (posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
        (fun i ↦ (hdiag t i).1) hθ (hcorr t)) (fun _ ↦ isHermitian_empiricalCovMatrix _)
      (aemeasurable_empiricalCovMatrix (hd t)) (hI₀ t) (hn₀ t) (hB₀ t) (ha t)
  · set S := TauCeti.covMatrix ((P t).map (X₀ t))
    set hS := posDef_of_offDiagCorr_sum_lt_one (TauCeti.isHermitian_covMatrix _) hv_min
      (fun i ↦ (hdiag t i).1) hθ (hcorr t)
    set γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set γ_max := hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    obtain ⟨_, _, hγ_lo, hγ_hi, hcls_nn, hcls⟩ := offDiagCorr_classical_bounds
      (TauCeti.isHermitian_covMatrix ((P t).map (X₀ t))) hv_min hθ (hdiag t) (hcorr t)
      (a t) (n₀ t) (ha_bd t)
    have hint := (setIntegral_multiPPIRisk_sub_le_of_mem_Icc_zero_one (ℐ t) (hc_nonneg t)
      (hc_pos t) (B t) (a t) (hN t) (hi t) (hd t) (hb t) hS (hI₀ t) (hn₀ t) (hB₀ t) (ha t)).2
    have hg_pos : 0 < g := mul_pos hv_min (sub_pos.mpr hθ)
    set u := (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / N t
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [(Nat.cast_nonneg (k t) : (0 : ℝ) ≤ k t)])))
      (Nat.cast_nonneg _)
    have ht1 : Real.sqrt γ_max / γ_min ≤ Real.sqrt M / g :=
      div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hγ_hi) hg_pos hγ_lo
    have ht2 : 1 / γ_min ≤ 1 / g := one_div_le_one_div_of_le hg_pos hγ_lo
    have hbr : Real.sqrt γ_max / γ_min * Real.sqrt u +
        (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / (γ_min * N t) ≤
        max (Real.sqrt M / g) (1 / g) * (Real.sqrt u + u) := by
      have heq : (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / (γ_min * N t) = 1 / γ_min * u := by
        simp only [u]; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right
        (ht1.trans (le_max_left (Real.sqrt M / g) (1 / g))) (Real.sqrt_nonneg u)
      have h2 := mul_le_mul_of_nonneg_right
        (ht2.trans (le_max_right (Real.sqrt M / g) (1 / g))) hu_nn
      linarith
    refine hint.trans ?_
    have hleft : 120 * (Real.sqrt γ_max / γ_min * Real.sqrt u +
        (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / (γ_min * N t)) ≤
        120 * max (Real.sqrt M / g) (1 / g) * (Real.sqrt u + u) := by
      nlinarith
    exact (mul_le_mul hleft hcls hcls_nn (by positivity)).trans_eq (by dsimp [C_const, u]; ring)

/-- **Corollary `\label{cor:gersch}` under literal `(1 - ρ) * ρ ^ |i - j|` correlation decay
(`0 ≤ ρ < 1 / 2`)** for sub-Gaussian covariates with `k t / N t → 0`. -/
theorem cor_gersch_subgaussian_corr_decay
    {k m N : ℕ → ℕ} [∀ t, NeZero (k t)] (hN : ∀ t, 0 < N t)
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)]
    (ℐ : ∀ t, Finset (Finset (Fin (k t)))) (c : ∀ t, Finset (Fin (k t)) → Fin (m t) → ℝ)
    (hc_nonneg : ∀ t, ∀ I ∈ ℐ t, ∀ ℓ : Fin (m t), 0 ≤ c t I ℓ)
    (hc_pos : ∀ t, ∀ I ∈ ℐ t, ∃ ℓ : Fin (m t), 0 < c t I ℓ)
    (B : ∀ t, Fin (m t) → ℝ) (a : ∀ t, Fin (k t) → ℝ)
    (X : ∀ t, Fin (N t) → Ω t → EuclideanSpace ℝ (Fin (k t)))
    (X₀ : ∀ t, Ω t → EuclideanSpace ℝ (Fin (k t))) (Ksq : ℝ≥0)
    (hi : ∀ t, iIndepFun (X t) (P t))
    (hd : ∀ t, ∀ j : Fin (N t), IdentDistrib (X t j) (X₀ t) (P t) (P t))
    (hg : ∀ t, IsSubgaussianVec (fun ω ↦ X₀ t ω - ∫ ω', X₀ t ω' ∂(P t)) Ksq (P t))
    {v_min v_max ρ C_a : ℝ} (hv_min : 0 < v_min) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hdiag : ∀ t, ∀ i : Fin (k t),
      v_min ≤ TauCeti.covMatrix ((P t).map (X₀ t)) i i ∧
        TauCeti.covMatrix ((P t).map (X₀ t)) i i ≤ v_max)
    (hcorr : ∀ t, ∀ i j : Fin (k t), i ≠ j →
      |TauCeti.covMatrix ((P t).map (X₀ t)) i j| ≤
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) *
            ((1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)))
    (I₀ : ∀ t, Finset (Fin (k t))) (hI₀ : ∀ t, I₀ t ∈ ℐ t)
    (n₀ : ℕ → ℕ) (hn₀ : ∀ t, 0 < n₀ t)
    (hB₀ : ∀ t, SatisfiesBudget (ℐ t) (c t) (B t) (fun I ↦ if I = I₀ t then n₀ t else 0))
    (ha : ∀ t, ∀ i : Fin (k t), a t i ≠ 0 → i ∈ I₀ t)
    (ha_bd : ∀ t, (a t ⬝ᵥ a t) / (n₀ t : ℝ) ≤ C_a)
    (hlim : Tendsto (fun t ↦ (k t : ℝ) / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := (eigenvalues₀_bounds_of_corr_decay (TauCeti.isHermitian_covMatrix _) hv_min
        (hdiag t) hρ0 hρ1 (hcorr t)).1
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t)) atTop (𝓝 0) := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have hsum : ∀ t, ∀ i : Fin (k t),
      ∑ j ∈ Finset.univ.erase i, |TauCeti.covMatrix ((P t).map (X₀ t)) i j| /
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) ≤ 2 * ρ :=
    fun t i ↦ corr_sum_le_of_decay_mul hv_min (fun r ↦ (hdiag t r).1) (by linarith) hρ0
      (by linarith) (hcorr t) (by rw [show (1 - ρ) * (2 * ρ / (1 - ρ)) = 2 * ρ by field_simp [h1ρ]])
      i
  simpa only using tendsto_setIntegral_multiPPIRisk_sub_of_isSubgaussianVec hN ℐ c hc_nonneg
    hc_pos B a X X₀ Ksq hi hd hg hv_min (by linarith : 2 * ρ < 1) hdiag hsum I₀ hI₀ n₀ hn₀
    hB₀ ha ha_bd hlim

/-- **Corollary `\label{cor:gersch}` under literal `(1 - ρ) * ρ ^ |i - j|` correlation decay
(`0 ≤ ρ < 1 / 2`)** for general bounded `[0, 1]^k` covariates with
`k t * Real.log (2 * k t + 2) / N t → 0`. -/
theorem cor_gersch_bounded_corr_decay
    {k m N : ℕ → ℕ} [∀ t, NeZero (k t)] (hN : ∀ t, 0 < N t)
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)}
    [∀ t, IsProbabilityMeasure (P t)]
    (ℐ : ∀ t, Finset (Finset (Fin (k t)))) (c : ∀ t, Finset (Fin (k t)) → Fin (m t) → ℝ)
    (hc_nonneg : ∀ t, ∀ I ∈ ℐ t, ∀ ℓ : Fin (m t), 0 ≤ c t I ℓ)
    (hc_pos : ∀ t, ∀ I ∈ ℐ t, ∃ ℓ : Fin (m t), 0 < c t I ℓ)
    (B : ∀ t, Fin (m t) → ℝ) (a : ∀ t, Fin (k t) → ℝ)
    (X : ∀ t, Fin (N t) → Ω t → EuclideanSpace ℝ (Fin (k t)))
    (X₀ : ∀ t, Ω t → EuclideanSpace ℝ (Fin (k t)))
    (hi : ∀ t, iIndepFun (X t) (P t))
    (hd : ∀ t, ∀ j : Fin (N t), IdentDistrib (X t j) (X₀ t) (P t) (P t))
    (hb : ∀ t, ∀ᵐ ω ∂(P t), ∀ i : Fin (k t), (X₀ t ω).ofLp i ∈ Set.Icc (0 : ℝ) 1)
    {v_min v_max ρ C_a : ℝ} (hv_min : 0 < v_min) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hdiag : ∀ t, ∀ i : Fin (k t),
      v_min ≤ TauCeti.covMatrix ((P t).map (X₀ t)) i i ∧
        TauCeti.covMatrix ((P t).map (X₀ t)) i i ≤ v_max)
    (hcorr : ∀ t, ∀ i j : Fin (k t), i ≠ j →
      |TauCeti.covMatrix ((P t).map (X₀ t)) i j| ≤
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) *
            ((1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)))
    (I₀ : ∀ t, Finset (Fin (k t))) (hI₀ : ∀ t, I₀ t ∈ ℐ t)
    (n₀ : ℕ → ℕ) (hn₀ : ∀ t, 0 < n₀ t)
    (hB₀ : ∀ t, SatisfiesBudget (ℐ t) (c t) (B t) (fun I ↦ if I = I₀ t then n₀ t else 0))
    (ha : ∀ t, ∀ i : Fin (k t), a t i ≠ 0 → i ∈ I₀ t)
    (ha_bd : ∀ t, (a t ⬝ᵥ a t) / (n₀ t : ℝ) ≤ C_a)
    (hlim : Tendsto (fun t ↦ (k t : ℝ) * Real.log (2 * (k t : ℝ) + 2) / (N t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let S := TauCeti.covMatrix ((P t).map (X₀ t))
      let hS := (eigenvalues₀_bounds_of_corr_decay (TauCeti.isHermitian_covMatrix _) hv_min
        (hdiag t) hρ0 hρ1 (hcorr t)).1
      let γ_min := hS.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin (k t)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let E := {ω | ‖empiricalCovMatrix (fun j ↦ X t j ω) - S‖ ≤ γ_min / 2}
      ∫ ω in E, multiAllocateExcessRisk (ℐ t) (c t) (B t) (a t) S
        (empiricalCovMatrix (fun j ↦ X t j ω)) ∂(P t)) atTop (𝓝 0) := by
  have h1ρ : (1 - ρ) ≠ 0 := by linarith
  have hsum : ∀ t, ∀ i : Fin (k t),
      ∑ j ∈ Finset.univ.erase i, |TauCeti.covMatrix ((P t).map (X₀ t)) i j| /
        Real.sqrt (TauCeti.covMatrix ((P t).map (X₀ t)) i i *
          TauCeti.covMatrix ((P t).map (X₀ t)) j j) ≤ 2 * ρ :=
    fun t i ↦ corr_sum_le_of_decay_mul hv_min (fun r ↦ (hdiag t r).1) (by linarith) hρ0
      (by linarith) (hcorr t) (by rw [show (1 - ρ) * (2 * ρ / (1 - ρ)) = 2 * ρ by field_simp [h1ρ]])
      i
  simpa only using tendsto_setIntegral_multiPPIRisk_sub_of_mem_Icc_zero_one hN ℐ c hc_nonneg
    hc_pos B a X X₀ hi hd hb hv_min (by linarith : 2 * ρ < 1) hdiag hsum I₀ hI₀ n₀ hn₀
    hB₀ ha ha_bd hlim

end GershgorinAsymptotics

section Erratum4c

/-- **Erratum 4(c) counterexample (`additional_theory.tex:57`)**: for `X = (B, 1 - B)` with
`B ~ Bernoulli(1/2)` and `ρ = 1 / 2`, the covariance matrix `S = !![1/4, -1/4; -1/4, 1/4]` has
diagonal entries `1 / 4 > 0` and signed correlation `-1 ≤ (1 - ρ) * ρ ^ 1`, yet `S` is singular
with `λ_min(S) = 0` and `¬ S.PosDef`, showing `|Corr(X_t, X_s)|` is essential. -/
theorem exists_gershgorin_abs_erratum_counterexample :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let X : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ WithLp.toLp 2 ![if b then (1 : ℝ) else 0, if b then 0 else (1 : ℝ)]
    let S : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.covMatrix (P.map X)
    let ρ : ℝ := 1 / 2
    0 < ρ ∧ ρ < 1 ∧ (∀ i : Fin 2, 0 < S i i) ∧
      (∀ i j : Fin 2, i ≠ j →
        S i j / Real.sqrt (S i i * S j j) ≤ (1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)) ∧
      S = !![(1 / 4 : ℝ), -(1 / 4); -(1 / 4), 1 / 4] ∧
      (TauCeti.isHermitian_covMatrix (P.map X)).eigenvalues₀ ⟨1, by decide⟩ = 0 ∧
      ¬ S.PosDef := by
  intro P X S ρ
  have hint (f : Bool → ℝ) : ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring
  have hS_eq : S = !![(1 / 4 : ℝ), -(1 / 4); -(1 / 4), 1 / 4] := by
    have hmem (r : Fin 2) : MemLp (fun b ↦ (X b).ofLp r) 2 P :=
      MemLp.of_bound (Measurable.of_discrete (f := fun b ↦ (X b).ofLp r)).aestronglyMeasurable 1
        (ae_of_all _ fun b ↦ by cases b <;> fin_cases r <;> simp [X])
    ext i j; dsimp only [S]
    rw [TauCeti.covMatrix_apply, covariance_map_fun
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable.aestronglyMeasurable
      (Measurable.of_discrete (f := X)).aemeasurable, covariance_eq_sub (hmem i) (hmem j)]
    fin_cases i <;> fin_cases j <;> simp [hint, X] <;> norm_num
  have hdiag : ∀ i : Fin 2, 0 < S i i := fun i ↦ by fin_cases i <;> simp [hS_eq]
  have hcorr : ∀ i j : Fin 2, i ≠ j →
      S i j / Real.sqrt (S i i * S j j) ≤ (1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [hS_eq, ρ]; norm_num
      · simp [hS_eq, ρ]; norm_num
      · exact (hij rfl).elim
  have hL2 : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (Measurable.of_discrete (f := X)).aemeasurable).mpr (MemLp.of_bound
        (Measurable.of_discrete (f := X)).aestronglyMeasurable (Real.sqrt 2) (ae_of_all _ fun b ↦ by
          rw [Function.comp_apply, id_eq, ← Real.sqrt_sq (norm_nonneg _),
            EuclideanSpace.real_norm_sq_eq]
          exact Real.sqrt_le_sqrt (by cases b <;> simp [X, Fin.sum_univ_two])))
  have hpsd : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map X) hL2
  have hherm := TauCeti.isHermitian_covMatrix (P.map X)
  have h0_le : 0 ≤ hherm.eigenvalues₀ ⟨1, by decide⟩ := hpsd.eigenvalues₀_nonneg ⟨1, by decide⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_norm : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have hv_quad : ⟪v, S.toEuclideanLin v⟫_ℝ = 0 := by
    have hinner : ⟪v, S.toEuclideanLin v⟫_ℝ = v ⬝ᵥ S *ᵥ v := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.inner_toEuclideanCLM S v v
    rw [hinner]; simp [v, dotProduct, mulVec, hS_eq, Fin.sum_univ_two]
  have hle_0 : hherm.eigenvalues₀ ⟨1, by decide⟩ ≤ 0 := by
    have hray := hherm.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    change hherm.eigenvalues₀ ⟨1, by decide⟩ * ‖v‖ ^ 2 ≤ _ at hray
    rw [hv_norm, hv_quad] at hray; linarith
  have hev0 : hherm.eigenvalues₀ ⟨1, by decide⟩ = 0 := le_antisymm hle_0 h0_le
  have hnot : ¬ S.PosDef := fun hpos ↦ by
    have hlt := hpos.eigenvalues_pos
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) ⟨1, by decide⟩)
    rw [hpos.isHermitian.eigenvalues_apply_equivOfCardEq] at hlt
    have hev' : hpos.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = 0 := hev0
    rw [hev'] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨by norm_num, by norm_num, hdiag, hcorr, hS_eq, hev0, hnot⟩

private lemma fin12_decay_sum_gt_12 :
    12 * 4 ^ 12 < ∑ i : Fin 12, ∑ j : Fin 12,
      if i = j then 0
      else 3 ^ Int.natAbs ((i.1 : ℤ) - j.1) * 4 ^ (11 - Int.natAbs ((i.1 : ℤ) - j.1)) := by
  decide

/-- **Erratum 5(c) two-sided counterexample (`additional_theory.tex:57`, `proofs.tex:210`)**:
for `k = 12` and `ρ = 3 / 4 ∈ (1 / 2, 1)`, there exists a centered Gaussian probability measure `P`
on `ℝ^12` whose covariance matrix `S = TauCeti.covMatrix P` has diagonal entries `S i i = 1 > 1/2`
and satisfies `|Corr(X_t, X_s)| ≤ (1 - ρ) * ρ ^ |t - s|` for all `t ≠ s`, yet `S` is singular with
`λ_min(S) = 0` and `¬ S.PosDef`, showing `ρ < 1 / 2` (or factor `(1 - ρ) / 2`) is essential. -/
theorem exists_gershgorin_rho_gt_half_erratum_counterexample :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 12))) (ρ : ℝ),
      IsProbabilityMeasure P ∧ 1 / 2 < ρ ∧ ρ < 1 ∧
      (∀ i : Fin 12, (1 / 2 : ℝ) < TauCeti.covMatrix P i i) ∧
      (∀ i j : Fin 12, i ≠ j →
        |TauCeti.covMatrix P i j /
          Real.sqrt (TauCeti.covMatrix P i i * TauCeti.covMatrix P j j)| ≤
          (1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)) ∧
      (TauCeti.isHermitian_covMatrix P).eigenvalues₀ ⟨11, by decide⟩ = 0 ∧
      ¬ (TauCeti.covMatrix P).PosDef := by
  let ρ : ℝ := 3 / 4
  let M : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun i j ↦
    if i = j then 0 else (1 - ρ) * ρ ^ Int.natAbs ((i.1 : ℤ) - j.1)
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    by_cases h : j = i
    · simp [h]
    · have h' : i ≠ j := Ne.symm h
      simp only [h, h', ↓reduceIte, show ((j.1 : ℤ) - i.1).natAbs = ((i.1 : ℤ) - j.1).natAbs by
        rw [← Int.natAbs_neg, neg_sub]]
  set μ : ℝ := hM.eigenvalues₀ ⟨0, by decide⟩
  have hμ_gt : 1 < μ := by
    let v : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hv_norm : ‖v‖ ^ 2 = 12 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
    have hsum : (12 : ℝ) < ∑ i : Fin 12, ∑ j : Fin 12, M i j := by
      have hnat : ((12 * 4 ^ 12 : ℕ) : ℝ) < ((∑ i : Fin 12, ∑ j : Fin 12, if i = j then 0
          else 3 ^ Int.natAbs ((i.1 : ℤ) - j.1) * 4 ^ (11 - Int.natAbs ((i.1 : ℤ) - j.1)) : ℕ) :
          ℝ) := by exact_mod_cast fin12_decay_sum_gt_12
      have hmul : (4 : ℝ) ^ 12 * (∑ i : Fin 12, ∑ j : Fin 12, M i j) =
          ((∑ i : Fin 12, ∑ j : Fin 12, if i = j then 0
            else 3 ^ Int.natAbs ((i.1 : ℤ) - j.1) *
              4 ^ (11 - Int.natAbs ((i.1 : ℤ) - j.1)) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [M, Matrix.of_apply]; split_ifs
        · simp
        · set d := Int.natAbs ((i.1 : ℤ) - j.1)
          have hd : d ≤ 11 := by omega
          have hpow : (4 : ℝ) ^ 12 = (4 : ℝ) ^ (d + 1) * (4 : ℝ) ^ (11 - d) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; simp only [ρ, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, div_pow, pow_succ]
          field_simp
      rw [← hmul] at hnat; push_cast at hnat; linarith
    have hquad : ⟪v, M.toEuclideanLin v⟫_ℝ = ∑ i : Fin 12, ∑ j : Fin 12, M i j := by
      have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.inner_toEuclideanCLM M v v
      rw [hinner]; simp [v, dotProduct, mulVec]
    have hray := hM.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
    change ⟪v, M.toEuclideanLin v⟫_ℝ ≤ μ * ‖v‖ ^ 2 at hray
    rw [hquad, hv_norm] at hray; linarith
  have hμ_pos : 0 < μ := by linarith
  let C : Matrix (Fin 12) (Fin 12) ℝ := 1 - μ⁻¹ • M
  have hC_herm : C.IsHermitian := by
    simpa [C] using Matrix.isHermitian_one.sub (hM.smul (star_trivial μ⁻¹))
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hC_herm, fun x ↦ ?_⟩
    let vx : EuclideanSpace ℝ (Fin 12) := WithLp.toLp 2 x
    have hray := hM.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq vx
    have hMquad : ⟪vx, M.toEuclideanLin vx⟫_ℝ = x ⬝ᵥ M *ᵥ x := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; exact Matrix.inner_toEuclideanCLM M vx vx
    have hnorm : ‖vx‖ ^ 2 = x ⬝ᵥ x := by rw [EuclideanSpace.norm_sq_eq]; simp [vx, dotProduct, sq]
    rw [hMquad, hnorm] at hray
    have hCquad : star x ⬝ᵥ C *ᵥ x = x ⬝ᵥ x - μ⁻¹ * (x ⬝ᵥ M *ᵥ x) := by
      simp [C, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, star_trivial]
    have hle := mul_le_mul_of_nonneg_left hray (inv_nonneg.mpr hμ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul] at hle
    rw [hCquad]; linarith
  let P : Measure (EuclideanSpace ℝ (Fin 12)) := multivariateGaussian 0 C
  have hcov : TauCeti.covMatrix P = C := TauCeti.Probability.covMatrix_multivariateGaussian 0 hC_psd
  have hC_diag (i : Fin 12) : C i i = 1 := by simp [C, M]
  have hev0 : (TauCeti.isHermitian_covMatrix P).eigenvalues₀ ⟨11, by decide⟩ = 0 := by
    let e0 : Fin 12 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 12)))
      ⟨0, by decide⟩
    let v₀ : EuclideanSpace ℝ (Fin 12) := hM.eigenvectorBasis e0
    have hv₀_norm : ‖v₀‖ ^ 2 = 1 := by rw [hM.eigenvectorBasis.orthonormal.1 e0, one_pow]
    have hMv₀ : M *ᵥ v₀.ofLp = μ • v₀.ofLp := by
      dsimp only [v₀]; rw [hM.mulVec_eigenvectorBasis e0, hM.eigenvalues_apply_equivOfCardEq]
    have hCv₀ : C *ᵥ v₀.ofLp = 0 := by
      simp [C, Matrix.sub_mulVec, Matrix.smul_mulVec, hMv₀, smul_smul, inv_mul_cancel₀ hμ_pos.ne']
    have hv₀_quad : ⟪v₀, (TauCeti.covMatrix P).toEuclideanLin v₀⟫_ℝ = 0 := by
      have hinner : ⟪v₀, (TauCeti.covMatrix P).toEuclideanLin v₀⟫_ℝ =
          v₀.ofLp ⬝ᵥ (TauCeti.covMatrix P) *ᵥ v₀.ofLp := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
        exact Matrix.inner_toEuclideanCLM (TauCeti.covMatrix P) v₀ v₀
      rw [hinner, hcov, hCv₀, dotProduct_zero]
    have h0_le : 0 ≤ (TauCeti.isHermitian_covMatrix P).eigenvalues₀ ⟨11, by decide⟩ :=
      (hcov ▸ hC_psd).eigenvalues₀_nonneg ⟨11, by decide⟩
    have hle_0 : (TauCeti.isHermitian_covMatrix P).eigenvalues₀ ⟨11, by decide⟩ ≤ 0 := by
      have hray :=
        (TauCeti.isHermitian_covMatrix P).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v₀
      change (TauCeti.isHermitian_covMatrix P).eigenvalues₀ ⟨11, by decide⟩ * ‖v₀‖ ^ 2 ≤ _ at hray
      rw [hv₀_norm, mul_one, hv₀_quad] at hray; exact hray
    exact le_antisymm hle_0 h0_le
  have hnot : ¬ (TauCeti.covMatrix P).PosDef := fun hpos ↦ by
    have hlt := hpos.eigenvalues_pos
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 12))) ⟨11, by decide⟩)
    rw [hpos.isHermitian.eigenvalues_apply_equivOfCardEq] at hlt
    exact lt_irrefl 0 (show (0 : ℝ) < 0 from hev0 ▸ hlt)
  refine ⟨P, ρ, inferInstance, by norm_num [ρ], by norm_num [ρ],
    fun i ↦ by rw [hcov, hC_diag]; norm_num, fun i j hij ↦ ?_, hev0, hnot⟩
  rw [hcov, hC_diag i, hC_diag j, mul_one, Real.sqrt_one, div_one]
  simp only [C, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
    zero_sub, abs_neg, abs_mul, M, Matrix.of_apply, hij, ↓reduceIte]
  have hinv_le : |μ⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hμ_pos)]; exact inv_le_one_of_one_le₀ hμ_gt.le
  have h1ρ : 0 ≤ 1 - ρ := by norm_num [ρ]
  have hρp : 0 ≤ ρ ^ Int.natAbs ((i.1 : ℤ) - j.1) := by positivity
  rw [abs_of_nonneg h1ρ, abs_of_nonneg hρp]
  exact (mul_le_mul_of_nonneg_right hinv_le (mul_nonneg h1ρ hρp)).trans_eq (one_mul _)

end Erratum4c

/-! ### 2. Ledoit-Wolf Shrinkage Excess Risk and Erratum 5 -/

section LedoitWolfBounds
open scoped Matrix.Norms.L2Operator

private lemma centered_ident_subG_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k N : ℕ} (hN : 0 < N) {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)}
    {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P) :
    let : NeZero N := ⟨hN.ne'⟩
    (∀ j : Fin N, IdentDistrib (X j) (X 0) P P) ∧
      P.map (X 0) = P.map X₀ ∧
      IsSubgaussianVec (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P) Ksq P := by
  let : NeZero N := ⟨hN.ne'⟩
  have h0 : IdentDistrib (X 0) X₀ P P := hd 0
  have hint : ∫ ω', X 0 ω' ∂P = ∫ ω', X₀ ω' ∂P := h0.integral_eq
  refine ⟨fun j ↦ (hd j).trans h0.symm, h0.map_eq, fun u ↦ ?_⟩
  rw [hint]
  exact (hg u).congr_identDistrib (h0.symm.comp (by fun_prop : Measurable fun z ↦ ⟪u, z - _⟫_ℝ))

/-- **Ledoit-Wolf finite-sample excess risk bound (`\label{thm:ledoit}`, operator-norm good
event)**: on `E = {ω | ‖S_hat_LW ω - S‖ ≤ γ_min / 2}`, the expected `MultiAllocate` excess risk
is bounded by `312 * Ksq * k / (γ_min * √N) * classicalBaselineVar S a n₀`. -/
theorem setIntegral_ledoitWolf_excessRisk_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let S_hat_LW := fun ω ↦ ledoitWolfEstimator (fun j ↦ X j ω)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖S_hat_LW ω - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω)) E P ∧
    ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω) ∂P ≤
      312 * (Ksq : ℝ) * (k : ℝ) / (γ_min * Real.sqrt N) * classicalBaselineVar S a n₀ := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hd0, hmap, hg0⟩ := centered_ident_subG_zero hN hd hg
  intro S S_hat_LW γ_min E
  have hS_eq : TauCeti.covMatrix (P.map (X 0)) = S := congrArg TauCeti.covMatrix hmap
  have hint_norm := integrable_norm_ledoitWolfEstimator_sub hi hd0 hg0
  have hmeas : AEMeasurable S_hat_LW P :=
    measurable_ledoitWolfEstimator.comp_aemeasurable (AEMeasurable.of_eval fun j ↦
      (hd j).aemeasurable_fst)
  rw [hS_eq] at hint_norm
  obtain ⟨hint_on, hint_le⟩ := setIntegral_multiAllocate_excessRisk_le ℐ hc_nonneg hc_pos B a hS
    (fun _ ↦ isHermitian_ledoitWolfEstimator _) hmeas hint_norm hI₀ hn₀ hB₀ ha
  have hop := ledoitWolf_l2_opNorm_integral_le hi hd0 hg0
  simp only [hS_eq, Fintype.card_fin] at hop
  have hγ_pos : 0 < γ_min := by
    dsimp only [γ_min]; rw [← hS.isHermitian.eigenvalues_apply_equivOfCardEq _]
    exact hS.eigenvalues_pos _
  have hγ_ne : γ_min ≠ 0 := hγ_pos.ne'
  have hcls_nn : 0 ≤ classicalBaselineVar S a n₀ := by
    rw [classicalBaselineVar_def]
    exact div_nonneg (hS.posSemidef.dotProduct_mulVec_nonneg a) (Nat.cast_nonneg _)
  refine ⟨hint_on, hint_le.trans ((mul_le_mul_of_nonneg_left hop
    (div_nonneg (mul_nonneg (by norm_num) hcls_nn) hγ_pos.le)).trans_eq ?_)⟩
  field_simp [hγ_ne]; ring

/-- **Evaluation-MSE form of `\label{thm:ledoit}`**: for any distribution `Q ∈ covDistSet S`,
the good-event integral of the evaluation MSE excess risk matches
`setIntegral_ledoitWolf_excessRisk_le`. -/
theorem mse_setIntegral_ledoitWolf_excessRisk_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀)
    {Q : Measure (EuclideanSpace ℝ (Fin k))} (hQ : Q ∈ covDistSet (TauCeti.covMatrix (P.map X₀))) :
    let S := TauCeti.covMatrix (P.map X₀)
    let S_hat_LW := fun ω ↦ ledoitWolfEstimator (fun j ↦ X j ω)
    let n_hat := fun ω ↦ multiAllocateAlloc ℐ c B a (S_hat_LW ω)
    let lam_hat := fun ω ↦ multiAllocateWeights ℐ c B a (S_hat_LW ω)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E := {ω | ‖S_hat_LW ω - S‖ ≤ γ_min / 2}
    ∫ ω in E, (∫ z, (multiPPIFun ℐ (n_hat ω) (lam_hat ω) z - targetParam a Q) ^ 2
        ∂sampleMeasure ℐ (n_hat ω) Q - optimalVariance ℐ c B S a) ∂P ≤
      312 * (Ksq : ℝ) * (k : ℝ) / (γ_min * Real.sqrt N) * classicalBaselineVar S a n₀ := by
  intro S S_hat_LW n_hat lam_hat γ_min E
  have hmeas : AEMeasurable S_hat_LW P :=
    measurable_ledoitWolfEstimator.comp_aemeasurable (AEMeasurable.of_eval fun j ↦
      (hd j).aemeasurable_fst)
  have hE_ae : ∀ᵐ ω ∂(P.restrict E), ω ∈ E :=
    ae_restrict_mem₀ (nullMeasurableSet_l2_opNorm_le hmeas S (γ_min / 2))
  have hcongr : ∫ ω in E, (∫ z, (multiPPIFun ℐ (n_hat ω) (lam_hat ω) z - targetParam a Q) ^ 2
      ∂sampleMeasure ℐ (n_hat ω) Q - optimalVariance ℐ c B S a) ∂P =
      ∫ ω in E, multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω) ∂P := by
    refine integral_congr_ae (hE_ae.mono fun ω hω ↦ ?_)
    have hgood := multiAllocate_feasible_and_min hc_nonneg hc_pos B a
      ⟨fun I ↦ if I = I₀ then n₀ else 0, hB₀, coversSupport_single_subset hI₀ hn₀ ha⟩
      (posDef_of_opNorm_sub_le_half hS (isHermitian_ledoitWolfEstimator _) hω).2
    dsimp only [n_hat, lam_hat]
    rw [integral_sub_targetParam_sq_multiPPIFun ℐ hQ hgood.2.2.1, multiAllocateExcessRisk_def]
  rw [hcongr]
  exact (setIntegral_ledoitWolf_excessRisk_le ℐ hc_nonneg hc_pos B a hN hi hd hg hS hI₀ hn₀
    hB₀ ha).2

/-- **Ledoit-Wolf non-isotropic (`0 < ledoitWolfDispersionSq S`) squared-error decomposition**:
combines `sum_sq_ledoitWolfEstimator_sub_le`, `ledoitWolf_frobSq_integral_le`, and
`sampleLedoitWolfDelta_sq_integral_le` for covariance matrices not proportional to the identity. -/
theorem ledoitWolf_frobSq_decomposition_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k N : ℕ} [NeZero k]
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (ha_pos : 0 < ledoitWolfDispersionSq (TauCeti.covMatrix (P.map X₀))) :
    let S := TauCeti.covMatrix (P.map X₀)
    let S_hat_LW := fun ω ↦ ledoitWolfEstimator (fun j ↦ X j ω)
    ∫ ω, (sampleLedoitWolfDelta (fun j ↦ X j ω)) ^ 2 ∂P ≤
      2880 * (Ksq : ℝ) ^ 2 * ((k : ℝ) / ((N : ℝ) * ledoitWolfDispersionSq S)) ∧
    ∫ ω, ∑ i : Fin k, ∑ j : Fin k, (S_hat_LW ω i j - S i j) ^ 2 ∂P ≤
      2 * (144 * (Ksq : ℝ) ^ 2 * ((k : ℝ) ^ 2 / N)) +
        2 * ((k : ℝ) * ledoitWolfDispersionSq S) * 2880 * (Ksq : ℝ) ^ 2 *
          ((k : ℝ) / ((N : ℝ) * ledoitWolfDispersionSq S)) := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hd0, hmap, hg0⟩ := centered_ident_subG_zero hN hd hg
  intro S S_hat_LW
  have hS_eq : TauCeti.covMatrix (P.map (X 0)) = S := congrArg TauCeti.covMatrix hmap
  have hdelta := sampleLedoitWolfDelta_sq_integral_le hi hd0 hg0 (by simpa [hS_eq] using ha_pos)
  have hfrob := ledoitWolf_frobSq_integral_le hi hd0 hg0
  simp only [hS_eq, Fintype.card_fin] at hdelta hfrob
  refine ⟨hdelta, hfrob.2.trans_eq ?_⟩
  have ha_ne : ledoitWolfDispersionSq S ≠ 0 := ha_pos.ne'
  field_simp [ha_ne]; ring

end LedoitWolfBounds

section LedoitWolfFrobenius
open scoped Matrix.Norms.Frobenius

/-- **Frobenius good-event excess risk and Markov complement probability (`\label{thm:ledoit}` +
`\label{thm:stab}`)**: on `E_F = {ω | ‖S_hat_LW ω - S‖_F ≤ γ_min / 2}`, the expected excess risk is
`≤ 312 * Ksq * k / (γ_min * √N) * classicalBaselineVar S a n₀`, while the bad-event probability
satisfies `P.real E_Fᶜ ≤ 24192 * Ksq^2 * k^2 / (γ_min^2 * N)`. -/
theorem ledoitWolf_frobenius_goodEvent_and_compl_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m N : ℕ} [NeZero k]
    (ℐ : Finset (Finset (Fin k))) {c : Finset (Fin k) → Fin m → ℝ}
    (hc_nonneg : ∀ I ∈ ℐ, ∀ ℓ : Fin m, 0 ≤ c I ℓ)
    (hc_pos : ∀ I ∈ ℐ, ∃ ℓ : Fin m, 0 < c I ℓ) (B : Fin m → ℝ) (a : Fin k → ℝ)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin k)} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Ksq : ℝ≥0}
    (hN : 0 < N) (hi : iIndepFun X P) (hd : ∀ j : Fin N, IdentDistrib (X j) X₀ P P)
    (hg : IsSubgaussianVec (fun ω ↦ X₀ ω - ∫ ω', X₀ ω' ∂P) Ksq P)
    (hS : (TauCeti.covMatrix (P.map X₀)).PosDef) {I₀ : Finset (Fin k)} (hI₀ : I₀ ∈ ℐ)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (hB₀ : SatisfiesBudget ℐ c B (fun I ↦ if I = I₀ then n₀ else 0))
    (ha : ∀ i : Fin k, a i ≠ 0 → i ∈ I₀) :
    let S := TauCeti.covMatrix (P.map X₀)
    let S_hat_LW := fun ω ↦ ledoitWolfEstimator (fun j ↦ X j ω)
    let γ_min := hS.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin k) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let E_F := {ω | ‖S_hat_LW ω - S‖ ≤ γ_min / 2}
    IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω)) E_F P ∧
    ∫ ω in E_F, multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω) ∂P ≤
      312 * (Ksq : ℝ) * (k : ℝ) / (γ_min * Real.sqrt N) * classicalBaselineVar S a n₀ ∧
    P.real E_Fᶜ ≤ 24192 * (Ksq : ℝ) ^ 2 * (k : ℝ) ^ 2 / (γ_min ^ 2 * N) := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hd0, hmap, hg0⟩ := centered_ident_subG_zero hN hd hg
  intro S S_hat_LW γ_min E_F
  let E_op := {ω | @Norm.norm (Matrix (Fin k) (Fin k) ℝ)
    Matrix.instL2OpNormedAddCommGroup.toNorm (S_hat_LW ω - S) ≤ γ_min / 2}
  have hsub : E_F ⊆ E_op := fun _ hω ↦ (l2_opNorm_le_frobeniusNorm _).trans hω
  have hS_eq : TauCeti.covMatrix (P.map (X 0)) = S := congrArg TauCeti.covMatrix hmap
  obtain ⟨hint_op, hle_op⟩ := setIntegral_ledoitWolf_excessRisk_le ℐ hc_nonneg hc_pos B a hN hi hd
    hg hS hI₀ hn₀ hB₀ ha
  have hmeas : AEMeasurable S_hat_LW P :=
    measurable_ledoitWolfEstimator.comp_aemeasurable (AEMeasurable.of_eval fun j ↦
      (hd j).aemeasurable_fst)
  have hEop_ae : ∀ᵐ ω ∂(P.restrict E_op), ω ∈ E_op :=
    ae_restrict_mem₀ (nullMeasurableSet_l2_opNorm_le hmeas S (γ_min / 2))
  have hnn_op : ∀ᵐ ω ∂(P.restrict E_op),
      0 ≤ multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω) := hEop_ae.mono fun ω hω ↦ by
    have hgood := multiAllocate_feasible_and_min hc_nonneg hc_pos B a
      ⟨fun I ↦ if I = I₀ then n₀ else 0, hB₀, coversSupport_single_subset hI₀ hn₀ ha⟩
      (posDef_of_opNorm_sub_le_half hS (isHermitian_ledoitWolfEstimator _) hω).2
    rw [multiAllocateExcessRisk_def]
    exact sub_nonneg.mpr ((optimalVariance_le_allocMinVar hS.posSemidef hgood.1
      ((exists_isAlgUnbiased_iff ℐ a (multiAllocateAlloc ℐ c B a (S_hat_LW ω))).mp
        ⟨_, hgood.2.2.1⟩)).trans (allocMinVar_le_multiPPIRisk hS hgood.2.2.1))
  have hint_F : IntegrableOn (fun ω ↦ multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω)) E_F P :=
    hint_op.mono_set hsub
  have hle_F : ∫ ω in E_F, multiAllocateExcessRisk ℐ c B a S (S_hat_LW ω) ∂P ≤
      312 * (Ksq : ℝ) * (k : ℝ) / (γ_min * Real.sqrt N) * classicalBaselineVar S a n₀ :=
    (setIntegral_mono_set hint_op hnn_op hsub.eventuallySubset).trans hle_op
  have hfrob := ledoitWolf_frobSq_integral_le hi hd0 hg0
  simp only [hS_eq, Fintype.card_fin] at hfrob
  have hsq_eq : ∀ ω, ‖S_hat_LW ω - S‖ ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (S_hat_LW ω i j - S i j) ^ 2 := fun ω ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    simp_rw [sq]; rfl
  let f : Ω → ℝ := fun ω ↦ ∑ i : Fin k, ∑ j : Fin k, (S_hat_LW ω i j - S i j) ^ 2
  have hγ_pos : 0 < γ_min := by
    dsimp only [γ_min]; rw [← hS.isHermitian.eigenvalues_apply_equivOfCardEq _]
    exact hS.eigenvalues_pos _
  have hsub_compl : E_Fᶜ ⊆ {ω | (γ_min / 2) ^ 2 ≤ f ω} := fun ω hω ↦ by
    simp only [E_F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    dsimp only [f]; rw [← hsq_eq ω]
    exact pow_le_pow_left₀ (by linarith) hω.le 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hfrob.1
    ((γ_min / 2) ^ 2)
  have hcompl_le : (γ_min / 2) ^ 2 * P.real E_Fᶜ ≤
      6048 * (Ksq : ℝ) ^ 2 * ((k : ℝ) ^ 2 / N) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub_compl (measure_ne_top P _))
      (sq_nonneg _)).trans (hmarkov.trans hfrob.2)
  have hγ2_pos : 0 < (γ_min / 2) ^ 2 := sq_pos_of_pos (half_pos hγ_pos)
  refine ⟨hint_F, hle_F, ((le_div_iff₀' hγ2_pos).mpr hcompl_le).trans_eq ?_⟩
  have hγ_ne : γ_min ≠ 0 := hγ_pos.ne'
  field_simp [hγ_ne]; ring

end LedoitWolfFrobenius

section
open scoped Matrix.Norms.Frobenius

private lemma normFrobSq_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    normFrobSq A = (1 / 2 : ℝ) * ((A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2) := by
  rw [normFrobSq_eq_frobenius_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_two]; ring

private lemma ledoitWolf_diag_fin2_vals (a b : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    ledoitWolfScale M = (a + b) / 2 ∧ ledoitWolfDispersionSq M = (a - b) ^ 2 / 4 := by
  intro M
  have h0 := normFrobSq_sub_smul_one_eq M 0
  have h1 := normFrobSq_sub_smul_one_eq M 1
  have hf0 : normFrobSq (M - (0 : ℝ) • 1) = (a ^ 2 + b ^ 2) / 2 := by
    rw [normFrobSq_fin2]; simp [M]; ring
  have hf1 : normFrobSq (M - (1 : ℝ) • 1) = ((a - 1) ^ 2 + (b - 1) ^ 2) / 2 := by
    rw [normFrobSq_fin2]; simp [M]; ring
  have hsq : (ledoitWolfScale M - 0) ^ 2 - (ledoitWolfScale M - 1) ^ 2 =
      2 * ledoitWolfScale M - 1 := by ring
  have hscale : ledoitWolfScale M = (a + b) / 2 := by linarith [hsq]
  have ha_eq : normFrobSq (M - ledoitWolfScale M • 1) =
      normFrobSq (M - M) + ledoitWolfDispersionSq M := by
    have h := oracleShrinkageDistSq_eq_add (P := Measure.dirac ()) (fun _ : Unit ↦ M) M
      (fun _ _ ↦ memLp_const _) (fun _ _ ↦ by simp)
    simpa [integral_const] using h
  have hzero : normFrobSq (M - M) = 0 := by rw [sub_self, normFrobSq_fin2]; simp
  have hdiff : normFrobSq (M - ledoitWolfScale M • 1) = (a - b) ^ 2 / 4 := by
    rw [hscale, normFrobSq_fin2]; simp [M]; ring
  exact ⟨hscale, by linarith⟩

end

section Erratum5
open scoped Matrix.Norms.L2Operator

/-- **Erratum 5 counterexample (`additional_theory.tex:69` vs `proofs.tex:265`)**: for
`S σ = σ^2 • diagonal ![2, 1]` (`0 < σ`), `S σ` is positive definite and not a multiple of the
identity with `γ_max = 2 * σ^2` and `a^2 = ledoitWolfDispersionSq (S σ) = σ^4 / 4`. The derived
ratio `γ_max^4 / a^2 = 64 * σ^4` vanishes as `σ → 0`, whereas the printed ratio
`γ_max / a^2 = 8 / σ^2` exceeds any bound `C` for small `σ > 0`. -/
theorem exists_ledoit_gamma_max_exponent_erratum (C : ℝ) :
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ↦ (σ ^ 2) • Matrix.diagonal ![2, 1]
    ∃ σ : ℝ, 0 < σ ∧ ∃ hS : (S σ).PosDef, 0 < ledoitWolfDispersionSq (S σ) ∧
      hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 * σ ^ 2 ∧
      ledoitWolfDispersionSq (S σ) = σ ^ 4 / 4 ∧
      (hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 4 / ledoitWolfDispersionSq (S σ) =
        64 * σ ^ 4 ∧
      64 * σ ^ 4 < 1 ∧
      C < hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ / ledoitWolfDispersionSq (S σ) := by
  intro S
  let σ : ℝ := 1 / (max 4 (Real.sqrt (max C 0 + 9)))
  have hden_pos : 0 < max 4 (Real.sqrt (max C 0 + 9)) := lt_of_lt_of_le (by norm_num)
    (le_max_left _ _)
  have hσ_pos : 0 < σ := one_div_pos.mpr hden_pos
  have hσ_le : σ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)
  have hσ_sq_lt : σ ^ 2 * (max C 0 + 9) ≤ 1 := by
    have hsqrt_le : Real.sqrt (max C 0 + 9) ≤ max 4 (Real.sqrt (max C 0 + 9)) := le_max_right _ _
    have h1 : σ * Real.sqrt (max C 0 + 9) ≤ 1 := by
      dsimp [σ]; rw [one_div, inv_mul_le_iff₀ hden_pos, mul_one]; exact hsqrt_le
    calc σ ^ 2 * (max C 0 + 9)
        = (σ * Real.sqrt (max C 0 + 9)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith [le_max_right C 0])]
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _)) h1 2
      _ = 1 := one_pow 2
  have hS_diag : S σ = Matrix.diagonal ![2 * σ ^ 2, σ ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, mul_comm]
  have hS : (S σ).PosDef := hS_diag.symm ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> [exact mul_pos two_pos (sq_pos_of_pos hσ_pos); exact sq_pos_of_pos hσ_pos]
  have haSq : ledoitWolfDispersionSq (S σ) = σ ^ 4 / 4 := by
    have hvals := (ledoitWolf_diag_fin2_vals (2 * σ ^ 2) (σ ^ 2)).2
    rw [← hS_diag] at hvals
    exact hvals.trans (by ring)
  have hγ_max : hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 * σ ^ 2 := by
    have hle : hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 2 * σ ^ 2 := by
      have hbd := Matrix.eigenvalues₀_zero_diagonal_le
        (d := ![2 * σ ^ 2, σ ^ 2]) (C := 2 * σ ^ 2)
        (fun i ↦ by fin_cases i <;> simp; linarith [sq_nonneg σ])
      have hev := hS.isHermitian.abs_eigenvalues₀_sub_le_norm
        (Matrix.isHermitian_diagonal ![2 * σ ^ 2, σ ^ 2]) ⟨0, Fintype.card_pos⟩
      rw [sub_eq_zero.mpr hS_diag, norm_zero, abs_nonpos_iff, sub_eq_zero] at hev
      rwa [hev]
    have hge : 2 * σ ^ 2 ≤ hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
      have hin := hS.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e0
      have hquad : ⟪e0, (S σ).toEuclideanLin e0⟫_ℝ = 2 * σ ^ 2 := by
        have hinner : ⟪e0, (S σ).toEuclideanLin e0⟫_ℝ = e0 ⬝ᵥ (S σ) *ᵥ e0 := by
          rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
          exact Matrix.inner_toEuclideanCLM (S σ) e0 e0
        rw [hinner]; simp [e0, hS_diag, dotProduct, mulVec]
      rw [hquad, he0_norm, mul_one] at hin; exact hin
    exact le_antisymm hle hge
  refine ⟨σ, hσ_pos, hS, by rw [haSq]; positivity, hγ_max, haSq, ?_, ?_, ?_⟩
  · rw [hγ_max, haSq]; field_simp [hσ_pos.ne']; ring
  · have h4 : σ ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hσ_pos.le hσ_le 4
    nlinarith
  · rw [hγ_max, haSq, show 2 * σ ^ 2 / (σ ^ 4 / 4) = 8 / σ ^ 2 by field_simp [hσ_pos.ne']; ring]
    rw [lt_div_iff₀ (sq_pos_of_pos hσ_pos)]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
    have hC0 : C * σ ^ 2 ≤ max C 0 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hσ2.le
    linarith [hσ2, hσ_sq_lt, show max C 0 * σ ^ 2 + 9 * σ ^ 2 = σ ^ 2 * (max C 0 + 9) by ring]

/-- **Erratum 6 counterexample (`additional_theory.tex:65–72`)**: for `N = 1` independent
scaled Rademacher observation `X_0 = (2 R_0, R_1)` with `S = diag(4, 1)` (`S.PosDef` and
`ledoitWolfDispersionSq S = 9 / 4 > 0`, so `S` is not a multiple of the identity) and sub-Gaussian
proxy `Ksq = 4`, the Ledoit–Wolf estimator `ledoitWolfEstimator` vanishes identically (`= 0`), so
`MultiAllocate(0)` admits feasible unbiased minimizers with arbitrarily large true excess risk,
refuting the unconditional expectation bound of `\label{thm:ledoit}`. -/
theorem exists_ledoit_unconditional_expectation_erratum_counterexample :
    let P₀ : Measure (Fin 1 → Fin 2 → Bool) := Measure.pi fun _ ↦ rademacherProductMeasure (Fin 2)
    let X : Fin 1 → (Fin 1 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun j ω ↦ WithLp.toLp 2
        ![if ω j 0 then (2 : ℝ) else -2, if ω j 1 then (1 : ℝ) else -1]
    let S := TauCeti.covMatrix (P₀.map (X 0))
    let ℐ : Finset (Finset (Fin 2)) := {Finset.univ, {1}}
    let c : Finset (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    let B : Fin 1 → ℝ := ![2]; let a : Fin 2 → ℝ := Pi.single 0 1
    iIndepFun X P₀ ∧ (∀ j : Fin 1, IdentDistrib (X j) (X 0) P₀ P₀) ∧
      IsSubgaussianVec (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P₀) 4 P₀ ∧
      S.PosDef ∧ 0 < ledoitWolfDispersionSq S ∧
      (∀ ω, ledoitWolfEstimator (fun j ↦ X j ω) = 0) ∧
      ∀ M : ℝ, ∃ (n_hat : (Fin 1 → Fin 2 → Bool) → Finset (Fin 2) → ℕ)
        (lam_hat : (Fin 1 → Fin 2 → Bool) → ∀ I : Finset (Fin 2), I → ℝ),
        (∀ ω, SatisfiesBudget ℐ c B (n_hat ω) ∧ IsAlgUnbiased ℐ a (n_hat ω) (lam_hat ω)) ∧
        (∀ ω n lam, SatisfiesBudget ℐ c B n → IsAlgUnbiased ℐ a n lam →
          multiPPIRisk ℐ (ledoitWolfEstimator (fun j ↦ X j ω)) (n_hat ω) (lam_hat ω) ≤
            multiPPIRisk ℐ (ledoitWolfEstimator (fun j ↦ X j ω)) n lam) ∧
        Integrable (fun ω ↦ multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) -
          optimalVariance ℐ c B S a) P₀ ∧
        M < ∫ ω, (multiPPIRisk ℐ S (n_hat ω) (lam_hat ω) - optimalVariance ℐ c B S a) ∂P₀ := by
  intro P₀ X S ℐ c B a
  let fvec : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ WithLp.toLp 2 ![if b 0 then (2 : ℝ) else -2, if b 1 then (1 : ℝ) else -1]
  have hXeq (j : Fin 1) : X j = fun ω ↦ fvec (ω j) := by ext ω i; fin_cases i <;> rfl
  have hmap : P₀.map (X 0) = (rademacherProductMeasure (Fin 2)).map fvec := by
    rw [show X 0 = fvec ∘ fun ω : Fin 1 → Fin 2 → Bool ↦ ω 0 from hXeq 0,
      ← Measure.map_map (Measurable.of_discrete (f := fvec)) (measurable_pi_apply 0),
      (measurePreserving_eval _ 0).map_eq]
  have hcoord (r : Fin 2) : (fun b ↦ (fvec b).ofLp r) =
      fun b ↦ (if r = 0 then (2 : ℝ) else 1) * (rademacherEuclideanVec (Fin 2) b).ofLp r := by
    ext b; fin_cases r
    · cases b 0 <;> simp [fvec, rademacherEuclideanVec_apply]
    · cases b 1 <;> simp [fvec, rademacherEuclideanVec_apply]
  have hrad0 (i : Fin 2) :
      ∫ b, (rademacherEuclideanVec (Fin 2) b).ofLp i ∂(rademacherProductMeasure (Fin 2)) = 0 := by
    have h0 := ((isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_inner
      (EuclideanSpace.single i 1)).integral_eq_zero
    have hinner : (fun b ↦ ⟪EuclideanSpace.single i (1 : ℝ),
        rademacherEuclideanVec (Fin 2) b⟫_ℝ) = fun b ↦ (rademacherEuclideanVec (Fin 2) b).ofLp i :=
      funext fun b ↦ by simp [EuclideanSpace.inner_single_left]
    rwa [hinner] at h0
  have hmean : ∫ ω', X 0 ω' ∂P₀ = 0 := by
    have hint_eq : ∫ ω', X 0 ω' ∂P₀ = ∫ b, fvec b ∂(rademacherProductMeasure (Fin 2)) := by
      have h1 := integral_map (μ := P₀) (Measurable.of_discrete (f := X 0)).aemeasurable
        (f := id) aestronglyMeasurable_id
      have h2 := integral_map (μ := rademacherProductMeasure (Fin 2))
        (Measurable.of_discrete (f := fvec)).aemeasurable (f := id) aestronglyMeasurable_id
      rw [hmap] at h1; simpa only [id_eq] using h1.symm.trans h2
    rw [hint_eq]; ext i
    rw [eval_integral_piLp (q := 2) (fun _ ↦ Integrable.of_finite), PiLp.zero_apply,
      hcoord i, integral_const_mul, hrad0 i, mul_zero]
  have hS_eq : S = Matrix.diagonal ![4, 1] := by
    ext i j; dsimp only [S]
    rw [hmap, TauCeti.covMatrix_apply, covariance_map_fun
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable.aestronglyMeasurable
      (Measurable.of_discrete (f := fvec)).aemeasurable,
      covariance_eq_sub (MemLp.of_discrete) (MemLp.of_discrete), hcoord i, hcoord j,
      integral_const_mul, integral_const_mul, hrad0 i, hrad0 j]
    simp only [Pi.mul_apply]
    have hmul_eq :
        (fun b ↦ ((if i = 0 then (2 : ℝ) else 1) * (rademacherEuclideanVec (Fin 2) b).ofLp i) *
          ((if j = 0 then (2 : ℝ) else 1) * (rademacherEuclideanVec (Fin 2) b).ofLp j)) =
        fun b ↦ ((if i = 0 then (2 : ℝ) else 1) * (if j = 0 then (2 : ℝ) else 1)) *
          ((rademacherEuclideanVec (Fin 2) b).ofLp i *
            (rademacherEuclideanVec (Fin 2) b).ofLp j) :=
      funext fun b ↦ by ring
    rw [hmul_eq, integral_const_mul, mul_zero, mul_zero, mul_zero, sub_zero]
    have hrad : ∫ b, (rademacherEuclideanVec (Fin 2) b).ofLp i *
        (rademacherEuclideanVec (Fin 2) b).ofLp j ∂(rademacherProductMeasure (Fin 2)) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      by_cases hij : i = j
      · subst hij
        have hsq : ∀ b : Fin 2 → Bool, (rademacherEuclideanVec (Fin 2) b).ofLp i *
            (rademacherEuclideanVec (Fin 2) b).ofLp i = 1 := fun b ↦ by
          simp only [rademacherEuclideanVec_apply]; cases b i <;> norm_num
        simp_rw [hsq]; simp
      · have hind : IndepFun (fun b : Fin 2 → Bool ↦ (rademacherEuclideanVec (Fin 2) b).ofLp i)
            (fun b ↦ (rademacherEuclideanVec (Fin 2) b).ofLp j)
            (rademacherProductMeasure (Fin 2)) :=
          (rademacherProductMeasure_def (Fin 2) ▸
            iIndepFun_pi (fun _ : Fin 2 ↦ (Measurable.of_discrete (f := fun c : Bool ↦
              if c then (1 : ℝ) else -1)).aemeasurable)).indepFun hij
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind
          Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable,
          hrad0 i, zero_mul, Matrix.one_apply_ne hij]
    rw [hrad]; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hS : S.PosDef := hS_eq.symm ▸
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have halpha : 0 < ledoitWolfDispersionSq S := by
    rw [hS_eq, (ledoitWolf_diag_fin2_vals 4 1).2]; norm_num
  have hsubG : IsSubgaussianVec (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P₀) 4 P₀ := by
    rw [hmean]; simp_rw [sub_zero]; intro u
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * u.ofLp 0, u.ofLp 1]
    have hv_eq : (fun ω ↦ ⟪u, X 0 ω⟫_ℝ) = (fun b ↦ ⟪v, rademacherEuclideanVec (Fin 2) b⟫_ℝ) ∘
        (fun ω : Fin 1 → Fin 2 → Bool ↦ ω 0) := by
      ext ω; simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, X, v]
      cases h0 : ω 0 0 <;> cases h1 : ω 0 1 <;> simp [rademacherEuclideanVec_apply, h0, h1]
    have hv_norm : ‖v‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]; nlinarith [sq_nonneg (u.ofLp 1)]
    have hrad_mgf := (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_inner v
    have hident : IdentDistrib (fun ω ↦ ⟪u, X 0 ω⟫_ℝ)
        (fun b ↦ ⟪v, rademacherEuclideanVec (Fin 2) b⟫_ℝ)
        P₀ (rademacherProductMeasure (Fin 2)) := by
      refine ⟨(Measurable.of_discrete).aemeasurable, (Measurable.of_discrete).aemeasurable, ?_⟩
      rw [hv_eq, ← Measure.map_map (g := fun b ↦ ⟪v, rademacherEuclideanVec (Fin 2) b⟫_ℝ)
          (f := fun ω : Fin 1 → Fin 2 → Bool ↦ ω 0) Measurable.of_discrete (measurable_pi_apply 0),
        (measurePreserving_eval _ (0 : Fin 1)).map_eq]
    refine (hrad_mgf.congr_identDistrib hident.symm).mono ?_
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have hLW_zero (ω : Fin 1 → Fin 2 → Bool) : ledoitWolfEstimator (fun j ↦ X j ω) = 0 := by
    have hemp : empiricalCovMatrix (fun j ↦ X j ω) = 0 := by
      ext p q; simp [empiricalCovMatrix_apply, sampleMeanVec_apply]
    have hsc : sampleLedoitWolfScale (fun j ↦ X j ω) = 0 := by
      rw [sampleLedoitWolfScale_def, hemp, ledoitWolfScale_def, Matrix.trace_zero, zero_div]
    ext p q; rw [ledoitWolfEstimator_apply, hemp, hsc]; simp
  refine ⟨by rw [funext hXeq]; exact iIndepFun_pi fun _ ↦
      (Measurable.of_discrete (f := fvec)).aemeasurable, fun j ↦ by
    fin_cases j; exact IdentDistrib.refl (Measurable.of_discrete (f := X 0)).aemeasurable,
    hsubG, hS, halpha, hLW_zero, fun M ↦ ?_⟩
  set γ : ℝ := max 1 (|M| + 3); have hne : (Finset.univ : Finset (Fin 2)) ≠ {1} := by decide
  let n_bad : Finset (Fin 2) → ℕ := fun I ↦ if I = Finset.univ ∨ I = {1} then 1 else 0
  let lam_bad : ∀ I : Finset (Fin 2), I → ℝ :=
    fun I i ↦ if I = Finset.univ then (if i.1 = 0 then 1 else γ) else -γ
  have hflt : ℐ.filter (fun I ↦ 0 < n_bad I) = {Finset.univ, {1}} := by
    ext J; simp only [ℐ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hJ, _⟩ ↦ hJ, fun hJ ↦ ⟨hJ, by rcases hJ with rfl | rfl <;> simp [n_bad]⟩⟩
  have hopt_le : optimalVariance ℐ c B S a ≤ 2 :=
    (optimalVariance_le_classicalBaselineVar hS.posSemidef (Finset.mem_insert_self _ _) (n₀ := 2)
      (by norm_num) (satisfiesBudget_iff.mpr fun ℓ ↦ by fin_cases ℓ; simp [c, B, Finset.sum_pair
        hne]) (fun i _ ↦ Finset.mem_univ i)).trans_eq (by
      rw [show a = Pi.single 0 1 from rfl, classicalBaselineVar_single_zero, hS_eq]; norm_num)
  have hbad : multiPPIRisk ℐ S n_bad lam_bad = 4 + 2 * γ ^ 2 := by
    rw [multiPPIRisk_def, hflt, Finset.sum_pair hne, ← dotProduct_coordEmbed_mulVec,
      ← dotProduct_coordEmbed_mulVec]
    simp [n_bad, lam_bad, dotProduct, mulVec, hS_eq, Fin.sum_univ_two, coordEmbed_apply_of_notMem]
    ring
  refine ⟨fun _ ↦ n_bad, fun _ ↦ lam_bad, fun _ ↦ ⟨satisfiesBudget_iff.mpr fun ℓ ↦ by
      fin_cases ℓ; simp [ℐ, c, B, n_bad, Finset.sum_pair hne]; norm_num,
    (isAlgUnbiased_def _ _ _ _).mpr (by rw [hflt, Finset.sum_pair hne]; ext i; fin_cases i <;>
      simp [lam_bad, a, coordEmbed_apply_of_notMem])⟩, fun ω n lam _ _ ↦ by
      rw [hLW_zero ω, show multiPPIRisk ℐ (0 : Matrix (Fin 2) (Fin 2) ℝ) n_bad lam_bad = 0 by
        simp [multiPPIRisk_def, principalSubmatrix_def]]
      exact multiPPIRisk_nonneg ℐ Matrix.PosSemidef.zero n lam,
    Integrable.of_finite, by
      rw [integral_const, smul_eq_mul, show P₀.real Set.univ = 1 by simp [Measure.real], one_mul,
        hbad]; nlinarith [abs_nonneg M, le_abs_self M, le_max_right 1 (|M| + 3),
        le_max_left 1 (|M| + 3)]⟩

end Erratum5

/-! ### 3. Non-Degenerate Joint Domain Witness (`k = 3, m = 2`) -/

section JointDomainWitness

/-- **Non-degenerate `k = 3, m = 2` joint domain witness**: an explicit positive-definite
non-diagonal covariance matrix `S` not proportional to the identity, multi-budget cost matrix
`c > 0`, budget `B₀ = ![10, 12]`, `ℐ = {{0}, {0, 1}, {0, 2}, Finset.univ}`, and `a = Pi.single 0 1`,
verifying joint satisfiability of all standing hypotheses and classical-baseline comparison. -/
theorem exists_nondegenerate_k3_m2_joint_witness :
    let ℐ : Finset (Finset (Fin 3)) := {{0}, {0, 1}, {0, 2}, Finset.univ}
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      !![2, 1 / 2, 1 / 4; 1 / 2, 3, 1 / 2; 1 / 4, 1 / 2, 4]
    let c : Finset (Fin 3) → Fin 2 → ℝ := fun I ℓ ↦ (I.card : ℝ) + (ℓ.1 : ℝ) + 1
    let B₀ : Fin 2 → ℝ := ![10, 12]
    let a : Fin 3 → ℝ := Pi.single 0 1
    S.PosDef ∧ 0 < ledoitWolfDispersionSq S ∧
      (∀ I ∈ ℐ, ∀ ℓ : Fin 2, 0 < c I ℓ) ∧ (∀ ℓ : Fin 2, 0 < B₀ ℓ) ∧
      classicalBaselineAlloc c B₀ {0} {0} = 4 ∧
      SatisfiesBudget ℐ c B₀ (classicalBaselineAlloc c B₀ {0}) ∧
      CoversSupport ℐ a (classicalBaselineAlloc c B₀ {0}) ∧
      SatisfiesBudget ℐ c B₀ (multiAllocateAlloc ℐ c B₀ a S) ∧
      CoversSupport ℐ a (multiAllocateAlloc ℐ c B₀ a S) ∧
      IsAlgUnbiased ℐ a (multiAllocateAlloc ℐ c B₀ a S) (multiAllocateWeights ℐ c B₀ a S) ∧
      optimalVariance ℐ c B₀ S a ≤ classicalBaselineVar S a 4 ∧
      classicalBaselineVar S a 4 = 1 / 2 := by
  intro ℐ S c B₀ a
  have hS_herm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_diag : ∀ i : Fin 3, 0 ≤ RCLike.re (S i i) := fun i ↦ by
    fin_cases i <;> simp [S]
  have hS_dd : S.IsStrictlyRowDiagDominant := fun i ↦ by
    rw [Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [S, Finset.sum_erase_eq_sub, Fin.sum_univ_three] <;> norm_num
  have hS : S.PosDef := hS_herm.posDef_of_isStrictlyRowDiagDominant hS_diag hS_dd
  have halpha : 0 < ledoitWolfDispersionSq S := ledoitWolfDispersionSq_pos_iff.mpr fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [S] at h01
  have hc_pos : ∀ I ∈ ℐ, ∀ ℓ : Fin 2, 0 < c I ℓ := fun I _ ℓ ↦ by dsimp [c]; positivity
  have hB₀_pos : ∀ ℓ : Fin 2, 0 < B₀ ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num [B₀]
  have hinf : (⨅ ℓ : Fin 2, B₀ ℓ / c {0} ℓ) = 4 := by
    refine le_antisymm ((ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1).trans_eq ?_)
      (le_ciInf fun ℓ ↦ by fin_cases ℓ <;> simp [B₀, c] <;> norm_num)
    simp [B₀, c]; norm_num
  have hcls_n0 : classicalBaselineAlloc c B₀ {0} {0} = 4 := by
    rw [classicalBaselineAlloc_self, hinf]; norm_num
  have hn0_pos : 0 < classicalBaselineAlloc c B₀ {0} {0} := by rw [hcls_n0]; norm_num
  have hI₀ : ({0} : Finset (Fin 3)) ∈ ℐ := Finset.mem_insert_self _ _
  have hcB : ∀ ℓ : Fin 2, 0 < c {0} ℓ ∧ 0 ≤ B₀ ℓ :=
    fun ℓ ↦ ⟨hc_pos {0} hI₀ ℓ, (hB₀_pos ℓ).le⟩
  have hB_cls := satisfiesBudget_classicalBaselineAlloc hI₀ hcB
  have ha_sub : ∀ i : Fin 3, a i ≠ 0 → i ∈ ({0} : Finset (Fin 3)) := fun i hi ↦ by
    fin_cases i
    · exact Finset.mem_singleton_self 0
    · simp [a] at hi
    · simp [a] at hi
  have hcov_cls := coversSupport_classicalBaselineAlloc hI₀ hn0_pos ha_sub
  have hopt := multiAllocate_feasible_and_min (fun I hI ℓ ↦ (hc_pos I hI ℓ).le)
    (fun I hI ↦ ⟨0, hc_pos I hI 0⟩) B₀ a ⟨_, hB_cls, hcov_cls⟩ hS
  have hcls_var : classicalBaselineVar S a 4 = 1 / 2 := by
    rw [show a = Pi.single 0 1 from rfl, classicalBaselineVar_single_zero]; simp [S]; norm_num
  have hopt_le := optimalVariance_le_classicalBaselineAlloc hS.posSemidef hI₀ hcB hn0_pos ha_sub
  rw [hcls_n0] at hopt_le
  exact ⟨hS, halpha, hc_pos, hB₀_pos, hcls_n0, hB_cls, hcov_cls, hopt.1, hopt.2.1, hopt.2.2.1,
    hopt_le, hcls_var⟩

end JointDomainWitness

end Papers.arxiv_2603_27414
