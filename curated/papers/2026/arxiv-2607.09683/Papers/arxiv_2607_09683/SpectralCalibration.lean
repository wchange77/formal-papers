module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2607_09683.AttentionAndMetrics
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Probability.Distributions.StudentT.Moments

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SpectralQuant Calibration, Participation Ratio, Spectral Gap, and Heavy-Tail / Subspace Failure

This module formalizes the SpectralQuant calibration analysis, participation ratio and spectral-gap
effective-dimension estimators, heavy-tailed (`Student-t(ν = 3)`) moment failure, orthogonal
subspace irreversibility, and cache-vs-output error separation from Paolo D'Alberto, Ashish
Siarasao, Elliott Delaye, and Rajeev Patwari, *"Ablation, Statistical Inference, and Validation for
KV-Cache Compression"* (`arXiv:2607.09683v1`).

## Main declarations

- **Empirical covariance (`empCov`)**: `empCov`, `isHermitian_empCov`, `posSemidef_empCov`,
  `rank_empCov_le_min`, `eigenvalues₀_empCov_nonneg`, and `empCov_eq_zero_iff`.
- **Participation ratio and effective dimension**: `participationRatio`, `participationRatioMat`,
  `effectiveDim`, `participationRatioMat_eq_participationRatio_eigenvalues`,
  `one_le_participationRatio`, `participationRatio_le_card_support`, `participationRatio_bounds`,
  `participationRatio_le_dim`, `participationRatio_eq_card_of_const`,
  `participationRatioMat_empCov_bounds`, `effectiveDim_empCov_bounds`, and
  `isotropic_effectiveDim_and_empCov_self_limit`.
- **`lowrank_steep` benchmark and hard-cap remark**: `lowrankSteepSpectrum`, `lowrankSteepCal`,
  `participationRatio_lowrankSteepSpectrum`, `min_lt_of_lt`, and
  `lowrankSteep_hardCap_preserves_underestimate`.
- **Spectral gap criterion**: `hasSpectralGap`, `spectralGapDim`, `one_le_spectralGapDim`,
  `spectralGapDim_le_cap`, `spectralGapDim_eq_signalRank_of_gap`,
  `calibration_spurious_eig_witness`, and `calibration_spurious_eig_128_witness`.
- **Heavy tails (`fattail`), subspace irreversibility, and cache-vs-output separation**:
  `fattail_mean_zero`, `fattail_variance_eq_three`, `fattail_not_integrable_cube_fourth`,
  `fattail_not_integrable_exp_mul`, `subspace_proj_pythagoras`, `subspace_proj_irreversible`,
  `subspace_orth_pythagoras`, `subspace_orth_lower_bound`, `subspace_orth_inner_zero`, and
  `exists_better_cache_worse_output`.

## Source correspondence

From `kvcache_compression_benchmark.tex` (`arXiv:2607.09683v1`):

- Section 2 (Background, lines 209–216): empirical covariance
  $C_K = K_{\mathrm{cal}}^\top K_{\mathrm{cal}} / n_{\mathrm{cal}}$ (`empCov`) and participation
  ratio $d_{\mathrm{eff}} = \mathrm{round}(\mathrm{tr}(C)^2 / \|C\|_F^2)$ (`participationRatio`,
  `participationRatioMat`, `effectiveDim`).
- Section 3.1 (Table 1, lines 282–288; Section 8, Table 4, lines 622–627): synthetic regimes
  `unit_sphere`, `fattail`, `lowrank_steep`, and `lowrank_misalign`.
- Section 7 (Results IV: Eigenvalue Sensitivity in SQ Calibration, lines 502–579): spurious
  eigenvalue sensitivity, spectral gap criterion $\lambda_{k-1} / \lambda_k > \gamma$ with
  $\gamma = 10$ (`hasSpectralGap`, `spectralGapDim`, `calibration_spurious_eig_witness`,
  `calibration_spurious_eig_128_witness`), and the `lowrank_steep` participation ratio `PR = 3`
  (`lowrankSteepSpectrum`, `participationRatio_lowrankSteepSpectrum`).
- Section 8 and Section 8.1 (lines 654–700 and 746–798): `fattail` Student-$t(\nu = 3)$
  heavy-tail non-integrability (`fattail_mean_zero`, `fattail_variance_eq_three`,
  `fattail_not_integrable_cube_fourth`, `fattail_not_integrable_exp_mul`), orthogonal subspace
  irreversibility (`subspace_proj_pythagoras`, `subspace_proj_irreversible`,
  `subspace_orth_pythagoras`), and "better cache does not imply better output"
  (`exists_better_cache_worse_output`).

## Formalization Notes

- **Section 7 (lines 569–572 of `arXiv:2607.09683v1`)**: The paper writes that passing the known
  regime rank as a hard upper cap $d_{\mathrm{eff}} \le d_{\mathrm{eff}}^{\max}$ corrects cases
  where the participation ratio underestimates the true rank (citing `lowrank_steep`, where
  $\mathrm{PR} = \mathrm{round}(45/17) = 3 < 4$). An upper cap
  $\min(\mathrm{PR}, d_{\mathrm{eff}}^{\max})$ cannot raise an underestimate above $\mathrm{PR}$:
  whenever $\mathrm{PR} < d_{\mathrm{eff}}^{\max}$,
  $\min(\mathrm{PR}, d_{\mathrm{eff}}^{\max}) = \mathrm{PR} < d_{\mathrm{eff}}^{\max}$
  (`min_lt_of_lt`, `lowrankSteep_hardCap_preserves_underestimate`). Correcting an underestimate
  to $d_{\mathrm{eff}}^{\max}$ requires a lower bound or setting
  $d_{\mathrm{eff}} = d_{\mathrm{eff}}^{\max}$ explicitly rather than an upper cap
  $\le d_{\mathrm{eff}}^{\max}$.
-/

public section

namespace Papers.arxiv_2607_09683

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Empirical Covariance Matrix -/

section EmpiricalCovariance

/-- Empirical covariance matrix `C = (1 / nCal) • (Kcalᵀ * Kcal)` computed from `nCal`
calibration token vectors in `ℝ^d`. On `nCal = 0`, totalized inversion yields `0`. -/
@[nolint defsWithUnderscore]
noncomputable def empCov {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (nCal : ℝ)⁻¹ • (Kcalᵀ * Kcal)

/-- Definitional expansion of `empCov`. -/
lemma empCov_def {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    empCov Kcal = (nCal : ℝ)⁻¹ • (Kcalᵀ * Kcal) := by rfl

@[simp, grind =]
lemma empCov_apply {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) (i j : Fin d) :
    empCov Kcal i j = (nCal : ℝ)⁻¹ * ∑ t : Fin nCal, Kcal t i * Kcal t j := by
  simp [empCov_def, Matrix.mul_apply]

@[simp, grind =]
lemma empCov_zero_rows {d : ℕ} (Kcal : Matrix (Fin 0) (Fin d) ℝ) :
    empCov Kcal = 0 := by
  simp [empCov_def]

@[simp, grind =]
lemma empCov_zero {nCal d : ℕ} :
    empCov (0 : Matrix (Fin nCal) (Fin d) ℝ) = 0 := by
  simp [empCov_def]

/-- `empCov Kcal` vanishes if and only if `nCal = 0` or `Kcal = 0`. -/
theorem empCov_eq_zero_iff {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    empCov Kcal = 0 ↔ nCal = 0 ∨ Kcal = 0 := by
  constructor
  · intro h
    by_cases hn : nCal = 0
    · exact Or.inl hn
    · right
      have hinv : (nCal : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
      have hmul : Kcalᵀ * Kcal = 0 := (smul_eq_zero.mp h).resolve_left hinv
      have htrace : (Kcalᴴ * Kcal).trace = 0 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hmul, Matrix.trace_zero]
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace
  · rintro (rfl | rfl)
    · exact empCov_zero_rows Kcal
    · exact empCov_zero

/-- `empCov Kcal` is nonzero if and only if `0 < nCal` and `Kcal ≠ 0`. -/
theorem empCov_ne_zero_iff {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    empCov Kcal ≠ 0 ↔ 0 < nCal ∧ Kcal ≠ 0 := by
  rw [ne_eq, empCov_eq_zero_iff, not_or, Nat.pos_iff_ne_zero]

/-- `empCov Kcal` is positive semidefinite for every `nCal` and `Kcal`. -/
theorem posSemidef_empCov {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    (empCov Kcal).PosSemidef := by
  have hgram : (Kcalᵀ * Kcal).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Kcal
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg nCal))

/-- `empCov Kcal` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_empCov {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    (empCov Kcal).IsHermitian :=
  (posSemidef_empCov Kcal).isHermitian

private lemma rank_smul_le_real {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    simp
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- The rank of `empCov Kcal` is bounded above by `min nCal d`. -/
theorem rank_empCov_le_min {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    (empCov Kcal).rank ≤ min nCal d := by
  rw [empCov_def]
  refine (rank_smul_le_real _ _).trans ?_
  refine le_min ?_ ?_
  · exact (Matrix.rank_mul_le_right Kcalᵀ Kcal).trans (by simpa using Kcal.rank_le_card_height)
  · exact (Matrix.rank_mul_le_right Kcalᵀ Kcal).trans (by simpa using Kcal.rank_le_card_width)

/-- Every eigenvalue `eigenvalues` of `empCov Kcal` is nonnegative. -/
theorem eigenvalues_empCov_nonneg {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ) (k : Fin d) :
    0 ≤ (isHermitian_empCov Kcal).eigenvalues k :=
  (posSemidef_empCov Kcal).eigenvalues_nonneg k

/-- Every sorted eigenvalue `eigenvalues₀` of `empCov Kcal` is nonnegative. -/
theorem eigenvalues₀_empCov_nonneg {nCal d : ℕ} (Kcal : Matrix (Fin nCal) (Fin d) ℝ)
    (k : Fin (Fintype.card (Fin d))) :
    0 ≤ (isHermitian_empCov Kcal).eigenvalues₀ k := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heq :
      (isHermitian_empCov Kcal).eigenvalues (e k) = (isHermitian_empCov Kcal).eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← heq]
  exact eigenvalues_empCov_nonneg Kcal (e k)

end EmpiricalCovariance

/-! ### 2. Participation Ratio, Effective Dimension, and Rank Bounds -/

section ParticipationRatio

/-- Participation ratio `(∑ k, lam k) ^ 2 / ∑ k, (lam k) ^ 2` of a finite spectrum `lam`.
Totalized to `0` when all `lam k = 0` (or `d = 0`). -/
@[nolint defsWithUnderscore] noncomputable def participationRatio {d : ℕ} (lam : Fin d → ℝ) : ℝ :=
  (∑ k, lam k) ^ 2 / ∑ k, (lam k) ^ 2

/-- Matrix participation ratio `(C.trace) ^ 2 / ‖C‖ ^ 2` using the Frobenius norm.
Totalized to `0` when `C = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def participationRatioMat {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  C.trace ^ 2 / ‖C‖ ^ 2

/-- Rounded effective dimension `round (participationRatioMat C)` in `ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def effectiveDim {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) : ℤ :=
  round (participationRatioMat C)

/-- Definitional expansion of `participationRatio`. -/
lemma participationRatio_def {d : ℕ} (lam : Fin d → ℝ) :
    participationRatio lam = (∑ k, lam k) ^ 2 / ∑ k, (lam k) ^ 2 := by rfl

/-- Definitional expansion of `participationRatioMat`. -/
lemma participationRatioMat_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    participationRatioMat C = C.trace ^ 2 / ‖C‖ ^ 2 := by rfl

/-- Definitional expansion of `effectiveDim`. -/
lemma effectiveDim_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    effectiveDim C = round (participationRatioMat C) := by rfl

@[simp, grind =]
lemma participationRatio_zero_dim (lam : Fin 0 → ℝ) :
    participationRatio lam = 0 := by
  simp [participationRatio_def]

@[simp, grind =]
lemma participationRatio_zero (d : ℕ) :
    participationRatio (0 : Fin d → ℝ) = 0 := by
  simp [participationRatio_def]

@[simp, grind =]
lemma participationRatioMat_zero (d : ℕ) :
    participationRatioMat (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [participationRatioMat_def]

/-- `participationRatio` is always nonnegative. -/
theorem participationRatio_nonneg {d : ℕ} (lam : Fin d → ℝ) :
    0 ≤ participationRatio lam :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `participationRatioMat` is always nonnegative. -/
theorem participationRatioMat_nonneg {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ participationRatioMat C :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `effectiveDim` is always nonnegative. -/
theorem effectiveDim_nonneg {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ effectiveDim C := by
  rw [effectiveDim_def, round_eq]
  exact Int.floor_nonneg.mpr (by linarith [participationRatioMat_nonneg C])

/-- An upper bound `participationRatioMat C ≤ (r : ℝ)` implies `effectiveDim C ≤ r`. -/
theorem effectiveDim_le_of_le {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hr : participationRatioMat C ≤ (r : ℝ)) :
    effectiveDim C ≤ (r : ℤ) := by
  rw [effectiveDim_def, round_eq]
  exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))

/-- A lower bound `1 ≤ participationRatioMat C` implies `1 ≤ effectiveDim C`. -/
theorem one_le_effectiveDim_of_one_le {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (h1 : 1 ≤ participationRatioMat C) :
    1 ≤ effectiveDim C := by
  rw [effectiveDim_def, round_eq]
  exact Int.le_floor.mpr (by push_cast; linarith)

/-- Nonzero scalar invariance of `participationRatio`. -/
theorem participationRatio_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (lam : Fin d → ℝ) :
    participationRatio (fun k ↦ c * lam k) = participationRatio lam := by
  rw [participationRatio_def, participationRatio_def]
  have h1 : (∑ k, c * lam k) ^ 2 = c ^ 2 * (∑ k, lam k) ^ 2 := by
    rw [← Finset.mul_sum, mul_pow]
  have h2 : ∑ k, (c * lam k) ^ 2 = c ^ 2 * ∑ k, (lam k) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The trace of a real Hermitian matrix equals the sum of its sorted eigenvalues
`eigenvalues₀`. -/
theorem trace_eq_sum_eigenvalues₀ {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian) :
    C.trace = ∑ k, hC.eigenvalues₀ k := by
  rw [hC.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- The squared Frobenius norm of a real Hermitian matrix equals the sum of the squares of its
sorted eigenvalues `eigenvalues₀`. -/
theorem norm_sq_eq_sum_sq_eigenvalues₀ {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHermitian) :
    ‖C‖ ^ 2 = ∑ k, (hC.eigenvalues₀ k) ^ 2 := by
  have hnorm : ‖C‖ ^ 2 = (Cᴴ * C).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rw [hnorm, hC.eq]
  conv_lhs => rw [hC.spectral_theorem]
  rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, sq, e]

/-- For every real Hermitian matrix `C`, the matrix participation ratio equals the eigenvalue
participation ratio of `hC.eigenvalues₀`. -/
theorem participationRatioMat_eq_participationRatio_eigenvalues {d : ℕ}
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsHermitian) :
    participationRatioMat C = participationRatio hC.eigenvalues₀ := by
  rw [participationRatioMat_def, participationRatio_def,
    trace_eq_sum_eigenvalues₀ hC, norm_sq_eq_sum_sq_eigenvalues₀ hC]

/-- Lower bound `1 ≤ participationRatio lam` for any nonnegative spectrum with at least one
strictly positive eigenvalue. -/
theorem one_le_participationRatio {d : ℕ} {lam : Fin d → ℝ}
    (hnonneg : ∀ k, 0 ≤ lam k) (hpos : ∃ k, 0 < lam k) :
    1 ≤ participationRatio lam := by
  rcases hpos with ⟨k₀, hk₀⟩
  have hden_pos : 0 < ∑ k, (lam k) ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg (lam k))
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos hk₀⟩
  rw [participationRatio_def, one_le_div hden_pos]
  calc
    ∑ k, (lam k) ^ 2 = ∑ k, lam k * lam k := by simp_rw [sq]
    _ ≤ ∑ k, lam k * ∑ j, lam j :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ k)) (hnonneg k)
    _ = (∑ k, lam k) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Upper bound `participationRatio lam ≤ card {k | lam k ≠ 0}` via Cauchy–Schwarz on the nonzero
support. -/
theorem participationRatio_le_card_support {d : ℕ} (lam : Fin d → ℝ) :
    participationRatio lam ≤ ((Finset.univ.filter fun k ↦ lam k ≠ 0).card : ℝ) := by
  let S : Finset (Fin d) := Finset.univ.filter fun k ↦ lam k ≠ 0
  by_cases hden : ∑ k, (lam k) ^ 2 = 0
  · rw [participationRatio_def, hden, div_zero]
    exact Nat.cast_nonneg _
  · have hden_pos : 0 < ∑ k, (lam k) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hden)
    have hsum1 : ∑ k, lam k = ∑ k ∈ S, lam k := by
      rw [← Finset.sum_filter_ne_zero]
    have hsum2 : ∑ k, (lam k) ^ 2 = ∑ k ∈ S, (lam k) ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
      have h0 : lam k = 0 := by
        simpa [S] using hk
      simp [h0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) lam
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [← hsum1, ← hsum2] at hcs
    rw [participationRatio_def, div_le_iff₀ hden_pos]
    exact hcs

/-- Two-sided participation-ratio bounds for nonnegative spectra with at least one positive
eigenvalue. -/
theorem participationRatio_bounds {d : ℕ} {lam : Fin d → ℝ}
    (hnonneg : ∀ k, 0 ≤ lam k) (hpos : ∃ k, 0 < lam k) :
    1 ≤ participationRatio lam ∧
      participationRatio lam ≤ ((Finset.univ.filter fun k ↦ lam k ≠ 0).card : ℝ) :=
  ⟨one_le_participationRatio hnonneg hpos, participationRatio_le_card_support lam⟩

/-- Upper bound `participationRatio lam ≤ d` for any spectrum `lam : Fin d → ℝ`. -/
theorem participationRatio_le_dim {d : ℕ} (lam : Fin d → ℝ) :
    participationRatio lam ≤ (d : ℝ) := by
  refine (participationRatio_le_card_support lam).trans ?_
  have hcard : (Finset.univ.filter fun k : Fin d ↦ lam k ≠ 0).card ≤ d := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin d)) fun k ↦ lam k ≠ 0
  exact_mod_cast hcard

/-- Constant nonzero spectra achieve the full ambient dimension `participationRatio = d`. -/
theorem participationRatio_eq_card_of_const {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : c ≠ 0) :
    participationRatio (fun _ : Fin d ↦ c) = d := by
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [participationRatio_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hd0, hc2]

/-- Participation ratio bounds `1 ≤ participationRatioMat C ≤ C.rank` for any nonzero positive
semidefinite real matrix `C`. -/
theorem participationRatioMat_bounds_of_posSemidef {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hpsd : C.PosSemidef) (hne : C ≠ 0) :
    1 ≤ participationRatioMat C ∧ participationRatioMat C ≤ (C.rank : ℝ) := by
  let hC := hpsd.isHermitian
  rw [participationRatioMat_eq_participationRatio_eigenvalues hC]
  have hnonneg₀ : ∀ k, 0 ≤ hC.eigenvalues₀ k := by
    intro k
    let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
    have heq : hC.eigenvalues (e k) = hC.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [← heq]
    exact hpsd.eigenvalues_nonneg (e k)
  have heig_ne : hC.eigenvalues ≠ 0 := by
    rwa [ne_eq, hC.eigenvalues_eq_zero_iff]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heig_ne
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k₀ : Fin (Fintype.card (Fin d)) := e.symm i
  have hk₀_ne : hC.eigenvalues₀ k₀ ≠ 0 := by
    simpa [Matrix.IsHermitian.eigenvalues, e, k₀] using hi
  have hk₀_pos : 0 < hC.eigenvalues₀ k₀ :=
    lt_of_le_of_ne (hnonneg₀ k₀) (Ne.symm hk₀_ne)
  refine ⟨one_le_participationRatio hnonneg₀ ⟨k₀, hk₀_pos⟩, ?_⟩
  refine (participationRatio_le_card_support hC.eigenvalues₀).trans ?_
  have hcard :
      (Finset.univ.filter fun k ↦ hC.eigenvalues₀ k ≠ 0).card = C.rank := by
    rw [hC.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change hC.eigenvalues₀ (e.symm (e k)) ≠ 0
      rw [e.symm_apply_apply]
      exact hk.2
    · rw [Finset.mem_filter] at hj
      refine ⟨e.symm j, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact hj.2
  rw [hcard]

/-- Rank and unit lower/upper bounds for `participationRatioMat (empCov Kcal)` when
`empCov Kcal ≠ 0`. -/
theorem participationRatioMat_empCov_bounds {nCal d : ℕ} {Kcal : Matrix (Fin nCal) (Fin d) ℝ}
    (hK : empCov Kcal ≠ 0) :
    1 ≤ participationRatioMat (empCov Kcal) ∧
      participationRatioMat (empCov Kcal) ≤ (min nCal d : ℝ) := by
  have hbounds := participationRatioMat_bounds_of_posSemidef (posSemidef_empCov Kcal) hK
  refine ⟨hbounds.1, hbounds.2.trans ?_⟩
  exact_mod_cast rank_empCov_le_min Kcal

/-- Rank and unit lower/upper bounds for `participationRatioMat (empCov Kcal)` whenever `0 < nCal`
and `Kcal ≠ 0`. -/
theorem participationRatioMat_empCov_bounds_of_ne_zero {nCal d : ℕ}
    {Kcal : Matrix (Fin nCal) (Fin d) ℝ} (hn : 0 < nCal) (hK : Kcal ≠ 0) :
    1 ≤ participationRatioMat (empCov Kcal) ∧
      participationRatioMat (empCov Kcal) ≤ (min nCal d : ℝ) :=
  participationRatioMat_empCov_bounds ((empCov_ne_zero_iff Kcal).mpr ⟨hn, hK⟩)

/-- Effective-dimension bounds `1 ≤ effectiveDim (empCov Kcal) ≤ min nCal d` whenever `0 < nCal`
and `Kcal ≠ 0`. -/
theorem effectiveDim_empCov_bounds {nCal d : ℕ} {Kcal : Matrix (Fin nCal) (Fin d) ℝ}
    (hn : 0 < nCal) (hK : Kcal ≠ 0) :
    1 ≤ effectiveDim (empCov Kcal) ∧ effectiveDim (empCov Kcal) ≤ (min nCal d : ℤ) := by
  have hbounds := participationRatioMat_empCov_bounds_of_ne_zero hn hK
  have hle : effectiveDim (empCov Kcal) ≤ ((min nCal d : ℕ) : ℤ) :=
    effectiveDim_le_of_le (by exact_mod_cast hbounds.2)
  rw [Nat.cast_min] at hle
  exact ⟨one_le_effectiveDim_of_one_le hbounds.1, hle⟩

/-- Isotropic analytical spectra achieve `round (participationRatio (fun _ : Fin d ↦ c)) = d`,
while finite empirical covariance on `nCal` calibration samples self-limits to
`effectiveDim (empCov Kcal) ≤ nCal`. -/
theorem isotropic_effectiveDim_and_empCov_self_limit {nCal d : ℕ} (hd : 0 < d) {c : ℝ}
    (hc : c ≠ 0) (hn : 0 < nCal) (Kcal : Matrix (Fin nCal) (Fin d) ℝ) :
    round (participationRatio (fun _ : Fin d ↦ c)) = d ∧
      effectiveDim (empCov Kcal) ≤ (nCal : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [participationRatio_eq_card_of_const hd hc, round_natCast]
  · by_cases hK : Kcal = 0
    · subst hK
      simp [effectiveDim_def]
    · exact (effectiveDim_empCov_bounds hn hK).2.trans (min_le_left _ _)

end ParticipationRatio

/-! ### 3. `lowrank_steep` Participation Ratio and Hard-Cap Underestimation Remark -/

section LowrankSteep

/-- Exponentially decaying rank-4 eigenvalue spectrum `![1, 1 / 2, 1 / 4, 1 / 8]` from the
`lowrank_steep` regime (ratio `8`, base `2`). -/
@[nolint defsWithUnderscore] noncomputable def lowrankSteepSpectrum : Fin 4 → ℝ :=
  ![1, 1 / 2, 1 / 4, 1 / 8]

/-- Definitional expansion of `lowrankSteepSpectrum`. -/
lemma lowrankSteepSpectrum_def : lowrankSteepSpectrum = ![1, 1 / 2, 1 / 4, 1 / 8] := by rfl

/-- All four eigenvalues of `lowrankSteepSpectrum` are strictly positive. -/
theorem lowrankSteepSpectrum_pos (k : Fin 4) : 0 < lowrankSteepSpectrum k := by
  fin_cases k <;> norm_num [lowrankSteepSpectrum]

/-- `lowrankSteepSpectrum` is antitone. -/
theorem lowrankSteepSpectrum_antitone : Antitone lowrankSteepSpectrum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [lowrankSteepSpectrum]

/-- Exact participation ratio `45 / 17` and rounded value `3 < 4` for `lowrankSteepSpectrum`. -/
theorem participationRatio_lowrankSteepSpectrum :
    participationRatio lowrankSteepSpectrum = 45 / 17 ∧
      round (participationRatio lowrankSteepSpectrum) = 3 := by
  have hpr : participationRatio lowrankSteepSpectrum = 45 / 17 := by
    rw [participationRatio_def, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [lowrankSteepSpectrum]
  refine ⟨hpr, ?_⟩
  rw [hpr, round_eq_iff]
  norm_num

/-- Explicit `4 × 4` calibration matrix realizing `empCov lowrankSteepCal = diagonal
lowrankSteepSpectrum`. -/
@[nolint defsWithUnderscore] noncomputable def lowrankSteepCal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![2, √2, 1, 1 / √2]

/-- The empirical covariance of `lowrankSteepCal` equals `Matrix.diagonal lowrankSteepSpectrum`,
has rank `4`, matrix participation ratio `45 / 17`, and rounded effective dimension `3`. -/
theorem empCov_lowrankSteepCal :
    empCov lowrankSteepCal = Matrix.diagonal lowrankSteepSpectrum ∧
      (empCov lowrankSteepCal).rank = 4 ∧
      participationRatioMat (empCov lowrankSteepCal) = 45 / 17 ∧
      effectiveDim (empCov lowrankSteepCal) = 3 := by
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sq : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, hsq]
    norm_num
  have hcov : empCov lowrankSteepCal = Matrix.diagonal lowrankSteepSpectrum := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [empCov_apply, lowrankSteepCal, lowrankSteepSpectrum, Fin.sum_univ_four,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hinv_sq] <;>
      norm_num
  have hrank : (empCov lowrankSteepCal).rank = 4 := by
    rw [hcov, Matrix.rank_diagonal]
    have hne : ∀ i : Fin 4, lowrankSteepSpectrum i ≠ 0 :=
      fun i ↦ (lowrankSteepSpectrum_pos i).ne'
    simp [hne]
  have hpr : participationRatioMat (empCov lowrankSteepCal) = 45 / 17 := by
    rw [hcov, participationRatioMat_def, Matrix.trace_diagonal,
      Matrix.frobenius_norm_diagonal, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [lowrankSteepSpectrum]
  have heff : effectiveDim (empCov lowrankSteepCal) = 3 := by
    rw [effectiveDim_def, hpr, round_eq_iff]
    norm_num
  exact ⟨hcov, hrank, hpr, heff⟩

/-- An upper cap `min pr dMax` preserves strict underestimation: if `pr < dMax`, then
`min pr dMax = pr < dMax`. -/
theorem min_lt_of_lt {pr dMax : ℕ} (h : pr < dMax) :
    min pr dMax = pr ∧ min pr dMax < dMax :=
  ⟨min_eq_left h.le, lt_of_le_of_lt (min_le_left pr dMax) h⟩

/-- Applying the upper cap `dEff ≤ 4` to `lowrankSteepCal` leaves the effective dimension at `3`,
preserving `3 < 4`. -/
theorem lowrankSteep_hardCap_preserves_underestimate :
    min (effectiveDim (empCov lowrankSteepCal)).toNat 4 = 3 ∧
      min (effectiveDim (empCov lowrankSteepCal)).toNat 4 < 4 := by
  have heff : (effectiveDim (empCov lowrankSteepCal)).toNat = 3 := by
    rw [empCov_lowrankSteepCal.2.2.2]
    decide
  rw [heff]
  exact min_lt_of_lt (by norm_num)

end LowrankSteep

/-! ### 4. Spectral Gap Criterion -/

section SpectralGap

/-- Spectral-gap predicate at index `k` (`1 ≤ k < d`): the consecutive ratio test
`γ * lam k < lam (k - 1)`, which avoids division by zero and agrees with `lam (k - 1) / lam k > γ`
whenever `0 < lam k`. -/
@[nolint defsWithUnderscore] def hasSpectralGap {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (k : ℕ) : Prop :=
  ∃ (_ : 1 ≤ k) (hk : k < d), γ * lam ⟨k, hk⟩ < lam ⟨k - 1, by omega⟩

/-- Definitional expansion of `hasSpectralGap`. -/
lemma hasSpectralGap_def {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (k : ℕ) :
    hasSpectralGap lam γ k =
      (∃ (_ : 1 ≤ k) (hk : k < d), γ * lam ⟨k, hk⟩ < lam ⟨k - 1, by omega⟩) := by rfl

/-- Characterization of `hasSpectralGap` when `1 ≤ k` and `k < d`. -/
lemma hasSpectralGap_iff {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < d) :
    hasSpectralGap lam γ k ↔ γ * lam ⟨k, hk₂⟩ < lam ⟨k - 1, by omega⟩ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hk₁, hk₂, h⟩⟩

/-- When `0 < lam ⟨k, hk₂⟩`, `hasSpectralGap` is equivalent to the ratio `lam (k - 1) / lam k > γ`.
-/
theorem hasSpectralGap_iff_div_gt {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < d) (hpos : 0 < lam ⟨k, hk₂⟩) :
    hasSpectralGap lam γ k ↔ γ < lam ⟨k - 1, by omega⟩ / lam ⟨k, hk₂⟩ := by
  rw [hasSpectralGap_iff lam γ hk₁ hk₂, lt_div_iff₀ hpos]

/-- Spectral-gap effective dimension: the largest `m ≤ min d cap` such that no spectral gap
occurs before `m`, i.e., `lam ⟨k - 1, _⟩ ≤ γ * lam ⟨k, _⟩` for all `1 ≤ k < m`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralGapDim {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (cap : ℕ) : ℕ :=
  sSup {m : ℕ | m ≤ min d cap ∧
    ∀ (k : ℕ) (hk : k < d), 1 ≤ k → k < m → lam ⟨k - 1, by omega⟩ ≤ γ * lam ⟨k, hk⟩}

/-- Definitional expansion of `spectralGapDim`. -/
lemma spectralGapDim_def {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (cap : ℕ) :
    spectralGapDim lam γ cap =
      sSup {m : ℕ | m ≤ min d cap ∧
        ∀ (k : ℕ) (hk : k < d), 1 ≤ k → k < m → lam ⟨k - 1, by omega⟩ ≤ γ * lam ⟨k, hk⟩} := by rfl

/-- `spectralGapDim` never exceeds `min d cap`. -/
theorem spectralGapDim_le_cap {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (cap : ℕ) :
    spectralGapDim lam γ cap ≤ min d cap := by
  refine csSup_le ⟨0, Nat.zero_le _, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩ ?_
  intro m hm
  exact hm.1

/-- `spectralGapDim` never exceeds the ambient dimension `d`. -/
theorem spectralGapDim_le_dim {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (cap : ℕ) :
    spectralGapDim lam γ cap ≤ d :=
  (spectralGapDim_le_cap lam γ cap).trans (min_le_left d cap)

/-- When `0 < d` and `0 < cap`, `spectralGapDim` retains at least `1` dimension. -/
theorem one_le_spectralGapDim {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) {cap : ℕ}
    (hd : 0 < d) (hcap : 0 < cap) :
    1 ≤ spectralGapDim lam γ cap := by
  refine le_csSup ⟨min d cap, fun _ hm ↦ hm.1⟩ ?_
  exact ⟨Nat.le_min.mpr ⟨hd, hcap⟩, fun k _ hk1 hk2 ↦ absurd (hk1.trans_lt hk2) (lt_irrefl 1)⟩

/-- Every index `1 ≤ k < spectralGapDim lam γ cap` satisfies `lam ⟨k - 1, _⟩ ≤ γ * lam ⟨k, _⟩`
(and hence has no spectral gap). -/
theorem not_hasSpectralGap_of_lt_spectralGapDim {d : ℕ} (lam : Fin d → ℝ) (γ : ℝ) (cap : ℕ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k < spectralGapDim lam γ cap) :
    ¬ hasSpectralGap lam γ k := by
  let S : Set ℕ := {m : ℕ | m ≤ min d cap ∧
    ∀ (j : ℕ) (hj : j < d), 1 ≤ j → j < m → lam ⟨j - 1, by omega⟩ ≤ γ * lam ⟨j, hj⟩}
  have hne : S.Nonempty := ⟨0, Nat.zero_le _, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hbdd : BddAbove S := ⟨min d cap, fun _ hm ↦ hm.1⟩
  have hmem : spectralGapDim lam γ cap ∈ S := Nat.sSup_mem hne hbdd
  rintro ⟨_, hkd, hgap⟩
  exact absurd hgap (not_lt.mpr (hmem.2 k hkd hk₁ hkm))

/-- If there is no spectral gap before `r` (`1 ≤ r < d`, `r ≤ cap`) and a strict spectral gap occurs
at `r`, then `spectralGapDim lam γ cap = r`. -/
theorem spectralGapDim_eq_signalRank_of_gap {d : ℕ} {lam : Fin d → ℝ} {γ : ℝ} {cap r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r < d) (hrcap : r ≤ cap)
    (hnogap : ∀ (k : ℕ) (hk : k < r - 1),
      lam ⟨k, by omega⟩ ≤ γ * lam ⟨k + 1, by omega⟩)
    (hgap : γ * lam ⟨r, hrd⟩ < lam ⟨r - 1, by omega⟩) :
    spectralGapDim lam γ cap = r := by
  have hbdd : BddAbove {m : ℕ | m ≤ min d cap ∧
      ∀ (k : ℕ) (hk : k < d), 1 ≤ k → k < m → lam ⟨k - 1, by omega⟩ ≤ γ * lam ⟨k, hk⟩} :=
    ⟨min d cap, fun _ hm ↦ hm.1⟩
  have hge : r ≤ spectralGapDim lam γ cap := by
    refine le_csSup hbdd ⟨Nat.le_min.mpr ⟨hrd.le, hrcap⟩, fun k hk hk1 hkr ↦ ?_⟩
    have hk_sub : k - 1 < r - 1 := by omega
    have hle := hnogap (k - 1) hk_sub
    have hidx : (⟨k - 1 + 1, by omega⟩ : Fin d) = ⟨k, hk⟩ := by
      simp [Fin.ext_iff]
      omega
    simpa [hidx] using hle
  have hle : spectralGapDim lam γ cap ≤ r := by
    by_contra hgt
    have hlt : r < spectralGapDim lam γ cap := Nat.lt_of_not_ge hgt
    exact not_hasSpectralGap_of_lt_spectralGapDim lam γ cap hr1 hlt ⟨hr1, hrd, hgap⟩
  exact le_antisymm hle hge

/-- On `lowrankSteepSpectrum`, consecutive eigenvalue ratios equal `2 ≤ 10`, so `spectralGapDim`
retains all `4` dimensions. -/
theorem spectralGapDim_lowrankSteep :
    spectralGapDim lowrankSteepSpectrum 10 4 = 4 := by
  have hbdd : BddAbove {m : ℕ | m ≤ min 4 4 ∧
      ∀ (k : ℕ) (hk : k < 4), 1 ≤ k → k < m →
        lowrankSteepSpectrum ⟨k - 1, by omega⟩ ≤ 10 * lowrankSteepSpectrum ⟨k, hk⟩} :=
    ⟨min 4 4, fun _ hm ↦ hm.1⟩
  have hge : 4 ≤ spectralGapDim lowrankSteepSpectrum 10 4 := by
    refine le_csSup hbdd ⟨by omega, fun k hk hk1 hk4 ↦ ?_⟩
    interval_cases k <;> norm_num [lowrankSteepSpectrum]
  exact le_antisymm (spectralGapDim_le_dim lowrankSteepSpectrum 10 4) hge

/-- Concrete 9-dimensional calibration spectrum (`λ₀..λ₇ = 0.8`, `λ₈ = 0.005`, ratio `160 > 10`)
where `participationRatio` exceeds `8` (`round (PR) = 8`) and `spectralGapDim lam 10 9 = 8` removes
the spurious 9th eigenvalue. -/
theorem calibration_spurious_eig_witness :
    let lam : Fin 9 → ℝ := fun k ↦ if k.val < 8 then 4 / 5 else 1 / 200
    (∀ k, 0 < lam k) ∧
    Antitone lam ∧
    lam ⟨7, by norm_num⟩ / lam ⟨8, by norm_num⟩ = 160 ∧
    hasSpectralGap lam 10 8 ∧
    8 < participationRatio lam ∧
    round (participationRatio lam) = 8 ∧
    spectralGapDim lam 10 9 = 8 := by
  let lam : Fin 9 → ℝ := fun k ↦ if k.val < 8 then 4 / 5 else 1 / 200
  have hpos : ∀ k, 0 < lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [lam]
  have hratio : lam ⟨7, by norm_num⟩ / lam ⟨8, by norm_num⟩ = 160 := by norm_num [lam]
  have hgap : hasSpectralGap lam 10 8 := by
    rw [hasSpectralGap_iff lam 10 (by norm_num) (by norm_num)]
    norm_num [lam]
  have hpr_eq : participationRatio lam = 1640961 / 204801 := by
    rw [participationRatio_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [lam]
  have hpr_gt : 8 < participationRatio lam := by
    rw [hpr_eq]
    norm_num
  have hround : round (participationRatio lam) = 8 := by
    rw [hpr_eq, round_eq_iff]
    norm_num
  have hdim : spectralGapDim lam 10 9 = 8 := by
    refine spectralGapDim_eq_signalRank_of_gap (by norm_num) (by norm_num) (by norm_num)
      (fun k hk ↦ ?_) ?_
    · interval_cases k <;> norm_num [lam]
    · norm_num [lam]
  exact ⟨hpos, hanti, hratio, hgap, hpr_gt, hround, hdim⟩

/-- Concrete 128-dimensional calibration spectrum (`λ₀..λ₇ = 1`, `λ₈..λ₁₂₇ = 0.005`, ratio
`200 > 10`) matching `d = 128`, where the 120 tail eigenvalues raise `round (participationRatio)` to
`9`, and `spectralGapDim lam 10 128 = 8` recovers the true rank `8`. -/
theorem calibration_spurious_eig_128_witness :
    let lam : Fin 128 → ℝ := fun k ↦ if k.val < 8 then 1 else 1 / 200
    (∀ k, 0 < lam k) ∧
    Antitone lam ∧
    lam ⟨7, by norm_num⟩ / lam ⟨8, by norm_num⟩ = 200 ∧
    hasSpectralGap lam 10 8 ∧
    round (participationRatio lam) = 9 ∧
    spectralGapDim lam 10 128 = 8 := by
  let lam : Fin 128 → ℝ := fun k ↦ if k.val < 8 then 1 else 1 / 200
  have hpos : ∀ k, 0 < lam k := fun k ↦ by
    dsimp [lam]
    split_ifs <;> norm_num
  have hanti : Antitone lam := fun i j hij ↦ by
    dsimp [lam]
    have hval : i.val ≤ j.val := hij
    split_ifs <;> first | (norm_num; done) | omega
  have hratio : lam ⟨7, by norm_num⟩ / lam ⟨8, by norm_num⟩ = 200 := by norm_num [lam]
  have hgap : hasSpectralGap lam 10 8 := by
    rw [hasSpectralGap_iff lam 10 (by norm_num) (by norm_num)]
    norm_num [lam]
  have hcard1 : (Finset.univ.filter fun k : Fin 128 ↦ k.val < 8).card = 8 := by decide
  have hcard2 : (Finset.univ.filter fun k : Fin 128 ↦ ¬ k.val < 8).card = 120 := by decide
  have hsum1 : ∑ k : Fin 128, lam k = 43 / 5 := by
    have hite : ∀ k : Fin 128, lam k = if k.val < 8 then (1 : ℝ) else 1 / 200 := fun _ ↦ rfl
    simp_rw [hite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]
    norm_num
  have hsum2 : ∑ k : Fin 128, (lam k) ^ 2 = 8003 / 1000 := by
    have hite : ∀ k : Fin 128, (lam k) ^ 2 = if k.val < 8 then (1 : ℝ) else 1 / 40000 := by
      intro k
      dsimp [lam]
      split_ifs <;> norm_num
    simp_rw [hite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]
    norm_num
  have hpr_eq : participationRatio lam = 73960 / 8003 := by
    rw [participationRatio_def, hsum1, hsum2]
    norm_num
  have hround : round (participationRatio lam) = 9 := by
    rw [hpr_eq, round_eq_iff]
    norm_num
  have hdim : spectralGapDim lam 10 128 = 8 := by
    refine spectralGapDim_eq_signalRank_of_gap (by norm_num) (by norm_num) (by norm_num)
      (fun k hk ↦ ?_) ?_
    · have hk8 : k < 8 := by omega
      have hk1 : k + 1 < 8 := by omega
      simp [lam, hk8, hk1]
    · norm_num [lam]
  exact ⟨hpos, hanti, hratio, hgap, hround, hdim⟩

end SpectralGap

/-! ### 5. Heavy-Tail Failure (`fattail`), Subspace Irreversibility, and Output vs. Cache Error -/

section FattailAndIrreversibility

/-- Under Student-$t(\nu = 3)$, the mean exists and equals `0`. -/
theorem fattail_mean_zero :
    ∫ x, x ∂TauCeti.Probability.studentTMeasure 3 = 0 :=
  TauCeti.Probability.integral_id_studentTMeasure 3

/-- Under Student-$t(\nu = 3)$, the identity is integrable (`1 < 3`). -/
theorem fattail_integrable_id :
    MeasureTheory.Integrable id (TauCeti.Probability.studentTMeasure 3) :=
  (TauCeti.Probability.integrable_id_studentTMeasure_iff (ν := 3) (by norm_num)).mpr (by norm_num)

/-- Under Student-$t(\nu = 3)$, the second moment is finite (`2 < 3`). -/
theorem fattail_integrable_sq :
    MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.studentTMeasure 3) :=
  (TauCeti.Probability.integrable_pow_studentTMeasure_iff (ν := 3) (by norm_num) 2).mpr
    (by norm_num)

/-- Under Student-$t(\nu = 3)$, the variance equals `3 / (3 - 2) = 3`. -/
theorem fattail_variance_eq_three :
    ProbabilityTheory.variance id (TauCeti.Probability.studentTMeasure 3) = 3 := by
  rw [TauCeti.Probability.variance_id_studentTMeasure (by norm_num)]
  norm_num

/-- Under Student-$t(\nu = 3)$, every polynomial moment of order `q ≥ 3` diverges. -/
theorem fattail_not_integrable_pow {q : ℕ} (hq : 3 ≤ q) :
    ¬ MeasureTheory.Integrable (fun x : ℝ ↦ x ^ q) (TauCeti.Probability.studentTMeasure 3) := by
  rw [TauCeti.Probability.integrable_pow_studentTMeasure_iff (by norm_num)]
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- Under Student-$t(\nu = 3)$, both the third and fourth moments diverge (breaking kurtosis /
sub-Gaussian sample-covariance concentration). -/
theorem fattail_not_integrable_cube_fourth :
    ¬ MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 3) (TauCeti.Probability.studentTMeasure 3) ∧
      ¬ MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 4) (TauCeti.Probability.studentTMeasure 3) :=
  ⟨fattail_not_integrable_pow (by norm_num), fattail_not_integrable_pow (by norm_num)⟩

/-- Under Student-$t(\nu = 3)$, no nonzero exponential moment exists (violating sub-Gaussian
assumption A1). -/
theorem fattail_not_integrable_exp_mul :
    ∀ t : ℝ, t ≠ 0 →
      ¬ MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (t * x))
        (TauCeti.Probability.studentTMeasure 3) := by
  intro t ht hint
  exact ht ((TauCeti.Probability.integrable_exp_mul_id_studentTMeasure_iff (by norm_num) t).mp hint)

/-- Multiplication by an isometric matrix `U` (`Uᵀ * U = 1`) preserves squared `ℓ²` norms. -/
theorem norm_toLp_mulVec_of_transpose_mul_self_eq_one {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (c : Fin r → ℝ) :
    ‖WithLp.toLp 2 (U *ᵥ c)‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
    star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- Any subspace vector `U *ᵥ c` is orthogonal to the orthogonal projection residual
`x - U *ᵥ (Uᵀ *ᵥ x)` when `Uᵀ * U = 1`. -/
theorem inner_toLp_mulVec_sub_proj {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    ⟪WithLp.toLp 2 (U *ᵥ c), WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  have hres : Uᵀ *ᵥ (x - U *ᵥ (Uᵀ *ᵥ x)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hres, zero_dotProduct]

/-- **Pythagorean decomposition for subspace reconstruction**: for any orthonormal columns `U`
(`Uᵀ * U = 1`), any vector `x`, and any subspace coordinates `c`, the reconstruction error splits
orthogonally into in-subspace coordinate error plus the irreducible orthogonal projection residual.
-/
theorem subspace_proj_pythagoras {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    ‖WithLp.toLp 2 (x - U *ᵥ c)‖ ^ 2 =
      ‖WithLp.toLp 2 (Uᵀ *ᵥ x - c)‖ ^ 2 + ‖WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))‖ ^ 2 := by
  have hsplit :
      WithLp.toLp 2 (x - U *ᵥ c) =
        WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ x - c)) + WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x)) := by
    ext i
    simp [Matrix.mulVec_sub]
  have horth :
      ⟪WithLp.toLp 2 (U *ᵥ (Uᵀ *ᵥ x - c)), WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))⟫_ℝ = 0 :=
    inner_toLp_mulVec_sub_proj hU x (Uᵀ *ᵥ x - c)
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_toLp_mulVec_of_transpose_mul_self_eq_one hU (Uᵀ *ᵥ x - c)]

/-- **Irreversibility of eigenbasis error**: no choice of subspace coordinates `c` (and hence no
bit-allocation budget inside `range U`) can reduce the reconstruction error below the orthogonal
projection residual `‖x - U *ᵥ (Uᵀ *ᵥ x)‖`. -/
theorem subspace_proj_irreversible {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    ‖WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))‖ ≤ ‖WithLp.toLp 2 (x - U *ᵥ c)‖ := by
  have hsq :
      ‖WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))‖ ^ 2 ≤ ‖WithLp.toLp 2 (x - U *ᵥ c)‖ ^ 2 := by
    rw [subspace_proj_pythagoras hU x c]
    linarith [sq_nonneg ‖WithLp.toLp 2 (Uᵀ *ᵥ x - c)‖]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x - U *ᵥ (Uᵀ *ᵥ x))),
    norm_nonneg (WithLp.toLp 2 (x - U *ᵥ c))]

/-- **Orthogonal-subspace Pythagorean identity (`lowrank_misalign`)**: if `v` lies in the
orthogonal complement `Uᵀ *ᵥ v = 0`, then approximating `v` by `U *ᵥ c` incurs squared error
`‖v‖² + ‖c‖²`. -/
theorem subspace_orth_pythagoras {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {v : Fin d → ℝ} (hv : Uᵀ *ᵥ v = 0) (c : Fin r → ℝ) :
    ‖WithLp.toLp 2 (v - U *ᵥ c)‖ ^ 2 =
      ‖WithLp.toLp 2 v‖ ^ 2 + ‖WithLp.toLp 2 c‖ ^ 2 := by
  have h := subspace_proj_pythagoras hU v c
  have h0 : WithLp.toLp 2 (Uᵀ *ᵥ v - c) = -WithLp.toLp 2 c := by
    ext i
    simp [hv]
  have h1 : WithLp.toLp 2 (v - U *ᵥ (Uᵀ *ᵥ v)) = WithLp.toLp 2 v := by
    ext i
    simp [hv]
  rw [h0, h1, norm_neg, add_comm] at h
  exact h

/-- **Orthogonal-subspace lower bound (`lowrank_misalign`)**: if `Uᵀ *ᵥ v = 0`, every subspace
approximation `U *ᵥ c` has error at least `‖v‖`. -/
theorem subspace_orth_lower_bound {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {v : Fin d → ℝ} (hv : Uᵀ *ᵥ v = 0) (c : Fin r → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (v - U *ᵥ c)‖ ^ 2 ∧
      ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (v - U *ᵥ c)‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (v - U *ᵥ c)‖ ^ 2 := by
    rw [subspace_orth_pythagoras hU hv c]
    linarith [sq_nonneg ‖WithLp.toLp 2 c‖]
  refine ⟨hsq, ?_⟩
  nlinarith [norm_nonneg (WithLp.toLp 2 v), norm_nonneg (WithLp.toLp 2 (v - U *ᵥ c))]

/-- Any `v` orthogonal to the calibrated columns (`Uᵀ *ᵥ v = 0`) is orthogonal to every
reconstructed vector `U *ᵥ c`. -/
theorem subspace_orth_inner_zero {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    {v : Fin d → ℝ} (hv : Uᵀ *ᵥ v = 0) (c : Fin r → ℝ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 (U *ᵥ c)⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv, zero_dotProduct]

private noncomputable def bcQ : Fin 1 → Fin 2 → ℝ :=
  fun _ ↦ ![2, 0]

private noncomputable def bcK : Fin 2 → Fin 2 → ℝ :=
  ![![2, 0], ![-2, 0]]

private noncomputable def bcV : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1]]

private noncomputable def bcVhat1 : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 2, 0], ![0, 1]]

private noncomputable def bcVhat2 : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 0]]

private noncomputable def bcW (j : Fin 2) : ℝ :=
  NeuralNetwork.attentionWeights (NeuralNetwork.fullMask 1 2) bcQ bcK 0 j

private lemma bcW_pos (j : Fin 2) : 0 < bcW j :=
  NeuralNetwork.attentionWeights_pos bcQ bcK
    (NeuralNetwork.fullMask_nonempty (by norm_num) 0) (NeuralNetwork.mem_fullMask 0 j)

private lemma bcW_ratio : 10 * bcW 1 < bcW 0 := by
  have hsqrt_ne : √2 ≠ 0 := by positivity
  have hs0 : NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 0) = 2 * √2 := by
    rw [NeuralNetwork.attentionScore_def, Fin.sum_univ_two]
    simp only [bcQ, bcK, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hs1 : NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 1) = -(2 * √2) := by
    rw [NeuralNetwork.attentionScore_def, Fin.sum_univ_two]
    simp only [bcQ, bcK, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_gt : (5 / 2 : ℝ) < 2 * √2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hexp_half : (7 / 2 : ℝ) < Real.exp (2 * √2) := by
    have h1 := Real.add_one_lt_exp (show (2 * √2 : ℝ) ≠ 0 by positivity)
    linarith only [h1, hsqrt_gt]
  have hexp_10 : (10 : ℝ) < Real.exp (4 * √2) := by
    have hsq : (7 / 2 : ℝ) ^ 2 < (Real.exp (2 * √2)) ^ 2 := by
      nlinarith only [hexp_half]
    have heq : (Real.exp (2 * √2)) ^ 2 = Real.exp (4 * √2) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [heq] at hsq
    linarith only [hsq]
  have hexp_ratio :
      10 * Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 1)) <
        Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 0)) := by
    have hdiff : NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 0) -
        NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 1) = 4 * √2 := by
      rw [hs0, hs1]
      ring
    have hdiv : (10 : ℝ) <
        Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 0)) /
          Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 1)) := by
      rw [← Real.exp_sub, hdiff]
      exact hexp_10
    rwa [lt_div_iff₀ (Real.exp_pos _)] at hdiv
  have hw0_eq : bcW 0 = Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 0)) /
      ∑ r ∈ NeuralNetwork.fullMask 1 2 0,
        Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK r)) := by
    rw [bcW, NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 0),
      Finset.softmax_apply]
  have hw1_eq : bcW 1 = Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK 1)) /
      ∑ r ∈ NeuralNetwork.fullMask 1 2 0,
        Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK r)) := by
    rw [bcW, NeuralNetwork.attentionWeights_of_mem _ _ _ _ (NeuralNetwork.mem_fullMask 0 1),
      Finset.softmax_apply]
  have hden : 0 < ∑ r ∈ NeuralNetwork.fullMask 1 2 0,
      Real.exp (NeuralNetwork.attentionScore 2 (bcQ 0) (bcK r)) :=
    Finset.sum_exp_pos (NeuralNetwork.fullMask_nonempty (by norm_num) 0) _
  rw [hw0_eq, hw1_eq, ← mul_div_assoc]
  exact div_lt_div_of_pos_right hexp_ratio hden

private lemma bcT_entries :
    kvAttentionMatrix bcQ bcK bcV 0 0 = bcW 0 ∧
      kvAttentionMatrix bcQ bcK bcV 0 1 = bcW 1 ∧
      kvAttentionMatrix bcQ bcK bcVhat1 0 0 = (1 / 2) * bcW 0 ∧
      kvAttentionMatrix bcQ bcK bcVhat1 0 1 = bcW 1 ∧
      kvAttentionMatrix bcQ bcK bcVhat2 0 0 = bcW 0 ∧
      kvAttentionMatrix bcQ bcK bcVhat2 0 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcV, bcW]
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcV, bcW]
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcVhat1, bcW]
    ring
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcVhat1, bcW]
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcVhat2, bcW]
  · rw [kvAttentionMatrix_apply, kvAttention_apply, Fin.sum_univ_two]
    simp [bcVhat2]

/-- **"Better cache does not imply better output"**: explicit `nq = 1, s = 2, d = 2` witness with
exact `K` where `Vhat1` has strictly smaller Frobenius cache error (`1/2 < 1`), strictly smaller
cache `relMSE` (`1/8 < 1/2`), and strictly higher `perTokenCosine` (`1 > 1/2`) than `Vhat2`, yet
`Vhat2` achieves strictly smaller output `relMSEV` and strictly smaller `d2Metric`. -/
theorem exists_better_cache_worse_output :
    ∃ (Q : Fin 1 → Fin 2 → ℝ) (K V Vhat1 Vhat2 : Fin 2 → Fin 2 → ℝ),
      Q ≠ 0 ∧ K ≠ 0 ∧ V ≠ 0 ∧ Vhat1 ≠ 0 ∧ Vhat2 ≠ 0 ∧
      ‖Matrix.of V - Matrix.of Vhat1‖ < ‖Matrix.of V - Matrix.of Vhat2‖ ∧
      relMSE (Matrix.of V) (Matrix.of Vhat1) < relMSE (Matrix.of V) (Matrix.of Vhat2) ∧
      perTokenCosine V Vhat2 < perTokenCosine V Vhat1 ∧
      relMSEV Q K V Vhat2 < relMSEV Q K V Vhat1 ∧
      d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat2) <
        d2Metric (kvAttentionMatrix Q K V) (kvAttentionMatrix Q K Vhat1) := by
  refine ⟨bcQ, bcK, bcV, bcVhat1, bcVhat2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [bcQ] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [bcK] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [bcV] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [bcVhat1] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [bcVhat2] at h0
  · have hn1 : ‖Matrix.of bcV - Matrix.of bcVhat1‖ ^ 2 = 1 / 4 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [bcV, bcVhat1]
    have hn2 : ‖Matrix.of bcV - Matrix.of bcVhat2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [bcV, bcVhat2]
    nlinarith only [hn1, hn2, norm_nonneg (Matrix.of bcV - Matrix.of bcVhat1),
      norm_nonneg (Matrix.of bcV - Matrix.of bcVhat2)]
  · have hn0 : ‖Matrix.of bcV‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [bcV]
    have hn1 : ‖Matrix.of bcV - Matrix.of bcVhat1‖ ^ 2 = 1 / 4 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [bcV, bcVhat1]
    have hn2 : ‖Matrix.of bcV - Matrix.of bcVhat2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [bcV, bcVhat2]
    rw [relMSE_def, relMSE_def, hn0, hn1, hn2]
    norm_num
  · have hpt1 : perTokenCosine bcV bcVhat1 = 1 := by
      rw [perTokenCosine_def, Fin.sum_univ_two]
      have h0 : ‖WithLp.toLp 2 (bcV 0)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcV]
      have h1 : ‖WithLp.toLp 2 (bcV 1)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcV]
      have h0h : ‖WithLp.toLp 2 (bcVhat1 0)‖ = 1 / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [bcVhat1, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [show (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have h1h : ‖WithLp.toLp 2 (bcVhat1 1)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcVhat1]
      have hi0 : ⟪WithLp.toLp 2 (bcV 0), WithLp.toLp 2 (bcVhat1 0)⟫_ℝ = 1 / 2 := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
        norm_num [bcV, bcVhat1]
      have hi1 : ⟪WithLp.toLp 2 (bcV 1), WithLp.toLp 2 (bcVhat1 1)⟫_ℝ = 1 := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
        norm_num [bcV, bcVhat1]
      rw [h0, h1, h0h, h1h, hi0, hi1]
      norm_num
    have hpt2 : perTokenCosine bcV bcVhat2 = 1 / 2 := by
      rw [perTokenCosine_def, Fin.sum_univ_two]
      have h0 : ‖WithLp.toLp 2 (bcV 0)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcV]
      have h0h : ‖WithLp.toLp 2 (bcVhat2 0)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcVhat2]
      have h1h : ‖WithLp.toLp 2 (bcVhat2 1)‖ = 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [bcVhat2]
      have hi0 : ⟪WithLp.toLp 2 (bcV 0), WithLp.toLp 2 (bcVhat2 0)⟫_ℝ = 1 := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
        norm_num [bcV, bcVhat2]
      rw [h0, h0h, h1h, hi0]
      norm_num
    linarith only [hpt1, hpt2]
  · obtain ⟨hT0, hT1, hT1_0, hT1_1, hT2_0, hT2_1⟩ := bcT_entries
    have hw0 := bcW_pos 0
    have hw1 := bcW_pos 1
    have hrat := bcW_ratio
    have hnT : 0 < ‖kvAttentionMatrix bcQ bcK bcV‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two, hT0, hT1]
      nlinarith only [hw0, hw1]
    have hnE1 : ‖kvAttentionMatrix bcQ bcK bcV - kvAttentionMatrix bcQ bcK bcVhat1‖ ^ 2 =
        (1 / 4) * bcW 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, hT0, hT1, hT1_0, hT1_1]
      ring
    have hnE2 : ‖kvAttentionMatrix bcQ bcK bcV - kvAttentionMatrix bcQ bcK bcVhat2‖ ^ 2 =
        bcW 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, hT0, hT1, hT2_0, hT2_1]
      ring
    rw [relMSEV_def, relMSEV_def, relMSE_def, relMSE_def, hnE1, hnE2]
    refine div_lt_div_of_pos_right ?_ hnT
    nlinarith only [hw0, hw1, hrat]
  · obtain ⟨hT0, hT1, hT1_0, hT1_1, hT2_0, hT2_1⟩ := bcT_entries
    have hw0 := bcW_pos 0
    have hw1 := bcW_pos 1
    have hrat := bcW_ratio
    let T := kvAttentionMatrix bcQ bcK bcV
    let T1 := kvAttentionMatrix bcQ bcK bcVhat1
    let T2 := kvAttentionMatrix bcQ bcK bcVhat2
    have hnT_sq : ‖T‖ ^ 2 = bcW 0 ^ 2 + bcW 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [T, hT0, hT1]
      ring
    have hnT2_sq : ‖T2‖ ^ 2 = bcW 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [T2, hT2_0, hT2_1]
      ring
    have hnT2 : ‖T2‖ = bcW 0 := by
      nlinarith only [hnT2_sq, norm_nonneg T2, hw0]
    have hnE1 : ‖T - T1‖ ^ 2 = (1 / 4) * bcW 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, T, T1, hT0, hT1, hT1_0, hT1_1]
      ring
    have hnE2 : ‖T - T2‖ ^ 2 = bcW 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, T, T2, hT0, hT1, hT2_0, hT2_1]
      ring
    have hnT_pos : 0 < ‖T‖ := by
      have hsq : 0 < ‖T‖ ^ 2 := by
        rw [hnT_sq]
        nlinarith only [hw0, hw1]
      nlinarith only [hsq, norm_nonneg T]
    have hmse1_gt : (1 / 5 : ℝ) < relMSE T T1 := by
      rw [relMSE_def, hnE1, hnT_sq, lt_div_iff₀ (by nlinarith only [hw0, hw1])]
      nlinarith only [hw0, hw1, hrat]
    have hnf1_gt : (1 / 6 : ℝ) < normFactor (relMSE T T1) := by
      have h15 : normFactor (1 / 5 : ℝ) = 1 / 6 := by
        rw [normFactor_def]
        norm_num
      rw [← h15]
      exact strictMonoOn_normFactor (by norm_num) (relMSE_nonneg T T1) hmse1_gt
    have hd2_1_gt : (1 / 6 : ℝ) < d2Metric T T1 := by
      have hnonneg : 0 ≤ normFactor (relMSE T T1) := normFactor_nonneg (relMSE_nonneg T T1)
      have hsq : (1 / 6 : ℝ) ^ 2 < (1 - cosineSim T T1) ^ 2 + normFactor (relMSE T T1) ^ 2 := by
        nlinarith only [hnf1_gt, hnonneg, sq_nonneg (1 - cosineSim T T1)]
      rw [d2Metric_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hmse2_lt : relMSE T T2 < 1 / 100 := by
      rw [relMSE_def, hnE2, hnT_sq, div_lt_iff₀ (by nlinarith only [hw0, hw1])]
      nlinarith only [hw0, hw1, hrat]
    have hnf2_nonneg : 0 ≤ normFactor (relMSE T T2) := normFactor_nonneg (relMSE_nonneg T T2)
    have hnf2_lt : normFactor (relMSE T T2) < 1 / 100 := by
      have hle : normFactor (relMSE T T2) ≤ relMSE T T2 := by
        rw [normFactor_def]
        exact div_le_self (relMSE_nonneg T T2) (by linarith [relMSE_nonneg T T2])
      exact hle.trans_lt hmse2_lt
    have hinner2 : ⟪T, T2⟫_ℝ = bcW 0 ^ 2 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [T, T2, hT0, hT1, hT2_0, hT2_1]
      ring
    have hnT_le : ‖T‖ ≤ bcW 0 + bcW 1 := by
      have hsq : ‖T‖ ^ 2 ≤ (bcW 0 + bcW 1) ^ 2 := by
        rw [hnT_sq]
        nlinarith only [hw0, hw1]
      nlinarith only [hsq, norm_nonneg T, hw0, hw1]
    have hcos2_ge : 1 - bcW 1 / bcW 0 ≤ cosineSim T T2 := by
      rw [cosineSim_def, hinner2, hnT2]
      have h1 : 1 - bcW 1 / bcW 0 = (bcW 0 - bcW 1) / bcW 0 := by
        field_simp [hw0.ne']
      have h2 : bcW 0 ^ 2 / (‖T‖ * bcW 0) = bcW 0 / ‖T‖ := by
        field_simp [hw0.ne', hnT_pos.ne']
      rw [h1, h2, div_le_div_iff₀ hw0 hnT_pos]
      calc
        (bcW 0 - bcW 1) * ‖T‖ ≤ (bcW 0 - bcW 1) * (bcW 0 + bcW 1) :=
          mul_le_mul_of_nonneg_left hnT_le (by linarith only [hrat, hw1])
        _ = bcW 0 ^ 2 - bcW 1 ^ 2 := by ring
        _ ≤ bcW 0 ^ 2 := sub_le_self _ (sq_nonneg (bcW 1))
        _ = bcW 0 * bcW 0 := sq (bcW 0)
    have hcos2_le : cosineSim T T2 ≤ 1 := cosineSim_le_one T T2
    have hdir2_nonneg : 0 ≤ 1 - cosineSim T T2 := by linarith only [hcos2_le]
    have hdir2_lt : 1 - cosineSim T T2 < 1 / 10 := by
      have hw10 : bcW 1 / bcW 0 < 1 / 10 := by
        rw [div_lt_div_iff₀ hw0 (by norm_num)]
        linarith only [hrat]
      linarith only [hcos2_ge, hw10]
    have hd2_2_lt : d2Metric T T2 < 1 / 6 := by
      have hsq : (1 - cosineSim T T2) ^ 2 + normFactor (relMSE T T2) ^ 2 < (1 / 6 : ℝ) ^ 2 := by
        nlinarith only [hdir2_nonneg, hdir2_lt, hnf2_nonneg, hnf2_lt]
      rw [d2Metric_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq
    exact hd2_2_lt.trans hd2_1_gt

end FattailAndIrreversibility

end Papers.arxiv_2607_09683
