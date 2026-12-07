module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari,
   "Multi-Dimensional Unlimited Sampling and Robust Reconstruction", arXiv:2209.06426 (v1),
   https://arxiv.org/abs/2209.06426. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2209_06426.Defs

import PaperLib.Probability.GaussianCorrelation.Royen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Multi-Dimensional Unlimited Sampling: Discontinuity Filters and Gaussian Tail Bounds

Discrete band-grid combinatorics, discontinuity-detection filters, exact filtered Gaussian noise
laws, complementary-error-function tail bounds, and joint symmetric-slab probability bounds via
Royen's Gaussian correlation inequality (`arXiv:2209.06426v1`, Sections 4 and 7).

## Main declarations
* `Papers.«arxiv-2209.06426».bandSampleCount`, `Papers.«arxiv-2209.06426».totalBandSamples`,
  `Papers.«arxiv-2209.06426».faceBandSamples`, `Papers.«arxiv-2209.06426».bandTailFinset`
* `Papers.«arxiv-2209.06426».foldFilter`, `Papers.«arxiv-2209.06426».foldFilterSupport`,
  `Papers.«arxiv-2209.06426».seqInner_foldFilter_eq_avg`,
  `Papers.«arxiv-2209.06426».sum_sq_foldFilter`
* `Papers.«arxiv-2209.06426».bandBoundaryShift`, `Papers.«arxiv-2209.06426».bandFilter`,
  `Papers.«arxiv-2209.06426».bandFilterMainText`, `Papers.«arxiv-2209.06426».faceBandFinset`,
  `Papers.«arxiv-2209.06426».bandFilterSupport`,
  `Papers.«arxiv-2209.06426».seqInner_bandFilter_eq_avg`,
  `Papers.«arxiv-2209.06426».sum_sq_bandFilter`
* `Papers.«arxiv-2209.06426».hasLaw_finset_sum_mul_gaussianReal`,
  `Papers.«arxiv-2209.06426».hasLaw_seqInner_foldFilter`,
  `Papers.«arxiv-2209.06426».hasLaw_seqInner_bandFilter`,
  `Papers.«arxiv-2209.06426».erfc_lt_exp_neg_sq`,
  `Papers.«arxiv-2209.06426».measureReal_abs_ge_lt_exp_of_hasLaw_gaussianReal`,
  `Papers.«arxiv-2209.06426».measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal`,
  `Papers.«arxiv-2209.06426».measureReal_abs_lt_eq_one_of_hasLaw_gaussianReal_zero`,
  `Papers.«arxiv-2209.06426».exp_div_le_measureReal_abs_ge_of_hasLaw_gaussianReal`,
  `Papers.«arxiv-2209.06426».measureReal_iInter_seqInner_lt_ge_prod`

## Source correspondence
* `\label{sect:det_disc}`, `\label{eq:psibm}`, `\label{eq:psibb}` (`1script.tex`):
  `bandSampleCount`, `totalBandSamples`, `faceBandSamples`, `bandTailFinset`, `foldFilter`,
  `bandBoundaryShift`, `bandFilter`, `bandFilterMainText`.
* `\label{eq:noise1}`–`\label{eq:perr2}`, `\label{th:noisy_input_rec}` (`Proofs/FoldDet.tex`,
  `Proofs/MbDet.tex`): `seqInner_foldFilter_eq_avg`, `sum_sq_foldFilter`,
  `seqInner_bandFilter_eq_avg`, `sum_sq_bandFilter`, `hasLaw_seqInner_foldFilter`,
  `hasLaw_seqInner_bandFilter`, `erfc_lt_exp_neg_sq`,
  `measureReal_abs_ge_lt_exp_of_hasLaw_gaussianReal`, `measureReal_iInter_seqInner_lt_ge_prod`.

## Source notes
1. `\label{eq:noise3}` (`Proofs/FoldDet.tex`) and `Proofs/MbDet.tex` write variance factor `2^N` in
   place of `(2 * N).choose N` (`sum_sq_foldFilter`, `sum_sq_bandFilter`,
   `four_lt_centralBinom_of_two_le`).
2. `\label{eq:psibb}` (`1script.tex:486`) writes shift `N_{d*}^B [b]_{d*} - 1`
   (`bandFilterMainText`), whereas `Proofs/MbDet.tex:10` uses `N_{d*}^B [b*]_{d*} - 1`
   (`bandBoundaryShift`, `bandFilter`); see `bandFilterMainText_independent_of_bstar`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_06426

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### 1. Discrete Band Grid and Discontinuity Detection Filters -/

section BandFilters
variable {D : ℕ} {B : ℝ} {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ}

/-- Per-axis integer sample count `N_d^B = ⌊B / T_d⌋₊` along tail axis `j : Fin (D - 1)`. -/
def bandSampleCount (B : ℝ) (T : Fin D → ℝ) (j : Fin (D - 1)) : ℕ := ⌊B / T ⟨j.1 + 1, by omega⟩⌋₊
theorem bandSampleCount_def (B : ℝ) (T : Fin D → ℝ) (j : Fin (D - 1)) :
    bandSampleCount B T j = ⌊B / T ⟨j.1 + 1, by omega⟩⌋₊ := by rfl
/-- Exact evaluation `bandSampleCount B T j = n` when `0 < T_{j+1}` and `B = n * T_{j+1}`. -/
theorem bandSampleCount_eq_of_mul {j : Fin (D - 1)} {n : ℕ} (hT : 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : B = (n : ℝ) * T ⟨j.1 + 1, by omega⟩) : bandSampleCount B T j = n := by
  rw [bandSampleCount_def, hB, mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]

/-- Total number of tail lattice samples `N^B = ∏_{d=2}^D N_d^B` per band for fixed `k₁`. -/
def totalBandSamples (B : ℝ) (T : Fin D → ℝ) : ℕ := ∏ j : Fin (D - 1), bandSampleCount B T j
theorem totalBandSamples_def (B : ℝ) (T : Fin D → ℝ) :
    totalBandSamples B T = ∏ j : Fin (D - 1), bandSampleCount B T j := by rfl
/-- Cross-face sample count `N^{B*} = ∏_{j ≠ j*} N_j^B` across axes orthogonal to `jstar`. -/
def faceBandSamples (B : ℝ) (T : Fin D → ℝ) (jstar : Fin (D - 1)) : ℕ :=
  ∏ j ∈ Finset.univ.erase jstar, bandSampleCount B T j
theorem faceBandSamples_def (B : ℝ) (T : Fin D → ℝ) (jstar : Fin (D - 1)) :
    faceBandSamples B T jstar = ∏ j ∈ Finset.univ.erase jstar, bandSampleCount B T j := by rfl
/-- Factorization `N^B = N_{j*}^B * N^{B*}` splitting off axis `jstar`. -/
theorem totalBandSamples_eq_mul_faceBandSamples (B : ℝ) (T : Fin D → ℝ) (jstar : Fin (D - 1)) :
    totalBandSamples B T = bandSampleCount B T jstar * faceBandSamples B T jstar :=
  (Finset.mul_prod_erase Finset.univ (bandSampleCount B T) (Finset.mem_univ jstar)).symm
/-- Positivity of `totalBandSamples B T` when every tail axis has at least one sample. -/
theorem totalBandSamples_pos (h : ∀ j : Fin (D - 1), 1 ≤ bandSampleCount B T j) :
    0 < totalBandSamples B T := Finset.prod_pos fun j _ ↦ h j
/-- Positivity of `faceBandSamples B T jstar` when every tail axis has at least one sample. -/
theorem faceBandSamples_pos (jstar : Fin (D - 1))
    (h : ∀ j : Fin (D - 1), 1 ≤ bandSampleCount B T j) : 0 < faceBandSamples B T jstar :=
  Finset.prod_pos fun j _ ↦ h j
/-- Evaluation `totalBandSamples B T = ∏ j, N_B j` under exact integer band subdivisions. -/
theorem totalBandSamples_eq_prod_of_mul (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) :
    totalBandSamples B T = ∏ j : Fin (D - 1), N_B j :=
  Finset.prod_congr rfl fun j _ ↦ bandSampleCount_eq_of_mul (hT j) (hB j)
/-- Evaluation `faceBandSamples B T jstar = ∏_{j ≠ j*} N_B j` under integer band subdivisions. -/
theorem faceBandSamples_eq_prod_of_mul (jstar : Fin (D - 1))
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) :
    faceBandSamples B T jstar = ∏ j ∈ Finset.univ.erase jstar, N_B j :=
  Finset.prod_congr rfl fun j _ ↦ bandSampleCount_eq_of_mul (hT j) (hB j)
/-- Real-cast identity `(totalBandSamples B T : ℝ) = ∏ j, (B / T_{j+1})` under integer grids. -/
theorem cast_totalBandSamples_eq_prod_div (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) :
    (totalBandSamples B T : ℝ) = ∏ j : Fin (D - 1), (B / T ⟨j.1 + 1, by omega⟩) := by
  rw [totalBandSamples_eq_prod_of_mul hT hB, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [hB j, mul_div_cancel_right₀ _ (hT j).ne']
/-- Real-cast identity `(faceBandSamples B T jstar : ℝ) = ∏_{j ≠ j*} (B / T_{j+1})`. -/
theorem cast_faceBandSamples_eq_prod_div (jstar : Fin (D - 1))
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) :
    (faceBandSamples B T jstar : ℝ) =
      ∏ j ∈ Finset.univ.erase jstar, (B / T ⟨j.1 + 1, by omega⟩) := by
  rw [faceBandSamples_eq_prod_of_mul jstar hT hB, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [hB j, mul_div_cancel_right₀ _ (hT j).ne']

/-- Finite set of tail integer coordinates `k̄ ∈ ℤ^{D-1}` in band `b`. -/
def bandTailFinset (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) : Finset (Fin (D - 1) → ℤ) :=
  Fintype.piFinset fun j ↦ Finset.Ico (b j * (N_B j : ℤ)) ((b j + 1) * (N_B j : ℤ))
theorem bandTailFinset_def (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) : bandTailFinset N_B b =
    Fintype.piFinset fun j ↦ Finset.Ico (b j * (N_B j : ℤ)) ((b j + 1) * (N_B j : ℤ)) := by rfl
@[simp] theorem mem_bandTailFinset_iff {b kbar : Fin (D - 1) → ℤ} : kbar ∈ bandTailFinset N_B b ↔
    ∀ j : Fin (D - 1), b j * (N_B j : ℤ) ≤ kbar j ∧ kbar j < (b j + 1) * (N_B j : ℤ) := by
  simp [bandTailFinset_def, Fintype.mem_piFinset]
/-- Cardinality `#(bandTailFinset N_B b) = ∏ j, N_B j`. -/
theorem card_bandTailFinset (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) :
    (bandTailFinset N_B b).card = ∏ j : Fin (D - 1), N_B j := by
  rw [bandTailFinset_def, Fintype.card_piFinset]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Ico, show (b j + 1) * (N_B j : ℤ) - b j * (N_B j : ℤ) = (N_B j : ℤ) by ring,
    Int.toNat_natCast]
/-- Exact characterization `k̄ ∈ bandTailFinset N_B b ↔ T̄ k̄ ∈ rectBand B b`. -/
theorem mem_bandTailFinset_iff_tailScaledVec_mem_rectBand
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) (b kbar : Fin (D - 1) → ℤ) :
    kbar ∈ bandTailFinset N_B b ↔ tailScaledVec T kbar ∈ rectBand B b := by
  rw [mem_bandTailFinset_iff, mem_rectBand_iff]; refine forall_congr' fun j ↦ ?_
  rw [tailScaledVec_apply, hB j]; refine and_congr ?_ ?_
  · rw [show (b j : ℝ) * ((N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) =
      T ⟨j.1 + 1, by omega⟩ * ((b j * (N_B j : ℤ) : ℤ) : ℝ) by push_cast; ring,
      mul_le_mul_iff_right₀ (hT j), Int.cast_le]
  · rw [show ((b j : ℝ) + 1) * ((N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) =
      T ⟨j.1 + 1, by omega⟩ * (((b j + 1) * (N_B j : ℤ) : ℤ) : ℝ) by push_cast; ring,
      mul_lt_mul_iff_right₀ (hT j), Int.cast_lt]

/-- Folding-time detection filter `ψ_{b,m}[k] = Δ^N[k₁ - m] / N^B` for `T̄ k̄ ∈ R_b` (`0` else). -/
def foldFilter [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ)
    (k : Fin D → ℤ) : ℝ := by
  classical exact if tailScaledVec T (tailIntCoords k) ∈ rectBand B b
    then fwdDiffKernel N (headIntCoord k - m) / (totalBandSamples B T : ℝ) else 0
theorem foldFilter_def [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ)
    (k : Fin D → ℤ) : foldFilter B T N b m k = (by
      classical exact if tailScaledVec T (tailIntCoords k) ∈ rectBand B b
        then fwdDiffKernel N (headIntCoord k - m) / (totalBandSamples B T : ℝ) else 0) := by rfl
private theorem joinIntCoords_prod_injective [NeZero D] :
    Function.Injective (fun p : ℤ × (Fin (D - 1) → ℤ) ↦ joinIntCoords (D := D) p.1 p.2) :=
  fun _ _ h ↦ Prod.ext (by simpa using congrArg headIntCoord h)
    (by simpa using congrArg tailIntCoords h)
/-- Finite index support `[m, m + N] × bandTailFinset N_B b` of `foldFilter B T N b m`. -/
def foldFilterSupport [NeZero D] (N_B : Fin (D - 1) → ℕ) (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ) :
    Finset (Fin D → ℤ) :=
  ((Finset.Icc m (m + (N : ℤ))) ×ˢ bandTailFinset N_B b).map
    ⟨fun p ↦ joinIntCoords p.1 p.2, joinIntCoords_prod_injective⟩
@[simp] theorem mem_foldFilterSupport_iff [NeZero D] {N : ℕ} {b : Fin (D - 1) → ℤ} {m : ℤ}
    {k : Fin D → ℤ} : k ∈ foldFilterSupport N_B N b m ↔
      headIntCoord k ∈ Finset.Icc m (m + (N : ℤ)) ∧ tailIntCoords k ∈ bandTailFinset N_B b := by
  rw [foldFilterSupport, Finset.mem_map]
  exact ⟨fun ⟨⟨_, _⟩, hm, hk⟩ ↦ hk ▸ by simpa using Finset.mem_product.mp hm, fun ⟨h1, h2⟩ ↦
    ⟨(headIntCoord k, tailIntCoords k), Finset.mem_product.mpr ⟨h1, h2⟩,
      joinIntCoords_headIntCoord_tailIntCoords k⟩⟩
private theorem fwdDiff_shift_eq_zero_of_notMem_Icc (N : ℕ) (m k₁ : ℤ)
    (hk₁ : k₁ ∉ Finset.Icc m (m + (N : ℤ))) : fwdDiffKernel N (k₁ - m) = 0 :=
  (not_and_or.mp (Finset.mem_Icc.not.mp hk₁)).elim
    (fun _ ↦ fwdDiffKernel_eq_zero_of_lt_zero (by omega))
    (fun _ ↦ fwdDiffKernel_eq_zero_of_gt (by omega))
private theorem sum_Icc_sq_fwdDiffKernel_sub (N : ℕ) (m : ℤ) :
    ∑ k₁ ∈ Finset.Icc m (m + (N : ℤ)), (fwdDiffKernel N (k₁ - m)) ^ 2 = ((2 * N).choose N : ℝ) := by
  rw [← sum_sq_fwdDiffKernel N]; exact Finset.sum_bij (fun k₁ _ ↦ (k₁ - m).toNat)
    (fun k₁ hk₁ ↦ by rw [Finset.mem_Icc] at hk₁; rw [Finset.mem_range]; omega)
    (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun j hj ↦ ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
      by omega⟩) (fun k₁ hk₁ ↦ by rw [Finset.mem_Icc] at hk₁; congr 2; omega)
/-- `foldFilter B T N b m` vanishes outside `foldFilterSupport N_B N b m`. -/
theorem foldFilter_eq_zero_of_notMem_support [NeZero D]
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ) {k : Fin D → ℤ} (hk : k ∉ foldFilterSupport N_B N b m) :
    foldFilter B T N b m k = 0 := by
  classical rw [foldFilter_def]; split_ifs with hrect
  · rw [fwdDiff_shift_eq_zero_of_notMem_Icc N m _ fun hh ↦ hk (mem_foldFilterSupport_iff.mpr
      ⟨hh, (mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b _).mpr hrect⟩), zero_div]
  · rfl
/-- Band-averaging decomposition of `⟪u, ψ_{b,m}⟫` into 1D `N`-th order finite differences. -/
theorem seqInner_foldFilter_eq_avg [NeZero D] (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ) (u : (Fin D → ℤ) → ℝ) :
    seqInner u (foldFilter B T N b m) = (1 / (∏ j : Fin (D - 1), N_B j : ℝ)) *
      ∑ kbar ∈ bandTailFinset N_B b, seqInner (fun k₁ : ℤ ↦ u (joinIntCoords k₁ kbar))
        (fun k₁ : ℤ ↦ fwdDiffKernel N (k₁ - m)) := by
  classical
  have hpos : (0 : ℝ) < (∏ j : Fin (D - 1), N_B j : ℝ) := mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hpos.ne',
    seqInner_eq_sum_of_support_subset u _ (foldFilterSupport N_B N b m) fun k hk ↦
      foldFilter_eq_zero_of_notMem_support hT hB N b m hk,
    foldFilterSupport, Finset.sum_map, Finset.sum_product_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kbar hkbar ↦ ?_
  rw [seqInner_eq_sum_of_support_subset _ _ (Finset.Icc m (m + (N : ℤ)))
    (fwdDiff_shift_eq_zero_of_notMem_Icc N m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, foldFilter_def, tailIntCoords_joinIntCoords,
    headIntCoord_joinIntCoords, (mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b kbar).mp
      hkbar, ↓reduceIte, totalBandSamples_eq_prod_of_mul hT hB, Nat.cast_prod]
  field_simp [hpos.ne']
/-- Exact squared `ℓ²` norm `∑ k, (foldFilter B T N b m k)^2 = (2 * N).choose N / N^B`. -/
theorem sum_sq_foldFilter [NeZero D] (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ) :
    ∑ k ∈ foldFilterSupport N_B N b m, (foldFilter B T N b m k) ^ 2 =
      ((2 * N).choose N : ℝ) / (totalBandSamples B T : ℝ) := by
  classical
  have htot := totalBandSamples_eq_prod_of_mul hT hB
  have hpos : (0 : ℝ) < (totalBandSamples B T : ℝ) :=
    htot ▸ mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  rw [foldFilterSupport, Finset.sum_map, Finset.sum_product_right]
  dsimp only [Function.Embedding.coeFn_mk]
  have hinner : ∀ kbar ∈ bandTailFinset N_B b, ∑ k₁ ∈ Finset.Icc m (m + (N : ℤ)),
      (foldFilter B T N b m (joinIntCoords k₁ kbar)) ^ 2 =
        ((2 * N).choose N : ℝ) / (totalBandSamples B T : ℝ) ^ 2 := fun kbar hkbar ↦ by
    have hmem := (mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b kbar).mp hkbar
    simp only [foldFilter_def, tailIntCoords_joinIntCoords, headIntCoord_joinIntCoords,
      hmem, ↓reduceIte, div_pow, ← Finset.sum_div, sum_Icc_sq_fwdDiffKernel_sub]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_bandTailFinset, ← htot, nsmul_eq_mul]
  field_simp [hpos.ne']

/-- Inter-band boundary index `N_{j*}^B * [b*]_{j*} - 1` separating bands `b` and `b*`. -/
def bandBoundaryShift (B : ℝ) (T : Fin D → ℝ) (bstar : Fin (D - 1) → ℤ) (jstar : Fin (D - 1)) :
    ℤ := (bandSampleCount B T jstar : ℤ) * bstar jstar - 1
theorem bandBoundaryShift_def (B : ℝ) (T : Fin D → ℝ) (bstar : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) :
    bandBoundaryShift B T bstar jstar = (bandSampleCount B T jstar : ℤ) * bstar jstar - 1 := by rfl
/-- Inter-band detection filter `ψ_{b,b*}[k]` centered at `bandBoundaryShift` on `k₁ = 0`. -/
def bandFilter [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ) (b bstar : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) (k : Fin D → ℤ) : ℝ := by
  classical exact if headIntCoord k = 0 ∧ (tailScaledVec T (tailIntCoords k) ∈ rectBand B b ∨
      tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar)
    then fwdDiffKernel N (tailIntCoords k jstar - bandBoundaryShift B T bstar jstar) /
      (faceBandSamples B T jstar : ℝ) else 0
theorem bandFilter_def [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ) (b bstar : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) (k : Fin D → ℤ) : bandFilter B T N b bstar jstar k = (by
      classical exact if headIntCoord k = 0 ∧ (tailScaledVec T (tailIntCoords k) ∈ rectBand B b ∨
          tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar)
        then fwdDiffKernel N (tailIntCoords k jstar - bandBoundaryShift B T bstar jstar) /
          (faceBandSamples B T jstar : ℝ) else 0) := by rfl
/-- Main-text `ψ_{b,b*}[k]` variant with shift `N_{j*}^B * [b]_{j*} - 1` (`\label{eq:psibb}`). -/
def bandFilterMainText [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ) (b bstar : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) (k : Fin D → ℤ) : ℝ := by
  classical exact if headIntCoord k = 0 ∧ (tailScaledVec T (tailIntCoords k) ∈ rectBand B b ∨
      tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar)
    then (fwdDiffKernel N (tailIntCoords k jstar -
      ((bandSampleCount B T jstar : ℤ) * b jstar - 1))) / (faceBandSamples B T jstar : ℝ) else 0
theorem bandFilterMainText_def [NeZero D] (B : ℝ) (T : Fin D → ℝ) (N : ℕ)
    (b bstar : Fin (D - 1) → ℤ) (jstar : Fin (D - 1)) (k : Fin D → ℤ) :
    bandFilterMainText B T N b bstar jstar k = (by
      classical exact if headIntCoord k = 0 ∧ (tailScaledVec T (tailIntCoords k) ∈ rectBand B b ∨
          tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar)
        then (fwdDiffKernel N (tailIntCoords k jstar -
          ((bandSampleCount B T jstar : ℤ) * b jstar - 1))) /
          (faceBandSamples B T jstar : ℝ) else 0) := by rfl
/-- When `bstar jstar = b jstar + 1`, `B = n * T_{j*+1}`, and `(N + 1) * T_{j*+1} < B`,
`bandFilterMainText` vanishes on all `k` with `T̄ k̄ ∈ rectBand B bstar`. -/
theorem bandFilterMainText_independent_of_bstar [NeZero D] {N : ℕ} {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} {n : ℕ} (hT : 0 < T ⟨jstar.1 + 1, by omega⟩)
    (hB : B = (n : ℝ) * T ⟨jstar.1 + 1, by omega⟩) (hbstar : bstar jstar = b jstar + 1)
    (hNB : ((N : ℝ) + 1) * T ⟨jstar.1 + 1, by omega⟩ < B) :
    (∀ k : Fin D → ℤ, tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar →
      bandFilterMainText B T N b bstar jstar k = 0) ∧
    ∀ k : Fin D → ℤ, bandFilterMainText B T N b bstar jstar k = (by
      classical exact if headIntCoord k = 0 ∧ tailScaledVec T (tailIntCoords k) ∈ rectBand B b
        then (fwdDiffKernel N (tailIntCoords k jstar -
          ((bandSampleCount B T jstar : ℤ) * b jstar - 1))) /
          (faceBandSamples B T jstar : ℝ) else 0) := by
  classical
  have hn_lt : N + 1 < n := by rw [hB, mul_lt_mul_iff_left₀ hT] at hNB; exact_mod_cast hNB
  have hvan : ∀ k : Fin D → ℤ, tailScaledVec T (tailIntCoords k) ∈ rectBand B bstar →
      fwdDiffKernel N
        (tailIntCoords k jstar - ((bandSampleCount B T jstar : ℤ) * b jstar - 1)) = 0 := by
    intro k hk; have hlo := (mem_rectBand_iff.mp hk jstar).1
    rw [tailScaledVec_apply, hB, show (bstar jstar : ℝ) * ((n : ℝ) * T ⟨jstar.1 + 1, by omega⟩) =
      T ⟨jstar.1 + 1, by omega⟩ * ((bstar jstar * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
      mul_le_mul_iff_right₀ hT, Int.cast_le, hbstar] at hlo
    rw [bandSampleCount_eq_of_mul hT hB]; refine fwdDiffKernel_eq_zero_of_gt ?_
    have : (n : ℤ) + 1 ≤ tailIntCoords k jstar - ((n : ℤ) * b jstar - 1) := by linarith
    omega
  refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
  · rw [bandFilterMainText_def]; split_ifs <;> [rw [hvan k hk, zero_div]; rfl]
  · rw [bandFilterMainText_def]; split_ifs with h1 h2 h3
    · rfl
    · exact h1.2.elim (fun hb_m ↦ absurd ⟨h1.1, hb_m⟩ h2) fun hbs_m ↦ by rw [hvan k hbs_m, zero_div]
    · exact absurd ⟨h3.1, Or.inl h3.2⟩ h1
    · rfl

/-- Cross-face index set on `ℤ^{D-1}` pinning `kface jstar = 0` and ranging over band `b`. -/
def faceBandFinset (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) (jstar : Fin (D - 1)) :
    Finset (Fin (D - 1) → ℤ) :=
  Fintype.piFinset fun j ↦ if j = jstar then ({0} : Finset ℤ)
    else Finset.Ico (b j * (N_B j : ℤ)) ((b j + 1) * (N_B j : ℤ))
theorem faceBandFinset_def (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) (jstar : Fin (D - 1)) :
    faceBandFinset N_B b jstar = Fintype.piFinset fun j ↦ if j = jstar then ({0} : Finset ℤ)
      else Finset.Ico (b j * (N_B j : ℤ)) ((b j + 1) * (N_B j : ℤ)) := by rfl
@[simp] theorem mem_faceBandFinset_iff {b : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    {kface : Fin (D - 1) → ℤ} : kface ∈ faceBandFinset N_B b jstar ↔ kface jstar = 0 ∧
      ∀ j : Fin (D - 1), j ≠ jstar →
        b j * (N_B j : ℤ) ≤ kface j ∧ kface j < (b j + 1) * (N_B j : ℤ) := by
  rw [faceBandFinset_def, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨by simpa using h jstar, fun j hj ↦ by simpa [hj] using h j⟩, fun ⟨h0, hr⟩ j ↦ ?_⟩
  by_cases hj : j = jstar; · subst hj; simp [h0]
  · simpa [hj] using hr j hj
/-- Cardinality `#(faceBandFinset N_B b jstar) = ∏_{j ≠ j*} N_B j`. -/
theorem card_faceBandFinset (N_B : Fin (D - 1) → ℕ) (b : Fin (D - 1) → ℤ) (jstar : Fin (D - 1)) :
    (faceBandFinset N_B b jstar).card = ∏ j ∈ Finset.univ.erase jstar, N_B j := by
  rw [faceBandFinset_def, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jstar)]
  simp only [↓reduceIte, Finset.card_singleton, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, Int.card_Ico,
      show (b j + 1) * (N_B j : ℤ) - b j * (N_B j : ℤ) = (N_B j : ℤ) by ring, Int.toNat_natCast]
private theorem joinIntCoords_update_inj (kface : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) : Function.Injective
      (fun kd : ℤ ↦ joinIntCoords (D := D) 0 (Function.update kface jstar kd)) :=
  fun _ _ h ↦ by simpa using congrFun (congrArg tailIntCoords h) jstar
/-- Finite index support of `bandFilter B T N b bstar jstar` on `{k₁ = 0}`. -/
def bandFilterSupport (N_B : Fin (D - 1) → ℕ) (N : ℕ) (b bstar : Fin (D - 1) → ℤ)
    (jstar : Fin (D - 1)) : Finset (Fin D → ℤ) :=
  let k₀ := (N_B jstar : ℤ) * bstar jstar - 1
  (faceBandFinset N_B b jstar).biUnion fun kface ↦ (Finset.Icc k₀ (k₀ + (N : ℤ))).map
    ⟨fun kd ↦ joinIntCoords 0 (Function.update kface jstar kd),
      joinIntCoords_update_inj kface jstar⟩
@[simp] theorem mem_bandFilterSupport_iff [NeZero D] {N : ℕ} {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} {k : Fin D → ℤ} :
    k ∈ bandFilterSupport N_B N b bstar jstar ↔ headIntCoord k = 0 ∧
      tailIntCoords k jstar ∈ Finset.Icc ((N_B jstar : ℤ) * bstar jstar - 1)
        ((N_B jstar : ℤ) * bstar jstar - 1 + (N : ℤ)) ∧
      ∀ j : Fin (D - 1), j ≠ jstar →
        b j * (N_B j : ℤ) ≤ tailIntCoords k j ∧ tailIntCoords k j < (b j + 1) * (N_B j : ℤ) := by
  rw [bandFilterSupport, Finset.mem_biUnion]; constructor
  · rintro ⟨kface, hkf, hk⟩; rw [Finset.mem_map] at hk; obtain ⟨kd, hkd, rfl⟩ := hk
    dsimp only [Function.Embedding.coeFn_mk]
    exact ⟨headIntCoord_joinIntCoords 0 _, by simpa using hkd, fun j hj ↦ by
      simpa [hj] using (mem_faceBandFinset_iff.mp hkf).2 j hj⟩
  · rintro ⟨h0, hjs, hr⟩
    refine ⟨Function.update (tailIntCoords k) jstar 0,
      mem_faceBandFinset_iff.mpr ⟨by simp, fun j hj ↦ by simpa [hj] using hr j hj⟩,
      Finset.mem_map.mpr ⟨tailIntCoords k jstar, hjs, ?_⟩⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [Function.update_idem, Function.update_eq_self, ← h0,
      joinIntCoords_headIntCoord_tailIntCoords]
/-- `bandFilter B T N b bstar jstar` vanishes outside `bandFilterSupport N_B N b bstar jstar`. -/
theorem bandFilter_eq_zero_of_notMem_support [NeZero D] {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (N : ℕ) {k : Fin D → ℤ} (hk : k ∉ bandFilterSupport N_B N b bstar jstar) :
    bandFilter B T N b bstar jstar k = 0 := by
  classical rw [bandFilter_def]; split_ifs with hcond
  · obtain ⟨h0, hrect⟩ := hcond
    have hrest : ∀ j : Fin (D - 1), j ≠ jstar →
        b j * (N_B j : ℤ) ≤ tailIntCoords k j ∧ tailIntCoords k j < (b j + 1) * (N_B j : ℤ) :=
      fun j hj ↦ hrect.elim
        (fun hrb ↦ (mem_bandTailFinset_iff.mp
          ((mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b _).mpr hrb)) j)
        (fun hrbs ↦ by simpa [← hb_eq j hj] using (mem_bandTailFinset_iff.mp
          ((mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB bstar _).mpr hrbs)) j)
    rw [bandBoundaryShift_def, bandSampleCount_eq_of_mul (hT jstar) (hB jstar),
      fwdDiff_shift_eq_zero_of_notMem_Icc N _ _ (fun hjs ↦
        hk (mem_bandFilterSupport_iff.mpr ⟨h0, hjs, hrest⟩)), zero_div]
  · rfl
private theorem sum_bandFilterSupport {N : ℕ} {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} (g : (Fin D → ℤ) → ℝ) :
    ∑ k ∈ bandFilterSupport N_B N b bstar jstar, g k = ∑ kface ∈ faceBandFinset N_B b jstar,
      ∑ kd ∈ Finset.Icc ((N_B jstar : ℤ) * bstar jstar - 1)
        ((N_B jstar : ℤ) * bstar jstar - 1 + (N : ℤ)),
        g (joinIntCoords 0 (Function.update kface jstar kd)) := by
  rw [bandFilterSupport, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_map _ _ _
  · intro kf₁ h₁ kf₂ h₂ hne; refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
    rw [Finset.mem_map] at hk₁ hk₂; obtain ⟨kd₁, _, rfl⟩ := hk₁; obtain ⟨kd₂, _, heq⟩ := hk₂
    have ht := congrArg tailIntCoords heq
    simp only [Function.Embedding.coeFn_mk, tailIntCoords_joinIntCoords] at ht
    refine hne (funext fun j ↦ ?_); by_cases hj : j = jstar
    · subst hj; exact (mem_faceBandFinset_iff.mp h₁).1.trans (mem_faceBandFinset_iff.mp h₂).1.symm
    · simpa [hj] using congrFun ht.symm j
private theorem bandFilter_joinIntCoords_update [NeZero D] {N : ℕ} {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩) (hNB_le : N + 1 ≤ N_B jstar)
    {kface : Fin (D - 1) → ℤ} (hkf : kface ∈ faceBandFinset N_B b jstar) {kd : ℤ}
    (hkd : kd ∈ Finset.Icc ((N_B jstar : ℤ) * bstar jstar - 1)
      ((N_B jstar : ℤ) * bstar jstar - 1 + (N : ℤ))) :
    bandFilter B T N b bstar jstar (joinIntCoords 0 (Function.update kface jstar kd)) =
      fwdDiffKernel N (kd - bandBoundaryShift B T bstar jstar) /
        (faceBandSamples B T jstar : ℝ) := by
  classical
  rw [Finset.mem_Icc] at hkd; obtain ⟨_, hr⟩ := mem_faceBandFinset_iff.mp hkf
  have h1 : (1 : ℤ) ≤ (N_B jstar : ℤ) := Nat.one_le_cast.mpr (hN_B jstar)
  have hNle : (N : ℤ) + 1 ≤ (N_B jstar : ℤ) := mod_cast hNB_le
  have hor : tailScaledVec T (Function.update kface jstar kd) ∈ rectBand B b ∨
      tailScaledVec T (Function.update kface jstar kd) ∈ rectBand B bstar := by
    by_cases hleft : kd = (N_B jstar : ℤ) * bstar jstar - 1
    · refine Or.inl ((mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB b _).mp ?_)
      rw [mem_bandTailFinset_iff]; intro j; by_cases hj : j = jstar
      · subst hj; subst hleft; rw [hbstar]; simp only [Function.update_self]
        exact ⟨by nlinarith, by nlinarith⟩
      · simpa [hj] using hr j hj
    · refine Or.inr ((mem_bandTailFinset_iff_tailScaledVec_mem_rectBand hT hB bstar _).mp ?_)
      rw [mem_bandTailFinset_iff]; intro j; by_cases hj : j = jstar
      · subst hj; simp only [Function.update_self]
        have : (N_B j : ℤ) * bstar j ≤ kd := by omega
        exact ⟨by linarith, by nlinarith⟩
      · simpa [hj, ← hb_eq j hj] using hr j hj
  simp only [bandFilter_def, headIntCoord_joinIntCoords, tailIntCoords_joinIntCoords, true_and,
    hor, ↓reduceIte, Function.update_self]
/-- Cross-face averaging identity for `⟪u, ψ_{b,b*}⟫` across `faceBandFinset N_B b jstar`. -/
theorem seqInner_bandFilter_eq_avg [NeZero D] {N : ℕ} {b bstar : Fin (D - 1) → ℤ}
    {jstar : Fin (D - 1)} (hbstar : bstar jstar = b jstar + 1)
    (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hNB_le : N + 1 ≤ N_B jstar) (u : (Fin D → ℤ) → ℝ) :
    seqInner u (bandFilter B T N b bstar jstar) = (1 / (faceBandSamples B T jstar : ℝ)) *
      ∑ kface ∈ faceBandFinset N_B b jstar,
        seqInner (fun kd : ℤ ↦ u (joinIntCoords 0 (Function.update kface jstar kd)))
          (fun kd : ℤ ↦ fwdDiffKernel N (kd - bandBoundaryShift B T bstar jstar)) := by
  rw [seqInner_eq_sum_of_support_subset u _ (bandFilterSupport N_B N b bstar jstar) fun k hk ↦
    bandFilter_eq_zero_of_notMem_support hb_eq hT hB N hk, sum_bandFilterSupport, Finset.mul_sum]
  have hshift : bandBoundaryShift B T bstar jstar = (N_B jstar : ℤ) * bstar jstar - 1 := by
    rw [bandBoundaryShift_def, bandSampleCount_eq_of_mul (hT jstar) (hB jstar)]
  refine Finset.sum_congr rfl fun kface hkf ↦ ?_
  rw [seqInner_eq_sum_of_support_subset _ _ (Finset.Icc ((N_B jstar : ℤ) * bstar jstar - 1)
    ((N_B jstar : ℤ) * bstar jstar - 1 + (N : ℤ))) (fun kd hkd ↦
      hshift ▸ fwdDiff_shift_eq_zero_of_notMem_Icc N _ kd hkd), Finset.mul_sum]
  exact Finset.sum_congr rfl fun kd hkd ↦ by
    rw [bandFilter_joinIntCoords_update hbstar hb_eq hT hN_B hB hNB_le hkf hkd]; ring
/-- Exact squared `ℓ²` norm
`∑ k, (bandFilter B T N b bstar jstar k)^2 = (2*N).choose N / N^{B*}`. -/
theorem sum_sq_bandFilter [NeZero D] {N : ℕ} {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1) (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hNB_le : N + 1 ≤ N_B jstar) :
    ∑ k ∈ bandFilterSupport N_B N b bstar jstar, (bandFilter B T N b bstar jstar k) ^ 2 =
      ((2 * N).choose N : ℝ) / (faceBandSamples B T jstar : ℝ) := by
  have hface := faceBandSamples_eq_prod_of_mul jstar hT hB
  have hpos : (0 : ℝ) < (faceBandSamples B T jstar : ℝ) :=
    hface ▸ mod_cast Finset.prod_pos fun j _ ↦ hN_B j
  have hshift : bandBoundaryShift B T bstar jstar = (N_B jstar : ℤ) * bstar jstar - 1 := by
    rw [bandBoundaryShift_def, bandSampleCount_eq_of_mul (hT jstar) (hB jstar)]
  have hinner : ∀ kface ∈ faceBandFinset N_B b jstar,
      ∑ kd ∈ Finset.Icc ((N_B jstar : ℤ) * bstar jstar - 1)
        ((N_B jstar : ℤ) * bstar jstar - 1 + (N : ℤ)),
        (bandFilter B T N b bstar jstar (joinIntCoords 0 (Function.update kface jstar kd))) ^ 2 =
          ((2 * N).choose N : ℝ) / (faceBandSamples B T jstar : ℝ) ^ 2 := fun kface hkf ↦ by
    rw [Finset.sum_congr (g := fun kd ↦ (fwdDiffKernel N
      (kd - ((N_B jstar : ℤ) * bstar jstar - 1))) ^ 2 / (faceBandSamples B T jstar : ℝ) ^ 2) rfl
      fun kd hkd ↦ by
        rw [bandFilter_joinIntCoords_update hbstar hb_eq hT hN_B hB hNB_le hkf hkd, hshift,
          div_pow], ← Finset.sum_div, sum_Icc_sq_fwdDiffKernel_sub]
  rw [sum_bandFilterSupport, Finset.sum_congr rfl hinner, Finset.sum_const, card_faceBandFinset,
    ← hface, nsmul_eq_mul]
  field_simp [hpos.ne']

end BandFilters

/-! ### 2. Filtered Gaussian Noise Laws and Sharp `erfc` Tail Bounds -/

private theorem two_mul_centralBinom_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * (2 * n).choose n < (2 * (n + 1)).choose (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : (2 * (k + 1 + 1)).choose (k + 1 + 1) =
      (2 * (k + 1) + 1).choose (k + 1) + (2 * (k + 1) + 1).choose (k + 1 + 1) := by
    rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by omega]; exact Nat.choose_succ_succ _ _
  have h2 : (2 * (k + 1) + 1).choose (k + 1) =
      (2 * (k + 1)).choose k + (2 * (k + 1)).choose (k + 1) := Nat.choose_succ_succ _ _
  have h3 : (2 * (k + 1) + 1).choose (k + 1 + 1) =
      (2 * (k + 1)).choose (k + 1) + (2 * (k + 1)).choose (k + 1 + 1) := Nat.choose_succ_succ _ _
  have hpos : 0 < (2 * (k + 1)).choose k := Nat.choose_pos (by omega)
  omega
/-- Exponential lower bound `2^N ≤ (2 * N).choose N` for all `N : ℕ`. -/
theorem two_pow_le_centralBinom (N : ℕ) : 2 ^ N ≤ (2 * N).choose N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn; · decide
    · have := two_mul_centralBinom_lt_succ hn; rw [pow_succ']; omega
/-- For `1 ≤ N`, the central binomial coefficient satisfies `2 ≤ (2 * N).choose N`. -/
theorem two_le_centralBinom {N : ℕ} (hN : 1 ≤ N) : 2 ≤ (2 * N).choose N :=
  (Nat.le_self_pow (Nat.ne_of_gt hN) 2).trans (two_pow_le_centralBinom N)
/-- Strict inequality `2^N < (2 * N).choose N` for every `N ≥ 2`. -/
theorem four_lt_centralBinom_of_two_le {N : ℕ} (hN : 2 ≤ N) : 2 ^ N < (2 * N).choose N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have := two_mul_centralBinom_lt_succ (show 1 ≤ k + 2 by omega); have := ih (by omega)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; omega

/-- Strict complementary-error-function bound `(2 / √π) * ∫_z^∞ e^{-t^2} dt < e^{-z^2}`
(`0 < z`). -/
theorem erfc_lt_exp_neg_sq {z : ℝ} (hz : 0 < z) :
    (2 / Real.sqrt Real.pi) * (∫ t in Set.Ici z, Real.exp (-(t ^ 2))) < Real.exp (-(z ^ 2)) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  rw [integral_Ici_eq_integral_Ioi]
  rcases le_or_gt z (1 / Real.sqrt Real.pi) with hz_le | hz_gt
  · have hsplit : (∫ t in Set.Ioc (0 : ℝ) z, Real.exp (-(t ^ 2))) +
        (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
        hint.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hz.le]; simpa using integral_gaussian_Ioi 1
    let g : ℝ → ℝ := fun u ↦
      (2 / Real.sqrt Real.pi) * (∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2))) + Real.exp (-(u ^ 2)) - 1
    have hgz : g z = Real.exp (-(z ^ 2)) -
        (2 / Real.sqrt Real.pi) * (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) := by
      simp only [g, intervalIntegral.integral_of_le hz.le]
      have : (2 / Real.sqrt Real.pi) * ((∫ t in Set.Ioc (0 : ℝ) z, Real.exp (-(t ^ 2))) +
          (∫ t in Set.Ioi z, Real.exp (-(t ^ 2)))) = 1 := by rw [hsplit]; field_simp [hsqrt_pos.ne']
      linarith
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt g (2 * Real.exp (-(u ^ 2)) * (1 / Real.sqrt Real.pi - u)) u := fun u ↦ by
      have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2))) := by fun_prop
      have hd1 := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
        (hcont.stronglyMeasurableAtFilter volume (nhds u)) hcont.continuousAt).const_mul
        (2 / Real.sqrt Real.pi)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)))
          (Real.exp (-(u ^ 2)) * (-(2 * u))) u := by simpa using ((hasDerivAt_pow 2 u).neg).exp
      convert (hd1.add hd2).sub_const 1 using 1; ring
    obtain ⟨c, ⟨_, hcz⟩, hslope⟩ := exists_hasDerivAt_eq_slope g _ hz
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hg_deriv u)
    have hc_pos := mul_pos (mul_pos two_pos (Real.exp_pos (-(c ^ 2))))
      (show 0 < 1 / Real.sqrt Real.pi - c by linarith)
    rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hslope
    have := mul_pos hc_pos hz; rw [hslope, div_mul_cancel₀ _ hz.ne'] at this; linarith
  · let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-(t ^ 2))
    have hFd : ∀ t ∈ Set.Ici z, HasDerivAt F (t * Real.exp (-(t ^ 2))) t := fun t _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)))
          (Real.exp (-(t ^ 2)) * (-(2 * t))) t := by simpa using ((hasDerivAt_pow 2 t).neg).exp
      convert hd.const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hFnn : ∀ t ∈ Set.Ioi z, 0 ≤ t * Real.exp (-(t ^ 2)) :=
      fun t ht ↦ mul_nonneg (hz.trans ht).le (Real.exp_nonneg _)
    have hFlim : Tendsto F atTop (nhds 0) := by
      simpa [F] using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))).const_mul (-(1 / 2 : ℝ))
    have h_imp : ∫ t in Set.Ioi z, t * Real.exp (-(t ^ 2)) = Real.exp (-(z ^ 2)) / 2 := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hFd hFnn hFlim]; simp [F]; ring
    have hle : ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) ≤
        ∫ t in Set.Ioi z, (1 / z) * (t * Real.exp (-(t ^ 2))) :=
      setIntegral_mono_on hint.integrableOn
        ((integrableOn_Ioi_deriv_of_nonneg' hFd hFnn hFlim).const_mul (1 / z)) measurableSet_Ioi
        fun t ht ↦ by
          have h1 : (1 : ℝ) ≤ t / z := (le_div_iff₀ hz).mpr (by linarith [ht.out])
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(t ^ 2)))
          linarith [show (t / z) * Real.exp (-(t ^ 2)) = (1 / z) * (t * Real.exp (-(t ^ 2)))
            by ring]
    rw [integral_const_mul, h_imp] at hle
    calc (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi z, Real.exp (-(t ^ 2))
        ≤ (2 / Real.sqrt Real.pi) * ((1 / z) * (Real.exp (-(z ^ 2)) / 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.exp (-(z ^ 2)) / (z * Real.sqrt Real.pi) := by field_simp [hz.ne', hsqrt_pos.ne']
      _ < Real.exp (-(z ^ 2)) := div_lt_self (Real.exp_pos _) ((div_lt_iff₀ hsqrt_pos).mp hz_gt)

section GaussianTailBounds
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {v : ℝ≥0}

private theorem measureReal_abs_ge_eq_erfc {X : Ω₀ → ℝ} (hX : HasLaw X (gaussianReal 0 v) P)
    (hv : v ≠ 0) {u : ℝ} (hu : 0 < u) : P.real {ω | u ≤ |X ω|} = (2 / Real.sqrt Real.pi) *
      ∫ t in Set.Ici (u / (Real.sqrt (v : ℝ) * Real.sqrt 2)), Real.exp (-(t ^ 2)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let s : ℝ := Real.sqrt (v : ℝ) * Real.sqrt 2
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr two_pos)
  let w : ℝ := u / s
  have hY : HasLaw (fun ω ↦ X ω * s⁻¹) (gaussianReal 0 (2⁻¹ : ℝ≥0)) P := by
    convert gaussianReal_mul_const hX s⁻¹ using 2; · ring
    · ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_inv, NNReal.coe_ofNat, s]
      rw [inv_pow, mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt two_pos.le]
      field_simp [hv_pos.ne']
  have hev : {ω | u ≤ |X ω|} = {ω | w ≤ |X ω * s⁻¹|} := by
    ext ω; simp only [Set.mem_ofPred_eq, w, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
      div_eq_mul_inv, mul_le_mul_iff_left₀ (inv_pos.mpr hs_pos)]
  rw [hev, hY.measureReal_eq (isClosed_le continuous_const continuous_abs |>.measurableSet),
    measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 _))]
  have hset : {x : ℝ | w ≤ |x|} = Set.Iic (-w) ∪ Set.Ici w := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Set.Iic (-w)) (Set.Ici w) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at hx1 hx2; linarith [div_pos hu hs_pos]
  have hint := integrable_gaussianPDFReal 0 (2⁻¹ : ℝ≥0)
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hneg : ∫ t in Set.Iic (-w), gaussianPDFReal 0 (2⁻¹ : ℝ≥0) t =
      ∫ t in Set.Ici w, gaussianPDFReal 0 (2⁻¹ : ℝ≥0) t := by
    rw [← integral_comp_neg_Ioi, ← integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by simp [gaussianPDFReal_def]
  rw [hneg, ← two_mul]; simp_rw [show ∀ t : ℝ, gaussianPDFReal 0 (2⁻¹ : ℝ≥0) t =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(t ^ 2)) from fun t ↦ by
    rw [gaussianPDFReal]; simp [show (2 : ℝ) * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring],
    integral_const_mul, ← mul_assoc, ← div_eq_mul_inv]; rfl
/-- Two-sided Gaussian tail upper bound `P.real {ω | u ≤ |X ω|} < exp (-(u / (√v * √2))^2)`. -/
theorem measureReal_abs_ge_lt_exp_of_hasLaw_gaussianReal {X : Ω₀ → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |X ω|} < Real.exp (-((u / (Real.sqrt (v : ℝ) * Real.sqrt 2)) ^ 2)) := by
  rw [measureReal_abs_ge_eq_erfc hX hv hu]
  exact erfc_lt_exp_neg_sq (div_pos hu (mul_pos
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))) (Real.sqrt_pos.mpr two_pos)))
/-- Complementary strict lower bound `1 - exp (-(u / (√v * √2))^2) < P.real {ω | |X ω| < u}`. -/
theorem measureReal_abs_lt_gt_one_sub_exp_of_hasLaw_gaussianReal {X : Ω₀ → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) {u : ℝ} (hu : 0 < u) :
    1 - Real.exp (-((u / (Real.sqrt (v : ℝ) * Real.sqrt 2)) ^ 2)) < P.real {ω | |X ω| < u} := by
  have hm_ge := isClosed_le (continuous_const (y := u)) continuous_abs |>.measurableSet
  have hlt := measureReal_abs_ge_lt_exp_of_hasLaw_gaussianReal hX hv hu
  rw [hX.measureReal_eq hm_ge] at hlt
  rw [hX.measureReal_eq (isOpen_lt continuous_abs continuous_const |>.measurableSet),
    show {x : ℝ | |x| < u} = {x : ℝ | u ≤ |x|}ᶜ by ext x; simp [not_le], measureReal_compl hm_ge]
  linarith [show (gaussianReal 0 v).real Set.univ = 1 by simp [measureReal_def]]
/-- Degenerate (`v = 0`) companion: `P.real {ω | |X ω| < u} = 1` for `0 < u`. -/
theorem measureReal_abs_lt_eq_one_of_hasLaw_gaussianReal_zero {X : Ω₀ → ℝ}
    (hX : HasLaw X (gaussianReal 0 0) P) {u : ℝ} (hu : 0 < u) :
    P.real {ω | |X ω| < u} = 1 := by
  rw [hX.measureReal_eq (isOpen_lt continuous_abs continuous_const |>.measurableSet)]; simp [hu]
/-- Elementary two-sided Gaussian tail lower bound on `[z, z + z⁻¹]` for `v ≠ 0` and `0 < u`. -/
theorem exp_div_le_measureReal_abs_ge_of_hasLaw_gaussianReal {X : Ω₀ → ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) {u : ℝ} (hu : 0 < u) :
    (2 / (Real.sqrt (2 * Real.pi) * (u / Real.sqrt (v : ℝ)))) *
        Real.exp (-((u / Real.sqrt (v : ℝ) + Real.sqrt (v : ℝ) / u) ^ 2) / 2) ≤
      P.real {ω | u ≤ |X ω|} := by
  have hsv : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let w : ℝ := u / (Real.sqrt (v : ℝ) * Real.sqrt 2)
  have hw_pos : 0 < w := div_pos hu (mul_pos hsv hs2)
  rw [measureReal_abs_ge_eq_erfc hX hv hu]
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hsub : ∫ t in Set.Icc w (w + (2 * w)⁻¹), Real.exp (-(t ^ 2)) ≤
      ∫ t in Set.Ici w, Real.exp (-(t ^ 2)) :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall fun _ ht ↦ ht.1)
  have hc_le := setIntegral_ge_of_const_le_real (s := Set.Icc w (w + (2 * w)⁻¹)) measurableSet_Icc
    measure_Icc_lt_top.ne (fun t ht ↦ Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀
      (hw_pos.le.trans ht.1) ht.2 2))) hint.integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith [inv_pos.mpr (mul_pos two_pos hw_pos)]),
    add_sub_cancel_left, show (w + (2 * w)⁻¹) ^ 2 =
      (u / Real.sqrt (v : ℝ) + Real.sqrt (v : ℝ) / u) ^ 2 / 2 by
      dsimp only [w]; field_simp [hsv.ne', hs2.ne', hu.ne']; rw [Real.sq_sqrt two_pos.le]; ring]
    at hc_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc_le.trans hsub) (by positivity))
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_mul two_pos.le, show -((u / Real.sqrt (v : ℝ) + Real.sqrt (v : ℝ) / u) ^ 2 / 2) =
    -((u / Real.sqrt (v : ℝ) + Real.sqrt (v : ℝ) / u) ^ 2) / 2 by ring]
  dsimp only [w]; field_simp [hpi.ne', hsv.ne', hs2.ne', hu.ne', hw_pos.ne']
  rw [Real.sq_sqrt two_pos.le]

end GaussianTailBounds

section GaussianNoise
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {v : ℝ≥0}

/-- Any finite linear combination `∑ i ∈ s, η i ω * ψ i` of i.i.d. `gaussianReal 0 v` variables
has law `gaussianReal 0 ((∑ i ∈ s, ψ i ^ 2) * v)`. -/
theorem hasLaw_finset_sum_mul_gaussianReal {ι : Type*} {η : ι → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ i : ι, HasLaw (η i) (gaussianReal 0 v) P) (s : Finset ι) (ψ : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, η i ω * ψ i) (gaussianReal 0
      (NNReal.mk (∑ i ∈ s, ψ i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v)) P := by
  classical
  let ξ : ι → Ω₀ → ℝ := fun i ω ↦ η i ω * ψ i
  have hξ_law : ∀ i : ι, HasLaw (ξ i) (gaussianReal 0 (NNReal.mk (ψ i ^ 2) (sq_nonneg _) * v)) P :=
    fun i ↦ by simpa [ξ] using gaussianReal_mul_const (hη i) (ψ i)
  have hξ_indep : iIndepFun ξ P :=
    h_indep.comp (fun i x ↦ x * ψ i) (fun _ ↦ measurable_id.mul_const _)
  induction s using Finset.induction_on with
  | empty => exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  | @insert a s ha ih =>
    have hind0 := hξ_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hξ_law i).aemeasurable) ha
    have hind : IndepFun (fun ω ↦ ∑ i ∈ s, ξ i ω) (ξ a) P := by
      rwa [show (∑ j ∈ s, ξ j) = fun ω ↦ ∑ i ∈ s, ξ i ω by ext ω; simp] at hind0
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind.symm (hξ_law a) ih
    have hsum_eq : ((ξ a + fun ω ↦ ∑ i ∈ s, ξ i ω) : Ω₀ → ℝ) =
        fun ω ↦ ∑ i ∈ insert a s, η i ω * ψ i := by ext ω; simp [ξ, Finset.sum_insert ha]
    rw [hsum_eq, zero_add, show NNReal.mk (ψ a ^ 2) (sq_nonneg _) * v +
        NNReal.mk (∑ i ∈ s, ψ i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v =
        NNReal.mk (∑ i ∈ insert a s, ψ i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v by
      ext; simp [Finset.sum_insert ha, add_mul]] at hmap
    exact ⟨by simpa [← hsum_eq] using (hξ_law a).aemeasurable.add ih.aemeasurable, hmap⟩
/-- Exact `gaussianReal` law of `seqInner (fun i ↦ η i ω) ψ` for any finitely supported `ψ`. -/
theorem hasLaw_seqInner_gaussianReal {ι : Type*} {η : ι → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ i : ι, HasLaw (η i) (gaussianReal 0 v) P) (s : Finset ι) {ψ : ι → ℝ}
    (hψ : ∀ i, i ∉ s → ψ i = 0) :
    HasLaw (fun ω ↦ seqInner (fun i ↦ η i ω) ψ) (gaussianReal 0
      (NNReal.mk (∑ i ∈ s, ψ i ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v)) P := by
  rw [show (fun ω ↦ seqInner (fun i ↦ η i ω) ψ) = fun ω ↦ ∑ i ∈ s, η i ω * ψ i from
    funext fun _ ↦ seqInner_eq_sum_of_support_subset _ ψ s hψ]
  exact hasLaw_finset_sum_mul_gaussianReal h_indep hη s ψ
/-- Exact `gaussianReal` law of `⟪η, ψ_{b,m}⟫` with variance `((2 * N).choose N / N^B) * v`. -/
theorem hasLaw_seqInner_foldFilter {D : ℕ} [NeZero D] {η : (Fin D → ℤ) → Ω₀ → ℝ}
    (h_indep : iIndepFun η P) (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 v) P)
    {B : ℝ} {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ}
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (N : ℕ) (b : Fin (D - 1) → ℤ) (m : ℤ) :
    HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (foldFilter B T N b m))
      (gaussianReal 0 ((((2 * N).choose N : ℝ≥0) / (totalBandSamples B T : ℝ≥0)) * v)) P := by
  convert hasLaw_seqInner_gaussianReal h_indep hη (foldFilterSupport N_B N b m)
    (fun k hk ↦ foldFilter_eq_zero_of_notMem_support hT hB N b m hk) using 2
  congr 1; ext; simpa using (sum_sq_foldFilter hT hN_B hB N b m).symm
/-- Exact `gaussianReal` law of `⟪η, ψ_{b,b*}⟫` with variance `((2 * N).choose N / N^{B*}) * v`. -/
theorem hasLaw_seqInner_bandFilter {D : ℕ} [NeZero D] {η : (Fin D → ℤ) → Ω₀ → ℝ}
    (h_indep : iIndepFun η P) (hη : ∀ k : Fin D → ℤ, HasLaw (η k) (gaussianReal 0 v) P)
    {B : ℝ} {T : Fin D → ℝ} {N_B : Fin (D - 1) → ℕ} {N : ℕ}
    {b bstar : Fin (D - 1) → ℤ} {jstar : Fin (D - 1)}
    (hbstar : bstar jstar = b jstar + 1) (hb_eq : ∀ j : Fin (D - 1), j ≠ jstar → b j = bstar j)
    (hT : ∀ j : Fin (D - 1), 0 < T ⟨j.1 + 1, by omega⟩) (hN_B : ∀ j : Fin (D - 1), 1 ≤ N_B j)
    (hB : ∀ j : Fin (D - 1), B = (N_B j : ℝ) * T ⟨j.1 + 1, by omega⟩)
    (hNB_le : N + 1 ≤ N_B jstar) :
    HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (bandFilter B T N b bstar jstar))
      (gaussianReal 0 ((((2 * N).choose N : ℝ≥0) / (faceBandSamples B T jstar : ℝ≥0)) * v)) P := by
  convert hasLaw_seqInner_gaussianReal h_indep hη (bandFilterSupport N_B N b bstar jstar)
    (fun k hk ↦ bandFilter_eq_zero_of_notMem_support hb_eq hT hB N hk) using 2
  congr 1; ext; simpa using (sum_sq_bandFilter hbstar hb_eq hT hN_B hB hNB_le).symm
/-- Exact `gaussianReal` law of the 1D `N`-th order finite-difference filter `k ↦ Δ^N[k - m]`. -/
theorem hasLaw_seqInner_fwdDiff1D {η : ℤ → Ω₀ → ℝ} (h_indep : iIndepFun η P)
    (hη : ∀ k : ℤ, HasLaw (η k) (gaussianReal 0 v) P) (N : ℕ) (m : ℤ) :
    HasLaw (fun ω ↦ seqInner (fun k ↦ η k ω) (fun k ↦ fwdDiffKernel N (k - m)))
      (gaussianReal 0 (((2 * N).choose N : ℝ≥0) * v)) P := by
  convert hasLaw_seqInner_gaussianReal h_indep hη (Finset.Icc m (m + (N : ℤ)))
    (fwdDiff_shift_eq_zero_of_notMem_Icc N m) using 2
  congr 1; ext; simpa using (sum_Icc_sq_fwdDiffKernel_sub N m).symm

/-! ### 3. Joint Symmetric-Slab Bound via Royen's Gaussian Correlation Inequality -/

/-- Joint symmetric-slab probability lower bound for finitely many finitely-supported linear
filters applied to i.i.d. `gaussianReal 0 v` lattice noise, via Royen's Gaussian correlation
inequality (`PaperLib.Probability.GaussianCorrelation.Royen`). -/
theorem measureReal_iInter_seqInner_lt_ge_prod {ι κ : Type*} {η : ι → Ω₀ → ℝ}
    (h_indep : iIndepFun η P) (hη : ∀ i : ι, HasLaw (η i) (gaussianReal 0 v) P)
    (J : Finset κ) (ψ : κ → ι → ℝ) (supp : κ → Finset ι) (τ : κ → ℝ)
    (hsupp : ∀ j ∈ J, ∀ i, i ∉ supp j → ψ j i = 0) :
    ∏ j ∈ J, P.real {ω | |seqInner (fun i ↦ η i ω) (ψ j)| < τ j} ≤
      P.real (⋂ j ∈ J, {ω | |seqInner (fun i ↦ η i ω) (ψ j)| < τ j}) := by
  classical
  let S : Finset ι := J.biUnion supp
  let X : Ω₀ → EuclideanSpace ℝ S := fun ω ↦ WithLp.toLp 2 (fun i : S ↦ η i.1 ω)
  have hX : HasGaussianLaw X P :=
    (iIndepFun.hasGaussianLaw (fun i : S ↦ (hη i.1).hasGaussianLaw) (h_indep.restrict S)).toLp_pi 2
  have hmean : ∫ ω, X ω ∂P = 0 := by
    ext i; have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX.integrable
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.zero_apply] at hproj ⊢
    rw [← hproj]; simpa [X] using (hη i.1).integral_eq
  let L : κ → EuclideanSpace ℝ S →L[ℝ] ℝ :=
    fun j ↦ ∑ i : S, ψ j i.1 • EuclideanSpace.proj (𝕜 := ℝ) i
  let K : κ → Set (EuclideanSpace ℝ S) := fun j ↦ L j ⁻¹' Set.Ioo (-τ j) (τ j)
  have hpre : ∀ j ∈ J, {ω | |seqInner (fun i ↦ η i ω) (ψ j)| < τ j} = X ⁻¹' K j := fun j hj ↦ by
    ext ω; have hsub : supp j ⊆ S := Finset.subset_biUnion_of_mem supp hj
    have hseq : seqInner (fun i ↦ η i ω) (ψ j) = L j (X ω) := by
      rw [seqInner_eq_sum_of_support_subset _ (ψ j) S
        (fun i hi ↦ hsupp j hj i fun his ↦ hi (hsub his))]
      simp only [L, X, sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
        mul_comm (ψ j _)]
      exact (Finset.sum_coe_sort S (fun i ↦ η i ω * ψ j i)).symm
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, K, Set.mem_Ioo, hseq, abs_lt]
  have hle_real := ENNReal.toReal_mono (measure_ne_top P _)
    (hX.measure_finset_prod_le_iInter_of_convex_symmetric hmean J
      (fun j _ ↦ (isOpen_Ioo.preimage (L j).continuous).measurableSet)
      (fun j _ ↦ (convex_Ioo (-τ j) (τ j)).linear_preimage (L j).toLinearMap)
      (fun j _ x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Ioo, map_neg] at hx ⊢
        exact ⟨by linarith, by linarith⟩))
  rw [ENNReal.toReal_prod] at hle_real
  rw [Finset.prod_congr rfl fun j hj ↦ by rw [hpre j hj, measureReal_def],
    show (⋂ j ∈ J, {ω | |seqInner (fun i ↦ η i ω) (ψ j)| < τ j}) = X ⁻¹' (⋂ j ∈ J, K j) by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun j hj ↦ by simpa using Set.ext_iff.mp (hpre j hj) ω,
    measureReal_def]
  exact hle_real

end GaussianNoise
end Papers.arxiv_2209_06426
