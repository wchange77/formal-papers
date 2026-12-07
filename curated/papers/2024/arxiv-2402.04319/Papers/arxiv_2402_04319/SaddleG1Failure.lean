module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saied Zarrinmehr, Ergun Akleman, Jianer
   Chen, "A Modified de Casteljau Subdivision that Supports Smooth Stitching with Hierarchically
   Organized Bicubic Bezier Patches", arXiv:2402.04319 (v1), https://arxiv.org/abs/2402.04319.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04319.SaddleFailure
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-Depth Non-`G^1` Limit Failure and Single-Corner `C^0` Failure on `saddlePatch`

This module completes the `saddlePatch` counterexamples from Zarrinmehr, Akleman, and Chen
(`arXiv:2402.04319v1`). Building on `SaddleFailure`, it refutes `G^1` surface smoothness and
tangent-plane differentiability of iterated full `MDC` around `(1/2, 1/2, 0)` across all finite
depths `d : ℕ` and on the exact self-similar `λ = 1/2` limit grids, and confirms that modifying
only a single level-1 corner breaks `C^0` continuity across internal quadrant seams. All results
hold under standard Lean axioms.

## Main declarations

* `fullMDC_refutes_G1_on_saddlePatch`: establishes non-collinear normals on `saddleLimitBL` and
  `saddleLimitBR`, explicit `O(2⁻ᵈ)` convergence of outer points `(1, 1)` and `4^(d+1)`-scaled
  normals at every depth `d : ℕ`, uniform `sin² θ` lower bounds (`1/100` across `BL`/`BR` and
  `1/200` within `TR` between `(1, 1)` and `(0, 0)`), and impossibility of linear tangent-plane
  approximation around `(1/2, 1/2, 0)`.
* `singleCornerOnlyMDC_fails_C0`: confirms `article.tex:496–498` by proving `AdjacentSameDirC0`
  fails between `singleCornerMDCSubpatch saddlePatch` and `mdcSubpatchQuadrant saddlePatch 1 0`.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

private lemma noncollinear_of_crossProduct_ne_zero {a b : Fin 3 → ℝ} (h : crossProduct a b ≠ 0) :
    ∀ c : ℝ, a ≠ c • b := by
  intro c hca
  apply h
  rw [hca]
  ext k
  fin_cases k <;> simp

/-! ### 1. Full-`MDC` Non-`G^1` Conical Singularity at `(1/2, 1/2)` -/

section SaddleG1Failure

/-- Unnormalized limit surface normal at `(1, 1)` of the bottom-left self-similar sector
`saddleLimitBL`. -/
noncomputable abbrev limNormalBL : Fin 3 → ℝ :=
  crossProduct (bicubicPatchDu saddleLimitBL 1 1) (bicubicPatchDv saddleLimitBL 1 1)

/-- Unnormalized limit surface normal at `(1, 1)` of the bottom-right self-similar sector
`saddleLimitBR`. -/
noncomputable abbrev limNormalBR : Fin 3 → ℝ :=
  -crossProduct (bicubicPatchDu saddleLimitBR 1 1) (bicubicPatchDv saddleLimitBR 1 1)

/-- Full `MDC` produces a non-`G^1` conical singularity at `(1/2, 1/2, 0)` on `saddlePatch`:
(1) the limit normals `nLimBL` and `nLimBR` on adjacent `λ = 1/2` self-similar sectors are
explicitly non-collinear; (2) for every depth `d : ℕ`, the outer corner evaluation points `(1, 1)`
of `saddleCornerBL d`, `saddleCornerBR d`, and `saddleCornerTR d` converge within `(1/2)^d` of the
shared vertex `(1/2, 1/2, 0)` (where `saddleCornerTR d` has vertical scaled normal `(0, 0, 1)`),
while the `4^(d+1)`-scaled normals converge within `(15/2)(1/2)^d` to `nLimBL` and `nLimBR` and
keep the squared sine of the normal angle bounded below uniformly by `1/100` across `BL`/`BR`
and `1/200` within `TR` between `(1, 1)` and `(0, 0)`; and (3) no linear tangent plane
`z = a(x - 1/2) + b(y - 1/2)` approximates the axial and diagonal secants of `saddleCornerTR d`
around `(1/2, 1/2, 0)` to order `o(2^{-(d+1)})`. -/
theorem fullMDC_refutes_G1_on_saddlePatch :
    (limNormalBL = ![157 / 2520, 157 / 2520, 1] ∧
     limNormalBR = ![157 / 2520, -157 / 2520, 1] ∧
     crossProduct limNormalBL limNormalBR = ![157 / 1260, 0, -24649 / 3175200] ∧
     crossProduct limNormalBL limNormalBR ≠ 0 ∧ (∀ c : ℝ, limNormalBL ≠ c • limNormalBR)) ∧
    (∀ d : ℕ,
      let nTR0 := crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
        (bicubicPatchDv (saddleCornerTR d) 0 0)
      let nTR1 := crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
        (bicubicPatchDv (saddleCornerTR d) 1 1)
      let nBL := crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
        (bicubicPatchDv (saddleCornerBL d) 1 1)
      let nBR := crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
        (bicubicPatchDv (saddleCornerBR d) 1 1)
      bicubicPatchEval (saddleCornerTR d) 0 0 = ![1 / 2, 1 / 2, 0] ∧
      (∀ k : Fin 3,
        |bicubicPatchEval (saddleCornerBL d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerBR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerTR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d) ∧
      (4 : ℝ) ^ (d + 1) • nTR0 = ![0, 0, 1] ∧
      (157 / 2520 : ℝ) ≤ ((4 : ℝ) ^ (d + 1) • nBL) 0 ∧
      (157 / 1260 : ℝ) ≤ |((16 : ℝ) ^ (d + 1) • crossProduct nBL nBR) 0| ∧
      (∀ k : Fin 3,
        |((4 : ℝ) ^ (d + 1) • nBL - limNormalBL) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d ∧
        |(-(4 : ℝ) ^ (d + 1) • nBR - limNormalBR) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d) ∧
      (1 / 100 : ℝ) * (∑ k : Fin 3, nBL k ^ 2) * (∑ k : Fin 3, nBR k ^ 2) ≤
        ∑ k : Fin 3, crossProduct nBL nBR k ^ 2 ∧
      (1 / 200 : ℝ) * (∑ k : Fin 3, nTR1 k ^ 2) * (∑ k : Fin 3, nTR0 k ^ 2) ≤
        ∑ k : Fin 3, crossProduct nTR1 nTR0 k ^ 2 ∧
      crossProduct nBL nBR ≠ 0 ∧ (∀ c : ℝ, nBL ≠ c • nBR)) ∧
    (∀ (d : ℕ) (a b : ℝ),
      let px := bicubicPatchEval (saddleCornerTR d) 1 0
      let py := bicubicPatchEval (saddleCornerTR d) 0 1
      let pxy := bicubicPatchEval (saddleCornerTR d) 1 1
      (461 / 3780 : ℝ) ≤ (2 : ℝ) ^ (d + 1) *
        (|px 2 - (a * (px 0 - 1 / 2) + b * (px 1 - 1 / 2))| +
         |py 2 - (a * (py 0 - 1 / 2) + b * (py 1 - 1 / 2))| +
         |pxy 2 - (a * (pxy 0 - 1 / 2) + b * (pxy 1 - 1 / 2))|)) := by
  have hdu_one : ∀ P : Fin 4 → Fin 4 → (Fin 3 → ℝ),
      bicubicPatchDu P 1 1 = (3 : ℝ) • (P 3 3 - P 2 3) := fun P ↦ by
    rw [bicubicPatchDu_one]
    simp only [Fin.sum_univ_four, cubicBernstein_at_one, ↓reduceIte, Fin.reduceEq, zero_smul,
      zero_add, one_smul]
  have hdv_one : ∀ P : Fin 4 → Fin 4 → (Fin 3 → ℝ),
      bicubicPatchDv P 1 1 = (3 : ℝ) • (P 3 3 - P 3 2) := fun P ↦ by
    rw [bicubicPatchDv_one]
    simp only [Fin.sum_univ_four, cubicBernstein_at_one, ↓reduceIte, Fin.reduceEq, zero_smul,
      zero_add, one_smul]
  have hlim :
      let nLimBL := crossProduct (bicubicPatchDu saddleLimitBL 1 1)
        (bicubicPatchDv saddleLimitBL 1 1)
      let nLimBR := -crossProduct (bicubicPatchDu saddleLimitBR 1 1)
        (bicubicPatchDv saddleLimitBR 1 1)
      nLimBL = ![157 / 2520, 157 / 2520, 1] ∧
      nLimBR = ![157 / 2520, -157 / 2520, 1] ∧
      crossProduct nLimBL nLimBR = ![157 / 1260, 0, -24649 / 3175200] ∧
      crossProduct nLimBL nLimBR ≠ 0 ∧ (∀ c : ℝ, nLimBL ≠ c • nLimBR) := by
    have hduBL : bicubicPatchDu saddleLimitBL 1 1 = ![-1, 0, 157 / 2520] := by
      rw [hdu_one]; ext k; fin_cases k <;> simp [saddleLimitGrid_apply] <;> norm_num
    have hdvBL : bicubicPatchDv saddleLimitBL 1 1 = ![0, -1, 157 / 2520] := by
      rw [hdv_one]; ext k; fin_cases k <;> simp [saddleLimitGrid_apply] <;> norm_num
    have hduBR : bicubicPatchDu saddleLimitBR 1 1 = ![1, 0, -157 / 2520] := by
      rw [hdu_one]; ext k; fin_cases k <;> simp [saddleLimitGrid_apply] <;> norm_num
    have hdvBR : bicubicPatchDv saddleLimitBR 1 1 = ![0, -1, -157 / 2520] := by
      rw [hdv_one]; ext k; fin_cases k <;> simp [saddleLimitGrid_apply] <;> norm_num
    have hn1 : crossProduct (bicubicPatchDu saddleLimitBL 1 1)
        (bicubicPatchDv saddleLimitBL 1 1) = ![157 / 2520, 157 / 2520, 1] := by
      rw [hduBL, hdvBL, cross_apply]; ext k; fin_cases k <;> norm_num
    have hn2 : -crossProduct (bicubicPatchDu saddleLimitBR 1 1)
        (bicubicPatchDv saddleLimitBR 1 1) = ![157 / 2520, -157 / 2520, 1] := by
      rw [hduBR, hdvBR, cross_apply]; ext k; fin_cases k <;> norm_num
    have hcr : crossProduct ![157 / 2520, 157 / 2520, (1 : ℝ)]
        ![157 / 2520, -157 / 2520, 1] = ![157 / 1260, 0, -24649 / 3175200] := by
      rw [cross_apply]; ext k; fin_cases k <;> norm_num
    have hne : crossProduct ![157 / 2520, 157 / 2520, (1 : ℝ)]
        ![157 / 2520, -157 / 2520, 1] ≠ 0 := by
      rw [hcr]; intro h0; have := congrFun h0 0; norm_num at this
    refine ⟨hn1, hn2, ?_, ?_, ?_⟩
    · rw [hn1, hn2, hcr]
    · rw [hn1, hn2]; exact hne
    · rw [hn1, hn2]; exact noncollinear_of_crossProduct_ne_zero hne
  have hdepth : ∀ d : ℕ,
      let nTR0 := crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
        (bicubicPatchDv (saddleCornerTR d) 0 0)
      let nTR1 := crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
        (bicubicPatchDv (saddleCornerTR d) 1 1)
      let nBL := crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
        (bicubicPatchDv (saddleCornerBL d) 1 1)
      let nBR := crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
        (bicubicPatchDv (saddleCornerBR d) 1 1)
      bicubicPatchEval (saddleCornerTR d) 0 0 = ![1 / 2, 1 / 2, 0] ∧
      (∀ k : Fin 3,
        |bicubicPatchEval (saddleCornerBL d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerBR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerTR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d) ∧
      (4 : ℝ) ^ (d + 1) • nTR0 = ![0, 0, 1] ∧
      (157 / 2520 : ℝ) ≤ ((4 : ℝ) ^ (d + 1) • nBL) 0 ∧
      (157 / 1260 : ℝ) ≤ |((16 : ℝ) ^ (d + 1) • crossProduct nBL nBR) 0| ∧
      (∀ k : Fin 3,
        |((4 : ℝ) ^ (d + 1) • nBL - crossProduct (bicubicPatchDu saddleLimitBL 1 1)
          (bicubicPatchDv saddleLimitBL 1 1)) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d ∧
        |(-(4 : ℝ) ^ (d + 1) • nBR - (-crossProduct (bicubicPatchDu saddleLimitBR 1 1)
          (bicubicPatchDv saddleLimitBR 1 1))) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d) ∧
      (1 / 100 : ℝ) * (∑ k : Fin 3, nBL k ^ 2) * (∑ k : Fin 3, nBR k ^ 2) ≤
        ∑ k : Fin 3, crossProduct nBL nBR k ^ 2 ∧
      (1 / 200 : ℝ) * (∑ k : Fin 3, nTR1 k ^ 2) * (∑ k : Fin 3, nTR0 k ^ 2) ≤
        ∑ k : Fin 3, crossProduct nTR1 nTR0 k ^ 2 ∧
      crossProduct nBL nBR ≠ 0 ∧ (∀ c : ℝ, nBL ≠ c • nBR) := by
    intro d
    let s : ℝ := (2 : ℝ) ^ (d + 1)
    let α : ℝ := 3 * (s * (saddleCornerTR d 3 3 2 - saddleCornerTR d 2 3 2))
    have hspos : 0 < s := by positivity
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hpow4 : (4 : ℝ) ^ (d + 1) = s ^ 2 := by
      dsimp only [s]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
    have hpow16 : (16 : ℝ) ^ (d + 1) = s ^ 4 := by
      dsimp only [s]; rw [show (16 : ℝ) = 2 ^ 4 by norm_num, pow_right_comm]
    have hpos : (157 / 2520 : ℝ) ≤ α := saddleCornerTR_outer_slope_ge d
    have hbd_α : |α - 157 / 2520| ≤ (15 / 2 : ℝ) * (1 / 2 : ℝ) ^ d :=
      saddleCornerTR_outer_slope_bound d
    have hz32 : saddleCornerTR d 3 2 2 = saddleCornerTR d 2 3 2 := saddleCornerTR_z_symm d 2 3
    have hx33 := (saddleCornerTR_xy d 3 3).1
    have hy33 := (saddleCornerTR_xy d 3 3).2
    have hx23 := (saddleCornerTR_xy d 2 3).1
    have hy23 := (saddleCornerTR_xy d 2 3).2
    have hx32 := (saddleCornerTR_xy d 3 2).1
    have hy32 := (saddleCornerTR_xy d 3 2).2
    have htr00 : bicubicPatchEval (saddleCornerTR d) 0 0 = ![1 / 2, 1 / 2, 0] := by
      rw [bicubicPatchEval_zero_zero]; exact (fullMDC_saddle_conical_spike_all_depths d).2.2.2.1
    have htr_pt : ∀ k : Fin 3,
        |bicubicPatchEval (saddleCornerTR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d := by
      intro k
      rw [bicubicPatchEval_one_one]
      have hs_inv : s⁻¹ ≤ (1 / 2 : ℝ) ^ d := by
        dsimp only [s]
        rw [inv_eq_one_div, one_div, ← inv_pow, inv_eq_one_div, pow_succ]
        have hh : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
        linarith
      fin_cases k
      · change |saddleCornerTR d 3 3 0 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
        rw [hx33]
        norm_num
        exact hs_inv
      · change |saddleCornerTR d 3 3 1 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
        rw [hy33]
        norm_num
        exact hs_inv
      · change |saddleCornerTR d 3 3 2 - 0| ≤ (1 / 2 : ℝ) ^ d
        have hb33 : |s * saddleCornerTR d 3 3 2 - 461 / 3780| ≤
            (15 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := by
          have h := saddleCornerTR_sub_limit_bound d 3 3 2
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, saddleLimitGrid_apply,
            Matrix.cons_val_two] at h
          norm_num at h
          dsimp only [s]
          linarith
        have hpow_le : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hb33' : |s * saddleCornerTR d 3 3 2 - 461 / 3780| ≤ (15 / 8 : ℝ) :=
          hb33.trans (mul_le_of_le_one_right (by norm_num) hpow_le)
        have hz_s : |s * saddleCornerTR d 3 3 2| ≤ 2 := by
          have h1 : s * saddleCornerTR d 3 3 2 =
              (s * saddleCornerTR d 3 3 2 - 461 / 3780) + 461 / 3780 := by ring
          rw [h1]
          have htri := abs_add_le (s * saddleCornerTR d 3 3 2 - 461 / 3780) (461 / 3780 : ℝ)
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 461 / 3780)] at htri
          linarith
        have hz_bd : |saddleCornerTR d 3 3 2| ≤ (1 / 2 : ℝ) ^ d := by
          have hm : |saddleCornerTR d 3 3 2| = s⁻¹ * |s * saddleCornerTR d 3 3 2| := by
            rw [← abs_of_pos (inv_pos.mpr hspos), ← abs_mul, ← mul_assoc,
              inv_mul_cancel₀ hsne, one_mul]
          have h2s : 2 * s⁻¹ = (1 / 2 : ℝ) ^ d := by
            dsimp only [s]
            rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
              one_mul, ← inv_pow, one_div]
          rw [hm, ← h2s]
          linarith [mul_le_mul_of_nonneg_left hz_s (inv_nonneg.mpr (le_of_lt hspos))]
        rw [sub_zero]
        exact hz_bd
    have hpt_symm : ∀ k : Fin 3,
        |bicubicPatchEval (saddleCornerBL d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerBR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d ∧
        |bicubicPatchEval (saddleCornerTR d) 1 1 k - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) k| ≤
          (1 / 2 : ℝ) ^ d := by
      intro k
      obtain ⟨hsbl, hsbr, _⟩ := saddleCorner_affine_symm d 3 3
      have h0 : |saddleCornerTR d 3 3 0 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d := by
        have ht := htr_pt 0; rw [bicubicPatchEval_one_one] at ht; exact ht
      have h1 : |saddleCornerTR d 3 3 1 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d := by
        have ht := htr_pt 1; rw [bicubicPatchEval_one_one] at ht; exact ht
      have h2 : |saddleCornerTR d 3 3 2| ≤ (1 / 2 : ℝ) ^ d := by
        have ht := htr_pt 2; rw [bicubicPatchEval_one_one] at ht; dsimp at ht; rwa [sub_zero] at ht
      have htk := htr_pt k
      rw [bicubicPatchEval_one_one] at htk
      simp only [bicubicPatchEval_one_one]
      refine ⟨?_, ?_, htk⟩
      · rw [hsbl]
        fin_cases k
        · change |1 - saddleCornerTR d 3 3 0 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
          rw [show 1 - saddleCornerTR d 3 3 0 - 1 / 2 = -(saddleCornerTR d 3 3 0 - 1 / 2) by
            ring, abs_neg]
          exact h0
        · change |1 - saddleCornerTR d 3 3 1 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
          rw [show 1 - saddleCornerTR d 3 3 1 - 1 / 2 = -(saddleCornerTR d 3 3 1 - 1 / 2) by
            ring, abs_neg]
          exact h1
        · change |saddleCornerTR d 3 3 2 - 0| ≤ (1 / 2 : ℝ) ^ d
          rw [sub_zero]
          exact h2
      · rw [hsbr]
        fin_cases k
        · change |saddleCornerTR d 3 3 0 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
          exact h0
        · change |1 - saddleCornerTR d 3 3 1 - 1 / 2| ≤ (1 / 2 : ℝ) ^ d
          rw [show 1 - saddleCornerTR d 3 3 1 - 1 / 2 = -(saddleCornerTR d 3 3 1 - 1 / 2) by
            ring, abs_neg]
          exact h1
        · change |-saddleCornerTR d 3 3 2 - 0| ≤ (1 / 2 : ℝ) ^ d
          rw [sub_zero, abs_neg]
          exact h2
    have hduTR : bicubicPatchDu (saddleCornerTR d) 1 1 = ![s⁻¹, 0, α / s] := by
      rw [hdu_one]; ext k; fin_cases k <;> dsimp
      · rw [hx33, hx23]; dsimp only [s]; norm_num; ring
      · rw [hy33, hy23]; ring
      · dsimp only [α]; field_simp
    have hdvTR : bicubicPatchDv (saddleCornerTR d) 1 1 = ![0, s⁻¹, α / s] := by
      rw [hdv_one]; ext k; fin_cases k <;> dsimp
      · rw [hx33, hx32]; ring
      · rw [hy33, hy32]; dsimp only [s]; norm_num; ring
      · rw [hz32]; dsimp only [α]; field_simp
    have hduBL : bicubicPatchDu (saddleCornerBL d) 1 1 = ![-s⁻¹, 0, α / s] := by
      rw [hdu_one, (saddleCorner_affine_symm d 3 3).1, (saddleCorner_affine_symm d 2 3).1]
      ext k; fin_cases k <;> dsimp
      · rw [hx33, hx23]; dsimp only [s]; norm_num; ring
      · rw [hy33, hy23]; ring
      · dsimp only [α]; field_simp
    have hdvBL : bicubicPatchDv (saddleCornerBL d) 1 1 = ![0, -s⁻¹, α / s] := by
      rw [hdv_one, (saddleCorner_affine_symm d 3 3).1, (saddleCorner_affine_symm d 3 2).1]
      ext k; fin_cases k <;> dsimp
      · rw [hx33, hx32]; ring
      · rw [hy33, hy32]; dsimp only [s]; norm_num; ring
      · rw [hz32]; dsimp only [α]; field_simp
    have hduBR : bicubicPatchDu (saddleCornerBR d) 1 1 = ![s⁻¹, 0, -α / s] := by
      rw [hdu_one, (saddleCorner_affine_symm d 3 3).2.1, (saddleCorner_affine_symm d 2 3).2.1]
      ext k; fin_cases k <;> dsimp
      · rw [hx33, hx23]; dsimp only [s]; norm_num; ring
      · rw [hy33, hy23]; ring
      · dsimp only [α]; field_simp; ring
    have hdvBR : bicubicPatchDv (saddleCornerBR d) 1 1 = ![0, -s⁻¹, -α / s] := by
      rw [hdv_one, (saddleCorner_affine_symm d 3 3).2.1, (saddleCorner_affine_symm d 3 2).2.1]
      ext k; fin_cases k <;> dsimp
      · rw [hx33, hx32]; ring
      · rw [hy33, hy32]; dsimp only [s]; norm_num; ring
      · rw [hz32]; dsimp only [α]; field_simp; ring
    have hnTR0 : crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
        (bicubicPatchDv (saddleCornerTR d) 0 0) = ![0, 0, s⁻¹ ^ 2] := by
      have hsp := (fullMDC_saddle_conical_spike_all_depths d).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hsp.1, hsp.2, cross_apply]; ext k; fin_cases k <;> norm_num; ring
    have hnTR1 : crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
        (bicubicPatchDv (saddleCornerTR d) 1 1) = ![-α / s ^ 2, -α / s ^ 2, s⁻¹ ^ 2] := by
      rw [hduTR, hdvTR, cross_apply]; ext k; fin_cases k <;> dsimp <;> field_simp <;> ring
    have hnBL : crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
        (bicubicPatchDv (saddleCornerBL d) 1 1) = ![α / s ^ 2, α / s ^ 2, s⁻¹ ^ 2] := by
      rw [hduBL, hdvBL, cross_apply]; ext k; fin_cases k <;> dsimp <;> field_simp <;> ring
    have hnBR : crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
        (bicubicPatchDv (saddleCornerBR d) 1 1) = ![-α / s ^ 2, α / s ^ 2, -(s⁻¹ ^ 2)] := by
      rw [hduBR, hdvBR, cross_apply]; ext k; fin_cases k <;> dsimp <;> field_simp <;> ring
    have hsc0 : (4 : ℝ) ^ (d + 1) • crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
        (bicubicPatchDv (saddleCornerTR d) 0 0) = ![0, 0, 1] := by
      rw [hnTR0, hpow4]; ext k; fin_cases k <;> dsimp <;> field_simp <;> ring
    have hscBL : (4 : ℝ) ^ (d + 1) • crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
        (bicubicPatchDv (saddleCornerBL d) 1 1) = ![α, α, 1] := by
      rw [hnBL, hpow4]; ext k; fin_cases k <;> dsimp <;> field_simp
    have hscBR : -(4 : ℝ) ^ (d + 1) • crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
        (bicubicPatchDv (saddleCornerBR d) 1 1) = ![α, -α, 1] := by
      rw [hnBR, hpow4]; ext k; fin_cases k <;> dsimp <;> field_simp
    have hcrBLBR : crossProduct (crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
          (bicubicPatchDv (saddleCornerBL d) 1 1))
        (crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
          (bicubicPatchDv (saddleCornerBR d) 1 1)) =
        ![-2 * α / s ^ 4, 0, 2 * α ^ 2 / s ^ 4] := by
      rw [hnBL, hnBR, cross_apply]; ext k; fin_cases k <;> dsimp <;> field_simp <;> ring
    have hcr16_0 : (157 / 1260 : ℝ) ≤ |((16 : ℝ) ^ (d + 1) •
        crossProduct (crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
            (bicubicPatchDv (saddleCornerBL d) 1 1))
          (crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
            (bicubicPatchDv (saddleCornerBR d) 1 1))) 0| := by
      rw [hcrBLBR, hpow16]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [show s ^ 4 * (-2 * α / s ^ 4) = -(2 * α) by field_simp, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    have hlim_bd : ∀ k : Fin 3,
        |((4 : ℝ) ^ (d + 1) • crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
            (bicubicPatchDv (saddleCornerBL d) 1 1) -
          crossProduct (bicubicPatchDu saddleLimitBL 1 1)
            (bicubicPatchDv saddleLimitBL 1 1)) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d ∧
        |(-(4 : ℝ) ^ (d + 1) • crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
            (bicubicPatchDv (saddleCornerBR d) 1 1) -
          (-crossProduct (bicubicPatchDu saddleLimitBR 1 1)
            (bicubicPatchDv saddleLimitBR 1 1))) k| ≤ (15 / 2 : ℝ) * (1 / 2) ^ d := by
      intro k
      rw [hscBL, hscBR, hlim.1, hlim.2.1]
      fin_cases k <;> dsimp
      · exact ⟨hbd_α, hbd_α⟩
      · refine ⟨hbd_α, ?_⟩
        rw [show -α - -157 / 2520 = -(α - 157 / 2520) by ring, abs_neg]
        exact hbd_α
      · rw [sub_self, abs_zero]
        exact ⟨by positivity, by positivity⟩
    have hα2 : (157 / 2520 : ℝ) ^ 2 ≤ α ^ 2 := by
      simpa only [sq] using mul_le_mul hpos hpos (by norm_num) (by linarith)
    have hsin1 : (1 / 100 : ℝ) * (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
          (bicubicPatchDv (saddleCornerBL d) 1 1) k ^ 2) *
        (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
          (bicubicPatchDv (saddleCornerBR d) 1 1) k ^ 2) ≤
        ∑ k : Fin 3, crossProduct
          (crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
            (bicubicPatchDv (saddleCornerBL d) 1 1))
          (crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
            (bicubicPatchDv (saddleCornerBR d) 1 1)) k ^ 2 := by
      have hnBL_sq : (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
            (bicubicPatchDv (saddleCornerBL d) 1 1) k ^ 2) =
          s⁻¹ ^ 4 * (2 * α ^ 2 + 1) := by
        rw [hnBL, Fin.sum_univ_three]; dsimp; field_simp; ring
      have hnBR_sq : (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
            (bicubicPatchDv (saddleCornerBR d) 1 1) k ^ 2) =
          s⁻¹ ^ 4 * (2 * α ^ 2 + 1) := by
        rw [hnBR, Fin.sum_univ_three]; dsimp; field_simp; ring
      have hcr_sq : (∑ k : Fin 3, crossProduct
            (crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
              (bicubicPatchDv (saddleCornerBL d) 1 1))
            (crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
              (bicubicPatchDv (saddleCornerBR d) 1 1)) k ^ 2) =
          s⁻¹ ^ 8 * (4 * α ^ 2 * (1 + α ^ 2)) := by
        rw [hcrBLBR, Fin.sum_univ_three]; dsimp; field_simp; ring
      rw [hnBL_sq, hnBR_sq, hcr_sq]
      rw [show (1 / 100 : ℝ) * (s⁻¹ ^ 4 * (2 * α ^ 2 + 1)) * (s⁻¹ ^ 4 * (2 * α ^ 2 + 1)) =
          s⁻¹ ^ 8 * ((1 / 100 : ℝ) * (2 * α ^ 2 + 1) ^ 2) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hα4 : 0 ≤ α ^ 4 := by positivity
      rw [show (1 / 100 : ℝ) * (2 * α ^ 2 + 1) ^ 2 =
          (1 / 25 : ℝ) * α ^ 4 + (1 / 25 : ℝ) * α ^ 2 + 1 / 100 by ring,
        show 4 * α ^ 2 * (1 + α ^ 2) = 4 * α ^ 4 + 4 * α ^ 2 by ring]
      linarith
    have hsin2 : (1 / 200 : ℝ) * (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
          (bicubicPatchDv (saddleCornerTR d) 1 1) k ^ 2) *
        (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
          (bicubicPatchDv (saddleCornerTR d) 0 0) k ^ 2) ≤
        ∑ k : Fin 3, crossProduct
          (crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
            (bicubicPatchDv (saddleCornerTR d) 1 1))
          (crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
            (bicubicPatchDv (saddleCornerTR d) 0 0)) k ^ 2 := by
      have hnTR1_sq : (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
            (bicubicPatchDv (saddleCornerTR d) 1 1) k ^ 2) =
          s⁻¹ ^ 4 * (2 * α ^ 2 + 1) := by
        rw [hnTR1, Fin.sum_univ_three]; dsimp; field_simp; ring
      have hnTR0_sq : (∑ k : Fin 3, crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
            (bicubicPatchDv (saddleCornerTR d) 0 0) k ^ 2) = s⁻¹ ^ 4 := by
        rw [hnTR0, Fin.sum_univ_three]; dsimp; ring
      have hcr_sq : (∑ k : Fin 3, crossProduct
            (crossProduct (bicubicPatchDu (saddleCornerTR d) 1 1)
              (bicubicPatchDv (saddleCornerTR d) 1 1))
            (crossProduct (bicubicPatchDu (saddleCornerTR d) 0 0)
              (bicubicPatchDv (saddleCornerTR d) 0 0)) k ^ 2) =
          s⁻¹ ^ 8 * (2 * α ^ 2) := by
        rw [hnTR1, hnTR0, cross_apply, Fin.sum_univ_three]; dsimp; field_simp; ring
      rw [hnTR1_sq, hnTR0_sq, hcr_sq]
      rw [show (1 / 200 : ℝ) * (s⁻¹ ^ 4 * (2 * α ^ 2 + 1)) * (s⁻¹ ^ 4) =
          s⁻¹ ^ 8 * ((1 / 200 : ℝ) * (2 * α ^ 2 + 1)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hcross : crossProduct (crossProduct (bicubicPatchDu (saddleCornerBL d) 1 1)
          (bicubicPatchDv (saddleCornerBL d) 1 1))
        (crossProduct (bicubicPatchDu (saddleCornerBR d) 1 1)
          (bicubicPatchDv (saddleCornerBR d) 1 1)) ≠ 0 := by
      intro h0
      rw [h0, smul_zero, Pi.zero_apply, abs_zero] at hcr16_0
      linarith
    refine ⟨htr00, hpt_symm, hsc0, ?_, hcr16_0, hlim_bd, hsin1, hsin2, hcross,
      noncollinear_of_crossProduct_ne_zero hcross⟩
    rw [hscBL]; exact hpos
  have hplane : ∀ (d : ℕ) (a b : ℝ),
      let px := bicubicPatchEval (saddleCornerTR d) 1 0
      let py := bicubicPatchEval (saddleCornerTR d) 0 1
      let pxy := bicubicPatchEval (saddleCornerTR d) 1 1
      (461 / 3780 : ℝ) ≤ (2 : ℝ) ^ (d + 1) *
        (|px 2 - (a * (px 0 - 1 / 2) + b * (px 1 - 1 / 2))| +
         |py 2 - (a * (py 0 - 1 / 2) + b * (py 1 - 1 / 2))| +
         |pxy 2 - (a * (pxy 0 - 1 / 2) + b * (pxy 1 - 1 / 2))|) := by
    intro d a b
    let s : ℝ := (2 : ℝ) ^ (d + 1)
    have hspos : 0 < s := by positivity
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hyz : saddleCornerTR d 0 3 2 = 0 := (saddleCornerTR_z_boundary d 3).1
    have hxz : saddleCornerTR d 3 0 2 = 0 := (saddleCornerTR_z_boundary d 3).2
    have hx_ev : bicubicPatchEval (saddleCornerTR d) 1 0 = ![1 / 2 + s⁻¹, 1 / 2, 0] := by
      rw [bicubicPatchEval_one_zero]
      ext k; fin_cases k <;> dsimp
      · rw [(saddleCornerTR_xy d 3 0).1]; dsimp only [s]; norm_num
      · rw [(saddleCornerTR_xy d 3 0).2]; norm_num
      · exact hxz
    have hy_ev : bicubicPatchEval (saddleCornerTR d) 0 1 = ![1 / 2, 1 / 2 + s⁻¹, 0] := by
      rw [bicubicPatchEval_zero_one]
      ext k; fin_cases k <;> dsimp
      · rw [(saddleCornerTR_xy d 0 3).1]; norm_num
      · rw [(saddleCornerTR_xy d 0 3).2]; dsimp only [s]; norm_num
      · exact hyz
    have hxy01 : bicubicPatchEval (saddleCornerTR d) 1 1 0 = 1 / 2 + s⁻¹ ∧
        bicubicPatchEval (saddleCornerTR d) 1 1 1 = 1 / 2 + s⁻¹ := by
      rw [bicubicPatchEval_one_one]
      refine ⟨?_, ?_⟩
      · rw [(saddleCornerTR_xy d 3 3).1]; dsimp only [s]; norm_num
      · rw [(saddleCornerTR_xy d 3 3).2]; dsimp only [s]; norm_num
    have hz11 : (461 / 3780 : ℝ) ≤ s * bicubicPatchEval (saddleCornerTR d) 1 1 2 :=
      saddleCornerTR_eval_11_z_ge d
    rw [hx_ev, hy_ev]
    have he1 : s * |((![1 / 2 + s⁻¹, 1 / 2, 0] : Fin 3 → ℝ) 2 -
        (a * ((![1 / 2 + s⁻¹, 1 / 2, 0] : Fin 3 → ℝ) 0 - 1 / 2) +
         b * ((![1 / 2 + s⁻¹, 1 / 2, 0] : Fin 3 → ℝ) 1 - 1 / 2)))| = |a| := by
      dsimp
      rw [show (0 : ℝ) - (a * (1 / 2 + s⁻¹ - 1 / 2) + b * (1 / 2 - 1 / 2)) = -(a * s⁻¹) by ring,
        abs_neg, abs_mul, abs_inv, abs_of_pos hspos]
      field_simp
    have he2 : s * |((![1 / 2, 1 / 2 + s⁻¹, 0] : Fin 3 → ℝ) 2 -
        (a * ((![1 / 2, 1 / 2 + s⁻¹, 0] : Fin 3 → ℝ) 0 - 1 / 2) +
         b * ((![1 / 2, 1 / 2 + s⁻¹, 0] : Fin 3 → ℝ) 1 - 1 / 2)))| = |b| := by
      dsimp
      rw [show (0 : ℝ) - (a * (1 / 2 - 1 / 2) + b * (1 / 2 + s⁻¹ - 1 / 2)) = -(b * s⁻¹) by ring,
        abs_neg, abs_mul, abs_inv, abs_of_pos hspos]
      field_simp
    have he3 : s * |bicubicPatchEval (saddleCornerTR d) 1 1 2 -
          (a * (bicubicPatchEval (saddleCornerTR d) 1 1 0 - 1 / 2) +
           b * (bicubicPatchEval (saddleCornerTR d) 1 1 1 - 1 / 2))| =
        |s * bicubicPatchEval (saddleCornerTR d) 1 1 2 - a - b| := by
      rw [hxy01.1, hxy01.2]
      calc
        s * |bicubicPatchEval (saddleCornerTR d) 1 1 2 -
            (a * (1 / 2 + s⁻¹ - 1 / 2) + b * (1 / 2 + s⁻¹ - 1 / 2))|
          = |s| * |bicubicPatchEval (saddleCornerTR d) 1 1 2 -
              (a * (1 / 2 + s⁻¹ - 1 / 2) + b * (1 / 2 + s⁻¹ - 1 / 2))| := by
            rw [abs_of_pos hspos]
        _ = |s * (bicubicPatchEval (saddleCornerTR d) 1 1 2 -
              (a * (1 / 2 + s⁻¹ - 1 / 2) + b * (1 / 2 + s⁻¹ - 1 / 2)))| :=
            (abs_mul _ _).symm
        _ = |s * bicubicPatchEval (saddleCornerTR d) 1 1 2 - a - b| := by
            congr 1; field_simp; ring
    dsimp only [s]
    change (461 / 3780 : ℝ) ≤ s * (|_| + |_| + |_|)
    rw [mul_add, mul_add, he1, he2, he3]
    have ha := le_abs_self a
    have hb := le_abs_self b
    have hab := le_abs_self (s * bicubicPatchEval (saddleCornerTR d) 1 1 2 - a - b)
    linarith
  exact ⟨hlim, hdepth, hplane⟩

/-- Top-level negation disproof (`article.tex:67`, `article.tex:172`, `article.tex:609`):
iterated full `MDC` on `saddlePatch` produces non-collinear self-similar limit normals
around `(1/2, 1/2, 0)`, refuting `G^1` limit continuity. -/
theorem fullMDC_not_G1_on_saddlePatch :
    ¬ (∃ c : ℝ,
      crossProduct (bicubicPatchDu saddleLimitBL 1 1) (bicubicPatchDv saddleLimitBL 1 1) =
        c • (-crossProduct (bicubicPatchDu saddleLimitBR 1 1)
          (bicubicPatchDv saddleLimitBR 1 1))) := by
  rintro ⟨c, hc⟩
  exact fullMDC_refutes_G1_on_saddlePatch.1.2.2.2.2 c hc

end SaddleG1Failure

/-! ### 2. Single-Corner-Only Variant `C^0` Failure -/

section SingleCornerFailure

/-- Modifying only the single level-1 corner `(0, 0)` (rather than all four corners) breaks
`AdjacentSameDirC0` across internal quadrant seams on `saddlePatch`, with explicit nonzero jumps
at `j = 1, 2, 3`. -/
theorem singleCornerOnlyMDC_fails_C0 :
    ¬ AdjacentSameDirC0 (singleCornerMDCSubpatch saddlePatch)
        (mdcSubpatchQuadrant saddlePatch 1 0) ∧
    (singleCornerMDCSubpatch saddlePatch 3 0 - mdcSubpatchQuadrant saddlePatch 1 0 0 0 = 0) ∧
    (singleCornerMDCSubpatch saddlePatch 3 1 - mdcSubpatchQuadrant saddlePatch 1 0 0 1 =
      ![0, 0, 1 / 144]) ∧
    (singleCornerMDCSubpatch saddlePatch 3 2 - mdcSubpatchQuadrant saddlePatch 1 0 0 2 =
      ![0, 0, 1 / 288]) ∧
    (singleCornerMDCSubpatch saddlePatch 3 3 - mdcSubpatchQuadrant saddlePatch 1 0 0 3 =
      ![0, 0, 1 / 576]) := by
  have htw00 : cornerTwist saddlePatch 0 0 = ![0, 0, 1 / 36] := by
    simp only [cornerTwist_apply, ↓reduceIte, saddlePatch_apply]
    ext k; fin_cases k <;> norm_num
  have htw10 : cornerTwist saddlePatch 1 0 = ![0, 0, -1 / 36] := by
    simp only [cornerTwist_apply, Fin.reduceEq, ↓reduceIte, saddlePatch_apply]
    ext k; fin_cases k <;> norm_num
  have htw01 : cornerTwist saddlePatch 0 1 = ![0, 0, -1 / 36] := by
    simp only [cornerTwist_apply, Fin.reduceEq, ↓reduceIte, saddlePatch_apply]
    ext k; fin_cases k <;> norm_num
  have htw11 : cornerTwist saddlePatch 1 1 = ![0, 0, 1 / 36] := by
    simp only [cornerTwist_apply, Fin.reduceEq, ↓reduceIte, saddlePatch_apply]
    ext k; fin_cases k <;> norm_num
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  have hbr_eq_dc : ∀ j : Fin 4,
      mdcSubpatchQuadrant saddlePatch 1 0 0 j = deCasteljauSubpatch saddlePatch 1 0 0 j := by
    intro j
    apply sub_eq_zero.mp
    rw [mdcSubpatchQuadrant_sub_dcSubpatch]
    simp only [Fin.reduceEq, ↓reduceIte, Fin.val_zero, Nat.sub_zero, h11, h01,
      htw10, htw00, htw11, htw01]
    fin_cases j <;> · dsimp; ext k; fin_cases k <;> norm_num
  have hdc_col : ∀ j : Fin 4,
      deCasteljauSubpatch saddlePatch 0 0 3 j = deCasteljauSubpatch saddlePatch 1 0 0 j := by
    have heval : ∀ v : ℝ, bicubicPatchEval (deCasteljauSubpatch saddlePatch 0 0) 1 v =
        bicubicPatchEval (deCasteljauSubpatch saddlePatch 1 0) 0 v :=
      ((adjacentSameDirC2_iff_eval_du_duu _ _).mp
        (deCasteljauSubpatch_adjacentSameDirC2 saddlePatch 0)).1
    have hlin : ∀ v : ℝ, ∑ k : Fin 4, cubicBernstein k v •
        (deCasteljauSubpatch saddlePatch 0 0 3 k -
          deCasteljauSubpatch saddlePatch 1 0 0 k) = 0 := fun v ↦ by
      have hv := heval v
      simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero] at hv
      simp only [smul_sub, Finset.sum_sub_distrib, hv, sub_self]
    exact fun j ↦ sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)
  have hcol : ∀ j : Fin 4,
      mdcSubpatchQuadrant saddlePatch 1 0 0 j = deCasteljauSubpatch saddlePatch 0 0 3 j :=
    fun j ↦ (hbr_eq_dc j).trans (hdc_col j).symm
  have hdiff : ∀ j : Fin 4,
      singleCornerMDCSubpatch saddlePatch 3 j - mdcSubpatchQuadrant saddlePatch 1 0 0 j =
        singleCornerMDCSubpatch saddlePatch 3 j - deCasteljauSubpatch saddlePatch 0 0 3 j :=
    fun j ↦ by rw [hcol j]
  have hd0 : singleCornerMDCSubpatch saddlePatch 3 0 - mdcSubpatchQuadrant saddlePatch 1 0 0 0 =
      0 := by
    rw [hdiff 0, singleCornerMDCSubpatch_three_sub_dcSubpatch]; rfl
  have hd1 : singleCornerMDCSubpatch saddlePatch 3 1 - mdcSubpatchQuadrant saddlePatch 1 0 0 1 =
      ![0, 0, 1 / 144] := by
    rw [hdiff 1, singleCornerMDCSubpatch_three_sub_dcSubpatch, htw00]
    ext k; fin_cases k <;> norm_num
  have hd2 : singleCornerMDCSubpatch saddlePatch 3 2 - mdcSubpatchQuadrant saddlePatch 1 0 0 2 =
      ![0, 0, 1 / 288] := by
    rw [hdiff 2, singleCornerMDCSubpatch_three_sub_dcSubpatch, htw00]
    ext k; fin_cases k <;> norm_num
  have hd3 : singleCornerMDCSubpatch saddlePatch 3 3 - mdcSubpatchQuadrant saddlePatch 1 0 0 3 =
      ![0, 0, 1 / 576] := by
    rw [hdiff 3, singleCornerMDCSubpatch_three_sub_dcSubpatch, htw00]
    ext k; fin_cases k <;> norm_num
  have hnotc0 :
      ¬ AdjacentSameDirC0 (singleCornerMDCSubpatch saddlePatch)
          (mdcSubpatchQuadrant saddlePatch 1 0) := by
    intro hc0
    have heval := (adjacentSameDirC0_iff_eval _ _).mp hc0
    have hlin : ∀ v : ℝ, ∑ k : Fin 4, cubicBernstein k v •
        (singleCornerMDCSubpatch saddlePatch 3 k -
          mdcSubpatchQuadrant saddlePatch 1 0 0 k) = 0 := fun v ↦ by
      have hv := heval v
      simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero] at hv
      simp only [smul_sub, Finset.sum_sub_distrib, hv, sub_self]
    have h1 := cubicBernstein_linearIndependent hlin 1
    rw [hd1] at h1
    have h12 := congrFun h1 2
    norm_num at h12
  exact ⟨hnotc0, hd0, hd1, hd2, hd3⟩

end SingleCornerFailure

end Papers.arxiv_2402_04319
