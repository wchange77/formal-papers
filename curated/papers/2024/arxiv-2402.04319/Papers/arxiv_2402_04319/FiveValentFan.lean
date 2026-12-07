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

public import Papers.arxiv_2402_04319.ModifiedSubdivision
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Hierarchical Seam Jump Identities and Curved 5-Valent Fan Witness

This module formalizes the universal hierarchical `MDC + DC` seam jump identities and constructs
the explicit curved 5-valent bicubic patch fan witness from Zarrinmehr, Akleman, and Chen
(`arXiv:2402.04319v1`). All results hold under standard Lean axioms.

## Main declarations

* `dcSubpatch_bl_du_zero`, `dcSubpatch_bl_duu_zero`, `hierarchicalMDC_seam_jumps`: exact universal
  `C^0`, `∂_u`, `∂_u^2`, and `AdjacentSameDirC1` seam jump identities across any hierarchical
  `MDC + DC` seam at depth `d + 1`.
* `fanVertexInt`, `fanMidInt`, `fiveValentFanInt`, `concreteFiveValentFan`,
  `concreteFiveValentFan_nonvacuous_standing_hypotheses`,
  `concreteFiveValentFan_mdc_spokeMidpoint`: explicit 5-valent curved bicubic fan jointly
  satisfying common origin, `FanEdgeInteriorC1`, planar zero-sum 1-ring, strict CCW convexity,
  uniform surface regularity `(∂_u × ∂_v)_z ≥ 36`, and `1/4`-scaled `MDC` spoke midpoints.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

/-! ### 1. Universal Hierarchical Seam Jump Identities -/

section HierarchicalJumpIdentities

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma bicubicPatchEval_injective {P Q : Fin 4 → Fin 4 → E}
    (h : ∀ u v : ℝ, bicubicPatchEval P u v = bicubicPatchEval Q u v) : P = Q := by
  have hv : ∀ (u : ℝ) (j : Fin 4), ∑ i : Fin 4, cubicBernstein i u • (P i j - Q i j) = 0 := by
    intro u j
    have hlin : ∀ v : ℝ, ∑ k : Fin 4,
        cubicBernstein k v • (∑ i : Fin 4, cubicBernstein i u • (P i k - Q i k)) = 0 := by
      intro v
      have huv := h u v
      simp only [bicubicPatchEval_apply] at huv
      calc
        ∑ k : Fin 4, cubicBernstein k v • (∑ i : Fin 4, cubicBernstein i u • (P i k - Q i k))
          = ∑ i : Fin 4, ∑ k : Fin 4,
              (cubicBernstein i u * cubicBernstein k v) • (P i k - Q i k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
        _ = 0 := by simp only [smul_sub, Finset.sum_sub_distrib, huv, sub_self]
    exact cubicBernstein_linearIndependent hlin j
  funext i j
  exact sub_eq_zero.mp (cubicBernstein_linearIndependent (fun u ↦ hv u j) i)

private lemma bicubicPatchEval_reflectGridU_pt (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (reflectGridU P) u v = bicubicPatchEval P (1 - u) v := by
  simp only [bicubicPatchEval_apply, reflectGridU_apply, Fin.sum_univ_four]
  rw [cubicBernstein_symm 0 u, cubicBernstein_symm 1 u,
    cubicBernstein_symm 2 u, cubicBernstein_symm 3 u]
  have e0 : (⟨3 - (0 : Fin 4).val, by omega⟩ : Fin 4) = 3 := rfl
  have e1 : (⟨3 - (1 : Fin 4).val, by omega⟩ : Fin 4) = 2 := rfl
  have e2 : (⟨3 - (2 : Fin 4).val, by omega⟩ : Fin 4) = 1 := rfl
  have e3 : (⟨3 - (3 : Fin 4).val, by omega⟩ : Fin 4) = 0 := rfl
  simp only [e0, e1, e2, e3]
  module

private lemma deCasteljauSubpatch_br_eq_reflectGridU (P : Fin 4 → Fin 4 → E) :
    deCasteljauSubpatch P 1 0 = reflectGridU (deCasteljauSubpatch (reflectGridU P) 0 0) := by
  refine bicubicPatchEval_injective fun u v ↦ ?_
  rw [bicubicPatchEval_deCasteljauSubpatch_br, bicubicPatchEval_reflectGridU_pt,
    bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_reflectGridU_pt]
  ring_nf

private lemma bicubicPatchDu_reflectGridU_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu (reflectGridU P) 1 v = -bicubicPatchDu P 0 v := by
  have e0 : (⟨3 - (3 : Fin 4).val, by omega⟩ : Fin 4) = 0 := rfl
  have e1 : (⟨3 - (2 : Fin 4).val, by omega⟩ : Fin 4) = 1 := rfl
  simp only [bicubicPatchDu_one, bicubicPatchDu_zero, reflectGridU_apply, e0, e1,
    ← Finset.sum_neg_distrib, ← smul_neg]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_sub]

private lemma bicubicPatchDu_reflectGridU_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu (reflectGridU P) 0 v = -bicubicPatchDu P 1 v := by
  have h := bicubicPatchDu_reflectGridU_one (reflectGridU P) v
  rw [reflectGridU_reflectGridU] at h
  have hneg := congrArg (-·) h
  simpa only [neg_neg] using hneg.symm

private lemma bicubicPatchDuu_reflectGridU_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu (reflectGridU P) 1 v = bicubicPatchDuu P 0 v := by
  have e0 : (⟨3 - (3 : Fin 4).val, by omega⟩ : Fin 4) = 0 := rfl
  have e1 : (⟨3 - (2 : Fin 4).val, by omega⟩ : Fin 4) = 1 := rfl
  have e2 : (⟨3 - (1 : Fin 4).val, by omega⟩ : Fin 4) = 2 := rfl
  simp only [bicubicPatchDuu_one, bicubicPatchDuu_zero, reflectGridU_apply, e0, e1, e2]

private lemma bicubicPatchDuu_reflectGridU_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu (reflectGridU P) 0 v = bicubicPatchDuu P 1 v := by
  have h := bicubicPatchDuu_reflectGridU_one (reflectGridU P) v
  rw [reflectGridU_reflectGridU] at h
  exact h.symm

private lemma sum_leftWeights_cubicBernstein (x : Fin 4 → E) (v : ℝ) :
    ∑ n : Fin 4, cubicBernstein n v • ∑ j : Fin 4, deCasteljauLeftWeights n j • x j =
      ∑ j : Fin 4, cubicBernstein j (v / 2) • x j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hL := sum_deCasteljauLeftWeights_mul_cubicBernstein j v
  rw [← hL]
  refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private lemma dcSubpatch_bl_col012 (P : Fin 4 → Fin 4 → E) (n : Fin 4) :
    (deCasteljauSubpatch P 0 0 0 n = ∑ j : Fin 4, deCasteljauLeftWeights n j • P 0 j) ∧
    (deCasteljauSubpatch P 0 0 1 n - deCasteljauSubpatch P 0 0 0 n =
      ∑ j : Fin 4, deCasteljauLeftWeights n j • ((1 / 2 : ℝ) • (P 1 j - P 0 j))) ∧
    (deCasteljauSubpatch P 0 0 0 n - (2 : ℝ) • deCasteljauSubpatch P 0 0 1 n +
        deCasteljauSubpatch P 0 0 2 n =
      ∑ j : Fin 4, deCasteljauLeftWeights n j •
        ((1 / 4 : ℝ) • (P 0 j - (2 : ℝ) • P 1 j + P 2 j))) := by
  have hcol : ∀ m : Fin 4, deCasteljauSubpatch P 0 0 m n =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (((dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val) * deCasteljauLeftWeights n j) • P i j := by
    intro m
    rw [← dcSubpatch_eq_deCasteljauSubpatch]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← dcWeight1D_div_eq_deCasteljauLeftWeights n j, dcWeightTable_apply, dcWeightDenom_apply]
    congr 1
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
    ring
  have w0 : ∀ i : Fin 4, (dcWeight1D 0 i : ℝ) / (2 : ℝ) ^ (0 : Fin 4).val =
      if i = 0 then 1 else 0 := fun i ↦ by fin_cases i <;> norm_num [dcWeight1D_apply]
  have w1 : ∀ i : Fin 4, (dcWeight1D 1 i : ℝ) / (2 : ℝ) ^ (1 : Fin 4).val =
      if i = 0 ∨ i = 1 then 1 / 2 else 0 := fun i ↦ by
    fin_cases i <;> norm_num [dcWeight1D_apply]
  have w2 : ∀ i : Fin 4, (dcWeight1D 2 i : ℝ) / (2 : ℝ) ^ (2 : Fin 4).val =
      if i = 0 ∨ i = 2 then 1 / 4 else if i = 1 then 1 / 2 else 0 := fun i ↦ by
    fin_cases i <;> norm_num [dcWeight1D_apply]
  have hc0 : deCasteljauSubpatch P 0 0 0 n =
      ∑ j : Fin 4, deCasteljauLeftWeights n j • P 0 j := by
    rw [hcol 0, Fin.sum_univ_four]
    simp only [w0, ↓reduceIte, Fin.reduceEq, zero_mul, zero_smul, Finset.sum_const_zero, add_zero,
      one_mul]
  have hc1 : deCasteljauSubpatch P 0 0 1 n =
      ∑ j : Fin 4, deCasteljauLeftWeights n j • ((1 / 2 : ℝ) • (P 0 j + P 1 j)) := by
    rw [hcol 1, Fin.sum_univ_four]
    simp only [w1, ↓reduceIte, Fin.reduceEq, or_self, true_or, or_true, zero_mul, zero_smul,
      Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  have hc2 : deCasteljauSubpatch P 0 0 2 n =
      ∑ j : Fin 4, deCasteljauLeftWeights n j •
        ((1 / 4 : ℝ) • (P 0 j + (2 : ℝ) • P 1 j + P 2 j)) := by
    rw [hcol 2, Fin.sum_univ_four]
    simp only [w2, ↓reduceIte, Fin.reduceEq, or_self, true_or, or_true, zero_mul, zero_smul,
      Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  refine ⟨hc0, ?_, ?_⟩
  · rw [hc1, hc0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module
  · rw [hc2, hc1, hc0, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by module

/-- First `u`-derivative along `u = 0` of the bottom-left standard de Casteljau subpatch. -/
theorem dcSubpatch_bl_du_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu (deCasteljauSubpatch P 0 0) 0 v = (1 / 2 : ℝ) • bicubicPatchDu P 0 (v / 2) := by
  rw [bicubicPatchDu_zero, bicubicPatchDu_zero]
  simp_rw [(dcSubpatch_bl_col012 P _).2.1, sum_leftWeights_cubicBernstein]
  have h : ∑ j : Fin 4, cubicBernstein j (v / 2) • ((1 / 2 : ℝ) • (P 1 j - P 0 j)) =
      (1 / 2 : ℝ) • ∑ j : Fin 4, cubicBernstein j (v / 2) • (P 1 j - P 0 j) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  rw [h, smul_comm]

/-- Second `u`-derivative along `u = 0` of the bottom-left standard de Casteljau subpatch. -/
theorem dcSubpatch_bl_duu_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu (deCasteljauSubpatch P 0 0) 0 v =
      (1 / 4 : ℝ) • bicubicPatchDuu P 0 (v / 2) := by
  rw [bicubicPatchDuu_zero, bicubicPatchDuu_zero]
  simp_rw [(dcSubpatch_bl_col012 P _).2.2, sum_leftWeights_cubicBernstein]
  have h : ∑ j : Fin 4,
        cubicBernstein j (v / 2) • ((1 / 4 : ℝ) • (P 0 j - (2 : ℝ) • P 1 j + P 2 j)) =
      (1 / 4 : ℝ) •
        ∑ j : Fin 4, cubicBernstein j (v / 2) • (P 0 j - (2 : ℝ) • P 1 j + P 2 j) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  rw [h, smul_comm]

private lemma dcSubpatch_br_du_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu (deCasteljauSubpatch P 1 0) 1 v = (1 / 2 : ℝ) • bicubicPatchDu P 1 (v / 2) := by
  rw [deCasteljauSubpatch_br_eq_reflectGridU, bicubicPatchDu_reflectGridU_one,
    dcSubpatch_bl_du_zero, bicubicPatchDu_reflectGridU_zero, smul_neg, neg_neg]

private lemma dcSubpatch_br_duu_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu (deCasteljauSubpatch P 1 0) 1 v =
      (1 / 4 : ℝ) • bicubicPatchDuu P 1 (v / 2) := by
  rw [deCasteljauSubpatch_br_eq_reflectGridU, bicubicPatchDuu_reflectGridU_one,
    dcSubpatch_bl_duu_zero, bicubicPatchDuu_reflectGridU_zero]

/-- Universal hierarchical `MDC + DC` seam jump identities at any depth `d ≥ 1` (`d + 1` form):
across the seam between `L := mdcSubpatchQuadrant (mdcIterBL P (d + 1)) 1 0` at `u = 1` and
`R_half := deCasteljauSubpatch (mdcSubpatchQuadrant (mdcIterBL P d) 1 0) 0 0` at `u = 0`,
`C^0` holds identically, `∂_u` jumps by an explicit linear combination of the two right-edge
corner twists `D_{10}, D_{11}` of `Q := mdcIterBL P (d + 1)`, `∂_u^2` jumps by `3` times the
`∂_u` jump on the unit domain (`12` times after `4` vs `16` domain rescaling at `d = 0`), and
`AdjacentSameDirC1 L R_half` holds iff both `D_{10}` and `D_{11}` vanish (`article.tex:67–68`). -/
theorem hierarchicalMDC_seam_jumps (P : Fin 4 → Fin 4 → E) (d : ℕ) :
    let Q := mdcIterBL P (d + 1)
    let L := mdcSubpatchQuadrant Q 1 0
    let R_half := deCasteljauSubpatch (mdcSubpatchQuadrant (mdcIterBL P d) 1 0) 0 0
    (∀ t : ℝ, bicubicPatchEval L 1 t = bicubicPatchEval R_half 0 t) ∧
    (∀ t : ℝ, bicubicPatchDu L 1 t - bicubicPatchDu R_half 0 t =
      (-3 : ℝ) • ((cubicBernstein 1 t + (1 / 2 : ℝ) * cubicBernstein 2 t +
          (1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 0 +
        ((1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 1)) ∧
    (∀ t : ℝ, bicubicPatchDuu L 1 t - bicubicPatchDuu R_half 0 t =
      (3 : ℝ) • (bicubicPatchDu L 1 t - bicubicPatchDu R_half 0 t)) ∧
    (AdjacentSameDirC1 L R_half ↔ cornerTwist Q 1 0 = 0 ∧ cornerTwist Q 1 1 = 0) := by
  intro Q L R_half
  let P0 := mdcIterBL P d
  let R := mdcSubpatchQuadrant P0 1 0
  let A := deCasteljauSubpatch Q 1 0
  have hQ : Q = mdcSubpatchQuadrant P0 0 0 :=
    (mdcIterBL_succ P d).trans (mdcSubpatchQuadrant_bl P0).symm
  have hc2 : AdjacentSameDirC2 Q R := by
    rw [hQ]; exact mdcSubpatchQuadrant_adjacentSameDirC2_bottom P0
  obtain ⟨heQR, hduQR, hduuQR⟩ := (adjacentSameDirC2_iff_eval_du_duu Q R).mp hc2
  have heAR : ∀ t : ℝ, bicubicPatchEval A 1 t = bicubicPatchEval R_half 0 t := fun t ↦ by
    dsimp only [A, R_half, R]
    rw [bicubicPatchEval_deCasteljauSubpatch_br, bicubicPatchEval_deCasteljauSubpatch_bl,
      zero_div, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
    exact heQR (t / 2)
  have hduAR : ∀ t : ℝ, bicubicPatchDu A 1 t = bicubicPatchDu R_half 0 t := fun t ↦ by
    dsimp only [A, R_half, R]
    rw [dcSubpatch_br_du_one, dcSubpatch_bl_du_zero, hduQR (t / 2)]
  have hduuAR : ∀ t : ℝ, bicubicPatchDuu A 1 t = bicubicPatchDuu R_half 0 t := fun t ↦ by
    dsimp only [A, R_half, R]
    rw [dcSubpatch_br_duu_one, dcSubpatch_bl_duu_zero, hduuQR (t / 2)]
  have hv4 : (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧ (2 : Fin 4).val = 2 ∧
      (3 : Fin 4).val = 3 := by decide
  have hdiff : ∀ m n : Fin 4, L m n - A m n =
      mdcSubpatchQuadrant Q 1 0 m n - deCasteljauSubpatch Q 1 0 m n := fun _ _ ↦ rfl
  have h3 : ∀ n : Fin 4, L 3 n - A 3 n = 0 := fun n ↦ by
    rw [hdiff, mdcSubpatchQuadrant_sub_dcSubpatch]
    fin_cases n <;> simp
  have h2 : ∀ n : Fin 4, L 2 n - A 2 n = match n.val with
      | 1 => cornerTwist Q 1 0
      | 2 => (1 / 2 : ℝ) • cornerTwist Q 1 0
      | 3 => (1 / 4 : ℝ) • (cornerTwist Q 1 0 + cornerTwist Q 1 1)
      | _ => 0 := fun n ↦ by
    rw [hdiff, mdcSubpatchQuadrant_sub_dcSubpatch]
    fin_cases n <;> simp
  have h1 : ∀ n : Fin 4, L 1 n - A 1 n = (1 / 2 : ℝ) • (L 2 n - A 2 n) := fun n ↦ by
    rw [h2 n, hdiff, mdcSubpatchQuadrant_sub_dcSubpatch]
    fin_cases n <;> simp [smul_smul] <;> norm_num
  have he : ∀ t : ℝ, bicubicPatchEval L 1 t = bicubicPatchEval R_half 0 t := fun t ↦ by
    rw [← heAR t, ← sub_eq_zero, bicubicPatchEval_u_one, bicubicPatchEval_u_one,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_sub, h3 j, smul_zero]
  have hdu : ∀ t : ℝ, bicubicPatchDu L 1 t - bicubicPatchDu R_half 0 t =
      (-3 : ℝ) • ((cubicBernstein 1 t + (1 / 2 : ℝ) * cubicBernstein 2 t +
          (1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 0 +
        ((1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 1) := fun t ↦ by
    rw [← hduAR t, bicubicPatchDu_one, bicubicPatchDu_one, ← smul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ j : Fin 4, (cubicBernstein j t • (L 3 j - L 2 j) -
          cubicBernstein j t • (A 3 j - A 2 j)) =
        -∑ j : Fin 4, cubicBernstein j t • (L 2 j - A 2 j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_eq_zero.mp (h3 j)]
      module
    rw [hsum, smul_neg, ← neg_smul, Fin.sum_univ_four, h2 0, h2 1, h2 2, h2 3]
    simp only [hv4]
    module
  have hduu : ∀ t : ℝ, bicubicPatchDuu L 1 t - bicubicPatchDuu R_half 0 t =
      (3 : ℝ) • (bicubicPatchDu L 1 t - bicubicPatchDu R_half 0 t) := fun t ↦ by
    rw [← hduuAR t, ← hduAR t, bicubicPatchDuu_one, bicubicPatchDuu_one,
      bicubicPatchDu_one, bicubicPatchDu_one, ← smul_sub, ← smul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum1 : ∑ j : Fin 4, (cubicBernstein j t • (L 3 j - (2 : ℝ) • L 2 j + L 1 j) -
          cubicBernstein j t • (A 3 j - (2 : ℝ) • A 2 j + A 1 j)) =
        (-3 / 2 : ℝ) • ∑ j : Fin 4, cubicBernstein j t • (L 2 j - A 2 j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj3 : L 3 j = A 3 j := sub_eq_zero.mp (h3 j)
      have hj1 : L 1 j - A 1 j = (1 / 2 : ℝ) • (L 2 j - A 2 j) := h1 j
      calc
        cubicBernstein j t • (L 3 j - (2 : ℝ) • L 2 j + L 1 j) -
            cubicBernstein j t • (A 3 j - (2 : ℝ) • A 2 j + A 1 j)
          = cubicBernstein j t • (-(2 : ℝ) • (L 2 j - A 2 j) + (L 1 j - A 1 j)) := by
            rw [hj3]; module
        _ = cubicBernstein j t • (-(2 : ℝ) • (L 2 j - A 2 j) + (1 / 2 : ℝ) • (L 2 j - A 2 j)) := by
            rw [hj1]
        _ = (-3 / 2 : ℝ) • (cubicBernstein j t • (L 2 j - A 2 j)) := by module
    have hsum2 : ∑ j : Fin 4, (cubicBernstein j t • (L 3 j - L 2 j) -
          cubicBernstein j t • (A 3 j - A 2 j)) =
        -∑ j : Fin 4, cubicBernstein j t • (L 2 j - A 2 j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_eq_zero.mp (h3 j)]
      module
    simp only [hsum1, hsum2, smul_neg, smul_smul]
    norm_num
  have hc1 : AdjacentSameDirC1 L R_half ↔ cornerTwist Q 1 0 = 0 ∧ cornerTwist Q 1 1 = 0 := by
    rw [adjacentSameDirC1_iff_eval_and_du]
    refine ⟨fun ⟨_, hduEq⟩ ↦ ?_, fun ⟨hz0, hz1⟩ ↦ ⟨he, fun t ↦ ?_⟩⟩
    · have hlin : ∀ t : ℝ, ∑ j : Fin 4, cubicBernstein j t •
          (match j.val with
          | 1 => cornerTwist Q 1 0
          | 2 => (1 / 2 : ℝ) • cornerTwist Q 1 0
          | 3 => (1 / 4 : ℝ) • (cornerTwist Q 1 0 + cornerTwist Q 1 1)
          | _ => 0) = 0 := by
        intro t
        have ht := congrArg ((-1 / 3 : ℝ) • ·) (hdu t)
        rw [hduEq t, sub_self, smul_zero, smul_smul,
          show (-1 / 3 : ℝ) * (-3 : ℝ) = 1 by norm_num, one_smul] at ht
        rw [Fin.sum_univ_four]
        simp only [hv4]
        calc
          cubicBernstein 0 t • (0 : E) + cubicBernstein 1 t • cornerTwist Q 1 0 +
              cubicBernstein 2 t • (1 / 2 : ℝ) • cornerTwist Q 1 0 +
              cubicBernstein 3 t • (1 / 4 : ℝ) • (cornerTwist Q 1 0 + cornerTwist Q 1 1)
            = (cubicBernstein 1 t + (1 / 2 : ℝ) * cubicBernstein 2 t +
                  (1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 0 +
                ((1 / 4 : ℝ) * cubicBernstein 3 t) • cornerTwist Q 1 1 := by module
          _ = 0 := ht.symm
      have hc10 : cornerTwist Q 1 0 = 0 := by
        simpa using cubicBernstein_linearIndependent hlin 1
      have hc11 : cornerTwist Q 1 1 = 0 := by
        have h3' := cubicBernstein_linearIndependent hlin 3
        simp only [hv4] at h3'
        rw [hc10, zero_add] at h3'
        have h4 := congrArg ((4 : ℝ) • ·) h3'
        simpa [smul_smul] using h4
      exact ⟨hc10, hc11⟩
    · rw [← sub_eq_zero, hdu t, hz0, hz1, smul_zero, smul_zero, add_zero, smul_zero]
  exact ⟨he, hdu, hduu, hc1⟩

end HierarchicalJumpIdentities

/-! ### 2. Curved 5-Valent Fan Witness and Joint Non-Vacuity -/

section FiveValentFan

/-- Planar `(x, y)` coordinates of the 5 inner ring vertices `(1, 1)` of `concreteFiveValentFan`. -/
def fanVertexInt (k : ZMod 5) (c : Fin 2) : ℤ :=
  match k.val, c.val with
  | 0, 0 => 4 | 0, _ => 0
  | 1, 0 => 2 | 1, _ => 4
  | 2, 0 => -4 | 2, _ => 2
  | 3, 0 => -4 | 3, _ => -2
  | _, 0 => 2 | _, _ => -4

theorem fanVertexInt_apply (k : ZMod 5) (c : Fin 2) :
    fanVertexInt k c =
      match k.val, c.val with
      | 0, 0 => 4 | 0, _ => 0
      | 1, 0 => 2 | 1, _ => 4
      | 2, 0 => -4 | 2, _ => 2
      | 3, 0 => -4 | 3, _ => -2
      | _, 0 => 2 | _, _ => -4 := by rfl

/-- Spoke midpoint `(fanVertexInt k + fanVertexInt (k + 1)) / 2` in `ℤ²`. -/
def fanMidInt (k : ZMod 5) (c : Fin 2) : ℤ :=
  (fanVertexInt k c + fanVertexInt (k + 1) c) / 2

theorem fanMidInt_apply (k : ZMod 5) (c : Fin 2) :
    fanMidInt k c = (fanVertexInt k c + fanVertexInt (k + 1) c) / 2 := by rfl

/-- Integer control grid for the 5-valent curved bicubic fan. -/
def fiveValentFanInt (k : ZMod 5) (i j : Fin 4) (c : Fin 3) : ℤ :=
  if hc : c.val = 2 then
    -(((i.val - 1 + (j.val - 1) : ℕ) : ℤ) ^ 2)
  else
    let c2 : Fin 2 := ⟨c.val, by omega⟩
    if 1 ≤ i.val ∧ 1 ≤ j.val then
      fanVertexInt k c2 + ((i.val - 1 : ℕ) : ℤ) * fanMidInt (k - 1) c2 +
        ((j.val - 1 : ℕ) : ℤ) * fanMidInt k c2
    else
      (i.val : ℤ) * fanMidInt (k - 1) c2 + (j.val : ℤ) * fanMidInt k c2

theorem fiveValentFanInt_def :
    fiveValentFanInt = fun k i j c ↦
      if hc : c.val = 2 then -(((i.val - 1 + (j.val - 1) : ℕ) : ℤ) ^ 2)
      else
        let c2 : Fin 2 := ⟨c.val, by omega⟩
        if 1 ≤ i.val ∧ 1 ≤ j.val then
          fanVertexInt k c2 + ((i.val - 1 : ℕ) : ℤ) * fanMidInt (k - 1) c2 +
            ((j.val - 1 : ℕ) : ℤ) * fanMidInt k c2
        else
          (i.val : ℤ) * fanMidInt (k - 1) c2 + (j.val : ℤ) * fanMidInt k c2 := by rfl

@[simp]
theorem fiveValentFanInt_apply (k : ZMod 5) (i j : Fin 4) (c : Fin 3) :
    fiveValentFanInt k i j c =
      if hc : c.val = 2 then -(((i.val - 1 + (j.val - 1) : ℕ) : ℤ) ^ 2)
      else
        let c2 : Fin 2 := ⟨c.val, by omega⟩
        if 1 ≤ i.val ∧ 1 ≤ j.val then
          fanVertexInt k c2 + ((i.val - 1 : ℕ) : ℤ) * fanMidInt (k - 1) c2 +
            ((j.val - 1 : ℕ) : ℤ) * fanMidInt k c2
        else
          (i.val : ℤ) * fanMidInt (k - 1) c2 + (j.val : ℤ) * fanMidInt k c2 := by rfl

/-- Real-valued 5-valent curved bicubic patch fan around `(0, 0, 0)`. -/
def concreteFiveValentFan (k : ZMod 5) (i j : Fin 4) (c : Fin 3) : ℝ :=
  (fiveValentFanInt k i j c : ℝ)

theorem concreteFiveValentFan_def :
    concreteFiveValentFan = fun k i j c ↦ (fiveValentFanInt k i j c : ℝ) := by rfl

@[simp]
theorem concreteFiveValentFan_apply (k : ZMod 5) (i j : Fin 4) (c : Fin 3) :
    concreteFiveValentFan k i j c = (fiveValentFanInt k i j c : ℝ) := by rfl

private noncomputable def quadBernstein (i : Fin 3) (t : ℝ) : ℝ :=
  (Nat.choose 2 i.val : ℝ) * t ^ i.val * (1 - t) ^ (2 - i.val)

private lemma quadBernstein_nonneg (i : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ quadBernstein i t := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [quadBernstein]
  positivity

private lemma sum_quadBernstein (t : ℝ) : ∑ i : Fin 3, quadBernstein i t = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [quadBernstein]
  ring

private lemma sum_cubicBernsteinDeriv_eq_quad {F : Type*} [AddCommGroup F] [Module ℝ F]
    (x : Fin 4 → F) (t : ℝ) :
    ∑ i : Fin 4, cubicBernsteinDeriv i t • x i =
      ∑ i : Fin 3, (3 * quadBernstein i t) • (x i.succ - x i.castSucc) := by
  have hq0 : quadBernstein 0 t = (1 - t) ^ 2 := by norm_num [quadBernstein]
  have hq1 : quadBernstein 1 t = 2 * t * (1 - t) := by norm_num [quadBernstein]
  have hq2 : quadBernstein 2 t = t ^ 2 := by norm_num [quadBernstein]
  have hd0 : cubicBernsteinDeriv 0 t = -(3 * quadBernstein 0 t) := by
    rw [cubicBernsteinDeriv_zero_idx, hq0]; ring
  have hd1 : cubicBernsteinDeriv 1 t = 3 * quadBernstein 0 t - 3 * quadBernstein 1 t := by
    rw [cubicBernsteinDeriv_one_idx, hq0, hq1]; ring
  have hd2 : cubicBernsteinDeriv 2 t = 3 * quadBernstein 1 t - 3 * quadBernstein 2 t := by
    rw [cubicBernsteinDeriv_two_idx, hq1, hq2]; ring
  have hd3 : cubicBernsteinDeriv 3 t = 3 * quadBernstein 2 t := by
    rw [cubicBernsteinDeriv_three_idx, hq2]
  have hc0 : (0 : Fin 3).castSucc = 0 := rfl
  have hc1 : (1 : Fin 3).castSucc = 1 := rfl
  have hc2 : (2 : Fin 3).castSucc = 2 := rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [Fin.sum_univ_four, Fin.sum_univ_three, hd0, hd1, hd2, hd3, hc0, hc1, hc2, hs0, hs1, hs2]
  module

private lemma bicubicPatchDu_eq_sum_diff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : Fin 4 → Fin 4 → F) (u v : ℝ) :
    bicubicPatchDu P u v =
      ∑ i : Fin 3, ∑ j : Fin 4,
        (3 * quadBernstein i u * cubicBernstein j v) • (P i.succ j - P i.castSucc j) := by
  simp only [bicubicPatchDu_def]
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin 4, ∑ i : Fin 4, (cubicBernsteinDeriv i u * cubicBernstein j v) • P i j
      = ∑ j : Fin 4, cubicBernstein j v • ∑ i : Fin 4, cubicBernsteinDeriv i u • P i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    _ = ∑ j : Fin 4, cubicBernstein j v •
          ∑ i : Fin 3, (3 * quadBernstein i u) • (P i.succ j - P i.castSucc j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_cubicBernsteinDeriv_eq_quad]
    _ = ∑ j : Fin 4, ∑ i : Fin 3,
          (3 * quadBernstein i u * cubicBernstein j v) • (P i.succ j - P i.castSucc j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 4,
          (3 * quadBernstein i u * cubicBernstein j v) • (P i.succ j - P i.castSucc j) :=
        Finset.sum_comm

private lemma bicubicPatchDv_eq_sum_diff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : Fin 4 → Fin 4 → F) (u v : ℝ) :
    bicubicPatchDv P u v =
      ∑ i : Fin 4, ∑ j : Fin 3,
        (3 * cubicBernstein i u * quadBernstein j v) • (P i j.succ - P i j.castSucc) := by
  simp only [bicubicPatchDv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : Fin 4, (cubicBernstein i u * cubicBernsteinDeriv j v) • P i j
      = cubicBernstein i u • ∑ j : Fin 4, cubicBernsteinDeriv j v • P i j := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    _ = cubicBernstein i u •
          ∑ j : Fin 3, (3 * quadBernstein j v) • (P i j.succ - P i j.castSucc) := by
        rw [sum_cubicBernsteinDeriv_eq_quad]
    _ = ∑ j : Fin 3,
          (3 * cubicBernstein i u * quadBernstein j v) • (P i j.succ - P i j.castSucc) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]; congr 1; ring

private def det2Int (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

private def fanV2Int (k : ZMod 5) (m : Fin 2) : ℤ :=
  fiveValentFanInt k 1 1 ⟨m.val, by omega⟩

private lemma fan_origin_int : ∀ k : ZMod 5, ∀ c : Fin 3, fiveValentFanInt k 0 0 c = 0 := by
  decide

private lemma fan_c0_int :
    ∀ (k : ZMod 5) (i : Fin 4) (c : Fin 3),
      fiveValentFanInt k 0 i c = fiveValentFanInt (k + 1) i 0 c := by
  decide

private lemma fan_c1_int :
    ∀ (k : ZMod 5) (i : Fin 4) (c : Fin 3), i ≠ 0 →
      fiveValentFanInt k 1 i c - fiveValentFanInt k 0 i c =
        fiveValentFanInt (k + 1) i 0 c - fiveValentFanInt (k + 1) i 1 c := by
  decide

private lemma fan_z_int :
    ∀ k : ZMod 5,
      fiveValentFanInt k 1 1 2 = 0 ∧ fiveValentFanInt k 1 0 2 = 0 ∧
      fiveValentFanInt k 0 1 2 = 0 ∧ fiveValentFanInt k 0 0 2 = 0 := by
  decide

private lemma fan_sum_int :
    ∀ c : Fin 3, ∑ k : ZMod 5, fiveValentFanInt k 1 1 c = 0 := by
  decide

private lemma fan_ccw_int :
    (∀ k : ZMod 5, 0 < det2Int (fanV2Int k) (fanV2Int (k + 1))) ∧
    (∀ k : ZMod 5, 0 < det2Int (fanV2Int k - fanV2Int (k - 1)) (fanV2Int (k + 1) - fanV2Int k)) ∧
    (∀ k m : ZMod 5, m ≠ k → m ≠ k + 1 →
      0 < det2Int (fanV2Int (k + 1) - fanV2Int k) (fanV2Int m - fanV2Int k)) := by
  decide

private lemma fan_reg_int :
    ∀ (k : ZMod 5) (i : Fin 3) (j : Fin 4) (i' : Fin 4) (j' : Fin 3),
      4 ≤ (fiveValentFanInt k i.succ j 0 - fiveValentFanInt k i.castSucc j 0) *
            (fiveValentFanInt k i' j'.succ 1 - fiveValentFanInt k i' j'.castSucc 1) -
          (fiveValentFanInt k i.succ j 1 - fiveValentFanInt k i.castSucc j 1) *
            (fiveValentFanInt k i' j'.succ 0 - fiveValentFanInt k i' j'.castSucc 0) := by
  decide

/-- Joint non-vacuity of `concreteFiveValentFan`: common origin, `FanEdgeInteriorC1`, planar
zero-sum 1-ring in `z = 0`, strict CCW convexity around `0`, and uniform surface regularity
`36 ≤ (∂_u × ∂_v)_z` (`≠ 0`) everywhere on `[0, 1]^2` for all 5 patches. -/
theorem concreteFiveValentFan_nonvacuous_standing_hypotheses :
    HasCommonOrigin concreteFiveValentFan 0 ∧
    FanEdgeInteriorC1 concreteFiveValentFan ∧
    ((∀ k : ZMod 5,
        concreteFiveValentFan k 1 1 2 = 0 ∧ concreteFiveValentFan k 1 0 2 = 0 ∧
        concreteFiveValentFan k 0 1 2 = 0 ∧ concreteFiveValentFan k 0 0 2 = 0) ∧
      ∑ k : ZMod 5, concreteFiveValentFan k 1 1 = 0) ∧
    StrictCCWConvexAroundOrigin (fun k m ↦ concreteFiveValentFan k 1 1 ⟨m.val, by omega⟩) ∧
    (∀ (k : ZMod 5) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      (36 : ℝ) ≤ crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
        (bicubicPatchDv (concreteFiveValentFan k) u v) 2 ∧
      crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
        (bicubicPatchDv (concreteFiveValentFan k) u v) ≠ 0) := by
  have hO : HasCommonOrigin concreteFiveValentFan 0 :=
    (hasCommonOrigin_iff _ _).mpr fun k ↦ by
      funext c; simp only [concreteFiveValentFan_apply, Pi.zero_apply]
      exact_mod_cast fan_origin_int k c
  have hfan : FanEdgeInteriorC1 concreteFiveValentFan :=
    (fanEdgeInteriorC1_iff _).mpr fun k ↦ (adjacentC1ExceptOrigin_iff _ _).mpr
      ⟨(adjacentC0_iff_eval _ _).mpr fun u ↦ by
          simp only [bicubicPatchEval_v_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          funext c
          simp only [concreteFiveValentFan_apply]
          exact_mod_cast fan_c0_int k i c,
        fun i hi ↦ by
          funext c
          simp only [Pi.sub_apply, concreteFiveValentFan_apply]
          exact_mod_cast fan_c1_int k i c hi⟩
  have hz : ∀ k : ZMod 5,
      concreteFiveValentFan k 1 1 2 = 0 ∧ concreteFiveValentFan k 1 0 2 = 0 ∧
      concreteFiveValentFan k 0 1 2 = 0 ∧ concreteFiveValentFan k 0 0 2 = 0 := fun k ↦ by
    simp only [concreteFiveValentFan_apply]
    exact ⟨by exact_mod_cast (fan_z_int k).1, by exact_mod_cast (fan_z_int k).2.1,
      by exact_mod_cast (fan_z_int k).2.2.1, by exact_mod_cast (fan_z_int k).2.2.2⟩
  have hsum : ∑ k : ZMod 5, concreteFiveValentFan k 1 1 = 0 := by
    funext c
    simp only [Finset.sum_apply, Pi.zero_apply, concreteFiveValentFan_apply]
    exact_mod_cast fan_sum_int c
  have hccw : StrictCCWConvexAroundOrigin
      (fun k m ↦ concreteFiveValentFan k 1 1 ⟨m.val, by omega⟩) := by
    refine (strictCCWConvexAroundOrigin_iff _).mpr ⟨fun k ↦ ?_, fun k ↦ ?_, fun k m h1 h2 ↦ ?_⟩
    · simp only [det2_apply, concreteFiveValentFan_apply]
      exact_mod_cast fan_ccw_int.1 k
    · simp only [det2_apply, Pi.sub_apply, concreteFiveValentFan_apply]
      exact_mod_cast fan_ccw_int.2.1 k
    · simp only [det2_apply, Pi.sub_apply, concreteFiveValentFan_apply]
      exact_mod_cast fan_ccw_int.2.2 k m h1 h2
  have hreg : ∀ (k : ZMod 5) (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      (36 : ℝ) ≤ crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
        (bicubicPatchDv (concreteFiveValentFan k) u v) 2 ∧
      crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
        (bicubicPatchDv (concreteFiveValentFan k) u v) ≠ 0 := by
    intro k u v hu hv
    have hDu := bicubicPatchDu_eq_sum_diff (concreteFiveValentFan k) u v
    have hDv := bicubicPatchDv_eq_sum_diff (concreteFiveValentFan k) u v
    have hcross : crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
          (bicubicPatchDv (concreteFiveValentFan k) u v) 2 =
        ∑ i : Fin 3, ∑ j : Fin 4, ∑ i' : Fin 4, ∑ j' : Fin 3,
          (9 * (quadBernstein i u * cubicBernstein j v *
              cubicBernstein i' u * quadBernstein j' v)) *
            ((concreteFiveValentFan k i.succ j 0 - concreteFiveValentFan k i.castSucc j 0) *
               (concreteFiveValentFan k i' j'.succ 1 - concreteFiveValentFan k i' j'.castSucc 1) -
             (concreteFiveValentFan k i.succ j 1 - concreteFiveValentFan k i.castSucc j 1) *
               (concreteFiveValentFan k i' j'.succ 0 -
                 concreteFiveValentFan k i' j'.castSucc 0)) := by
      rw [hDu]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply]
      rw [hDv]
      simp only [map_sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
        cross_apply, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      change (3 * quadBernstein i u * cubicBernstein j v) *
          ((3 * cubicBernstein i' u * quadBernstein j' v) *
            ((concreteFiveValentFan k i.succ j 0 - concreteFiveValentFan k i.castSucc j 0) *
               (concreteFiveValentFan k i' j'.succ 1 - concreteFiveValentFan k i' j'.castSucc 1) -
             (concreteFiveValentFan k i.succ j 1 - concreteFiveValentFan k i.castSucc j 1) *
               (concreteFiveValentFan k i' j'.succ 0 -
                 concreteFiveValentFan k i' j'.castSucc 0))) = _
      ring
    have hle : (36 : ℝ) ≤ crossProduct (bicubicPatchDu (concreteFiveValentFan k) u v)
        (bicubicPatchDv (concreteFiveValentFan k) u v) 2 := by
      rw [hcross]
      have hnonneg : ∀ i j i' j', 0 ≤ quadBernstein i u * cubicBernstein j v *
          cubicBernstein i' u * quadBernstein j' v := fun i j i' j' ↦ by
        have a1 := quadBernstein_nonneg i hu.1 hu.2
        have a2 := cubicBernstein_nonneg j hv.1 hv.2
        have a3 := cubicBernstein_nonneg i' hu.1 hu.2
        have a4 := quadBernstein_nonneg j' hv.1 hv.2
        positivity
      have hterm : ∀ i j i' j',
          36 * (quadBernstein i u * cubicBernstein j v *
              cubicBernstein i' u * quadBernstein j' v) ≤
            (9 * (quadBernstein i u * cubicBernstein j v *
                cubicBernstein i' u * quadBernstein j' v)) *
              ((concreteFiveValentFan k i.succ j 0 - concreteFiveValentFan k i.castSucc j 0) *
                 (concreteFiveValentFan k i' j'.succ 1 -
                   concreteFiveValentFan k i' j'.castSucc 1) -
               (concreteFiveValentFan k i.succ j 1 - concreteFiveValentFan k i.castSucc j 1) *
                 (concreteFiveValentFan k i' j'.succ 0 -
                   concreteFiveValentFan k i' j'.castSucc 0)) := by
        intro i j i' j'
        have hdet : (4 : ℝ) ≤
            (concreteFiveValentFan k i.succ j 0 - concreteFiveValentFan k i.castSucc j 0) *
              (concreteFiveValentFan k i' j'.succ 1 - concreteFiveValentFan k i' j'.castSucc 1) -
            (concreteFiveValentFan k i.succ j 1 - concreteFiveValentFan k i.castSucc j 1) *
              (concreteFiveValentFan k i' j'.succ 0 -
                concreteFiveValentFan k i' j'.castSucc 0) := by
          simp only [concreteFiveValentFan_apply]
          exact_mod_cast fan_reg_int k i j i' j'
        have hw := hnonneg i j i' j'
        nlinarith
      have hsum36 : ∑ i : Fin 3, ∑ j : Fin 4, ∑ i' : Fin 4, ∑ j' : Fin 3,
          36 * (quadBernstein i u * cubicBernstein j v *
            cubicBernstein i' u * quadBernstein j' v) = 36 := by
        simp only [← Finset.mul_sum, sum_quadBernstein, mul_one, sum_cubicBernstein]
      calc
        (36 : ℝ) = ∑ i : Fin 3, ∑ j : Fin 4, ∑ i' : Fin 4, ∑ j' : Fin 3,
            36 * (quadBernstein i u * cubicBernstein j v *
              cubicBernstein i' u * quadBernstein j' v) := hsum36.symm
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ hterm i j i' j'
    refine ⟨hle, fun hzero ↦ ?_⟩
    rw [hzero, Pi.zero_apply] at hle
    linarith
  exact ⟨hO, hfan, ⟨hz, hsum⟩, hccw, hreg⟩

/-- On `concreteFiveValentFan`, the `MDC` subdivided spoke midpoint at `(0, 1)` equals
`(1/4) • (V_k + V_{k+1})` for every `k : ZMod 5`, confirming the boundary-scaling formula in
`article.tex:430, 496` (Figure 9(b), `images/3.png`). -/
theorem concreteFiveValentFan_mdc_spokeMidpoint (k : ZMod 5) :
    mdcSubpatch (concreteFiveValentFan k) 0 1 =
      (1 / 4 : ℝ) • (concreteFiveValentFan k 1 1 + concreteFiveValentFan (k + 1) 1 1) := by
  have hst := concreteFiveValentFan_nonvacuous_standing_hypotheses
  have hO0 : concreteFiveValentFan k 0 0 = 0 := (hasCommonOrigin_iff _ _).mp hst.1 k
  have h01 : concreteFiveValentFan k 0 1 =
      (1 / 2 : ℝ) • (concreteFiveValentFan k 1 1 + concreteFiveValentFan (k + 1) 1 1) :=
    fanEdgeInteriorC1_corner_midpoint hst.2.1 k
  rw [(mdcSubpatch_origin_ring hO0).2.2.1, h01, smul_smul]
  norm_num

end FiveValentFan

end Papers.arxiv_2402_04319
