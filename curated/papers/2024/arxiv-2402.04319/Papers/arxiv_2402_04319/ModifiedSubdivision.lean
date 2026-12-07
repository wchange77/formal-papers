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

public import Papers.arxiv_2402_04319.Kernels
public import Papers.arxiv_2402_04319.ExtraordinaryVertex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modified de Casteljau Subdivision and All-Depth Smooth Stitching

This module formalizes Section 4 and the continuity and hierarchical
stitching properties of the modified de Casteljau (`MDC`) subdivision algorithm from Zarrinmehr,
Akleman, and Chen (`arXiv:2402.04319v1`). All results hold under standard Lean axioms.

## Main declarations

* `mdcSubpatchQuadrant`, `mdcSubpatchQuadrant_transpose`, `mdcSubpatchQuadrant_sub_dcSubpatch`,
  `mdcSubpatchQuadrant_eq_dc_iff_zero_twists`, `mdcSubpatchQuadrant_eq_mdcCornerMod`:
  four-quadrant `MDC` subdivision operator, exact twist residuals, and level-1 corner-modified
  de Casteljau characterization.
* `mdcSubpatchQuadrant_adjacentSameDirC2_bottom`, `mdcSubpatchQuadrant_adjacentSameDirC2_top`,
  `mdcSubpatchQuadrant_adjacentSameDirC2_horiz`, `mdc_step1_eval_du_duu_eq_u`,
  `mdc_step1_eval_dv_dvv_eq_v`: exact step-1 $C^2$ stitching across all four internal seams.
* `mdcSubpatchQuadrant_boundary_v_zero_left` and symmetric edge theorems: exact outer boundary
  curve preservation along all four edges of the patch.
* `mdcSubpatch_origin_ring`, `mdc_preserves_unbrokenLineC1`, `mdc_preserves_unbrokenLineG1`,
  `mdcIterBL`, `mdcIterBL_origin_ring`, `mdcIterBL_preserves_inPlaneAtOrigin`: planar 1-ring
  unbroken-line and tangent-plane preservation around extraordinary vertices of any valence `K`.
* `mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl`,
  `mdcSubpatchQuadrant_promotes_adjacentC1_br`, `edgeDescendantFullMDC`,
  `edgeDescendantHierMDC`, `mdcIterBL_preserves_unbrokenLineC1`: all-depth edge $C^1$
  stitching for both full `MDC` and hierarchical `MDC + DC` subdivision.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

section ControlPointHelpers

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma bicubicPatchEval_injective {P Q : Fin 4 → Fin 4 → E}
    (h : ∀ u v : ℝ, bicubicPatchEval P u v = bicubicPatchEval Q u v) : P = Q := by
  have hv : ∀ (u : ℝ) (j : Fin 4),
      ∑ i : Fin 4, cubicBernstein i u • (P i j - Q i j) = 0 := by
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

private lemma adjacentC0_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentC0 P Q ↔ ∀ i : Fin 4, P i 0 = Q i 0 := by
  rw [adjacentC0_iff_eval]
  refine ⟨fun h i ↦ ?_, fun h u ↦ ?_⟩
  · have hlin : ∀ u : ℝ, ∑ k : Fin 4, cubicBernstein k u • (P k 0 - Q k 0) = 0 := fun u ↦ by
      have hu := h u
      simp only [bicubicPatchEval_v_zero] at hu
      simp only [smul_sub, Finset.sum_sub_distrib, hu, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin i)
  · simp only [bicubicPatchEval_v_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

private lemma adjacentC1_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentC1 P Q ↔ AdjacentC0 P Q ∧ ∀ i : Fin 4, P i 1 - P i 0 = Q i 0 - Q i 1 := by
  rw [adjacentC1_iff_eval_and_dv, ← adjacentC0_iff_eval]
  refine and_congr_right fun _ ↦ ⟨fun hdv i ↦ ?_, fun h1 u ↦ ?_⟩
  · have hlin : ∀ u : ℝ,
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1)) = 0 := by
      intro u
      have hu := congrArg ((1 / 3 : ℝ) • ·) (hdv u)
      simp only [bicubicPatchDv_zero, smul_neg, smul_smul,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul] at hu
      calc
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1))
          = (∑ k : Fin 4, cubicBernstein k u • (P k 1 - P k 0)) +
              (∑ k : Fin 4, cubicBernstein k u • (Q k 1 - Q k 0)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by module
        _ = 0 := by rw [hu, neg_add_cancel]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin i)
  · simp only [bicubicPatchDv_zero, ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 i, neg_sub]

private lemma adjacentSameDirC0_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentSameDirC0 P Q ↔ ∀ j : Fin 4, P 3 j = Q 0 j := by
  rw [adjacentSameDirC0_iff_eval]
  refine ⟨fun h j ↦ ?_, fun h v ↦ ?_⟩
  · have hlin : ∀ v : ℝ, ∑ k : Fin 4, cubicBernstein k v • (P 3 k - Q 0 k) = 0 := fun v ↦ by
      have hv := h v
      simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero] at hv
      simp only [smul_sub, Finset.sum_sub_distrib, hv, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)
  · simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

private lemma adjacentSameDirC1_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentSameDirC1 P Q ↔
      AdjacentSameDirC0 P Q ∧ ∀ j : Fin 4, P 3 j - P 2 j = Q 1 j - Q 0 j := by
  rw [adjacentSameDirC1_iff_eval_and_du, ← adjacentSameDirC0_iff_eval]
  refine and_congr_right fun _ ↦ ⟨fun hdu j ↦ ?_, fun h1 v ↦ ?_⟩
  · have hlin : ∀ v : ℝ,
        ∑ k : Fin 4, cubicBernstein k v • ((P 3 k - P 2 k) - (Q 1 k - Q 0 k)) = 0 := by
      intro v
      have hv := congrArg ((1 / 3 : ℝ) • ·) (hdu v)
      simp only [bicubicPatchDu_one, bicubicPatchDu_zero, smul_smul,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul] at hv
      simp only [smul_sub, Finset.sum_sub_distrib]
      have hsub :
          ∑ k : Fin 4, cubicBernstein k v • (P 3 k - P 2 k) -
            ∑ k : Fin 4, cubicBernstein k v • (Q 1 k - Q 0 k) = 0 := by
        rw [hv, sub_self]
      simpa only [smul_sub, Finset.sum_sub_distrib] using hsub
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)
  · simp only [bicubicPatchDu_one, bicubicPatchDu_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]

private lemma adjacentSameDirC2_iff_ctrl {P Q : Fin 4 → Fin 4 → E} :
    AdjacentSameDirC2 P Q ↔
      AdjacentSameDirC1 P Q ∧
        ∀ j : Fin 4, P 3 j - (2 : ℝ) • P 2 j + P 1 j = Q 2 j - (2 : ℝ) • Q 1 j + Q 0 j := by
  rw [adjacentSameDirC2_iff_eval_du_duu, ← and_assoc, ← adjacentSameDirC1_iff_eval_and_du]
  refine and_congr_right fun _ ↦ ⟨fun hduu j ↦ ?_, fun h2 v ↦ ?_⟩
  · have hlin : ∀ v : ℝ,
        ∑ k : Fin 4, cubicBernstein k v •
          ((P 3 k - (2 : ℝ) • P 2 k + P 1 k) - (Q 2 k - (2 : ℝ) • Q 1 k + Q 0 k)) = 0 := by
      intro v
      have hv := congrArg ((1 / 6 : ℝ) • ·) (hduu v)
      simp only [bicubicPatchDuu_one, bicubicPatchDuu_zero, smul_smul,
        show (1 / 6 : ℝ) * 6 = 1 by norm_num, one_smul] at hv
      calc
        ∑ k : Fin 4, cubicBernstein k v •
            ((P 3 k - (2 : ℝ) • P 2 k + P 1 k) - (Q 2 k - (2 : ℝ) • Q 1 k + Q 0 k))
          = (∑ k : Fin 4, cubicBernstein k v • (P 3 k - (2 : ℝ) • P 2 k + P 1 k)) -
              (∑ k : Fin 4, cubicBernstein k v • (Q 0 k - (2 : ℝ) • Q 1 k + Q 2 k)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by module
        _ = 0 := by rw [hv, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)
  · simp only [bicubicPatchDuu_one, bicubicPatchDuu_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]; module

end ControlPointHelpers

/-! ### 1. Four-Quadrant `MDC` Subdivision Operator -/

section QuadrantMDC

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Four-quadrant modified de Casteljau subdivision producing subpatches `(qu, qv)`
(`(0,0)` bottom-left, `(1,0)` bottom-right, `(0,1)` top-left, `(1,1)` top-right) by
conjugating `mdcSubpatch` with `D_4` grid reflections (`article.tex:498`). -/
noncomputable def mdcSubpatchQuadrant (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    Fin 4 → Fin 4 → E :=
  if qu = 0 then
    if qv = 0 then mdcSubpatch P else reflectGridV (mdcSubpatch (reflectGridV P))
  else
    if qv = 0 then reflectGridU (mdcSubpatch (reflectGridU P))
    else reflectGridUV (mdcSubpatch (reflectGridUV P))

theorem mdcSubpatchQuadrant_def (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    mdcSubpatchQuadrant P qu qv =
      if qu = 0 then
        if qv = 0 then mdcSubpatch P else reflectGridV (mdcSubpatch (reflectGridV P))
      else
        if qv = 0 then reflectGridU (mdcSubpatch (reflectGridU P))
        else reflectGridUV (mdcSubpatch (reflectGridUV P)) := by
  rfl

@[simp]
theorem mdcSubpatchQuadrant_apply (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) (m n : Fin 4) :
    mdcSubpatchQuadrant P qu qv m n =
      (if qu = 0 then
        if qv = 0 then mdcSubpatch P else reflectGridV (mdcSubpatch (reflectGridV P))
      else
        if qv = 0 then reflectGridU (mdcSubpatch (reflectGridU P))
        else reflectGridUV (mdcSubpatch (reflectGridUV P))) m n := by
  rfl

@[simp]
theorem mdcSubpatchQuadrant_bl (P : Fin 4 → Fin 4 → E) :
    mdcSubpatchQuadrant P 0 0 = mdcSubpatch P := by
  simp [mdcSubpatchQuadrant_def]

@[simp]
theorem mdcSubpatchQuadrant_br (P : Fin 4 → Fin 4 → E) :
    mdcSubpatchQuadrant P 1 0 = reflectGridU (mdcSubpatch (reflectGridU P)) := by
  simp [mdcSubpatchQuadrant_def]

@[simp]
theorem mdcSubpatchQuadrant_tl (P : Fin 4 → Fin 4 → E) :
    mdcSubpatchQuadrant P 0 1 = reflectGridV (mdcSubpatch (reflectGridV P)) := by
  simp [mdcSubpatchQuadrant_def]

@[simp]
theorem mdcSubpatchQuadrant_tr (P : Fin 4 → Fin 4 → E) :
    mdcSubpatchQuadrant P 1 1 = reflectGridUV (mdcSubpatch (reflectGridUV P)) := by
  simp [mdcSubpatchQuadrant_def]

private lemma fin2_eq_zero_or_one (q : Fin 2) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private lemma fin4_eq (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  fin_cases q <;> simp

theorem mdcSubpatchQuadrant_transpose (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    transposeGrid (mdcSubpatchQuadrant P qu qv) =
      mdcSubpatchQuadrant (transposeGrid P) qv qu := by
  rcases fin2_eq_zero_or_one qu with rfl | rfl <;> rcases fin2_eq_zero_or_one qv with rfl | rfl
  · simp [mdcSubpatch_transpose]
  · simp [transposeGrid_reflectGridV, mdcSubpatch_transpose]
  · simp [transposeGrid_reflectGridU, mdcSubpatch_transpose]
  · simp [transposeGrid_reflectGridUV, mdcSubpatch_transpose]

theorem bicubicPatchEval_reflectGridU (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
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

theorem bicubicPatchEval_reflectGridV (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (reflectGridV P) u v = bicubicPatchEval P u (1 - v) := by
  rw [← bicubicPatchEval_transpose, show (fun i j ↦ reflectGridV P j i) =
    reflectGridU (transposeGrid P) by funext i j; simp [reflectGridU_apply,
      reflectGridV_apply, transposeGrid_apply],
    bicubicPatchEval_reflectGridU, transposeGrid_def, bicubicPatchEval_transpose]

theorem bicubicPatchEval_reflectGridUV (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (reflectGridUV P) u v = bicubicPatchEval P (1 - u) (1 - v) := by
  rw [reflectGridUV_eq_reflectGridU_reflectGridV, bicubicPatchEval_reflectGridU,
    bicubicPatchEval_reflectGridV]

private lemma deCasteljauSubpatch_reflectGrid (P : Fin 4 → Fin 4 → E) :
    deCasteljauSubpatch P 1 0 = reflectGridU (deCasteljauSubpatch (reflectGridU P) 0 0) ∧
    deCasteljauSubpatch P 0 1 = reflectGridV (deCasteljauSubpatch (reflectGridV P) 0 0) ∧
    deCasteljauSubpatch P 1 1 = reflectGridUV (deCasteljauSubpatch (reflectGridUV P) 0 0) := by
  refine ⟨bicubicPatchEval_injective fun u v ↦ ?_, bicubicPatchEval_injective fun u v ↦ ?_,
      bicubicPatchEval_injective fun u v ↦ ?_⟩
  · rw [bicubicPatchEval_deCasteljauSubpatch_br, bicubicPatchEval_reflectGridU,
      bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_reflectGridU]
    ring_nf
  · rw [bicubicPatchEval_deCasteljauSubpatch_tl, bicubicPatchEval_reflectGridV,
      bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_reflectGridV]
    ring_nf
  · rw [bicubicPatchEval_deCasteljauSubpatch_tr, bicubicPatchEval_reflectGridUV,
      bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_reflectGridUV]
    ring_nf

private lemma deCasteljauSubpatch_transpose (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    transposeGrid (deCasteljauSubpatch P qu qv) =
      deCasteljauSubpatch (transposeGrid P) qv qu := by
  refine bicubicPatchEval_injective fun v u ↦ ?_
  rw [transposeGrid_def, bicubicPatchEval_transpose]
  rcases fin2_eq_zero_or_one qu with rfl | rfl <;> rcases fin2_eq_zero_or_one qv with rfl | rfl
  · rw [bicubicPatchEval_deCasteljauSubpatch_bl, bicubicPatchEval_deCasteljauSubpatch_bl,
      transposeGrid_def]
    exact (bicubicPatchEval_transpose P (u / 2) (v / 2)).symm
  · rw [bicubicPatchEval_deCasteljauSubpatch_tl, bicubicPatchEval_deCasteljauSubpatch_br,
      transposeGrid_def]
    exact (bicubicPatchEval_transpose P (u / 2) ((v + 1) / 2)).symm
  · rw [bicubicPatchEval_deCasteljauSubpatch_br, bicubicPatchEval_deCasteljauSubpatch_tl,
      transposeGrid_def]
    exact (bicubicPatchEval_transpose P ((u + 1) / 2) (v / 2)).symm
  · rw [bicubicPatchEval_deCasteljauSubpatch_tr, bicubicPatchEval_deCasteljauSubpatch_tr,
      transposeGrid_def]
    exact (bicubicPatchEval_transpose P ((u + 1) / 2) ((v + 1) / 2)).symm

theorem mdcSubpatchQuadrant_sub_dcSubpatch (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2)
    (m n : Fin 4) :
    mdcSubpatchQuadrant P qu qv m n - deCasteljauSubpatch P qu qv m n =
      let mi : ℕ := if qu = 0 then m.val else 3 - m.val
      let nj : ℕ := if qv = 0 then n.val else 3 - n.val
      match mi, nj with
      | 1, 1 => cornerTwist P qu qv
      | 2, 1 => (1 / 2 : ℝ) • cornerTwist P qu qv
      | 1, 2 => (1 / 2 : ℝ) • cornerTwist P qu qv
      | 2, 2 => (1 / 4 : ℝ) • cornerTwist P qu qv
      | 3, 1 => (1 / 4 : ℝ) • (cornerTwist P qu qv + cornerTwist P (qu + 1) qv)
      | 3, 2 => (1 / 8 : ℝ) • (cornerTwist P qu qv + cornerTwist P (qu + 1) qv)
      | 1, 3 => (1 / 4 : ℝ) • (cornerTwist P qu qv + cornerTwist P qu (qv + 1))
      | 2, 3 => (1 / 8 : ℝ) • (cornerTwist P qu qv + cornerTwist P qu (qv + 1))
      | 3, 3 => (1 / 16 : ℝ) •
          (cornerTwist P qu qv + cornerTwist P (qu + 1) qv +
            cornerTwist P qu (qv + 1) + cornerTwist P (qu + 1) (qv + 1))
      | _, _ => 0 := by
  obtain ⟨hbr, htl, htr⟩ := deCasteljauSubpatch_reflectGrid P
  rcases fin2_eq_zero_or_one qu with rfl | rfl <;> rcases fin2_eq_zero_or_one qv with rfl | rfl
  · simp only [mdcSubpatchQuadrant_bl, ↓reduceIte, zero_add]
    exact mdcSubpatch_sub_dcSubpatch P m n
  · rw [mdcSubpatchQuadrant_tl, htl]
    simp only [reflectGridV_apply, ↓reduceIte, Fin.reduceEq, zero_add]
    rw [mdcSubpatch_sub_dcSubpatch (reflectGridV P) m ⟨3 - n.val, by omega⟩]
    simp only [cornerTwist_reflectGridV, zero_add, show (1 : Fin 2) + 1 = 0 by decide]
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq n with rfl | rfl | rfl | rfl <;> rfl
  · rw [mdcSubpatchQuadrant_br, hbr]
    simp only [reflectGridU_apply, Fin.reduceEq, ↓reduceIte, zero_add]
    rw [mdcSubpatch_sub_dcSubpatch (reflectGridU P) ⟨3 - m.val, by omega⟩ n]
    simp only [cornerTwist_reflectGridU, zero_add, show (1 : Fin 2) + 1 = 0 by decide]
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq n with rfl | rfl | rfl | rfl <;> rfl
  · rw [mdcSubpatchQuadrant_tr, htr]
    simp only [reflectGridUV_apply, Fin.reduceEq, ↓reduceIte]
    rw [mdcSubpatch_sub_dcSubpatch (reflectGridUV P)
      ⟨3 - m.val, by omega⟩ ⟨3 - n.val, by omega⟩]
    simp only [cornerTwist_reflectGridUV, zero_add, show (1 : Fin 2) + 1 = 0 by decide]
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq n with rfl | rfl | rfl | rfl <;> rfl

theorem mdcSubpatchQuadrant_eq_dc_iff_zero_twists (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    mdcSubpatchQuadrant P qu qv = deCasteljauSubpatch P qu qv ↔
      ∀ a b : Fin 2, cornerTwist P a b = 0 := by
  obtain ⟨hbr, htl, htr⟩ := deCasteljauSubpatch_reflectGrid P
  rcases fin2_eq_zero_or_one qu with rfl | rfl <;> rcases fin2_eq_zero_or_one qv with rfl | rfl
  · simpa only [mdcSubpatchQuadrant_bl] using mdcSubpatch_eq_dc_iff_zero_twists P
  · rw [mdcSubpatchQuadrant_tl, htl]
    refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg reflectGridV h
      rw [reflectGridV_reflectGridV, reflectGridV_reflectGridV] at h'
      have hw := (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridV P)).mp h' a (b + 1)
      simpa only [cornerTwist_reflectGridV, add_assoc,
        show (1 : Fin 2) + 1 = 0 by decide, add_zero] using hw
    · congr 1
      exact (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridV P)).mpr
        fun a b ↦ by rw [cornerTwist_reflectGridV]; exact h a (b + 1)
  · rw [mdcSubpatchQuadrant_br, hbr]
    refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg reflectGridU h
      rw [reflectGridU_reflectGridU, reflectGridU_reflectGridU] at h'
      have hw := (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridU P)).mp h' (a + 1) b
      simpa only [cornerTwist_reflectGridU, add_assoc,
        show (1 : Fin 2) + 1 = 0 by decide, add_zero] using hw
    · congr 1
      exact (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridU P)).mpr
        fun a b ↦ by rw [cornerTwist_reflectGridU]; exact h (a + 1) b
  · rw [mdcSubpatchQuadrant_tr, htr]
    refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg reflectGridUV h
      rw [reflectGridUV_reflectGridUV, reflectGridUV_reflectGridUV] at h'
      have hw := (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridUV P)).mp h' (a + 1) (b + 1)
      simpa only [cornerTwist_reflectGridUV, add_assoc,
        show (1 : Fin 2) + 1 = 0 by decide, add_zero] using hw
    · congr 1
      exact (mdcSubpatch_eq_dc_iff_zero_twists (reflectGridUV P)).mpr
        fun a b ↦ by rw [cornerTwist_reflectGridUV]; exact h (a + 1) (b + 1)

/-- General four-quadrant subpatch assembly from boundary grid `P` and level-1 centers `Q1`. -/
noncomputable def subpatchFromLevel1 (P : Fin 4 → Fin 4 → E) (Q1 : Fin 3 → Fin 3 → E)
    (qu qv : Fin 2) : Fin 4 → Fin 4 → E :=
  if qu = 0 then
    if qv = 0 then blSubpatchFromLevel1 P Q1
    else reflectGridV (blSubpatchFromLevel1 (reflectGridV P)
      (fun a b ↦ Q1 a ⟨2 - b.val, by omega⟩))
  else
    if qv = 0 then reflectGridU (blSubpatchFromLevel1 (reflectGridU P)
      (fun a b ↦ Q1 ⟨2 - a.val, by omega⟩ b))
    else reflectGridUV (blSubpatchFromLevel1 (reflectGridUV P)
      (fun a b ↦ Q1 ⟨2 - a.val, by omega⟩ ⟨2 - b.val, by omega⟩))

theorem subpatchFromLevel1_def (P : Fin 4 → Fin 4 → E) (Q1 : Fin 3 → Fin 3 → E)
    (qu qv : Fin 2) :
    subpatchFromLevel1 P Q1 qu qv =
      if qu = 0 then
        if qv = 0 then blSubpatchFromLevel1 P Q1
        else reflectGridV (blSubpatchFromLevel1 (reflectGridV P)
          (fun a b ↦ Q1 a ⟨2 - b.val, by omega⟩))
      else
        if qv = 0 then reflectGridU (blSubpatchFromLevel1 (reflectGridU P)
          (fun a b ↦ Q1 ⟨2 - a.val, by omega⟩ b))
        else reflectGridUV (blSubpatchFromLevel1 (reflectGridUV P)
          (fun a b ↦ Q1 ⟨2 - a.val, by omega⟩ ⟨2 - b.val, by omega⟩)) := by
  rfl

/-- Four-quadrant iterative level-1 corner-modified de Casteljau subpatch (`article.tex:498`). -/
noncomputable def mdcCornerModDeCasteljauQuadrant (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    Fin 4 → Fin 4 → E :=
  subpatchFromLevel1 P (mdcLevel1 P) qu qv

theorem mdcCornerModDeCasteljauQuadrant_def (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    mdcCornerModDeCasteljauQuadrant P qu qv = subpatchFromLevel1 P (mdcLevel1 P) qu qv := by
  rfl

@[simp]
theorem mdcCornerModDeCasteljauQuadrant_apply (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2)
    (m n : Fin 4) :
    mdcCornerModDeCasteljauQuadrant P qu qv m n =
      subpatchFromLevel1 P (mdcLevel1 P) qu qv m n := by
  rfl

theorem mdcSubpatchQuadrant_eq_mdcCornerMod (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    mdcSubpatchQuadrant P qu qv = mdcCornerModDeCasteljauQuadrant P qu qv := by
  rw [mdcCornerModDeCasteljauQuadrant_def, subpatchFromLevel1_def]
  rcases fin2_eq_zero_or_one qu with rfl | rfl <;> rcases fin2_eq_zero_or_one qv with rfl | rfl
  · simp only [mdcSubpatchQuadrant_bl, ↓reduceIte]
    exact (mdcSubpatch_eq_mdcCornerModDeCasteljau P).trans (mdcCornerModDeCasteljau_def P)
  · simp only [mdcSubpatchQuadrant_tl, ↓reduceIte, Fin.reduceEq]
    congr 1
    rw [mdcSubpatch_eq_mdcCornerModDeCasteljau, mdcCornerModDeCasteljau_def]
    congr 1
    funext a b
    exact mdcLevel1_reflectGridV P a b
  · simp only [mdcSubpatchQuadrant_br, Fin.reduceEq, ↓reduceIte]
    congr 1
    rw [mdcSubpatch_eq_mdcCornerModDeCasteljau, mdcCornerModDeCasteljau_def]
    congr 1
    funext a b
    exact mdcLevel1_reflectGridU P a b
  · simp only [mdcSubpatchQuadrant_tr, Fin.reduceEq, ↓reduceIte]
    congr 1
    rw [mdcSubpatch_eq_mdcCornerModDeCasteljau, mdcCornerModDeCasteljau_def]
    congr 1
    funext a b
    exact mdcLevel1_reflectGridUV P a b

private lemma dcLevel3_dcLevel2_eq (Q1 : Fin 3 → Fin 3 → E) :
    dcLevel3 (dcLevel2 Q1) = (1 / 16 : ℝ) •
      (Q1 0 0 + (2 : ℝ) • Q1 1 0 + Q1 2 0 + (2 : ℝ) • Q1 0 1 + (4 : ℝ) • Q1 1 1 +
        (2 : ℝ) • Q1 2 1 + Q1 0 2 + (2 : ℝ) • Q1 1 2 + Q1 2 2) := by
  have hc0 : (0 : Fin 2).castSucc = 0 := rfl
  have hc1 : (1 : Fin 2).castSucc = 1 := rfl
  have hs0 : (0 : Fin 2).succ = 1 := rfl
  have hs1 : (1 : Fin 2).succ = 2 := rfl
  simp only [dcLevel3_apply, dcLevel2_apply, hc0, hc1, hs0, hs1]
  module

theorem mdcSubpatchQuadrant_corner_averages (P : Fin 4 → Fin 4 → E) :
    mdcSubpatchQuadrant P 0 0 1 1 = mdcLevel1 P 0 0 ∧
    mdcSubpatchQuadrant P 1 0 2 1 = mdcLevel1 P 2 0 ∧
    mdcSubpatchQuadrant P 0 1 1 2 = mdcLevel1 P 0 2 ∧
    mdcSubpatchQuadrant P 1 1 2 2 = mdcLevel1 P 2 2 ∧
    mdcSubpatchQuadrant P 0 0 3 3 = dcLevel3 (dcLevel2 (mdcLevel1 P)) ∧
    mdcSubpatchQuadrant P 1 0 0 3 = dcLevel3 (dcLevel2 (mdcLevel1 P)) ∧
    mdcSubpatchQuadrant P 0 1 3 0 = dcLevel3 (dcLevel2 (mdcLevel1 P)) ∧
    mdcSubpatchQuadrant P 1 1 0 0 = dcLevel3 (dcLevel2 (mdcLevel1 P)) := by
  have hfi :
      (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧ (2 : Fin 4).val = 2 ∧
      (3 : Fin 4).val = 3 ∧
      (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 ∧
      (⟨3 - 0, by omega⟩ : Fin 4) = 3 ∧ (⟨3 - 3, by omega⟩ : Fin 4) = 0 ∧
      (⟨2 - 0, by omega⟩ : Fin 3) = 2 ∧ (⟨2 - 1, by omega⟩ : Fin 3) = 1 ∧
      (⟨2 - 2, by omega⟩ : Fin 3) = 0 := by decide
  simp only [mdcSubpatchQuadrant_eq_mdcCornerMod, mdcCornerModDeCasteljauQuadrant_apply,
    subpatchFromLevel1_def, ↓reduceIte, Fin.reduceEq, reflectGridU_apply, reflectGridV_apply,
    reflectGridUV_apply, blSubpatchFromLevel1_apply, hfi]
  refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_⟩ <;>
  · rw [dcLevel3_dcLevel2_eq, dcLevel3_dcLevel2_eq]
    simp only [hfi]
    module

end QuadrantMDC

/-! ### 2. Step-1 Internal $C^2$ Continuity (`article.tex:162, 168, 496–498`) -/

section Step1C2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma blSubpatchFromLevel1_adjacentSameDirC2 (P : Fin 4 → Fin 4 → E)
    (Q1 : Fin 3 → Fin 3 → E) :
    AdjacentSameDirC2 (blSubpatchFromLevel1 P Q1)
      (reflectGridU (blSubpatchFromLevel1 (reflectGridU P)
        (fun a b ↦ Q1 ⟨2 - a.val, by omega⟩ b))) := by
  refine adjacentSameDirC2_iff_ctrl.mpr ⟨adjacentSameDirC1_iff_ctrl.mpr
    ⟨adjacentSameDirC0_iff_ctrl.mpr fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · fin_cases j <;>
      simp [reflectGridU_apply, blSubpatchFromLevel1_apply, dcLevel2_apply, dcLevel3_apply] <;>
      module
  · fin_cases j <;>
      simp [reflectGridU_apply, blSubpatchFromLevel1_apply, dcLevel2_apply, dcLevel3_apply] <;>
      module
  · fin_cases j <;>
      simp [reflectGridU_apply, blSubpatchFromLevel1_apply, dcLevel2_apply, dcLevel3_apply] <;>
      module

private lemma reflectGridV_adjacentSameDirC2 {A B : Fin 4 → Fin 4 → E}
    (h : AdjacentSameDirC2 A B) :
    AdjacentSameDirC2 (reflectGridV A) (reflectGridV B) := by
  obtain ⟨h1, h2⟩ := adjacentSameDirC2_iff_ctrl.mp h
  obtain ⟨h0, h1'⟩ := adjacentSameDirC1_iff_ctrl.mp h1
  have h0' := adjacentSameDirC0_iff_ctrl.mp h0
  refine adjacentSameDirC2_iff_ctrl.mpr ⟨adjacentSameDirC1_iff_ctrl.mpr
    ⟨adjacentSameDirC0_iff_ctrl.mpr fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · simpa [reflectGridV_apply] using h0' ⟨3 - j.val, by omega⟩
  · simpa [reflectGridV_apply] using h1' ⟨3 - j.val, by omega⟩
  · simpa [reflectGridV_apply] using h2 ⟨3 - j.val, by omega⟩

theorem mdcSubpatchQuadrant_adjacentSameDirC2_bottom (P : Fin 4 → Fin 4 → E) :
    AdjacentSameDirC2 (mdcSubpatchQuadrant P 0 0) (mdcSubpatchQuadrant P 1 0) := by
  rw [mdcSubpatchQuadrant_eq_mdcCornerMod, mdcSubpatchQuadrant_eq_mdcCornerMod,
    mdcCornerModDeCasteljauQuadrant_def, mdcCornerModDeCasteljauQuadrant_def,
    subpatchFromLevel1_def, subpatchFromLevel1_def]
  simp only [↓reduceIte, Fin.reduceEq]
  exact blSubpatchFromLevel1_adjacentSameDirC2 P (mdcLevel1 P)

theorem mdcSubpatchQuadrant_adjacentSameDirC2_top (P : Fin 4 → Fin 4 → E) :
    AdjacentSameDirC2 (mdcSubpatchQuadrant P 0 1) (mdcSubpatchQuadrant P 1 1) := by
  have hbot := reflectGridV_adjacentSameDirC2
    (mdcSubpatchQuadrant_adjacentSameDirC2_bottom (reflectGridV P))
  rw [mdcSubpatchQuadrant_bl, mdcSubpatchQuadrant_br,
    ← reflectGridUV_eq_reflectGridU_reflectGridV,
    ← reflectGridUV_eq_reflectGridV_reflectGridU] at hbot
  simpa only [mdcSubpatchQuadrant_tl, mdcSubpatchQuadrant_tr] using hbot

theorem mdcSubpatchQuadrant_adjacentSameDirC2_horiz (P : Fin 4 → Fin 4 → E) (qu : Fin 2) :
    AdjacentSameDirC2 (transposeGrid (mdcSubpatchQuadrant P qu 0))
      (transposeGrid (mdcSubpatchQuadrant P qu 1)) := by
  rw [mdcSubpatchQuadrant_transpose, mdcSubpatchQuadrant_transpose]
  rcases fin2_eq_zero_or_one qu with rfl | rfl
  · exact mdcSubpatchQuadrant_adjacentSameDirC2_bottom (transposeGrid P)
  · exact mdcSubpatchQuadrant_adjacentSameDirC2_top (transposeGrid P)

theorem mdc_step1_eval_du_duu_eq_u (P : Fin 4 → Fin 4 → E) (qv : Fin 2) (v : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 0 qv) 1 v =
      bicubicPatchEval (mdcSubpatchQuadrant P 1 qv) 0 v ∧
    bicubicPatchDu (mdcSubpatchQuadrant P 0 qv) 1 v =
      bicubicPatchDu (mdcSubpatchQuadrant P 1 qv) 0 v ∧
    bicubicPatchDuu (mdcSubpatchQuadrant P 0 qv) 1 v =
      bicubicPatchDuu (mdcSubpatchQuadrant P 1 qv) 0 v := by
  have hc2 : AdjacentSameDirC2 (mdcSubpatchQuadrant P 0 qv) (mdcSubpatchQuadrant P 1 qv) := by
    rcases fin2_eq_zero_or_one qv with rfl | rfl
    · exact mdcSubpatchQuadrant_adjacentSameDirC2_bottom P
    · exact mdcSubpatchQuadrant_adjacentSameDirC2_top P
  obtain ⟨he, hdu, hduu⟩ := (adjacentSameDirC2_iff_eval_du_duu _ _).mp hc2
  exact ⟨he v, hdu v, hduu v⟩

theorem mdc_step1_eval_dv_dvv_eq_v (P : Fin 4 → Fin 4 → E) (qu : Fin 2) (u : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P qu 0) u 1 =
      bicubicPatchEval (mdcSubpatchQuadrant P qu 1) u 0 ∧
    bicubicPatchDv (mdcSubpatchQuadrant P qu 0) u 1 =
      bicubicPatchDv (mdcSubpatchQuadrant P qu 1) u 0 ∧
    bicubicPatchDvv (mdcSubpatchQuadrant P qu 0) u 1 =
      bicubicPatchDvv (mdcSubpatchQuadrant P qu 1) u 0 := by
  obtain ⟨he, hdu, hduu⟩ :=
    (adjacentSameDirC2_iff_eval_du_duu _ _).mp (mdcSubpatchQuadrant_adjacentSameDirC2_horiz P qu)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [transposeGrid_def, bicubicPatchEval_transpose] using he u
  · simpa only [transposeGrid_def, bicubicPatchDu_transpose] using hdu u
  · simpa only [transposeGrid_def, bicubicPatchDuu_transpose] using hduu u

end Step1C2

/-! ### 3. Outer Boundary Curve Preservation (`article.tex:496, 500`) -/

section BoundaryPreservation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mdcSubpatchQuadrant_boundary_v_zero_left (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 0 0) u 0 = bicubicPatchEval P (u / 2) 0 := by
  simp only [mdcSubpatchQuadrant_bl, bicubicPatchEval_v_zero]
  have hrow : ∀ i : Fin 4, mdcSubpatch P i 0 = deCasteljauSubpatch P 0 0 i 0 :=
    mdcSubpatch_zero_row P
  simp_rw [hrow]
  simpa only [bicubicPatchEval_v_zero, zero_div] using bicubicPatchEval_deCasteljauSubpatch_bl P u 0

theorem mdcSubpatchQuadrant_boundary_v_zero_right (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 1 0) u 0 = bicubicPatchEval P ((u + 1) / 2) 0 := by
  rw [mdcSubpatchQuadrant_br, bicubicPatchEval_reflectGridU, ← mdcSubpatchQuadrant_bl,
    mdcSubpatchQuadrant_boundary_v_zero_left, bicubicPatchEval_reflectGridU]
  ring_nf

theorem mdcSubpatchQuadrant_boundary_v_one_left (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 0 1) u 1 = bicubicPatchEval P (u / 2) 1 := by
  rw [mdcSubpatchQuadrant_tl, bicubicPatchEval_reflectGridV, sub_self, ← mdcSubpatchQuadrant_bl,
    mdcSubpatchQuadrant_boundary_v_zero_left, bicubicPatchEval_reflectGridV, sub_zero]

theorem mdcSubpatchQuadrant_boundary_v_one_right (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 1 1) u 1 = bicubicPatchEval P ((u + 1) / 2) 1 := by
  rw [mdcSubpatchQuadrant_tr, bicubicPatchEval_reflectGridUV, sub_self, ← mdcSubpatchQuadrant_bl,
    mdcSubpatchQuadrant_boundary_v_zero_left, bicubicPatchEval_reflectGridUV, sub_zero]
  ring_nf

theorem mdcSubpatchQuadrant_boundary_u_zero_bottom (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 0 0) 0 v = bicubicPatchEval P 0 (v / 2) := by
  have h := mdcSubpatchQuadrant_boundary_v_zero_left (transposeGrid P) v
  rw [← mdcSubpatchQuadrant_transpose] at h
  simpa only [transposeGrid_def, bicubicPatchEval_transpose] using h

theorem mdcSubpatchQuadrant_boundary_u_zero_top (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 0 1) 0 v = bicubicPatchEval P 0 ((v + 1) / 2) := by
  have h := mdcSubpatchQuadrant_boundary_v_zero_right (transposeGrid P) v
  rw [← mdcSubpatchQuadrant_transpose] at h
  simpa only [transposeGrid_def, bicubicPatchEval_transpose] using h

theorem mdcSubpatchQuadrant_boundary_u_one_bottom (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 1 0) 1 v = bicubicPatchEval P 1 (v / 2) := by
  have h := mdcSubpatchQuadrant_boundary_v_one_left (transposeGrid P) v
  rw [← mdcSubpatchQuadrant_transpose] at h
  simpa only [transposeGrid_def, bicubicPatchEval_transpose] using h

theorem mdcSubpatchQuadrant_boundary_u_one_top (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval (mdcSubpatchQuadrant P 1 1) 1 v = bicubicPatchEval P 1 ((v + 1) / 2) := by
  have h := mdcSubpatchQuadrant_boundary_v_one_right (transposeGrid P) v
  rw [← mdcSubpatchQuadrant_transpose] at h
  simpa only [transposeGrid_def, bicubicPatchEval_transpose] using h

end BoundaryPreservation

/-! ### 4. Planar 1-Ring Unbroken-Line & $G^1$ Preservation at $O$ (`article.tex:168, 180, 492`) -/

section OriginRingPreservation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mdcSubpatch_origin_ring {P : Fin 4 → Fin 4 → E} (h0 : P 0 0 = 0) :
    mdcSubpatch P 0 0 = 0 ∧
    mdcSubpatch P 1 1 = (1 / 2 : ℝ) • P 1 1 ∧
    mdcSubpatch P 0 1 = (1 / 2 : ℝ) • P 0 1 ∧
    mdcSubpatch P 1 0 = (1 / 2 : ℝ) • P 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mdcSubpatch_zero_zero, h0]
  · rw [mdcSubpatch_one_one, h0, zero_add]
  · rw [mdcSubpatch_zero_one, h0, zero_add]
  · rw [mdcSubpatch_one_zero, h0, zero_add]

theorem mdc_preserves_inPlaneAtOrigin {S : Submodule ℝ E} {P : Fin 4 → Fin 4 → E}
    (h : InPlaneAtOrigin S P) : InPlaneAtOrigin S (mdcSubpatch P) := by
  rcases (inPlaneAtOrigin_iff _ _).mp h with ⟨h00, h10, h01, h11⟩
  obtain ⟨m00, m11, m01, m10⟩ := mdcSubpatch_origin_ring h00
  exact (inPlaneAtOrigin_iff _ _).mpr
    ⟨m00, m10 ▸ S.smul_mem (1 / 2) h10, m01 ▸ S.smul_mem (1 / 2) h01,
      m11 ▸ S.smul_mem (1 / 2) h11⟩

theorem mdc_preserves_unbrokenLineC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P) :
    UnbrokenLineC1 (fun k ↦ mdcSubpatch (P k) 1 1) (fun k ↦ mdcSubpatch (P k) 0 1) := by
  refine (unbrokenLineC1_iff _ _).mpr fun k ↦ ?_
  obtain ⟨_, hm11, hm01, _⟩ := mdcSubpatch_origin_ring (hasCommonOrigin_iff _ _ |>.mp hO k)
  obtain ⟨_, hnp11, _, _⟩ := mdcSubpatch_origin_ring (hasCommonOrigin_iff _ _ |>.mp hO (k + 1))
  rw [hm01, hm11, hnp11, fanEdgeInteriorC1_corner_midpoint hfan k]
  module

theorem mdc_preserves_unbrokenLineG1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → (Fin 2 → ℝ)}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P) :
    UnbrokenLineG1 (fun k ↦ mdcSubpatch (P k) 1 1) (fun k ↦ mdcSubpatch (P k) 0 1) :=
  unbrokenLineG1_of_unbrokenLineC1 (mdc_preserves_unbrokenLineC1 hO hfan)

/-- Iterated bottom-left `MDC` subdivision of depth `d` around `(0, 0)`. -/
noncomputable def mdcIterBL (P : Fin 4 → Fin 4 → E) : ℕ → Fin 4 → Fin 4 → E
  | 0 => P
  | d + 1 => mdcSubpatch (mdcIterBL P d)

@[simp]
theorem mdcIterBL_zero (P : Fin 4 → Fin 4 → E) : mdcIterBL P 0 = P := by
  rfl

@[simp]
theorem mdcIterBL_succ (P : Fin 4 → Fin 4 → E) (d : ℕ) :
    mdcIterBL P (d + 1) = mdcSubpatch (mdcIterBL P d) := by
  rfl

theorem mdcIterBL_origin_ring {P : Fin 4 → Fin 4 → E} (h0 : P 0 0 = 0) :
    ∀ d : ℕ,
      mdcIterBL P d 0 0 = 0 ∧
      mdcIterBL P d 1 1 = ((1 / 2 : ℝ) ^ d) • P 1 1 ∧
      mdcIterBL P d 0 1 = ((1 / 2 : ℝ) ^ d) • P 0 1 ∧
      mdcIterBL P d 1 0 = ((1 / 2 : ℝ) ^ d) • P 1 0 := by
  intro d
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    obtain ⟨ih00, ih11, ih01, ih10⟩ := ih
    obtain ⟨m00, m11, m01, m10⟩ := mdcSubpatch_origin_ring ih00
    refine ⟨m00, ?_, ?_, ?_⟩
    · rw [mdcIterBL_succ, m11, ih11, smul_smul, ← pow_succ']
    · rw [mdcIterBL_succ, m01, ih01, smul_smul, ← pow_succ']
    · rw [mdcIterBL_succ, m10, ih10, smul_smul, ← pow_succ']

theorem mdcIterBL_preserves_inPlaneAtOrigin {S : Submodule ℝ E} {P : Fin 4 → Fin 4 → E}
    (h : InPlaneAtOrigin S P) : ∀ d : ℕ, InPlaneAtOrigin S (mdcIterBL P d) := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih => exact mdc_preserves_inPlaneAtOrigin ih

end OriginRingPreservation

/-! ### 5. All-Depth Edge $C^1$ Stitching along Extraordinary Edges (`article.tex:65, 170, 500`) -/

section AllDepthStitching

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma dcWeight1D_zero (j : Fin 4) :
    dcWeight1D 0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> rw [dcWeight1D_apply] <;> decide

private lemma dcWeight1D_one (j : Fin 4) :
    dcWeight1D 1 j = if j = 0 ∨ j = 1 then 1 else 0 := by
  fin_cases j <;> rw [dcWeight1D_apply] <;> decide

private lemma mdcSubpatch_bl_c0 {A B : Fin 4 → Fin 4 → E} (h0 : AdjacentC0 A B) :
    AdjacentC0 (mdcSubpatch A) (mdcSubpatch B) := by
  have hc0 := adjacentC0_iff_ctrl.mp h0
  refine adjacentC0_iff_ctrl.mpr fun m ↦ ?_
  rw [mdcSubpatch_zero_row, mdcSubpatch_zero_row, ← dcSubpatch_eq_deCasteljauSubpatch,
    ← dcSubpatch_eq_deCasteljauSubpatch]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_four, dcWeightTable_apply, dcWeight1D_zero, ↓reduceIte,
    Fin.reduceEq, mul_zero, Int.cast_zero, zero_div, zero_smul, add_zero, hc0 i]

private lemma mdcSubpatch_bl_c1_diff (P : Fin 4 → Fin 4 → E) :
    (mdcSubpatch P 0 1 - mdcSubpatch P 0 0 = (1 / 2 : ℝ) • (P 0 1 - P 0 0)) ∧
    (mdcSubpatch P 1 1 - mdcSubpatch P 1 0 = (1 / 2 : ℝ) • (P 1 1 - P 1 0)) ∧
    (mdcSubpatch P 2 1 - mdcSubpatch P 2 0 =
      (3 / 8 : ℝ) • (P 1 1 - P 1 0) + (1 / 8 : ℝ) • (P 2 1 - P 2 0)) ∧
    (mdcSubpatch P 3 1 - mdcSubpatch P 3 0 =
      (1 / 4 : ℝ) • (P 1 1 - P 1 0) + (1 / 4 : ℝ) • (P 2 1 - P 2 0)) := by
  have hv4 :
      (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧ (2 : Fin 4).val = 2 ∧
      (3 : Fin 4).val = 3 := by decide
  have hv3 :
      (0 : Fin 3).val = 0 ∧ (1 : Fin 3).val = 1 ∧ (2 : Fin 3).val = 2 := by decide
  have h00 : mdcLevel1 P 0 0 = (1 / 2 : ℝ) • (P 0 0 + P 1 1) := by
    simp only [mdcLevel1_apply, hv3]
  have h10 : mdcLevel1 P 1 0 =
      (1 / 4 : ℝ) • (P 1 0 + P 2 0 + P 1 1 + P 2 1) := by
    have hc1 : (1 : Fin 3).castSucc = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hc0 : (0 : Fin 3).castSucc = 0 := rfl
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    simp only [mdcLevel1_apply, hv3, dcLevel1_apply, hc1, hs1, hc0, hs0]
  have h20 : mdcLevel1 P 2 0 = (1 / 2 : ℝ) • (P 3 0 + P 2 1) := by
    simp only [mdcLevel1_apply, hv3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mdcSubpatch_zero_one, mdcSubpatch_zero_zero]; module
  · rw [mdcSubpatch_one_one, mdcSubpatch_one_zero]; module
  · simp only [mdcSubpatch_eq_mdcCornerModDeCasteljau, mdcCornerModDeCasteljau_apply,
      blSubpatchFromLevel1_apply, hv4, h00, h10]
    module
  · simp only [mdcSubpatch_eq_mdcCornerModDeCasteljau, mdcCornerModDeCasteljau_apply,
      blSubpatchFromLevel1_apply, hv4, h00, h10, h20]
    module

theorem mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl {A B : Fin 4 → Fin 4 → E}
    (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1ExceptOrigin (mdcSubpatchQuadrant A 0 0) (mdcSubpatchQuadrant B 0 0) := by
  obtain ⟨h0, h1⟩ := (adjacentC1ExceptOrigin_iff _ _).mp h
  refine (adjacentC1ExceptOrigin_iff _ _).mpr ⟨?_, fun m hm ↦ ?_⟩
  · simpa only [mdcSubpatchQuadrant_bl] using mdcSubpatch_bl_c0 h0
  · obtain ⟨_, dA1, dA2, dA3⟩ := mdcSubpatch_bl_c1_diff A
    obtain ⟨_, dB1, dB2, dB3⟩ := mdcSubpatch_bl_c1_diff B
    have hc1 := h1 1 (by decide)
    have hc2 := h1 2 (by decide)
    simp only [mdcSubpatchQuadrant_bl]
    rcases fin4_eq m with rfl | rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [dA1, hc1, ← neg_sub (B 1 1) (B 1 0),
        ← neg_sub (mdcSubpatch B 1 1) (mdcSubpatch B 1 0), dB1]; module
    · rw [dA2, hc1, hc2, ← neg_sub (B 1 1) (B 1 0), ← neg_sub (B 2 1) (B 2 0),
        ← neg_sub (mdcSubpatch B 2 1) (mdcSubpatch B 2 0), dB2]; module
    · rw [dA3, hc1, hc2, ← neg_sub (B 1 1) (B 1 0), ← neg_sub (B 2 1) (B 2 0),
        ← neg_sub (mdcSubpatch B 3 1) (mdcSubpatch B 3 0), dB3]; module

private lemma reflectGridU_adjacentC0 {A B : Fin 4 → Fin 4 → E} (h : AdjacentC0 A B) :
    AdjacentC0 (reflectGridU A) (reflectGridU B) := by
  have hc0 := adjacentC0_iff_ctrl.mp h
  exact adjacentC0_iff_ctrl.mpr fun m ↦ by
    simpa [reflectGridU_apply] using hc0 ⟨3 - m.val, by omega⟩

private lemma reflectGridU_adjacentC1 {A B : Fin 4 → Fin 4 → E} (h : AdjacentC1 A B) :
    AdjacentC1 (reflectGridU A) (reflectGridU B) := by
  obtain ⟨h0, h1⟩ := adjacentC1_iff_ctrl.mp h
  exact adjacentC1_iff_ctrl.mpr ⟨reflectGridU_adjacentC0 h0,
    fun m ↦ by simpa [reflectGridU_apply] using h1 ⟨3 - m.val, by omega⟩⟩

theorem mdcSubpatchQuadrant_promotes_adjacentC1_br {A B : Fin 4 → Fin 4 → E}
    (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1 (mdcSubpatchQuadrant A 1 0) (mdcSubpatchQuadrant B 1 0) := by
  obtain ⟨h0, h1⟩ := (adjacentC1ExceptOrigin_iff _ _).mp h
  rw [mdcSubpatchQuadrant_br, mdcSubpatchQuadrant_br]
  refine reflectGridU_adjacentC1 (adjacentC1_iff_ctrl.mpr
    ⟨mdcSubpatch_bl_c0 (reflectGridU_adjacentC0 h0), fun m ↦ ?_⟩)
  have hfi :
      (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧ (2 : Fin 4).val = 2 ∧
      (⟨3 - 0, by omega⟩ : Fin 4) = 3 ∧ (⟨3 - 1, by omega⟩ : Fin 4) = 2 ∧
      (⟨3 - 2, by omega⟩ : Fin 4) = 1 := by decide
  obtain ⟨dA0, dA1, dA2, dA3⟩ := mdcSubpatch_bl_c1_diff (reflectGridU A)
  obtain ⟨dB0, dB1, dB2, dB3⟩ := mdcSubpatch_bl_c1_diff (reflectGridU B)
  have hc1 := h1 1 (by decide)
  have hc2 := h1 2 (by decide)
  have hc3 := h1 3 (by decide)
  rcases fin4_eq m with rfl | rfl | rfl | rfl
  · simp only [reflectGridU_apply, hfi] at dA0 dB0
    rw [dA0, hc3, ← neg_sub (B 3 1) (B 3 0),
      ← neg_sub (mdcSubpatch (reflectGridU B) 0 1) (mdcSubpatch (reflectGridU B) 0 0), dB0]
    module
  · simp only [reflectGridU_apply, hfi] at dA1 dB1
    rw [dA1, hc2, ← neg_sub (B 2 1) (B 2 0),
      ← neg_sub (mdcSubpatch (reflectGridU B) 1 1) (mdcSubpatch (reflectGridU B) 1 0), dB1]
    module
  · simp only [reflectGridU_apply, hfi] at dA2 dB2
    rw [dA2, hc2, hc1, ← neg_sub (B 2 1) (B 2 0), ← neg_sub (B 1 1) (B 1 0),
      ← neg_sub (mdcSubpatch (reflectGridU B) 2 1) (mdcSubpatch (reflectGridU B) 2 0), dB2]
    module
  · simp only [reflectGridU_apply, hfi] at dA3 dB3
    rw [dA3, hc2, hc1, ← neg_sub (B 2 1) (B 2 0), ← neg_sub (B 1 1) (B 1 0),
      ← neg_sub (mdcSubpatch (reflectGridU B) 3 1) (mdcSubpatch (reflectGridU B) 3 0), dB3]
    module

theorem mdcSubpatchQuadrant_preserves_adjacentC1_bl {A B : Fin 4 → Fin 4 → E}
    (h : AdjacentC1 A B) :
    AdjacentC1 (mdcSubpatchQuadrant A 0 0) (mdcSubpatchQuadrant B 0 0) := by
  obtain ⟨h0, h1⟩ := adjacentC1_iff_ctrl.mp h
  have hEx : AdjacentC1ExceptOrigin (mdcSubpatchQuadrant A 0 0) (mdcSubpatchQuadrant B 0 0) :=
    mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl
      ((adjacentC1ExceptOrigin_iff _ _).mpr ⟨h0, fun i _ ↦ h1 i⟩)
  obtain ⟨h0', h1'⟩ := (adjacentC1ExceptOrigin_iff _ _).mp hEx
  refine adjacentC1_iff_ctrl.mpr ⟨h0', fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨dA0, _⟩ := mdcSubpatch_bl_c1_diff A
    obtain ⟨dB0, _⟩ := mdcSubpatch_bl_c1_diff B
    simp only [mdcSubpatchQuadrant_bl]
    rw [dA0, h1 0, ← neg_sub (B 0 1) (B 0 0),
      ← neg_sub (mdcSubpatch B 0 1) (mdcSubpatch B 0 0), dB0]
    module
  · exact h1' m hm

private lemma dcSubpatch_bl_c0_c1 (P : Fin 4 → Fin 4 → E) (m : Fin 4) :
    (deCasteljauSubpatch P 0 0 m 0 =
      ∑ i : Fin 4, ((dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val) • P i 0) ∧
    (deCasteljauSubpatch P 0 0 m 1 - deCasteljauSubpatch P 0 0 m 0 =
      ∑ i : Fin 4, ((dcWeight1D m i : ℝ) / (2 : ℝ) ^ (m.val + 1)) • (P i 1 - P i 0)) := by
  rw [← dcSubpatch_eq_deCasteljauSubpatch, ← dcSubpatch_eq_deCasteljauSubpatch]
  have hr0 : ∀ i : Fin 4,
      ∑ j : Fin 4, ((dcWeightTable m 0 i j : ℝ) / (dcWeightDenom m 0 : ℝ)) • P i j =
        ((dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val) • P i 0 := fun i ↦ by
    simp only [Fin.sum_univ_four, dcWeightTable_apply, dcWeightDenom_apply,
      dcWeight1D_zero, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      Int.cast_zero, zero_div, zero_smul, add_zero, Fin.val_zero, Int.cast_pow,
      Int.cast_ofNat]
  have hr1 : ∀ i : Fin 4,
      ∑ j : Fin 4, ((dcWeightTable m 1 i j : ℝ) / (dcWeightDenom m 1 : ℝ)) • P i j =
        ((dcWeight1D m i : ℝ) / (2 : ℝ) ^ (m.val + 1)) • (P i 0 + P i 1) := fun i ↦ by
    have hv1 : (1 : Fin 4).val = 1 := rfl
    simp only [Fin.sum_univ_four, dcWeightTable_apply, dcWeightDenom_apply,
      dcWeight1D_one, ↓reduceIte, Fin.reduceEq, or_self, true_or, or_true, mul_one,
      mul_zero, Int.cast_zero, zero_div, zero_smul, add_zero, hv1,
      Int.cast_pow, Int.cast_ofNat, smul_add]
  refine ⟨Finset.sum_congr rfl fun i _ ↦ hr0 i, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hr0 i, hr1 i, pow_succ]
  have h2 : (2 : ℝ) ^ m.val ≠ 0 := by positivity
  rw [smul_add, smul_sub, add_sub_right_comm, ← sub_smul]
  have hs : (dcWeight1D m i : ℝ) / ((2 : ℝ) ^ m.val * 2) -
      (dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val =
      -((dcWeight1D m i : ℝ) / ((2 : ℝ) ^ m.val * 2)) := by field_simp; ring
  rw [hs, neg_smul]
  module

theorem deCasteljauSubpatch_preserves_adjacentC1_v_zero {A B : Fin 4 → Fin 4 → E}
    (qu : Fin 2) (h : AdjacentC1 A B) :
    AdjacentC1 (deCasteljauSubpatch A qu 0) (deCasteljauSubpatch B qu 0) := by
  have hbl : ∀ {P Q : Fin 4 → Fin 4 → E}, AdjacentC1 P Q →
      AdjacentC1 (deCasteljauSubpatch P 0 0) (deCasteljauSubpatch Q 0 0) := by
    intro P Q hPQ
    obtain ⟨h0, h1⟩ := adjacentC1_iff_ctrl.mp hPQ
    have hc0 := adjacentC0_iff_ctrl.mp h0
    refine adjacentC1_iff_ctrl.mpr ⟨adjacentC0_iff_ctrl.mpr fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [(dcSubpatch_bl_c0_c1 P m).1, (dcSubpatch_bl_c0_c1 Q m).1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc0 i]
    · rw [(dcSubpatch_bl_c0_c1 P m).2, ← neg_sub (deCasteljauSubpatch Q 0 0 m 1),
        (dcSubpatch_bl_c0_c1 Q m).2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h1 i, ← neg_sub (Q i 1) (Q i 0), smul_neg]
  rcases fin2_eq_zero_or_one qu with rfl | rfl
  · exact hbl h
  · obtain ⟨hbr, _⟩ := deCasteljauSubpatch_reflectGrid A
    obtain ⟨hbr', _⟩ := deCasteljauSubpatch_reflectGrid B
    rw [hbr, hbr']
    exact reflectGridU_adjacentC1 (hbl (reflectGridU_adjacentC1 h))

/-- Dyadic descendant along the `v = 0` boundary edge under repeated full `MDC` subdivision. -/
noncomputable def edgeDescendantFullMDC (P : Fin 4 → Fin 4 → E) :
    List (Fin 2) → Fin 4 → Fin 4 → E
  | [] => P
  | b :: rest => edgeDescendantFullMDC (mdcSubpatchQuadrant P b 0) rest

@[simp]
theorem edgeDescendantFullMDC_nil (P : Fin 4 → Fin 4 → E) :
    edgeDescendantFullMDC P [] = P := by
  rfl

@[simp]
theorem edgeDescendantFullMDC_cons (P : Fin 4 → Fin 4 → E) (b : Fin 2) (rest : List (Fin 2)) :
    edgeDescendantFullMDC P (b :: rest) =
      edgeDescendantFullMDC (mdcSubpatchQuadrant P b 0) rest := by
  rfl

/-- Hierarchical edge-descendant step along `v = 0`: `atOrigin = true` applies `MDC`,
transitioning to `atOrigin = false` (standard `DC`) once a non-origin quadrant `b ≠ 0` is taken. -/
noncomputable def edgeDescendantHierStep (atOrigin : Bool) (P : Fin 4 → Fin 4 → E) :
    List (Fin 2) → Fin 4 → Fin 4 → E
  | [] => P
  | b :: rest =>
    if atOrigin then
      edgeDescendantHierStep (decide (b = 0)) (mdcSubpatchQuadrant P b 0) rest
    else
      edgeDescendantHierStep false (deCasteljauSubpatch P b 0) rest

@[simp]
theorem edgeDescendantHierStep_nil (atOrigin : Bool) (P : Fin 4 → Fin 4 → E) :
    edgeDescendantHierStep atOrigin P [] = P := by
  rfl

@[simp]
theorem edgeDescendantHierStep_cons_true (P : Fin 4 → Fin 4 → E) (b : Fin 2)
    (rest : List (Fin 2)) :
    edgeDescendantHierStep true P (b :: rest) =
      edgeDescendantHierStep (decide (b = 0)) (mdcSubpatchQuadrant P b 0) rest := by
  rfl

@[simp]
theorem edgeDescendantHierStep_cons_false (P : Fin 4 → Fin 4 → E) (b : Fin 2)
    (rest : List (Fin 2)) :
    edgeDescendantHierStep false P (b :: rest) =
      edgeDescendantHierStep false (deCasteljauSubpatch P b 0) rest := by
  rfl

/-- Hierarchical `MDC + DC` edge descendant starting at an extraordinary `(0, 0)` corner. -/
noncomputable def edgeDescendantHierMDC (P : Fin 4 → Fin 4 → E) (addr : List (Fin 2)) :
    Fin 4 → Fin 4 → E :=
  edgeDescendantHierStep true P addr

theorem edgeDescendantHierMDC_def (P : Fin 4 → Fin 4 → E) :
    edgeDescendantHierMDC P = fun addr ↦ edgeDescendantHierStep true P addr := by
  rfl

@[simp]
theorem edgeDescendantHierMDC_apply (P : Fin 4 → Fin 4 → E) (addr : List (Fin 2)) :
    edgeDescendantHierMDC P addr = edgeDescendantHierStep true P addr := by
  rfl

private lemma edgeDescendantFullMDC_preserves_adjacentC1 (addr : List (Fin 2)) :
    ∀ {A B : Fin 4 → Fin 4 → E}, AdjacentC1 A B →
      AdjacentC1 (edgeDescendantFullMDC A addr) (edgeDescendantFullMDC B addr) := by
  induction addr with
  | nil => intro A B h; exact h
  | cons b rest ih =>
    intro A B h
    refine ih ?_
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · exact mdcSubpatchQuadrant_preserves_adjacentC1_bl h
    · exact mdcSubpatchQuadrant_promotes_adjacentC1_br
        ((adjacentC1ExceptOrigin_iff _ _).mpr
          ⟨(adjacentC1_iff_ctrl.mp h).1, fun i _ ↦ (adjacentC1_iff_ctrl.mp h).2 i⟩)

theorem edgeDescendantFullMDC_preserves_adjacentC1ExceptOrigin (addr : List (Fin 2))
    (h0 : ∀ b ∈ addr, b = 0) {A B : Fin 4 → Fin 4 → E} (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1ExceptOrigin (edgeDescendantFullMDC A addr) (edgeDescendantFullMDC B addr) := by
  induction addr generalizing A B with
  | nil => exact h
  | cons b rest ih =>
    have hb : b = 0 := h0 b (by simp)
    subst hb
    exact ih (fun x hx ↦ h0 x (by simp [hx]))
      (mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl h)

theorem edgeDescendantFullMDC_promotes_adjacentC1 (addr : List (Fin 2))
    (hne : ∃ b ∈ addr, b ≠ 0) {A B : Fin 4 → Fin 4 → E} (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1 (edgeDescendantFullMDC A addr) (edgeDescendantFullMDC B addr) := by
  induction addr generalizing A B with
  | nil => simp at hne
  | cons b rest ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · have hrest : ∃ x ∈ rest, x ≠ 0 := by
        obtain ⟨x, hx, hne'⟩ := hne
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne'
        · exact ⟨x, hx', hne'⟩
      exact ih hrest (mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl h)
    · have hb1 : b = 1 := (fin2_eq_zero_or_one b).resolve_left hb
      subst hb1
      exact edgeDescendantFullMDC_preserves_adjacentC1 rest
        (mdcSubpatchQuadrant_promotes_adjacentC1_br h)

private lemma edgeDescendantHierStep_false_preserves_adjacentC1 (addr : List (Fin 2)) :
    ∀ {A B : Fin 4 → Fin 4 → E}, AdjacentC1 A B →
      AdjacentC1 (edgeDescendantHierStep false A addr)
        (edgeDescendantHierStep false B addr) := by
  induction addr with
  | nil => intro A B h; exact h
  | cons b rest ih =>
    intro A B h
    exact ih (deCasteljauSubpatch_preserves_adjacentC1_v_zero b h)

theorem edgeDescendantHierMDC_preserves_adjacentC1ExceptOrigin (addr : List (Fin 2))
    (h0 : ∀ b ∈ addr, b = 0) {A B : Fin 4 → Fin 4 → E} (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1ExceptOrigin (edgeDescendantHierMDC A addr) (edgeDescendantHierMDC B addr) := by
  simp only [edgeDescendantHierMDC_apply]
  induction addr generalizing A B with
  | nil => exact h
  | cons b rest ih =>
    have hb : b = 0 := h0 b (by simp)
    subst hb
    simpa only [edgeDescendantHierStep_cons_true, decide_true] using
      ih (fun x hx ↦ h0 x (by simp [hx]))
        (mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl h)

theorem edgeDescendantHierMDC_promotes_adjacentC1 (addr : List (Fin 2))
    (hne : ∃ b ∈ addr, b ≠ 0) {A B : Fin 4 → Fin 4 → E} (h : AdjacentC1ExceptOrigin A B) :
    AdjacentC1 (edgeDescendantHierMDC A addr) (edgeDescendantHierMDC B addr) := by
  simp only [edgeDescendantHierMDC_apply]
  induction addr generalizing A B with
  | nil => simp at hne
  | cons b rest ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · have hrest : ∃ x ∈ rest, x ≠ 0 := by
        obtain ⟨x, hx, hne'⟩ := hne
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne'
        · exact ⟨x, hx', hne'⟩
      simpa only [edgeDescendantHierStep_cons_true, decide_true] using
        ih hrest (mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl h)
    · have hb1 : b = 1 := (fin2_eq_zero_or_one b).resolve_left hb
      subst hb1
      simp only [edgeDescendantHierStep_cons_true, show decide ((1 : Fin 2) = 0) = false by decide]
      exact edgeDescendantHierStep_false_preserves_adjacentC1 rest
        (mdcSubpatchQuadrant_promotes_adjacentC1_br h)

theorem mdc_preserves_fanEdgeInteriorC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hfan : FanEdgeInteriorC1 P) :
    FanEdgeInteriorC1 (fun k ↦ mdcSubpatch (P k)) := by
  refine (fanEdgeInteriorC1_iff _).mpr fun k ↦ ?_
  have hk := (fanEdgeInteriorC1_iff _).mp hfan k
  rw [← transposeGrid_def] at hk ⊢
  rw [mdcSubpatch_transpose]
  simpa only [mdcSubpatchQuadrant_bl] using
    mdcSubpatchQuadrant_preserves_adjacentC1ExceptOrigin_bl hk

theorem mdcIterBL_preserves_fan {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P) :
    ∀ d : ℕ,
      HasCommonOrigin (fun k ↦ mdcIterBL (P k) d) 0 ∧
      FanEdgeInteriorC1 (fun k ↦ mdcIterBL (P k) d) := by
  intro d
  induction d with
  | zero => exact ⟨hO, hfan⟩
  | succ d ih =>
    refine ⟨(hasCommonOrigin_iff _ _).mpr fun k ↦ ?_, mdc_preserves_fanEdgeInteriorC1 ih.2⟩
    exact (mdcSubpatch_origin_ring ((hasCommonOrigin_iff _ _).mp ih.1 k)).1

theorem mdcIterBL_preserves_unbrokenLineC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P) (d : ℕ) :
    UnbrokenLineC1 (fun k ↦ mdcIterBL (P k) d 1 1) (fun k ↦ mdcIterBL (P k) d 0 1) := by
  refine (unbrokenLineC1_iff _ _).mpr fun k ↦ ?_
  exact fanEdgeInteriorC1_corner_midpoint (mdcIterBL_preserves_fan hO hfan d).2 k

theorem mdcIterBL_preserves_unbrokenLineG1 {K : ℕ}
    {P : ZMod K → Fin 4 → Fin 4 → (Fin 2 → ℝ)}
    (hO : HasCommonOrigin P 0) (hfan : FanEdgeInteriorC1 P) (d : ℕ) :
    UnbrokenLineG1 (fun k ↦ mdcIterBL (P k) d 1 1) (fun k ↦ mdcIterBL (P k) d 0 1) :=
  unbrokenLineG1_of_unbrokenLineC1 (mdcIterBL_preserves_unbrokenLineC1 hO hfan d)

theorem fan_spoke_fullMDC_adjacentC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hfan : FanEdgeInteriorC1 P) (addr : List (Fin 2)) (hne : ∃ b ∈ addr, b ≠ 0)
    (k : ZMod K) :
    AdjacentC1 (edgeDescendantFullMDC (transposeGrid (P k)) addr)
      (edgeDescendantFullMDC (P (k + 1)) addr) := by
  have hk := (fanEdgeInteriorC1_iff _).mp hfan k
  rw [← transposeGrid_def] at hk
  exact edgeDescendantFullMDC_promotes_adjacentC1 addr hne hk

theorem fan_spoke_hierMDC_adjacentC1 {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hfan : FanEdgeInteriorC1 P) (addr : List (Fin 2)) (hne : ∃ b ∈ addr, b ≠ 0)
    (k : ZMod K) :
    AdjacentC1 (edgeDescendantHierMDC (transposeGrid (P k)) addr)
      (edgeDescendantHierMDC (P (k + 1)) addr) := by
  have hk := (fanEdgeInteriorC1_iff _).mp hfan k
  rw [← transposeGrid_def] at hk
  exact edgeDescendantHierMDC_promotes_adjacentC1 addr hne hk

theorem fan_spoke_hierMDC_eval_dv_eq {K : ℕ} {P : ZMod K → Fin 4 → Fin 4 → E}
    (hfan : FanEdgeInteriorC1 P) (addr : List (Fin 2)) (hne : ∃ b ∈ addr, b ≠ 0)
    (k : ZMod K) (u : ℝ) :
    bicubicPatchEval (edgeDescendantHierMDC (transposeGrid (P k)) addr) u 0 =
      bicubicPatchEval (edgeDescendantHierMDC (P (k + 1)) addr) u 0 ∧
    bicubicPatchDv (edgeDescendantHierMDC (transposeGrid (P k)) addr) u 0 =
      -bicubicPatchDv (edgeDescendantHierMDC (P (k + 1)) addr) u 0 := by
  obtain ⟨he, hdv⟩ :=
    (adjacentC1_iff_eval_and_dv _ _).mp (fan_spoke_hierMDC_adjacentC1 hfan addr hne k)
  exact ⟨he u, hdv u⟩

theorem exists_dyadic_subinterval_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ d : ℕ, (1 / 2 : ℝ) ^ (d + 1) ≤ t ∧ t < (1 / 2 : ℝ) ^ d ∧
      ∃ b ∈ List.replicate d (0 : Fin 2) ++ [1], b ≠ 0 := by
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hlim : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < t :=
    exists_pow_lt_of_lt_one ht0 hhalf
  let d : ℕ := Nat.find hlim - 1
  have hfind : (1 / 2 : ℝ) ^ Nat.find hlim < t := Nat.find_spec hlim
  have hpos : 0 < Nat.find hlim := by
    by_contra hle
    have hz : Nat.find hlim = 0 := by omega
    rw [hz, pow_zero] at hfind
    linarith
  have hd_succ : d + 1 = Nat.find hlim := Nat.sub_add_cancel hpos
  have hmin : ¬ (1 / 2 : ℝ) ^ d < t := Nat.find_min hlim (by omega)
  have ht_ge : (1 / 2 : ℝ) ^ (d + 1) ≤ t := by rw [hd_succ]; exact le_of_lt hfind
  have ht_le : t ≤ (1 / 2 : ℝ) ^ d := not_lt.mp hmin
  rcases lt_or_eq_of_le ht_le with hlt | heq
  · exact ⟨d, ht_ge, hlt, 1, by simp, by decide⟩
  · have hdnz : d ≠ 0 := by
      intro hd0
      rw [hd0, pow_zero] at heq
      linarith
    refine ⟨d - 1, ?_, ?_, 1, by simp, by decide⟩
    · rw [heq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hdnz)]
    · have hpow : (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hdnz)]
      have hp : 0 < (1 / 2 : ℝ) ^ (d - 1) := by positivity
      rw [heq, hpow]
      linarith

end AllDepthStitching

end Papers.arxiv_2402_04319
