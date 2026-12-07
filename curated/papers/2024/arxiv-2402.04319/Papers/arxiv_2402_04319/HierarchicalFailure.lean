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

public import Papers.arxiv_2402_04319.FiveValentFan
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical `MDC` Seam Failure and Persistent All-Depth Discontinuities

This module formalizes the refutations of hierarchical `MDC + DC` stitching from Zarrinmehr,
Akleman, and Chen (`arXiv:2402.04319v1`). All results hold under standard Lean axioms.

## Main declarations

* `hierarchicalMDC_refutes_C1_C2_G1`: step-1 hierarchical refutation on `concreteFiveValentFan 0`
  at `(u, v) = (1/2, 1/8)` breaking `C^1`, `C^2`, and `G^1` (non-collinear surface normals).
* `limit525C10`, `limit525C01`, `limit525C11`, `mdcLimitGrid`, `mdcSubpatch_mdcLimitGrid`,
  `mdcSubpatch_weighted_contract`, `hierarchicalMDC_persistent_jump_all_depths`: exact
  `1/2`-eigengrid, weighted `3^{m+n}` contraction of `mdcSubpatch`, and persistent `O(1)` scaled
  jump lower bound and geometric convergence across all depths `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

/-! ### 1. Exact Integer Mirrors and Step-1 Hierarchical Refutation -/

section RationalMirrorAndStep1

private def dcWt1DInt (m i : Fin 4) : ℤ :=
  match m.val, i.val with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1 | _, _ => 0

private def dcWtInt (m n i j : Fin 4) : ℤ := dcWt1DInt m i * dcWt1DInt n j

private lemma dcWtInt_eq (m n i j : Fin 4) : dcWtInt m n i j = dcWeightTable m n i j := by
  have h1d : ∀ a b : Fin 4, dcWt1DInt a b = dcWeight1D a b := fun a b ↦ by
    rw [dcWeight1D_apply]; rfl
  simp only [dcWtInt, dcWeightTable_apply, h1d]

private def mdcWtInt (m n i j : Fin 4) : ℤ :=
  match m.val, n.val, j.val, i.val with
  | 0, _, _, _ => dcWtInt 0 n i j | _, 0, _, _ => dcWtInt m 0 i j
  | 1, 1, 0, 0 => 2 | 1, 1, 1, 1 => 2
  | 2, 1, 0, 0 => 2 | 2, 1, 0, 1 => 1 | 2, 1, 0, 2 => 1 | 2, 1, 1, 1 => 3 | 2, 1, 1, 2 => 1
  | 3, 1, 0, 0 => 2 | 3, 1, 0, 1 => 2 | 3, 1, 0, 2 => 2 | 3, 1, 0, 3 => 2 | 3, 1, 1, 1 => 4
  | 3, 1, 1, 2 => 4
  | 1, 2, 0, 0 => 2 | 1, 2, 1, 0 => 1 | 1, 2, 1, 1 => 3 | 1, 2, 2, 0 => 1 | 1, 2, 2, 1 => 1
  | 2, 2, 0, 0 => 2 | 2, 2, 0, 1 => 1 | 2, 2, 0, 2 => 1 | 2, 2, 1, 0 => 1 | 2, 2, 1, 1 => 5
  | 2, 2, 1, 2 => 2 | 2, 2, 2, 0 => 1 | 2, 2, 2, 1 => 2 | 2, 2, 2, 2 => 1
  | 3, 2, 0, 0 => 2 | 3, 2, 0, 1 => 2 | 3, 2, 0, 2 => 2 | 3, 2, 0, 3 => 2 | 3, 2, 1, 0 => 1
  | 3, 2, 1, 1 => 7 | 3, 2, 1, 2 => 7 | 3, 2, 1, 3 => 1 | 3, 2, 2, 0 => 1 | 3, 2, 2, 1 => 3
  | 3, 2, 2, 2 => 3 | 3, 2, 2, 3 => 1
  | 1, 3, 0, 0 => 2 | 1, 3, 1, 0 => 2 | 1, 3, 1, 1 => 4 | 1, 3, 2, 0 => 2 | 1, 3, 2, 1 => 4
  | 1, 3, 3, 0 => 2
  | 2, 3, 0, 0 => 2 | 2, 3, 0, 1 => 1 | 2, 3, 0, 2 => 1 | 2, 3, 1, 0 => 2 | 2, 3, 1, 1 => 7
  | 2, 3, 1, 2 => 3 | 2, 3, 2, 0 => 2 | 2, 3, 2, 1 => 7 | 2, 3, 2, 2 => 3 | 2, 3, 3, 0 => 2
  | 2, 3, 3, 1 => 1 | 2, 3, 3, 2 => 1
  | 3, 3, 0, 0 => 2 | 3, 3, 0, 1 => 2 | 3, 3, 0, 2 => 2 | 3, 3, 0, 3 => 2 | 3, 3, 1, 0 => 2
  | 3, 3, 1, 1 => 10 | 3, 3, 1, 2 => 10 | 3, 3, 1, 3 => 2 | 3, 3, 2, 0 => 2
  | 3, 3, 2, 1 => 10 | 3, 3, 2, 2 => 10 | 3, 3, 2, 3 => 2 | 3, 3, 3, 0 => 2 | 3, 3, 3, 1 => 2
  | 3, 3, 3, 2 => 2 | 3, 3, 3, 3 => 2 | _, _, _, _ => 0

private lemma mdcWtInt_eq (m n i j : Fin 4) : mdcWtInt m n i j = mdcWeightTable m n i j := by
  rw [mdcWeightTable_apply]
  fin_cases m <;> fin_cases n <;>
    first | exact dcWtInt_eq _ _ i j | (fin_cases i <;> fin_cases j <;> rfl)

private def dcDenomInt (m n : Fin 4) : ℤ := 2 ^ (m.val + n.val)

private lemma dcDenomInt_eq (m n : Fin 4) : dcDenomInt m n = dcWeightDenom m n :=
  (dcWeightDenom_apply m n).symm

private def reflectUInt (P : Fin 4 → Fin 4 → ℤ) (i j : Fin 4) : ℤ := P ⟨3 - i.val, by omega⟩ j

private def mdcSubpatch64Int (P : Fin 4 → Fin 4 → ℤ) (m n : Fin 4) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 4, mdcWtInt m n i j * (2 : ℤ) ^ (6 - (m.val + n.val)) * P i j

private def mdcSubpatchBR64Int (P : Fin 4 → Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ :=
  reflectUInt (mdcSubpatch64Int (reflectUInt P))

private def mdcIterBL64Int (P : Fin 4 → Fin 4 → ℤ) : ℕ → Fin 4 → Fin 4 → ℤ
  | 0 => P | d + 1 => mdcSubpatch64Int (mdcIterBL64Int P d)

private def cornerTwist4Int (P : Fin 4 → Fin 4 → ℤ) (a b : Fin 2) : ℤ :=
  P (if a = 0 then 0 else 3) (if b = 0 then 0 else 3) -
    P (if a = 0 then 1 else 2) (if b = 0 then 0 else 3) -
    P (if a = 0 then 0 else 3) (if b = 0 then 1 else 2) +
    P (if a = 0 then 1 else 2) (if b = 0 then 1 else 2)

private lemma mdcSubpatch_div_eq (P : Fin 4 → Fin 4 → ℤ) (S : ℝ) :
    mdcSubpatch (fun i j ↦ (P i j : ℝ) / S) =
      fun m n ↦ (mdcSubpatch64Int P m n : ℝ) / (64 * S) := by
  funext m n
  by_cases hS : S = 0
  · subst hS; simp [mdcSubpatch_apply]
  · rw [mdcSubpatch_apply, eq_div_iff (mul_ne_zero (by norm_num) hS)]
    simp only [smul_eq_mul, mdcSubpatch64Int, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : (dcWeightDenom m n : ℝ) ≠ 0 := by
      simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]; positivity
    have hpow : (2 : ℝ) ^ (6 - (m.val + n.val)) * (dcWeightDenom m n : ℝ) = 64 := by
      simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]
      rw [← pow_add, show 6 - (m.val + n.val) + (m.val + n.val) = 6 by omega]; norm_num
    rw [← mdcWtInt_eq]; field_simp [hS, hden]; rw [← hpow]; ring

private lemma mdcSubpatch_int_eq (P : Fin 4 → Fin 4 → ℤ) :
    mdcSubpatch (fun i j ↦ (P i j : ℝ)) = fun m n ↦ (mdcSubpatch64Int P m n : ℝ) / 64 := by
  simpa only [div_one, mul_one] using mdcSubpatch_div_eq P 1

private lemma mdcSubpatchQuadrant_br_div_eq (P : Fin 4 → Fin 4 → ℤ) (S : ℝ) :
    mdcSubpatchQuadrant (fun i j ↦ (P i j : ℝ) / S) 1 0 =
      fun m n ↦ (mdcSubpatchBR64Int P m n : ℝ) / (64 * S) := by
  rw [mdcSubpatchQuadrant_br]
  have hr : reflectGridU (fun i j ↦ (P i j : ℝ) / S) =
      fun i j ↦ (reflectUInt P i j : ℝ) / S := by
    funext i j; simp only [reflectGridU_apply, reflectUInt]
  rw [hr, mdcSubpatch_div_eq]
  funext m n; simp only [reflectGridU_apply, mdcSubpatchBR64Int, reflectUInt]

private lemma mdcIterBL_int_eq (P : Fin 4 → Fin 4 → ℤ) (d : ℕ) :
    mdcIterBL (fun i j ↦ (P i j : ℝ)) d =
      fun m n ↦ (mdcIterBL64Int P d m n : ℝ) / (64 : ℝ) ^ d := by
  induction d with
  | zero => simp [mdcIterBL_zero, mdcIterBL64Int]
  | succ d ih =>
    rw [mdcIterBL_succ, ih, mdcSubpatch_div_eq]
    simp only [mdcIterBL64Int, pow_succ', mul_comm (64 : ℝ)]

private lemma cornerTwist_div_eq (P : Fin 4 → Fin 4 → ℤ) (S : ℝ) (a b : Fin 2) :
    cornerTwist (fun i j ↦ (P i j : ℝ) / S) a b = (cornerTwist4Int P a b : ℝ) / (4 * S) := by
  simp only [cornerTwist_apply, cornerTwist4Int, smul_eq_mul, Int.cast_add, Int.cast_sub]; ring

private def fanVInt (k : ZMod 5) (c : Fin 2) : ℤ :=
  match k.val, c.val with
  | 0, 0 => 4 | 0, _ => 0 | 1, 0 => 2 | 1, _ => 4 | 2, 0 => -4 | 2, _ => 2
  | 3, 0 => -4 | 3, _ => -2 | _, 0 => 2 | _, _ => -4

private def fanMInt (k : ZMod 5) (c : Fin 2) : ℤ := (fanVInt k c + fanVInt (k + 1) c) / 2

private def p0CoordInt (c : Fin 3) (i j : Fin 4) : ℤ :=
  if hc : c.val = 2 then -(((i.val - 1 + (j.val - 1) : ℕ) : ℤ) ^ 2)
  else
    let c2 : Fin 2 := ⟨c.val, by omega⟩
    if 1 ≤ i.val ∧ 1 ≤ j.val then
      fanVInt 0 c2 + ((i.val - 1 : ℕ) : ℤ) * fanMInt (0 - 1) c2 +
        ((j.val - 1 : ℕ) : ℤ) * fanMInt 0 c2
    else (i.val : ℤ) * fanMInt (0 - 1) c2 + (j.val : ℤ) * fanMInt 0 c2

private lemma p0CoordInt_eq (c : Fin 3) (i j : Fin 4) :
    p0CoordInt c i j = fiveValentFanInt 0 i j c := by
  have hv : ∀ k c2, fanVInt k c2 = fanVertexInt k c2 := fun k c2 ↦ by
    rw [fanVertexInt_apply]; rfl
  have hm : ∀ k c2, fanMInt k c2 = fanMidInt k c2 := fun k c2 ↦ by
    simp only [fanMidInt_apply, fanMInt, hv]
  rw [fiveValentFanInt_apply]; simp only [p0CoordInt, hv, hm]

private def l2Coord4096Int (c : Fin 3) : Fin 4 → Fin 4 → ℤ :=
  mdcSubpatchBR64Int (mdcSubpatch64Int (p0CoordInt c))

private def r1Coord64Int (c : Fin 3) : Fin 4 → Fin 4 → ℤ :=
  mdcSubpatchBR64Int (p0CoordInt c)

private def cubicB8Half : Fin 4 → ℤ | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 1
private def cubicBD4Half : Fin 4 → ℤ | 0 => -3 | 1 => -3 | 2 => 3 | 3 => 3
private def cubicB64Quarter : Fin 4 → ℤ | 0 => 27 | 1 => 27 | 2 => 9 | 3 => 1
private def cubicBD16Quarter : Fin 4 → ℤ | 0 => -27 | 1 => 9 | 2 => 15 | 3 => 3

private lemma cubicBernstein_half (j : Fin 4) :
    cubicBernstein j (1 / 2 : ℝ) = (cubicB8Half j : ℝ) / 8 := by
  fin_cases j <;> norm_num [cubicB8Half]

private lemma cubicBernsteinDeriv_half (j : Fin 4) :
    cubicBernsteinDeriv j (1 / 2 : ℝ) = (cubicBD4Half j : ℝ) / 4 := by
  fin_cases j <;> norm_num [cubicBD4Half]

private lemma cubicBernstein_quarter (j : Fin 4) :
    cubicBernstein j (1 / 4 : ℝ) = (cubicB64Quarter j : ℝ) / 64 := by
  fin_cases j <;> norm_num [cubicB64Quarter]

private lemma cubicBernsteinDeriv_quarter (j : Fin 4) :
    cubicBernsteinDeriv j (1 / 4 : ℝ) = (cubicBD16Quarter j : ℝ) / 16 := by
  fin_cases j <;> norm_num [cubicBD16Quarter]

private lemma sum_div_mul_div (A B : Fin 4 → ℤ) {d1 d2 : ℝ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    ∑ j : Fin 4, ((A j : ℝ) / d1) * ((B j : ℝ) / d2) =
      ((∑ j : Fin 4, A j * B j : ℤ) : ℝ) / (d1 * d2) := by
  rw [eq_div_iff (mul_ne_zero h1 h2), Finset.sum_mul]; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp

private lemma bicubicPatchDv_u_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDv P 1 v = ∑ j : Fin 4, cubicBernsteinDeriv j v • P 3 j := by
  simp only [bicubicPatchDv_def, Fin.sum_univ_four, cubicBernstein_at_one, Fin.reduceEq,
    ↓reduceIte, zero_mul, zero_smul, zero_add, one_mul]

private lemma bicubicPatchDv_u_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDv P 0 v = ∑ j : Fin 4, cubicBernsteinDeriv j v • P 0 j := by
  simp only [bicubicPatchDv_def, Fin.sum_univ_four, cubicBernstein_at_zero, Fin.reduceEq,
    ↓reduceIte, zero_mul, zero_smul, add_zero, one_mul]

private lemma mdcSubpatch_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (c : Fin 3) :
    (fun m n ↦ mdcSubpatch P m n c) = mdcSubpatch (fun i j ↦ P i j c) := by
  funext m n; simp only [mdcSubpatch_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma mdcSubpatchQuadrant_br_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (c : Fin 3) :
    (fun m n ↦ mdcSubpatchQuadrant P 1 0 m n c) =
      mdcSubpatchQuadrant (fun i j ↦ P i j c) 1 0 := by
  funext m n
  simp only [mdcSubpatchQuadrant_br, reflectGridU_apply]
  rw [congrFun (congrFun (mdcSubpatch_proj (reflectGridU P) c) ⟨3 - m.val, by omega⟩) n]
  congr 2; funext i j; simp only [reflectGridU_apply]

private lemma bicubicPatchEval_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (u v : ℝ) (c : Fin 3) :
    bicubicPatchEval P u v c = bicubicPatchEval (fun i j ↦ P i j c) u v := by
  simp only [bicubicPatchEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma bicubicPatchDu_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (u v : ℝ) (c : Fin 3) :
    bicubicPatchDu P u v c = bicubicPatchDu (fun i j ↦ P i j c) u v := by
  simp only [bicubicPatchDu_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma bicubicPatchDv_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (u v : ℝ) (c : Fin 3) :
    bicubicPatchDv P u v c = bicubicPatchDv (fun i j ↦ P i j c) u v := by
  simp only [bicubicPatchDv_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma bicubicPatchDuu_proj (P : Fin 4 → Fin 4 → Fin 3 → ℝ) (u v : ℝ) (c : Fin 3) :
    bicubicPatchDuu P u v c = bicubicPatchDuu (fun i j ↦ P i j c) u v := by
  simp only [bicubicPatchDuu_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma step1_eval_z :
    ∑ j : Fin 4, cubicB8Half j * l2Coord4096Int 0 3 j = 163360 ∧
    ∑ j : Fin 4, cubicB8Half j * l2Coord4096Int 1 3 j = -73728 ∧
    ∑ j : Fin 4, cubicB8Half j * l2Coord4096Int 2 3 j = -32128 := by decide

private lemma step1_l2_deriv_z :
    (∑ j : Fin 4, cubicB8Half j * (l2Coord4096Int 0 3 j - l2Coord4096Int 0 2 j) = 24256 ∧
     ∑ j : Fin 4, cubicB8Half j * (l2Coord4096Int 1 3 j - l2Coord4096Int 1 2 j) = -16384 ∧
     ∑ j : Fin 4, cubicB8Half j * (l2Coord4096Int 2 3 j - l2Coord4096Int 2 2 j) = -10720) ∧
    (∑ j : Fin 4, cubicBD4Half j * l2Coord4096Int 0 3 j = 19296 ∧
     ∑ j : Fin 4, cubicBD4Half j * l2Coord4096Int 1 3 j = 24576 ∧
     ∑ j : Fin 4, cubicBD4Half j * l2Coord4096Int 2 3 j = -6912) ∧
    (∑ j : Fin 4, cubicB8Half j *
        (l2Coord4096Int 0 3 j - 2 * l2Coord4096Int 0 2 j + l2Coord4096Int 0 1 j) = 192 ∧
     ∑ j : Fin 4, cubicB8Half j *
        (l2Coord4096Int 1 3 j - 2 * l2Coord4096Int 1 2 j + l2Coord4096Int 1 1 j) = 0 ∧
     ∑ j : Fin 4, cubicB8Half j *
        (l2Coord4096Int 2 3 j - 2 * l2Coord4096Int 2 2 j + l2Coord4096Int 2 1 j) = -3048) := by
  decide

private lemma step1_r1_deriv_z :
    (∑ j : Fin 4, cubicB64Quarter j * (r1Coord64Int 0 1 j - r1Coord64Int 0 0 j) = 6060 ∧
     ∑ j : Fin 4, cubicB64Quarter j * (r1Coord64Int 1 1 j - r1Coord64Int 1 0 j) = -4096 ∧
     ∑ j : Fin 4, cubicB64Quarter j * (r1Coord64Int 2 1 j - r1Coord64Int 2 0 j) = -2700) ∧
    (∑ j : Fin 4, cubicBD16Quarter j * r1Coord64Int 0 0 j = 2412 ∧
     ∑ j : Fin 4, cubicBD16Quarter j * r1Coord64Int 1 0 j = 3072 ∧
     ∑ j : Fin 4, cubicBD16Quarter j * r1Coord64Int 2 0 j = -864) ∧
    (∑ j : Fin 4, cubicB64Quarter j *
        (r1Coord64Int 0 0 j - 2 * r1Coord64Int 0 1 j + r1Coord64Int 0 2 j) = 84 ∧
     ∑ j : Fin 4, cubicB64Quarter j *
        (r1Coord64Int 1 0 j - 2 * r1Coord64Int 1 1 j + r1Coord64Int 1 2 j) = 0 ∧
     ∑ j : Fin 4, cubicB64Quarter j *
        (r1Coord64Int 2 0 j - 2 * r1Coord64Int 2 1 j + r1Coord64Int 2 2 j) = -1584) := by
  decide

/-- Base patch `0` of `concreteFiveValentFan` for the step-1 hierarchical `MDC + DC` seam test. -/
noncomputable abbrev step1P0 : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  concreteFiveValentFan 0

/-- Depth-2 `MDC` child patch `L2` meeting regular `DC` subpatch `step1R1Half` along `u = 1`. -/
noncomputable abbrev step1L2 : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcSubpatchQuadrant (mdcSubpatch step1P0) 1 0

/-- Depth-1 bottom-right `MDC` quadrant patch `R1` of `step1P0`. -/
noncomputable abbrev step1R1 : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcSubpatchQuadrant step1P0 1 0

/-- Lower-left standard `DC` subpatch of `step1R1` adjacent to `step1L2`. -/
noncomputable abbrev step1R1Half : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  deCasteljauSubpatch step1R1 0 0

/-- Scaled surface normal of `step1L2` at `(1, 1/2)`. -/
noncomputable abbrev step1NL : Fin 3 → ℝ :=
  crossProduct ((4 : ℝ) • bicubicPatchDu step1L2 1 (1 / 2))
    ((4 : ℝ) • bicubicPatchDv step1L2 1 (1 / 2))

/-- Scaled surface normal of `step1R1` at `(0, 1/4)`. -/
noncomputable abbrev step1NR : Fin 3 → ℝ :=
  crossProduct ((2 : ℝ) • bicubicPatchDu step1R1 0 (1 / 4))
    ((2 : ℝ) • bicubicPatchDv step1R1 0 (1 / 4))

/-- Step-1 hierarchical `MDC + DC` refutation on `concreteFiveValentFan 0` at `(u, v) = (1/2, 1/8)`:
while `C^0` holds at `![5105 / 1024, -9 / 4, -251 / 256]`, `∂_u` jumps (`¬ AdjacentSameDirC1`),
`∂_u^2` jumps (`¬ AdjacentSameDirC2`), and the left/right surface normals are non-collinear
(`nL ⨯₃ nR ≠ 0`), refuting `G^1` (`article.tex:67–68`). -/
theorem hierarchicalMDC_refutes_C1_C2_G1 :
    (bicubicPatchEval step1L2 1 (1 / 2) = bicubicPatchEval step1R1Half 0 (1 / 2) ∧
     bicubicPatchEval step1L2 1 (1 / 2) = ![5105 / 1024, -9 / 4, -251 / 256]) ∧
    (bicubicPatchDu step1L2 1 (1 / 2) - bicubicPatchDu step1R1Half 0 (1 / 2) ≠ 0 ∧
     ¬ AdjacentSameDirC1 step1L2 step1R1Half ∧
     (4 : ℝ) • bicubicPatchDu step1L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu step1R1 0 (1 / 4) =
       ![3 / 512, 0, 15 / 512] ∧
     (4 : ℝ) • bicubicPatchDu step1L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu step1R1 0 (1 / 4) ≠ 0) ∧
    (bicubicPatchDuu step1L2 1 (1 / 2) - bicubicPatchDuu step1R1Half 0 (1 / 2) ≠ 0 ∧
     ¬ AdjacentSameDirC2 step1L2 step1R1Half ∧
     (16 : ℝ) • bicubicPatchDuu step1L2 1 (1 / 2) - (4 : ℝ) • bicubicPatchDuu step1R1 0 (1 / 4) =
       ![9 / 128, 0, 45 / 128] ∧
     (16 : ℝ) • bicubicPatchDuu step1L2 1 (1 / 2) -
       (4 : ℝ) • bicubicPatchDuu step1R1 0 (1 / 4) ≠ 0) ∧
    (crossProduct (crossProduct (bicubicPatchDu step1L2 1 (1 / 2))
        (bicubicPatchDv step1L2 1 (1 / 2)))
        (crossProduct (bicubicPatchDu step1R1Half 0 (1 / 2))
          (bicubicPatchDv step1R1Half 0 (1 / 2))) ≠ 0 ∧
     step1NL = ![4311 / 128, -114831 / 32768, 1305 / 16] ∧
     step1NR = ![8667 / 256, -239355 / 65536, 20871 / 256] ∧
     crossProduct step1NL step1NR = ![102228399 / 8388608, 508599 / 32768, -4577391 / 1048576] ∧
     crossProduct step1NL step1NR ≠ 0) := by
  let P0 := concreteFiveValentFan 0
  let L2 := mdcSubpatchQuadrant (mdcSubpatch P0) 1 0
  let R1 := mdcSubpatchQuadrant P0 1 0
  let R1_half := deCasteljauSubpatch R1 0 0
  let nL := crossProduct ((4 : ℝ) • bicubicPatchDu L2 1 (1 / 2))
    ((4 : ℝ) • bicubicPatchDv L2 1 (1 / 2))
  let nR := crossProduct ((2 : ℝ) • bicubicPatchDu R1 0 (1 / 4))
    ((2 : ℝ) • bicubicPatchDv R1 0 (1 / 4))
  change (bicubicPatchEval L2 1 (1 / 2) = bicubicPatchEval R1_half 0 (1 / 2) ∧
     bicubicPatchEval L2 1 (1 / 2) = ![5105 / 1024, -9 / 4, -251 / 256]) ∧
    (bicubicPatchDu L2 1 (1 / 2) - bicubicPatchDu R1_half 0 (1 / 2) ≠ 0 ∧
     ¬ AdjacentSameDirC1 L2 R1_half ∧
     (4 : ℝ) • bicubicPatchDu L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) =
       ![3 / 512, 0, 15 / 512] ∧
     (4 : ℝ) • bicubicPatchDu L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) ≠ 0) ∧
    (bicubicPatchDuu L2 1 (1 / 2) - bicubicPatchDuu R1_half 0 (1 / 2) ≠ 0 ∧
     ¬ AdjacentSameDirC2 L2 R1_half ∧
     (16 : ℝ) • bicubicPatchDuu L2 1 (1 / 2) - (4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) =
       ![9 / 128, 0, 45 / 128] ∧
     (16 : ℝ) • bicubicPatchDuu L2 1 (1 / 2) - (4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) ≠ 0) ∧
    (crossProduct (crossProduct (bicubicPatchDu L2 1 (1 / 2)) (bicubicPatchDv L2 1 (1 / 2)))
        (crossProduct (bicubicPatchDu R1_half 0 (1 / 2))
          (bicubicPatchDv R1_half 0 (1 / 2))) ≠ 0 ∧
     nL = ![4311 / 128, -114831 / 32768, 1305 / 16] ∧
     nR = ![8667 / 256, -239355 / 65536, 20871 / 256] ∧
     crossProduct nL nR = ![102228399 / 8388608, 508599 / 32768, -4577391 / 1048576] ∧
     crossProduct nL nR ≠ 0)
  have hL2p : ∀ c : Fin 3,
      (fun m n ↦ L2 m n c) = fun m n ↦ (l2Coord4096Int c m n : ℝ) / 4096 := fun c ↦ by
    dsimp only [L2, P0]; rw [mdcSubpatchQuadrant_br_proj, mdcSubpatch_proj]
    have hp : (fun i j ↦ concreteFiveValentFan 0 i j c) =
        fun i j ↦ (p0CoordInt c i j : ℝ) := by
      funext i j; simp only [concreteFiveValentFan_apply, p0CoordInt_eq]
    rw [hp, mdcSubpatch_int_eq, mdcSubpatchQuadrant_br_div_eq]; norm_num [l2Coord4096Int]
  have hR1p : ∀ c : Fin 3,
      (fun m n ↦ R1 m n c) = fun m n ↦ (r1Coord64Int c m n : ℝ) / 64 := fun c ↦ by
    dsimp only [R1, P0]; rw [mdcSubpatchQuadrant_br_proj]
    have hp : (fun i j ↦ concreteFiveValentFan 0 i j c) =
        fun i j ↦ (p0CoordInt c i j : ℝ) / 1 := by
      funext i j; simp only [concreteFiveValentFan_apply, p0CoordInt_eq, div_one]
    rw [hp, mdcSubpatchQuadrant_br_div_eq]; norm_num [r1Coord64Int]
  have hj := hierarchicalMDC_seam_jumps P0 0
  have hc0 : bicubicPatchEval L2 1 (1 / 2) = bicubicPatchEval R1_half 0 (1 / 2) := by
    simpa only [mdcIterBL_zero, mdcIterBL_succ] using hj.1 (1 / 2)
  have heVal : bicubicPatchEval L2 1 (1 / 2) = ![5105 / 1024, -9 / 4, -251 / 256] := by
    funext c
    rw [bicubicPatchEval_proj, hL2p c, bicubicPatchEval_u_one]
    simp only [smul_eq_mul, cubicBernstein_half]
    rw [sum_div_mul_div cubicB8Half (l2Coord4096Int c 3) (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_eval_z.1]; norm_num [step1_eval_z.2.1];
      norm_num [step1_eval_z.2.2]]
  have hduL : (4 : ℝ) • bicubicPatchDu L2 1 (1 / 2) = ![1137 / 128, -6, -1005 / 256] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDu_proj, hL2p c, bicubicPatchDu_one]
    simp only [smul_eq_mul, cubicBernstein_half, ← sub_div, ← Int.cast_sub]
    rw [sum_div_mul_div cubicB8Half _ (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_l2_deriv_z.1.1]; norm_num [step1_l2_deriv_z.1.2.1];
      norm_num [step1_l2_deriv_z.1.2.2]]
  have hduR : (2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) = ![4545 / 512, -6, -2025 / 512] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDu_proj, hR1p c, bicubicPatchDu_zero]
    simp only [smul_eq_mul, cubicBernstein_quarter, ← sub_div, ← Int.cast_sub]
    rw [sum_div_mul_div cubicB64Quarter _ (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_r1_deriv_z.1.1]; norm_num [step1_r1_deriv_z.1.2.1];
      norm_num [step1_r1_deriv_z.1.2.2]]
  have hdvL : (4 : ℝ) • bicubicPatchDv L2 1 (1 / 2) = ![603 / 128, 6, -27 / 16] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDv_proj, hL2p c, bicubicPatchDv_u_one]
    simp only [smul_eq_mul, cubicBernsteinDeriv_half]
    rw [sum_div_mul_div cubicBD4Half (l2Coord4096Int c 3) (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_l2_deriv_z.2.1.1]; norm_num [step1_l2_deriv_z.2.1.2.1];
      norm_num [step1_l2_deriv_z.2.1.2.2]]
  have hdvR : (2 : ℝ) • bicubicPatchDv R1 0 (1 / 4) = ![603 / 128, 6, -27 / 16] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDv_proj, hR1p c, bicubicPatchDv_u_zero]
    simp only [smul_eq_mul, cubicBernsteinDeriv_quarter]
    rw [sum_div_mul_div cubicBD16Quarter (r1Coord64Int c 0) (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_r1_deriv_z.2.1.1]; norm_num [step1_r1_deriv_z.2.1.2.1];
      norm_num [step1_r1_deriv_z.2.1.2.2]]
  have hduuL : (16 : ℝ) • bicubicPatchDuu L2 1 (1 / 2) = ![9 / 16, 0, -1143 / 128] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDuu_proj, hL2p c, bicubicPatchDuu_one]
    simp only [smul_eq_mul, cubicBernstein_half,
      show ∀ j : Fin 4, (l2Coord4096Int c 3 j : ℝ) / 4096 -
        2 * ((l2Coord4096Int c 2 j : ℝ) / 4096) + (l2Coord4096Int c 1 j : ℝ) / 4096 =
        ((l2Coord4096Int c 3 j - 2 * l2Coord4096Int c 2 j +
          l2Coord4096Int c 1 j : ℤ) : ℝ) / 4096 by intro j; push_cast; ring]
    rw [sum_div_mul_div cubicB8Half _ (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_l2_deriv_z.2.2.1]; norm_num [step1_l2_deriv_z.2.2.2.1];
      norm_num [step1_l2_deriv_z.2.2.2.2]]
  have hduuR : (4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) = ![63 / 128, 0, -297 / 32] := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, bicubicPatchDuu_proj, hR1p c, bicubicPatchDuu_zero]
    simp only [smul_eq_mul, cubicBernstein_quarter,
      show ∀ j : Fin 4, (r1Coord64Int c 0 j : ℝ) / 64 -
        2 * ((r1Coord64Int c 1 j : ℝ) / 64) + (r1Coord64Int c 2 j : ℝ) / 64 =
        ((r1Coord64Int c 0 j - 2 * r1Coord64Int c 1 j + r1Coord64Int c 2 j : ℤ) : ℝ) / 64 by
        intro j; push_cast; ring]
    rw [sum_div_mul_div cubicB64Quarter _ (by norm_num) (by norm_num)]
    fin_cases c <;> [norm_num [step1_r1_deriv_z.2.2.1]; norm_num [step1_r1_deriv_z.2.2.2.1];
      norm_num [step1_r1_deriv_z.2.2.2.2]]
  have hduJumpScaled :
      (4 : ℝ) • bicubicPatchDu L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) =
        ![3 / 512, 0, 15 / 512] := by rw [hduL, hduR]; funext c; fin_cases c <;> norm_num
  have hduJumpScaledNe :
      (4 : ℝ) • bicubicPatchDu L2 1 (1 / 2) - (2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) ≠ 0 := by
    intro h; have h0 := congrFun h 0; rw [hduJumpScaled] at h0; norm_num at h0
  have hRhalfDu :
      bicubicPatchDu R1_half 0 (1 / 2) = (1 / 2 : ℝ) • bicubicPatchDu R1 0 (1 / 4) := by
    dsimp only [R1_half]; rw [dcSubpatch_bl_du_zero]; norm_num
  have hRhalfDv :
      bicubicPatchDv R1_half 0 (1 / 2) = (1 / 2 : ℝ) • bicubicPatchDv R1 0 (1 / 4) := by
    have h1 := hasDerivAt_bicubicPatchEval_v R1_half 0 (1 / 2)
    have h2 : (fun t ↦ bicubicPatchEval R1_half 0 t) =
        fun t ↦ bicubicPatchEval R1 0 ((1 / 2 : ℝ) * t) := by
      funext t; dsimp only [R1_half]
      rw [bicubicPatchEval_deCasteljauSubpatch_bl, zero_div, div_eq_mul_inv, one_div, mul_comm]
    have h3 : HasDerivAt (fun t ↦ bicubicPatchEval R1 0 ((1 / 2 : ℝ) * t))
        ((1 / 2 : ℝ) • bicubicPatchDv R1 0 (1 / 4)) (1 / 2) := by
      have hlin := (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ)
      have hcomp := (hasDerivAt_bicubicPatchEval_v R1 0 ((1 / 2 : ℝ) * (1 / 2 : ℝ))).scomp
        (1 / 2 : ℝ) hlin
      simpa only [Function.comp_def, mul_one, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
        using hcomp
    rw [h2] at h1; exact h1.unique h3
  have hRhalfDuu :
      bicubicPatchDuu R1_half 0 (1 / 2) = (1 / 4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) := by
    dsimp only [R1_half]; rw [dcSubpatch_bl_duu_zero]; norm_num
  have hduJump : bicubicPatchDu L2 1 (1 / 2) - bicubicPatchDu R1_half 0 (1 / 2) ≠ 0 := by
    intro h; apply hduJumpScaledNe
    have h4 := congrArg ((4 : ℝ) • ·) h
    rw [smul_zero, smul_sub, hRhalfDu, smul_smul,
      show (4 : ℝ) * (1 / 2 : ℝ) = 2 by norm_num] at h4
    exact h4
  have hnotC1 : ¬ AdjacentSameDirC1 L2 R1_half := fun h ↦
    hduJump (sub_eq_zero.mpr (((adjacentSameDirC1_iff_eval_and_du L2 R1_half).mp h).2 (1 / 2)))
  have hduuJumpScaled :
      (16 : ℝ) • bicubicPatchDuu L2 1 (1 / 2) - (4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) =
        ![9 / 128, 0, 45 / 128] := by rw [hduuL, hduuR]; funext c; fin_cases c <;> norm_num
  have hduuJumpScaledNe :
      (16 : ℝ) • bicubicPatchDuu L2 1 (1 / 2) - (4 : ℝ) • bicubicPatchDuu R1 0 (1 / 4) ≠ 0 := by
    intro h; have h0 := congrFun h 0; rw [hduuJumpScaled] at h0; norm_num at h0
  have hduuJump : bicubicPatchDuu L2 1 (1 / 2) - bicubicPatchDuu R1_half 0 (1 / 2) ≠ 0 := by
    intro h; apply hduuJumpScaledNe
    have h16 := congrArg ((16 : ℝ) • ·) h
    rw [smul_zero, smul_sub, hRhalfDuu, smul_smul,
      show (16 : ℝ) * (1 / 4 : ℝ) = 4 by norm_num] at h16
    exact h16
  have hnotC2 : ¬ AdjacentSameDirC2 L2 R1_half := fun h ↦
    hduuJump (sub_eq_zero.mpr (((adjacentSameDirC2_iff_eval_du_duu L2 R1_half).mp h).2.2 (1 / 2)))
  have hnL : nL = ![4311 / 128, -114831 / 32768, 1305 / 16] := by
    dsimp only [nL]; rw [hduL, hdvL, cross_apply]; funext c; fin_cases c <;> norm_num
  have hnR : nR = ![8667 / 256, -239355 / 65536, 20871 / 256] := by
    dsimp only [nR]; rw [hduR, hdvR, cross_apply]; funext c; fin_cases c <;> norm_num
  have hcrossLR : crossProduct nL nR =
      ![102228399 / 8388608, 508599 / 32768, -4577391 / 1048576] := by
    rw [hnL, hnR, cross_apply]; funext c; fin_cases c <;> norm_num
  have hcrossLRne : crossProduct nL nR ≠ 0 := by
    intro h; have h0 := congrFun h 0; rw [hcrossLR] at h0; norm_num at h0
  have hcrossRawNe :
      crossProduct (crossProduct (bicubicPatchDu L2 1 (1 / 2)) (bicubicPatchDv L2 1 (1 / 2)))
        (crossProduct (bicubicPatchDu R1_half 0 (1 / 2))
          (bicubicPatchDv R1_half 0 (1 / 2))) ≠ 0 := by
    intro h; apply hcrossLRne
    have hnL' : nL = (16 : ℝ) • crossProduct (bicubicPatchDu L2 1 (1 / 2))
        (bicubicPatchDv L2 1 (1 / 2)) := by
      dsimp only [nL]; rw [LinearMap.map_smul₂, map_smul, smul_smul]; norm_num
    have hnR' : nR = (16 : ℝ) • crossProduct (bicubicPatchDu R1_half 0 (1 / 2))
        (bicubicPatchDv R1_half 0 (1 / 2)) := by
      dsimp only [nR]
      rw [hRhalfDu, hRhalfDv, LinearMap.map_smul₂, map_smul, LinearMap.map_smul₂, map_smul,
        smul_smul, smul_smul, smul_smul]
      norm_num
    rw [hnL', hnR', LinearMap.map_smul₂, map_smul, h, smul_zero, smul_zero]
  exact ⟨⟨hc0, heVal⟩, ⟨hduJump, hnotC1, hduJumpScaled, hduJumpScaledNe⟩,
    ⟨hduuJump, hnotC2, hduuJumpScaled, hduuJumpScaledNe⟩,
    ⟨hcrossRawNe, hnL, hnR, hcrossLR, hcrossLRne⟩⟩

/-- Top-level negation disproof (`article.tex:67`, `article.tex:162–173`, `article.tex:611`,
`article.tex:731, 741`): hierarchical `MDC + DC` subdivision on `concreteFiveValentFan 0`
fails `AdjacentSameDirC1` across the depth-1 interior seam. -/
theorem hierarchicalMDC_not_C1_on_fiveValentFan :
    ¬ AdjacentSameDirC1 step1L2 step1R1Half :=
  hierarchicalMDC_refutes_C1_C2_G1.2.1.2.1

end RationalMirrorAndStep1

/-! ### 2. Limit Grid, Weighted Contraction, and All-Depth Jump Persistence -/

section AllDepthPersistence

/-- `525`-scaled integer limit eigengrid coefficients for the `v10` basis mode. -/
def limit525C10 (m n : Fin 4) : ℤ :=
  match m.val, n.val with
  | 1, 0 => 525 | 2, 0 => 1050 | 2, 1 => 525 | 2, 2 => 375 | 2, 3 => 285
  | 3, 0 => 1575 | 3, 1 => 1050 | 3, 2 => 810 | 3, 3 => 653 | _, _ => 0

/-- `525`-scaled integer limit eigengrid coefficients for the `v01` basis mode. -/
def limit525C01 (m n : Fin 4) : ℤ := limit525C10 n m

/-- `525`-scaled integer limit eigengrid coefficients for the `v11` basis mode. -/
def limit525C11 (m n : Fin 4) : ℤ :=
  match m.val, n.val with
  | 1, 1 => 525 | 1, 2 => 525 | 1, 3 => 525 | 2, 1 => 525 | 2, 2 => 675 | 2, 3 => 765
  | 3, 1 => 525 | 3, 2 => 765 | 3, 3 => 922 | _, _ => 0

/-- Exact `λ = 1 / 2` eigengrid of `mdcSubpatch` determined by the 1-ring `(v10, v01, v11)` at
the origin (`0 ↦ 0`). -/
noncomputable def mdcLimitGrid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v10 v01 v11 : E) (m n : Fin 4) : E :=
  ((limit525C10 m n : ℝ) / 525) • v10 + ((limit525C01 m n : ℝ) / 525) • v01 +
    ((limit525C11 m n : ℝ) / 525) • v11

theorem mdcLimitGrid_def {E : Type*} [AddCommGroup E] [Module ℝ E] (v10 v01 v11 : E) :
    mdcLimitGrid v10 v01 v11 = fun m n ↦
      ((limit525C10 m n : ℝ) / 525) • v10 + ((limit525C01 m n : ℝ) / 525) • v01 +
        ((limit525C11 m n : ℝ) / 525) • v11 := by rfl

@[simp]
theorem mdcLimitGrid_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v10 v01 v11 : E) (m n : Fin 4) :
    mdcLimitGrid v10 v01 v11 m n =
      ((limit525C10 m n : ℝ) / 525) • v10 + ((limit525C01 m n : ℝ) / 525) • v01 +
        ((limit525C11 m n : ℝ) / 525) • v11 := by rfl

private lemma limitCoeff_eigen_z :
    (∀ m n : Fin 4, mdcSubpatch64Int limit525C10 m n = 32 * limit525C10 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int limit525C01 m n = 32 * limit525C01 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int limit525C11 m n = 32 * limit525C11 m n) := by decide

private lemma mdcSubpatch_scaled_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : Fin 4 → Fin 4 → ℤ) (v : E) :
    mdcSubpatch (fun i j ↦ ((c i j : ℝ) / 525) • v) =
      fun m n ↦ ((mdcSubpatch64Int c m n : ℝ) / (64 * 525)) • v := by
  funext m n; simp only [mdcSubpatch_apply, smul_smul, ← Finset.sum_smul]; congr 1
  have hreal := congrFun (congrFun (mdcSubpatch_div_eq c 525) m) n
  simpa only [mdcSubpatch_apply, smul_eq_mul] using hreal

/-- `mdcLimitGrid v10 v01 v11` is an exact `1 / 2`-eigengrid of `mdcSubpatch`. -/
theorem mdcSubpatch_mdcLimitGrid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v10 v01 v11 : E) :
    mdcSubpatch (mdcLimitGrid v10 v01 v11) =
      fun m n ↦ (1 / 2 : ℝ) • mdcLimitGrid v10 v01 v11 m n := by
  simp only [mdcLimitGrid_def, mdcSubpatch_add, mdcSubpatch_scaled_vec]
  funext m n
  rw [limitCoeff_eigen_z.1 m n, limitCoeff_eigen_z.2.1 m n, limitCoeff_eigen_z.2.2 m n]
  push_cast; module

private def offRing (i j : Fin 4) : Bool := decide (¬ (i.val ≤ 1 ∧ j.val ≤ 1))

private lemma mdcSubpatch_offRing_bound_z :
    ∀ m n : Fin 4,
      (∑ i : Fin 4, ∑ j : Fin 4,
        if offRing i j then mdcWtInt m n i j * (3 : ℤ) ^ (i.val + j.val) else 0) * 4 ≤
          dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val) := by decide

/-- Weighted contraction of `mdcSubpatch` in the `3^{m+n}` norm on grids vanishing at the
origin 1-ring `{(0,0), (1,0), (0,1), (1,1)}`. -/
theorem mdcSubpatch_weighted_contract {R : Fin 4 → Fin 4 → ℝ} {M : ℝ}
    (h00 : R 0 0 = 0) (h10 : R 1 0 = 0) (h01 : R 0 1 = 0) (h11 : R 1 1 = 0)
    (hbound : ∀ i j : Fin 4, |R i j| ≤ M * (3 : ℝ) ^ (i.val + j.val))
    (m n : Fin 4) :
    |mdcSubpatch R m n| ≤ (M / 4) * (3 : ℝ) ^ (m.val + n.val) := by
  have hM : 0 ≤ M := by simpa [h00] using hbound 0 0
  rw [mdcSubpatch_apply]; simp only [smul_eq_mul]
  have hw : ∀ i j : Fin 4, 0 ≤ (mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ) := by
    intro i j
    have hnum : (0 : ℝ) ≤ (mdcWeightTable m n i j : ℝ) := by
      exact_mod_cast mdcWeightTable_nonneg m n i j
    have hden : (0 : ℝ) < (dcWeightDenom m n : ℝ) := by
      simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]; positivity
    exact div_nonneg hnum hden.le
  have hterm : ∀ i j : Fin 4,
      |((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j| ≤
        (if offRing i j then
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * (3 : ℝ) ^ (i.val + j.val)
        else 0) * M := by
    intro i j; rw [abs_mul, abs_of_nonneg (hw i j)]
    by_cases h : offRing i j = true
    · simp only [h, ↓reduceIte]; have hb := hbound i j; have hwi := hw i j; nlinarith
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zero_mul]
      have hij : i.val ≤ 1 ∧ j.val ≤ 1 := by simpa [offRing, Bool.not_eq_true] using h
      have hR0 : R i j = 0 := by
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          first | exact h00 | exact h10 | exact h01 | exact h11
      simp [hR0]
  have hsum_le :
      |∑ i : Fin 4, ∑ j : Fin 4,
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j| ≤
        (∑ i : Fin 4, ∑ j : Fin 4,
          if offRing i j then
            ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * (3 : ℝ) ^ (i.val + j.val)
          else 0) * M := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j) ?_
    simp_rw [← Finset.sum_mul, le_refl]
  have hdenPos : (0 : ℝ) < (dcWeightDenom m n : ℝ) := by
    simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]; positivity
  have hz : (((∑ i : Fin 4, ∑ j : Fin 4,
      if offRing i j then mdcWtInt m n i j * (3 : ℤ) ^ (i.val + j.val) else 0) * 4 : ℤ) : ℝ) ≤
        ((dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val) : ℤ) : ℝ) := by
    exact_mod_cast mdcSubpatch_offRing_bound_z m n
  have hz' : (∑ i : Fin 4, ∑ j : Fin 4,
      if offRing i j then (mdcWeightTable m n i j : ℝ) * (3 : ℝ) ^ (i.val + j.val) else 0) * 4 ≤
        (dcWeightDenom m n : ℝ) * (3 : ℝ) ^ (m.val + n.val) := by
    push_cast at hz
    simpa only [mdcWtInt_eq, dcDenomInt_eq, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using hz
  have hL : (∑ i : Fin 4, ∑ j : Fin 4,
        if offRing i j then
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * (3 : ℝ) ^ (i.val + j.val)
        else 0) * (4 * (dcWeightDenom m n : ℝ)) =
      (∑ i : Fin 4, ∑ j : Fin 4,
        if offRing i j then (mdcWeightTable m n i j : ℝ) * (3 : ℝ) ^ (i.val + j.val)
        else 0) * 4 := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [field_simp [hdenPos.ne']; ring]
  have hq : (∑ i : Fin 4, ∑ j : Fin 4,
      if offRing i j then
        ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * (3 : ℝ) ^ (i.val + j.val)
      else 0) ≤ (1 / 4 : ℝ) * (3 : ℝ) ^ (m.val + n.val) := by
    have hdiv := div_le_div_of_nonneg_right (hL ▸ hz')
      (by positivity : (0 : ℝ) ≤ 4 * dcWeightDenom m n)
    have hden' : (4 * (dcWeightDenom m n : ℝ)) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hden'] at hdiv
    exact hdiv.trans_eq (by field_simp [hdenPos.ne'])
  nlinarith

private lemma mdcIterBL_diff_const_row (P : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (h1 : P 1 1 - P 1 0 = v) (h2 : P 2 1 - P 2 0 = v)
    (h3 : P 3 1 - P 3 0 = v) (d : ℕ) :
    mdcIterBL P d 1 1 - mdcIterBL P d 1 0 = ((1 / 2 : ℝ) ^ d) • v ∧
    mdcIterBL P d 2 1 - mdcIterBL P d 2 0 = ((1 / 2 : ℝ) ^ d) • v ∧
    mdcIterBL P d 3 1 - mdcIterBL P d 3 0 = ((1 / 2 : ℝ) ^ d) • v := by
  have hstep : ∀ (Q : Fin 4 → Fin 4 → Fin 3 → ℝ) (w : Fin 3 → ℝ),
      Q 1 1 - Q 1 0 = w → Q 2 1 - Q 2 0 = w → Q 3 1 - Q 3 0 = w →
      mdcSubpatch Q 1 1 - mdcSubpatch Q 1 0 = (1 / 2 : ℝ) • w ∧
      mdcSubpatch Q 2 1 - mdcSubpatch Q 2 0 = (1 / 2 : ℝ) • w ∧
      mdcSubpatch Q 3 1 - mdcSubpatch Q 3 0 = (1 / 2 : ℝ) • w := by
    intro Q w hq1 hq2 hq3
    have d1 : mdcSubpatch Q 1 1 - mdcSubpatch Q 1 0 = (1 / 2 : ℝ) • (Q 1 1 - Q 1 0) := by
      rw [mdcSubpatch_one_one, mdcSubpatch_one_zero]; module
    have hw21 : ∀ i j : Fin 4, mdcWtInt 2 1 i j =
        if j = 0 then (if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 1 else 0)
        else if j = 1 then (if i = 1 then 3 else if i = 2 then 1 else 0) else 0 := by decide
    have hw20 : ∀ i j : Fin 4, mdcWtInt 2 0 i j =
        if j = 0 then (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0)
        else 0 := by decide
    have hw31 : ∀ i j : Fin 4, mdcWtInt 3 1 i j =
        if j = 0 then 2 else if j = 1 then (if i = 1 ∨ i = 2 then 4 else 0) else 0 := by decide
    have hw30 : ∀ i j : Fin 4, mdcWtInt 3 0 i j =
        if j = 0 then (if i = 0 ∨ i = 3 then 1 else 3) else 0 := by decide
    have d2 : mdcSubpatch Q 2 1 - mdcSubpatch Q 2 0 =
        (3 / 8 : ℝ) • (Q 1 1 - Q 1 0) + (1 / 8 : ℝ) • (Q 2 1 - Q 2 0) := by
      simp only [mdcSubpatch_apply, ← mdcWtInt_eq, hw21, hw20, dcWeightDenom_apply,
        Fin.sum_univ_four]; norm_num; module
    have d3 : mdcSubpatch Q 3 1 - mdcSubpatch Q 3 0 =
        (1 / 4 : ℝ) • (Q 1 1 - Q 1 0) + (1 / 4 : ℝ) • (Q 2 1 - Q 2 0) := by
      simp only [mdcSubpatch_apply, ← mdcWtInt_eq, hw31, hw30, dcWeightDenom_apply,
        Fin.sum_univ_four]; norm_num; module
    exact ⟨by rw [d1, hq1], by rw [d2, hq1, hq2]; module, by rw [d3, hq1, hq2]; module⟩
  induction d with
  | zero => simpa using ⟨h1, h2, h3⟩
  | succ d ih =>
    obtain ⟨a1, a2, a3⟩ := hstep (mdcIterBL P d) (((1 / 2 : ℝ) ^ d) • v) ih.1 ih.2.1 ih.2.2
    simp only [mdcIterBL_succ, pow_succ', smul_smul] at a1 a2 a3 ⊢; exact ⟨a1, a2, a3⟩

private lemma p0_cornerTwist10_zero (d : ℕ) :
    cornerTwist (mdcIterBL (concreteFiveValentFan 0) d) 1 0 = 0 := by
  have hi : ∀ i : Fin 4, i ≠ 0 →
      concreteFiveValentFan 0 i 1 - concreteFiveValentFan 0 i 0 = ![1, 2, 0] := by
    intro i hi; funext c
    simp only [Pi.sub_apply, concreteFiveValentFan_apply, ← p0CoordInt_eq]
    have hq : ∀ i : Fin 4, i ≠ 0 →
        p0CoordInt 0 i 1 - p0CoordInt 0 i 0 = 1 ∧
        p0CoordInt 1 i 1 - p0CoordInt 1 i 0 = 2 ∧
        p0CoordInt 2 i 1 - p0CoordInt 2 i 0 = 0 := by decide
    have hci := hq i hi
    fin_cases c
    · simpa using congrArg (Int.cast : ℤ → ℝ) hci.1
    · simpa using congrArg (Int.cast : ℤ → ℝ) hci.2.1
    · simpa using congrArg (Int.cast : ℤ → ℝ) hci.2.2
  have hdiff := mdcIterBL_diff_const_row (concreteFiveValentFan 0) ![1, 2, 0]
    (hi 1 (by decide)) (hi 2 (by decide)) (hi 3 (by decide)) d
  simp only [cornerTwist_apply, Fin.reduceEq, ↓reduceIte]
  rw [show mdcIterBL (concreteFiveValentFan 0) d 3 0 - mdcIterBL (concreteFiveValentFan 0) d 2 0 -
      mdcIterBL (concreteFiveValentFan 0) d 3 1 + mdcIterBL (concreteFiveValentFan 0) d 2 1 =
      (mdcIterBL (concreteFiveValentFan 0) d 2 1 - mdcIterBL (concreteFiveValentFan 0) d 2 0) -
      (mdcIterBL (concreteFiveValentFan 0) d 3 1 - mdcIterBL (concreteFiveValentFan 0) d 3 0)
    by module, hdiff.2.1, hdiff.2.2, sub_self, smul_zero]

private def row4 (a b c d : ℤ) : Fin 4 → ℤ | 0 => a | 1 => b | 2 => c | 3 => d
private def grid4Of (r0 r1 r2 r3 : Fin 4 → ℤ) (m n : Fin 4) : ℤ :=
  match m.val with | 0 => r0 n | 1 => r1 n | 2 => r2 n | _ => r3 n

private def p0xGrid1 : Fin 4 → Fin 4 → ℤ :=
  grid4Of (row4 0 96 192 288) (row4 96 128 224 320)
    (row4 192 224 304 392) (row4 288 320 392 476)
private def p0xGrid2 : Fin 4 → Fin 4 → ℤ :=
  grid4Of (row4 0 3072 6144 9216) (row4 3072 4096 7168 10240)
    (row4 6144 7168 9664 12400) (row4 9216 10240 12400 14904)
private def p0xGrid3 : Fin 4 → Fin 4 → ℤ :=
  grid4Of (row4 0 98304 196608 294912) (row4 98304 131072 229376 327680)
    (row4 196608 229376 308992 396128) (row4 294912 327680 396128 475056)
private def p0xGrid4 : Fin 4 → Fin 4 → ℤ :=
  grid4Of (row4 0 3145728 6291456 9437184) (row4 3145728 4194304 7340032 10485760)
    (row4 6291456 7340032 9886720 12673216) (row4 9437184 10485760 12673216 15192800)
private def p0xGrid5 : Fin 4 → Fin 4 → ℤ :=
  grid4Of (row4 0 100663296 201326592 301989888) (row4 100663296 134217728 234881024 335544320)
    (row4 201326592 234881024 316370944 405531008) (row4 301989888 335544320 405531008 486129856)

private lemma p0x_d0_bound_z :
    ∀ m n : Fin 4,
      100 * |525 * p0CoordInt 0 m n -
        (3 * limit525C10 m n + 3 * limit525C01 m n + 4 * limit525C11 m n)| ≤
          525 * (3 : ℤ) ^ (m.val + n.val) := by decide

private lemma p0x_limit_twist_z :
    cornerTwist4Int
      (fun m n ↦ 3 * limit525C10 m n + 3 * limit525C01 m n + 4 * limit525C11 m n) 1 1 = -134 := by
  decide

private lemma p0x_grid_steps_z :
    (∀ m n : Fin 4, mdcSubpatch64Int (p0CoordInt 0) m n = p0xGrid1 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int p0xGrid1 m n = p0xGrid2 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int p0xGrid2 m n = p0xGrid3 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int p0xGrid3 m n = p0xGrid4 m n) ∧
    (∀ m n : Fin 4, mdcSubpatch64Int p0xGrid4 m n = p0xGrid5 m n) := by decide

private lemma p0x_iter_eq :
    mdcIterBL64Int (p0CoordInt 0) 1 = p0xGrid1 ∧
    mdcIterBL64Int (p0CoordInt 0) 2 = p0xGrid2 ∧
    mdcIterBL64Int (p0CoordInt 0) 3 = p0xGrid3 ∧
    mdcIterBL64Int (p0CoordInt 0) 4 = p0xGrid4 ∧
    mdcIterBL64Int (p0CoordInt 0) 5 = p0xGrid5 := by
  have h1 : mdcIterBL64Int (p0CoordInt 0) 1 = p0xGrid1 :=
    funext fun m ↦ funext (p0x_grid_steps_z.1 m)
  have h2 : mdcIterBL64Int (p0CoordInt 0) 2 = p0xGrid2 := by
    change mdcSubpatch64Int (mdcIterBL64Int (p0CoordInt 0) 1) = p0xGrid2
    rw [h1]; exact funext fun m ↦ funext (p0x_grid_steps_z.2.1 m)
  have h3 : mdcIterBL64Int (p0CoordInt 0) 3 = p0xGrid3 := by
    change mdcSubpatch64Int (mdcIterBL64Int (p0CoordInt 0) 2) = p0xGrid3
    rw [h2]; exact funext fun m ↦ funext (p0x_grid_steps_z.2.2.1 m)
  have h4 : mdcIterBL64Int (p0CoordInt 0) 4 = p0xGrid4 := by
    change mdcSubpatch64Int (mdcIterBL64Int (p0CoordInt 0) 3) = p0xGrid4
    rw [h3]; exact funext fun m ↦ funext (p0x_grid_steps_z.2.2.2.1 m)
  have h5 : mdcIterBL64Int (p0CoordInt 0) 5 = p0xGrid5 := by
    change mdcSubpatch64Int (mdcIterBL64Int (p0CoordInt 0) 4) = p0xGrid5
    rw [h4]; exact funext fun m ↦ funext (p0x_grid_steps_z.2.2.2.2 m)
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma p0x_small_depths_z :
    64 ^ 1 ≤ 24 * 2 ^ 1 * |cornerTwist4Int p0xGrid1 1 1| ∧
    64 ^ 2 ≤ 24 * 2 ^ 2 * |cornerTwist4Int p0xGrid2 1 1| ∧
    64 ^ 3 ≤ 24 * 2 ^ 3 * |cornerTwist4Int p0xGrid3 1 1| ∧
    64 ^ 4 ≤ 24 * 2 ^ 4 * |cornerTwist4Int p0xGrid4 1 1| ∧
    64 ^ 5 ≤ 24 * 2 ^ 5 * |cornerTwist4Int p0xGrid5 1 1| := by decide

private lemma p0x_rings_z :
    p0CoordInt 0 0 0 = 0 ∧ p0CoordInt 0 1 0 = 3 ∧
    p0CoordInt 0 0 1 = 3 ∧ p0CoordInt 0 1 1 = 4 := by decide

/-- Depth-`d` extraordinary corner subpatch along the bottom-left `MDC` chain on
`concreteFiveValentFan 0`. -/
noncomputable abbrev depthQ (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcIterBL (concreteFiveValentFan 0) d

/-- Depth-`(d+1)` `MDC` child patch `L_{d+1}` meeting regular `DC` subpatch `depthRHalf d`. -/
noncomputable abbrev depthLNext (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcSubpatchQuadrant (depthQ d) 1 0

/-- Depth-`d` regular `DC` half-subpatch `R_{d,half}` meeting `depthLNext d`. -/
noncomputable abbrev depthRHalf (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  deCasteljauSubpatch (mdcSubpatchQuadrant (mdcIterBL (concreteFiveValentFan 0) (d - 1)) 1 0) 0 0

/-- All-depth hierarchical `MDC + DC` failure on `concreteFiveValentFan 0`: for every depth `d ≥ 1`,
the right-edge corner twist `cornerTwist Q_d 1 1` is nonzero, `AdjacentSameDirC1` fails across
the `L_{d+1} / R_{d,half}` seam, and the rescaled `∂_u` jump at `t = 1` stays bounded away from
zero by at least `1 / 128` and converges geometrically to `67 / 1400`. -/
theorem hierarchicalMDC_persistent_jump_all_depths (d : ℕ) (hd : 1 ≤ d) :
    cornerTwist (depthQ d) 1 1 ≠ 0 ∧
    ¬ AdjacentSameDirC1 (depthLNext d) (depthRHalf d) ∧
    (1 / 128 : ℝ) ≤
      |(2 : ℝ) ^ d * (bicubicPatchDu (depthLNext d) 1 1 0 - bicubicPatchDu (depthRHalf d) 0 1 0)| ∧
    |(2 : ℝ) ^ d * (bicubicPatchDu (depthLNext d) 1 1 0 - bicubicPatchDu (depthRHalf d) 0 1 0) -
        (67 / 1400 : ℝ)| ≤
      (243 / 100 : ℝ) * (1 / 2 : ℝ) ^ d := by
  let P0 := concreteFiveValentFan 0
  let Qd := mdcIterBL P0 d
  let Lnext := mdcSubpatchQuadrant Qd 1 0
  let Rhalf := deCasteljauSubpatch (mdcSubpatchQuadrant (mdcIterBL P0 (d - 1)) 1 0) 0 0
  change cornerTwist Qd 1 1 ≠ 0 ∧
    ¬ AdjacentSameDirC1 Lnext Rhalf ∧
    (1 / 128 : ℝ) ≤ |(2 : ℝ) ^ d * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0)| ∧
    |(2 : ℝ) ^ d * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0) - (67 / 1400 : ℝ)| ≤
      (243 / 100 : ℝ) * (1 / 2 : ℝ) ^ d
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  let P0x : Fin 4 → Fin 4 → ℝ := fun i j ↦ (p0CoordInt 0 i j : ℝ)
  let Lx : Fin 4 → Fin 4 → ℝ := mdcLimitGrid (P0x 1 0) (P0x 0 1) (P0x 1 1)
  have hP0x : P0x = fun i j ↦ P0 i j 0 := by
    funext i j; simp only [P0x, P0, concreteFiveValentFan_apply, p0CoordInt_eq]
  have h00 : P0x 0 0 = 0 := by simp only [P0x, p0x_rings_z.1, Int.cast_zero]
  have h10 : P0x 1 0 = 3 := by simp only [P0x, p0x_rings_z.2.1]; norm_num
  have h01 : P0x 0 1 = 3 := by simp only [P0x, p0x_rings_z.2.2.1]; norm_num
  have h11 : P0x 1 1 = 4 := by simp only [P0x, p0x_rings_z.2.2.2]; norm_num
  have hLx_val : ∀ m n : Fin 4,
      Lx m n = ((3 * limit525C10 m n + 3 * limit525C01 m n + 4 * limit525C11 m n : ℤ) : ℝ) /
        525 := fun m n ↦ by
    simp only [Lx, mdcLimitGrid_apply, h10, h01, h11, smul_eq_mul]; push_cast; ring
  have hLx_eigen : mdcSubpatch Lx = fun m n ↦ (1 / 2 : ℝ) • Lx m n :=
    mdcSubpatch_mdcLimitGrid (P0x 1 0) (P0x 0 1) (P0x 1 1)
  have hconv : ∀ (n : ℕ) (m j : Fin 4),
      |(2 : ℝ) ^ n * mdcIterBL P0x n m j - Lx m j| ≤
        (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n * (3 : ℝ) ^ (m.val + j.val) := by
    intro n; induction n with
    | zero =>
      intro m j
      simp only [pow_zero, one_mul, mul_one, mdcIterBL_zero, hLx_val m j]
      have hz : ((100 * |525 * p0CoordInt 0 m j -
          (3 * limit525C10 m j + 3 * limit525C01 m j + 4 * limit525C11 m j)| : ℤ) : ℝ) ≤
            ((525 * (3 : ℤ) ^ (m.val + j.val) : ℤ) : ℝ) := by
        exact_mod_cast p0x_d0_bound_z m j
      push_cast at hz ⊢
      have habs : |(p0CoordInt 0 m j : ℝ) -
          (3 * (limit525C10 m j : ℝ) + 3 * (limit525C01 m j : ℝ) +
            4 * (limit525C11 m j : ℝ)) / 525| =
          |525 * (p0CoordInt 0 m j : ℝ) -
            (3 * (limit525C10 m j : ℝ) + 3 * (limit525C01 m j : ℝ) +
              4 * (limit525C11 m j : ℝ))| / 525 := by
        rw [show (p0CoordInt 0 m j : ℝ) -
            (3 * (limit525C10 m j : ℝ) + 3 * (limit525C01 m j : ℝ) +
              4 * (limit525C11 m j : ℝ)) / 525 =
            (525 * (p0CoordInt 0 m j : ℝ) -
              (3 * (limit525C10 m j : ℝ) + 3 * (limit525C01 m j : ℝ) +
                4 * (limit525C11 m j : ℝ))) / 525 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 525)]
      rw [show P0x m j = (p0CoordInt 0 m j : ℝ) from rfl, habs]; linarith
    | succ n ih =>
      intro m j
      let R : Fin 4 → Fin 4 → ℝ := fun a b ↦ (2 : ℝ) ^ n * mdcIterBL P0x n a b - Lx a b
      have hring := mdcIterBL_origin_ring h00 n
      have hR00 : R 0 0 = 0 := by
        dsimp only [R]; rw [hring.1, mul_zero, zero_sub, neg_eq_zero, hLx_val]
        norm_num [limit525C10, limit525C01, limit525C11]
      have hR10 : R 1 0 = 0 := by
        dsimp only [R]; rw [hring.2.2.2, smul_eq_mul, ← mul_assoc, ← mul_pow,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul, hLx_val, h10]
        norm_num [limit525C10, limit525C01, limit525C11]
      have hR01 : R 0 1 = 0 := by
        dsimp only [R]; rw [hring.2.2.1, smul_eq_mul, ← mul_assoc, ← mul_pow,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul, hLx_val, h01]
        norm_num [limit525C10, limit525C01, limit525C11]
      have hR11 : R 1 1 = 0 := by
        dsimp only [R]; rw [hring.2.1, smul_eq_mul, ← mul_assoc, ← mul_pow,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, one_mul, hLx_val, h11]
        norm_num [limit525C10, limit525C01, limit525C11]
      have hcon := mdcSubpatch_weighted_contract hR00 hR10 hR01 hR11 ih m j
      have hdiff : (2 : ℝ) ^ (n + 1) * mdcIterBL P0x (n + 1) m j - Lx m j =
          2 * mdcSubpatch R m j := by
        have hRdef : R = fun a b ↦ (2 : ℝ) ^ n • mdcIterBL P0x n a b + (-1 : ℝ) • Lx a b := by
          funext a b; simp [R]; ring
        have hsub : mdcSubpatch R m j =
            (2 : ℝ) ^ n * mdcIterBL P0x (n + 1) m j - (1 / 2 : ℝ) * Lx m j := by
          rw [hRdef, mdcSubpatch_add, mdcSubpatch_smul, mdcSubpatch_smul, mdcIterBL_succ,
            hLx_eigen]
          simp only [smul_eq_mul]; ring
        rw [hsub, pow_succ']; ring
      rw [hdiff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc 2 * |mdcSubpatch R m j|
          ≤ 2 * ((1 / 100 * (1 / 2 : ℝ) ^ n / 4) * (3 : ℝ) ^ (m.val + j.val)) :=
            mul_le_mul_of_nonneg_left hcon (by norm_num)
        _ = (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * (3 : ℝ) ^ (m.val + j.val) := by
            rw [pow_succ']; ring
  have htw_conv : ∀ n : ℕ,
      |(2 : ℝ) ^ n * cornerTwist (mdcIterBL P0x n) 1 1 - (-67 / 1050 : ℝ)| ≤
        (81 / 25 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hLtw : cornerTwist Lx 1 1 = -67 / 1050 := by
      have hLx_eq : Lx = fun m n ↦
          ((3 * limit525C10 m n + 3 * limit525C01 m n + 4 * limit525C11 m n : ℤ) : ℝ) / 525 :=
        funext fun m ↦ funext fun n ↦ hLx_val m n
      rw [hLx_eq, cornerTwist_div_eq, p0x_limit_twist_z]; norm_num
    rw [← hLtw]
    have htw_diff : (2 : ℝ) ^ n * cornerTwist (mdcIterBL P0x n) 1 1 - cornerTwist Lx 1 1 =
        (1 / 4 : ℝ) * (((2 : ℝ) ^ n * mdcIterBL P0x n 3 3 - Lx 3 3) -
          ((2 : ℝ) ^ n * mdcIterBL P0x n 2 3 - Lx 2 3) -
          ((2 : ℝ) ^ n * mdcIterBL P0x n 3 2 - Lx 3 2) +
          ((2 : ℝ) ^ n * mdcIterBL P0x n 2 2 - Lx 2 2)) := by
      simp only [cornerTwist_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul]; ring
    rw [htw_diff, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have b33 := hconv n 3 3; have b23 := hconv n 2 3
    have b32 := hconv n 3 2; have b22 := hconv n 2 2
    norm_num at b33 b23 b32 b22
    have t1 := abs_add_le (((2 : ℝ) ^ n * mdcIterBL P0x n 3 3 - Lx 3 3) -
      ((2 : ℝ) ^ n * mdcIterBL P0x n 2 3 - Lx 2 3) - ((2 : ℝ) ^ n * mdcIterBL P0x n 3 2 - Lx 3 2))
      ((2 : ℝ) ^ n * mdcIterBL P0x n 2 2 - Lx 2 2)
    have t2 := abs_sub ((2 : ℝ) ^ n * mdcIterBL P0x n 3 3 - Lx 3 3 -
      ((2 : ℝ) ^ n * mdcIterBL P0x n 2 3 - Lx 2 3)) ((2 : ℝ) ^ n * mdcIterBL P0x n 3 2 - Lx 3 2)
    have t3 := abs_sub ((2 : ℝ) ^ n * mdcIterBL P0x n 3 3 - Lx 3 3)
      ((2 : ℝ) ^ n * mdcIterBL P0x n 2 3 - Lx 2 3)
    linarith
  have hQd_proj : ∀ n, (fun m j ↦ mdcIterBL P0 n m j 0) = mdcIterBL P0x n := by
    intro n; induction n with
    | zero => simp only [mdcIterBL_zero, hP0x]
    | succ n ih => simp only [mdcIterBL_succ, mdcSubpatch_proj, ih]
  have htw_proj :
      ∀ n, cornerTwist (mdcIterBL P0 n) 1 1 0 = cornerTwist (mdcIterBL P0x n) 1 1 := fun n ↦ by
    simp only [cornerTwist_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← hQd_proj n]
  have hj := hierarchicalMDC_seam_jumps P0 k
  have hRhalf_eq : Rhalf =
      deCasteljauSubpatch (mdcSubpatchQuadrant (mdcIterBL P0 k) 1 0) 0 0 := by
    dsimp only [Rhalf]; rw [Nat.add_sub_cancel]
  have h10z : cornerTwist (mdcIterBL P0 (k + 1)) 1 0 = 0 := p0_cornerTwist10_zero (k + 1)
  have hjump : bicubicPatchDu Lnext 1 1 - bicubicPatchDu Rhalf 0 1 =
      (-3 / 4 : ℝ) • cornerTwist Qd 1 1 := by
    have h1 := hj.2.1 1
    simp only [cubicBernstein_at_one, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, mul_one] at h1
    rw [h10z, smul_zero, zero_add, smul_smul] at h1
    rw [hRhalf_eq, h1]
    change (-3 * (1 / 4 : ℝ)) • cornerTwist Qd 1 1 = (-3 / 4 : ℝ) • cornerTwist Qd 1 1
    norm_num
  have hjump0 :
      (2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0) =
        (-3 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) * cornerTwist (mdcIterBL P0x (k + 1)) 1 1) := by
    have h0 := congrFun hjump 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [h0, ← htw_proj (k + 1)]; ring
  have hconv_jump :
      |(2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0) -
          (67 / 1400 : ℝ)| ≤
        (243 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [hjump0, show (-3 / 4 : ℝ) *
          ((2 : ℝ) ^ (k + 1) * cornerTwist (mdcIterBL P0x (k + 1)) 1 1) - (67 / 1400 : ℝ) =
        (-3 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) *
          cornerTwist (mdcIterBL P0x (k + 1)) 1 1 - (-67 / 1050 : ℝ)) by ring,
      abs_mul, show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num]
    have ht := htw_conv (k + 1); linarith
  have hlow :
      (1 / 128 : ℝ) ≤ |(2 : ℝ) ^ (k + 1) *
        (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0)| := by
    by_cases hk5 : k + 1 ≤ 5
    · rw [hjump0]
      have htw_int : (64 : ℤ) ^ (k + 1) ≤
          24 * 2 ^ (k + 1) * |cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1| := by
        rcases k with _ | _ | _ | _ | _ | k
        · simpa [p0x_iter_eq.1] using p0x_small_depths_z.1
        · simpa [p0x_iter_eq.2.1] using p0x_small_depths_z.2.1
        · simpa [p0x_iter_eq.2.2.1] using p0x_small_depths_z.2.2.1
        · simpa [p0x_iter_eq.2.2.2.1] using p0x_small_depths_z.2.2.2.1
        · simpa [p0x_iter_eq.2.2.2.2] using p0x_small_depths_z.2.2.2.2
        · omega
      have htw_real : (64 : ℝ) ^ (k + 1) ≤
          24 * (2 : ℝ) ^ (k + 1) *
            |(cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ)| := by
        have hz : (((64 : ℤ) ^ (k + 1) : ℤ) : ℝ) ≤
            ((24 * 2 ^ (k + 1) *
              |cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1| : ℤ) : ℝ) := by
          exact_mod_cast htw_int
        simpa [Int.cast_abs] using hz
      have hct : cornerTwist (mdcIterBL P0x (k + 1)) 1 1 =
          (cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ) /
            (4 * (64 : ℝ) ^ (k + 1)) := by
        dsimp only [P0x]; rw [mdcIterBL_int_eq, cornerTwist_div_eq]
      rw [hct, show (-3 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) *
            ((cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ) /
              (4 * (64 : ℝ) ^ (k + 1)))) =
          ((-3 : ℝ) * (2 : ℝ) ^ (k + 1) *
            (cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ)) /
            (16 * (64 : ℝ) ^ (k + 1)) by ring,
        abs_div, abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)),
        abs_of_pos (by positivity : (0 : ℝ) < 16 * (64 : ℝ) ^ (k + 1))]
      have hdiv := div_le_div_of_nonneg_right htw_real
        (by positivity : (0 : ℝ) ≤ 128 * (64 : ℝ) ^ (k + 1))
      have hden : (64 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hL : (64 : ℝ) ^ (k + 1) / (128 * (64 : ℝ) ^ (k + 1)) = 1 / 128 := by field_simp
      have hR : 24 * (2 : ℝ) ^ (k + 1) *
            |(cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ)| /
            (128 * (64 : ℝ) ^ (k + 1)) =
          3 * (2 : ℝ) ^ (k + 1) *
            |(cornerTwist4Int (mdcIterBL64Int (p0CoordInt 0) (k + 1)) 1 1 : ℝ)| /
            (16 * (64 : ℝ) ^ (k + 1)) := by ring
      rwa [hL, hR] at hdiv
    · have hk6 : 6 ≤ k + 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk6
      have htri : (67 / 1400 : ℝ) -
          |(2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0)| ≤
          |(2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0) -
            (67 / 1400 : ℝ)| := by
        have h := abs_sub_abs_le_abs_sub (67 / 1400 : ℝ)
          ((2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0))
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 67 / 1400), abs_sub_comm] at h; linarith
      linarith
  have htw_ne : cornerTwist Qd 1 1 ≠ 0 := by
    intro h; have h0 : cornerTwist Qd 1 1 0 = 0 := congrFun h 0
    have hj0 : (2 : ℝ) ^ (k + 1) * (bicubicPatchDu Lnext 1 1 0 - bicubicPatchDu Rhalf 0 1 0) =
        0 := by
      rw [hjump0, ← htw_proj (k + 1), h0, mul_zero, mul_zero]
    rw [hj0, abs_zero] at hlow; linarith
  have hnotC1 : ¬ AdjacentSameDirC1 Lnext Rhalf := by
    intro hc1; rw [hRhalf_eq] at hc1; exact htw_ne ((hj.2.2.2.mp hc1).2)
  exact ⟨htw_ne, hnotC1, hlow, hconv_jump⟩

end AllDepthPersistence

end Papers.arxiv_2402_04319
