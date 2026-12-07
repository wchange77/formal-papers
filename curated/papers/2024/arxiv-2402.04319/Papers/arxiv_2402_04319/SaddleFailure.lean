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
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Failure of Full MDC Beyond Depth 1 on a Smooth Regular Saddle Patch

This module constructs the smooth regular hyperbolic paraboloid patch `saddlePatch`, establishes
its depth-2 full-`MDC` `C^2` discontinuity, and proves the all-depth conical-spike and
self-similar `λ = 1/2` limit-grid convergence bounds around `(1/2, 1/2, 0)` from Zarrinmehr,
Akleman, and Chen (`arXiv:2402.04319v1`). All results hold under standard Lean axioms.

## Main declarations

* `saddlePatch`, `saddlePatch_eval`, `saddlePatch_du`, `saddlePatch_dv`, `saddlePatch_regular`:
  the polynomial saddle surface `(u, v, (u - 1/2)(v - 1/2))` with unit vertical cross-product
  everywhere on `ℝ²`.
* `saddleDepth2Left`, `saddleDepth2Right`, `fullMDC_refutes_C2_on_saddlePatch`: depth-2 full-`MDC`
  subpatches meeting along `u = 1/2` satisfy `AdjacentSameDirC1` yet violate `AdjacentSameDirC2`
  with exact jump `16 • Δ(∂_u²) = (0, 0, 33/64)`.
* `saddleCornerBL`, `saddleCornerBR`, `saddleCornerTL`, `saddleCornerTR`,
  `saddleCorner_affine_symm`, `saddleCornerTR_xy`, `saddleCornerTR_z_symm`,
  `saddleCornerTR_z_boundary`, `fullMDC_saddle_conical_spike_all_depths`, `saddleLimitGrid`,
  `saddleCornerTR_sub_limit_bound`, `saddleCornerTR_outer_slope_ge`,
  `saddleCornerTR_outer_slope_bound`, `saddleCornerTR_eval_11_z_ge`: all-depth conical spike
  geometry, exact self-similar `λ = 1/2` limit grids, geometric convergence bounds, and uniform
  bounds used in `SaddleG1Failure`.
-/

public section

namespace Papers.arxiv_2402_04319

open BicubicBezier

/-! ### 1. Exact Integer-Scaled Evaluation Helpers -/

section IntHelpers

private abbrev GridInt := Fin 4 → Fin 4 → Fin 3 → ℤ

private noncomputable def gridOfInt (D : ℤ) (G : GridInt) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j k ↦ (G i j k : ℝ) / (D : ℝ)

private noncomputable def vecOfInt (D : ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun k ↦ (v k : ℝ) / (D : ℝ)

private def reflectUInt (G : GridInt) : GridInt :=
  fun i j ↦ G ⟨3 - i.val, by omega⟩ j

private def reflectVInt (G : GridInt) : GridInt :=
  fun i j ↦ G i ⟨3 - j.val, by omega⟩

private def reflectUVInt (G : GridInt) : GridInt :=
  fun i j ↦ G ⟨3 - i.val, by omega⟩ ⟨3 - j.val, by omega⟩

private def dcWt1DInt (m i : Fin 4) : ℤ :=
  match m.val, i.val with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
  | _, _ => 0

private def dcWtInt (m n i j : Fin 4) : ℤ :=
  dcWt1DInt m i * dcWt1DInt n j

private def dcDenomInt (m n : Fin 4) : ℤ :=
  2 ^ (m.val + n.val)

private def mdcWtInt (m n i j : Fin 4) : ℤ :=
  match m.val, n.val, j.val, i.val with
  | 0, _, _, _ => dcWtInt 0 n i j
  | _, 0, _, _ => dcWtInt m 0 i j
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
  | 3, 3, 3, 2 => 2 | 3, 3, 3, 3 => 2
  | _, _, _, _ => 0

private lemma dcDenomInt_eq (m n : Fin 4) : dcDenomInt m n = dcWeightDenom m n := by
  simp only [dcWeightDenom_apply]; rfl

private lemma dcWt1DInt_eq (m i : Fin 4) : dcWt1DInt m i = dcWeight1D m i := by
  fin_cases m <;> fin_cases i <;> rw [dcWeight1D_apply] <;> rfl

private lemma mdcWtInt_eq (m n i j : Fin 4) : mdcWtInt m n i j = mdcWeightTable m n i j := by
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
  rcases h4 m with rfl | rfl | rfl | rfl <;> rcases h4 n with rfl | rfl | rfl | rfl
  all_goals first
    | (rw [mdcWeightTable_boundary_eq_dc (Or.inl rfl), dcWeightTable_apply,
        ← dcWt1DInt_eq, ← dcWt1DInt_eq]; rfl)
    | (rw [mdcWeightTable_boundary_eq_dc (Or.inr rfl), dcWeightTable_apply,
        ← dcWt1DInt_eq, ← dcWt1DInt_eq]; rfl)
    | (rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl <;>
        rw [mdcWeightTable_apply] <;> rfl)

private def sum4 (f : Fin 4 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3

private lemma sum_fin4_eq_sum4 (f : Fin 4 → ℤ) : ∑ i : Fin 4, f i = sum4 f := by
  rw [Fin.sum_univ_four]; rfl

private def mdcSubpatchScaledInt (G : GridInt) : GridInt :=
  fun m n k ↦ sum4 fun i ↦ sum4 fun j ↦
    mdcWtInt m n i j * (2 ^ (6 - m.val - n.val) : ℤ) * G i j k

private def mdcQuadrantScaledInt (G : GridInt) (qu qv : Fin 2) : GridInt :=
  if qu = 0 then
    if qv = 0 then mdcSubpatchScaledInt G
    else reflectVInt (mdcSubpatchScaledInt (reflectVInt G))
  else
    if qv = 0 then reflectUInt (mdcSubpatchScaledInt (reflectUInt G))
    else reflectUVInt (mdcSubpatchScaledInt (reflectUVInt G))

private def bernstein8 (i : Fin 4) (a : ℤ) : ℤ :=
  (Nat.choose 3 i.val : ℤ) * a ^ i.val * (2 - a) ^ (3 - i.val)

private def bernsteinDeriv8 (i : Fin 4) (a : ℤ) : ℤ :=
  match i with
  | 0 => -6 * (2 - a) ^ 2
  | 1 => 6 * (2 - a) ^ 2 - 12 * a * (2 - a)
  | 2 => 12 * a * (2 - a) - 6 * a ^ 2
  | 3 => 6 * a ^ 2

private def bernsteinDeriv2_8 (i : Fin 4) (a : ℤ) : ℤ :=
  match i with
  | 0 => 24 * (2 - a)
  | 1 => -48 * (2 - a) + 24 * a
  | 2 => 24 * (2 - a) - 48 * a
  | 3 => 24 * a

private def eval64Int (G : GridInt) (a b : ℤ) : Fin 3 → ℤ :=
  fun k ↦ sum4 fun i ↦ sum4 fun j ↦ bernstein8 i a * bernstein8 j b * G i j k

private def du64Int (G : GridInt) (a b : ℤ) : Fin 3 → ℤ :=
  fun k ↦ sum4 fun i ↦ sum4 fun j ↦ bernsteinDeriv8 i a * bernstein8 j b * G i j k

private def dv64Int (G : GridInt) (a b : ℤ) : Fin 3 → ℤ :=
  fun k ↦ sum4 fun i ↦ sum4 fun j ↦ bernstein8 i a * bernsteinDeriv8 j b * G i j k

private def duu64Int (G : GridInt) (a b : ℤ) : Fin 3 → ℤ :=
  fun k ↦ sum4 fun i ↦ sum4 fun j ↦ bernsteinDeriv2_8 i a * bernstein8 j b * G i j k

private def crossInt (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma gridOfInt_reflectU (D : ℤ) (G : GridInt) :
    reflectGridU (gridOfInt D G) = gridOfInt D (reflectUInt G) := by
  funext i j k; simp only [reflectGridU_apply, gridOfInt, reflectUInt]

private lemma gridOfInt_reflectV (D : ℤ) (G : GridInt) :
    reflectGridV (gridOfInt D G) = gridOfInt D (reflectVInt G) := by
  funext i j k; simp only [reflectGridV_apply, gridOfInt, reflectVInt]

private lemma gridOfInt_reflectUV (D : ℤ) (G : GridInt) :
    reflectGridUV (gridOfInt D G) = gridOfInt D (reflectUVInt G) := by
  funext i j k; simp only [reflectGridUV_apply, gridOfInt, reflectUVInt]

private lemma gridOfInt_mdcSubpatch (D : ℤ) (G : GridInt) :
    mdcSubpatch (gridOfInt D G) = gridOfInt (64 * D) (mdcSubpatchScaledInt G) := by
  have hpow : ∀ m n : Fin 4, dcDenomInt m n * (2 ^ (6 - m.val - n.val) : ℤ) = 64 := by
    decide
  funext m n k
  simp only [mdcSubpatch_apply, mdcSubpatchScaledInt, ← sum_fin4_eq_sum4, gridOfInt,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mdcWtInt_eq, ← dcDenomInt_eq,
    div_eq_mul_inv, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (dcDenomInt m n : ℝ) * (2 ^ (6 - m.val - n.val) : ℝ) = 64 := by
    exact_mod_cast hpow m n
  have h64 : (64 : ℝ)⁻¹ = (dcDenomInt m n : ℝ)⁻¹ * (2 ^ (6 - m.val - n.val) : ℝ)⁻¹ := by
    rw [← hp, mul_inv]
  have h2 : (2 : ℝ) ^ (6 - m.val - n.val) * (2 ^ (6 - m.val - n.val) : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  calc
    (mdcWtInt m n i j : ℝ) * (dcDenomInt m n : ℝ)⁻¹ * ((G i j k : ℝ) * (D : ℝ)⁻¹)
      = (mdcWtInt m n i j : ℝ) * 1 * (dcDenomInt m n : ℝ)⁻¹ * (G i j k : ℝ) * (D : ℝ)⁻¹ := by
          ring
    _ = (mdcWtInt m n i j : ℝ) *
          ((2 : ℝ) ^ (6 - m.val - n.val) * (2 ^ (6 - m.val - n.val) : ℝ)⁻¹) *
          (dcDenomInt m n : ℝ)⁻¹ * (G i j k : ℝ) * (D : ℝ)⁻¹ := by rw [h2]
    _ = ((mdcWtInt m n i j : ℝ) * (2 ^ (6 - m.val - n.val) : ℝ) * (G i j k : ℝ)) *
          (((dcDenomInt m n : ℝ)⁻¹ * (2 ^ (6 - m.val - n.val) : ℝ)⁻¹) * (D : ℝ)⁻¹) := by
          ring
    _ = ((mdcWtInt m n i j * (2 ^ (6 - m.val - n.val) : ℤ) * G i j k : ℤ) : ℝ) *
          ((64 * D : ℤ) : ℝ)⁻¹ := by
          rw [← h64]; push_cast; rw [mul_inv]

private lemma gridOfInt_mdcQuadrant (D : ℤ) (G : GridInt) (qu qv : Fin 2) :
    mdcSubpatchQuadrant (gridOfInt D G) qu qv =
      gridOfInt (64 * D) (mdcQuadrantScaledInt G qu qv) := by
  have hq : ∀ q : Fin 2, q = 0 ∨ q = 1 := fun q ↦ by fin_cases q <;> simp
  rcases hq qu with rfl | rfl <;> rcases hq qv with rfl | rfl
  · simp only [mdcSubpatchQuadrant_bl, mdcQuadrantScaledInt, ↓reduceIte, gridOfInt_mdcSubpatch]
  · simp only [mdcSubpatchQuadrant_tl, mdcQuadrantScaledInt, ↓reduceIte, Fin.reduceEq,
      gridOfInt_reflectV, gridOfInt_mdcSubpatch]
  · simp only [mdcSubpatchQuadrant_br, mdcQuadrantScaledInt, ↓reduceIte, Fin.reduceEq,
      gridOfInt_reflectU, gridOfInt_mdcSubpatch]
  · simp only [mdcSubpatchQuadrant_tr, mdcQuadrantScaledInt, ↓reduceIte, Fin.reduceEq,
      gridOfInt_reflectUV, gridOfInt_mdcSubpatch]

private lemma cubicBernstein_half_eq (i : Fin 4) (a : ℤ) :
    cubicBernstein i ((a : ℝ) / 2) = (bernstein8 i a : ℝ) / 8 := by
  fin_cases i <;>
  · simp only [bernstein8, cubicBernstein_apply]
    push_cast; norm_num; ring

private lemma cubicBernsteinDeriv_half_eq (i : Fin 4) (a : ℤ) :
    cubicBernsteinDeriv i ((a : ℝ) / 2) = (bernsteinDeriv8 i a : ℝ) / 8 := by
  fin_cases i <;> · simp only [bernsteinDeriv8, cubicBernsteinDeriv_def]; push_cast; ring

private lemma cubicBernsteinDeriv2_half_eq (i : Fin 4) (a : ℤ) :
    cubicBernsteinDeriv2 i ((a : ℝ) / 2) = (bernsteinDeriv2_8 i a : ℝ) / 8 := by
  fin_cases i <;> · simp only [bernsteinDeriv2_8, cubicBernsteinDeriv2_def]; push_cast; ring

private lemma sum_scaled64_eq {D : ℤ} {f1 f2 : Fin 4 → ℝ} {g1 g2 : Fin 4 → ℤ}
    (hf1 : ∀ i, f1 i = (g1 i : ℝ) / 8) (hf2 : ∀ j, f2 j = (g2 j : ℝ) / 8)
    (G : GridInt) (k : Fin 3) :
    ∑ i : Fin 4, ∑ j : Fin 4, (f1 i * f2 j) * ((G i j k : ℝ) / (D : ℝ)) =
      ((∑ i : Fin 4, ∑ j : Fin 4, g1 i * g2 j * G i j k : ℤ) : ℝ) / ((64 * D : ℤ) : ℝ) := by
  simp only [hf1, hf2, div_eq_mul_inv, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h64 : ((64 : ℝ) * (D : ℝ))⁻¹ = ((8 : ℝ)⁻¹ * (8 : ℝ)⁻¹) * (D : ℝ)⁻¹ := by
    rw [mul_inv]; norm_num
  rw [h64]; ring

private lemma vecOfInt_eval64_eq {D : ℤ} (G : GridInt) {a b : ℤ} {u v : ℝ}
    (hu : u = (a : ℝ) / 2 := by norm_num) (hv : v = (b : ℝ) / 2 := by norm_num) :
    bicubicPatchEval (gridOfInt D G) u v = vecOfInt (64 * D) (eval64Int G a b) := by
  rw [hu, hv]; funext k
  simp only [bicubicPatchEval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridOfInt,
    vecOfInt, eval64Int, ← sum_fin4_eq_sum4]
  exact sum_scaled64_eq (fun i ↦ cubicBernstein_half_eq i a)
    (fun j ↦ cubicBernstein_half_eq j b) G k

private lemma vecOfInt_du64_eq {D : ℤ} (G : GridInt) {a b : ℤ} {u v : ℝ}
    (hu : u = (a : ℝ) / 2 := by norm_num) (hv : v = (b : ℝ) / 2 := by norm_num) :
    bicubicPatchDu (gridOfInt D G) u v = vecOfInt (64 * D) (du64Int G a b) := by
  rw [hu, hv]; funext k
  simp only [bicubicPatchDu_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridOfInt,
    vecOfInt, du64Int, ← sum_fin4_eq_sum4]
  exact sum_scaled64_eq (fun i ↦ cubicBernsteinDeriv_half_eq i a)
    (fun j ↦ cubicBernstein_half_eq j b) G k

private lemma vecOfInt_dv64_eq {D : ℤ} (G : GridInt) {a b : ℤ} {u v : ℝ}
    (hu : u = (a : ℝ) / 2 := by norm_num) (hv : v = (b : ℝ) / 2 := by norm_num) :
    bicubicPatchDv (gridOfInt D G) u v = vecOfInt (64 * D) (dv64Int G a b) := by
  rw [hu, hv]; funext k
  simp only [bicubicPatchDv_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridOfInt,
    vecOfInt, dv64Int, ← sum_fin4_eq_sum4]
  exact sum_scaled64_eq (fun i ↦ cubicBernstein_half_eq i a)
    (fun j ↦ cubicBernsteinDeriv_half_eq j b) G k

private lemma vecOfInt_duu64_eq {D : ℤ} (G : GridInt) {a b : ℤ} {u v : ℝ}
    (hu : u = (a : ℝ) / 2 := by norm_num) (hv : v = (b : ℝ) / 2 := by norm_num) :
    bicubicPatchDuu (gridOfInt D G) u v = vecOfInt (64 * D) (duu64Int G a b) := by
  rw [hu, hv]; funext k
  simp only [bicubicPatchDuu_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridOfInt,
    vecOfInt, duu64Int, ← sum_fin4_eq_sum4]
  exact sum_scaled64_eq (fun i ↦ cubicBernsteinDeriv2_half_eq i a)
    (fun j ↦ cubicBernstein_half_eq j b) G k

private lemma vecOfInt_cross (D1 D2 : ℤ) (a b : Fin 3 → ℤ) :
    crossProduct (vecOfInt D1 a) (vecOfInt D2 b) =
      vecOfInt (D1 * D2) (crossInt a b) := by
  funext k
  fin_cases k <;> · simp only [cross_apply, vecOfInt, crossInt]; push_cast; ring

private lemma vecOfInt_eq_vec3 {D : ℤ} {v : Fin 3 → ℤ} (n0 d0 n1 d1 n2 d2 : ℤ)
    {target : Fin 3 → ℝ}
    (h : D ≠ 0 ∧ d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧
      v 0 * d0 = n0 * D ∧ v 1 * d1 = n1 * D ∧ v 2 * d2 = n2 * D)
    (ht : ![(n0 : ℝ) / (d0 : ℝ), (n1 : ℝ) / (d1 : ℝ), (n2 : ℝ) / (d2 : ℝ)] = target) :
    vecOfInt D v = target := by
  rcases h with ⟨hD, hd0, hd1, hd2, h0, h1, h2⟩
  have hDr : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
  rw [← ht]; funext k; fin_cases k
  · exact (div_eq_div_iff hDr (Int.cast_ne_zero.mpr hd0)).mpr (by exact_mod_cast h0)
  · exact (div_eq_div_iff hDr (Int.cast_ne_zero.mpr hd1)).mpr (by exact_mod_cast h1)
  · exact (div_eq_div_iff hDr (Int.cast_ne_zero.mpr hd2)).mpr (by exact_mod_cast h2)

end IntHelpers

/-! ### 2. Smooth Regular Saddle Patch -/

section SaddlePatch

/-- Exact bicubic control grid for the hyperbolic paraboloid `(u, v, (u - 1/2)(v - 1/2))`. -/
noncomputable def saddlePatch : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j ↦ ![(i : ℝ) / 3, (j : ℝ) / 3, ((i : ℝ) / 3 - 1 / 2) * ((j : ℝ) / 3 - 1 / 2)]

theorem saddlePatch_def :
    saddlePatch = fun (i j : Fin 4) ↦
      ![(i : ℝ) / 3, (j : ℝ) / 3, ((i : ℝ) / 3 - 1 / 2) * ((j : ℝ) / 3 - 1 / 2)] := by
  rfl

@[simp]
theorem saddlePatch_apply (i j : Fin 4) :
    saddlePatch i j =
      ![(i : ℝ) / 3, (j : ℝ) / 3, ((i : ℝ) / 3 - 1 / 2) * ((j : ℝ) / 3 - 1 / 2)] := by
  rfl

private def saddlePatch36Int : GridInt :=
  fun i j ↦ ![(12 : ℤ) * i.val, (12 : ℤ) * j.val,
    ((2 : ℤ) * i.val - 3) * ((2 : ℤ) * j.val - 3)]

private lemma saddlePatch_eq_gridOfInt :
    saddlePatch = gridOfInt 36 saddlePatch36Int := by
  funext i j k
  fin_cases k <;> · simp only [saddlePatch_apply, gridOfInt, saddlePatch36Int]; push_cast; ring

theorem saddlePatch_eval (u v : ℝ) :
    bicubicPatchEval saddlePatch u v = ![u, v, (u - 1 / 2) * (v - 1 / 2)] := by
  ext k
  fin_cases k <;>
  · simp only [bicubicPatchEval_apply, Finset.sum_apply, Fin.sum_univ_four, saddlePatch_apply,
      cubicBernstein_zero_idx, cubicBernstein_one_idx, cubicBernstein_two_idx,
      cubicBernstein_three_idx]
    norm_num; ring

theorem saddlePatch_du (u v : ℝ) :
    bicubicPatchDu saddlePatch u v = ![1, 0, v - 1 / 2] := by
  ext k
  fin_cases k <;>
  · simp only [bicubicPatchDu_def, Finset.sum_apply, Fin.sum_univ_four, saddlePatch_apply,
      cubicBernsteinDeriv_zero_idx, cubicBernsteinDeriv_one_idx, cubicBernsteinDeriv_two_idx,
      cubicBernsteinDeriv_three_idx, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num; ring

theorem saddlePatch_dv (u v : ℝ) :
    bicubicPatchDv saddlePatch u v = ![0, 1, u - 1 / 2] := by
  ext k
  fin_cases k <;>
  · simp only [bicubicPatchDv_def, Finset.sum_apply, Fin.sum_univ_four, saddlePatch_apply,
      cubicBernsteinDeriv_zero_idx, cubicBernsteinDeriv_one_idx, cubicBernsteinDeriv_two_idx,
      cubicBernsteinDeriv_three_idx, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num; ring

theorem saddlePatch_regular (u v : ℝ) :
    crossProduct (bicubicPatchDu saddlePatch u v) (bicubicPatchDv saddlePatch u v) 2 = 1 := by
  rw [saddlePatch_du, saddlePatch_dv, cross_apply]; norm_num

theorem saddlePatch_regular_ne_zero (u v : ℝ) :
    crossProduct (bicubicPatchDu saddlePatch u v) (bicubicPatchDv saddlePatch u v) ≠ 0 := by
  intro h; have h2 := congrFun h 2; rw [saddlePatch_regular] at h2; norm_num at h2

end SaddlePatch

/-! ### 3. Full-`MDC` Depth-2 `C^2` Failure (`u = 1/2, v = 1/8`) -/

section Depth2C2Failure

/-- Depth-2 full-`MDC` left subpatch on `[1/4, 1/2] × [0, 1/4]`. -/
noncomputable def saddleDepth2Left : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 0 0) 1 0

/-- Depth-2 full-`MDC` right subpatch on `[1/2, 3/4] × [0, 1/4]`. -/
noncomputable def saddleDepth2Right : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 1 0) 0 0

theorem saddleDepth2Left_def :
    saddleDepth2Left = mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 0 0) 1 0 := by
  rfl

theorem saddleDepth2Right_def :
    saddleDepth2Right = mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 1 0) 0 0 := by
  rfl

@[simp]
theorem saddleDepth2Left_apply (i j : Fin 4) :
    saddleDepth2Left i j = mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 0 0) 1 0 i j := by
  rfl

@[simp]
theorem saddleDepth2Right_apply (i j : Fin 4) :
    saddleDepth2Right i j = mdcSubpatchQuadrant (mdcSubpatchQuadrant saddlePatch 1 0) 0 0 i j := by
  rfl

private def depth2LeftInt : GridInt :=
  mdcQuadrantScaledInt (mdcQuadrantScaledInt saddlePatch36Int 0 0) 1 0

private def depth2RightInt : GridInt :=
  mdcQuadrantScaledInt (mdcQuadrantScaledInt saddlePatch36Int 1 0) 0 0

private lemma depth2Left_eq_gridOfInt :
    saddleDepth2Left = gridOfInt 147456 depth2LeftInt := by
  rw [saddleDepth2Left_def, saddlePatch_eq_gridOfInt, gridOfInt_mdcQuadrant, gridOfInt_mdcQuadrant]
  rfl

private lemma depth2Right_eq_gridOfInt :
    saddleDepth2Right = gridOfInt 147456 depth2RightInt := by
  rw [saddleDepth2Right_def, saddlePatch_eq_gridOfInt, gridOfInt_mdcQuadrant,
    gridOfInt_mdcQuadrant]
  rfl

theorem fullMDC_refutes_C2_on_saddlePatch :
    AdjacentSameDirC1 saddleDepth2Left saddleDepth2Right ∧
    ¬ AdjacentSameDirC2 saddleDepth2Left saddleDepth2Right ∧
    bicubicPatchEval saddleDepth2Left 1 (1 / 2) = ![1 / 2, 1 / 8, 0] ∧
    bicubicPatchEval saddleDepth2Right 0 (1 / 2) = ![1 / 2, 1 / 8, 0] ∧
    (4 : ℝ) • bicubicPatchDu saddleDepth2Left 1 (1 / 2) = ![1, 0, -101 / 256] ∧
    (4 : ℝ) • bicubicPatchDu saddleDepth2Right 0 (1 / 2) = ![1, 0, -101 / 256] ∧
    (16 : ℝ) • bicubicPatchDuu saddleDepth2Left 1 (1 / 2) = ![0, 0, 33 / 128] ∧
    (16 : ℝ) • bicubicPatchDuu saddleDepth2Right 0 (1 / 2) = ![0, 0, -33 / 128] ∧
    (16 : ℝ) • (bicubicPatchDuu saddleDepth2Left 1 (1 / 2) -
      bicubicPatchDuu saddleDepth2Right 0 (1 / 2)) = ![0, 0, 33 / 64] ∧
    bicubicPatchDuu saddleDepth2Left 1 (1 / 2) -
      bicubicPatchDuu saddleDepth2Right 0 (1 / 2) = ![0, 0, 33 / 1024] := by
  have hc1q : ∀ j : Fin 4, ∀ k : Fin 3,
      depth2LeftInt 3 j k = depth2RightInt 0 j k ∧
      depth2LeftInt 3 j k - depth2LeftInt 2 j k = depth2RightInt 1 j k - depth2RightInt 0 j k := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  have hc1 : AdjacentSameDirC1 saddleDepth2Left saddleDepth2Right := by
    rw [adjacentSameDirC1_iff_eval_and_du, depth2Left_eq_gridOfInt, depth2Right_eq_gridOfInt]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (cubicBernstein j v • ·) ?_
      funext k; simp only [gridOfInt, (hc1q j k).1]
    · simp only [bicubicPatchDu_one, bicubicPatchDu_zero]
      refine congrArg ((3 : ℝ) • ·) (Finset.sum_congr rfl fun j _ ↦
        congrArg (cubicBernstein j v • ·) ?_)
      funext k; simp only [Pi.sub_apply, gridOfInt]
      have hsub : (depth2LeftInt 3 j k : ℝ) - (depth2LeftInt 2 j k : ℝ) =
          (depth2RightInt 1 j k : ℝ) - (depth2RightInt 0 j k : ℝ) := by
        exact_mod_cast (hc1q j k).2
      rw [← sub_div, ← sub_div, hsub]
  have heL : bicubicPatchEval saddleDepth2Left 1 (1 / 2) = ![1 / 2, 1 / 8, 0] := by
    rw [depth2Left_eq_gridOfInt, vecOfInt_eval64_eq _ (a := 2) (b := 1) (u := 1) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 1 2 1 8 0 1 (by decide) (by ext k; fin_cases k <;> norm_num)
  have heR : bicubicPatchEval saddleDepth2Right 0 (1 / 2) = ![1 / 2, 1 / 8, 0] := by
    rw [depth2Right_eq_gridOfInt, vecOfInt_eval64_eq _ (a := 0) (b := 1) (u := 0) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 1 2 1 8 0 1 (by decide) (by ext k; fin_cases k <;> norm_num)
  have hduL : bicubicPatchDu saddleDepth2Left 1 (1 / 2) = ![1 / 4, 0, -101 / 1024] := by
    rw [depth2Left_eq_gridOfInt, vecOfInt_du64_eq _ (a := 2) (b := 1) (u := 1) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 1 4 0 1 (-101) 1024 (by decide) (by ext k; fin_cases k <;> norm_num)
  have hduR : bicubicPatchDu saddleDepth2Right 0 (1 / 2) = ![1 / 4, 0, -101 / 1024] := by
    rw [depth2Right_eq_gridOfInt, vecOfInt_du64_eq _ (a := 0) (b := 1) (u := 0) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 1 4 0 1 (-101) 1024 (by decide) (by ext k; fin_cases k <;> norm_num)
  have hduuL : bicubicPatchDuu saddleDepth2Left 1 (1 / 2) = ![0, 0, 33 / 2048] := by
    rw [depth2Left_eq_gridOfInt, vecOfInt_duu64_eq _ (a := 2) (b := 1) (u := 1) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 0 1 0 1 33 2048 (by decide) (by ext k; fin_cases k <;> norm_num)
  have hduuR : bicubicPatchDuu saddleDepth2Right 0 (1 / 2) = ![0, 0, -33 / 2048] := by
    rw [depth2Right_eq_gridOfInt, vecOfInt_duu64_eq _ (a := 0) (b := 1) (u := 0) (v := 1 / 2)]
    exact vecOfInt_eq_vec3 0 1 0 1 (-33) 2048 (by decide) (by ext k; fin_cases k <;> norm_num)
  have hdiff : bicubicPatchDuu saddleDepth2Left 1 (1 / 2) -
      bicubicPatchDuu saddleDepth2Right 0 (1 / 2) = ![0, 0, 33 / 1024] := by
    rw [hduuL, hduuR]; ext k; fin_cases k <;> norm_num
  have hduL4 : (4 : ℝ) • bicubicPatchDu saddleDepth2Left 1 (1 / 2) = ![1, 0, -101 / 256] := by
    rw [hduL]; ext k; fin_cases k <;> norm_num
  have hduR4 : (4 : ℝ) • bicubicPatchDu saddleDepth2Right 0 (1 / 2) = ![1, 0, -101 / 256] := by
    rw [hduR]; ext k; fin_cases k <;> norm_num
  have hduuL16 : (16 : ℝ) • bicubicPatchDuu saddleDepth2Left 1 (1 / 2) = ![0, 0, 33 / 128] := by
    rw [hduuL]; ext k; fin_cases k <;> norm_num
  have hduuR16 : (16 : ℝ) • bicubicPatchDuu saddleDepth2Right 0 (1 / 2) = ![0, 0, -33 / 128] := by
    rw [hduuR]; ext k; fin_cases k <;> norm_num
  have hdiff16 : (16 : ℝ) • (bicubicPatchDuu saddleDepth2Left 1 (1 / 2) -
      bicubicPatchDuu saddleDepth2Right 0 (1 / 2)) = ![0, 0, 33 / 64] := by
    rw [hdiff]; ext k; fin_cases k <;> norm_num
  have hnotc2 : ¬ AdjacentSameDirC2 saddleDepth2Left saddleDepth2Right := by
    intro hc2
    have hduu := ((adjacentSameDirC2_iff_eval_du_duu _ _).mp hc2).2.2 (1 / 2)
    have h0 := sub_eq_zero.mpr hduu
    rw [hdiff] at h0
    have h2 := congrFun h0 2
    norm_num at h2
  exact ⟨hc1, hnotc2, heL, heR, hduL4, hduR4, hduuL16, hduuR16, hdiff16, hdiff⟩

/-- Top-level negation disproof (`article.tex:67`, `article.tex:162, 168`, `article.tex:496–498`):
two iterations of full `MDC` on `saddlePatch` fail `AdjacentSameDirC2` along `u = 1/2`. -/
theorem fullMDC_not_C2_on_saddlePatch :
    ¬ AdjacentSameDirC2 saddleDepth2Left saddleDepth2Right :=
  fullMDC_refutes_C2_on_saddlePatch.2.1

end Depth2C2Failure

/-! ### 4. All-Depth Conical Spike, Limit Grid & `G^1` Failure at `(1/2, 1/2)` -/

section ConicalSpikeAndG1Failure

/-- Depth-`d + 1` bottom-left corner subgrid around `(1/2, 1/2)` rotated so `(0, 0)` is
`(1/2, 1/2)`. -/
noncomputable def saddleCornerBL (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcIterBL (reflectGridUV (mdcSubpatchQuadrant saddlePatch 0 0)) d

/-- Depth-`d + 1` bottom-right corner subgrid around `(1/2, 1/2)` rotated so `(0, 0)` is
`(1/2, 1/2)`. -/
noncomputable def saddleCornerBR (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcIterBL (reflectGridV (mdcSubpatchQuadrant saddlePatch 1 0)) d

/-- Depth-`d + 1` top-left corner subgrid around `(1/2, 1/2)` rotated so `(0, 0)` is
`(1/2, 1/2)`. -/
noncomputable def saddleCornerTL (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcIterBL (reflectGridU (mdcSubpatchQuadrant saddlePatch 0 1)) d

/-- Depth-`d + 1` top-right corner subgrid around `(1/2, 1/2)` with `(0, 0)` at `(1/2, 1/2)`. -/
noncomputable def saddleCornerTR (d : ℕ) : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  mdcIterBL (mdcSubpatchQuadrant saddlePatch 1 1) d

theorem saddleCornerBL_def (d : ℕ) :
    saddleCornerBL d = mdcIterBL (reflectGridUV (mdcSubpatchQuadrant saddlePatch 0 0)) d := by rfl

theorem saddleCornerBR_def (d : ℕ) :
    saddleCornerBR d = mdcIterBL (reflectGridV (mdcSubpatchQuadrant saddlePatch 1 0)) d := by rfl

theorem saddleCornerTL_def (d : ℕ) :
    saddleCornerTL d = mdcIterBL (reflectGridU (mdcSubpatchQuadrant saddlePatch 0 1)) d := by rfl

theorem saddleCornerTR_def (d : ℕ) :
    saddleCornerTR d = mdcIterBL (mdcSubpatchQuadrant saddlePatch 1 1) d := by rfl

@[simp]
theorem saddleCornerBL_succ (d : ℕ) :
    saddleCornerBL (d + 1) = mdcSubpatch (saddleCornerBL d) := by
  rw [saddleCornerBL_def, mdcIterBL_succ]; rfl

@[simp]
theorem saddleCornerBR_succ (d : ℕ) :
    saddleCornerBR (d + 1) = mdcSubpatch (saddleCornerBR d) := by
  rw [saddleCornerBR_def, mdcIterBL_succ]; rfl

@[simp]
theorem saddleCornerTL_succ (d : ℕ) :
    saddleCornerTL (d + 1) = mdcSubpatch (saddleCornerTL d) := by
  rw [saddleCornerTL_def, mdcIterBL_succ]; rfl

@[simp]
theorem saddleCornerTR_succ (d : ℕ) :
    saddleCornerTR (d + 1) = mdcSubpatch (saddleCornerTR d) := by
  rw [saddleCornerTR_def, mdcIterBL_succ]; rfl

theorem saddleCorner_iter_eq (d : ℕ) :
    Nat.iterate (fun G ↦ mdcSubpatchQuadrant G 1 1) d (mdcSubpatchQuadrant saddlePatch 0 0) =
      reflectGridUV (saddleCornerBL d) ∧
    Nat.iterate (fun G ↦ mdcSubpatchQuadrant G 0 1) d (mdcSubpatchQuadrant saddlePatch 1 0) =
      reflectGridV (saddleCornerBR d) ∧
    Nat.iterate (fun G ↦ mdcSubpatchQuadrant G 1 0) d (mdcSubpatchQuadrant saddlePatch 0 1) =
      reflectGridU (saddleCornerTL d) ∧
    Nat.iterate (fun G ↦ mdcSubpatchQuadrant G 0 0) d (mdcSubpatchQuadrant saddlePatch 1 1) =
      saddleCornerTR d := by
  induction d with
  | zero => simp [saddleCornerBL_def, saddleCornerBR_def, saddleCornerTL_def, saddleCornerTR_def]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    simp only [mdcSubpatchQuadrant_tr, mdcSubpatchQuadrant_tl, mdcSubpatchQuadrant_br,
      mdcSubpatchQuadrant_bl, reflectGridUV_reflectGridUV, reflectGridV_reflectGridV,
      reflectGridU_reflectGridU, ← saddleCornerBL_succ, ← saddleCornerBR_succ,
      ← saddleCornerTL_succ, ← saddleCornerTR_succ, and_self]

private noncomputable def flipLinBL : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![-v 0, -v 1, v 2]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp

private noncomputable def flipLinBR : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0, -v 1, -v 2]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp

private noncomputable def flipLinTL : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![-v 0, v 1, -v 2]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp

private lemma saddleCorner_affine_symm_lin (d : ℕ) :
    (saddleCornerBL d = fun m n ↦ flipLinBL (saddleCornerTR d m n) + ![1, 1, 0]) ∧
    (saddleCornerBR d = fun m n ↦ flipLinBR (saddleCornerTR d m n) + ![0, 1, 0]) ∧
    (saddleCornerTL d = fun m n ↦ flipLinTL (saddleCornerTR d m n) + ![1, 0, 0]) := by
  induction d with
  | zero =>
    let fBL (G : GridInt) : GridInt := fun m n ↦ ![-G m n 0 + 2304, -G m n 1 + 2304, G m n 2]
    let fBR (G : GridInt) : GridInt := fun m n ↦ ![G m n 0, -G m n 1 + 2304, -G m n 2]
    let fTL (G : GridInt) : GridInt := fun m n ↦ ![-G m n 0 + 2304, G m n 1, -G m n 2]
    let T := mdcQuadrantScaledInt saddlePatch36Int 1 1
    have hq :
        (∀ m n : Fin 4, ∀ k : Fin 3,
          reflectUVInt (mdcQuadrantScaledInt saddlePatch36Int 0 0) m n k = fBL T m n k) ∧
        (∀ m n : Fin 4, ∀ k : Fin 3,
          reflectVInt (mdcQuadrantScaledInt saddlePatch36Int 1 0) m n k = fBR T m n k) ∧
        (∀ m n : Fin 4, ∀ k : Fin 3,
          reflectUInt (mdcQuadrantScaledInt saddlePatch36Int 0 1) m n k = fTL T m n k) := by
      refine ⟨fun m n k ↦ ?_, fun m n k ↦ ?_, fun m n k ↦ ?_⟩ <;>
        fin_cases m <;> fin_cases n <;> fin_cases k <;> decide
    simp only [saddleCornerBL_def, saddleCornerBR_def, saddleCornerTL_def, saddleCornerTR_def,
      mdcIterBL_zero, saddlePatch_eq_gridOfInt, gridOfInt_mdcQuadrant,
      gridOfInt_reflectUV, gridOfInt_reflectV, gridOfInt_reflectU]
    refine ⟨funext fun m ↦ funext fun n ↦ funext fun k ↦ ?_,
      funext fun m ↦ funext fun n ↦ funext fun k ↦ ?_,
      funext fun m ↦ funext fun n ↦ funext fun k ↦ ?_⟩
    · simp only [gridOfInt, hq.1 m n k]
      fin_cases k <;> (dsimp [fBL, flipLinBL, gridOfInt, T]; push_cast; ring)
    · simp only [gridOfInt, hq.2.1 m n k]
      fin_cases k <;> (dsimp [fBR, flipLinBR, gridOfInt, T]; push_cast; ring)
    · simp only [gridOfInt, hq.2.2 m n k]
      fin_cases k <;> (dsimp [fTL, flipLinTL, gridOfInt, T]; push_cast; ring)
  | succ d ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [saddleCornerBL_succ, saddleCornerTR_succ, ih.1, mdcSubpatch_map_affine]
    · rw [saddleCornerBR_succ, saddleCornerTR_succ, ih.2.1, mdcSubpatch_map_affine]
    · rw [saddleCornerTL_succ, saddleCornerTR_succ, ih.2.2, mdcSubpatch_map_affine]

/-- Exact affine symmetries relating the four depth-`d + 1` corner subgrids around `(1/2, 1/2)`. -/
theorem saddleCorner_affine_symm (d : ℕ) (m n : Fin 4) :
    saddleCornerBL d m n =
      ![1 - saddleCornerTR d m n 0, 1 - saddleCornerTR d m n 1, saddleCornerTR d m n 2] ∧
    saddleCornerBR d m n =
      ![saddleCornerTR d m n 0, 1 - saddleCornerTR d m n 1, -saddleCornerTR d m n 2] ∧
    saddleCornerTL d m n =
      ![1 - saddleCornerTR d m n 0, saddleCornerTR d m n 1, -saddleCornerTR d m n 2] := by
  obtain ⟨hbl, hbr, htl⟩ := saddleCorner_affine_symm_lin d
  refine ⟨?_, ?_, ?_⟩
  · rw [hbl]; ext k; fin_cases k <;> simp [flipLinBL] <;> ring
  · rw [hbr]; ext k; fin_cases k <;> simp [flipLinBR]; ring
  · rw [htl]; ext k; fin_cases k <;> simp [flipLinTL]; ring

private lemma mdcSubpatch_coord (P : Fin 4 → Fin 4 → (Fin 3 → ℝ))
    (m n : Fin 4) (k : Fin 3) :
    mdcSubpatch P m n k = mdcSubpatch (fun i j ↦ P i j k) m n := by
  simp only [mdcSubpatch_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Symmetry of the `z`-coordinate across `m ↔ n` on `saddleCornerTR d` for all `d : ℕ`. -/
theorem saddleCornerTR_z_symm (d : ℕ) (m n : Fin 4) :
    saddleCornerTR d n m 2 = saddleCornerTR d m n 2 := by
  induction d generalizing m n with
  | zero =>
    have hq : ∀ m n : Fin 4,
        mdcQuadrantScaledInt saddlePatch36Int 1 1 n m 2 =
          mdcQuadrantScaledInt saddlePatch36Int 1 1 m n 2 := by
      intro m n; fin_cases m <;> fin_cases n <;> decide
    simp only [saddleCornerTR_def, mdcIterBL_zero, saddlePatch_eq_gridOfInt,
      gridOfInt_mdcQuadrant, gridOfInt, hq m n]
  | succ d ih =>
    rw [saddleCornerTR_succ, mdcSubpatch_coord, mdcSubpatch_coord]
    have ht : transposeGrid (fun i j ↦ saddleCornerTR d i j 2) =
        fun i j ↦ saddleCornerTR d i j 2 := by
      funext i j; simp only [transposeGrid_apply, ih j i]
    have htr := congrFun (congrFun (mdcSubpatch_transpose
      (fun i j ↦ saddleCornerTR d i j 2)) m) n
    rw [ht] at htr
    simpa only [transposeGrid_apply] using htr

private lemma saddleCornerTR_ring_all_depths (d : ℕ) :
    saddleCornerTR d 0 0 = ![1 / 2, 1 / 2, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 1 0 - saddleCornerTR d 0 0) = ![1 / 3, 0, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 0 1 - saddleCornerTR d 0 0) = ![0, 1 / 3, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 1 1 - saddleCornerTR d 0 0) =
      ![1 / 3, 1 / 3, 5 / 72] := by
  induction d with
  | zero =>
    simp only [saddleCornerTR_def, mdcIterBL_zero, saddlePatch_eq_gridOfInt,
      gridOfInt_mdcQuadrant]
    rw [show (64 : ℤ) * 36 = 2304 by norm_num]
    have h00 : gridOfInt 2304 (mdcQuadrantScaledInt saddlePatch36Int 1 1) 0 0 =
        ![1 / 2, 1 / 2, 0] := by
      change vecOfInt 2304 _ = _
      exact vecOfInt_eq_vec3 1 2 1 2 0 1 (by decide) (by ext k; fin_cases k <;> norm_num)
    have h10 : gridOfInt 2304 (mdcQuadrantScaledInt saddlePatch36Int 1 1) 1 0 =
        ![2 / 3, 1 / 2, 0] := by
      change vecOfInt 2304 _ = _
      exact vecOfInt_eq_vec3 2 3 1 2 0 1 (by decide) (by ext k; fin_cases k <;> norm_num)
    have h01 : gridOfInt 2304 (mdcQuadrantScaledInt saddlePatch36Int 1 1) 0 1 =
        ![1 / 2, 2 / 3, 0] := by
      change vecOfInt 2304 _ = _
      exact vecOfInt_eq_vec3 1 2 2 3 0 1 (by decide) (by ext k; fin_cases k <;> norm_num)
    have h11 : gridOfInt 2304 (mdcQuadrantScaledInt saddlePatch36Int 1 1) 1 1 =
        ![2 / 3, 2 / 3, 5 / 144] := by
      change vecOfInt 2304 _ = _
      exact vecOfInt_eq_vec3 2 3 2 3 5 144 (by decide) (by ext k; fin_cases k <;> norm_num)
    refine ⟨h00, ?_, ?_, ?_⟩
    · rw [h10, h00]; ext k; fin_cases k <;> norm_num
    · rw [h01, h00]; ext k; fin_cases k <;> norm_num
    · rw [h11, h00]; ext k; fin_cases k <;> norm_num
  | succ d ih =>
    obtain ⟨ih00, ih10, ih01, ih11⟩ := ih
    have h00 : saddleCornerTR (d + 1) 0 0 = ![1 / 2, 1 / 2, 0] := by
      rw [saddleCornerTR_succ, mdcSubpatch_zero_zero, ih00]
    have hstep : ∀ x : Fin 3 → ℝ,
        (2 : ℝ) ^ (d + 1 + 1) •
            ((1 / 2 : ℝ) • (saddleCornerTR d 0 0 + x) - saddleCornerTR d 0 0) =
          (2 : ℝ) ^ (d + 1) • (x - saddleCornerTR d 0 0) := fun x ↦ by
      have hin : (1 / 2 : ℝ) • (saddleCornerTR d 0 0 + x) - saddleCornerTR d 0 0 =
          (1 / 2 : ℝ) • (x - saddleCornerTR d 0 0) := by module
      rw [hin, pow_succ, mul_smul, smul_smul (2 : ℝ),
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    refine ⟨h00, ?_, ?_, ?_⟩
    · rw [saddleCornerTR_succ, mdcSubpatch_one_zero, mdcSubpatch_zero_zero, hstep, ih10]
    · rw [saddleCornerTR_succ, mdcSubpatch_zero_one, mdcSubpatch_zero_zero, hstep, ih01]
    · rw [saddleCornerTR_succ, mdcSubpatch_one_one, mdcSubpatch_zero_zero, hstep, ih11]

theorem fullMDC_saddle_conical_spike_all_depths (d : ℕ) :
    saddleCornerBL d 0 0 = ![1 / 2, 1 / 2, 0] ∧
    saddleCornerBR d 0 0 = ![1 / 2, 1 / 2, 0] ∧
    saddleCornerTL d 0 0 = ![1 / 2, 1 / 2, 0] ∧
    saddleCornerTR d 0 0 = ![1 / 2, 1 / 2, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 1 0 - saddleCornerTR d 0 0) = ![1 / 3, 0, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 0 1 - saddleCornerTR d 0 0) = ![0, 1 / 3, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTR d 1 1 - saddleCornerTR d 0 0) = ![1 / 3, 1 / 3, 5 / 72] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBL d 1 0 - saddleCornerBL d 0 0) = ![-1 / 3, 0, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBL d 0 1 - saddleCornerBL d 0 0) = ![0, -1 / 3, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBL d 1 1 - saddleCornerBL d 0 0) =
      ![-1 / 3, -1 / 3, 5 / 72] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBR d 1 0 - saddleCornerBR d 0 0) = ![1 / 3, 0, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBR d 0 1 - saddleCornerBR d 0 0) = ![0, -1 / 3, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerBR d 1 1 - saddleCornerBR d 0 0) =
      ![1 / 3, -1 / 3, -5 / 72] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTL d 1 0 - saddleCornerTL d 0 0) = ![-1 / 3, 0, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTL d 0 1 - saddleCornerTL d 0 0) = ![0, 1 / 3, 0] ∧
    (2 : ℝ) ^ (d + 1) • (saddleCornerTL d 1 1 - saddleCornerTL d 0 0) =
      ![-1 / 3, 1 / 3, -5 / 72] ∧
    bicubicPatchDu (saddleCornerTR d) 0 0 = ![((2 : ℝ) ^ (d + 1))⁻¹, 0, 0] ∧
    bicubicPatchDv (saddleCornerTR d) 0 0 = ![0, ((2 : ℝ) ^ (d + 1))⁻¹, 0] := by
  obtain ⟨hbl, hbr, htl⟩ := saddleCorner_affine_symm_lin d
  obtain ⟨t00, t10, t01, t11⟩ := saddleCornerTR_ring_all_depths d
  have lin_diff : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (c x y : Fin 3 → ℝ),
      (L x + c) - (L y + c) = L (x - y) := fun L c x y ↦ by rw [add_sub_add_right_eq_sub, ← map_sub]
  have hdu0 : bicubicPatchDu (saddleCornerTR d) 0 0 = ![((2 : ℝ) ^ (d + 1))⁻¹, 0, 0] := by
    rw [bicubicPatchDu_zero]
    simp only [Fin.sum_univ_four, cubicBernstein_at_zero, ↓reduceIte, Fin.reduceEq, one_smul,
      zero_smul, add_zero]
    have hs := congrArg (((2 : ℝ) ^ (d + 1))⁻¹ • ·) t10
    have hnz : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hs
    rw [hs]; ext k; fin_cases k <;> norm_num; ring
  have hdv0 : bicubicPatchDv (saddleCornerTR d) 0 0 = ![0, ((2 : ℝ) ^ (d + 1))⁻¹, 0] := by
    rw [bicubicPatchDv_zero]
    simp only [Fin.sum_univ_four, cubicBernstein_at_zero, ↓reduceIte, Fin.reduceEq, one_smul,
      zero_smul, add_zero]
    have hs := congrArg (((2 : ℝ) ^ (d + 1))⁻¹ • ·) t01
    have hnz : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hs
    rw [hs]; ext k; fin_cases k <;> norm_num; ring
  refine ⟨?_, ?_, ?_, t00, t10, t01, t11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdu0, hdv0⟩
  · rw [hbl]; dsimp; rw [t00]; ext k; fin_cases k <;> simp [flipLinBL] <;> norm_num
  · rw [hbr]; dsimp; rw [t00]; ext k; fin_cases k <;> simp [flipLinBR]; norm_num
  · rw [htl]; dsimp; rw [t00]; ext k; fin_cases k <;> simp [flipLinTL]; norm_num
  · rw [hbl]; dsimp; rw [lin_diff, ← map_smul, t10]
    ext k; fin_cases k <;> simp [flipLinBL]; norm_num
  · rw [hbl]; dsimp; rw [lin_diff, ← map_smul, t01]
    ext k; fin_cases k <;> simp [flipLinBL]; norm_num
  · rw [hbl]; dsimp; rw [lin_diff, ← map_smul, t11]
    ext k; fin_cases k <;> simp [flipLinBL] <;> norm_num
  · rw [hbr]; dsimp; rw [lin_diff, ← map_smul, t10]
    ext k; fin_cases k <;> simp [flipLinBR]
  · rw [hbr]; dsimp; rw [lin_diff, ← map_smul, t01]
    ext k; fin_cases k <;> simp [flipLinBR]; norm_num
  · rw [hbr]; dsimp; rw [lin_diff, ← map_smul, t11]
    ext k; fin_cases k <;> simp [flipLinBR] <;> norm_num
  · rw [htl]; dsimp; rw [lin_diff, ← map_smul, t10]
    ext k; fin_cases k <;> simp [flipLinTL]; norm_num
  · rw [htl]; dsimp; rw [lin_diff, ← map_smul, t01]
    ext k; fin_cases k <;> simp [flipLinTL]
  · rw [htl]; dsimp; rw [lin_diff, ← map_smul, t11]
    ext k; fin_cases k <;> simp [flipLinTL] <;> norm_num

/-- Exact self-similar `λ = 1/2` limit grid for the top-right corner sector around `(1/2, 1/2)`
(`mdcSubpatch saddleLimitGrid = (1 / 2 : ℝ) • saddleLimitGrid`). -/
noncomputable def saddleLimitGrid : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j ↦
    let z : ℝ :=
      match i.val, j.val with
      | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 5 / 72
      | 2, 2 => 5 / 56
      | 2, 3 | 3, 2 => 17 / 168
      | 3, 3 => 461 / 3780
      | _, _ => 0
    ![(i : ℝ) / 3, (j : ℝ) / 3, z]

/-- Self-similar `λ = 1/2` limit grid for the bottom-left corner sector. -/
noncomputable def saddleLimitBL : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j ↦ flipLinBL (saddleLimitGrid i j)

/-- Self-similar `λ = 1/2` limit grid for the bottom-right corner sector. -/
noncomputable def saddleLimitBR : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j ↦ flipLinBR (saddleLimitGrid i j)

/-- Self-similar `λ = 1/2` limit grid for the top-left corner sector. -/
noncomputable def saddleLimitTL : Fin 4 → Fin 4 → (Fin 3 → ℝ) :=
  fun i j ↦ flipLinTL (saddleLimitGrid i j)

theorem saddleLimitGrid_def :
    saddleLimitGrid = fun (i j : Fin 4) ↦
      let z : ℝ :=
        match i.val, j.val with
        | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 5 / 72
        | 2, 2 => 5 / 56
        | 2, 3 | 3, 2 => 17 / 168
        | 3, 3 => 461 / 3780
        | _, _ => 0
      ![(i : ℝ) / 3, (j : ℝ) / 3, z] := by rfl

@[simp]
theorem saddleLimitGrid_apply (i j : Fin 4) :
    saddleLimitGrid i j =
      let z : ℝ :=
        match i.val, j.val with
        | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 5 / 72
        | 2, 2 => 5 / 56
        | 2, 3 | 3, 2 => 17 / 168
        | 3, 3 => 461 / 3780
        | _, _ => 0
      ![(i : ℝ) / 3, (j : ℝ) / 3, z] := by rfl

@[simp]
theorem saddleLimitBL_apply (i j : Fin 4) :
    saddleLimitBL i j =
      ![-(saddleLimitGrid i j 0), -(saddleLimitGrid i j 1), saddleLimitGrid i j 2] := by
  simp only [saddleLimitBL, flipLinBL]; rfl

@[simp]
theorem saddleLimitBR_apply (i j : Fin 4) :
    saddleLimitBR i j =
      ![saddleLimitGrid i j 0, -(saddleLimitGrid i j 1), -(saddleLimitGrid i j 2)] := by
  simp only [saddleLimitBR, flipLinBR]; rfl

@[simp]
theorem saddleLimitTL_apply (i j : Fin 4) :
    saddleLimitTL i j =
      ![-(saddleLimitGrid i j 0), saddleLimitGrid i j 1, -(saddleLimitGrid i j 2)] := by
  simp only [saddleLimitTL, flipLinTL]; rfl

private def saddleLimit7560Int : GridInt :=
  fun i j ↦
    let z : ℤ :=
      match i.val, j.val with
      | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => 525
      | 2, 2 => 675
      | 2, 3 | 3, 2 => 765
      | 3, 3 => 922
      | _, _ => 0
    ![(2520 : ℤ) * i.val, (2520 : ℤ) * j.val, z]

private lemma saddleLimitGrid_eq_gridOfInt :
    saddleLimitGrid = gridOfInt 7560 saddleLimit7560Int := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (simp only [saddleLimitGrid_apply, gridOfInt, saddleLimit7560Int]; norm_num)

theorem saddleLimitGrid_selfSimilar :
    mdcSubpatch saddleLimitGrid = fun m n ↦ (1 / 2 : ℝ) • saddleLimitGrid m n := by
  have hq : ∀ m n : Fin 4, ∀ k : Fin 3,
      mdcSubpatchScaledInt saddleLimit7560Int m n k = 32 * saddleLimit7560Int m n k := by
    intro m n k; fin_cases m <;> fin_cases n <;> fin_cases k <;> decide
  rw [saddleLimitGrid_eq_gridOfInt, gridOfInt_mdcSubpatch]
  funext m n k
  simp only [gridOfInt, Pi.smul_apply, smul_eq_mul, hq m n k]
  push_cast; ring

theorem saddleLimitQuadrants_selfSimilar :
    mdcSubpatch saddleLimitBL = (fun m n ↦ (1 / 2 : ℝ) • saddleLimitBL m n) ∧
    mdcSubpatch saddleLimitBR = (fun m n ↦ (1 / 2 : ℝ) • saddleLimitBR m n) ∧
    mdcSubpatch saddleLimitTL = (fun m n ↦ (1 / 2 : ℝ) • saddleLimitTL m n) := by
  have hlin : ∀ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      mdcSubpatch (fun i j ↦ L (saddleLimitGrid i j)) =
        fun m n ↦ (1 / 2 : ℝ) • L (saddleLimitGrid m n) := fun L ↦ by
    rw [mdcSubpatch_map_linear, saddleLimitGrid_selfSimilar]
    funext m n; exact map_smul L (1 / 2 : ℝ) (saddleLimitGrid m n)
  exact ⟨hlin flipLinBL, hlin flipLinBR, hlin flipLinTL⟩

private lemma mdcSubpatch_weighted_contraction {R : Fin 4 → Fin 4 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hz : R 0 0 = 0 ∧ R 1 0 = 0 ∧ R 0 1 = 0 ∧ R 1 1 = 0)
    (hb : ∀ i j : Fin 4, |R i j| ≤ M * (3 : ℝ) ^ (i.val + j.val)) :
    ∀ m n : Fin 4, |mdcSubpatch R m n| ≤ (M / 4) * (3 : ℝ) ^ (m.val + n.val) := by
  intro m n
  have hwz : ∀ i j : Fin 4,
      ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j =
        if i.val ≤ 1 ∧ j.val ≤ 1 then 0 else
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j := by
    intro i j
    split_ifs with h
    · have hij : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := by constructor <;> omega
      rcases hij with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    · rfl
  have hsumInt :
      ∑ i : Fin 4, ∑ j : Fin 4,
          mdcWtInt m n i j *
            (if i.val ≤ 1 ∧ j.val ≤ 1 then (0 : ℤ) else (3 : ℤ) ^ (i.val + j.val)) ≤
        dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val) / 4 := by
    fin_cases m <;> fin_cases n <;> decide
  have hsum4 : 4 * (∑ i : Fin 4, ∑ j : Fin 4,
      mdcWtInt m n i j *
        (if i.val ≤ 1 ∧ j.val ≤ 1 then (0 : ℤ) else (3 : ℤ) ^ (i.val + j.val))) ≤
      dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val) := by
    linarith [Int.mul_ediv_self_le (x := dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val))
      (k := 4) (by decide)]
  have hsumR : ∑ i : Fin 4, ∑ j : Fin 4,
      ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) *
        (if i.val ≤ 1 ∧ j.val ≤ 1 then 0 else (3 : ℝ) ^ (i.val + j.val)) ≤
      (1 / 4 : ℝ) * (3 : ℝ) ^ (m.val + n.val) := by
    have hdpos : (0 : ℝ) < (dcDenomInt m n : ℝ) := by
      simp only [dcDenomInt, Int.cast_pow, Int.cast_ofNat]; positivity
    have hcast : 4 * ∑ i : Fin 4, ∑ j : Fin 4, (mdcWtInt m n i j : ℝ) *
        (if i.val ≤ 1 ∧ j.val ≤ 1 then 0 else (3 : ℝ) ^ (i.val + j.val)) ≤
        (dcDenomInt m n : ℝ) * (3 : ℝ) ^ (m.val + n.val) := by
      have h : ((4 * ∑ i : Fin 4, ∑ j : Fin 4, mdcWtInt m n i j *
          (if i.val ≤ 1 ∧ j.val ≤ 1 then (0 : ℤ) else (3 : ℤ) ^ (i.val + j.val)) : ℤ) : ℝ) ≤
          ((dcDenomInt m n * (3 : ℤ) ^ (m.val + n.val) : ℤ) : ℝ) := by exact_mod_cast hsum4
      simpa only [Int.cast_mul, Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero,
        Int.cast_pow, Int.cast_ofNat] using h
    simp only [← mdcWtInt_eq, ← dcDenomInt_eq, div_eq_mul_inv, mul_assoc,
      mul_left_comm _ ((dcDenomInt m n : ℝ)⁻¹), ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hdpos]
    linarith
  rw [mdcSubpatch_apply]
  calc
    |∑ i : Fin 4, ∑ j : Fin 4,
        ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • R i j|
      ≤ ∑ i : Fin 4, |∑ j : Fin 4,
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          |((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) * R i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) *
            (if i.val ≤ 1 ∧ j.val ≤ 1 then 0 else M * (3 : ℝ) ^ (i.val + j.val)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [hwz i j]
        split_ifs with h
        · simp
        · have hw : 0 ≤ (mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ) := by
            have h1 : (0 : ℝ) ≤ (mdcWeightTable m n i j : ℝ) := by
              exact_mod_cast mdcWeightTable_nonneg m n i j
            have h2 : (0 : ℝ) ≤ (dcWeightDenom m n : ℝ) := by
              simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]; positivity
            exact div_nonneg h1 h2
          rw [abs_mul, abs_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (hb i j) hw
    _ = M * ∑ i : Fin 4, ∑ j : Fin 4,
          ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) *
            (if i.val ≤ 1 ∧ j.val ≤ 1 then 0 else (3 : ℝ) ^ (i.val + j.val)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ ≤ M * ((1 / 4 : ℝ) * (3 : ℝ) ^ (m.val + n.val)) :=
        mul_le_mul_of_nonneg_left hsumR hM
    _ = (M / 4) * (3 : ℝ) ^ (m.val + n.val) := by ring

private noncomputable def resTR (d : ℕ) (m n : Fin 4) (k : Fin 3) : ℝ :=
  ((2 : ℝ) ^ (d + 1) • (saddleCornerTR d m n - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) -
    saddleLimitGrid m n) k

private lemma resTR_succ (d : ℕ) (k : Fin 3) :
    (fun m n ↦ resTR (d + 1) m n k) =
      fun m n ↦ 2 * mdcSubpatch (fun i j ↦ resTR d i j k) m n := by
  funext m n
  have h1 : mdcSubpatch (fun i j ↦ (saddleCornerTR d i j -
        (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) k) m n =
      (saddleCornerTR (d + 1) m n - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) k := by
    rw [← mdcSubpatch_coord]
    have ha := mdcSubpatch_add (saddleCornerTR d) (fun _ _ ↦ -(![1 / 2, 1 / 2, 0] : Fin 3 → ℝ))
    rw [mdcSubpatch_const] at ha
    have ha' := congrFun (congrFun ha m) n
    simp only [← sub_eq_add_neg, ← saddleCornerTR_succ] at ha'
    exact congrFun ha' k
  have h2 : mdcSubpatch (fun i j ↦ saddleLimitGrid i j k) m n =
      (1 / 2 : ℝ) * saddleLimitGrid m n k := by
    rw [← mdcSubpatch_coord, saddleLimitGrid_selfSimilar]; rfl
  have hlin : (fun i j ↦ resTR d i j k) = fun i j ↦
      (2 : ℝ) ^ (d + 1) • ((saddleCornerTR d i j - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) k) +
        (-1 : ℝ) • saddleLimitGrid i j k := by
    funext i j; simp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin, mdcSubpatch_add, mdcSubpatch_smul, mdcSubpatch_smul]
  dsimp only
  rw [h1, h2]
  simp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  ring

private def resTR0ScaledInt (m n : Fin 4) (k : Fin 3) : ℤ :=
  945 * mdcQuadrantScaledInt saddlePatch36Int 1 1 m n k -
    (![1088640, 1088640, 0] : Fin 3 → ℤ) k - 144 * saddleLimit7560Int m n k

private lemma resTR_zero_eq (m n : Fin 4) (k : Fin 3) :
    resTR 0 m n k = (resTR0ScaledInt m n k : ℝ) / 1088640 := by
  simp only [resTR, saddleCornerTR_def, mdcIterBL_zero, saddlePatch_eq_gridOfInt,
    gridOfInt_mdcQuadrant, saddleLimitGrid_eq_gridOfInt, gridOfInt,
    resTR0ScaledInt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> · norm_num; ring

theorem saddleCornerTR_sub_limit_bound (d : ℕ) (m n : Fin 4) (k : Fin 3) :
    |((2 : ℝ) ^ (d + 1) • (saddleCornerTR d m n - (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)) -
        saddleLimitGrid m n) k| ≤
      (5 / 1944 : ℝ) * (1 / 2 : ℝ) ^ d * (3 : ℝ) ^ (m.val + n.val) := by
  change |resTR d m n k| ≤ _
  induction d generalizing m n with
  | zero =>
    have hq : |resTR0ScaledInt m n k| ≤ 2800 * (3 : ℤ) ^ (m.val + n.val) := by
      fin_cases m <;> fin_cases n <;> fin_cases k <;> decide
    have hqr : |(resTR0ScaledInt m n k : ℝ)| ≤ (2800 : ℝ) * (3 : ℝ) ^ (m.val + n.val) := by
      exact_mod_cast hq
    rw [resTR_zero_eq, pow_zero, mul_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1088640)]
    linarith
  | succ d ih =>
    have hz : resTR d 0 0 k = 0 ∧ resTR d 1 0 k = 0 ∧ resTR d 0 1 k = 0 ∧ resTR d 1 1 k = 0 := by
      obtain ⟨t00, t10, t01, t11⟩ := saddleCornerTR_ring_all_depths d
      have h00 : resTR d 0 0 k = 0 := by
        simp only [resTR, t00, sub_self, smul_zero, zero_sub, Pi.neg_apply, neg_eq_zero]
        fin_cases k <;> simp [saddleLimitGrid_apply]
      refine ⟨h00, ?_, ?_, ?_⟩
      · simp only [resTR, t00] at *; rw [t10]; fin_cases k <;> simp [saddleLimitGrid_apply]
      · simp only [resTR, t00] at *; rw [t01]; fin_cases k <;> simp [saddleLimitGrid_apply]
      · simp only [resTR, t00] at *; rw [t11]; fin_cases k <;> simp [saddleLimitGrid_apply]
    have hb := mdcSubpatch_weighted_contraction (M := (5 / 1944 : ℝ) * (1 / 2 : ℝ) ^ d)
      (by positivity) hz ih m n
    have hsucc := congrFun (congrFun (resTR_succ d k) m) n
    rw [hsucc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |mdcSubpatch (fun i j ↦ resTR d i j k) m n|
        ≤ 2 * (((5 / 1944 : ℝ) * (1 / 2 : ℝ) ^ d / 4) * (3 : ℝ) ^ (m.val + n.val)) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (5 / 1944 : ℝ) * (1 / 2 : ℝ) ^ (d + 1) * (3 : ℝ) ^ (m.val + n.val) := by
          rw [pow_succ]; ring

private lemma resTR_xy_zero (d : ℕ) (m n : Fin 4) :
    resTR d m n 0 = 0 ∧ resTR d m n 1 = 0 := by
  induction d generalizing m n with
  | zero =>
    have hq : resTR0ScaledInt m n 0 = 0 ∧ resTR0ScaledInt m n 1 = 0 := by
      fin_cases m <;> fin_cases n <;> decide
    rw [resTR_zero_eq, resTR_zero_eq, hq.1, hq.2]
    norm_num
  | succ d ih =>
    have h0 : (fun i j ↦ resTR d i j 0) = 0 := funext fun i ↦ funext fun j ↦ (ih i j).1
    have h1 : (fun i j ↦ resTR d i j 1) = 0 := funext fun i ↦ funext fun j ↦ (ih i j).2
    have hr0 := congrFun (congrFun (resTR_succ d 0) m) n
    have hr1 := congrFun (congrFun (resTR_succ d 1) m) n
    rw [hr0, hr1, h0, h1]
    simp only [Pi.zero_def, mdcSubpatch_const, mul_zero, and_self]

private lemma row_diff_le_of_weights {w0 w1 w2 w3 w0' w1' w2' w3' a b c d : ℝ}
    (hs : w0 + w1 + w2 + w3 = w0' + w1' + w2' + w3')
    (h1 : w1 + w2 + w3 ≤ w1' + w2' + w3') (h2 : w2 + w3 ≤ w2' + w3') (h3 : w3 ≤ w3')
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    w0 * a + w1 * b + w2 * c + w3 * d ≤ w0' * a + w1' * b + w2' * c + w3' * d := by
  have hid : (w0' * a + w1' * b + w2' * c + w3' * d) - (w0 * a + w1 * b + w2 * c + w3 * d) =
      (w1' + w2' + w3' - (w1 + w2 + w3)) * (b - a) +
      (w2' + w3' - (w2 + w3)) * (c - b) + (w3' - w3) * (d - c) := by
    rw [show w0' = w0 + w1 + w2 + w3 - (w1' + w2' + w3') by linarith]; ring
  have hnonneg : 0 ≤ (w1' + w2' + w3' - (w1 + w2 + w3)) * (b - a) +
      (w2' + w3' - (w2 + w3)) * (c - b) + (w3' - w3) * (d - c) :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab))
      (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hbc)))
      (mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hcd))
  linarith

private def mdcWtScaledInt (r n c j : Fin 4) : ℤ :=
  mdcWtInt r n c j * (2 ^ (6 - r.val - n.val) : ℤ)

private lemma mdcSubpatch_preserves_row_mono {G : Fin 4 → Fin 4 → ℝ}
    (hmono : ∀ m : Fin 3, ∀ n : Fin 4, G m.castSucc n ≤ G m.succ n) :
    ∀ m : Fin 3, ∀ n : Fin 4, mdcSubpatch G m.castSucc n ≤ mdcSubpatch G m.succ n := by
  intro m n
  have hwt : ∀ j : Fin 4,
      mdcWtScaledInt m.castSucc n 0 j + mdcWtScaledInt m.castSucc n 1 j +
        mdcWtScaledInt m.castSucc n 2 j + mdcWtScaledInt m.castSucc n 3 j =
        mdcWtScaledInt m.succ n 0 j + mdcWtScaledInt m.succ n 1 j +
          mdcWtScaledInt m.succ n 2 j + mdcWtScaledInt m.succ n 3 j ∧
      mdcWtScaledInt m.castSucc n 1 j + mdcWtScaledInt m.castSucc n 2 j +
        mdcWtScaledInt m.castSucc n 3 j ≤
        mdcWtScaledInt m.succ n 1 j + mdcWtScaledInt m.succ n 2 j +
          mdcWtScaledInt m.succ n 3 j ∧
      mdcWtScaledInt m.castSucc n 2 j + mdcWtScaledInt m.castSucc n 3 j ≤
        mdcWtScaledInt m.succ n 2 j + mdcWtScaledInt m.succ n 3 j ∧
      mdcWtScaledInt m.castSucc n 3 j ≤ mdcWtScaledInt m.succ n 3 j := by
    intro j; fin_cases m <;> fin_cases n <;> fin_cases j <;> decide
  have hpow : ∀ r : Fin 4, dcDenomInt r n * (2 ^ (6 - r.val - n.val) : ℤ) = 64 := by
    intro r; fin_cases r <;> fin_cases n <;> decide
  have hwtEq : ∀ r c j : Fin 4,
      (mdcWeightTable r n c j : ℝ) / (dcWeightDenom r n : ℝ) =
        (64 : ℝ)⁻¹ * (mdcWtScaledInt r n c j : ℝ) := by
    intro r c j
    rw [← mdcWtInt_eq, ← dcDenomInt_eq]
    have hd : (dcDenomInt r n : ℝ) ≠ 0 := by
      simp only [dcDenomInt, Int.cast_pow, Int.cast_ofNat]; positivity
    have hp : (dcDenomInt r n : ℝ) * (2 ^ (6 - r.val - n.val) : ℝ) = 64 := by
      exact_mod_cast hpow r
    simp only [mdcWtScaledInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [inv_mul_eq_div, div_eq_div_iff hd (by norm_num : (64 : ℝ) ≠ 0), ← hp]; ring
  simp only [mdcSubpatch_apply, smul_eq_mul, hwtEq, mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcast := hwt j
  have hm0 : G 0 j ≤ G 1 j := hmono 0 j
  have hm1 : G 1 j ≤ G 2 j := hmono 1 j
  have hm2 : G 2 j ≤ G 3 j := hmono 2 j
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  exact row_diff_le_of_weights
    (by exact_mod_cast hcast.1) (by exact_mod_cast hcast.2.1)
    (by exact_mod_cast hcast.2.2.1) (by exact_mod_cast hcast.2.2.2)
    hm0 hm1 hm2

private lemma resTR_z_row_mono (d : ℕ) :
    ∀ m : Fin 3, ∀ n : Fin 4, resTR d m.castSucc n 2 ≤ resTR d m.succ n 2 := by
  induction d with
  | zero =>
    have hq : ∀ m : Fin 3, ∀ n : Fin 4,
        resTR0ScaledInt m.castSucc n 2 ≤ resTR0ScaledInt m.succ n 2 := by
      intro m n; fin_cases m <;> fin_cases n <;> decide
    intro m n
    rw [resTR_zero_eq, resTR_zero_eq]
    have hle : (resTR0ScaledInt m.castSucc n 2 : ℝ) ≤ resTR0ScaledInt m.succ n 2 := by
      exact_mod_cast hq m n
    linarith
  | succ d ih =>
    intro m n
    have hr1 := congrFun (congrFun (resTR_succ d 2) m.castSucc) n
    have hr2 := congrFun (congrFun (resTR_succ d 2) m.succ) n
    rw [hr1, hr2]
    exact mul_le_mul_of_nonneg_left (mdcSubpatch_preserves_row_mono ih m n) (by norm_num)

/-- Uniform lower bound `157 / 2520` on the outer diagonal `u`-slope of `saddleCornerTR d`. -/
theorem saddleCornerTR_outer_slope_ge (d : ℕ) :
    (157 / 2520 : ℝ) ≤ 3 * ((2 : ℝ) ^ (d + 1) *
      (saddleCornerTR d 3 3 2 - saddleCornerTR d 2 3 2)) := by
  have hm : resTR d 2 3 2 ≤ resTR d 3 3 2 := resTR_z_row_mono d 2 3
  have h33 : (2 : ℝ) ^ (d + 1) * saddleCornerTR d 3 3 2 =
      (461 / 3780 : ℝ) + resTR d 3 3 2 := by
    have h : resTR d 3 3 2 =
        (2 : ℝ) ^ (d + 1) * saddleCornerTR d 3 3 2 - (461 / 3780 : ℝ) := by
      dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [saddleLimitGrid_apply]; norm_num
    linarith
  have h23 : (2 : ℝ) ^ (d + 1) * saddleCornerTR d 2 3 2 =
      (17 / 168 : ℝ) + resTR d 2 3 2 := by
    have h : resTR d 2 3 2 =
        (2 : ℝ) ^ (d + 1) * saddleCornerTR d 2 3 2 - (17 / 168 : ℝ) := by
      dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [saddleLimitGrid_apply]; norm_num
    linarith
  have hsub : (2 : ℝ) ^ (d + 1) * (saddleCornerTR d 3 3 2 - saddleCornerTR d 2 3 2) =
      (461 / 3780 - 17 / 168 : ℝ) + (resTR d 3 3 2 - resTR d 2 3 2) := by
    linarith
  rw [hsub]
  linarith

/-- Rate-`(1/2)^d` convergence of the outer diagonal `u`-slope of `saddleCornerTR d` to
`157 / 2520`. -/
theorem saddleCornerTR_outer_slope_bound (d : ℕ) :
    |3 * ((2 : ℝ) ^ (d + 1) * (saddleCornerTR d 3 3 2 - saddleCornerTR d 2 3 2)) -
        157 / 2520| ≤
      (15 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
  have hb33 : |resTR d 3 3 2| ≤ (15 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := by
    have h := saddleCornerTR_sub_limit_bound d 3 3 2
    change |resTR d 3 3 2| ≤ _ at h
    norm_num at h
    linarith
  have hb23 : |resTR d 2 3 2| ≤ (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := by
    have h := saddleCornerTR_sub_limit_bound d 2 3 2
    change |resTR d 2 3 2| ≤ _ at h
    norm_num at h
    linarith
  have h33 : (2 : ℝ) ^ (d + 1) * saddleCornerTR d 3 3 2 =
      (461 / 3780 : ℝ) + resTR d 3 3 2 := by
    have h : resTR d 3 3 2 =
        (2 : ℝ) ^ (d + 1) * saddleCornerTR d 3 3 2 - (461 / 3780 : ℝ) := by
      dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [saddleLimitGrid_apply]; norm_num
    linarith
  have h23 : (2 : ℝ) ^ (d + 1) * saddleCornerTR d 2 3 2 =
      (17 / 168 : ℝ) + resTR d 2 3 2 := by
    have h : resTR d 2 3 2 =
        (2 : ℝ) ^ (d + 1) * saddleCornerTR d 2 3 2 - (17 / 168 : ℝ) := by
      dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [saddleLimitGrid_apply]; norm_num
    linarith
  have hdiff : 3 * ((2 : ℝ) ^ (d + 1) * (saddleCornerTR d 3 3 2 - saddleCornerTR d 2 3 2)) -
      157 / 2520 = 3 * (resTR d 3 3 2 - resTR d 2 3 2) := by
    linarith
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |resTR d 3 3 2 - resTR d 2 3 2| ≤ |resTR d 3 3 2| + |resTR d 2 3 2| :=
    abs_sub _ _
  linarith

private lemma resTR_zero_row_z (d : ℕ) (n : Fin 4) : resTR d 0 n 2 = 0 := by
  induction d generalizing n with
  | zero =>
    have hq : resTR0ScaledInt 0 n 2 = 0 := by fin_cases n <;> decide
    rw [resTR_zero_eq, hq]; norm_num
  | succ d ih =>
    have hr := congrFun (congrFun (resTR_succ d 2) 0) n
    have hw : ∀ i j : Fin 4, i ≠ 0 → mdcWeightTable 0 n i j = 0 := by
      intro i j hi
      rw [← mdcWtInt_eq]
      fin_cases n <;> fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hi | decide
    rw [hr, mdcSubpatch_apply, Fin.sum_univ_four]
    have hz0 : ∑ j : Fin 4,
        ((mdcWeightTable 0 n 0 j : ℝ) / (dcWeightDenom 0 n : ℝ)) • resTR d 0 j 2 = 0 := by
      simp [ih]
    have hz1 : ∑ j : Fin 4,
        ((mdcWeightTable 0 n 1 j : ℝ) / (dcWeightDenom 0 n : ℝ)) • resTR d 1 j 2 = 0 := by
      simp [hw 1 _ (by decide)]
    have hz2 : ∑ j : Fin 4,
        ((mdcWeightTable 0 n 2 j : ℝ) / (dcWeightDenom 0 n : ℝ)) • resTR d 2 j 2 = 0 := by
      simp [hw 2 _ (by decide)]
    have hz3 : ∑ j : Fin 4,
        ((mdcWeightTable 0 n 3 j : ℝ) / (dcWeightDenom 0 n : ℝ)) • resTR d 3 j 2 = 0 := by
      simp [hw 3 _ (by decide)]
    rw [hz0, hz1, hz2, hz3]; norm_num

/-- Exact `(x, y)` coordinates of `saddleCornerTR d m n` at all depths `d : ℕ`. -/
theorem saddleCornerTR_xy (d : ℕ) (m n : Fin 4) :
    saddleCornerTR d m n 0 = 1 / 2 + ((2 : ℝ) ^ (d + 1))⁻¹ * ((m.val : ℝ) / 3) ∧
    saddleCornerTR d m n 1 = 1 / 2 + ((2 : ℝ) ^ (d + 1))⁻¹ * ((n.val : ℝ) / 3) := by
  let s : ℝ := (2 : ℝ) ^ (d + 1)
  obtain ⟨hx0, hy0⟩ := resTR_xy_zero d m n
  dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx0 hy0
  rw [saddleLimitGrid_apply] at hx0 hy0
  change s * (saddleCornerTR d m n 0 - 1 / 2) - (m.val : ℝ) / 3 = 0 at hx0
  change s * (saddleCornerTR d m n 1 - 1 / 2) - (n.val : ℝ) / 3 = 0 at hy0
  have hsne : s ≠ 0 := by positivity
  have hx : s⁻¹ * (s * (saddleCornerTR d m n 0 - 1 / 2)) = s⁻¹ * ((m.val : ℝ) / 3) :=
    congrArg (s⁻¹ * ·) (sub_eq_zero.mp hx0)
  have hy : s⁻¹ * (s * (saddleCornerTR d m n 1 - 1 / 2)) = s⁻¹ * ((n.val : ℝ) / 3) :=
    congrArg (s⁻¹ * ·) (sub_eq_zero.mp hy0)
  rw [← mul_assoc, inv_mul_cancel₀ hsne, one_mul] at hx hy
  exact ⟨by linarith, by linarith⟩

/-- Vanishing of the `z`-coordinate on the axes `m = 0` and `n = 0` of `saddleCornerTR d`. -/
theorem saddleCornerTR_z_boundary (d : ℕ) (n : Fin 4) :
    saddleCornerTR d 0 n 2 = 0 ∧ saddleCornerTR d n 0 2 = 0 := by
  have h0 : resTR d 0 n 2 = 0 := resTR_zero_row_z d n
  dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [saddleLimitGrid_apply] at h0
  have hz_row : saddleCornerTR d 0 n 2 = 0 := by
    fin_cases n <;> (norm_num at h0; exact h0)
  have hz_col : saddleCornerTR d n 0 2 = 0 := by
    rw [saddleCornerTR_z_symm d 0 n, hz_row]
  exact ⟨hz_row, hz_col⟩

/-- Uniform lower bound `461 / 3780` on the `2^(d + 1)`-scaled outer corner `z`-height of
`saddleCornerTR d`. -/
theorem saddleCornerTR_eval_11_z_ge (d : ℕ) :
    (461 / 3780 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * bicubicPatchEval (saddleCornerTR d) 1 1 2 := by
  rw [bicubicPatchEval_one_one]
  have h0 : resTR d 0 3 2 = 0 := resTR_zero_row_z d 3
  have h01 : resTR d 0 3 2 ≤ resTR d 1 3 2 := resTR_z_row_mono d 0 3
  have h12 : resTR d 1 3 2 ≤ resTR d 2 3 2 := resTR_z_row_mono d 1 3
  have h23 : resTR d 2 3 2 ≤ resTR d 3 3 2 := resTR_z_row_mono d 2 3
  have hres : resTR d 3 3 2 =
      (2 : ℝ) ^ (d + 1) * saddleCornerTR d 3 3 2 - (461 / 3780 : ℝ) := by
    dsimp only [resTR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [saddleLimitGrid_apply]; norm_num
  linarith

end ConicalSpikeAndG1Failure

end Papers.arxiv_2402_04319
