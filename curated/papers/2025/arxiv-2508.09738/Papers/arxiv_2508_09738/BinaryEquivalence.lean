/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2508_09738.SegmentationModel

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.Compact

/-!
# Small-Penalty Binary Equivalence for Multiclass Graph Segmentation

Exact equivalence between the continuous penalty-based multiclass graph segmentation problem on
the product simplex `feasibleSet V κ` and the discrete pure-phase partitioning problem on
`binaryFeasibleSet V κ` in the small-penalty regime under standard Lean axioms: existence of
global minimizers, first-order variational optimality on `feasibleSet V κ`, binary extreme-point
and strict/isolated local minimizer characterization (`Optimization.IsStrictLocalMinOn` and
`Optimization.IsIsolatedLocalMinOn`) when `0 < ε ≤ εBar` and `εBar * λ_{\max}(L_s + D_ω) < 2`,
and coincidence of global minimizer sets and optimal objective values in both product and division
threshold forms.

## Main declarations

* **Existence & first-order optimality**:
  `Papers.arxiv_2508_09738.exists_isMinOn_penalizedEnergy`,
  `Papers.arxiv_2508_09738.exists_isMinOn_binaryEnergy`,
  `Papers.arxiv_2508_09738.inner_gradient_nonneg_of_isLocalMinOn_penalizedEnergy`.
* **Small-penalty binary & strict local minimizer characterization**:
  `Papers.arxiv_2508_09738.mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy`,
  `Papers.arxiv_2508_09738.inner_gradient_pos_of_isLocalMinOn_penalizedEnergy`,
  `Papers.arxiv_2508_09738.isStrictLocalMinOn_of_isLocalMinOn_penalizedEnergy`,
  `Papers.arxiv_2508_09738.isIsolatedLocalMinOn_of_isLocalMinOn_penalizedEnergy`,
  `Papers.arxiv_2508_09738.mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn`,
  `Papers.arxiv_2508_09738.mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn`.
* **Global minimizer & optimal-value equivalence (product and division forms)**:
  `Papers.arxiv_2508_09738.isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy`,
  `Papers.arxiv_2508_09738.setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy`,
  `Papers.arxiv_2508_09738.sInf_penalizedEnergy_eq_sInf_binaryEnergy`,
  `Papers.arxiv_2508_09738.mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn_div`,
  `Papers.arxiv_2508_09738.mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn_div`,
  `Papers.arxiv_2508_09738.isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy_div`,
  `Papers.arxiv_2508_09738.setOf_isMinOn_penalizedEnergy_eq_div`,
  `Papers.arxiv_2508_09738.sInf_penalizedEnergy_eq_sInf_binaryEnergy_div`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`), `\label{sec:model}`
  (`\label{binary_form}`, lines 265–282) and Appendix C (lines 929–949):
  `exists_isMinOn_penalizedEnergy`, `exists_isMinOn_binaryEnergy`,
  `inner_gradient_nonneg_of_isLocalMinOn_penalizedEnergy`,
  `mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy`,
  `inner_gradient_pos_of_isLocalMinOn_penalizedEnergy`,
  `isStrictLocalMinOn_of_isLocalMinOn_penalizedEnergy`,
  `isIsolatedLocalMinOn_of_isLocalMinOn_penalizedEnergy`,
  `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn`,
  `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn_div`,
  `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn`,
  `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn_div`,
  `isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy`,
  `isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy_div`,
  `setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy`,
  `setOf_isMinOn_penalizedEnergy_eq_div`,
  `sInf_penalizedEnergy_eq_sInf_binaryEnergy`,
  `sInf_penalizedEnergy_eq_sInf_binaryEnergy_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Filter Matrix Optimization PaperLib
open scoped Gradient InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Auxiliary Quadratic, Perturbation, and Simplex-Vertex Estimates -/

private lemma frobenius_real_inner_smul_right' {V κ : Type*} [Fintype V] [Fintype κ]
    (r : ℝ) (X Y : Matrix V κ ℝ) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm (r • Y) X, real_inner_comm Y X]
  simpa using Matrix.frobenius_inner_smul_left r Y X
private lemma hessianQuadForm_smul_eq {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (t : ℝ) (D : Matrix V κ ℝ) :
    hessianQuadForm W ε ω (t • D) = t ^ 2 * hessianQuadForm W ε ω D := by
  rw [hessianQuadForm_def, hessianQuadForm_def, Matrix.mul_smul,
    frobenius_real_inner_smul_right', real_inner_comm, frobenius_real_inner_smul_right',
    real_inner_comm]; ring
private lemma abs_half_hessianQuadForm_le {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (W : Matrix V V ℝ) (ε : ℝ) (ω : V → ℝ) (D : Matrix V κ ℝ) :
    |(1 / 2) * hessianQuadForm W ε ω D| ≤
      ((1 / 2) * Matrix.maxSingularValue
        (symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ))) * ‖D‖ ^ 2 := by
  let A : Matrix V V ℝ := symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hessianQuadForm_def]
  calc (1 / 2) * |⟪D, A * D⟫_ℝ|
      ≤ (1 / 2) * (‖D‖ * (Matrix.maxSingularValue A * ‖D‖)) := by
        gcongr; exact (abs_real_inner_le_norm D (A * D)).trans
          (mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_maxSingularValue A D) (norm_nonneg D))
    _ = ((1 / 2) * Matrix.maxSingularValue A) * ‖D‖ ^ 2 := by ring
private lemma tendsto_add_smul_zero {V κ : Type*} (UStar D : Matrix V κ ℝ) :
    Tendsto (fun s : ℝ ↦ UStar + s • D) (𝓝 (0 : ℝ)) (𝓝 UStar) := by
  have hcont : Continuous (fun s : ℝ ↦ UStar + s • D) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
private lemma frobenius_norm_sub_sq_le_two_mul_offDiag_sq {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] {UStar Z : Matrix V κ ℝ} {c : V → κ} (hU : ∀ i, UStar i = Pi.single (c i) 1)
    (hZ : Z ∈ feasibleSet V κ) :
    ‖Z - UStar‖ ^ 2 ≤ 2 * (∑ i : V, ∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by
  have hrow_sum (i : V) : Z i (c i) - 1 = -(∑ j ∈ Finset.univ.erase (c i), Z i j) := by
    linarith [Finset.add_sum_erase Finset.univ (Z i) (Finset.mem_univ (c i)),
      row_sum_eq_one_of_mem_feasibleSet hZ i]
  have hrow_sq (i : V) :
      ∑ j : κ, (Z i j - UStar i j) ^ 2 ≤ 2 * (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i))]
    have hdiag : (Z i (c i) - UStar i (c i)) ^ 2 =
        (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by
      rw [hU i, Pi.single_eq_same, hrow_sum i, neg_sq]
    have hoff : ∑ j ∈ Finset.univ.erase (c i), (Z i j - UStar i j) ^ 2 ≤
        (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [hU i, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), sub_zero]]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ entry_nonneg_of_mem_feasibleSet hZ i j
    linarith
  have hsum_sq : ∑ i : V, (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 ≤
      (∑ i : V, ∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ entry_nonneg_of_mem_feasibleSet hZ i j
  rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
  calc ∑ i : V, ∑ j : κ, ((Z - UStar) i j) ^ 2
      ≤ ∑ i : V, 2 * (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow_sq i
    _ = 2 * ∑ i : V, (∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ i : V, ∑ j ∈ Finset.univ.erase (c i), Z i j) ^ 2 := by linarith
private lemma frobenius_inner_sub_binary_eq {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (G : Matrix V κ ℝ) {UStar Z : Matrix V κ ℝ} {c : V → κ}
    (hU : ∀ i, UStar i = Pi.single (c i) 1) (hZ : Z ∈ feasibleSet V κ) :
    ⟪G, Z - UStar⟫_ℝ = ∑ i : V, ∑ j ∈ Finset.univ.erase (c i), (G i j - G i (c i)) * Z i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow_sum : Z i (c i) - 1 = -(∑ j ∈ Finset.univ.erase (c i), Z i j) := by
    linarith [Finset.add_sum_erase Finset.univ (Z i) (Finset.mem_univ (c i)),
      row_sum_eq_one_of_mem_feasibleSet hZ i]
  have hother : ∑ j ∈ Finset.univ.erase (c i), G i j * (Z - UStar) i j =
      ∑ j ∈ Finset.univ.erase (c i), G i j * Z i j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Matrix.sub_apply, hU i, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), sub_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i)), hother, Matrix.sub_apply, hU i,
    Pi.single_eq_same, hrow_sum, mul_neg, Finset.mul_sum, add_comm, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma one_le_frobenius_norm_sq_of_mem_binaryFeasibleSet_ne {V κ : Type*} [Fintype V]
    [Fintype κ] {U Z : Matrix V κ ℝ} (hU : U ∈ binaryFeasibleSet V κ)
    (hZ : Z ∈ binaryFeasibleSet V κ) (hne : Z ≠ U) : 1 ≤ ‖Z - U‖ ^ 2 := by
  have hex : ∃ i j, Z i j ≠ U i j := by by_contra! hall; exact hne (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  have hsq1 : ((Z - U) i j) ^ 2 = 1 := by
    rcases (mem_binaryFeasibleSet.mp hZ).2 i j with hZ0 | hZ1 <;>
      rcases (mem_binaryFeasibleSet.mp hU).2 i j with hU0 | hU1
    · exact False.elim (hij (hZ0.trans hU0.symm))
    · simp [hZ0, hU1]
    · simp [hZ1, hU0]
    · exact False.elim (hij (hZ1.trans hU1.symm))
  rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq, ← hsq1]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-! ### 2. Global Minimizer Existence and First-Order Variational Optimality -/

section MinimizerExistence
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] {W : Matrix V V ℝ} (hW : W.IsSymm)
include hW
/-- Existence of a global minimizer of `penalizedEnergy` on `feasibleSet V κ` for nonempty `κ`. -/
theorem exists_isMinOn_penalizedEnergy [Nonempty κ] (ε : ℝ) (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    ∃ UStar ∈ feasibleSet V κ, IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar :=
  isCompact_feasibleSet.exists_isMinOn feasibleSet_nonempty
    (continuous_penalizedEnergy hW ε ω UHat).continuousOn
/-- Existence of a global minimizer of `binaryEnergy` on `binaryFeasibleSet V κ` for nonempty
`κ`. -/
theorem exists_isMinOn_binaryEnergy [Nonempty κ] (ω : V → ℝ) (UHat : Matrix V κ ℝ) :
    ∃ UStar ∈ binaryFeasibleSet V κ,
      IsMinOn (binaryEnergy W ω UHat) (binaryFeasibleSet V κ) UStar :=
  isCompact_binaryFeasibleSet.exists_isMinOn binaryFeasibleSet_nonempty
    (continuous_binaryEnergy hW ω UHat).continuousOn
/-- First-order variational optimality condition on `feasibleSet V κ`: at any local minimizer
`UStar ∈ feasibleSet V κ` of `penalizedEnergy`, `0 ≤ ⟪∇ E(UStar), Z - UStar⟫_F` holds for every
`Z ∈ feasibleSet V κ`. -/
theorem inner_gradient_nonneg_of_isLocalMinOn_penalizedEnergy (ε : ℝ) (ω : V → ℝ)
    {UHat UStar Z : Matrix V κ ℝ} (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar)
    (hZ : Z ∈ feasibleSet V κ) :
    0 ≤ ⟪∇ (penalizedEnergy W ε ω UHat) UStar, Z - UStar⟫_ℝ := by
  by_contra hlt; push Not at hlt
  let D : Matrix V κ ℝ := Z - UStar
  let g : ℝ := ⟪∇ (penalizedEnergy W ε ω UHat) UStar, D⟫_ℝ
  let q : ℝ := |(1 / 2) * hessianQuadForm W ε ω D| + 1
  have hg_neg : g < 0 := hlt
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨U_nb, hU_nb, hmin_nb⟩ := eventually_iff_exists_mem.mp hmin
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (tendsto_add_smul_zero UStar D hU_nb)
  let m : ℝ := min (min 1 δ) ((-g) / q)
  have hm_pos : 0 < m := lt_min (lt_min zero_lt_one hδ_pos) (div_pos (neg_pos.mpr hg_neg) hq_pos)
  let t : ℝ := m / 2
  have ht_pos : 0 < t := half_pos hm_pos
  have ht_le_one : t ≤ 1 := by
    dsimp only [t, m]; linarith [(min_le_left (min 1 δ) ((-g) / q)).trans (min_le_left 1 δ)]
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    dsimp only [t, m]; linarith [(min_le_left (min 1 δ) ((-g) / q)).trans (min_le_right 1 δ)]
  have ht_q : t * q < -g := (lt_div_iff₀ hq_pos).mp <| by
    dsimp only [t, m]; linarith [min_le_right (min 1 δ) ((-g) / q), hm_pos]
  have ht_eq : UStar + t • D = (1 - t) • UStar + t • Z := by
    ext i j
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hle : penalizedEnergy W ε ω UHat UStar ≤ penalizedEnergy W ε ω UHat (UStar + t • D) :=
    hmin_nb _ (hδ_ball ht_ball) <|
      ht_eq ▸ convex_feasibleSet hUStar hZ (by linarith) ht_pos.le (by ring)
  have hexp := penalizedEnergy_add_eq hW ε ω UHat UStar (t • D)
  rw [hessianQuadForm_smul_eq, frobenius_real_inner_smul_right'] at hexp
  have hquad_le : (1 / 2) * (t ^ 2 * hessianQuadForm W ε ω D) ≤ t ^ 2 * q := by
    have habs : (1 / 2) * hessianQuadForm W ε ω D ≤ q := by
      dsimp only [q]; linarith [le_abs_self ((1 / 2) * hessianQuadForm W ε ω D)]
    calc (1 / 2) * (t ^ 2 * hessianQuadForm W ε ω D)
        = t ^ 2 * ((1 / 2) * hessianQuadForm W ε ω D) := by ring
      _ ≤ t ^ 2 * q := mul_le_mul_of_nonneg_left habs (sq_nonneg t)
  have hsum_neg : t * g + t ^ 2 * q < 0 := by nlinarith
  dsimp only [g] at hsum_neg; linarith
end MinimizerExistence

/-! ### 3. Small-Penalty Binary Equivalence (Product-Form Threshold) -/

section BinaryEquivalence
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ]
  {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
  (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
  {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
  (hεBar : εBar * (posSemidef_symNormLaplacian_add_fidelityMatrix
    hW hW_nonneg hd hω).isHermitian.maxEigenvalue < 2)
include hW hW_nonneg hd hω hε hε_le hεBar

/-- In the small-penalty regime `0 < ε ≤ εBar` with `εBar * λ_{\max}(L_s + D_ω) < 2`, every local
minimizer of `penalizedEnergy` on `feasibleSet V κ` is an extreme binary partition matrix in
`binaryFeasibleSet V κ`. -/
theorem mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy {UHat UStar : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    UStar ∈ binaryFeasibleSet V κ := by
  by_contra hnot
  have hnot_ext : UStar ∉ (feasibleSet V κ).extremePoints ℝ := by rwa [extremePoints_feasibleSet]
  rw [mem_extremePoints_iff_left] at hnot_ext; push Not at hnot_ext
  obtain ⟨U₁, hU₁, U₂, hU₂, ⟨a, b, ha, hb, hab, hcomb⟩, hne₁⟩ := hnot_ext hUStar
  let D : Matrix V κ ℝ := U₁ - U₂
  have hD_ne : D ≠ 0 := fun hD0 ↦ hne₁ <| by
    rw [← hcomb, ← sub_eq_zero.mp hD0, ← add_smul, hab, one_smul]
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨U_nb, hU_nb, hmin_nb⟩ := eventually_iff_exists_mem.mp hmin
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (tendsto_add_smul_zero UStar D hU_nb)
  set s : ℝ := min (min a b) δ / 2 with hs_def
  have hs_pos : 0 < s := by rw [hs_def]; linarith [lt_min (lt_min ha hb) hδ_pos]
  have hs_lt_a : s < a := by
    rw [hs_def]; linarith [(min_le_left (min a b) δ).trans (min_le_left a b)]
  have hs_lt_b : s < b := by
    rw [hs_def]; linarith [(min_le_left (min a b) δ).trans (min_le_right a b)]
  have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos, hs_def]
    linarith [min_le_right (min a b) δ, lt_min (lt_min ha hb) hδ_pos]
  have hplus_eq : UStar + s • D = (a + s) • U₁ + (b - s) • U₂ := by
    rw [← hcomb]; ext i j
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hminus_eq : UStar + s • (-D) = (a - s) • U₁ + (b + s) • U₂ := by
    rw [← hcomb]; ext i j
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hfeas_plus : UStar + s • D ∈ feasibleSet V κ :=
    hplus_eq ▸ convex_feasibleSet hU₁ hU₂ (by linarith) (by linarith) (by linarith)
  have hfeas_minus : UStar + s • (-D) ∈ feasibleSet V κ :=
    hminus_eq ▸ convex_feasibleSet hU₁ hU₂ (by linarith) (by linarith) (by linarith)
  have hmin_orig : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact eventually_iff_exists_mem.mpr ⟨U_nb, hU_nb, hmin_nb⟩
  have hfo_plus := inner_gradient_nonneg_of_isLocalMinOn_penalizedEnergy hW ε ω hUStar hmin_orig
    hfeas_plus
  have hfo_minus := inner_gradient_nonneg_of_isLocalMinOn_penalizedEnergy hW ε ω hUStar hmin_orig
    hfeas_minus
  rw [add_sub_cancel_left, frobenius_real_inner_smul_right'] at hfo_plus hfo_minus
  rw [inner_neg_right] at hfo_minus
  have hgrad_zero : ⟪∇ (penalizedEnergy W ε ω UHat) UStar, D⟫_ℝ = 0 := by nlinarith
  have hle_plus : penalizedEnergy W ε ω UHat UStar ≤ penalizedEnergy W ε ω UHat (UStar + s • D) :=
    hmin_nb _ (hδ_ball hs_ball) hfeas_plus
  have hexp_plus := penalizedEnergy_add_eq hW ε ω UHat UStar (s • D)
  rw [hessianQuadForm_smul_eq, frobenius_real_inner_smul_right', hgrad_zero,
    mul_zero] at hexp_plus
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hs_pos)
    (hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar hD_ne)]
/-- Strict first-order variational positivity `0 < ⟪∇ E(UStar), Z - UStar⟫_F` for every feasible
`Z ≠ UStar` at any local minimizer `UStar` in the small-penalty regime. -/
theorem inner_gradient_pos_of_isLocalMinOn_penalizedEnergy {UHat UStar Z : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar)
    (hZ : Z ∈ feasibleSet V κ) (hne : Z ≠ UStar) :
    0 < ⟪∇ (penalizedEnergy W ε ω UHat) UStar, Z - UStar⟫_ℝ := by
  let D : Matrix V κ ℝ := Z - UStar
  have hneg_quad : hessianQuadForm W ε ω D < 0 :=
    hessianQuadForm_neg_of_ne_zero hW hW_nonneg hd hω hε hε_le hεBar (sub_ne_zero.mpr hne)
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨U_nb, hU_nb, hmin_nb⟩ := eventually_iff_exists_mem.mp hmin
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (tendsto_add_smul_zero UStar D hU_nb)
  set t : ℝ := min 1 δ / 2 with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; linarith [lt_min zero_lt_one hδ_pos]
  have ht_le_one : t ≤ 1 := by rw [ht_def]; linarith [min_le_left (1 : ℝ) δ]
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, ht_def]
    linarith [min_le_right (1 : ℝ) δ, lt_min zero_lt_one hδ_pos]
  have ht_eq : UStar + t • D = (1 - t) • UStar + t • Z := by
    ext i j
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hle : penalizedEnergy W ε ω UHat UStar ≤ penalizedEnergy W ε ω UHat (UStar + t • D) :=
    hmin_nb _ (hδ_ball ht_ball) <|
      ht_eq ▸ convex_feasibleSet hUStar hZ (by linarith) ht_pos.le (by ring)
  have hexp := penalizedEnergy_add_eq hW ε ω UHat UStar (t • D)
  rw [hessianQuadForm_smul_eq, frobenius_real_inner_smul_right'] at hexp
  have hquad_neg : (1 / 2) * (t ^ 2 * hessianQuadForm W ε ω D) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hneg_quad)
  by_contra hle0; push Not at hle0
  linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0]
/-- In the small-penalty regime `0 < ε ≤ εBar` with `εBar * λ_{\max}(L_s + D_ω) < 2`, every local
minimizer of `penalizedEnergy` on `feasibleSet V κ` is a strict local minimizer in the sense of
`Optimization.IsStrictLocalMinOn`. -/
theorem isStrictLocalMinOn_of_isLocalMinOn_penalizedEnergy {UHat UStar : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar := by
  classical
  rw [isStrictLocalMinOn_def]; refine ⟨hUStar, ?_⟩
  by_cases hcard : Fintype.card κ ≤ 1
  · have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
    refine Filter.Eventually.of_forall fun Z hZ hne ↦ False.elim (hne ?_)
    ext i j
    have huniv : (Finset.univ : Finset κ) = {j} := by ext k; simp [Subsingleton.elim k j]
    have hZ1 : Z i j = 1 := by
      have hs := row_sum_eq_one_of_mem_feasibleSet hZ i
      rwa [huniv, Finset.sum_singleton] at hs
    have hU1 : UStar i j = 1 := by
      have hs := row_sum_eq_one_of_mem_feasibleSet hUStar i
      rwa [huniv, Finset.sum_singleton] at hs
    rw [hZ1, hU1]
  · obtain ⟨c, hc⟩ := mem_binaryFeasibleSet_iff_exists_class.mp
      (mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy
        hW hW_nonneg hd hω hε hε_le hεBar hUStar hmin)
    let G : Matrix V κ ℝ := ∇ (penalizedEnergy W ε ω UHat) UStar
    have hgap_pos (i : V) (j : κ) (hj : j ≠ c i) : 0 < G i j - G i (c i) := by
      let Z : Matrix V κ ℝ := Matrix.of fun i' j' ↦
        if i' = i then (Pi.single j (1 : ℝ) : κ → ℝ) j' else UStar i' j'
      have hZ_feas : Z ∈ feasibleSet V κ := mem_feasibleSet.mpr fun i' ↦ by
        by_cases hi' : i' = i
        · subst hi'; rw [show Z i' = Pi.single j 1 from funext fun _ ↦ by simp [Z]]
          exact toLp_single_mem_stdSimplex j
        · rw [show Z i' = UStar i' from funext fun _ ↦ by simp [Z, hi']]
          exact mem_feasibleSet.mp hUStar i'
      have hZ_ne : Z ≠ UStar := fun heq ↦ by
        have hval := congrFun (congrFun heq i) j
        simp only [Z, Matrix.of_apply, ↓reduceIte, Pi.single_eq_same, hc i,
          Pi.single_eq_of_ne hj] at hval; norm_num at hval
      have hpos := inner_gradient_pos_of_isLocalMinOn_penalizedEnergy
        hW hW_nonneg hd hω hε hε_le hεBar hUStar hmin hZ_feas hZ_ne
      have hinner_eq : ⟪G, Z - UStar⟫_ℝ = G i j - G i (c i) := by
        rw [frobenius_inner_sub_binary_eq G hc hZ_feas, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Z, Pi.single_eq_of_ne hkj])
            (fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))]; simp [Z]
        · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun k hk ↦ by
            simp [Z, hi', hc i', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      rwa [← hinner_eq]
    let S : Finset (V × κ) := Finset.univ.filter fun p ↦ p.2 ≠ c p.1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      obtain ⟨k₁, k₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card κ)
      by_cases hk₁ : k₁ = c i₀
      · exact ⟨(i₀, k₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hk₁]; exact hne.symm⟩⟩
      · exact ⟨(i₀, k₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩⟩
    let δ : ℝ := S.inf' hS_ne fun p ↦ G p.1 p.2 - G p.1 (c p.1)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun p hp ↦
      hgap_pos p.1 p.2 (Finset.mem_filter.mp hp).2
    let A : Matrix V V ℝ := symNormLaplacian W + fidelityMatrix ω - (2 / ε) • (1 : Matrix V V ℝ)
    let C : ℝ := (1 / 2) * Matrix.maxSingularValue A + 1
    have hC_pos : 0 < C := by dsimp only [C]; linarith [Matrix.maxSingularValue_nonneg A]
    have hr_pos : 0 < δ / (Real.sqrt 2 * C) :=
      div_pos hδ_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos)
    filter_upwards [Metric.ball_mem_nhds UStar hr_pos] with Z hZ_ball hZ_feas hZ_ne
    have hdist : ‖Z - UStar‖ < δ / (Real.sqrt 2 * C) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hZ_ball
    have hnorm_pos : 0 < ‖Z - UStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hZ_ne)
    let mass : ℝ := ∑ i : V, ∑ j ∈ Finset.univ.erase (c i), Z i j
    have hmass_nonneg : 0 ≤ mass := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ entry_nonneg_of_mem_feasibleSet hZ_feas i j
    have hnorm_le_mass : ‖Z - UStar‖ ≤ Real.sqrt 2 * mass := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg 2) hmass_nonneg)).mp <| by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact frobenius_norm_sub_sq_le_two_mul_offDiag_sq hc hZ_feas
    have hlin_ge : δ * mass ≤ ⟪G, Z - UStar⟫_ℝ := by
      rw [frobenius_inner_sub_binary_eq G hc hZ_feas, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hmem : (i, j) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hj⟩
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le (f := fun p : V × κ ↦ G p.1 p.2 - G p.1 (c p.1)) hmem)
        (entry_nonneg_of_mem_feasibleSet hZ_feas i j)
    have hlin_norm : (δ / Real.sqrt 2) * ‖Z - UStar‖ ≤ ⟪G, Z - UStar⟫_ℝ := by
      have hmass_ge : ‖Z - UStar‖ / Real.sqrt 2 ≤ mass := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm]; exact hnorm_le_mass
      calc (δ / Real.sqrt 2) * ‖Z - UStar‖ = δ * (‖Z - UStar‖ / Real.sqrt 2) := by ring
        _ ≤ δ * mass := mul_le_mul_of_nonneg_left hmass_ge hδ_pos.le
        _ ≤ ⟪G, Z - UStar⟫_ℝ := hlin_ge
    have hquad_lower : -(((1 / 2) * Matrix.maxSingularValue A) * ‖Z - UStar‖ ^ 2) ≤
        (1 / 2) * hessianQuadForm W ε ω (Z - UStar) :=
      (neg_abs_le _).trans' (neg_le_neg (abs_half_hessianQuadForm_le W ε ω (Z - UStar)))
    have hstrict_gap : C * ‖Z - UStar‖ < δ / Real.sqrt 2 :=
      (lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr <| by
        linarith [(lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos)).mp hdist]
    have hC_ge : (1 / 2) * Matrix.maxSingularValue A < C := by dsimp only [C]; linarith
    have hexp : penalizedEnergy W ε ω UHat Z = penalizedEnergy W ε ω UHat UStar +
        ⟪G, Z - UStar⟫_ℝ + (1 / 2) * hessianQuadForm W ε ω (Z - UStar) := by
      simpa [G, add_sub_cancel] using penalizedEnergy_add_eq hW ε ω UHat UStar (Z - UStar)
    have hquad_strict : ((1 / 2) * Matrix.maxSingularValue A) * ‖Z - UStar‖ ^ 2 <
        (δ / Real.sqrt 2) * ‖Z - UStar‖ := by
      have h2 := (mul_lt_mul_of_pos_right hC_ge hnorm_pos).trans hstrict_gap
      calc ((1 / 2) * Matrix.maxSingularValue A) * ‖Z - UStar‖ ^ 2
          = (((1 / 2) * Matrix.maxSingularValue A) * ‖Z - UStar‖) * ‖Z - UStar‖ := by ring
        _ < (δ / Real.sqrt 2) * ‖Z - UStar‖ := mul_lt_mul_of_pos_right h2 hnorm_pos
    linarith
/-- In the small-penalty regime, every local minimizer of `penalizedEnergy` on `feasibleSet V κ`
is also an isolated local minimizer (`Optimization.IsIsolatedLocalMinOn`). -/
theorem isIsolatedLocalMinOn_of_isLocalMinOn_penalizedEnergy {UHat UStar : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    IsIsolatedLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar := by
  have hU_bin := mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy
    hW hW_nonneg hd hω hε hε_le hεBar hUStar hmin
  rw [isIsolatedLocalMinOn_def]; refine ⟨hUStar, hmin, ?_⟩
  filter_upwards [Metric.ball_mem_nhds UStar zero_lt_one] with Z hZ_ball hZ_feas hZ_min
  by_contra hne
  have hZ_bin := mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy
    hW hW_nonneg hd hω hε hε_le hεBar hZ_feas hZ_min
  have hge1 := one_le_frobenius_norm_sq_of_mem_binaryFeasibleSet_ne hU_bin hZ_bin hne
  have hlt1 : ‖Z - UStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hZ_ball
  nlinarith [norm_nonneg (Z - UStar)]
/-- Combined local-minimizer characterization in the small-penalty regime: every local minimizer
of `penalizedEnergy` on `feasibleSet V κ` is binary and strict. -/
theorem mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn {UHat UStar : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    UStar ∈ binaryFeasibleSet V κ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar :=
  ⟨mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy hW hW_nonneg hd hω hε hε_le hεBar
      hUStar hmin,
   isStrictLocalMinOn_of_isLocalMinOn_penalizedEnergy hW hW_nonneg hd hω hε hε_le hεBar
      hUStar hmin⟩
/-- Every global minimizer of `penalizedEnergy` on `feasibleSet V κ` in the small-penalty regime
is a binary partition matrix and a strict local minimizer. -/
theorem mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn {UHat UStar : Matrix V κ ℝ}
    (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    UStar ∈ binaryFeasibleSet V κ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar :=
  mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn hW hW_nonneg hd hω hε hε_le hεBar
    hUStar hmin.isLocalMinOn
/-- Exact equivalence of global minimizers between the continuous penalized problem on
`feasibleSet V κ` and the discrete binary problem on `binaryFeasibleSet V κ` in the small-penalty
regime. -/
theorem isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy (UHat U : Matrix V κ ℝ) :
    (U ∈ feasibleSet V κ ∧ IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) U) ↔
      (U ∈ binaryFeasibleSet V κ ∧
        IsMinOn (binaryEnergy W ω UHat) (binaryFeasibleSet V κ) U) := by
  refine ⟨fun ⟨hU, hmin⟩ ↦ ?_, fun ⟨hU, hmin⟩ ↦ ?_⟩
  · have hbin := mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy
      hW hW_nonneg hd hω hε hε_le hεBar hU hmin.isLocalMinOn
    refine ⟨hbin, fun Z hZ ↦ ?_⟩
    have hle : penalizedEnergy W ε ω UHat U ≤ penalizedEnergy W ε ω UHat Z :=
      hmin (binaryFeasibleSet_subset_feasibleSet hZ)
    rwa [penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet W ε ω UHat hbin,
      penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet W ε ω UHat hZ] at hle
  · refine ⟨binaryFeasibleSet_subset_feasibleSet hU, ?_⟩
    obtain ⟨UOpt, hUOpt_mem, hUOpt_min⟩ :=
      isCompact_feasibleSet.exists_isMinOn ⟨U, binaryFeasibleSet_subset_feasibleSet hU⟩
        (continuous_penalizedEnergy hW ε ω UHat).continuousOn
    have hUOpt_bin := mem_binaryFeasibleSet_of_isLocalMinOn_penalizedEnergy
      hW hW_nonneg hd hω hε hε_le hεBar hUOpt_mem hUOpt_min.isLocalMinOn
    have hle_opt : penalizedEnergy W ε ω UHat U ≤ penalizedEnergy W ε ω UHat UOpt := by
      rw [penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet W ε ω UHat hU,
        penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet W ε ω UHat hUOpt_bin]
      exact hmin hUOpt_bin
    exact fun Z hZ ↦ hle_opt.trans (hUOpt_min hZ)
/-- Set equality of global minimizers
`{U ∈ Σ | IsMinOn E Σ U} = {U ∈ Σ̄ | IsMinOn Ē Σ̄ U}` in the small-penalty regime. -/
theorem setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy (UHat : Matrix V κ ℝ) :
    {U ∈ feasibleSet V κ | IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) U} =
      {U ∈ binaryFeasibleSet V κ |
        IsMinOn (binaryEnergy W ω UHat) (binaryFeasibleSet V κ) U} := by
  ext U
  exact isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy
    hW hW_nonneg hd hω hε hε_le hεBar UHat U
/-- Equality of optimal objective values
`\inf_{U ∈ Σ} E(U) = \inf_{U ∈ Σ̄} Ē(U)` in the small-penalty regime for nonempty `κ`. -/
theorem sInf_penalizedEnergy_eq_sInf_binaryEnergy [Nonempty κ] (UHat : Matrix V κ ℝ) :
    sInf (penalizedEnergy W ε ω UHat '' feasibleSet V κ) =
      sInf (binaryEnergy W ω UHat '' binaryFeasibleSet V κ) := by
  obtain ⟨UStar, hUStar_mem, hUStar_min⟩ := exists_isMinOn_penalizedEnergy hW ε ω UHat
  have ⟨hUStar_bin, hUStar_bin_min⟩ := (isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy
    hW hW_nonneg hd hω hε hε_le hεBar UHat UStar).mp ⟨hUStar_mem, hUStar_min⟩
  have h1 : sInf (penalizedEnergy W ε ω UHat '' feasibleSet V κ) =
      penalizedEnergy W ε ω UHat UStar :=
    IsLeast.csInf_eq ⟨⟨UStar, hUStar_mem, rfl⟩, by rintro _ ⟨Z, hZ, rfl⟩; exact hUStar_min hZ⟩
  have h2 : sInf (binaryEnergy W ω UHat '' binaryFeasibleSet V κ) =
      binaryEnergy W ω UHat UStar :=
    IsLeast.csInf_eq ⟨⟨UStar, hUStar_bin, rfl⟩, by rintro _ ⟨Z, hZ, rfl⟩; exact hUStar_bin_min hZ⟩
  rw [h1, h2, penalizedEnergy_eq_binaryEnergy_of_mem_binaryFeasibleSet W ε ω UHat hUStar_bin]
end BinaryEquivalence

/-! ### 4. Small-Penalty Binary Equivalence (Division-Form Threshold) -/

section BinaryEquivalenceDiv
variable {V κ : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype κ]
  {W : Matrix V V ℝ} (hW : W.IsSymm) (hW_nonneg : ∀ i j, 0 ≤ W i j)
  (hd : ∀ i, 0 < vertexDegree W i) {ω : V → ℝ} (hω : ∀ i, 0 ≤ ω i)
  (hlam : 0 <
    (posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω).isHermitian.maxEigenvalue)
  {ε εBar : ℝ} (hε : 0 < ε) (hε_le : ε ≤ εBar)
  (hεBar : εBar < 2 /
    (posSemidef_symNormLaplacian_add_fidelityMatrix hW hW_nonneg hd hω).isHermitian.maxEigenvalue)
include hW hW_nonneg hd hω hlam hε hε_le hεBar
/-- Division-form version of `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn` under
`0 < λ_{\max}(L_s + D_ω)` and `εBar < 2 / λ_{\max}(L_s + D_ω)`. -/
theorem mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn_div
    {UHat UStar : Matrix V κ ℝ} (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    UStar ∈ binaryFeasibleSet V κ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar :=
  mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isLocalMinOn hW hW_nonneg hd hω hε hε_le
    ((lt_div_iff₀ hlam).mp hεBar) hUStar hmin
/-- Division-form version of `mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn` under
`0 < λ_{\max}(L_s + D_ω)` and `εBar < 2 / λ_{\max}(L_s + D_ω)`. -/
theorem mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn_div
    {UHat UStar : Matrix V κ ℝ} (hUStar : UStar ∈ feasibleSet V κ)
    (hmin : IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar) :
    UStar ∈ binaryFeasibleSet V κ ∧
      IsStrictLocalMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) UStar :=
  mem_binaryFeasibleSet_and_isStrictLocalMinOn_of_isMinOn hW hW_nonneg hd hω hε hε_le
    ((lt_div_iff₀ hlam).mp hεBar) hUStar hmin
/-- Division-form version of `isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy` under
`0 < λ_{\max}(L_s + D_ω)` and `εBar < 2 / λ_{\max}(L_s + D_ω)`. -/
theorem isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy_div (UHat U : Matrix V κ ℝ) :
    (U ∈ feasibleSet V κ ∧ IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) U) ↔
      (U ∈ binaryFeasibleSet V κ ∧ IsMinOn (binaryEnergy W ω UHat) (binaryFeasibleSet V κ) U) :=
  isMinOn_penalizedEnergy_iff_isMinOn_binaryEnergy hW hW_nonneg hd hω hε hε_le
    ((lt_div_iff₀ hlam).mp hεBar) UHat U
/-- Division-form version of `setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy` under
`0 < λ_{\max}(L_s + D_ω)` and `εBar < 2 / λ_{\max}(L_s + D_ω)`. -/
theorem setOf_isMinOn_penalizedEnergy_eq_div (UHat : Matrix V κ ℝ) :
    {U ∈ feasibleSet V κ | IsMinOn (penalizedEnergy W ε ω UHat) (feasibleSet V κ) U} =
      {U ∈ binaryFeasibleSet V κ | IsMinOn (binaryEnergy W ω UHat) (binaryFeasibleSet V κ) U} :=
  setOf_isMinOn_penalizedEnergy_eq_setOf_isMinOn_binaryEnergy hW hW_nonneg hd hω hε hε_le
    ((lt_div_iff₀ hlam).mp hεBar) UHat
/-- Division-form version of `sInf_penalizedEnergy_eq_sInf_binaryEnergy` under
`0 < λ_{\max}(L_s + D_ω)` and `εBar < 2 / λ_{\max}(L_s + D_ω)` for nonempty `κ`. -/
theorem sInf_penalizedEnergy_eq_sInf_binaryEnergy_div [Nonempty κ] (UHat : Matrix V κ ℝ) :
    sInf (penalizedEnergy W ε ω UHat '' feasibleSet V κ) =
      sInf (binaryEnergy W ω UHat '' binaryFeasibleSet V κ) :=
  sInf_penalizedEnergy_eq_sInf_binaryEnergy hW hW_nonneg hd hω hε hε_le
    ((lt_div_iff₀ hlam).mp hεBar) UHat
end BinaryEquivalenceDiv

end Papers.arxiv_2508_09738
