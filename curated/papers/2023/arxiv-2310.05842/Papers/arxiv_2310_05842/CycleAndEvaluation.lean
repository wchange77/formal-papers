module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Gesine Reinert, David Wipf,
   Mihai Cucuringu, "Robust Angular Synchronization via Directed Graph Neural Networks",
   arXiv:2310.05842 (v1), https://arxiv.org/abs/2310.05842. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05842.ArchDefs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2310_05842.LossStationarity
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Cycle Consistency, Confidence Reweighting, and SVD/ANE Evaluation (`arXiv:2310.05842v1`)

This module establishes the cycle-consistency identities, `k = 1` specialization reductions,
confidence-reweighting sum preservation, symmetric edge-group partition properties, noiseless
zero-loss recovery, phase- and permutation-invariant MSE properties, chordal rotation SVD
identities (together with a concrete witness distinguishing chordal SVD MSE from geodesic
`angularMSE`), and Average Normalized Error (ANE) properties from Sections 4.1–4.3 and Appendices
C.4 and D.1 of Yixuan He, Gesine Reinert, David Wipf, and Mihai Cucuringu, *Robust Angular
Synchronization via Directed Graph Neural Networks* (`arXiv:2310.05842v1`), under standard Lean
axioms:

1. **Cycle consistency, `k = 1` reductions, confidence normalization, and group partition**:
   noiseless 3-cycle consistency (`noiseless_three_cycle_consistency`,
   `noiseless_cycleInconsistencyLevel_eq_zero`), `k = 1` reductions (`kUpsetLoss_fin1_eq_upsetLoss`,
   `kAngularMSE_fin1_eq_angularMSE`), positive confidence denominator and sum preservation
   (`rawConfidenceMatrix_denom_pos`, `sum_reweightedAdj_eq_sum`), minimal edge-group assignment and
   support partition (`edgeGroupAssign_attains_min_of_oneSided`, `groupReweightedAdj_disjoint`,
   `sum_groupReweightedAdj_eq`), and zero upset/cycle loss on noiseless ground truth
   (`noiseless_upset_and_cycle_loss_zero`).
2. **MSE attainment, shift/permutation invariance, chordal SVD identity, and ANE**:
   phase-shift infimum attainment (`angularMSE_attained`), shift and permutation invariance
   (`angularMSE_shift_invariant`, `kAngularMSE_perm_invariant`), closed-form and chordal
   minimization identities for `chordalMSEFromSVD` (`chordalMSEFromSVD_eq_four_sub_four_sqrt`,
   `chordalMSEFromSVD_eq_min_chordal`, `chordalMSEFromSVD_eq_range_sum`), separation from geodesic
   `angularMSE` (`exists_chordalMSEFromSVD_ne_angularMSE`), and nonnegativity, centering, and
   non-degeneracy properties of `averageNormalizedError`.

## Main declarations

- `Papers.arxiv_2310_05842.noiseless_three_cycle_consistency`,
  `Papers.arxiv_2310_05842.noiseless_cycleInconsistencyLevel_eq_zero`,
  `Papers.arxiv_2310_05842.sum_reweightedAdj_eq_sum`,
  `Papers.arxiv_2310_05842.edgeGroupAssign_attains_min_of_oneSided`,
  `Papers.arxiv_2310_05842.noiseless_upset_and_cycle_loss_zero`.
- `Papers.arxiv_2310_05842.angularMSE_attained`,
  `Papers.arxiv_2310_05842.angularMSE_shift_invariant`,
  `Papers.arxiv_2310_05842.kAngularMSE_perm_invariant`.
- `Papers.arxiv_2310_05842.chordalMSEFromSVD_eq_four_sub_four_sqrt`,
  `Papers.arxiv_2310_05842.chordalMSEFromSVD_eq_min_chordal`,
  `Papers.arxiv_2310_05842.chordalMSEFromSVD_eq_range_sum`,
  `Papers.arxiv_2310_05842.exists_chordalMSEFromSVD_ne_angularMSE`.
- `Papers.arxiv_2310_05842.averageNormalizedError_nonneg`,
  `Papers.arxiv_2310_05842.averageNormalizedError_denom_pos_of_ne`,
  `Papers.arxiv_2310_05842.averageNormalizedError_eq_zero_iff`.

## Source correspondence

Anchored to `ICLR2024.tex` (`arXiv:2310.05842v1`):

- Section 4.2 (`ICLR2024.tex:243-255`) and `ICLR2024.tex:200, 269-296`:
  `noiseless_three_cycle_consistency`, `noiseless_cycleInconsistencyLevel_eq_zero`,
  `kUpsetLoss_fin1_eq_upsetLoss`, `kAngularMSE_fin1_eq_angularMSE`, `rawConfidenceMatrix_denom_pos`,
  `sum_reweightedAdj_eq_sum`, `edgeGroupAssign_attains_min_of_oneSided`,
  `groupReweightedAdj_disjoint`, `sum_groupReweightedAdj_eq`, `noiseless_upset_and_cycle_loss_zero`.
- Eq. (2) (`ICLR2024.tex:231-236, 301`), Appendix C.4 (`ICLR2024.tex:759-767`),
  and Appendix D.1 (`ICLR2024.tex:775-777`):
  `angularMSE_attained`, `angularMSE_shift_invariant`, `kAngularMSE_perm_invariant`,
  `chordalMSEFromSVD_eq_four_sub_four_sqrt`, `chordalMSEFromSVD_eq_min_chordal`,
  `chordalMSEFromSVD_eq_range_sum`, `exists_chordalMSEFromSVD_ne_angularMSE`,
  `averageNormalizedError_nonneg`, `averageNormalizedError_self`,
  `averageNormalizedError_of_centered`, `averageNormalizedError_denom_pos_of_ne`,
  `averageNormalizedError_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2310_05842

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology NNReal

/-! ### 1. Cycle Consistency, `k = 1` Reductions, Confidence Normalization, and Group Partition -/

private lemma pos_triple_of_mul_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 0 < a * b * c) : 0 < a ∧ 0 < b ∧ 0 < c :=
  ⟨ha.lt_of_ne' (fun h0 ↦ by simp [h0] at h), hb.lt_of_ne' (fun h0 ↦ by simp [h0] at h),
    hc.lt_of_ne' (fun h0 ↦ by simp [h0] at h)⟩

/-- In a nonnegative directed adjacency matrix whose positive entries are noiseless angular offsets
`noiselessOffset θ i j`, every active directed 3-cycle `(i, j, q) ∈ activeTriangles A` has modular
angle sum `0`. -/
theorem noiseless_three_cycle_consistency {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hnoiseless : ∀ i j : Fin n, 0 < A i j → A i j = noiselessOffset θ i j)
    {t : Fin n × Fin n × Fin n} (ht : t ∈ activeTriangles A) :
    modTwoPi (A t.1 t.2.1 + A t.2.1 t.2.2 + A t.2.2 t.1) = 0 := by
  rw [mem_activeTriangles_iff] at ht
  obtain ⟨h1, h2, h3⟩ := pos_triple_of_mul_pos (hnonneg _ _) (hnonneg _ _) (hnonneg _ _) ht
  rw [hnoiseless _ _ h1, hnoiseless _ _ h2, hnoiseless _ _ h3,
    noiselessOffset_def, noiselessOffset_def, noiselessOffset_def, modTwoPi_add_three]
  ring_nf; exact modTwoPi_zero

/-- For noiseless nonnegative offset observations, `cycleInconsistencyLevel A = 0`. -/
theorem noiseless_cycleInconsistencyLevel_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {θ : Fin n → ℝ} (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hnoiseless : ∀ i j : Fin n, 0 < A i j → A i j = noiselessOffset θ i j) :
    cycleInconsistencyLevel A = 0 := by
  rw [cycleInconsistencyLevel_def,
    Finset.sum_eq_zero fun t ht ↦ noiseless_three_cycle_consistency hnonneg hnoiseless ht, zero_div]

/-- For `k = 1`, `kUpsetLoss` reduces identically to `upsetLoss` on the single angle column. -/
theorem kUpsetLoss_fin1_eq_upsetLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin 1) ℝ) :
    kUpsetLoss A r = upsetLoss A (fun i ↦ r i 0) := by
  rw [kUpsetLoss_def, upsetLoss_def]; congr 2; ext i j; rw [kResidualMatrix_apply]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun l _ ↦ by
    rw [Fin.eq_zero l, kGroupResidualMatrix_apply])
  have hle := Finset.inf'_le (fun l : Fin 1 ↦ kGroupResidualMatrix A r l i j) (Finset.mem_univ 0)
  rwa [kGroupResidualMatrix_apply] at hle

/-- For `k = 1`, `kAngularMSE` reduces identically to `angularMSE` on the single angle column. -/
theorem kAngularMSE_fin1_eq_angularMSE {n : ℕ} (r R : Matrix (Fin n) (Fin 1) ℝ) :
    kAngularMSE r R = angularMSE (fun i ↦ r i 0) (fun i ↦ R i 0) := by
  rw [kAngularMSE_def, Nat.cast_one, div_one]
  have hconst : ∀ σ : Equiv.Perm (Fin 1),
      (∑ l : Fin 1, angularMSE (fun i ↦ r i (σ l)) (fun i ↦ R i l)) =
        angularMSE (fun i ↦ r i 0) (fun i ↦ R i 0) := fun σ ↦ by
    rw [Fin.sum_univ_one, Fin.eq_zero (σ 0)]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun σ _ ↦ by rw [hconst σ])
  have hle := Finset.inf'_le
    (fun σ : Equiv.Perm (Fin 1) ↦ ∑ l : Fin 1, angularMSE (fun i ↦ r i (σ l)) (fun i ↦ R i l))
    (Finset.mem_univ 1)
  rwa [hconst 1] at hle

private lemma residualMatrix_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (i j : Fin n) : 0 ≤ residualMatrix A r i j := by
  by_cases h : A i j = 0
  · simp [residualMatrix_of_eq_zero r h]
  · rw [residualMatrix_of_ne_zero_eq_circleDist r h]; exact circleDist_nonneg _

private lemma kResidualMatrix_nonneg {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) : 0 ≤ kResidualMatrix A r i j := by
  rw [kResidualMatrix_apply]
  exact Finset.le_inf' _ _ fun l _ ↦ by
    rw [kGroupResidualMatrix_apply]; exact residualMatrix_nonneg A (fun u ↦ r u l) i j

/-- If `A` has nonnegative entries with at least one strictly positive entry, the normalization
denominator `∑_{u,v} A_{u,v} · rawConfidenceMatrix A r u v` is strictly positive. -/
theorem rawConfidenceMatrix_denom_pos {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hpos : ∃ i j : Fin n, 0 < A i j) :
    0 < ∑ u : Fin n, ∑ v : Fin n, A u v * rawConfidenceMatrix A r u v := by
  obtain ⟨i₀, j₀, hij₀⟩ := hpos
  have hterm_nn : ∀ u v : Fin n, 0 ≤ A u v * rawConfidenceMatrix A r u v := fun u v ↦ by
    by_cases huv : A u v = 0
    · simp [huv]
    · rw [rawConfidenceMatrix_of_ne_zero r huv]
      have hres := kResidualMatrix_nonneg A r u v; exact mul_nonneg (hnonneg u v) (by positivity)
  refine Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nn u v)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun v _ ↦ hterm_nn i₀ v) ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  rw [rawConfidenceMatrix_of_ne_zero r hij₀.ne']
  have hres := kResidualMatrix_nonneg A r i₀ j₀; exact mul_pos hij₀ (by positivity)

/-- Confidence normalization preserves the total edge weight:
`∑_{i,j} reweightedAdj A r i j = ∑_{u,v} A u v`. -/
theorem sum_reweightedAdj_eq_sum {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    (r : Matrix (Fin n) (Fin k) ℝ) (hnonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hpos : ∃ i j : Fin n, 0 < A i j) :
    (∑ i : Fin n, ∑ j : Fin n, reweightedAdj A r i j) = ∑ u : Fin n, ∑ v : Fin n, A u v := by
  have hden := rawConfidenceMatrix_denom_pos r hnonneg hpos
  simp only [reweightedAdj_apply, normConfidenceMatrix_apply, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_cancel₀ _ hden.ne'

/-- Under `IsOneSidedAdjacency A`, the symmetric edge-group assignment `edgeGroupAssign A r i j`
attains the pointwise minimum residual `kResidualMatrix A r i j` at every entry `(i, j)`. -/
theorem edgeGroupAssign_attains_min_of_oneSided {n k : ℕ} [NeZero k]
    {A : Matrix (Fin n) (Fin n) ℝ} (hOne : IsOneSidedAdjacency A)
    (r : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    kGroupResidualMatrix A r (edgeGroupAssign A r i j) i j = kResidualMatrix A r i j := by
  by_cases hij : A i j = 0
  · rw [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ hij, kResidualMatrix_apply]
    refine (le_antisymm ?_ (Finset.le_inf' _ _ fun l _ ↦ by
      simp [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ hij])).symm
    exact (Finset.inf'_le (fun l : Fin k ↦ kGroupResidualMatrix A r l i j)
      (Finset.mem_univ 0)).trans_eq
      (by simp [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ hij])
  · have hji : A j i = 0 := ((isOneSidedAdjacency_iff.mp hOne).2 i j).resolve_left hij
    rw [kResidualMatrix_apply]
    refine le_antisymm (Finset.le_inf' _ _ fun l _ ↦ ?_) (Finset.inf'_le _ (Finset.mem_univ _))
    simpa [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ hji] using
      edgeGroupAssign_score_le A r i j l

/-- Distinct estimated edge groups `l₁ ≠ l₂` have disjoint support in `groupReweightedAdj`. -/
theorem groupReweightedAdj_disjoint {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) {l₁ l₂ : Fin k} (hl : l₁ ≠ l₂) (i j : Fin n) :
    groupReweightedAdj A r l₁ i j = 0 ∨ groupReweightedAdj A r l₂ i j = 0 := by
  rw [groupReweightedAdj_apply, groupReweightedAdj_apply]
  by_cases h : edgeGroupAssign A r i j = l₁
  · right; have hne : edgeGroupAssign A r i j ≠ l₂ := fun h2 ↦ hl (h.symm.trans h2); simp [hne]
  · left; simp [h]

/-- The group-partitioned denoised adjacency matrices sum to `reweightedSkewAdj A r`. -/
theorem sum_groupReweightedAdj_eq {n k : ℕ} [NeZero k] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin n) (Fin k) ℝ) :
    ∑ l : Fin k, groupReweightedAdj A r l = reweightedSkewAdj A r := by
  ext i j; simp [Matrix.sum_apply, groupReweightedAdj_apply]

private lemma modTwoPi_neg_of_pos_local {x : ℝ} (hx : 0 < modTwoPi x) :
    modTwoPi (-x) = 2 * Real.pi - modTwoPi x := by
  have hlt := modTwoPi_lt_two_pi x
  have hself := modTwoPi_eq_self (x := 2 * Real.pi - modTwoPi x) ⟨by linarith, by linarith⟩
  rw [← hself, modTwoPi_eq_iff_exists_int]
  refine ⟨toIcoDiv Real.two_pi_pos 0 x + 1, ?_⟩
  have hsub := self_sub_modTwoPi_eq x; push_cast; linarith

private lemma circleDist_eq_zero_iff {x : ℝ} : circleDist x = 0 ↔ modTwoPi x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [circleDist_def, h, min_eq_left (modTwoPi_nonneg (-x))]⟩
  rw [circleDist_def] at h
  rcases eq_or_lt_of_le (modTwoPi_nonneg x) with h0 | hpos
  · exact h0.symm
  · rw [modTwoPi_neg_of_pos_local hpos] at h; have hlt := modTwoPi_lt_two_pi x
    rcases le_total (modTwoPi x) (2 * Real.pi - modTwoPi x) with hle | hle
    · rw [min_eq_left hle] at h; linarith
    · rw [min_eq_right hle] at h; linarith

/-- At noiseless ground-truth angles `R` for any offset adjacency matrix `A` whose nonzero edges
each arise from some group column of `R`, both `kUpsetLoss A R = 0` and `cycleLoss A R = 0`. -/
theorem noiseless_upset_and_cycle_loss_zero {n k : ℕ} [NeZero k] {A : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin k) ℝ} (hOff : IsOffsetAdjacency A)
    (hNoiseless : ∀ i j : Fin n, A i j ≠ 0 → ∃ l : Fin k, A i j = noiselessOffset (R · l) i j) :
    kUpsetLoss A R = 0 ∧ cycleLoss A R = 0 := by
  rcases isOffsetAdjacency_iff.mp hOff with ⟨hOne, hIco⟩
  have hkres_zero : ∀ i j : Fin n, kResidualMatrix A R i j = 0 := fun i j ↦ by
    refine le_antisymm ?_ (kResidualMatrix_nonneg A R i j)
    by_cases hij : A i j = 0
    · rw [kResidualMatrix_apply]
      exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq
        (by simp [kGroupResidualMatrix_apply, residualMatrix_of_eq_zero _ hij])
    · obtain ⟨l, hl⟩ := hNoiseless i j hij; rw [kResidualMatrix_apply]
      refine (Finset.inf'_le _ (Finset.mem_univ l)).trans_eq ?_
      rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ hij, hl,
        noiselessOffset_def, circleDist_eq_zero_iff, modTwoPi_sub_modTwoPi_right, sub_self,
        modTwoPi_zero]
  have hupset : kUpsetLoss A R = 0 := by
    rw [kUpsetLoss_def, show kResidualMatrix A R = 0 by ext i j; exact hkres_zero i j,
      norm_zero, zero_div]
  have hraw : ∀ u v : Fin n, A u v * rawConfidenceMatrix A R u v = A u v := fun u v ↦ by
    by_cases huv : A u v = 0
    · simp [huv]
    · rw [rawConfidenceMatrix_of_ne_zero R huv, hkres_zero u v, add_zero, div_one, mul_one]
  have hrew : reweightedAdj A R = A := by
    ext i j; rw [reweightedAdj_apply, normConfidenceMatrix_apply]; simp_rw [hraw]
    by_cases hsum : (∑ u : Fin n, ∑ v : Fin n, A u v) = 0
    · have hij0 : A i j = 0 := by
        have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          Finset.sum_nonneg fun v _ ↦ (hIco u v).1).mp hsum i (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ (hIco i v).1).mp hrow j
          (Finset.mem_univ j)
      simp [hij0]
    · rw [div_self hsum, mul_one, hraw i j]
  have hassign_offset : ∀ i j : Fin n, A i j ≠ 0 →
      A i j = noiselessOffset (fun u ↦ R u (edgeGroupAssign A R i j)) i j := fun i j hij ↦ by
    let l : Fin k := edgeGroupAssign A R i j
    have h0 : kGroupResidualMatrix A R l i j = 0 := by
      rw [edgeGroupAssign_attains_min_of_oneSided hOne R i j, hkres_zero i j]
    rw [kGroupResidualMatrix_apply, residualMatrix_of_ne_zero_eq_circleDist _ hij,
      circleDist_eq_zero_iff, ← modTwoPi_zero, modTwoPi_eq_iff_exists_int] at h0
    obtain ⟨m, hm⟩ := h0
    rw [noiselessOffset_def, show modTwoPi (R i l - R j l) = modTwoPi (A i j) from
      modTwoPi_eq_iff_exists_int.mpr ⟨m, by linarith⟩, modTwoPi_eq_self (hIco i j)]
  have hgrp_cycle : ∀ l : Fin k, groupCycleLoss A R l = 0 := fun l ↦ by
    have hnn : ∀ i j : Fin n, 0 ≤ groupReweightedAdj A R l i j := fun i j ↦ by
      rw [groupReweightedAdj_apply]
      split_ifs
      · rw [reweightedSkewAdj_apply]; exact modTwoPi_nonneg _
      · exact le_rfl
    have hpos_eq : ∀ i j : Fin n, 0 < groupReweightedAdj A R l i j →
        groupReweightedAdj A R l i j = noiselessOffset (fun u ↦ R u l) i j := fun i j hpos ↦ by
      by_cases hgl : edgeGroupAssign A R i j = l
      · simp only [groupReweightedAdj_apply, hgl, ↓reduceIte, reweightedSkewAdj_apply,
          hrew] at hpos ⊢
        by_cases hij : A i j = 0
        · by_cases hji : A j i = 0
          · simp [hij, hji] at hpos
          · have hji_eq := hassign_offset j i hji
            rw [edgeGroupAssign_symm, hgl, noiselessOffset_def] at hji_eq
            rw [hij, zero_sub, hji_eq, ← zero_sub, modTwoPi_sub_modTwoPi_right, zero_sub,
              noiselessOffset_def]; congr 1; ring
        · have hji : A j i = 0 := ((isOneSidedAdjacency_iff.mp hOne).2 i j).resolve_left hij
          rw [hji, sub_zero, modTwoPi_eq_self (hIco i j), ← hgl]
          exact hassign_offset i j hij
      · simp only [groupReweightedAdj_apply, hgl, ↓reduceIte] at hpos
        exact False.elim (lt_irrefl 0 hpos)
    rw [groupCycleLoss_def]
    have hsum0 : ∑ t ∈ groupTriangles A R l, circleDist (triangleAngleSum A R l t) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [groupTriangles_def] at ht
        rw [circleDist_eq_zero_iff, triangleAngleSum_apply]
        exact noiseless_three_cycle_consistency hnn hpos_eq ht
    rw [hsum0, zero_div]
  exact ⟨hupset, by rw [cycleLoss_def, Finset.sum_eq_zero fun l _ ↦ hgrp_cycle l, zero_div]⟩

/-! ### 2. MSE Attainment, Shift/Permutation Invariance, Chordal SVD Identity, and ANE -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The phase-invariant angular MSE infimum over `θ₀ ∈ [0, 2π)` is attained at some
`θ₀ ∈ Set.Ico 0 (2 * Real.pi)`. -/
theorem angularMSE_attained {n : ℕ} (r R : Fin n → ℝ) :
    ∃ θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      angularMSE r R = ∑ i : Fin n, circleDist (r i + θ₀ - R i) ^ 2 := by
  let φ : ℝ → ℝ := fun θ₀ ↦ ∑ i : Fin n, circleDist (r i + θ₀ - R i) ^ 2
  have hcont : Continuous φ := continuous_sum_finset Finset.univ fun i _ ↦
    (lipschitzWith_one_circleDist.continuous.comp
      ((continuous_const.add continuous_id).sub continuous_const)).pow 2
  have hper : φ (2 * Real.pi) = φ 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [show r i + 2 * Real.pi - R i = (r i + 0 - R i) + (1 : ℤ) * (2 * Real.pi) by
      push_cast; ring, circleDist_periodic]
  obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le) hcont.continuousOn
  let θ₀ : ℝ := if θ₁ = 2 * Real.pi then 0 else θ₁
  have hθ₀_mem : θ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    by_cases h : θ₁ = 2 * Real.pi
    · simp only [θ₀, h, ↓reduceIte, Set.mem_Ico]; exact ⟨le_rfl, Real.two_pi_pos⟩
    · simp only [θ₀, h, ↓reduceIte]; exact ⟨hθ₁_mem.1, lt_of_le_of_ne hθ₁_mem.2 h⟩
  have hφ_eq : φ θ₀ = φ θ₁ := by by_cases h : θ₁ = 2 * Real.pi <;> simp [θ₀, h, hper]
  refine ⟨θ₀, hθ₀_mem, ?_⟩; rw [angularMSE_def]
  refine IsLeast.csInf_eq ⟨⟨θ₀, hθ₀_mem, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩; change φ θ₀ ≤ φ θ; rw [hφ_eq]; exact hθ₁_min (Set.Ico_subset_Icc_self hθ)

private lemma angularMSE_image_shift_subset {n : ℕ} (r R : Fin n → ℝ) (c : ℝ) :
    ((fun θ₀ : ℝ ↦ ∑ i : Fin n, circleDist ((r i + c) + θ₀ - R i) ^ 2) ''
      Set.Ico (0 : ℝ) (2 * Real.pi)) ⊆
      (fun θ₀ : ℝ ↦ ∑ i : Fin n, circleDist (r i + θ₀ - R i) ^ 2) ''
        Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rintro _ ⟨θ₀, _, rfl⟩
  refine ⟨modTwoPi (θ₀ + c), modTwoPi_mem_Ico _, Finset.sum_congr rfl fun i _ ↦ ?_⟩
  rw [show (r i + c) + θ₀ - R i = (r i + modTwoPi (θ₀ + c) - R i) +
    (toIcoDiv Real.two_pi_pos 0 (θ₀ + c) : ℤ) * (2 * Real.pi) by
      linarith [self_sub_modTwoPi_eq (θ₀ + c)], circleDist_periodic]

/-- Global additive phase shift invariance of `angularMSE`. -/
theorem angularMSE_shift_invariant {n : ℕ} (r R : Fin n → ℝ) (c : ℝ) :
    angularMSE (fun i ↦ r i + c) R = angularMSE r R := by
  rw [angularMSE_def, angularMSE_def]; congr 1
  refine Set.Subset.antisymm (angularMSE_image_shift_subset r R c) ?_
  simpa [add_neg_cancel_right] using angularMSE_image_shift_subset (fun i ↦ r i + c) R (-c)

/-- Invariance of `kAngularMSE` under column permutations `τ : Equiv.Perm (Fin k)`. -/
theorem kAngularMSE_perm_invariant {n k : ℕ} (r R : Matrix (Fin n) (Fin k) ℝ)
    (τ : Equiv.Perm (Fin k)) :
    kAngularMSE (fun i l ↦ r i (τ l)) R = kAngularMSE r R := by
  change kAngularMSE (Matrix.of fun i l ↦ r i (τ l)) R = kAngularMSE r R
  rw [kAngularMSE_def, kAngularMSE_def]; congr 1
  refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ ?_) (Finset.le_inf' _ _ fun σ _ ↦ ?_)
  · exact (Finset.inf'_le
      (fun π : Equiv.Perm (Fin k) ↦ ∑ l : Fin k, angularMSE (fun i ↦ r i (τ (π l))) (R · l))
      (Finset.mem_univ (τ⁻¹ * σ))).trans_eq (by simp [Equiv.Perm.mul_apply])
  · exact (Finset.inf'_le
      (fun π : Equiv.Perm (Fin k) ↦ ∑ l : Fin k, angularMSE (fun i ↦ r i (π l)) (R · l))
      (Finset.mem_univ (τ * σ))).trans_eq (by simp [Equiv.Perm.mul_apply])

private lemma rot2D_transpose_mul_rot2D (α β : ℝ) :
    (rot2D α)ᵀ * rot2D β = rot2D (β - α) := by
  ext u v; fin_cases u <;> fin_cases v <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

private lemma alignmentMatrix_eq_of {n : ℕ} (r R : Fin n → ℝ) :
    alignmentMatrix r R =
      Matrix.of
        ![![(∑ i : Fin n, Real.cos (r i - R i)) / (n : ℝ),
            -((∑ i : Fin n, Real.sin (r i - R i)) / (n : ℝ))],
          ![(∑ i : Fin n, Real.sin (r i - R i)) / (n : ℝ),
            (∑ i : Fin n, Real.cos (r i - R i)) / (n : ℝ)]] := by
  rw [alignmentMatrix_def]; simp_rw [rot2D_transpose_mul_rot2D]
  ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.sum_apply, div_eq_inv_mul]

private lemma singularValues_rot_scale (c s : ℝ) (k : Fin 2) :
    (Matrix.toEuclideanLin (Matrix.of ![![c, -s], ![s, c]])).singularValues k =
      Real.sqrt (c ^ 2 + s ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -s], ![s, c]]
  let T := Matrix.toEuclideanLin M
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hgram : Mᴴ * M = (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have heigen : ∀ j : Fin 2, (LinearMap.adjoint T ∘ₗ T) (e j) = (c ^ 2 + s ^ 2) • e j := fun j ↦ by
    have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin Mᴴ :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
    rw [LinearMap.comp_apply, hadj]
    have hmul : Matrix.toEuclideanLin Mᴴ (Matrix.toEuclideanLin M (e j)) =
        Matrix.toEuclideanLin (Mᴴ * M) (e j) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]
    change Matrix.toEuclideanLin Mᴴ (Matrix.toEuclideanLin M (e j)) = (c ^ 2 + s ^ 2) • e j
    rw [hmul, hgram, LinearEquiv.map_smul, LinearMap.smul_apply]
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T e
    antitone_const heigen k
  change T.singularValues k ^ 2 = c ^ 2 + s ^ 2 at hsq
  rw [← Real.sqrt_sq (T.singularValues_nonneg k), hsq]

/-- Closed-form expression for `chordalMSEFromSVD r R` in terms of the empirical trigonometric
moments of `r_i - R_i`. -/
theorem chordalMSEFromSVD_eq_four_sub_four_sqrt {n : ℕ} (r R : Fin n → ℝ) :
    chordalMSEFromSVD r R =
      4 - 4 * Real.sqrt
        (((∑ i : Fin n, Real.cos (r i - R i)) / (n : ℝ)) ^ 2 +
          ((∑ i : Fin n, Real.sin (r i - R i)) / (n : ℝ)) ^ 2) := by
  let c : ℝ := (∑ i : Fin n, Real.cos (r i - R i)) / (n : ℝ)
  let s : ℝ := (∑ i : Fin n, Real.sin (r i - R i)) / (n : ℝ)
  have hM : alignmentMatrix r R = Matrix.of ![![c, -s], ![s, c]] := by
    simpa [c, s] using alignmentMatrix_eq_of r R
  have hsv0 : (Matrix.toEuclideanLin (Matrix.of ![![c, -s], ![s, c]])).singularValues 0 =
      Real.sqrt (c ^ 2 + s ^ 2) := by simpa using singularValues_rot_scale c s 0
  have hsv1 : (Matrix.toEuclideanLin (Matrix.of ![![c, -s], ![s, c]])).singularValues 1 =
      Real.sqrt (c ^ 2 + s ^ 2) := by simpa using singularValues_rot_scale c s 1
  rw [chordalMSEFromSVD_def, hM, hsv0, hsv1]; ring

private lemma frobenius_norm_eq_sqrt_sum_local {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ = Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma frobenius_norm_sq_rot2D_sub (α β : ℝ) :
    ‖rot2D α - rot2D β‖ ^ 2 = 4 - 4 * Real.cos (α - β) := by
  have hnn : 0 ≤ ∑ u : Fin 2, ∑ v : Fin 2, (rot2D α - rot2D β) u v ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _
  rw [frobenius_norm_eq_sqrt_sum_local, Real.sq_sqrt hnn, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.sub_apply, rot2D_zero_zero, rot2D_zero_one, rot2D_one_zero, rot2D_one_one,
    Real.cos_sub]
  linarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]

/-- For `[NeZero n]`, `chordalMSEFromSVD r R` equals the infimum over `θ₀ ∈ [0, 2π)` of the mean
squared Frobenius chordal error `(1 / n) ∑_i ‖rot2D (r_i + θ₀) - rot2D (R_i)‖_F²`. -/
theorem chordalMSEFromSVD_eq_min_chordal {n : ℕ} [NeZero n] (r R : Fin n → ℝ) :
    chordalMSEFromSVD r R =
      sInf ((fun θ₀ : ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ‖rot2D (r i + θ₀) - rot2D (R i)‖ ^ 2) ''
        Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  rw [chordalMSEFromSVD_eq_four_sub_four_sqrt]
  let c : ℝ := (∑ i : Fin n, Real.cos (r i - R i)) / (n : ℝ)
  let s : ℝ := (∑ i : Fin n, Real.sin (r i - R i)) / (n : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : ∀ θ₀ : ℝ,
      (1 / (n : ℝ)) * (∑ i : Fin n, ‖rot2D (r i + θ₀) - rot2D (R i)‖ ^ 2) =
        4 - 4 * (c * Real.cos θ₀ - s * Real.sin θ₀) := fun θ₀ ↦ by
    have hterm : ∀ i : Fin n, ‖rot2D (r i + θ₀) - rot2D (R i)‖ ^ 2 =
        4 - 4 * (Real.cos (r i - R i) * Real.cos θ₀ - Real.sin (r i - R i) * Real.sin θ₀) :=
      fun i ↦ by
        rw [frobenius_norm_sq_rot2D_sub, show r i + θ₀ - R i = (r i - R i) + θ₀ by ring,
          Real.cos_add]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [c, s]; field_simp [hn_ne]
  refine (IsLeast.csInf_eq ⟨?_, ?_⟩).symm
  · by_cases hcs : c = 0 ∧ s = 0
    · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
      dsimp only; rw [hval 0]; simp [c, s, hcs.1, hcs.2]
    · let z : ℂ := ⟨c, s⟩
      have hz : z ≠ 0 := fun h0 ↦ hcs ⟨by simpa [z] using congrArg Complex.re h0,
        by simpa [z] using congrArg Complex.im h0⟩
      let θ₀ : ℝ := modTwoPi (-Complex.arg z)
      refine ⟨θ₀, modTwoPi_mem_Ico _, ?_⟩; dsimp only
      have hθ_eq : θ₀ = -Complex.arg z -
          (toIcoDiv Real.two_pi_pos 0 (-Complex.arg z) : ℤ) * (2 * Real.pi) := by
        dsimp [θ₀]; linarith [self_sub_modTwoPi_eq (-Complex.arg z)]
      have hcos : Real.cos θ₀ = c / ‖z‖ := by
        rw [hθ_eq, Real.cos_sub_int_mul_two_pi, Real.cos_neg, Complex.cos_arg hz]
      have hsin : Real.sin θ₀ = -(s / ‖z‖) := by
        rw [hθ_eq, Real.sin_sub_int_mul_two_pi, Real.sin_neg, Complex.sin_arg]
      have hnorm : ‖z‖ = Real.sqrt (c ^ 2 + s ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
      have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [hval θ₀, hcos, hsin, ← hnorm]
      have hsq : c * (c / ‖z‖) - s * -(s / ‖z‖) = ‖z‖ := by
        have hnsq : c ^ 2 + s ^ 2 = ‖z‖ ^ 2 := by rw [hnorm, Real.sq_sqrt (by positivity)]
        field_simp [hnorm_ne]; linarith
      dsimp [c, s] at hnorm ⊢; rw [hsq]
  · rintro _ ⟨θ₀, _, rfl⟩; dsimp only; rw [hval θ₀]
    have hcs_id : (c * Real.cos θ₀ - s * Real.sin θ₀) ^ 2 +
        (c * Real.sin θ₀ + s * Real.cos θ₀) ^ 2 = c ^ 2 + s ^ 2 := by
      calc (c * Real.cos θ₀ - s * Real.sin θ₀) ^ 2 + (c * Real.sin θ₀ + s * Real.cos θ₀) ^ 2
          = (c ^ 2 + s ^ 2) * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
        _ = c ^ 2 + s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hle : c * Real.cos θ₀ - s * Real.sin θ₀ ≤ Real.sqrt (c ^ 2 + s ^ 2) := by
      rcases le_or_gt (c * Real.cos θ₀ - s * Real.sin θ₀) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c * Real.sin θ₀ + s * Real.cos θ₀)])
    dsimp [c, s] at hle; linarith

/-- For `2 ≤ n`, summing the singular values of `alignmentMatrix r R` over `Finset.range n` agrees
with `chordalMSEFromSVD r R` because all singular values at indices `m ≥ 2` vanish. -/
theorem chordalMSEFromSVD_eq_range_sum {n : ℕ} (hn : 2 ≤ n) (r R : Fin n → ℝ) :
    chordalMSEFromSVD r R =
      4 - 2 * ∑ m ∈ Finset.range n,
        (Matrix.toEuclideanLin (alignmentMatrix r R)).singularValues m := by
  let T := Matrix.toEuclideanLin (alignmentMatrix r R)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hsplit : Finset.range n = Finset.range 2 ∪ Finset.Ico 2 n :=
    (Finset.range_eq_Ico n).trans (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 2) hn).symm
  have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
    rw [Finset.disjoint_left]
    exact fun m hm1 hm2 ↦ absurd (Finset.mem_range.mp hm1) (not_lt.mpr (Finset.mem_Ico.mp hm2).1)
  have htail : ∑ m ∈ Finset.Ico 2 n, T.singularValues m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ T.singularValues_of_finrank_le ?_
    rw [hfin]; exact (Finset.mem_Ico.mp hm).1
  rw [chordalMSEFromSVD_def, hsplit, Finset.sum_union hdisj, htail, add_zero, Finset.sum_range_succ,
    Finset.sum_range_one]

/-- Concrete `n = 2` witness `r = ![π, 0]`, `R = ![0, 0]` in `[0, 2π)^2` showing that the chordal
SVD rotation metric `chordalMSEFromSVD r R` differs strictly from both the geodesic sum
`angularMSE r R` and the per-node geodesic average `angularMSE r R / 2`. -/
theorem exists_chordalMSEFromSVD_ne_angularMSE :
    ∃ r R : Fin 2 → ℝ,
      (∀ i : Fin 2, r i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ i : Fin 2, R i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      chordalMSEFromSVD r R ≠ angularMSE r R ∧
      chordalMSEFromSVD r R ≠ angularMSE r R / (2 : ℝ) := by
  let r : Fin 2 → ℝ := ![Real.pi, 0]
  let R : Fin 2 → ℝ := 0
  have hr : ∀ i : Fin 2, r i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, r, Set.mem_Ico]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, r, Set.mem_Ico]
      exact ⟨le_rfl, Real.two_pi_pos⟩
  have hR : ∀ i : Fin 2, R i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩
  have hchord : chordalMSEFromSVD r R = 4 := by
    rw [chordalMSEFromSVD_eq_four_sub_four_sqrt, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [r, R]
  have hgeo : angularMSE r R = Real.pi ^ 2 / 2 := by
    rw [angularMSE_def]
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · refine ⟨modTwoPi (-Real.pi / 2), modTwoPi_mem_Ico _, ?_⟩
      dsimp only; rw [Fin.sum_univ_two]
      simp only [r, R, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, zero_add]
      have hq := self_sub_modTwoPi_eq (-Real.pi / 2)
      have h1 : Real.pi + modTwoPi (-Real.pi / 2) =
          Real.pi / 2 + (-toIcoDiv Real.two_pi_pos 0 (-Real.pi / 2) : ℤ) * (2 * Real.pi) := by
        push_cast; linarith
      have h2 : modTwoPi (-Real.pi / 2) =
          -Real.pi / 2 + (-toIcoDiv Real.two_pi_pos 0 (-Real.pi / 2) : ℤ) * (2 * Real.pi) := by
        push_cast; linarith
      have hhalf_val : circleDist (Real.pi / 2) = Real.pi / 2 := by
        rw [circleDist_eq_pi_sub_abs,
          modTwoPi_eq_self ⟨by positivity, by linarith [Real.pi_pos]⟩,
          abs_of_pos (by linarith [Real.pi_pos])]
        ring
      rw [h1, circleDist_periodic, h2, circleDist_periodic,
        show -Real.pi / 2 = -(Real.pi / 2) by ring, circleDist_neg, hhalf_val]
      ring
    · rintro y ⟨θ₀, _, rfl⟩
      dsimp only; rw [Fin.sum_univ_two]
      simp only [r, R, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero, zero_add]
      have h1 : circleDist (Real.pi + θ₀) = Real.pi - circleDist θ₀ := by
        rw [circleDist_eq_pi_sub_abs, circleDist_eq_pi_sub_abs]
        rcases lt_or_ge (modTwoPi θ₀) Real.pi with hlt | hge
        · have hmod : modTwoPi (Real.pi + θ₀) = Real.pi + modTwoPi θ₀ := by
            rw [← modTwoPi_add_modTwoPi,
              modTwoPi_eq_self ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
              modTwoPi_eq_self ⟨by linarith [modTwoPi_nonneg θ₀, Real.pi_pos], by linarith⟩]
          rw [hmod, abs_of_nonpos (by linarith [modTwoPi_nonneg θ₀]),
            abs_of_pos (by linarith)]; ring
        · have hlt2 := modTwoPi_lt_two_pi θ₀
          have hmod : modTwoPi (Real.pi + θ₀) = modTwoPi θ₀ - Real.pi := by
            rw [← modTwoPi_add_modTwoPi,
              modTwoPi_eq_self ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
              ← modTwoPi_eq_self (x := modTwoPi θ₀ - Real.pi) ⟨by linarith, by linarith⟩,
              modTwoPi_eq_iff_exists_int]
            exact ⟨-1, by push_cast; ring⟩
          rw [hmod, abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; ring
      rw [h1]
      nlinarith [sq_nonneg (2 * circleDist θ₀ - Real.pi)]
  refine ⟨r, R, hr, hR, ?_, ?_⟩
  · rw [hchord, hgeo]
    have hgt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith
  · rw [hchord, hgeo]
    have hlt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    linarith

/-- Nonnegativity of `averageNormalizedError`. -/
theorem averageNormalizedError_nonneg {n : ℕ} (coords predCoords : Fin n → Fin 2 → ℝ) :
    0 ≤ averageNormalizedError coords predCoords := by
  rw [averageNormalizedError_def]
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact coordinate recovery yields `averageNormalizedError coords coords = 0`. -/
@[simp]
theorem averageNormalizedError_self {n : ℕ} (coords : Fin n → Fin 2 → ℝ) :
    averageNormalizedError coords coords = 0 := by
  simp [averageNormalizedError_def]

/-- When the true coordinates have empirical center of mass `(0, 0)`, `averageNormalizedError`
reduces to the unshifted root-sum-of-squares ratio. -/
theorem averageNormalizedError_of_centered {n : ℕ} {coords : Fin n → Fin 2 → ℝ}
    (predCoords : Fin n → Fin 2 → ℝ)
    (hx₀ : ∑ i : Fin n, coords i 0 = 0) (hy₀ : ∑ i : Fin n, coords i 1 = 0) :
    averageNormalizedError coords predCoords =
      Real.sqrt
          (∑ i : Fin n, ((coords i 0 - predCoords i 0) ^ 2 + (coords i 1 - predCoords i 1) ^ 2)) /
        Real.sqrt (∑ i : Fin n, (coords i 0 ^ 2 + coords i 1 ^ 2)) := by
  simp [averageNormalizedError_def, hx₀, hy₀]

/-- Non-degeneracy guard for the denominator of `averageNormalizedError`: whenever two nodes have
distinct true coordinates (`coords i₁ ≠ coords i₂`), the centering variance denominator is strictly
positive. -/
theorem averageNormalizedError_denom_pos_of_ne {n : ℕ} {coords : Fin n → Fin 2 → ℝ}
    (hne : ∃ i₁ i₂ : Fin n, coords i₁ ≠ coords i₂) :
    0 < Real.sqrt
      (∑ i : Fin n,
        ((coords i 0 - (∑ j : Fin n, coords j 0) / (n : ℝ)) ^ 2 +
          (coords i 1 - (∑ j : Fin n, coords j 1) / (n : ℝ)) ^ 2)) := by
  obtain ⟨i₁, i₂, hdiff⟩ := hne
  refine Real.sqrt_pos.mpr ?_
  by_contra! hle
  have hzero :
      (∑ i : Fin n,
        ((coords i 0 - (∑ j : Fin n, coords j 0) / (n : ℝ)) ^ 2 +
          (coords i 1 - (∑ j : Fin n, coords j 1) / (n : ℝ)) ^ 2)) = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hzero
  have hi₁ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hall i₁ (Finset.mem_univ i₁))
  have hi₂ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hall i₂ (Finset.mem_univ i₂))
  have h10 : coords i₁ 0 - (∑ j : Fin n, coords j 0) / (n : ℝ) = 0 := sq_eq_zero_iff.mp hi₁.1
  have h20 : coords i₂ 0 - (∑ j : Fin n, coords j 0) / (n : ℝ) = 0 := sq_eq_zero_iff.mp hi₂.1
  have h11 : coords i₁ 1 - (∑ j : Fin n, coords j 1) / (n : ℝ) = 0 := sq_eq_zero_iff.mp hi₁.2
  have h21 : coords i₂ 1 - (∑ j : Fin n, coords j 1) / (n : ℝ) = 0 := sq_eq_zero_iff.mp hi₂.2
  apply hdiff
  ext c
  fin_cases c
  · exact (sub_eq_zero.mp h10).trans (sub_eq_zero.mp h20).symm
  · exact (sub_eq_zero.mp h11).trans (sub_eq_zero.mp h21).symm

/-- On non-degenerate true point clouds (`∃ i₁ i₂, coords i₁ ≠ coords i₂`), `averageNormalizedError`
vanishes if and only if `predCoords = coords`. -/
theorem averageNormalizedError_eq_zero_iff {n : ℕ} {coords predCoords : Fin n → Fin 2 → ℝ}
    (hne : ∃ i₁ i₂ : Fin n, coords i₁ ≠ coords i₂) :
    averageNormalizedError coords predCoords = 0 ↔ predCoords = coords := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, averageNormalizedError_self]⟩
  have hden := averageNormalizedError_denom_pos_of_ne hne
  rw [averageNormalizedError_def, div_eq_zero_iff] at h0
  have hnum_sqrt :
      Real.sqrt
        (∑ i : Fin n, ((coords i 0 - predCoords i 0) ^ 2 + (coords i 1 - predCoords i 1) ^ 2)) =
        0 := h0.resolve_right hden.ne'
  have hsum :
      (∑ i : Fin n, ((coords i 0 - predCoords i 0) ^ 2 + (coords i 1 - predCoords i 1) ^ 2)) = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ by positivity)).mp hnum_sqrt
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsum
  ext i c
  have hi := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hall i (Finset.mem_univ i))
  fin_cases c
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi.1)).symm
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi.2)).symm

end Papers.arxiv_2310_05842
