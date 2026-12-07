module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2512_15383.StandardizationStats

/-!
# Order-Statistic Partition and Local-Worst-Case Rescaling

Sample order-statistic partition of the residual and outcome spaces, mean-index characterization,
and closed-form local-worst-case (LWC) rescaling transformation for `arXiv:2512.15383v1` under
standard Lean axioms.

## Main declarations
- `extOrderStat`, `cellLowerBound`, `cellUpperBound`, `residualCell`, `outcomeRegion`: extended
  sample order statistics and half-open residual/outcome partition cells.
- `pairwise_disjoint_residualCell`, `pairwise_disjoint_outcomeRegion`, `iUnion_residualCell_eq`,
  `exists_cell_closure_of_mem_gwcBox`: disjointness, union, and boundary-cell coverage.
- `meanIndex`, `cellLowerBound_meanIndex_le`, `calibMean_lt_extOrderStat_meanIndex`,
  `meanIndex_unique`, `one_le_meanIndex`: calibration mean index $h^*$ and uniqueness.
- `gwcResidualBox`, `lwcPhiSup`, `lwcScaleInf`, `lwcMeanRatioLim`, `lwcPhiClosed`,
  `lwcPhiSup_eq_lwcPhiClosed`, `lwcPhiSup_eq_lwcPhiClosed_of_outcomeRegion`: GWC box, LWC
  transformation $\hat{\Phi}^{\mathrm{lwc}}(t; h)$, and closed-form equivalence.
- `stdMaxScore_le_lwcPhiSup`, `stdMaxScore_le_lwcPhiClosed_of_mem_closure`,
  `calibStd_le_lwcScaleInf`, `lwcScaleInf_meanIndex_eq`, `lwcScaleInf_meanIndex_eq_of_lt_wGwc`,
  `lwcScaleInf_mono_ge_meanIndex`: local dominance and monotonicity of `lwcScaleInf`.

## Source correspondence
- `body.tex:445-473`: `extOrderStat`, `cellLowerBound`,
  `cellUpperBound`, `residualCell`, `outcomeRegion`, `pairwise_disjoint_residualCell`,
  `pairwise_disjoint_outcomeRegion`, `iUnion_residualCell_eq`,
  `exists_cell_closure_of_mem_gwcBox`.
- `body.tex:485-556`,
  `supplementary.tex:469-535`: `gwcResidualBox`, `lwcPhiSup`, `stdMaxScore_le_lwcPhiSup`,
  `stdMaxScore_le_lwcPhiClosed_of_mem_closure`, `lwcScaleInf`, `lwcMeanRatioLim`,
  `tendsto_placeholderMean_div_std_nhdsWithin_Iio`, `tendsto_placeholderMean_div_std_atTop`,
  `lwcPhiClosed`, `lwcPhiSup_eq_lwcPhiClosed`, `lwcPhiSup_eq_lwcPhiClosed_of_outcomeRegion`.
- `body.tex:593`, `supplementary.tex:570-628`: `meanIndex`, `cellLowerBound_meanIndex_le`,
  `calibMean_lt_extOrderStat_meanIndex`, `meanIndex_unique`, `one_le_meanIndex`,
  `calibStd_le_lwcScaleInf`, `lwcScaleInf_meanIndex_eq`, `lwcScaleInf_mono_ge_meanIndex`.

## Formalization Notes
None.
-/

public section
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace Papers.arxiv_2512_15383

section OrderStatisticPartition
variable {X : Type*} {n d : ℕ}

private lemma orderStatistic_mono_idx {α : Type*} [LinearOrder α] (x : Fin n → α) :
    Monotone (fun k : Fin n ↦ TauCeti.orderStatistic k x) := fun _ _ hk ↦ by
  dsimp only; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hk
private lemma orderStatistic_strictMono_idx (x : Fin n → ℝ)
    (hdist : Pairwise fun i₁ i₂ : Fin n ↦ x i₁ ≠ x i₂) :
    StrictMono (fun k : Fin n ↦ TauCeti.orderStatistic k x) := fun _ _ hk ↦ by
  dsimp only; refine lt_of_le_of_ne (orderStatistic_mono_idx x hk.le) fun heq ↦ ?_
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def] at heq
  exact hdist ((Tuple.sort x).injective.ne hk.ne) heq

/-- Extended sample order statistics $E^{(0)}_j = 0$, $E^{(k)}_j$, and $E^{(n+1)}_j = +\infty$. -/
noncomputable def extOrderStat (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 2)) : EReal :=
  if (k : ℕ) = 0 then (0 : EReal)
  else if hk : (k : ℕ) - 1 < n then
    ((TauCeti.orderStatistic ⟨(k : ℕ) - 1, hk⟩ (fun i ↦ eCal i j) : ℝ) : EReal)
  else ⊤
theorem extOrderStat_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 2)) :
    extOrderStat eCal j k = if (k : ℕ) = 0 then (0 : EReal) else if hk : (k : ℕ) - 1 < n then
      ((TauCeti.orderStatistic ⟨(k : ℕ) - 1, hk⟩ (fun i ↦ eCal i j) : ℝ) : EReal) else ⊤ := by rfl
@[simp, grind =] theorem extOrderStat_zero (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    extOrderStat eCal j 0 = 0 := by simp [extOrderStat_def]
@[simp, grind =] theorem extOrderStat_last (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    extOrderStat eCal j (Fin.last (n + 1)) = ⊤ := by simp [extOrderStat_def]
theorem extOrderStat_succ_castSucc (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin n) :
    extOrderStat eCal j k.castSucc.succ =
      ((TauCeti.orderStatistic k (fun i ↦ eCal i j) : ℝ) : EReal) := by
  rw [extOrderStat_def]
  have h0 : ((k.castSucc.succ : Fin (n + 2)) : ℕ) ≠ 0 := by simp
  have hk' : ((k.castSucc.succ : Fin (n + 2)) : ℕ) - 1 < n := by simp [k.isLt]
  simp only [h0, ↓reduceIte, hk', ↓reduceDIte]; congr 2

/-- Monotonicity of `extOrderStat` when calibration residuals are non-negative. -/
theorem extOrderStat_mono {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) : Monotone (extOrderStat eCal j) := fun k₁ k₂ hk ↦ by
  have hk_val : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk; rw [extOrderStat_def, extOrderStat_def]; split_ifs
  · exact le_rfl
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, TauCeti.orderStatistic_def]; exact hnonneg _
  · exact le_top
  · omega
  · exact EReal.coe_le_coe_iff.mpr
      (orderStatistic_mono_idx (fun i ↦ eCal i j) (by change (k₁ : ℕ) - 1 ≤ (k₂ : ℕ) - 1; omega))
  · exact le_top
  · omega
  · omega
  · exact le_rfl
/-- Strict monotonicity of `extOrderStat` when calibration residuals are positive and distinct. -/
theorem extOrderStat_strictMono {eCal : Fin n → Fin d → ℝ} {j : Fin d} (hpos : ∀ i, 0 < eCal i j)
    (hdist : Pairwise fun i₁ i₂ : Fin n ↦ eCal i₁ j ≠ eCal i₂ j) :
    StrictMono (extOrderStat eCal j) := fun k₁ k₂ hk ↦ by
  have hk_val : (k₁ : ℕ) < (k₂ : ℕ) := hk; rw [extOrderStat_def, extOrderStat_def]; split_ifs
  · omega
  · rw [← EReal.coe_zero, EReal.coe_lt_coe_iff, TauCeti.orderStatistic_def]; exact hpos _
  · exact EReal.coe_lt_top (0 : ℝ)
  · omega
  · exact EReal.coe_lt_coe_iff.mpr (orderStatistic_strictMono_idx (fun i ↦ eCal i j) hdist
      (by change (k₁ : ℕ) - 1 < (k₂ : ℕ) - 1; omega))
  · exact EReal.coe_lt_top _
  · omega
  · omega
  · have := k₁.isLt; have := k₂.isLt; omega
/-- Finite lower endpoint $E^{(k)}_j \in \mathbb{R}$ for $k \in \{0, \dots, n\}$. -/
noncomputable def cellLowerBound (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 1)) : ℝ :=
  if hk : (k : ℕ) = 0 then 0
  else TauCeti.orderStatistic ⟨(k : ℕ) - 1, by omega⟩ (fun i ↦ eCal i j)
theorem cellLowerBound_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 1)) :
    cellLowerBound eCal j k = if hk : (k : ℕ) = 0 then 0
      else TauCeti.orderStatistic ⟨(k : ℕ) - 1, by omega⟩ (fun i ↦ eCal i j) := by rfl
@[simp, grind =] theorem cellLowerBound_zero (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    cellLowerBound eCal j 0 = 0 := by simp [cellLowerBound_def]
@[simp, grind =] theorem coe_cellLowerBound (eCal : Fin n → Fin d → ℝ) (j : Fin d)
    (k : Fin (n + 1)) :
    ((cellLowerBound eCal j k : ℝ) : EReal) = extOrderStat eCal j k.castSucc := by
  rw [cellLowerBound_def, extOrderStat_def, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
theorem cellLowerBound_succ (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin n) :
    cellLowerBound eCal j k.succ = TauCeti.orderStatistic k (fun i ↦ eCal i j) := by
  rw [cellLowerBound_def]
  have h0 : ((k.succ : Fin (n + 1)) : ℕ) ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero k)
  simp only [h0, ↓reduceDIte]; congr 1
theorem cellLowerBound_nonneg {eCal : Fin n → Fin d → ℝ} {j : Fin d} (hnonneg : ∀ i, 0 ≤ eCal i j)
    (k : Fin (n + 1)) : 0 ≤ cellLowerBound eCal j k := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_zero, coe_cellLowerBound, ← extOrderStat_zero eCal j]
  exact extOrderStat_mono hnonneg (Fin.zero_le _)
theorem cellLowerBound_mono {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) : Monotone (cellLowerBound eCal j) := fun _ _ hk ↦ by
  rw [← EReal.coe_le_coe_iff, coe_cellLowerBound, coe_cellLowerBound]
  exact extOrderStat_mono hnonneg (Fin.castSucc_le_castSucc_iff.mpr hk)
/-- Truncated upper endpoint $U^{h_j}_j = \min\{E^{(h_j)}_j, w_j\}$. -/
noncomputable def cellUpperBound (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (j : Fin d) (k : Fin (n + 1)) : EReal := min (extOrderStat eCal j k.succ) (wGwc j)
theorem cellUpperBound_def (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (j : Fin d) (k : Fin (n + 1)) :
    cellUpperBound eCal wGwc j k = min (extOrderStat eCal j k.succ) (wGwc j) := by rfl
theorem cellUpperBound_mono {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) : Monotone (cellUpperBound eCal wGwc j) := fun _ _ hk ↦
  min_le_min_right (wGwc j) (extOrderStat_mono hnonneg (Fin.succ_le_succ_iff.mpr hk))
/-- Half-open residual partition cell $R^h := \prod_{j=1}^d [E^{(h_j-1)}_j, U^{h_j}_j)$. -/
noncomputable def residualCell (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) : Set (Fin d → ℝ) :=
  {z | ∀ j, cellLowerBound eCal j (h j) ≤ z j ∧ (z j : EReal) < cellUpperBound eCal wGwc j (h j)}
theorem residualCell_def (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) : residualCell eCal wGwc h =
      {z | ∀ j, cellLowerBound eCal j (h j) ≤ z j ∧
        (z j : EReal) < cellUpperBound eCal wGwc j (h j)} := by rfl
@[simp, grind =] theorem mem_residualCell_iff {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    {h : Fin d → Fin (n + 1)} {z : Fin d → ℝ} :
    z ∈ residualCell eCal wGwc h ↔ ∀ j, cellLowerBound eCal j (h j) ≤ z j ∧
      (z j : EReal) < cellUpperBound eCal wGwc j (h j) := by rfl
theorem residualCell_nonempty_iff {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    {h : Fin d → Fin (n + 1)} : (residualCell eCal wGwc h).Nonempty ↔
      ∀ j, (cellLowerBound eCal j (h j) : EReal) < cellUpperBound eCal wGwc j (h j) :=
  ⟨fun ⟨_, hz⟩ j ↦ (EReal.coe_le_coe_iff.mpr (hz j).1).trans_lt (hz j).2,
    fun hlt ↦ ⟨fun j ↦ cellLowerBound eCal j (h j), fun j ↦ ⟨le_rfl, hlt j⟩⟩⟩

/-- Outcome-space partition region $\mathcal{Y}^h := \{y \in \mathbb{R}^d : E(x, y) \in R^h\}$. -/
noncomputable def outcomeRegion (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal) (x : X)
    (h : Fin d → Fin (n + 1)) : Set (Fin d → ℝ) := {y | EFn x y ∈ residualCell eCal wGwc h}
theorem outcomeRegion_def (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal) (x : X) (h : Fin d → Fin (n + 1)) :
    outcomeRegion EFn eCal wGwc x h = {y | EFn x y ∈ residualCell eCal wGwc h} := by rfl
@[simp, grind =] theorem mem_outcomeRegion_iff {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal} {x : X}
    {h : Fin d → Fin (n + 1)} {y : Fin d → ℝ} :
    y ∈ outcomeRegion EFn eCal wGwc x h ↔ EFn x y ∈ residualCell eCal wGwc h := by rfl
theorem residualCell_nonempty_of_outcomeRegion_nonempty {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal} {x : X} {h : Fin d → Fin (n + 1)}
    (hne : (outcomeRegion EFn eCal wGwc x h).Nonempty) : (residualCell eCal wGwc h).Nonempty :=
  let ⟨y, hy⟩ := hne; ⟨EFn x y, hy⟩
private lemma succ_le_castSucc_of_lt {k₁ k₂ : Fin (n + 1)} (hk : k₁ < k₂) :
    k₁.succ ≤ k₂.castSucc := hk
/-- Pairwise disjointness of `residualCell` across distinct multi-indices. -/
theorem pairwise_disjoint_residualCell {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) : Pairwise fun h₁ h₂ : Fin d → Fin (n + 1) ↦
      Disjoint (residualCell eCal wGwc h₁) (residualCell eCal wGwc h₂) := by
  intro h₁ h₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
  rcases Function.ne_iff.mp hne with ⟨j, hj⟩
  have hcontra : ∀ {a b : Fin (n + 1)}, a < b → (z j : EReal) < cellUpperBound eCal wGwc j a →
      cellLowerBound eCal j b ≤ z j → False := by
    intro a b hab ha hb
    have hstep : extOrderStat eCal j a.succ ≤ (cellLowerBound eCal j b : EReal) := by
      rw [coe_cellLowerBound]
      exact extOrderStat_mono (fun i ↦ hnonneg i j) (succ_le_castSucc_of_lt hab)
    exact lt_irrefl _ ((ha.trans_le (min_le_left _ _)).trans_le
      (hstep.trans (EReal.coe_le_coe_iff.mpr hb)))
  exact (lt_or_gt_of_ne hj).elim (fun h ↦ hcontra h (hz₁ j).2 (hz₂ j).1)
    (fun h ↦ hcontra h (hz₂ j).2 (hz₁ j).1)
/-- Pairwise disjointness of `outcomeRegion` across distinct multi-indices. -/
theorem pairwise_disjoint_outcomeRegion (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal} (x : X) (hnonneg : ∀ i j, 0 ≤ eCal i j) :
    Pairwise fun h₁ h₂ : Fin d → Fin (n + 1) ↦
      Disjoint (outcomeRegion EFn eCal wGwc x h₁) (outcomeRegion EFn eCal wGwc x h₂) :=
  fun _ _ hne ↦ (pairwise_disjoint_residualCell hnonneg hne).preimage (EFn x)
private noncomputable def coordCellIdx (eCal : Fin n → Fin d → ℝ) (j : Fin d) (t : ℝ) :
    Fin (n + 1) :=
  let S := (Finset.univ : Finset (Fin (n + 1))).filter fun k ↦ cellLowerBound eCal j k ≤ t
  if hS : S.Nonempty then S.max' hS else 0
private lemma cellLowerBound_coordCellIdx_le {eCal : Fin n → Fin d → ℝ} {j : Fin d} {t : ℝ}
    (ht : 0 ≤ t) : cellLowerBound eCal j (coordCellIdx eCal j t) ≤ t := by
  let S := (Finset.univ : Finset (Fin (n + 1))).filter fun k ↦ cellLowerBound eCal j k ≤ t
  have hS : S.Nonempty := ⟨0, by simp [S, cellLowerBound_zero, ht]⟩
  have heq : coordCellIdx eCal j t = S.max' hS := by simp [coordCellIdx, S, hS]
  exact heq ▸ (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
private lemma lt_extOrderStat_coordCellIdx_succ (eCal : Fin n → Fin d → ℝ) (j : Fin d)
    {t : ℝ} (ht : 0 ≤ t) : (t : EReal) < extOrderStat eCal j (coordCellIdx eCal j t).succ := by
  let S := (Finset.univ : Finset (Fin (n + 1))).filter fun k ↦ cellLowerBound eCal j k ≤ t
  have hS : S.Nonempty := ⟨0, by simp [S, cellLowerBound_zero, ht]⟩
  have heq : coordCellIdx eCal j t = S.max' hS := by simp [coordCellIdx, S, hS]
  rw [heq]; set k := S.max' hS
  by_cases hlast : k = Fin.last n
  · rw [hlast, Fin.succ_last, extOrderStat_last]; exact EReal.coe_lt_top t
  · have hk_lt : (k : ℕ) < n := lt_of_le_of_ne (Fin.le_last k) (Fin.val_ne_of_ne hlast)
    let k' : Fin (n + 1) := ⟨(k : ℕ) + 1, by omega⟩
    have hk'_not_mem : k' ∉ S := fun hm ↦
      not_le_of_gt (show k < k' by change (k : ℕ) < (k : ℕ) + 1; omega) (Finset.le_max' S k' hm)
    have hsucc : k.succ = k'.castSucc := by ext; simp [k']
    rw [hsucc, ← coe_cellLowerBound, EReal.coe_lt_coe_iff]; simpa [S, not_le] using hk'_not_mem
/-- Union of all half-open residual partition cells equals
$\prod_{j=1}^d [0, \omega_j(\hat{Q}^{\mathrm{gwc}}))$. -/
theorem iUnion_residualCell_eq {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) : (⋃ h : Fin d → Fin (n + 1), residualCell eCal wGwc h) =
      {z | ∀ j, 0 ≤ z j ∧ (z j : EReal) < wGwc j} := by
  ext z; simp only [Set.mem_iUnion, mem_residualCell_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, hz⟩ j ↦ ⟨(cellLowerBound_nonneg (fun i ↦ hnonneg i j) (h j)).trans (hz j).1,
    (hz j).2.trans_le (min_le_right _ _)⟩, fun hz ↦ ⟨fun j ↦ coordCellIdx eCal j (z j), fun j ↦
      ⟨cellLowerBound_coordCellIdx_le (hz j).1,
        lt_min (lt_extOrderStat_coordCellIdx_succ eCal j (hz j).1) (hz j).2⟩⟩⟩
private lemma cellLowerBound_ne_of_pos_of_ne {eCal : Fin n → Fin d → ℝ} {j : Fin d} {t : ℝ}
    (ht : 0 < t) (hne : ∀ i, t ≠ eCal i j) (k : Fin (n + 1)) : cellLowerBound eCal j k ≠ t := by
  rw [cellLowerBound_def]; split_ifs with hk
  · exact ht.ne
  · rw [TauCeti.orderStatistic_def]; exact fun h ↦ hne _ h.symm
/-- Every strictly positive vector $z$ in $\prod_{j=1}^d [0, w_j]$ avoiding calibration residuals
lies in the closure of a non-empty cell $R^h$ with $E^{(h_j-1)}_j < z_j \le U^{h_j}_j$. -/
theorem exists_cell_closure_of_mem_gwcBox {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    {z : Fin d → ℝ} (hz_pos : ∀ j, 0 < z j) (hz_ne : ∀ i j, z j ≠ eCal i j)
    (hz_le : ∀ j, (z j : EReal) ≤ wGwc j) :
    ∃ h : Fin d → Fin (n + 1), (residualCell eCal wGwc h).Nonempty ∧
      ∀ j, cellLowerBound eCal j (h j) < z j ∧
        (z j : EReal) ≤ cellUpperBound eCal wGwc j (h j) := by
  let h : Fin d → Fin (n + 1) := fun j ↦ coordCellIdx eCal j (z j)
  have hcell : ∀ j, cellLowerBound eCal j (h j) < z j ∧
      (z j : EReal) ≤ cellUpperBound eCal wGwc j (h j) := fun j ↦
    ⟨lt_of_le_of_ne (cellLowerBound_coordCellIdx_le (hz_pos j).le)
        (cellLowerBound_ne_of_pos_of_ne (hz_pos j) (fun i ↦ hz_ne i j) (h j)),
      le_min (lt_extOrderStat_coordCellIdx_succ eCal j (hz_pos j).le).le (hz_le j)⟩
  exact ⟨h, residualCell_nonempty_iff.mpr fun j ↦
    (EReal.coe_lt_coe_iff.mpr (hcell j).1).trans_le (hcell j).2, hcell⟩
/-- Calibration mean index $h^*_j \in \{0, \dots, n\}$ bracketing $\hat{\mu}_j$. -/
noncomputable def meanIndex (eCal : Fin n → Fin d → ℝ) : Fin d → Fin (n + 1) :=
  fun j ↦ coordCellIdx eCal j (calibMean eCal j)
theorem meanIndex_def (eCal : Fin n → Fin d → ℝ) : meanIndex eCal = fun j ↦
      let S := (Finset.univ : Finset (Fin (n + 1))).filter
        fun k ↦ cellLowerBound eCal j k ≤ calibMean eCal j
      if hS : S.Nonempty then S.max' hS else 0 := by rfl
theorem cellLowerBound_meanIndex_le {eCal : Fin n → Fin d → ℝ}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) (j : Fin d) :
    cellLowerBound eCal j (meanIndex eCal j) ≤ calibMean eCal j :=
  cellLowerBound_coordCellIdx_le (calibMean_nonneg hnonneg j)
theorem calibMean_lt_extOrderStat_meanIndex {eCal : Fin n → Fin d → ℝ}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) (j : Fin d) :
    (calibMean eCal j : EReal) < extOrderStat eCal j (meanIndex eCal j).succ :=
  lt_extOrderStat_coordCellIdx_succ eCal j (calibMean_nonneg hnonneg j)
/-- Uniqueness of `meanIndex` as the sole cell index bracketing `calibMean eCal j`. -/
theorem meanIndex_unique {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j)
    (j : Fin d) (k : Fin (n + 1)) :
    (cellLowerBound eCal j k ≤ calibMean eCal j ∧
      (calibMean eCal j : EReal) < extOrderStat eCal j k.succ) ↔ k = meanIndex eCal j := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun h ↦ h ▸ ⟨cellLowerBound_meanIndex_le hnonneg j,
    calibMean_lt_extOrderStat_meanIndex hnonneg j⟩⟩
  have hord : ∀ {a b : Fin (n + 1)}, a < b → cellLowerBound eCal j b ≤ calibMean eCal j →
      (calibMean eCal j : EReal) < extOrderStat eCal j a.succ → False := by
    intro a b hab hb ha
    have hstep : extOrderStat eCal j a.succ ≤ (cellLowerBound eCal j b : EReal) := by
      rw [coe_cellLowerBound]
      exact extOrderStat_mono (fun i ↦ hnonneg i j) (succ_le_castSucc_of_lt hab)
    exact lt_irrefl _ (ha.trans_le (hstep.trans (EReal.coe_le_coe_iff.mpr hb)))
  rcases lt_trichotomy k (meanIndex eCal j) with hlt | rfl | hgt
  · exact (hord hlt (cellLowerBound_meanIndex_le hnonneg j) hhi).elim
  · rfl
  · exact (hord hgt hlo (calibMean_lt_extOrderStat_meanIndex hnonneg j)).elim
/-- When $n > 1$ and calibration residuals are non-negative and distinct, `1 ≤ meanIndex`. -/
theorem one_le_meanIndex {eCal : Fin n → Fin d → ℝ} (hn : 1 < n) {j : Fin d}
    (hnonneg : ∀ i j', 0 ≤ eCal i j')
    (hdist : Pairwise fun i₁ i₂ : Fin n ↦ eCal i₁ j ≠ eCal i₂ j) :
    1 ≤ (meanIndex eCal j : ℕ) := by
  have hn_ne : NeZero n := ⟨by omega⟩
  let x : Fin n → ℝ := fun i ↦ eCal i j; let m := Finset.univ.inf' Finset.univ_nonempty x
  have hm_le : ∀ i : Fin n, m ≤ x i := fun i ↦ Finset.inf'_le x (Finset.mem_univ i)
  have hex_gt : ∃ i₀ : Fin n, m < x i₀ := by
    by_contra! hall; exact hdist (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)
      ((le_antisymm (hall _) (hm_le _)).trans (le_antisymm (hall _) (hm_le _)).symm)
  rcases hex_gt with ⟨i₀, hi₀⟩
  have hsum_gt : (n : ℝ) * m < ∑ i : Fin n, x i := by
    rw [show (n : ℝ) * m = ∑ _i : Fin n, m by simp [Finset.sum_const, nsmul_eq_mul]]
    exact Finset.sum_lt_sum (fun i _ ↦ hm_le i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hmean_gt : m < calibMean eCal j := by
    rw [calibMean_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr (by linarith)
  by_contra hlt1
  have hm0 : meanIndex eCal j = 0 := Fin.ext (by change (meanIndex eCal j : ℕ) = 0; omega)
  have hhi := calibMean_lt_extOrderStat_meanIndex hnonneg j
  have hsucc0 : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = (0 : Fin n).castSucc.succ := by ext; simp
  rw [hm0, hsucc0, extOrderStat_succ_castSucc, TauCeti.orderStatistic_zero,
    EReal.coe_lt_coe_iff] at hhi
  exact lt_asymm hmean_gt hhi
end OrderStatisticPartition

section LwcRescaling
variable {X : Type*} {n d : ℕ}

/-- Global-worst-case residual box $\mathcal{E}^{\mathrm{gwc}} := \prod_{j=1}^d [0, w_j]$. -/
def gwcResidualBox (wGwc : Fin d → EReal) : Set (Fin d → ℝ) :=
  {z | ∀ j, 0 ≤ z j ∧ (z j : EReal) ≤ wGwc j}
theorem gwcResidualBox_def (wGwc : Fin d → EReal) :
    gwcResidualBox wGwc = {z | ∀ j, 0 ≤ z j ∧ (z j : EReal) ≤ wGwc j} := by rfl
@[simp, grind =] theorem mem_gwcResidualBox_iff {wGwc : Fin d → EReal} {z : Fin d → ℝ} :
    z ∈ gwcResidualBox wGwc ↔ ∀ j, 0 ≤ z j ∧ (z j : EReal) ≤ wGwc j := by rfl

/-- Supremum-based local-worst-case transformation $\hat{\Phi}^{\mathrm{lwc}}(t; h)$. -/
noncomputable def lwcPhiSup [NeZero d] (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    sSup ((fun z : Fin d → ℝ ↦ t j / placeholderStd eCal j (z j)) '' residualCell eCal wGwc h) -
      sInf ((fun z : Fin d → ℝ ↦ placeholderMean eCal j (z j) / placeholderStd eCal j (z j)) ''
        gwcResidualBox wGwc)
theorem lwcPhiSup_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) (t : Fin d → ℝ) : lwcPhiSup eCal wGwc h t =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        sSup ((fun z : Fin d → ℝ ↦ t j / placeholderStd eCal j (z j)) ''
          residualCell eCal wGwc h) -
        sInf ((fun z : Fin d → ℝ ↦ placeholderMean eCal j (z j) / placeholderStd eCal j (z j)) ''
          gwcResidualBox wGwc) := by rfl

private lemma calibStd_le_placeholderStd (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) (z : ℝ) : calibStd eCal j ≤ placeholderStd eCal j z := by
  have hsq : calibStd eCal j ^ 2 ≤ placeholderStd eCal j z ^ 2 := by
    rw [placeholderStd_sq_eq hn]
    linarith [show 0 ≤ (z - calibMean eCal j) ^ 2 / ((n : ℝ) + 1) by positivity]
  exact le_of_sq_le_sq hsq (by rw [placeholderStd_eq_sqrt hn]; exact Real.sqrt_nonneg _)
private lemma placeholderStd_pos_of_calibStd_pos (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {j : Fin d} (hσ : 0 < calibStd eCal j) (z : ℝ) : 0 < placeholderStd eCal j z :=
  hσ.trans_le (calibStd_le_placeholderStd hn eCal j z)
private lemma placeholderMean_nonneg {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ placeholderMean eCal j z := by
  rw [placeholderMean_eq_sum]
  exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ hnonneg i) hz) (by positivity)
/-- Upper-boundedness of the cell supremum in `lwcPhiSup` when $n > 0$ and $\hat{\sigma}_j > 0$. -/
theorem bddAbove_lwcFirstTerm (hn : 0 < n) {eCal : Fin n → Fin d → ℝ} (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) (t : Fin d → ℝ) {j : Fin d} (hσ : 0 < calibStd eCal j) :
    BddAbove ((fun z : Fin d → ℝ ↦ t j / placeholderStd eCal j (z j)) ''
      residualCell eCal wGwc h) := by
  refine ⟨|t j| / calibStd eCal j, fun _ ⟨z, _, hEq⟩ ↦ hEq ▸ ?_⟩
  have hpos := placeholderStd_pos_of_calibStd_pos hn hσ (z j)
  have hle := calibStd_le_placeholderStd hn eCal j (z j)
  exact (le_abs_self _).trans
    (by rw [abs_div, abs_of_pos hpos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hσ hle)
/-- Lower-boundedness of the box infimum in `lwcPhiSup` for non-negative calibration residuals. -/
theorem bddBelow_lwcSecondTerm (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    (wGwc : Fin d → EReal) {j : Fin d} (hnonneg : ∀ i, 0 ≤ eCal i j) :
    BddBelow ((fun z : Fin d → ℝ ↦ placeholderMean eCal j (z j) / placeholderStd eCal j (z j)) ''
      gwcResidualBox wGwc) :=
  ⟨0, fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ div_nonneg (placeholderMean_nonneg hnonneg (hz j).1)
    (by rw [placeholderStd_eq_sqrt hn]; exact Real.sqrt_nonneg _)⟩
/-- Local dominance of `lwcPhiSup` over `stdMaxScore` whenever $z \in R^h$. -/
theorem stdMaxScore_le_lwcPhiSup [NeZero d] (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} {h : Fin d → Fin (n + 1)} {z : Fin d → ℝ}
    (hnonneg : ∀ i j, 0 ≤ eCal i j) (hσ : ∀ j, 0 < calibStd eCal j)
    (hz : z ∈ residualCell eCal wGwc h) (t : Fin d → ℝ) :
    stdMaxScore (fun j ↦ placeholderMean eCal j (z j))
      (fun j ↦ placeholderStd eCal j (z j)) t ≤ lwcPhiSup eCal wGwc h t := by
  have hz_box : z ∈ gwcResidualBox wGwc := fun j ↦
    ⟨(cellLowerBound_nonneg (fun i ↦ hnonneg i j) (h j)).trans (hz j).1,
      ((hz j).2.trans_le (min_le_right _ _)).le⟩
  rw [stdMaxScore_le_iff, lwcPhiSup_def]; intro j
  refine le_trans ?_ (Finset.le_sup' (fun j' ↦
    sSup ((fun w : Fin d → ℝ ↦ t j' / placeholderStd eCal j' (w j')) ''
      residualCell eCal wGwc h) -
    sInf ((fun w : Fin d → ℝ ↦ placeholderMean eCal j' (w j') /
      placeholderStd eCal j' (w j')) '' gwcResidualBox wGwc)) (Finset.mem_univ j))
  rw [sub_div]
  linarith [le_csSup (bddAbove_lwcFirstTerm hn wGwc h t (hσ j)) ⟨z, hz, rfl⟩,
    csInf_le (bddBelow_lwcSecondTerm hn wGwc (fun i ↦ hnonneg i j)) ⟨z, hz_box, rfl⟩]
/-- Closed-form minimum scale $r_j(h_j) := \inf_{z_j \in [E^{(h_j-1)}_j, U^{h_j}_j)}
\hat{\sigma}_j(z_j)$. -/
noncomputable def lwcScaleInf (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (j : Fin d) (k : Fin (n + 1)) : ℝ :=
  if cellLowerBound eCal j k ≤ calibMean eCal j ∧
      (calibMean eCal j : EReal) < cellUpperBound eCal wGwc j k then calibStd eCal j
  else match cellUpperBound eCal wGwc j k with
    | (u : ℝ) => min (placeholderStd eCal j (cellLowerBound eCal j k)) (placeholderStd eCal j u)
    | ⊤ | ⊥ => placeholderStd eCal j (cellLowerBound eCal j k)
theorem lwcScaleInf_def (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (j : Fin d) (k : Fin (n + 1)) :
    lwcScaleInf eCal wGwc j k = if cellLowerBound eCal j k ≤ calibMean eCal j ∧
        (calibMean eCal j : EReal) < cellUpperBound eCal wGwc j k then calibStd eCal j
      else match cellUpperBound eCal wGwc j k with
        | (u : ℝ) =>
          min (placeholderStd eCal j (cellLowerBound eCal j k)) (placeholderStd eCal j u)
        | ⊤ | ⊥ => placeholderStd eCal j (cellLowerBound eCal j k) := by rfl
/-- Boundary limit $\lim_{z_j \uparrow w_j} \hat{\mu}_j(z_j) / \hat{\sigma}_j(z_j)$. -/
noncomputable def lwcMeanRatioLim (eCal : Fin n → Fin d → ℝ) (j : Fin d) (w : EReal) : ℝ :=
  match w with
  | ⊥ => placeholderMean eCal j 0 / placeholderStd eCal j 0
  | (u : ℝ) => placeholderMean eCal j u / placeholderStd eCal j u
  | ⊤ => 1 / √((n : ℝ) + 1)
theorem lwcMeanRatioLim_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (w : EReal) :
    lwcMeanRatioLim eCal j w = match w with
      | ⊥ => placeholderMean eCal j 0 / placeholderStd eCal j 0
      | (u : ℝ) => placeholderMean eCal j u / placeholderStd eCal j u
      | ⊤ => 1 / √((n : ℝ) + 1) := by rfl
private lemma continuous_placeholderStd (hn : 0 < n) (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    Continuous (placeholderStd eCal j) := by
  rw [funext (placeholderStd_eq_sqrt hn eCal j)]; fun_prop
private lemma continuous_placeholderMean (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    Continuous (placeholderMean eCal j) := by
  rw [funext (placeholderMean_eq_sum eCal j)]; fun_prop
/-- Left-hand limit $\lim_{z \uparrow u} \hat{\mu}_j(z) / \hat{\sigma}_j(z)$ at finite $u$. -/
theorem tendsto_placeholderMean_div_std_nhdsWithin_Iio (hn : 0 < n)
    {eCal : Fin n → Fin d → ℝ} {j : Fin d} (hσ : 0 < calibStd eCal j) (u : ℝ) :
    Tendsto (fun z ↦ placeholderMean eCal j z / placeholderStd eCal j z)
      (𝓝[<] u) (𝓝 (lwcMeanRatioLim eCal j (u : EReal))) := by
  rw [lwcMeanRatioLim_def]
  exact (((continuous_placeholderMean eCal j).continuousAt.div
    (continuous_placeholderStd hn eCal j).continuousAt
    (placeholderStd_pos_of_calibStd_pos hn hσ u).ne').tendsto).mono_left nhdsWithin_le_nhds
/-- Limit at $+\infty$: $\lim_{z \to +\infty} \hat{\mu}_j(z)/\hat{\sigma}_j(z) = 1/\sqrt{n+1}$. -/
theorem tendsto_placeholderMean_div_std_atTop (hn : 0 < n)
    (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    Tendsto (fun z ↦ placeholderMean eCal j z / placeholderStd eCal j z)
      atTop (𝓝 (lwcMeanRatioLim eCal j ⊤)) := by
  rw [lwcMeanRatioLim_def]
  let μ := calibMean eCal j; let σ := calibStd eCal j; let N := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun z : ℝ ↦ ((n : ℝ) * μ * z⁻¹ + 1) / N) atTop (𝓝 (1 / N)) := by
    simpa using
      ((hinv.const_mul ((n : ℝ) * μ)).add (tendsto_const_nhds (x := (1 : ℝ)))).div_const N
  have hden : Tendsto (fun z : ℝ ↦ √((1 - μ * z⁻¹) ^ 2 / N + σ ^ 2 * (z⁻¹) ^ 2))
      atTop (𝓝 (√(1 / N))) := by
    have h1 : Tendsto (fun z : ℝ ↦ 1 - μ * z⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul μ)
    simpa using (((h1.pow 2).div_const N).add ((hinv.pow 2).const_mul (σ ^ 2))).sqrt
  have hlim_eq : (1 / N) / √(1 / N) = 1 / √N := by
    rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
    have hsq := Real.mul_self_sqrt hN_pos.le
    field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']; linarith
  have hquot : Tendsto (fun z : ℝ ↦ (((n : ℝ) * μ * z⁻¹ + 1) / N) /
      √((1 - μ * z⁻¹) ^ 2 / N + σ ^ 2 * (z⁻¹) ^ 2)) atTop (𝓝 (1 / √N)) :=
    hlim_eq ▸ hnum.div hden (Real.sqrt_pos.mpr (div_pos one_pos hN_pos)).ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [placeholderMean_eq_calibMean hn, placeholderStd_eq_sqrt hn]; have hz_ne : z ≠ 0 := hz.ne'
  have hsqrt_eq : √((z - μ) ^ 2 / N + σ ^ 2) =
      z * √((1 - μ * z⁻¹) ^ 2 / N + σ ^ 2 * (z⁻¹) ^ 2) := by
    rw [show (z - μ) ^ 2 / N + σ ^ 2 = z ^ 2 * ((1 - μ * z⁻¹) ^ 2 / N + σ ^ 2 * (z⁻¹) ^ 2) by
      field_simp [hz_ne, hN_pos.ne'], Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
  change _ = ((n : ℝ) * μ + z) / N / √((z - μ) ^ 2 / N + σ ^ 2)
  rw [show ((n : ℝ) * μ + z) / N = z * (((n : ℝ) * μ * z⁻¹ + 1) / N) by
    field_simp [hz_ne, hN_pos.ne'], hsqrt_eq, mul_div_mul_left _ _ hz_ne]
/-- Closed-form local-worst-case transformation $\hat{\Phi}^{\mathrm{lwc}}(t; h)$ from Lemma 4. -/
noncomputable def lwcPhiClosed [NeZero d] (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j / lwcScaleInf eCal wGwc j (h j) -
    min (placeholderMean eCal j 0 / placeholderStd eCal j 0) (lwcMeanRatioLim eCal j (wGwc j))
theorem lwcPhiClosed_def [NeZero d] (eCal : Fin n → Fin d → ℝ) (wGwc : Fin d → EReal)
    (h : Fin d → Fin (n + 1)) (t : Fin d → ℝ) :
    lwcPhiClosed eCal wGwc h t = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      t j / lwcScaleInf eCal wGwc j (h j) -
        min (placeholderMean eCal j 0 / placeholderStd eCal j 0)
          (lwcMeanRatioLim eCal j (wGwc j)) := by rfl
private lemma placeholderStd_mono_ge_calibMean (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) {z₁ z₂ : ℝ} (hμ : calibMean eCal j ≤ z₁) (hz : z₁ ≤ z₂) :
    placeholderStd eCal j z₁ ≤ placeholderStd eCal j z₂ := by
  rw [placeholderStd_def, placeholderStd_def]
  refine placeholderStd_le_of_abs_sub_le hn (fun i ↦ eCal i j) ?_
  rw [← calibMean_apply, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
private lemma placeholderStd_anti_le_calibMean (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (j : Fin d) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (hμ : z₂ ≤ calibMean eCal j) :
    placeholderStd eCal j z₂ ≤ placeholderStd eCal j z₁ := by
  rw [placeholderStd_def, placeholderStd_def]
  refine placeholderStd_le_of_abs_sub_le hn (fun i ↦ eCal i j) ?_
  rw [← calibMean_apply, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
private lemma lwcScaleInf_le_placeholderStd_of_mem_Icc (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (wGwc : Fin d → EReal) (j : Fin d) (k : Fin (n + 1)) {z : ℝ}
    (hlo : cellLowerBound eCal j k ≤ z) (hhi : (z : EReal) ≤ cellUpperBound eCal wGwc j k) :
    lwcScaleInf eCal wGwc j k ≤ placeholderStd eCal j z := by
  rw [lwcScaleInf_def]; split_ifs with hmid
  · exact calibStd_le_placeholderStd hn eCal j z
  · cases h_hi : cellUpperBound eCal wGwc j k with
    | bot => exact (EReal.coe_ne_bot z (le_bot_iff.mp (h_hi ▸ hhi))).elim
    | top =>
      exact placeholderStd_mono_ge_calibMean hn eCal j
        (le_of_not_gt fun hlt ↦ hmid ⟨hlt.le, h_hi ▸ EReal.coe_lt_top _⟩) hlo
    | coe u =>
      have hzu : z ≤ u := EReal.coe_le_coe_iff.mp (h_hi ▸ hhi)
      by_cases hμ_lo : cellLowerBound eCal j k ≤ calibMean eCal j
      · exact (min_le_right _ _).trans (placeholderStd_anti_le_calibMean hn eCal j hzu
          (le_of_not_gt fun hlt ↦ hmid ⟨hμ_lo, h_hi ▸ EReal.coe_lt_coe_iff.mpr hlt⟩))
      · exact (min_le_left _ _).trans
          (placeholderStd_mono_ge_calibMean hn eCal j (le_of_not_ge hμ_lo) hlo)
/-- For any non-empty cell coordinate interval, `lwcScaleInf` is at least `calibStd`. -/
theorem calibStd_le_lwcScaleInf (hn : 0 < n) (eCal : Fin n → Fin d → ℝ)
    (wGwc : Fin d → EReal) (j : Fin d) (k : Fin (n + 1))
    (hlt : (cellLowerBound eCal j k : EReal) < cellUpperBound eCal wGwc j k) :
    calibStd eCal j ≤ lwcScaleInf eCal wGwc j k := by
  rw [lwcScaleInf_def]; split_ifs
  · exact le_rfl
  · cases h_hi : cellUpperBound eCal wGwc j k with
    | bot => exact (EReal.coe_ne_bot _ (le_bot_iff.mp (h_hi ▸ hlt.le))).elim
    | top => exact calibStd_le_placeholderStd hn eCal j _
    | coe _ =>
      exact le_min (calibStd_le_placeholderStd hn eCal j _)
        (calibStd_le_placeholderStd hn eCal j _)
private lemma sSup_firstTerm_eq (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} {h : Fin d → Fin (n + 1)} (hσ : ∀ j, 0 < calibStd eCal j)
    (hne : (residualCell eCal wGwc h).Nonempty) {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) (j : Fin d) :
    sSup ((fun z : Fin d → ℝ ↦ t j / placeholderStd eCal j (z j)) ''
        residualCell eCal wGwc h) = t j / lwcScaleInf eCal wGwc j (h j) := by
  rcases hne with ⟨z₀, hz₀⟩
  have hlt_all := residualCell_nonempty_iff.mp ⟨z₀, hz₀⟩
  have hr_pos := (hσ j).trans_le (calibStd_le_lwcScaleInf hn eCal wGwc j (h j) (hlt_all j))
  refine le_antisymm (csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸
    div_le_div_of_nonneg_left (ht j) hr_pos
      (lwcScaleInf_le_placeholderStd_of_mem_Icc hn eCal wGwc j (h j) (hz j).1 (hz j).2.le)) ?_
  by_contra hgt; push Not at hgt
  let S := ((fun z : Fin d → ℝ ↦ t j / placeholderStd eCal j (z j)) '' residualCell eCal wGwc h)
  have hle_sup : ∀ v : ℝ, cellLowerBound eCal j (h j) ≤ v →
      (v : EReal) < cellUpperBound eCal wGwc j (h j) →
      t j / placeholderStd eCal j v ≤ sSup S := fun v hv_lo hv_hi ↦ by
    refine le_csSup (bddAbove_lwcFirstTerm hn wGwc h t (hσ j))
      ⟨Function.update z₀ j v, fun j' ↦ ?_, by simp⟩
    by_cases hj : j' = j
    · subst hj; simpa using ⟨hv_lo, hv_hi⟩
    · simpa [hj] using hz₀ j'
  by_cases hmid : cellLowerBound eCal j (h j) ≤ calibMean eCal j ∧
      (calibMean eCal j : EReal) < cellUpperBound eCal wGwc j (h j)
  · have hr : lwcScaleInf eCal wGwc j (h j) = calibStd eCal j := by
      rw [lwcScaleInf_def]; exact ite_eq_left_iff.mpr fun hm ↦ (hm hmid).elim
    have hμ_std : placeholderStd eCal j (calibMean eCal j) = calibStd eCal j := by
      rw [placeholderStd_eq_sqrt hn, sub_self, sq, zero_mul, zero_div, zero_add,
        Real.sqrt_sq (calibStd_nonneg eCal j)]
    have hle := hle_sup (calibMean eCal j) hmid.1 hmid.2
    change _ ≤ sSup S at hle; rw [hμ_std, ← hr] at hle; linarith
  · cases h_hi : cellUpperBound eCal wGwc j (h j) with
    | bot => exact EReal.coe_ne_bot _ (le_bot_iff.mp (h_hi ▸ (hlt_all j).le))
    | top =>
      have hr_else : lwcScaleInf eCal wGwc j (h j) =
          placeholderStd eCal j (cellLowerBound eCal j (h j)) := by
        rw [lwcScaleInf_def, ite_eq_right_iff.mpr fun hm ↦ (hmid hm).elim, h_hi]; rfl
      have hle := hle_sup (cellLowerBound eCal j (h j)) le_rfl (hlt_all j)
      change _ ≤ sSup S at hle; rw [← hr_else] at hle; linarith
    | coe u =>
      let lo := cellLowerBound eCal j (h j)
      have hr_else : lwcScaleInf eCal wGwc j (h j) =
          min (placeholderStd eCal j lo) (placeholderStd eCal j u) := by
        rw [lwcScaleInf_def, ite_eq_right_iff.mpr fun hm ↦ (hmid hm).elim, h_hi]; rfl
      have hlo_lt_u : lo < u := EReal.coe_lt_coe_iff.mp (h_hi ▸ hlt_all j)
      rcases min_cases (placeholderStd eCal j lo) (placeholderStd eCal j u) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hle := hle_sup lo le_rfl (hlt_all j)
        change _ ≤ sSup S at hle; rw [← hmin, ← hr_else] at hle; linarith
      · have htend : Tendsto (fun v ↦ t j / placeholderStd eCal j v) (𝓝[<] u)
            (𝓝 (t j / lwcScaleInf eCal wGwc j (h j))) := by
          rw [hr_else, hmin]
          exact ((continuousAt_const.div (continuous_placeholderStd hn eCal j).continuousAt
            (placeholderStd_pos_of_calibStd_pos hn (hσ j) u).ne').tendsto).mono_left
            nhdsWithin_le_nhds
        have hev : ∀ᶠ v in 𝓝[<] u, sSup S < t j / placeholderStd eCal j v ∧ v ∈ Ioo lo u := by
          filter_upwards [htend.eventually (Ioi_mem_nhds hgt), self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds hlo_lt_u)] with v h₁ h₂ h₃ using ⟨h₁, h₃, h₂⟩
        have hne_bot : (𝓝[<] u).NeBot := nhdsLT_neBot u
        rcases hev.exists with ⟨v, hv_gt, hv_in⟩
        have hv_le := hle_sup v hv_in.1.le (h_hi ▸ EReal.coe_lt_coe_iff.mpr hv_in.2)
        change _ ≤ sSup S at hv_le; linarith
private lemma meanRatio_ge_min_endpoints (hn : 0 < n) {eCal : Fin n → Fin d → ℝ} {j : Fin d}
    (hnonneg : ∀ i, 0 ≤ eCal i j) (hσ : 0 < calibStd eCal j) {u z : ℝ} (hz0 : 0 ≤ z)
    (hzu : z ≤ u) : min (placeholderMean eCal j 0 / placeholderStd eCal j 0)
      (placeholderMean eCal j u / placeholderStd eCal j u) ≤
      placeholderMean eCal j z / placeholderStd eCal j z := by
  rcases eq_or_lt_of_le (hz0.trans hzu) with hu0 | hu_pos
  · obtain rfl : z = 0 := by linarith
    exact min_le_left _ _
  · let a : ℝ := z / u; let b : ℝ := (u - z) / u
    have ha : 0 ≤ a := div_nonneg hz0 hu_pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hu_pos.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hu_pos.ne']; ring
    have hz_comb : z = a * u + b * 0 := by dsimp [a, b]; field_simp [hu_pos.ne']; ring
    have hmean_comb : placeholderMean eCal j z =
        a * placeholderMean eCal j u + b * placeholderMean eCal j 0 := by
      rw [placeholderMean_eq_calibMean hn, placeholderMean_eq_calibMean hn,
        placeholderMean_eq_calibMean hn]
      calc ((n : ℝ) * calibMean eCal j + z) / ((n : ℝ) + 1)
          = ((a + b) * ((n : ℝ) * calibMean eCal j) + (a * u + b * 0)) / ((n : ℝ) + 1) := by
            rw [hab, one_mul, hz_comb]
        _ = a * (((n : ℝ) * calibMean eCal j + u) / ((n : ℝ) + 1)) +
              b * (((n : ℝ) * calibMean eCal j + 0) / ((n : ℝ) + 1)) := by ring
    let μ := calibMean eCal j; let σ := calibStd eCal j; let N := (n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    have hstd_le : placeholderStd eCal j z ≤
        a * placeholderStd eCal j u + b * placeholderStd eCal j 0 := by
      refine le_of_sq_le_sq ?_ (add_nonneg
        (mul_nonneg ha (placeholderStd_pos_of_calibStd_pos hn hσ u).le)
        (mul_nonneg hb (placeholderStd_pos_of_calibStd_pos hn hσ 0).le))
      have hcs : ((u - μ) * (0 - μ) / N + σ ^ 2) ^ 2 ≤
          (placeholderStd eCal j u * placeholderStd eCal j 0) ^ 2 := by
        rw [mul_pow, placeholderStd_sq_eq hn, placeholderStd_sq_eq hn]
        change ((u - μ) * (0 - μ) / N + σ ^ 2) ^ 2 ≤
          ((u - μ) ^ 2 / N + σ ^ 2) * ((0 - μ) ^ 2 / N + σ ^ 2)
        linarith [show ((u - μ) ^ 2 / N + σ ^ 2) * ((0 - μ) ^ 2 / N + σ ^ 2) -
          ((u - μ) * (0 - μ) / N + σ ^ 2) ^ 2 = σ ^ 2 * u ^ 2 / N by
            field_simp [hN_pos.ne']; ring, show 0 ≤ σ ^ 2 * u ^ 2 / N by positivity]
      have hcross := (abs_le_of_sq_le_sq' hcs
        (mul_nonneg (placeholderStd_pos_of_calibStd_pos hn hσ u).le
          (placeholderStd_pos_of_calibStd_pos hn hσ 0).le)).2
      have hlin : z - μ = a * (u - μ) + b * (0 - μ) := by
        dsimp [a, b]; field_simp [hu_pos.ne']; ring
      have hsq_z : placeholderStd eCal j z ^ 2 =
          a ^ 2 * placeholderStd eCal j u ^ 2 + b ^ 2 * placeholderStd eCal j 0 ^ 2 +
            2 * a * b * ((u - μ) * (0 - μ) / N + σ ^ 2) := by
        rw [placeholderStd_sq_eq hn, placeholderStd_sq_eq hn, placeholderStd_sq_eq hn]
        calc (z - μ) ^ 2 / N + σ ^ 2
            = (a * (u - μ) + b * (0 - μ)) ^ 2 / N + (a + b) ^ 2 * σ ^ 2 := by
              rw [hlin, hab, one_pow, one_mul]
          _ = a ^ 2 * ((u - μ) ^ 2 / N + σ ^ 2) + b ^ 2 * ((0 - μ) ^ 2 / N + σ ^ 2) +
                2 * a * b * ((u - μ) * (0 - μ) / N + σ ^ 2) := by ring
      linarith [hsq_z, mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2 * a * b by positivity),
        show (a * placeholderStd eCal j u + b * placeholderStd eCal j 0) ^ 2 =
          a ^ 2 * placeholderStd eCal j u ^ 2 + b ^ 2 * placeholderStd eCal j 0 ^ 2 +
            2 * a * b * (placeholderStd eCal j u * placeholderStd eCal j 0) by ring]
    let m := min (placeholderMean eCal j 0 / placeholderStd eCal j 0)
      (placeholderMean eCal j u / placeholderStd eCal j u)
    have hm_nonneg : 0 ≤ m := le_min
      (div_nonneg (placeholderMean_nonneg hnonneg le_rfl)
        (placeholderStd_pos_of_calibStd_pos hn hσ 0).le)
      (div_nonneg (placeholderMean_nonneg hnonneg hu_pos.le)
        (placeholderStd_pos_of_calibStd_pos hn hσ u).le)
    have hm_u : m * placeholderStd eCal j u ≤ placeholderMean eCal j u :=
      (le_div_iff₀ (placeholderStd_pos_of_calibStd_pos hn hσ u)).mp (min_le_right _ _)
    have hm_0 : m * placeholderStd eCal j 0 ≤ placeholderMean eCal j 0 :=
      (le_div_iff₀ (placeholderStd_pos_of_calibStd_pos hn hσ 0)).mp (min_le_left _ _)
    rw [le_div_iff₀ (placeholderStd_pos_of_calibStd_pos hn hσ z)]
    linarith [mul_le_mul_of_nonneg_left hstd_le hm_nonneg,
      mul_le_mul_of_nonneg_left hm_u ha, mul_le_mul_of_nonneg_left hm_0 hb, hmean_comb]
private lemma sInf_secondTerm_eq (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} (hnonneg : ∀ i j, 0 ≤ eCal i j)
    (hσ : ∀ j, 0 < calibStd eCal j) (hw : ∀ j, (0 : EReal) ≤ wGwc j) (j : Fin d) :
    sInf ((fun z : Fin d → ℝ ↦ placeholderMean eCal j (z j) / placeholderStd eCal j (z j)) ''
        gwcResidualBox wGwc) =
      min (placeholderMean eCal j 0 / placeholderStd eCal j 0)
        (lwcMeanRatioLim eCal j (wGwc j)) := by
  let g : ℝ → ℝ := fun v ↦ placeholderMean eCal j v / placeholderStd eCal j v
  let S := ((fun z : Fin d → ℝ ↦ g (z j)) '' gwcResidualBox wGwc)
  have hS_ne : S.Nonempty := ⟨g 0, ⟨fun _ ↦ 0, fun j' ↦ ⟨le_rfl, by simpa using hw j'⟩, rfl⟩⟩
  have hS_bdd : BddBelow S := bddBelow_lwcSecondTerm hn wGwc (fun i ↦ hnonneg i j)
  have hinf_le : ∀ v : ℝ, 0 ≤ v → (v : EReal) ≤ wGwc j → sInf S ≤ g v := fun v hv0 hvw ↦ by
    refine csInf_le hS_bdd ⟨Function.update (fun _ : Fin d ↦ (0 : ℝ)) j v, fun j' ↦ ?_, by simp⟩
    by_cases hj : j' = j
    · subst hj; simpa using ⟨hv0, hvw⟩
    · simpa [hj] using hw j'
  cases h_w : wGwc j with
  | bot => exact (EReal.coe_ne_bot (0 : ℝ) (le_bot_iff.mp (h_w ▸ hw j))).elim
  | coe u =>
    rw [lwcMeanRatioLim_def]
    exact le_antisymm (le_min (hinf_le 0 le_rfl (hw j))
      (hinf_le u (EReal.coe_le_coe_iff.mp (h_w ▸ hw j)) (by rw [h_w])))
      (le_csInf hS_ne fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ meanRatio_ge_min_endpoints hn
        (fun i ↦ hnonneg i j) (hσ j) (hz j).1 (EReal.coe_le_coe_iff.mp (h_w ▸ (hz j).2)))
  | top =>
    have htend := tendsto_placeholderMean_div_std_atTop hn eCal j
    refine le_antisymm (le_min (hinf_le 0 le_rfl (hw j)) ?_)
      (le_csInf hS_ne fun _ ⟨z, hz, hEq⟩ ↦ ?_)
    · by_contra hgt; push Not at hgt
      rcases ((htend.eventually (Iio_mem_nhds hgt)).and (eventually_ge_atTop 0)).exists with
        ⟨v, hv_lt, hv0⟩
      have hv_ge := hinf_le v hv0 (by rw [h_w]; exact le_top)
      change sInf S ≤ g v at hv_ge; linarith
    · subst hEq; by_contra hlt; push Not at hlt
      rcases ((htend.eventually (Ioi_mem_nhds (hlt.trans_le (min_le_right _ _)))).and
        (eventually_ge_atTop (z j))).exists with ⟨u, hu_gt, hzu⟩
      have hge := meanRatio_ge_min_endpoints hn (fun i ↦ hnonneg i j) (hσ j) (hz j).1 hzu
      have hmin_gt : g (z j) < min (g 0) (g u) := lt_min (hlt.trans_le (min_le_left _ _)) hu_gt
      change min (g 0) (g u) ≤ g (z j) at hge; linarith
/-- Closed-form equivalence of `lwcPhiSup` and `lwcPhiClosed` on non-empty cells $R^h$. -/
theorem lwcPhiSup_eq_lwcPhiClosed [NeZero d] (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} {h : Fin d → Fin (n + 1)} (hnonneg : ∀ i j, 0 ≤ eCal i j)
    (hσ : ∀ j, 0 < calibStd eCal j) (hw : ∀ j, (0 : EReal) ≤ wGwc j)
    (hne : (residualCell eCal wGwc h).Nonempty) {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) :
    lwcPhiSup eCal wGwc h t = lwcPhiClosed eCal wGwc h t := by
  rw [lwcPhiSup_def, lwcPhiClosed_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [sSup_firstTerm_eq hn hσ hne ht j, sInf_secondTerm_eq hn hnonneg hσ hw j]
/-- Outcome-region version: if $\mathcal{Y}^h \neq \emptyset$, then `lwcPhiSup` equals
`lwcPhiClosed` on $\mathbb{R}^d_+$. -/
theorem lwcPhiSup_eq_lwcPhiClosed_of_outcomeRegion [NeZero d] (hn : 0 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} {x : X} {h : Fin d → Fin (n + 1)} (hnonneg : ∀ i j, 0 ≤ eCal i j)
    (hσ : ∀ j, 0 < calibStd eCal j) (hw : ∀ j, (0 : EReal) ≤ wGwc j)
    (hne : (outcomeRegion EFn eCal wGwc x h).Nonempty) {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) :
    lwcPhiSup eCal wGwc h t = lwcPhiClosed eCal wGwc h t :=
  lwcPhiSup_eq_lwcPhiClosed hn hnonneg hσ hw
    (residualCell_nonempty_of_outcomeRegion_nonempty hne) ht
/-- Closure-boundary local dominance: if $R^h \neq \emptyset$, $z \in \mathcal{E}^{\mathrm{gwc}}$,
and $E^{(h_j-1)}_j \le z_j \le U^{h_j}_j$ for all $j$, then `lwcPhiClosed` dominates the
standardized coordinatewise maximum score for all $t \in \mathbb{R}^d_+$. -/
theorem stdMaxScore_le_lwcPhiClosed_of_mem_closure [NeZero d] (hn : 0 < n)
    {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal} {h : Fin d → Fin (n + 1)}
    {z : Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (hσ : ∀ j, 0 < calibStd eCal j)
    (hne : (residualCell eCal wGwc h).Nonempty) (hz_box : z ∈ gwcResidualBox wGwc)
    (hz_cl : ∀ j, cellLowerBound eCal j (h j) ≤ z j ∧
      (z j : EReal) ≤ cellUpperBound eCal wGwc j (h j)) {t : Fin d → ℝ} (ht : ∀ j, 0 ≤ t j) :
    stdMaxScore (fun j ↦ placeholderMean eCal j (z j))
      (fun j ↦ placeholderStd eCal j (z j)) t ≤ lwcPhiClosed eCal wGwc h t := by
  have hw : ∀ j, (0 : EReal) ≤ wGwc j := fun j ↦
    (EReal.coe_nonneg.mpr (hz_box j).1).trans (hz_box j).2
  have hlt_all := residualCell_nonempty_iff.mp hne
  rw [stdMaxScore_le_iff, lwcPhiClosed_def]; intro j
  refine le_trans ?_ (Finset.le_sup' (fun j' ↦ t j' / lwcScaleInf eCal wGwc j' (h j') -
    min (placeholderMean eCal j' 0 / placeholderStd eCal j' 0)
      (lwcMeanRatioLim eCal j' (wGwc j'))) (Finset.mem_univ j))
  rw [sub_div]
  have hr_pos := (hσ j).trans_le (calibStd_le_lwcScaleInf hn eCal wGwc j (h j) (hlt_all j))
  have hle2 := sInf_secondTerm_eq hn hnonneg hσ hw j ▸
    csInf_le (bddBelow_lwcSecondTerm hn wGwc (fun i ↦ hnonneg i j)) ⟨z, hz_box, rfl⟩
  linarith [div_le_div_of_nonneg_left (ht j) hr_pos
    (lwcScaleInf_le_placeholderStd_of_mem_Icc hn eCal wGwc j (h j) (hz_cl j).1 (hz_cl j).2)]
/-- At `meanIndex`, `lwcScaleInf` equals `calibStd` when $\hat{\mu}_j < U^{h^*_j}_j$. -/
theorem lwcScaleInf_meanIndex_eq {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    {j : Fin d} (hnonneg : ∀ i j', 0 ≤ eCal i j')
    (hlt : (calibMean eCal j : EReal) < cellUpperBound eCal wGwc j (meanIndex eCal j)) :
    lwcScaleInf eCal wGwc j (meanIndex eCal j) = calibStd eCal j := by
  rw [lwcScaleInf_def]
  exact ite_eq_left_iff.mpr fun hm ↦ (hm ⟨cellLowerBound_meanIndex_le hnonneg j, hlt⟩).elim
/-- At `meanIndex`, `lwcScaleInf` equals `calibStd` whenever $\hat{\mu}_j < w_j$. -/
theorem lwcScaleInf_meanIndex_eq_of_lt_wGwc {eCal : Fin n → Fin d → ℝ} {wGwc : Fin d → EReal}
    {j : Fin d} (hnonneg : ∀ i j', 0 ≤ eCal i j') (hw : (calibMean eCal j : EReal) < wGwc j) :
    lwcScaleInf eCal wGwc j (meanIndex eCal j) = calibStd eCal j :=
  lwcScaleInf_meanIndex_eq hnonneg (lt_min (calibMean_lt_extOrderStat_meanIndex hnonneg j) hw)
/-- Above `meanIndex eCal j`, `lwcScaleInf` is non-decreasing across non-empty cells. -/
theorem lwcScaleInf_mono_ge_meanIndex (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} {j : Fin d} (hnonneg : ∀ i j', 0 ≤ eCal i j')
    {k₁ k₂ : Fin (n + 1)} (hm : meanIndex eCal j ≤ k₁) (hk : k₁ ≤ k₂)
    (hlt₂ : (cellLowerBound eCal j k₂ : EReal) < cellUpperBound eCal wGwc j k₂) :
    lwcScaleInf eCal wGwc j k₁ ≤ lwcScaleInf eCal wGwc j k₂ := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact le_rfl
  · have hμ_lt_lo : ∀ {m : Fin (n + 1)}, meanIndex eCal j < m →
        calibMean eCal j < cellLowerBound eCal j m := fun hm' ↦ by
      rw [← EReal.coe_lt_coe_iff, coe_cellLowerBound]
      exact (calibMean_lt_extOrderStat_meanIndex hnonneg j).trans_le
        (extOrderStat_mono (fun i ↦ hnonneg i j) (succ_le_castSucc_of_lt hm'))
    have hμ_lt_lo₂ := hμ_lt_lo (lt_of_le_of_lt hm hk_lt)
    have hr₂ : lwcScaleInf eCal wGwc j k₂ = placeholderStd eCal j (cellLowerBound eCal j k₂) := by
      rw [lwcScaleInf_def, ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hc.1 hμ_lt_lo₂).elim]
      cases h_hi₂ : cellUpperBound eCal wGwc j k₂ with
      | bot => exact (EReal.coe_ne_bot _ (le_bot_iff.mp (h_hi₂ ▸ hlt₂.le))).elim
      | top => rfl
      | coe u => exact min_eq_left (placeholderStd_mono_ge_calibMean hn eCal j hμ_lt_lo₂.le
          (EReal.coe_lt_coe_iff.mp (h_hi₂ ▸ hlt₂)).le)
    rcases eq_or_lt_of_le hm with h_eq | hm_lt_k₁
    · subst h_eq; rw [hr₂]
      exact lwcScaleInf_meanIndex_eq_of_lt_wGwc hnonneg
        ((EReal.coe_lt_coe_iff.mpr hμ_lt_lo₂).trans (hlt₂.trans_le (min_le_right _ _))) ▸
        calibStd_le_placeholderStd hn eCal j _
    · have hμ_lt_lo₁ := hμ_lt_lo hm_lt_k₁
      have hr₁_le : lwcScaleInf eCal wGwc j k₁ ≤
          placeholderStd eCal j (cellLowerBound eCal j k₁) := by
        rw [lwcScaleInf_def, ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hc.1 hμ_lt_lo₁).elim]
        cases cellUpperBound eCal wGwc j k₁ with
        | bot | top => exact le_rfl
        | coe _ => exact min_le_left _ _
      exact hr₂ ▸ hr₁_le.trans (placeholderStd_mono_ge_calibMean hn eCal j hμ_lt_lo₁.le
        (cellLowerBound_mono (fun i ↦ hnonneg i j) hk))
end LwcRescaling
end Papers.arxiv_2512_15383
