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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2512_15383.LocalWorstCase
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Row-Slice Reduction, Shortcut Search Algorithms, and TSCP Marginal Coverage

Row/surface-slice reduction (Lemma 5), backward and binary shortcut search algorithms, total
local-bound evaluation count, TSCP marginal coverage (Theorem 4), heterogeneous Gaussian
regression joint non-vacuity witness, and positive-measure counterexample to the non-strict
inequality in Lemma 5 (`body.tex:606`) for `arXiv:2512.15383v1` under standard Lean axioms.

## Main declarations

- `rowPoint`, `rowSlice`, `surfaceSlice`, `rectWiseBound_le_rowPoint`,
  `sup_surfaceSlice_rectWiseBound_eq`, `optRowCoord`, `optRowIndex`,
  `rectWiseBound_optRowIndex_pos`, `rectWiseBound_eq_zero_of_gt_optRowIndex`,
  `lwcBoundary_eq_rectWiseBound_optRowIndex`, `sup_rowSlice_rectWiseBound_eq`,
  `rectWiseBound_eq_zero_of_ge_of_ge_meanIndex`: surface and row-slice reduction (Lemma 5).
- `backwardSearch`, `backwardSearchSteps`, `backwardSearchSteps_le`,
  `backwardSearch_eq_optRowIndex`, `binarySearchLoop`, `binarySearch`, `binarySearchSteps`,
  `binarySearchSteps_le`, `binarySearch_eq_optRowIndex`, `tscpShortcutCoord`,
  `tscpShortcutThresholds`, `tscpShortcutSteps`, `tscpShortcutSteps_sum_le`: shortcut search
  algorithms, exactness, and evaluation-complexity bounds.
- `tscpPredSet`, `tscpResPredSet`, `tscpPredSet_subset_gwcPredSet`,
  `tscpResPredSet_subset_gwcPredSet`, `tscp_coverage_ge`, `tscpResPredSet_coverage_ge`: TSCP
  prediction sets and finite-sample marginal coverage (Theorem 4).
- `gaussianNoiseVar`, `gaussianRegMeasure`, `gaussianRegression_joint_witness`,
  `exists_counterexample_lemma5_nonstrict`: heterogeneous Gaussian joint non-vacuity witness and
  positive-measure counterexample to the non-strict condition in `body.tex:606`.

## Source correspondence

- `body.tex:593-610`, `supplementary.tex:537-630`: `rowPoint`, `rowSlice`, `surfaceSlice`,
  `rectWiseBound_le_rowPoint`, `sup_surfaceSlice_rectWiseBound_eq`, `optRowCoord`, `optRowIndex`,
  `rectWiseBound_optRowIndex_pos`, `rectWiseBound_eq_zero_of_gt_optRowIndex`,
  `lwcBoundary_eq_rectWiseBound_optRowIndex`, `sup_rowSlice_rectWiseBound_eq`,
  `rectWiseBound_eq_zero_of_ge_of_ge_meanIndex`.
- `body.tex:612-668`, `supplementary.tex:105-182`:
  `backwardSearch`, `backwardSearchSteps_le`, `backwardSearch_eq_optRowIndex`, `binarySearch`,
  `binarySearchSteps_le`, `binarySearch_eq_optRowIndex`, `tscpShortcutSteps_sum_le`, `tscpPredSet`,
  `tscpResPredSet`, `tscp_coverage_ge`, `tscpResPredSet_coverage_ge`.
- `body.tex:694-707`: `gaussianNoiseVar`, `gaussianRegMeasure`,
  `gaussianRegression_joint_witness`.

## Formalization Notes

- `body.tex:606` states $B^h_j = 0$ for all
  $h \in \mathrm{Row}_j(h^*)$ with $h_j \ge h^{[j]}_j$, which contradicts $B^{h^{[j]}}_j > 0$ at
  $h = h^{[j]}$; witnessed on an open positive-measure set by
  `exists_counterexample_lemma5_nonstrict` and repaired for strict $h_j > h^{[j]}_j$ in
  `rectWiseBound_eq_zero_of_gt_optRowIndex`.
-/

public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Papers.arxiv_2512_15383

section Lemma5Reduction
variable {X : Type*} {d n : ℕ}
/-- Point $h^*(j, k)$ matching `meanIndex eCal` off coordinate $j$ and equal to $k$ at $j$. -/
noncomputable def rowPoint (eCal : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 1)) :
    Fin d → Fin (n + 1) := Function.update (meanIndex eCal) j k
theorem rowPoint_def (e : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 1)) :
    rowPoint e j k = Function.update (meanIndex e) j k := by rfl
@[simp, grind =] theorem rowPoint_apply_self (e : Fin n → Fin d → ℝ) (j : Fin d)
    (k : Fin (n + 1)) : rowPoint e j k j = k := by rw [rowPoint_def, Function.update_self]
@[simp, grind =] theorem rowPoint_apply_ne (e : Fin n → Fin d → ℝ) {j l : Fin d} (hl : l ≠ j)
    (k : Fin (n + 1)) : rowPoint e j k l = meanIndex e l :=
  rowPoint_def e j k ▸ Function.update_of_ne hl _ _
theorem rowPoint_meanIndex_eq (e : Fin n → Fin d → ℝ) (j : Fin d) :
    rowPoint e j (meanIndex e j) = meanIndex e := rowPoint_def e j _ ▸ Function.update_eq_self j _
/-- Coordinate row slice $\mathrm{Row}_j(h^*)$ agreeing with `meanIndex eCal` off $j$. -/
noncomputable def rowSlice (eCal : Fin n → Fin d → ℝ) (j : Fin d) : Finset (Fin d → Fin (n + 1)) :=
  by classical exact Finset.univ.filter fun h ↦ ∀ l, l ≠ j → h l = meanIndex eCal l
theorem rowSlice_def (e : Fin n → Fin d → ℝ) (j : Fin d) : rowSlice e j = by
    classical exact Finset.univ.filter fun h ↦ ∀ l, l ≠ j → h l = meanIndex e l := by rfl
@[simp, grind =] theorem mem_rowSlice_iff {e : Fin n → Fin d → ℝ} {j : Fin d}
    {h : Fin d → Fin (n + 1)} : h ∈ rowSlice e j ↔ ∀ l, l ≠ j → h l = meanIndex e l := by
  classical simp [rowSlice_def]
theorem rowPoint_mem_rowSlice (e : Fin n → Fin d → ℝ) (j : Fin d) (k : Fin (n + 1)) :
    rowPoint e j k ∈ rowSlice e j := mem_rowSlice_iff.mpr fun _ hl ↦ rowPoint_apply_ne e hl k
theorem mem_rowSlice_iff_exists_rowPoint {e : Fin n → Fin d → ℝ} {j : Fin d}
    {h : Fin d → Fin (n + 1)} : h ∈ rowSlice e j ↔ ∃ k, h = rowPoint e j k :=
  ⟨fun hh ↦ ⟨h j, funext fun l ↦ if hl : l = j then hl ▸ (rowPoint_apply_self e l (h l)).symm
    else (mem_rowSlice_iff.mp hh l hl).trans (rowPoint_apply_ne e hl (h j)).symm⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ rowPoint_mem_rowSlice e j k⟩
/-- Coordinate hyperplane slice $\mathrm{Surface}_j(k) = \{h \in [n+1]^d : h_j = k\}$. -/
def surfaceSlice (j : Fin d) (k : Fin (n + 1)) : Finset (Fin d → Fin (n + 1)) := by
  classical exact Finset.univ.filter fun h ↦ h j = k
theorem surfaceSlice_def (j : Fin d) (k : Fin (n + 1)) : surfaceSlice j k = by
    classical exact Finset.univ.filter fun h ↦ h j = k := by rfl
@[simp, grind =] theorem mem_surfaceSlice_iff {j : Fin d} {k : Fin (n + 1)}
    {h : Fin d → Fin (n + 1)} : h ∈ surfaceSlice j k ↔ h j = k := by
  classical simp [surfaceSlice_def]
private lemma lwcLocalThresholds_le_of_scaleInf_le [NeZero d] (hn : 0 < n) {e : Fin n → Fin d → ℝ}
    (hnn : ∀ i l, 0 ≤ e i l) (hσ : ∀ l, 0 < calibStd e l) (α : ℝ) {h₁ h₂ : Fin d → Fin (n + 1)}
    (j : Fin d) (hne₂ : (residualCell e (gwcThresholds e α) h₂).Nonempty)
    (hs : ∀ l, lwcScaleInf e (gwcThresholds e α) l (h₂ l) ≤
      lwcScaleInf e (gwcThresholds e α) l (h₁ l)) :
    lwcLocalThresholds e α h₁ j ≤ lwcLocalThresholds e α h₂ j := by
  simp only [lwcLocalThresholds_apply, lwcLocalQuantile_def]
  refine linkFun_mono hn (calibMean_nonneg hnn j) (hσ j).le (conformalQuantile_mono fun i ↦ ?_)
  simp only [lwcScore_def, lwcPhiClosed_def]
  exact Finset.sup'_le _ _ fun l hl ↦ (sub_le_sub_right (div_le_div_of_nonneg_left (hnn i l)
    ((hσ l).trans_le (calibStd_le_lwcScaleInf hn _ _ _ _ (residualCell_nonempty_iff.mp hne₂ l)))
    (hs l)) _).trans (Finset.le_sup' (fun m ↦ e i m / lwcScaleInf e (gwcThresholds e α) m (h₂ m)
      - min (placeholderMean e m 0 / placeholderStd e m 0)
        (lwcMeanRatioLim e m (gwcThresholds e α m))) hl)
private lemma placeholderStd_mono_le_calibMean (hn : 0 < n) {e : Fin n → Fin d → ℝ} {l : Fin d}
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ calibMean e l) :
    placeholderStd e l b ≤ placeholderStd e l a := by
  rw [placeholderStd_def, placeholderStd_def]; refine placeholderStd_le_of_abs_sub_le hn _ ?_
  rw [← calibMean_apply, abs_of_nonpos (sub_nonpos.mpr hb),
    abs_of_nonpos (sub_nonpos.mpr (hab.trans hb))]; linarith
private lemma lwcScaleInf_meanIndex_le_of_nonempty (hn : 0 < n) {e : Fin n → Fin d → ℝ}
    {wGwc : Fin d → EReal} (hnn : ∀ i l, 0 ≤ e i l) {l : Fin d}
    (hm : (cellLowerBound e l (meanIndex e l) : EReal) < cellUpperBound e wGwc l (meanIndex e l))
    {k : Fin (n + 1)} (hk : (cellLowerBound e l k : EReal) < cellUpperBound e wGwc l k) :
    lwcScaleInf e wGwc l (meanIndex e l) ≤ lwcScaleInf e wGwc l k := by
  by_cases hw : (calibMean e l : EReal) < wGwc l
  · exact (lwcScaleInf_meanIndex_eq_of_lt_wGwc hnn hw).symm ▸ calibStd_le_lwcScaleInf hn _ _ _ _ hk
  push Not at hw; have hcu a : cellUpperBound e wGwc l a ≤ wGwc l :=
    cellUpperBound_def _ _ _ _ ▸ min_le_right _ _
  cases hwg : wGwc l with
  | bot => exact absurd (hwg ▸ hm.trans_le (hcu _)) (not_lt_of_ge bot_le)
  | top => exact absurd (hwg ▸ hw) (not_le_of_gt (EReal.coe_lt_top _))
  | coe w =>
    have hw_le : w ≤ calibMean e l := EReal.coe_le_coe_iff.mp (hwg ▸ hw)
    have hval {a : Fin (n + 1)} {u : ℝ} (ha : cellUpperBound e wGwc l a = (u : EReal))
        (hla : (cellLowerBound e l a : EReal) < cellUpperBound e wGwc l a)
        (hu : u ≤ calibMean e l) : lwcScaleInf e wGwc l a = placeholderStd e l u := by
      rw [lwcScaleInf_def, ha]; split_ifs with hc
      · exact absurd (ha ▸ (hcu a).trans hw) (not_le_of_gt hc.2)
      · exact min_eq_right <| placeholderStd_mono_le_calibMean hn
          (EReal.coe_lt_coe_iff.mp (ha ▸ hla)).le hu
    have hcm : cellUpperBound e wGwc l (meanIndex e l) = (w : EReal) := by
      rw [cellUpperBound_def, hwg]
      exact min_eq_right ((EReal.coe_le_coe_iff.mpr hw_le).trans_lt
        (calibMean_lt_extOrderStat_meanIndex hnn l)).le
    cases hca : cellUpperBound e wGwc l k with
    | bot => exact absurd ((EReal.coe_nonneg.mpr (cellLowerBound_nonneg (fun i ↦ hnn i l)
        k)).trans_lt (hca ▸ hk)) (not_lt_of_ge bot_le)
    | top => exact absurd (hca ▸ hcu k) (hwg ▸ not_le_of_gt (EReal.coe_lt_top _))
    | coe u =>
      have huw : u ≤ w := EReal.coe_le_coe_iff.mp (hwg ▸ hca ▸ hcu k)
      exact (hval hcm hm hw_le).symm ▸ (hval hca hk (huw.trans hw_le)).symm ▸
        placeholderStd_mono_le_calibMean hn huw hw_le
/-- Surface reduction (Lemma 5 Part I). -/
theorem rectWiseBound_le_rowPoint [NeZero d] (hn : 0 < n) {e : Fin n → Fin d → ℝ}
    (hnn : ∀ i l, 0 ≤ e i l) (hσ : ∀ l, 0 < calibStd e l) {α : ℝ}
    (hne : (residualCell e (gwcThresholds e α) (meanIndex e)).Nonempty)
    (h : Fin d → Fin (n + 1)) (j : Fin d) :
    rectWiseBound e α h j ≤ rectWiseBound e α (rowPoint e j (h j)) j := by
  by_cases hne_h : (residualCell e (gwcThresholds e α) h).Nonempty
  · have hne_p : (residualCell e (gwcThresholds e α) (rowPoint e j (h j))).Nonempty := by
      refine residualCell_nonempty_iff.mpr fun l ↦ ?_; rcases eq_or_ne l j with rfl | hl
      · exact (rowPoint_apply_self e l (h l)).symm ▸ residualCell_nonempty_iff.mp hne_h l
      · exact (rowPoint_apply_ne e hl (h j)).symm ▸ residualCell_nonempty_iff.mp hne l
    refine rectWiseBound_mono_of_thresholds_le (rowPoint_apply_self e j (h j)).symm (fun _ ↦ hne_p)
      (lwcLocalThresholds_le_of_scaleInf_le hn hnn hσ α j hne_p fun l ↦ ?_) fun i ↦ hnn i j
    rcases eq_or_ne l j with rfl | hl; · rw [rowPoint_apply_self]
    · rw [rowPoint_apply_ne e hl]; exact lwcScaleInf_meanIndex_le_of_nonempty hn hnn
        (residualCell_nonempty_iff.mp hne l) (residualCell_nonempty_iff.mp hne_h l)
  · exact (rectWiseBound_eq_zero_of_empty (not_nonempty_iff_eq_empty.mp hne_h) j).symm ▸
      rectWiseBound_nonneg (fun i ↦ hnn i j) α _
/-- Surface maximum identity: the supremum of $B^h_j$ over
$\mathrm{Surface}_j(k)$ is attained at `rowPoint eCal j k`. -/
theorem sup_surfaceSlice_rectWiseBound_eq [NeZero d] (hn : 0 < n) {eCal : Fin n → Fin d → ℝ}
    (hnonneg : ∀ i l, 0 ≤ eCal i l) (hσ : ∀ l, 0 < calibStd eCal l) {α : ℝ}
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty)
    (j : Fin d) (k : Fin (n + 1)) : (surfaceSlice j k).sup' ⟨rowPoint eCal j k,
      mem_surfaceSlice_iff.mpr (rowPoint_apply_self eCal j k)⟩ (fun h ↦ rectWiseBound eCal α h j)
      = rectWiseBound eCal α (rowPoint eCal j k) j :=
  le_antisymm (Finset.sup'_le _ _ fun h hh ↦ mem_surfaceSlice_iff.mp hh ▸
    rectWiseBound_le_rowPoint hn hnonneg hσ hne_mean h j) (Finset.le_sup' (fun h ↦
      rectWiseBound eCal α h j) (mem_surfaceSlice_iff.mpr (rowPoint_apply_self eCal j k)))
/-- Strict positivity of `rectWiseBound` at the lowest row point `k = 0` under `ScoreAssumption`
conditions and non-empty mean cell. -/
theorem rectWiseBound_rowPoint_zero_pos [NeZero d] (hn : 1 < n) {e : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < e i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ e i₁ l ≠ e i₂ l)
    (hne : (residualCell e (gwcThresholds e α) (meanIndex e)).Nonempty) (j : Fin d) :
    (0 : EReal) < rectWiseBound e α (rowPoint e j 0) j := by
  have hn0 := Nat.zero_lt_of_lt hn; have : NeZero n := ⟨hn0.ne'⟩
  have hσ := calibStd_pos_of_distinct hn (hdist j); let h0 := rowPoint e j 0
  have hne0 : (residualCell e (gwcThresholds e α) h0).Nonempty := by
    refine residualCell_nonempty_iff.mpr fun l ↦ ?_; rcases eq_or_ne l j with rfl | hl
    · rw [show h0 l = 0 from rowPoint_apply_self e l 0, cellLowerBound_zero, EReal.coe_zero,
        cellUpperBound_def]
      exact lt_min (extOrderStat_zero e l ▸ extOrderStat_strictMono (fun i ↦ hpos i l) (hdist l)
        (by simp)) (((EReal.coe_nonneg.mpr (cellLowerBound_nonneg (fun i ↦ (hpos i l).le)
          _)).trans_lt (residualCell_nonempty_iff.mp hne l)).trans_le (cellUpperBound_def _ _ _ _
            ▸ min_le_right _ _))
    · exact (show h0 l = meanIndex e l from rowPoint_apply_ne e hl 0).symm ▸
        residualCell_nonempty_iff.mp hne l
  have hq_gt : ((-(placeholderMean e j 0) / placeholderStd e j 0 : ℝ) : EReal) <
      lwcLocalQuantile e α h0 := (EReal.coe_lt_coe_iff.mpr ((Finset.lt_inf'_iff
    Finset.univ_nonempty).mpr fun i _ ↦ by
      rw [lwcScore_def, lwcPhiClosed_def, neg_div]
      exact lt_of_lt_of_le (by linarith [div_pos (hpos i j) (hσ.trans_le (calibStd_le_lwcScaleInf
        hn0 _ _ _ _ (residualCell_nonempty_iff.mp hne0 j))), min_le_left (placeholderMean e j 0 /
          placeholderStd e j 0) (lwcMeanRatioLim e j (gwcThresholds e α j))])
        (Finset.le_sup' _ (Finset.mem_univ j)))).trans_le
    (lwcLocalQuantile_def e α h0 ▸ inf_le_conformalQuantile hα hn0 _)
  have hlt0 : (0 : EReal) < lwcLocalThresholds e α h0 j := by
    rw [lwcLocalThresholds_apply]; cases hq : lwcLocalQuantile e α h0 with
    | bot => exact absurd (hq ▸ hq_gt) (not_lt_of_ge bot_le) | top => simp
    | coe c =>
      have hq' := EReal.coe_lt_coe_iff.mp (hq ▸ hq_gt)
      rw [placeholderMean_eq_calibMean hn0, placeholderStd_eq_sqrt hn0] at hq'
      simp only [add_zero, zero_sub, neg_sq] at hq'; rw [linkFun_coe]
      exact linkFunReal_pos_of_gt_neg_zero_ratio hn0 (calibMean_pos hn0 hpos j) hσ hq'
  exact (rectWiseBound_eq_min hne0 (by rwa [show h0 j = 0 from rowPoint_apply_self e j 0,
    cellLowerBound_zero, EReal.coe_zero])).symm ▸ lt_min ((EReal.coe_nonneg.mpr
      (cellLowerBound_nonneg (fun i ↦ (hpos i j).le) _)).trans_lt
        (residualCell_nonempty_iff.mp hne0 j)) hlt0
/-- Monotonicity of row-slice `rectWiseBound` below any coordinate `k₂` where the bound is
strictly positive. -/
theorem rectWiseBound_rowPoint_le_of_lt_of_pos [NeZero d] {eCal : Fin n → Fin d → ℝ}
    (hnonneg : ∀ i l, 0 ≤ eCal i l) (α : ℝ) (j : Fin d) {k₁ k₂ : Fin (n + 1)} (hk : k₁ ≤ k₂)
    (hpos : (0 : EReal) < rectWiseBound eCal α (rowPoint eCal j k₂) j) :
    rectWiseBound eCal α (rowPoint eCal j k₁) j ≤
      rectWiseBound eCal α (rowPoint eCal j k₂) j := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt; · exact le_rfl
  obtain ⟨hne₂, hlt₂⟩ := rectWiseBound_pos_imp hpos
  have hcu₂ := residualCell_nonempty_iff.mp hne₂ j; rw [rowPoint_apply_self] at hlt₂ hcu₂
  have hs : rectWiseBound eCal α (rowPoint eCal j k₁) j ≤ (cellLowerBound eCal j k₂ : EReal) :=
    (rectWiseBound_le_cellUpperBound (fun i ↦ hnonneg i j) α _).trans <| by
      rw [cellUpperBound_def, rowPoint_apply_self, coe_cellLowerBound]
      exact (min_le_left _ _).trans (extOrderStat_mono (fun i ↦ hnonneg i j) hk_lt)
  rw [rectWiseBound_eq_min hne₂ (by simpa using hlt₂), rowPoint_apply_self]
  exact le_min (hs.trans hcu₂.le) (hs.trans hlt₂.le)
/-- Rightmost row coordinate `k` with `rectWiseBound eCal α (rowPoint eCal j k) j > 0`. -/
noncomputable def optRowCoord [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    Fin (n + 1) := by
  classical exact if hS : (Finset.univ.filter fun k : Fin (n + 1) ↦
      (0 : EReal) < rectWiseBound eCal α (rowPoint eCal j k) j).Nonempty
    then Finset.max' _ hS else 0
theorem optRowCoord_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    optRowCoord e α j = by classical exact if hS : (Finset.univ.filter fun k : Fin (n + 1) ↦
      (0 : EReal) < rectWiseBound e α (rowPoint e j k) j).Nonempty then Finset.max' _ hS
        else 0 := by rfl
/-- Optimal row candidate $h^{[j]} \in \mathrm{Row}_j(h^*)$ attaining $\mathcal{L}_j$. -/
noncomputable def optRowIndex [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    Fin d → Fin (n + 1) := rowPoint eCal j (optRowCoord eCal α j)
theorem optRowIndex_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    optRowIndex e α j = rowPoint e j (optRowCoord e α j) := by rfl
@[simp, grind =] theorem optRowIndex_apply_self [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ)
    (j : Fin d) : optRowIndex e α j j = optRowCoord e α j := by rw [optRowIndex_def]; simp
@[simp, grind =] theorem optRowIndex_apply_ne [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ)
    {j l : Fin d} (hl : l ≠ j) : optRowIndex e α j l = meanIndex e l :=
  optRowIndex_def e α j ▸ rowPoint_apply_ne e hl _
theorem optRowIndex_mem_rowSlice [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    optRowIndex e α j ∈ rowSlice e j := rowPoint_mem_rowSlice e j _
private lemma le_optRowCoord_of_pos [NeZero d] {e : Fin n → Fin d → ℝ} {α : ℝ} {j : Fin d}
    {k : Fin (n + 1)} (hk : (0 : EReal) < rectWiseBound e α (rowPoint e j k) j) :
    k ≤ optRowCoord e α j := by
  classical rw [optRowCoord_def]; split_ifs with hS
  exacts [Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
    absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ hS]
/-- Strict positivity of $B^{h^{[j]}}_j$ when $n > 1$, $\alpha \in (0, 1)$, residuals are positive
and distinct, and `meanIndex` has a non-empty cell. -/
theorem rectWiseBound_optRowIndex_pos [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty)
    (j : Fin d) : (0 : EReal) < rectWiseBound eCal α (optRowIndex eCal α j) j := by
  classical rw [optRowIndex_def, optRowCoord_def]; split_ifs with hS
  exacts [(Finset.mem_filter.mp (Finset.max'_mem _ hS)).2, absurd ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, rectWiseBound_rowPoint_zero_pos hn hα hpos hdist hne_mean j⟩⟩ hS]
/-- Repaired strict vanishing property for Lemma 5 (`body.tex:606`): $B^h_j = 0$ for every
$h \in \mathrm{Row}_j(h^*)$ with strict inequality $h_j > h^{[j]}_j$. -/
theorem rectWiseBound_eq_zero_of_gt_optRowIndex [NeZero d] {eCal : Fin n → Fin d → ℝ}
    (hnonneg : ∀ i l, 0 ≤ eCal i l) (α : ℝ) {j : Fin d} {h : Fin d → Fin (n + 1)}
    (hh : h ∈ rowSlice eCal j) (hgt : optRowIndex eCal α j j < h j) :
    rectWiseBound eCal α h j = 0 := by
  obtain ⟨k, rfl⟩ := mem_rowSlice_iff_exists_rowPoint.mp hh
  refine le_antisymm ?_ (rectWiseBound_nonneg (fun i ↦ hnonneg i j) α _); by_contra! hpos
  exact (le_optRowCoord_of_pos hpos).not_gt (by simpa using hgt)
/-- Lemma 5: $\mathcal{L}_j = B^{h^{[j]}}_j$. -/
theorem lwcBoundary_eq_rectWiseBound_optRowIndex [NeZero d] (hn : 1 < n)
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty)
    (j : Fin d) : lwcBoundary eCal α j = rectWiseBound eCal α (optRowIndex eCal α j) j := by
  have hnn i l : 0 ≤ eCal i l := (hpos i l).le
  refine le_antisymm (lwcBoundary_def eCal α j ▸ Finset.sup'_le _ _ fun h _ ↦
    (rectWiseBound_le_rowPoint (Nat.zero_lt_of_lt hn) hnn (fun l ↦ calibStd_pos_of_distinct hn
      (hdist l)) hne_mean h j).trans ((le_or_gt (h j) (optRowCoord eCal α j)).elim
        (fun hle ↦ rectWiseBound_rowPoint_le_of_lt_of_pos hnn α j hle
          (rectWiseBound_optRowIndex_pos hn hα hpos hdist hne_mean j))
        (fun hgt ↦ (rectWiseBound_eq_zero_of_gt_optRowIndex hnn α (rowPoint_mem_rowSlice eCal j
          (h j)) (by simpa using hgt)).symm ▸ rectWiseBound_nonneg (fun i ↦ hnn i j) α _)))
    (rectWiseBound_le_lwcBoundary eCal α _ j)
/-- Outcome-region version of Lemma 5 under $\mathcal{Y}^{h^*} \neq \emptyset$. -/
theorem lwcBoundary_eq_rectWiseBound_optRowIndex_of_outcomeRegion [NeZero d] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l) {x : X}
    (hne_mean : (outcomeRegion EFn eCal (gwcThresholds eCal α) x (meanIndex eCal)).Nonempty)
    (j : Fin d) : lwcBoundary eCal α j = rectWiseBound eCal α (optRowIndex eCal α j) j :=
  lwcBoundary_eq_rectWiseBound_optRowIndex hn hα hpos hdist
    (residualCell_nonempty_of_outcomeRegion_nonempty hne_mean) j
/-- Row-slice supremum identity:
$\mathcal{L}_j = \max_{h \in \mathrm{Row}_j(h^*)} B^h_j$. -/
theorem sup_rowSlice_rectWiseBound_eq [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty)
    (j : Fin d) : lwcBoundary eCal α j = (rowSlice eCal j).sup' ⟨optRowIndex eCal α j,
      optRowIndex_mem_rowSlice eCal α j⟩ (fun h ↦ rectWiseBound eCal α h j) :=
  le_antisymm (lwcBoundary_eq_rectWiseBound_optRowIndex hn hα hpos hdist hne_mean j ▸
      Finset.le_sup' (fun h ↦ rectWiseBound eCal α h j) (optRowIndex_mem_rowSlice eCal α j))
    (Finset.sup'_le _ _ fun h _ ↦ rectWiseBound_le_lwcBoundary eCal α h j)
/-- Lemma 5 Part II (`body.tex:607-608`): monotonicity of zero `rectWiseBound` above $h^*_j$. -/
theorem rectWiseBound_eq_zero_of_ge_of_ge_meanIndex [NeZero d] (hn : 1 < n)
    {eCal : Fin n → Fin d → ℝ} (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l) (α : ℝ) {j : Fin d}
    {m h : Fin d → Fin (n + 1)} (hm_row : m ∈ rowSlice eCal j) (hh_row : h ∈ rowSlice eCal j)
    (hm_ge : meanIndex eCal j ≤ m j) (hm_zero : rectWiseBound eCal α m j = 0)
    (hm_le_h : m j ≤ h j) : rectWiseBound eCal α h j = 0 := by
  have hnn i l : 0 ≤ eCal i l := (hpos i l).le
  rcases eq_or_lt_of_le hm_le_h with hm_eq | hm_lt
  · exact (funext fun l ↦ if hl : l = j then hl ▸ hm_eq.symm else (mem_rowSlice_iff.mp
      hh_row l hl).trans (mem_rowSlice_iff.mp hm_row l hl).symm : h = m) ▸ hm_zero
  refine le_antisymm ?_ (rectWiseBound_nonneg (fun i ↦ hnn i j) α h); by_contra! hpos_h
  obtain ⟨hne_h, hlt_h⟩ := rectWiseBound_pos_imp hpos_h
  have hcu_h := residualCell_nonempty_iff.mp hne_h j
  have hne_m : (residualCell eCal (gwcThresholds eCal α) m).Nonempty := by
    refine residualCell_nonempty_iff.mpr fun l ↦ ?_; rcases eq_or_ne l j with rfl | hl
    · rw [cellUpperBound_def, coe_cellLowerBound]
      have hs := extOrderStat_strictMono (fun i ↦ hpos i l) (hdist l)
        (by simp [Fin.lt_def] : (m l).castSucc < (m l).succ)
      exact lt_min hs (hs.trans ((coe_cellLowerBound eCal l (h l) ▸ extOrderStat_mono
        (fun i ↦ hnn i l) hm_lt : extOrderStat eCal l (m l).succ ≤ _).trans_lt
          (hcu_h.trans_le (cellUpperBound_def _ _ _ _ ▸ min_le_right _ _))))
    · rw [mem_rowSlice_iff.mp hm_row l hl, ← mem_rowSlice_iff.mp hh_row l hl]
      exact residualCell_nonempty_iff.mp hne_h l
  have hlt_m : (cellLowerBound eCal j (m j) : EReal) < lwcLocalThresholds eCal α m j :=
    (EReal.coe_le_coe_iff.mpr (cellLowerBound_mono (fun i ↦ hnn i j) hm_le_h)).trans_lt
      (hlt_h.trans_le (lwcLocalThresholds_le_of_scaleInf_le (Nat.zero_lt_of_lt hn) hnn
        (fun l ↦ calibStd_pos_of_distinct hn (hdist l)) α j hne_m fun l ↦ by
          rcases eq_or_ne l j with rfl | hl
          · exact lwcScaleInf_mono_ge_meanIndex (Nat.zero_lt_of_lt hn) hnn hm_ge hm_le_h hcu_h
          · rw [mem_rowSlice_iff.mp hm_row l hl, mem_rowSlice_iff.mp hh_row l hl]))
  have hlo0 := EReal.coe_nonneg.mpr (cellLowerBound_nonneg (fun i ↦ hnn i j) (m j))
  exact (lt_min (hlo0.trans_lt (residualCell_nonempty_iff.mp hne_m j))
    (hlo0.trans_lt hlt_m)).ne' (rectWiseBound_eq_min hne_m hlt_m ▸ hm_zero)
end Lemma5Reduction
section ShortcutAlgorithmsAndCoverage
variable {Ω X : Type*} [MeasurableSpace Ω] {d n : ℕ}
private noncomputable def backwardSearchRun [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ)
    (j : Fin d) : ℕ → Fin (n + 1) × ℕ
  | 0 => (0, 0)
  | k + 1 => if hk : k + 1 ≤ n then
      if (0 : EReal) < rectWiseBound e α (rowPoint e j ⟨k + 1, by omega⟩) j then
        (⟨k + 1, by omega⟩, 1)
      else let r := backwardSearchRun e α j k; (r.1, r.2 + 1)
    else backwardSearchRun e α j k
/-- Backward shortcut search (Algorithm 3) descending from $h^*_j - 1$. -/
noncomputable def backwardSearch [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    Fin d → Fin (n + 1) :=
  rowPoint eCal j (backwardSearchRun eCal α j ((meanIndex eCal j : ℕ) - 1)).1
/-- Evaluation count of `backwardSearch`. -/
noncomputable def backwardSearchSteps [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    ℕ := (backwardSearchRun eCal α j ((meanIndex eCal j : ℕ) - 1)).2
theorem backwardSearch_mem_rowSlice [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    backwardSearch e α j ∈ rowSlice e j := rowPoint_mem_rowSlice e j _
private lemma backwardSearchRun_steps_le [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    ∀ k : ℕ, (backwardSearchRun e α j k).2 ≤ k
  | 0 => le_rfl
  | k + 1 => by
    dsimp [backwardSearchRun]
    split_ifs <;> have := backwardSearchRun_steps_le e α j k <;> omega
/-- Complexity bound for Algorithm 3: at most $h^*_j \le n$
local-bound evaluations are performed. -/
theorem backwardSearchSteps_le [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    backwardSearchSteps e α j ≤ (meanIndex e j : ℕ) ∧ backwardSearchSteps e α j ≤ n :=
  ⟨(backwardSearchRun_steps_le e α j _).trans (Nat.sub_le _ 1), (backwardSearchRun_steps_le e α
    j _).trans ((Nat.sub_le _ 1).trans (Nat.lt_succ_iff.mp (meanIndex e j).isLt))⟩
private lemma backwardSearchRun_eq_optRowCoord [NeZero d] {e : Fin n → Fin d → ℝ}
    (hnn : ∀ i l, 0 ≤ e i l) (α : ℝ) (j : Fin d)
    (hopt : (0 : EReal) < rectWiseBound e α (optRowIndex e α j) j) :
    ∀ k : ℕ, (optRowCoord e α j : ℕ) ≤ k → (backwardSearchRun e α j k).1 = optRowCoord e α j
  | 0, hk => Fin.ext (by change (0 : ℕ) = (optRowCoord e α j : ℕ); omega)
  | k + 1, hk => by
    dsimp [backwardSearchRun]; split_ifs with hk_le hpos_k
    · exact (eq_or_lt_of_le hk).elim (fun h ↦ Fin.ext h.symm) fun hlt ↦ absurd
        (rectWiseBound_eq_zero_of_gt_optRowIndex hnn α (rowPoint_mem_rowSlice e j _)
          (by rw [optRowIndex_apply_self, rowPoint_apply_self]; exact hlt)) hpos_k.ne'
    · exact (eq_or_lt_of_le hk).elim (fun h ↦ absurd ((Fin.ext h.symm : (⟨k + 1, _⟩ :
        Fin (n + 1)) = optRowCoord e α j) ▸ optRowIndex_def e α j ▸ hopt) hpos_k)
        fun hlt ↦ backwardSearchRun_eq_optRowCoord hnn α j hopt k (Nat.lt_succ_iff.mp hlt)
    · exact backwardSearchRun_eq_optRowCoord hnn α j hopt k
        (by have := (optRowCoord e α j).isLt; omega)
/-- Exactness of Algorithm 3: when $B^{h^*}_j = 0$, backward search
returns $h^{[j]}$. -/
theorem backwardSearch_eq_optRowIndex [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty)
    {j : Fin d} (hzero : rectWiseBound eCal α (meanIndex eCal) j = 0) :
    backwardSearch eCal α j = optRowIndex eCal α j := by
  have hopt := rectWiseBound_optRowIndex_pos hn hα hpos hdist hne_mean j
  exact congrArg (rowPoint eCal j) (backwardSearchRun_eq_optRowCoord (fun i l ↦ (hpos i l).le) α j
    hopt _ (Nat.le_sub_one_of_lt (not_le.mp fun hge ↦ hopt.ne'
      (rectWiseBound_eq_zero_of_ge_of_ge_meanIndex hn hpos hdist α
        (rowPoint_mem_rowSlice eCal j (meanIndex eCal j)) (optRowIndex_mem_rowSlice eCal α j)
        (by simp) (by rwa [rowPoint_meanIndex_eq]) (by simpa using hge)))))
/-- Well-founded binary search loop (Algorithm 4) on `[lo, hi]`. -/
noncomputable def binarySearchLoop [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d)
    (lo hi : ℕ) : Fin (n + 1) × ℕ :=
  if h : lo < hi ∧ hi ≤ n then let mid := (lo + hi + 1) / 2
    if (0 : EReal) < rectWiseBound eCal α (rowPoint eCal j ⟨mid, by omega⟩) j then
      let r := binarySearchLoop eCal α j mid hi; (r.1, r.2 + 1)
    else let r := binarySearchLoop eCal α j lo (mid - 1); (r.1, r.2 + 1)
  else (⟨min lo n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, 0)
termination_by hi - lo
decreasing_by all_goals omega
theorem binarySearchLoop_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) (lo hi : ℕ) :
    binarySearchLoop e α j lo hi = if h : lo < hi ∧ hi ≤ n then let mid := (lo + hi + 1) / 2
      if (0 : EReal) < rectWiseBound e α (rowPoint e j ⟨mid, by omega⟩) j then
        let r := binarySearchLoop e α j mid hi; (r.1, r.2 + 1)
      else let r := binarySearchLoop e α j lo (mid - 1); (r.1, r.2 + 1)
    else (⟨min lo n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, 0) := by rw [binarySearchLoop]
/-- Binary shortcut search (Algorithm 4) on $[h^*_j, n]$. -/
noncomputable def binarySearch [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    Fin d → Fin (n + 1) := rowPoint eCal j (binarySearchLoop eCal α j (meanIndex eCal j : ℕ) n).1
theorem binarySearch_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    binarySearch e α j = rowPoint e j (binarySearchLoop e α j (meanIndex e j : ℕ) n).1 := by rfl
/-- Evaluation count of `binarySearch`. -/
noncomputable def binarySearchSteps [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    ℕ := (binarySearchLoop eCal α j (meanIndex eCal j : ℕ) n).2
theorem binarySearchSteps_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    binarySearchSteps e α j = (binarySearchLoop e α j (meanIndex e j : ℕ) n).2 := by rfl
private lemma binarySearchLoop_steps_le [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d)
    (lo hi : ℕ) : (binarySearchLoop e α j lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) := by
  rw [binarySearchLoop_def]; by_cases h : lo < hi ∧ hi ≤ n
  · rw [dite_eq_left h]; dsimp only
    have hc : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 2) / 2) + 1 := by
      simpa using Nat.clog_of_one_lt one_lt_two (by omega : 1 < hi - lo + 1)
    split_ifs <;> exact hc ▸ Nat.succ_le_succ ((binarySearchLoop_steps_le e α j _ _).trans
      (Nat.clog_mono_right 2 (by omega)))
  · rw [dite_eq_right h]; exact Nat.zero_le _
termination_by hi - lo
decreasing_by all_goals omega
/-- Logarithmic complexity bound for Algorithm 4: at most
$\lceil \log_2(n + 1) \rceil$ local-bound evaluations are performed. -/
theorem binarySearchSteps_le [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    binarySearchSteps e α j ≤ Nat.clog 2 (n + 1) :=
  (binarySearchLoop_steps_le e α j (meanIndex e j : ℕ) n).trans (Nat.clog_mono_right 2 (by omega))
private lemma binarySearchLoop_eq_optRowCoord [NeZero d] (hn : 1 < n) {e : Fin n → Fin d → ℝ}
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < e i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ e i₁ l ≠ e i₂ l)
    (hne : (residualCell e (gwcThresholds e α) (meanIndex e)).Nonempty) {j : Fin d} (lo hi : ℕ)
    (hml : (meanIndex e j : ℕ) ≤ lo) (hlo : lo ≤ (optRowCoord e α j : ℕ))
    (hhi : (optRowCoord e α j : ℕ) ≤ hi) (hhn : hi ≤ n) :
    (binarySearchLoop e α j lo hi).1 = optRowCoord e α j := by
  rw [binarySearchLoop_def]; by_cases hlt : lo < hi
  · rw [dite_eq_left ⟨hlt, hhn⟩]; dsimp only; let mid := (lo + hi + 1) / 2; split_ifs with hmid
    · exact binarySearchLoop_eq_optRowCoord hn hα hpos hdist hne mid hi (hml.trans (by omega))
        (le_optRowCoord_of_pos hmid) hhi hhn
    · exact binarySearchLoop_eq_optRowCoord hn hα hpos hdist hne lo (mid - 1) hml hlo
        (Nat.le_sub_one_of_lt (not_le.mp fun hge ↦ (rectWiseBound_optRowIndex_pos hn hα hpos
          hdist hne j).ne' (rectWiseBound_eq_zero_of_ge_of_ge_meanIndex hn hpos hdist α
          (rowPoint_mem_rowSlice e j ⟨mid, by omega⟩) (optRowIndex_mem_rowSlice e α j)
          (by rw [rowPoint_apply_self]; exact show (meanIndex e j : ℕ) ≤ mid by omega)
          (le_antisymm (not_lt.mp hmid) (rectWiseBound_nonneg (fun i ↦ (hpos i j).le) α _))
          (by rw [rowPoint_apply_self, optRowIndex_apply_self]; exact hge)))) (by omega)
  · rw [dite_eq_right (fun hc ↦ hlt hc.1)]
    exact Fin.ext (by dsimp only; rw [min_eq_left (hlo.trans (hhi.trans hhn))]; omega)
termination_by hi - lo
decreasing_by all_goals omega
/-- Exactness of Algorithm 4: when $0 < B^{h^*}_j$, binary search returns
$h^{[j]}$. -/
theorem binarySearch_eq_optRowIndex [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty) {j : Fin d}
    (hmean_pos : (0 : EReal) < rectWiseBound eCal α (meanIndex eCal) j) :
    binarySearch eCal α j = optRowIndex eCal α j :=
  optRowIndex_def eCal α j ▸ binarySearch_def eCal α j ▸ congrArg (rowPoint eCal j)
    (binarySearchLoop_eq_optRowCoord hn hα hpos hdist hne_mean (meanIndex eCal j : ℕ) n le_rfl
      (le_optRowCoord_of_pos (by rwa [rowPoint_meanIndex_eq]))
      (Nat.lt_succ_iff.mp (optRowCoord eCal α j).isLt) le_rfl)
/-- Combined Algorithm 2 shortcut coordinate index choosing `backwardSearch` or `binarySearch`. -/
noncomputable def tscpShortcutCoord [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    Fin d → Fin (n + 1) := by
  classical exact if rectWiseBound eCal α (meanIndex eCal) j = 0 then backwardSearch eCal α j
    else binarySearch eCal α j
theorem tscpShortcutCoord_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    tscpShortcutCoord e α j = by
      classical exact if rectWiseBound e α (meanIndex e) j = 0 then backwardSearch e α j
        else binarySearch e α j := by rfl
/-- Algorithm 2 shortcut thresholds $\mathcal{L}_j$. -/
noncomputable def tscpShortcutThresholds [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) :
    Fin d → EReal := fun j ↦ rectWiseBound eCal α (tscpShortcutCoord eCal α j) j
theorem tscpShortcutThresholds_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) :
    tscpShortcutThresholds e α = fun j ↦ rectWiseBound e α (tscpShortcutCoord e α j) j := by rfl
@[simp, grind =] theorem tscpShortcutThresholds_apply [NeZero d] (e : Fin n → Fin d → ℝ)
    (α : ℝ) (j : Fin d) :
    tscpShortcutThresholds e α j = rectWiseBound e α (tscpShortcutCoord e α j) j := by rfl
/-- Total local-bound evaluations performed by Algorithm 2 on
coordinate `j`: one initial check at `meanIndex`, plus `backwardSearchSteps` or
`binarySearchSteps`. -/
noncomputable def tscpShortcutSteps [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ)
    (j : Fin d) : ℕ :=
  1 + if rectWiseBound eCal α (meanIndex eCal) j = 0 then backwardSearchSteps eCal α j
    else binarySearchSteps eCal α j
theorem tscpShortcutSteps_def [NeZero d] (e : Fin n → Fin d → ℝ) (α : ℝ) (j : Fin d) :
    tscpShortcutSteps e α j =
      1 + if rectWiseBound e α (meanIndex e) j = 0 then backwardSearchSteps e α j
        else binarySearchSteps e α j := by rfl
/-- Total local-bound evaluation complexity across all $d$ coordinates:
with $T$ binary-search coordinates, Algorithm 2 executes at most
$d + T \lceil \log_2(n + 1) \rceil + (d - T) n$ evaluations of Algorithm 1. -/
theorem tscpShortcutSteps_sum_le [NeZero d] (eCal : Fin n → Fin d → ℝ) (α : ℝ) :
    let binSet : Finset (Fin d) := by
      classical exact Finset.univ.filter fun j : Fin d ↦
        rectWiseBound eCal α (meanIndex eCal) j ≠ 0
    ∑ j : Fin d, tscpShortcutSteps eCal α j ≤
      d + binSet.card * Nat.clog 2 (n + 1) + (d - binSet.card) * n := by
  classical
  intro binSet
  let backSet : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦
    ¬ rectWiseBound eCal α (meanIndex eCal) j ≠ 0
  have hpart : (∑ j ∈ binSet, tscpShortcutSteps eCal α j) +
      (∑ j ∈ backSet, tscpShortcutSteps eCal α j) =
      ∑ j : Fin d, tscpShortcutSteps eCal α j :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ rectWiseBound eCal α (meanIndex eCal) j ≠ 0)
      (fun j ↦ tscpShortcutSteps eCal α j)
  have hcard : binSet.card + backSet.card = d := by
    have hu : binSet ∪ backSet = Finset.univ := by
      ext j; simp only [binSet, backSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁), hu,
      Finset.card_univ, Fintype.card_fin]
  have hback_card : backSet.card = d - binSet.card := Nat.eq_sub_of_add_eq' hcard
  have hcard_le : binSet.card ≤ d := by linarith
  have hbin : ∑ j ∈ binSet, tscpShortcutSteps eCal α j ≤
      binSet.card * (1 + Nat.clog 2 (n + 1)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1 + Nat.clog 2 (n + 1)) fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    have hne := (Finset.mem_filter.mp hj).2
    rw [tscpShortcutSteps_def]; split_ifs with hz
    exacts [absurd hz hne, Nat.add_le_add_left (binarySearchSteps_le eCal α j) 1]
  have hback : ∑ j ∈ backSet, tscpShortcutSteps eCal α j ≤ (d - binSet.card) * (1 + n) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1 + n) fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hback_card])
    have hzero : rectWiseBound eCal α (meanIndex eCal) j = 0 :=
      not_not.mp (Finset.mem_filter.mp hj).2
    rw [tscpShortcutSteps_def]; split_ifs
    exact Nat.add_le_add_left (backwardSearchSteps_le eCal α j).2 1
  calc ∑ j : Fin d, tscpShortcutSteps eCal α j
      = (∑ j ∈ binSet, tscpShortcutSteps eCal α j) +
          (∑ j ∈ backSet, tscpShortcutSteps eCal α j) := hpart.symm
    _ ≤ binSet.card * (1 + Nat.clog 2 (n + 1)) + (d - binSet.card) * (1 + n) :=
      add_le_add hbin hback
    _ = (binSet.card + (d - binSet.card)) +
          binSet.card * Nat.clog 2 (n + 1) + (d - binSet.card) * n := by ring
    _ = d + binSet.card * Nat.clog 2 (n + 1) + (d - binSet.card) * n := by
      rw [Nat.add_sub_cancel' hcard_le]
/-- TSCP prediction set $\hat{C}(x)$ (Algorithm 2). -/
noncomputable def tscpPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) := by
  classical exact if (outcomeRegion EFn eCal (gwcThresholds eCal α) x (meanIndex eCal)).Nonempty
    then thresholdPredSet EFn (tscpShortcutThresholds eCal α) x else gwcPredSet EFn eCal α x
theorem tscpPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (e : Fin n → Fin d → ℝ)
    (α : ℝ) (x : X) : tscpPredSet EFn e α x = by
    classical exact if (outcomeRegion EFn e (gwcThresholds e α) x (meanIndex e)).Nonempty
      then thresholdPredSet EFn (tscpShortcutThresholds e α) x else gwcPredSet EFn e α x := by rfl
@[simp, grind =] theorem mem_tscpPredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {e : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} : y ∈ tscpPredSet EFn e α x ↔ by
    classical exact if (outcomeRegion EFn e (gwcThresholds e α) x (meanIndex e)).Nonempty
      then ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ tscpShortcutThresholds e α j
      else ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ gwcThresholds e α j := by
  classical rw [tscpPredSet_def]; split_ifs <;> simp
/-- Test-input-independent residual-cell variant of Algorithm 2 (`body.tex:668`). -/
noncomputable def tscpResPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) := by
  classical exact if (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty
    then thresholdPredSet EFn (tscpShortcutThresholds eCal α) x else gwcPredSet EFn eCal α x
theorem tscpResPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (e : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : tscpResPredSet EFn e α x = by
    classical exact if (residualCell e (gwcThresholds e α) (meanIndex e)).Nonempty
      then thresholdPredSet EFn (tscpShortcutThresholds e α) x else gwcPredSet EFn e α x := by rfl
@[simp, grind =] theorem mem_tscpResPredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {e : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} : y ∈ tscpResPredSet EFn e α x ↔ by
    classical exact if (residualCell e (gwcThresholds e α) (meanIndex e)).Nonempty
      then ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ tscpShortcutThresholds e α j
      else ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ gwcThresholds e α j := by
  classical rw [tscpResPredSet_def]; split_ifs <;> simp
/-- Exact identification of `tscpShortcutCoord` with `optRowIndex` under `ScoreAssumption`
conditions and non-empty mean cell. -/
theorem tscpShortcutCoord_eq_optRowIndex [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ}
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty) (j : Fin d) :
    tscpShortcutCoord eCal α j = optRowIndex eCal α j := by
  classical rw [tscpShortcutCoord_def]; split_ifs with hzero
  exacts [backwardSearch_eq_optRowIndex hn hα hpos hdist hne_mean hzero,
    binarySearch_eq_optRowIndex hn hα hpos hdist hne_mean
      (lt_of_le_of_ne (rectWiseBound_nonneg (fun i ↦ (hpos i j).le) α _) (Ne.symm hzero))]
/-- Exact agreement of `tscpShortcutThresholds` with `lwcBoundary` under `ScoreAssumption`
conditions and non-empty mean cell. -/
theorem tscpShortcutThresholds_eq_lwcBoundary [NeZero d] (hn : 1 < n) {eCal : Fin n → Fin d → ℝ}
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l)
    (hne_mean : (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty) :
    tscpShortcutThresholds eCal α = lwcBoundary eCal α :=
  funext fun j ↦ tscpShortcutThresholds_apply eCal α j ▸ tscpShortcutCoord_eq_optRowIndex hn hα
    hpos hdist hne_mean j ▸
    (lwcBoundary_eq_rectWiseBound_optRowIndex hn hα hpos hdist hne_mean j).symm
/-- Explicit equivalence between `tscpPredSet` and the conditional branch `if 𝒴^{h*} ≠ ∅ then
lwcPredSet else gwcPredSet`. -/
theorem tscpPredSet_eq_ite_lwc_gwc [NeZero d] (hn : 1 < n) (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l) (x : X) :
    tscpPredSet EFn eCal α x = by
    classical exact if (outcomeRegion EFn eCal (gwcThresholds eCal α) x (meanIndex eCal)).Nonempty
      then lwcPredSet EFn eCal α x else gwcPredSet EFn eCal α x := by
  classical rw [tscpPredSet_def]; split_ifs with hne
  · rw [tscpShortcutThresholds_eq_lwcBoundary hn hα hpos hdist
      (residualCell_nonempty_of_outcomeRegion_nonempty hne), lwcPredSet_def]
  · rfl
/-- Explicit equivalence between `tscpResPredSet` and the conditional branch `if R^{h*} ≠ ∅ then
lwcPredSet else gwcPredSet` (`body.tex:668`). -/
theorem tscpResPredSet_eq_ite_lwc_gwc [NeZero d] (hn : 1 < n)
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) {eCal : Fin n → Fin d → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i l, 0 < eCal i l)
    (hdist : ∀ l, Pairwise fun i₁ i₂ ↦ eCal i₁ l ≠ eCal i₂ l) (x : X) :
    tscpResPredSet EFn eCal α x = by
    classical exact if (residualCell eCal (gwcThresholds eCal α) (meanIndex eCal)).Nonempty
      then lwcPredSet EFn eCal α x else gwcPredSet EFn eCal α x := by
  classical rw [tscpResPredSet_def]; split_ifs with hne
  · rw [tscpShortcutThresholds_eq_lwcBoundary hn hα hpos hdist hne, lwcPredSet_def]
  · rfl
private lemma shortcut_subset_gwc [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {e : Fin n → Fin d → ℝ} (hnn : ∀ i j, 0 ≤ e i j) (α : ℝ) (x : X) :
    thresholdPredSet EFn (tscpShortcutThresholds e α) x ⊆ gwcPredSet EFn e α x :=
  gwcPredSet_def EFn e α x ▸ thresholdPredSet_mono (fun j ↦
    tscpShortcutThresholds_apply e α j ▸ rectWiseBound_le_gwcThresholds (fun i ↦ hnn i j) α _) x
/-- Containment of `tscpPredSet` in `gwcPredSet` for non-negative calibration residuals. -/
theorem tscpPredSet_subset_gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (α : ℝ) (x : X) :
    tscpPredSet EFn eCal α x ⊆ gwcPredSet EFn eCal α x := by
  classical
  rw [tscpPredSet_def]
  split_ifs
  exacts [shortcut_subset_gwc EFn hnonneg α x, Subset.rfl]
/-- Containment of `tscpResPredSet` in `gwcPredSet` for non-negative calibration residuals. -/
theorem tscpResPredSet_subset_gwcPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    {eCal : Fin n → Fin d → ℝ} (hnonneg : ∀ i j, 0 ≤ eCal i j) (α : ℝ) (x : X) :
    tscpResPredSet EFn eCal α x ⊆ gwcPredSet EFn eCal α x := by
  classical
  rw [tscpResPredSet_def]
  split_ifs
  exacts [shortcut_subset_gwc EFn hnonneg α x, Subset.rfl]
private lemma tscp_coverage_aux [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (C : (Fin n → Fin d → ℝ) → X → Set (Fin d → ℝ))
    (hC : ∀ {e : Fin n → Fin d → ℝ} {x : X}, (∀ i l, 0 < e i l) →
      (∀ l, Pairwise fun i₁ i₂ ↦ e i₁ l ≠ e i₂ l) →
      C e x = lwcPredSet EFn e α x ∨ C e x = gwcPredSet EFn e α x) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ C
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) (XObs (Fin.last n) ω)} := by
  refine (oraclePredSet_coverage_ge hn hα hexch hassump).trans (prob_real_mono_ae ?_)
  filter_upwards [hassump.all_pos_and_distinct_ae,
    mem_oraclePredSet_iff_mem_oracleLinkPredSet_ae hn hα hassump,
    oracleLinkPredSet_subset_gwcPredSet_ae hn α hassump,
    oracleLinkPredSet_mem_imp_lwcPredSet_ae hn α hassump] with ω ⟨hpos, hdist⟩ hiff hgwc hlwc hm
  rcases hC (fun i l ↦ hpos i.castSucc l)
      (fun l i₁ i₂ hne ↦ hdist l ((Fin.castSucc_injective n).ne hne)) with heq | heq
  exacts [heq ▸ hlwc (hiff.mp hm), heq ▸ hgwc (hiff.mp hm)]
/-- Theorem 4: TSCP marginal coverage $\ge 1-\alpha$. -/
theorem tscp_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ tscpPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω)} :=
  tscp_coverage_aux hn hα hexch hassump (tscpPredSet EFn · α ·) fun hpos hdist ↦ by
    classical rw [tscpPredSet_eq_ite_lwc_gwc hn EFn hα hpos hdist]; split_ifs <;> simp
/-- Marginal coverage at least $1 - \alpha$ for the test-input-independent residual-cell variant
`tscpResPredSet` (`body.tex:668`). -/
theorem tscpResPredSet_coverage_ge [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 < n) {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {XObs : Fin (n + 1) → Ω → X}
    {YObs : Fin (n + 1) → Ω → Fin d → ℝ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hexch : TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)))
    (hassump : ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω))) :
    1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ tscpResPredSet EFn
      (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α (XObs (Fin.last n) ω)} :=
  tscp_coverage_aux hn hα hexch hassump (tscpResPredSet EFn · α ·) fun hpos hdist ↦ by
    classical rw [tscpResPredSet_eq_ite_lwc_gwc hn EFn hα hpos hdist]; split_ifs <;> simp
end ShortcutAlgorithmsAndCoverage
section GaussianWitnessAndErratum
/-- Heterogeneous Gaussian noise variance $(d - j)^2 > 0$. -/
def gaussianNoiseVar (d : ℕ) (j : Fin d) : ℝ≥0 := ⟨(d - (j : ℕ) : ℝ) ^ 2, sq_nonneg _⟩
theorem gaussianNoiseVar_def (d : ℕ) (j : Fin d) :
    gaussianNoiseVar d j = ⟨(d - (j : ℕ) : ℝ) ^ 2, sq_nonneg _⟩ := by rfl
/-- Strict positivity of every coordinate Gaussian variance `gaussianNoiseVar d j`. -/
theorem gaussianNoiseVar_ne_zero (d : ℕ) (j : Fin d) : gaussianNoiseVar d j ≠ 0 := fun h ↦
  pow_ne_zero 2 (sub_ne_zero.mpr (Nat.cast_lt.mpr j.isLt).ne') (congrArg NNReal.toReal h)
/-- Product probability measure with i.i.d. heterogeneous centered Gaussian coordinates. -/
noncomputable def gaussianRegMeasure (n d : ℕ) : Measure (Fin (n + 1) → Fin d → ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun j ↦ gaussianReal 0 (gaussianNoiseVar d j)
theorem gaussianRegMeasure_def (n d : ℕ) : gaussianRegMeasure n d =
    Measure.pi fun _ ↦ Measure.pi fun j ↦ gaussianReal 0 (gaussianNoiseVar d j) := by rfl
/-- Probability measure instance for `gaussianRegMeasure n d`. -/
theorem isProbabilityMeasure_gaussianRegMeasure (n d : ℕ) :
    IsProbabilityMeasure (gaussianRegMeasure n d) := by rw [gaussianRegMeasure_def]; infer_instance
private lemma nullSingletonClass_map_abs_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass ((gaussianReal 0 v).map fun x : ℝ ↦ |x|) := ⟨fun r ↦ by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton r)]
  exact measure_mono_null (fun x (hx : |x| = r) ↦ by
    rcases (abs_eq ((abs_nonneg x).trans_eq hx)).mp hx with rfl | rfl <;> simp)
    (measure_union_null (measure_singleton r) (measure_singleton (-r)))⟩
private lemma variance_pos_abs_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    0 < variance (fun x : ℝ ↦ |x|) (gaussianReal 0 v) := by
  let μ := gaussianReal 0 v; refine lt_of_le_of_ne (variance_nonneg _ μ) fun h0 ↦ ?_
  let c := ∫ x, |x| ∂μ
  have hv0 := gaussianReal_absolutelyContinuous' 0 hv (measure_mono_null (fun x (hx : _ < x ∧ _)
    ↦ show |x| ≠ c by rw [abs_of_pos (by linarith [abs_nonneg c])]; linarith [le_abs_self c])
    (ae_iff.mp (ae_eq_integral_of_variance_eq_zero (memLp_id_gaussianReal' 2 (by norm_num)).norm
      h0.symm)) : μ (Ioo (|c| + 1) (|c| + 2)) = 0)
  rw [Real.volume_Ioo] at hv0; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hv0
private lemma gaussianReg_exch_and_assump (n d : ℕ) :
    TauCeti.Probability.ExchangeableFamily (gaussianRegMeasure n d) (fun i ω j ↦ |ω i j|) ∧
    ScoreAssumption (gaussianRegMeasure n d) (fun i ω j ↦ |ω i j|) := by
  let P := gaussianRegMeasure n d; have := isProbabilityMeasure_gaussianRegMeasure n d
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun j ↦ gaussianReal 0 (gaussianNoiseVar d j)
  have hP' : P = Measure.pi (fun _ : Fin (n + 1) ↦ μ₀) := gaussianRegMeasure_def n d
  let absV : (Fin d → ℝ) → (Fin d → ℝ) := fun v j ↦ |v j|
  have hm : Measurable absV :=
    Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)
  have hmp i : MeasurePreserving (Function.eval i) P μ₀ := hP' ▸ measurePreserving_eval _ i
  have hmp_c j : MeasurePreserving (fun ω : Fin (n + 1) → Fin d → ℝ ↦ ω 0 j) P
      (gaussianReal 0 (gaussianNoiseVar d j)) := (measurePreserving_eval _ j).comp (hmp 0)
  exact scoreAssumption_of_iid (fun i ↦ hm.comp (measurable_pi_apply i))
    (by change iIndepFun _ P; rw [hP']; exact iIndepFun_pi fun _ ↦ hm.aemeasurable)
    (fun i ↦ ⟨(hm.comp (measurable_pi_apply i)).aemeasurable,
      (hm.comp (measurable_pi_apply 0)).aemeasurable, by
        change Measure.map (absV ∘ Function.eval i) P = Measure.map (absV ∘ Function.eval 0) P
        rw [← Measure.map_map hm (measurable_pi_apply i), (hmp i).map_eq, ← (hmp 0).map_eq,
          Measure.map_map hm (measurable_pi_apply 0)]⟩)
    (fun j ↦ by
      change NullSingletonClass (Measure.map ((fun x : ℝ ↦ |x|) ∘ fun ω ↦ ω 0 j) P)
      rw [← Measure.map_map continuous_abs.measurable (hmp_c j).measurable, (hmp_c j).map_eq]
      exact nullSingletonClass_map_abs_gaussianReal (gaussianNoiseVar_ne_zero d j))
    (fun _ ↦ .of_forall fun _ ↦ abs_nonneg _)
    (fun j ↦ (memLp_id_gaussianReal' 2 (by norm_num)).norm.comp_measurePreserving (hmp_c j))
    fun j ↦ by
      change 0 < variance (fun ω ↦ (fun x : ℝ ↦ |x|) (ω 0 j)) P
      rw [(hmp_c j).variance_fun_comp continuous_abs.measurable.aemeasurable]
      exact variance_pos_abs_gaussianReal (gaussianNoiseVar_ne_zero d j)
/-- Joint non-vacuity witness: heterogeneous Gaussian regression
satisfies `IsProbabilityMeasure`, `ExchangeableFamily`, `ScoreAssumption`, and TSCP coverage. -/
theorem gaussianRegression_joint_witness {X : Type*} {n d : ℕ} [NeZero d] (hn : 1 < n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (fHat : X → Fin d → ℝ)
    (XObs : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) → X) :
    let P := gaussianRegMeasure n d
    let YObs : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ :=
      fun i ω j ↦ fHat (XObs i ω) j + ω i j
    let EFn := absMeanResidual fHat
    IsProbabilityMeasure P ∧
      TauCeti.Probability.ExchangeableFamily P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)) ∧
      ScoreAssumption P (fun i ω ↦ EFn (XObs i ω) (YObs i ω)) ∧
      1 - α ≤ P.real {ω | YObs (Fin.last n) ω ∈ tscpPredSet EFn
        (fun i : Fin n ↦ EFn (XObs i.castSucc ω) (YObs i.castSucc ω)) α
        (XObs (Fin.last n) ω)} := by
  intro P YObs EFn; have := isProbabilityMeasure_gaussianRegMeasure n d
  have heq : (fun i ω ↦ EFn (XObs i ω) (YObs i ω)) = (fun i ω j ↦ |ω i j|) := by
    ext i ω j; simp [EFn, YObs, absMeanResidual_apply]
  obtain ⟨hexch, hassump⟩ := heq.symm ▸ gaussianReg_exch_and_assump n d
  exact ⟨this, hexch, hassump, tscp_coverage_ge hn hα hexch hassump⟩
private lemma calibMean_lt_linkFun_of_pos {n : ℕ} (hn : 0 < n) {μ σ : ℝ} (hσ : 0 < σ)
    {q : EReal} (hq : (0 : EReal) < q) : (μ : EReal) < linkFun n μ σ q := by
  cases q with
  | bot => exact absurd hq (not_lt_of_ge bot_le) | top => simp [EReal.coe_lt_top]
  | coe c =>
    have hc : 0 < c := EReal.coe_lt_coe_iff.mp hq; rw [linkFun_coe]
    by_cases hsb : c < samuelsonBound n
    · rw [linkFunReal_of_nonneg_of_lt hc.le hsb, EReal.coe_lt_coe_iff]
      have hcsq := pow_lt_pow_left₀ hsb hc.le two_ne_zero
      rw [samuelsonBound_def, div_pow, Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)]
        at hcsq
      exact lt_add_of_pos_right μ (mul_pos (mul_pos hσ (abs_pos.mpr hc.ne')) (Real.sqrt_pos.mpr
        (div_pos (by positivity) (by linarith))))
    · exact (linkFunReal_of_samuelsonBound_le hn (not_lt.mp hsb)).symm ▸ EReal.coe_lt_top _
/-- Positive-measure counterexample to the non-strict statement in Lemma 5 (`body.tex:606`) on
the heterogeneous Gaussian model (`d = 2`, `n = 3`, `α = 1 / 4`). -/
theorem exists_counterexample_lemma5_nonstrict :
    ∃ (P : Measure (Fin 4 → Fin 2 → ℝ))
      (E : Fin 4 → (Fin 4 → Fin 2 → ℝ) → Fin 2 → ℝ) (A : Set (Fin 4 → Fin 2 → ℝ)),
      IsProbabilityMeasure P ∧ TauCeti.Probability.ExchangeableFamily P E ∧
      ScoreAssumption P E ∧ IsOpen A ∧ A.Nonempty ∧ 0 < P A ∧
      ∀ ω ∈ A, ∀ j : Fin 2,
        let eCal : Fin 3 → Fin 2 → ℝ := fun i ↦ E i.castSucc ω
        let hOpt := optRowIndex eCal (1 / 4) j
        (residualCell eCal (gwcThresholds eCal (1 / 4)) (meanIndex eCal)).Nonempty ∧
        (outcomeRegion (absMeanResidual (0 : (Fin 2 → ℝ) → Fin 2 → ℝ)) eCal
          (gwcThresholds eCal (1 / 4)) (0 : Fin 2 → ℝ) (meanIndex eCal)).Nonempty ∧
        hOpt ∈ rowSlice eCal j ∧ (0 : EReal) < rectWiseBound eCal (1 / 4) hOpt j ∧
        ¬ (∀ h ∈ rowSlice eCal j, hOpt j ≤ h j → rectWiseBound eCal (1 / 4) h j = 0) ∧
        ¬ (∃ h₀ ∈ rowSlice eCal j, (0 : EReal) < rectWiseBound eCal (1 / 4) h₀ j ∧
          ∀ h ∈ rowSlice eCal j, h₀ j ≤ h j → rectWiseBound eCal (1 / 4) h j = 0) := by
  let tgt (i : Fin 4) (_ : Fin 2) : ℝ := (i : ℕ) + 1
  let cyl : Set (Fin 4 → Fin 2 → ℝ) :=
    univ.pi fun i ↦ univ.pi fun j ↦ Ioo (tgt i j - 1 / 4) (tgt i j + 1 / 4)
  obtain ⟨hexch, hassump⟩ := gaussianReg_exch_and_assump 3 2
  refine ⟨gaussianRegMeasure 3 2, fun i ω j ↦ |ω i j|, cyl,
    isProbabilityMeasure_gaussianRegMeasure 3 2, hexch, hassump,
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo,
    ⟨tgt, fun _ _ _ _ ↦ ⟨by linarith, by linarith⟩⟩, pos_iff_ne_zero.mpr <| by
      simp only [cyl, gaussianRegMeasure_def, Measure.pi_pi, Finset.prod_ne_zero_iff]
      intro _ _ j _ h0
      have hv := gaussianReal_absolutelyContinuous' 0 (gaussianNoiseVar_ne_zero 2 j) h0
      rw [Real.volume_Ioo] at hv; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hv,
    fun ω hω j ↦ ?_⟩
  let eCal : Fin 3 → Fin 2 → ℝ := fun i j ↦ |ω i.castSucc j|
  have hE (i : Fin 3) (l : Fin 2) : eCal i l = ω i.castSucc l ∧ 0 < eCal i l :=
    let hp : 0 < ω i.castSucc l := by
      have := (hω i.castSucc (mem_univ _) l (mem_univ _)).1; dsimp only [tgt] at this; linarith
    ⟨abs_of_pos hp, abs_pos.mpr hp.ne'⟩
  have hdist (l : Fin 2) : Pairwise fun i₁ i₂ : Fin 3 ↦ eCal i₁ l ≠ eCal i₂ l := fun _ _ h ↦
    (Fin.strictMono_iff_lt_succ (f := fun i : Fin 3 ↦ eCal i l) |>.mpr fun i ↦ by
      rw [(hE i.castSucc l).1, (hE i.succ l).1]
      have h1 := (hω i.castSucc.castSucc (mem_univ _) l (mem_univ _)).2
      have h2 := (hω i.succ.castSucc (mem_univ _) l (mem_univ _)).1
      simp only [tgt, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
      linarith).injective.ne h
  have hq : (0 : EReal) < gwcQuantile (1 / 4 : ℝ) eCal := by
    have hsc2 : 0 < gwcScore eCal 2 := by
      rw [gwcScore_def, gwcPhiClosed_def]
      refine lt_of_lt_of_le ?_ (le_trans ((le_max_left _ _).trans (le_max_left _ _))
        (Finset.le_sup' (fun m : Fin 2 ↦ max (max (gwcRatio eCal m (eCal 2 m) 0)
          (gwcRatio eCal m (eCal 2 m) (gwcCritPoint eCal m (eCal 2 m)))) (-1 / √(3 + 1 : ℝ)))
          (Finset.mem_univ (0 : Fin 2))))
      rw [gwcRatio_def, placeholderMean_eq_sum, placeholderStd_eq_sqrt (by omega),
        Fin.sum_univ_three, (hE 0 0).1, (hE 1 0).1, (hE 2 0).1]
      have h0 := hω (Fin.castSucc 0) (mem_univ _) 0 (mem_univ _)
      have h1 := hω (Fin.castSucc 1) (mem_univ _) 0 (mem_univ _)
      have h2 := hω (Fin.castSucc 2) (mem_univ _) 0 (mem_univ _)
      dsimp only [tgt] at h0 h1 h2; norm_num at h0 h1 h2
      exact div_pos (by simp only [Fin.castSucc_zero, Fin.castSucc_one,
          show (Fin.castSucc 2 : Fin 4) = 2 from rfl]; linarith)
        (Real.sqrt_pos.mpr
          (by have := calibStd_pos_of_distinct (by omega : 1 < 3) (hdist 0); positivity))
    by_contra! hle0
    rw [← EReal.coe_zero, gwcQuantile_def, conformalQuantile_le_coe_iff ⟨by norm_num, by norm_num⟩,
      show conformalRank 3 (1 / 4 : ℝ) = 3 from by rw [conformalRank_def]; norm_num] at hle0
    have hc := (Finset.card_le_card (fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦
      hsc2.not_ge (heq ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩ :
      (Finset.univ.filter fun i : Fin 3 ↦ gwcScore eCal i ≤ 0) ⊆ Finset.univ.erase 2)).trans_eq
      (Finset.card_erase_of_mem (Finset.mem_univ 2))
    simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hne_mean : (residualCell eCal (gwcThresholds eCal (1 / 4)) (meanIndex eCal)).Nonempty :=
    residualCell_nonempty_iff.mpr fun l ↦ cellUpperBound_def _ _ _ _ ▸ lt_min
      ((EReal.coe_le_coe_iff.mpr (cellLowerBound_meanIndex_le (fun i l ↦ (hE i l).2.le)
        l)).trans_lt (calibMean_lt_extOrderStat_meanIndex (fun i l ↦ (hE i l).2.le) l))
      ((EReal.coe_le_coe_iff.mpr (cellLowerBound_meanIndex_le (fun i l ↦ (hE i l).2.le)
        l)).trans_lt (gwcThresholds_apply eCal (1 / 4) l ▸ calibMean_lt_linkFun_of_pos (by omega)
          (calibStd_pos_of_distinct (by omega) (hdist l)) hq))
  have ⟨z, hz⟩ := hne_mean
  have hne_out : (outcomeRegion (absMeanResidual (0 : (Fin 2 → ℝ) → Fin 2 → ℝ)) eCal
      (gwcThresholds eCal (1 / 4)) (0 : Fin 2 → ℝ) (meanIndex eCal)).Nonempty :=
    ⟨z, mem_outcomeRegion_iff.mpr <| by simpa only [(funext fun l ↦ by simp [absMeanResidual_apply,
      (cellLowerBound_nonneg (fun i ↦ (hE i l).2.le) _).trans (mem_residualCell_iff.mp hz l).1] :
      absMeanResidual (0 : (Fin 2 → ℝ) → Fin 2 → ℝ) 0 z = z)] using hz⟩
  have hopt_pos := rectWiseBound_optRowIndex_pos (by omega : 1 < 3) ⟨by norm_num, by norm_num⟩
    (fun i l ↦ (hE i l).2) hdist hne_mean j
  exact ⟨hne_mean, hne_out, optRowIndex_mem_rowSlice eCal (1 / 4) j, hopt_pos,
    fun hall ↦ hopt_pos.ne' (hall _ (optRowIndex_mem_rowSlice eCal (1 / 4) j) le_rfl),
    fun ⟨h₀, hh₀_m, hh₀_p, hh₀_z⟩ ↦ hh₀_p.ne' (hh₀_z h₀ hh₀_m le_rfl)⟩
end GaussianWitnessAndErratum
end Papers.arxiv_2512_15383
