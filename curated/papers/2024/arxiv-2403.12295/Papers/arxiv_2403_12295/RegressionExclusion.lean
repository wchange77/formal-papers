module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.AdjustedPValues
public import Papers.arxiv_2403_12295.InfoSPResults

/-!
# Interval-Exclusion and Directional Regression Applications of `InfoSP`

Formalizes Section 4.1 (`\label{sec:excludeab}`) and Appendix B (`\label{rem:predictioninterval}`)
of Gazin, Heller, Marandon, and Roquain, *Selecting informative conformal prediction sets with
false coverage rate control* (`arXiv:2403.12295v2`,
`GHRM24_Rev.tex`), together with shared regression measurability
and order-statistic infrastructure reused by `Papers.«arxiv-2403.12295».RegressionApplications`:

1. **Shared regression conformal helpers**: unconditional right-continuity of full-calibrated
   $p$-values, downward closure of exclusion and Lebesgue-volume criteria, rank reduction of
   `fullCalibPsi` to `fullCalibratedPValue`, finite order-statistic bounds for selected `InfoSP`
   indices, and measurability/sublevel-set characterizations for `locallyWeightedScore` and
   `cqrScore`.
2. **Excluding $[a, b]$ with locally weighted score** (Section 4.1, Corollary
   `\label{cor:abexcluded}`): explicit BH selection `\eqref{equqiband}`, informative FDR control
   with the exact $[a, b]$-FDP identity, finite order-statistic interval form disjoint from
   $[a, b]$, and selective FCR control, with all measurability obligations discharged internally.
3. **Excluding $[a, b]$ with CQR score** (Section 4.1, Remark
   `\label{rem-excludingintervals-scores}`): all four guarantees for
   $S_y(x) = \max(q_{\beta_0}(x) - y, y - q_{\beta_1}(x))$.
4. **Directional FDR control for two-sided regression intervals** (Appendix B, Remark
   `\label{rem:predictioninterval}`): directional rule
   $D_i = \mathbf{1}_{\mathcal{C}_{n+i} \subset (-\infty, a)} +
   3\mathbf{1}_{\mathcal{C}_{n+i} \subset (b, +\infty)}$,
   pointwise bound $\mathrm{FDP}_{\mathrm{dir}} \le \mathrm{FCP}$, and
   $\mathrm{FDR}_{\mathrm{dir}} \le \alpha$.

## Main declarations

- Shared regression helpers: `isRightContInformativeAt_fullCalibratedPValue`,
  `isDownwardClosed_excludeSet`, `isDownwardClosed_volumeLe`,
  `adjustedPValue_excludeSet_of_isMaxOn`,
  `exists_fullCalibPsi_eq_fullCalibratedPValue`,
  `infoSPSelection_orderStat_bounds`, `measurable_locallyWeightedScore`,
  `measurable_cqrScore`, `sublevel_locallyWeighted_eq_Icc`,
  `sublevel_cqr_eq_Icc`, `measurable_calScore`.
- Excluding $[a, b]$ (locally weighted): `informativeFDP_excludeIcc`,
  `infoSPSelection_excludeIcc_locallyWeighted`,
  `infoSPProc_pred_excludeIcc_locallyWeighted`, `cor_abexcluded_infoSP`,
  `cor_abexcluded_infoSP_iid`.
- Excluding $[a, b]$ (CQR): `infoSPSelection_excludeIcc_cqr`,
  `infoSPProc_pred_excludeIcc_cqr`, `rem_excludingIntervals_cqr_infoSP`.
- Directional FDR: `regressionDirRule`, `regressionDirFDP`,
  `regressionDirFDR`, `regressionDirFDP_le_selectiveFCP`,
  `regressionDirRule_infoSP_locallyWeighted`,
  `rem_predictionInterval_dirFDR_le`.

## Source correspondence

From `GHRM24_Rev.tex`:
- Section 4.1 (`\label{sec:excludeab}`), Corollary `\label{cor:abexcluded}` (lines 709--726),
  `\eqref{equqiband}`: `informativeFDP_excludeIcc`, `infoSPSelection_excludeIcc_locallyWeighted`,
  `infoSPProc_pred_excludeIcc_locallyWeighted`, `cor_abexcluded_infoSP`,
  `cor_abexcluded_infoSP_iid`.
- Section 4.1, Remark `\label{rem-excludingintervals-scores}` (lines 755--761):
  `infoSPSelection_excludeIcc_cqr`, `infoSPProc_pred_excludeIcc_cqr`,
  `rem_excludingIntervals_cqr_infoSP`.
- Appendix B, Remark `\label{rem:predictioninterval}` (lines 1057--1068):
  `regressionDirRule`, `regressionDirFDP`, `regressionDirFDR`,
  `regressionDirFDP_le_selectiveFCP`, `regressionDirRule_infoSP_locallyWeighted`,
  `rem_predictionInterval_dirFDR_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Shared regression conformal helpers -/

section Helpers

/-- Any full-calibrated conformal `p`-value function `fullCalibratedPValue S Xcal Ycal x` has
finite range (of size at most `n + 1`), hence satisfies `IsRightContInformativeAt ℐ` for every
informative collection `ℐ`. -/
theorem isRightContInformativeAt_fullCalibratedPValue {n : ℕ} {𝒳 𝒴 : Type*}
    (ℐ : Set (Set 𝒴)) (S : 𝒴 → 𝒳 → ℝ) (Xcal : Fin n → 𝒳) (Ycal : Fin n → 𝒴) (x : 𝒳) :
    IsRightContInformativeAt ℐ (fullCalibratedPValue S Xcal Ycal x) := by
  classical
  refine isRightContInformativeAt_of_finite_range ℐ _
    ((Set.finite_range fun c : Fin (n + 1) ↦ ((1 + c.1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)).subset ?_)
  rintro _ ⟨y, rfl⟩
  rw [fullCalibratedPValue_def]
  have hle : #(Finset.univ.filter fun j : Fin n ↦ S y x ≤ S (Ycal j) (Xcal j)) ≤ n := by
    simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ S y x ≤ S (Ycal j) (Xcal j))
  exact ⟨⟨#(Finset.univ.filter fun j : Fin n ↦ S y x ≤ S (Ycal j) (Xcal j)), by omega⟩, by simp⟩

/-- The exclusion collection `{C | Disjoint 𝒴₀ C}` is downward-closed for any `𝒴₀ : Set 𝒴`. -/
theorem isDownwardClosed_excludeSet {𝒴 : Type*} (𝒴₀ : Set 𝒴) :
    IsDownwardClosed {C : Set 𝒴 | Disjoint 𝒴₀ C} := fun _ _ hsub hC ↦ hC.mono_right hsub

/-- The Lebesgue-volume collection `{C : Set ℝ | volume C ≤ r}` is downward-closed. -/
theorem isDownwardClosed_volumeLe (r : ℝ≥0∞) :
    IsDownwardClosed {C : Set ℝ | volume C ≤ r} := fun _ _ hsub hC ↦ (measure_mono hsub).trans hC

private theorem sUnion_excludeSet {𝒴 : Type*} (𝒴₀ : Set 𝒴) :
    ⋃₀ {C : Set 𝒴 | Disjoint 𝒴₀ C} = 𝒴₀ᶜ := by
  ext y; simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
  exact ⟨fun ⟨_, hdisj, hyC⟩ hy0 ↦ Set.disjoint_left.mp hdisj hy0 hyC,
    fun hy ↦ ⟨{y}, Set.disjoint_singleton_right.mpr hy, Set.mem_singleton y⟩⟩

/-- If `p` takes values in `[0, 1]` on `𝒴₀` and attains its maximum on `𝒴₀` at `y₀ ∈ 𝒴₀`, then
`adjustedPValue {C | Disjoint 𝒴₀ C} p = p y₀`. -/
theorem adjustedPValue_excludeSet_of_isMaxOn {𝒴 : Type*} {𝒴₀ : Set 𝒴} {y₀ : 𝒴}
    (hy₀ : y₀ ∈ 𝒴₀) {p : 𝒴 → ℝ} (hp : ∀ y ∈ 𝒴₀, p y ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ y ∈ 𝒴₀, p y ≤ p y₀) :
    adjustedPValue {C : Set 𝒴 | Disjoint 𝒴₀ C} p = p y₀ := by
  have hne : 𝒴₀.Nonempty := ⟨y₀, hy₀⟩
  rw [adjustedPValue_excludeSet hne hp]
  exact le_antisymm (csSup_le (hne.image p) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hmax y hy)
    (le_csSup ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (hp y hy).2⟩ ⟨y₀, hy₀, rfl⟩)

private theorem exists_sortedDesc_eq {N : ℕ} (V : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    ∃ l : Fin (N + 1), sortedDesc V r = V l := by
  classical
  set s : ℝ := sortedDesc V r
  have hr : r.1 < N + 1 := r.2
  have hlt_le : #(Finset.univ.filter fun l : Fin (N + 1) ↦ s < V l) ≤ r.1 :=
    not_lt.mp ((lt_sortedDesc_iff V r s).not.mp (lt_irrefl s))
  have hle_ge : r.1 + 1 ≤ #(Finset.univ.filter fun l : Fin (N + 1) ↦ s ≤ V l) := by
    rw [← card_filter_le_sortedDesc]
    have hcard := Finset.card_bij (s := Finset.univ.filter fun k : Fin (N + 1) ↦ k.1 ≤ r.1)
      (t := Finset.range (r.1 + 1)) (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show a ≤ r.1 from by have := Finset.mem_range.mp ha; omega⟩, rfl⟩)
    rw [Finset.card_range] at hcard
    refine hcard ▸ Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact sortedDesc_antitone V (show k ≤ r from hk)
  have hdiff : ((Finset.univ.filter fun l : Fin (N + 1) ↦ s ≤ V l) \
      (Finset.univ.filter fun l : Fin (N + 1) ↦ s < V l)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨l, hl⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hl
  exact ⟨l, le_antisymm hl.1.2 (not_lt.mp fun h ↦ hl.2 ⟨Finset.mem_univ _, h⟩)⟩

private theorem card_filter_lt_add_le_eq_one_add_succAbove {n : ℕ} (v : Fin (n + 1) → ℝ)
    (k₀ : Fin (n + 1)) (s : ℝ) :
    (if v k₀ < s then 1 else 0) +
        #(@Finset.filter (Fin (n + 1)) (fun r ↦ s ≤ v r) (Classical.decPred _) Finset.univ) =
      1 + #(@Finset.filter (Fin n) (fun r ↦ s ≤ v (k₀.succAbove r)) (Classical.decPred _)
        Finset.univ) := by
  classical
  have hcard_erase : #(Finset.univ.filter fun r : Fin (n + 1) ↦ s ≤ v r) =
      (if s ≤ v k₀ then 1 else 0) +
        #((Finset.univ.erase k₀).filter fun r : Fin (n + 1) ↦ s ≤ v r) := by
    rw [Finset.card_filter, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ (fun r ↦ if s ≤ v r then 1 else 0) (Finset.mem_univ k₀)]
  have hbij : #((Finset.univ.erase k₀).filter fun r : Fin (n + 1) ↦ s ≤ v r) =
      #(Finset.univ.filter fun r : Fin n ↦ s ≤ v (k₀.succAbove r)) := by
    symm
    refine Finset.card_bij (fun r _ ↦ k₀.succAbove r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
        exact ⟨⟨Fin.succAbove_ne k₀ r, trivial⟩, hr⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr.1
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩)
  rw [hcard_erase, hbij]
  by_cases h1 : v k₀ < s
  · simp [h1, not_le.mpr h1]
  · simp [h1, le_of_not_gt h1]

/-- For any `w` in the range of `fullCalibW (fun _ ↦ S) (X ·) (Y ·) i` and any `j ≠ i`, the
reconstruction map `fullCalibPsi n i u w.1 j` coincides with `fullCalibratedPValue S Xcal Ycal x`
for calibration scores `r ↦ w.1.1 ((descRankIdx n u).succAbove r)` and test score function
`w.1.2 ⟨j, hj⟩`. -/
theorem exists_fullCalibPsi_eq_fullCalibratedPValue {n m : ℕ} {Ω 𝒳 𝒴 : Type*}
    (S : 𝒴 → 𝒳 → ℝ) (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → 𝒴)
    {i j : Fin m} (hj : j ≠ i) (u : ℝ)
    (w : {w : FullCalibCondSpace n 𝒴 i //
      w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i}) :
    ∃ (Xcal : Fin n → 𝒳) (Ycal : Fin n → 𝒴) (x : 𝒳),
      (∀ r : Fin n, S (Ycal r) (Xcal r) = w.1.1 ((descRankIdx n u).succAbove r)) ∧
      (∀ y : 𝒴, S y x = w.1.2 ⟨j, hj⟩ y) ∧
      fullCalibPsi n i u w.1 j = fullCalibratedPValue S Xcal Ycal x := by
  classical
  rcases w with ⟨w, ω₀, hω₀⟩
  have hw1 : w.1 = sortedDesc (fullCalibScores (fun _ ↦ S) (X ω₀) (Y ω₀) i) := by rw [← hω₀]; rfl
  have hw2 : ∀ y : 𝒴, w.2 ⟨j, hj⟩ y = S y (X ω₀ (testIdx j)) := fun y ↦ by rw [← hω₀]; rfl
  let cIdx : Fin (n + 1) → Fin (n + 1) :=
    fun r ↦ (exists_sortedDesc_eq (fullCalibScores (fun _ ↦ S) (X ω₀) (Y ω₀) i) r).choose
  have hch : ∀ r, w.1 r = S (Y ω₀ (fullCalibEmb n m i (cIdx r)))
      (X ω₀ (fullCalibEmb n m i (cIdx r))) := fun r ↦
    hw1 ▸ (exists_sortedDesc_eq (fullCalibScores (fun _ ↦ S) (X ω₀) (Y ω₀) i) r).choose_spec
  let k₀ : Fin (n + 1) := descRankIdx n u
  refine ⟨fun r ↦ X ω₀ (fullCalibEmb n m i (cIdx (k₀.succAbove r))),
    fun r ↦ Y ω₀ (fullCalibEmb n m i (cIdx (k₀.succAbove r))), X ω₀ (testIdx j),
    fun r ↦ (hch (k₀.succAbove r)).symm, fun y ↦ (hw2 y).symm, funext fun y ↦ ?_⟩
  rw [fullCalibPsi_of_ne_of_antitone n i u (hw1 ▸ sortedDesc_antitone _) hj y,
    fullCalibratedPValue_def]
  simp only [Fintype.card_fin]; congr 1; norm_cast
  rw [card_filter_lt_add_le_eq_one_add_succAbove w.1 k₀ (w.2 ⟨j, hj⟩ y)]
  congr 2; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw2 y, hch (k₀.succAbove r)]

private theorem measurable_rank_count {𝒲 : Type*} [MeasurableSpace 𝒲] {n : ℕ}
    {P : Fin n → 𝒲 → Prop} (hP : ∀ r : Fin n, MeasurableSet {w : 𝒲 | P r w}) :
    Measurable fun w : 𝒲 ↦
      ((1 + #(@Finset.filter (Fin n) (fun r ↦ P r w) (Classical.decPred _) Finset.univ) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  classical
  have h_eq : (fun w : 𝒲 ↦ ((1 + #(Finset.univ.filter fun r : Fin n ↦ P r w) : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ)) =
      fun w ↦ (1 + ∑ r : Fin n, if P r w then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) := by
    funext w; rw [Finset.card_filter]; push_cast; rfl
  rw [h_eq]
  exact (measurable_const.add (Finset.measurable_fun_sum Finset.univ fun r _ ↦
    Measurable.ite (hP r) measurable_const measurable_const)).div_const _

private theorem affineAbs_le_iff {f : ℝ → ℝ} {a₀ m₀ c₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ y, f y = a₀ * |y - m₀| + c₀) :
    m₀ ≤ a ↔ ∀ k : ℕ, f a ≤ f (a + 1 / ((k : ℝ) + 1)) := by
  constructor
  · intro hm k; rw [hf, hf]
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
  · intro hall; by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hstep := hall k
    rw [hf, hf, abs_of_neg (by linarith), abs_of_neg (by linarith)] at hstep
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith

private theorem affineAbs_ge_iff {f : ℝ → ℝ} {a₀ m₀ c₀ b : ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ y, f y = a₀ * |y - m₀| + c₀) :
    b ≤ m₀ ↔ ∀ k : ℕ, f b ≤ f (b - 1 / ((k : ℝ) + 1)) := by
  have hg : ∀ y, f (-y) = a₀ * |y - (-m₀)| + c₀ := fun y ↦ by
    rw [hf, show -y - m₀ = -(y - (-m₀)) by ring, abs_neg]
  have h := affineAbs_le_iff (a := -b) ha₀ hg
  have heq : ∀ k : ℕ, -(-b + 1 / ((k : ℝ) + 1)) = b - 1 / ((k : ℝ) + 1) := fun k ↦ by ring
  constructor
  · intro hm k
    have hstep : f (-(-b)) ≤ f (-(-b + 1 / ((k : ℝ) + 1))) := h.mp (neg_le_neg hm) k
    rwa [neg_neg, heq] at hstep
  · intro hall
    refine neg_le_neg_iff.mp (h.mpr fun k ↦ ?_)
    rw [neg_neg, heq]
    exact hall k

private theorem affineAbs_iInf_rat {f : ℝ → ℝ} {a₀ m₀ c₀ : ℝ} (ha₀ : 0 < a₀)
    (hf : ∀ y, f y = a₀ * |y - m₀| + c₀) : (⨅ q : ℚ, f (q : ℝ)) = c₀ := by
  have hbdd : BddBelow (Set.range fun q : ℚ ↦ f (q : ℝ)) :=
    ⟨c₀, by rintro _ ⟨q, rfl⟩; simp only [hf]; nlinarith [abs_nonneg ((q : ℝ) - m₀)]⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_ciInf fun q ↦ by simp only [hf]; nlinarith [abs_nonneg ((q : ℝ) - m₀)])
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right m₀ (div_pos hε ha₀))
  refine (ciInf_le hbdd q).trans ?_
  simp only [hf, abs_of_pos (by linarith : (0 : ℝ) < (q : ℝ) - m₀)]
  have := (lt_div_iff₀ ha₀).mp (by linarith : (q : ℝ) - m₀ < ε / a₀)
  linarith

private theorem measurable_adjustedPValue_excludeIcc_fullCalibPsi {n m : ℕ} {Ω 𝒳 : Type*}
    {S : ℝ → 𝒳 → ℝ}
    (haff : ∀ x : 𝒳, ∃ (a₀ m₀ c₀ : ℝ), 0 < a₀ ∧ ∀ y : ℝ, S y x = a₀ * |y - m₀| + c₀)
    (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → ℝ)
    {a b : ℝ} (hab : a ≤ b) {i j : Fin m} (hj : j ≠ i) (u : ℝ) :
    Measurable fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C} (fullCalibPsi n i u w.1 j) := by
  classical
  let k₀ : Fin (n + 1) := descRankIdx n u
  let evalY : ℝ → FullCalibCondSpace n ℝ i → ℝ := fun y w ↦ w.2 ⟨j, hj⟩ y
  have hevalY : ∀ y : ℝ, Measurable (evalY y) := fun y ↦
    (measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
  have hv : ∀ r : Fin n, Measurable fun w : FullCalibCondSpace n ℝ i ↦ w.1 (k₀.succAbove r) :=
    fun r ↦ (measurable_pi_apply (k₀.succAbove r)).comp measurable_fst
  let rankC : (FullCalibCondSpace n ℝ i → ℝ) → FullCalibCondSpace n ℝ i → ℝ := fun s w ↦
    ((1 + #(Finset.univ.filter fun r : Fin n ↦ s w ≤ w.1 (k₀.succAbove r)) : ℕ) : ℝ) /
      ((n + 1 : ℕ) : ℝ)
  let condA : Set (FullCalibCondSpace n ℝ i) :=
    {w | ∀ k : ℕ, evalY a w ≤ evalY (a + 1 / ((k : ℝ) + 1)) w}
  let condB : Set (FullCalibCondSpace n ℝ i) :=
    {w | ∀ k : ℕ, evalY b w ≤ evalY (b - 1 / ((k : ℝ) + 1)) w}
  let infS : FullCalibCondSpace n ℝ i → ℝ := fun w ↦ ⨅ q : ℚ, evalY (q : ℝ) w
  let g : FullCalibCondSpace n ℝ i → ℝ := fun w ↦
    if w ∈ condA then rankC (evalY a) w else if w ∈ condB then rankC (evalY b) w else rankC infS w
  have hg_meas : Measurable g := by
    have hA : MeasurableSet condA := by
      rw [show condA = ⋂ k : ℕ, {w | evalY a w ≤ evalY (a + 1 / ((k : ℝ) + 1)) w} by
        ext w; simp [condA]]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le (hevalY a) (hevalY _)
    have hB : MeasurableSet condB := by
      rw [show condB = ⋂ k : ℕ, {w | evalY b w ≤ evalY (b - 1 / ((k : ℝ) + 1)) w} by
        ext w; simp [condB]]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le (hevalY b) (hevalY _)
    exact Measurable.ite hA (measurable_rank_count fun r ↦ measurableSet_le (hevalY a) (hv r))
      (Measurable.ite hB (measurable_rank_count fun r ↦ measurableSet_le (hevalY b) (hv r))
        (measurable_rank_count fun r ↦
          measurableSet_le (Measurable.iInf fun q : ℚ ↦ hevalY (q : ℝ)) (hv r)))
  have h_eq : (fun w : {w : FullCalibCondSpace n ℝ i //
        w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
      adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C} (fullCalibPsi n i u w.1 j)) =
      fun w ↦ g w.1 := by
    funext w
    obtain ⟨Xcal, Ycal, x, hcal, hfx, hpsi⟩ :=
      exists_fullCalibPsi_eq_fullCalibratedPValue S X Y hj u w
    obtain ⟨a₀, m₀, c₀, ha₀, hS_eq⟩ := haff x
    have hf : ∀ y : ℝ, evalY y w.1 = a₀ * |y - m₀| + c₀ := fun y ↦ by
      rw [show evalY y w.1 = w.1.2 ⟨j, hj⟩ y from rfl, ← hfx y, hS_eq y]
    have hp_eq : ∀ y : ℝ, fullCalibratedPValue S Xcal Ycal x y =
        rankC (fun _ ↦ evalY y w.1) w.1 := fun y ↦ by
      rw [fullCalibratedPValue_def]; simp only [rankC, Fintype.card_fin]
      rw [show Finset.univ.filter (fun r : Fin n ↦ S y x ≤ S (Ycal r) (Xcal r)) =
          Finset.univ.filter (fun r : Fin n ↦ evalY y w.1 ≤ w.1.1 (k₀.succAbove r)) from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfx y, hcal r, evalY, k₀]]
    rw [hpsi]; simp only [g]
    split_ifs with hA hB
    · have hm : m₀ ≤ a := (affineAbs_le_iff ha₀ hf).mpr hA
      rw [adjustedPValue_excludeSet_of_isMaxOn (Set.left_mem_Icc.mpr hab)
        (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y) (fun y hy ↦
          fullCalibratedPValue_anti_score S Xcal Ycal (by
            rw [hS_eq a, hS_eq y, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hy.1])]
            nlinarith [hy.1])), hp_eq a]
    · have hm : b ≤ m₀ := (affineAbs_ge_iff ha₀ hf).mpr hB
      rw [adjustedPValue_excludeSet_of_isMaxOn (Set.right_mem_Icc.mpr hab)
        (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y) (fun y hy ↦
          fullCalibratedPValue_anti_score S Xcal Ycal (by
            rw [hS_eq b, hS_eq y, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hy.2])]
            nlinarith [hy.2])), hp_eq b]
    · have hm_mem : m₀ ∈ Set.Icc a b :=
        ⟨(lt_of_not_ge fun h ↦ hA ((affineAbs_le_iff ha₀ hf).mp h)).le,
         (lt_of_not_ge fun h ↦ hB ((affineAbs_ge_iff ha₀ hf).mp h)).le⟩
      rw [adjustedPValue_excludeSet_of_isMaxOn hm_mem
        (fun y _ ↦ fullCalibratedPValue_mem_Icc S Xcal Ycal x y) (fun y _ ↦
          fullCalibratedPValue_anti_score S Xcal Ycal (by
            rw [hS_eq m₀, hS_eq y, sub_self, abs_zero, mul_zero, zero_add]
            nlinarith [abs_nonneg (y - m₀)])), hp_eq m₀]
      have hinf : infS w.1 = evalY m₀ w.1 := by
        rw [show infS w.1 = ⨅ q : ℚ, evalY (q : ℝ) w.1 from rfl,
          affineAbs_iInf_rat ha₀ hf, hf m₀, sub_self, abs_zero, mul_zero, zero_add]
      simp only [rankC, hinf]
  rw [h_eq]; exact hg_meas.comp measurable_subtype_coe

/-- For any downward-closed `ℐ` with `Set.univ ∉ ℐ`, `α ∈ (0, 1)`, and any selected index
`i ∈ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α`, the reduced level `t` lies in `(0, 1)`,
the quantile rank `n_α := ⌈(1 - t) * (n + 1)⌉₊` satisfies `1 ≤ n_α ≤ n`, the prediction set lies
in `ℐ`, and it equals the finite real score sublevel set at `calScoreOrderStatReal ... n_α`. -/
theorem infoSPSelection_orderStat_bounds {n m : ℕ} {𝒳 𝒴 : Type*}
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (huniv : Set.univ ∉ ℐ)
    (S : 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α) :
    let t := infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α
    let n_α := ⌈(1 - t) * ((n : ℝ) + 1)⌉₊
    0 < t ∧ t < 1 ∧ 1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i ∈ ℐ ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        {y : 𝒴 | S y (X (testIdx i)) ≤
          calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α} := by
  intro t n_α
  have hpos : 0 < #(infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α) :=
    Finset.card_pos.mpr ⟨i, hi⟩
  have hle : #(infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α) ≤ m := by
    simpa using Finset.card_le_univ (infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hpos hle)
  have ht0 : 0 < t := by
    change 0 < infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α
    rw [infoSPThreshold_def, Fintype.card_fin]
    exact div_pos (mul_pos hα0 (Nat.cast_pos.mpr hpos)) hm_pos
  have ht1 : t < 1 := by
    change infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α < 1
    rw [infoSPThreshold_def, Fintype.card_fin, div_lt_one hm_pos]
    calc α * (#(infoSPSelection ℐ (fullCalibP (fun _ ↦ S) X Y) α) : ℝ)
        ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hα0.le
      _ < 1 * (m : ℝ) := mul_lt_mul_of_pos_right hα1 hm_pos
      _ = m := one_mul _
  have hnα1 : 1 ≤ n_α :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (sub_pos.mpr ht1) (by positivity))).ne'
  have hinf : (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i ∈ ℐ :=
    infoSPProc_isInformative ℐ (fullCalibP (fun _ ↦ S) X Y) hα0 hα1 hdown
      (fun j ↦ isRightContInformativeAt_fullCalibratedPValue ℐ S
        (fun r ↦ X (calIdx r)) (fun r ↦ Y (calIdx r)) (X (testIdx j))) i hi
  have hpred_er : (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
      {y : 𝒴 | (S y (X (testIdx i)) : EReal) ≤
        calScoreOrderStat (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α} := by
    rw [infoSPProc_pred]
    exact conformalPredSet_fullCalibratedPValue_eq_setOf_le S
      (fun r ↦ X (calIdx r)) (fun r ↦ Y (calIdx r)) (X (testIdx i)) ht0.le ht1.le
  have hnαn : n_α ≤ n := by
    by_contra hlt
    rw [hpred_er, calScoreOrderStat_of_lt _ (lt_of_not_ge hlt)] at hinf
    exact huniv (by simpa using hinf)
  refine ⟨ht0, ht1, hnα1, hnαn, hinf, ?_⟩
  rw [infoSPProc_pred]
  exact conformalPredSet_fullCalibratedPValue_eq_setOf_le_real S
    (fun r ↦ X (calIdx r)) (fun r ↦ Y (calIdx r)) (X (testIdx i)) ht0.le ht1.le hnα1 hnαn

/-- Joint measurability of `locallyWeightedScore μ σ` when `μ` and `σ` are measurable. -/
theorem measurable_locallyWeightedScore {n m : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ σ : 𝒳 → ℝ} (hμ : Measurable μ) (hσ_meas : Measurable σ) :
    Measurable fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ locallyWeightedScore μ σ p.2.1 p.2.2 := by
  have h_eq : (fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ locallyWeightedScore μ σ p.2.1 p.2.2) =
      fun p ↦ |p.2.1 - μ p.2.2| / σ p.2.2 := funext fun p ↦ locallyWeightedScore_def μ σ _ _
  rw [h_eq]
  exact (continuous_abs.measurable.comp ((measurable_fst.comp measurable_snd).sub
    (hμ.comp (measurable_snd.comp measurable_snd)))).div
    (hσ_meas.comp (measurable_snd.comp measurable_snd))

/-- Joint measurability of `cqrScore qlo qhi` when `qlo` and `qhi` are measurable. -/
theorem measurable_cqrScore {n m : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {qlo qhi : 𝒳 → ℝ} (hqlo : Measurable qlo) (hqhi : Measurable qhi) :
    Measurable fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ cqrScore qlo qhi p.2.1 p.2.2 := by
  have h_eq : (fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ cqrScore qlo qhi p.2.1 p.2.2) =
      fun p ↦ max (qlo p.2.2 - p.2.1) (p.2.1 - qhi p.2.2) := funext fun p ↦ cqrScore_def qlo qhi _ _
  rw [h_eq]
  exact ((hqlo.comp (measurable_snd.comp measurable_snd)).sub
    (measurable_fst.comp measurable_snd)).max
    ((measurable_fst.comp measurable_snd).sub (hqhi.comp (measurable_snd.comp measurable_snd)))

private theorem locallyWeightedScore_eq_affineAbs {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (x : 𝒳) :
    ∃ (a₀ m₀ c₀ : ℝ), 0 < a₀ ∧ ∀ y : ℝ, locallyWeightedScore μ σ y x = a₀ * |y - m₀| + c₀ :=
  ⟨1 / σ x, μ x, 0, div_pos one_pos (hσ x), fun y ↦ by rw [locallyWeightedScore_def]; ring⟩

private theorem cqrScore_eq_affineAbs {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ) (x : 𝒳) :
    ∃ (a₀ m₀ c₀ : ℝ), 0 < a₀ ∧ ∀ y : ℝ, cqrScore qlo qhi y x = a₀ * |y - m₀| + c₀ :=
  ⟨1, (qlo x + qhi x) / 2, (qlo x - qhi x) / 2, one_pos, fun y ↦ by
    rw [cqrScore_def, one_mul, abs_eq_max_neg]
    rcases le_total (qlo x - y) (y - qhi x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring⟩

/-- Sublevel set `{y | locallyWeightedScore μ σ y x ≤ s}` equals
`Set.Icc (μ x - s * σ x) (μ x + s * σ x)` when `0 < σ x`. -/
theorem sublevel_locallyWeighted_eq_Icc {𝒳 : Type*} (μ σ : 𝒳 → ℝ) (hσ : ∀ x, 0 < σ x)
    (x : 𝒳) (s : ℝ) :
    {y : ℝ | locallyWeightedScore μ σ y x ≤ s} = Set.Icc (μ x - s * σ x) (μ x + s * σ x) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, locallyWeightedScore_def, div_le_iff₀ (hσ x),
    abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Sublevel set `{y | cqrScore qlo qhi y x ≤ s}` equals `Set.Icc (qlo x - s) (qhi x + s)`. -/
theorem sublevel_cqr_eq_Icc {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ) (x : 𝒳) (s : ℝ) :
    {y : ℝ | cqrScore qlo qhi y x ≤ s} = Set.Icc (qlo x - s) (qhi x + s) := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_Icc, cqrScore_def, max_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Measurability of the `r`-th calibration score `ω ↦ S (Y ω (calIdx r)) (X ω (calIdx r))`. -/
theorem measurable_calScore {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {S : ℝ → 𝒳 → ℝ} (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × ℝ × 𝒳 ↦ S p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k)) (r : Fin n) :
    Measurable fun ω ↦ S (Y ω (calIdx r)) (X ω (calIdx r)) :=
  hS_meas.comp ((Measurable.of_eval fun k ↦
      measurable_fst.comp ((measurable_pi_apply k).comp hXY_meas)).prodMk
    ((measurable_snd.comp ((measurable_pi_apply (calIdx r)).comp hXY_meas)).prodMk
      (measurable_fst.comp ((measurable_pi_apply (calIdx r)).comp hXY_meas))))

end Helpers

/-! ### 2. Excluding `[a, b]` with locally weighted score (Corollary `cor:abexcluded`) -/

section ExcludeIccLocallyWeighted

/-- Explicit FDP identity for excluding `[a, b]`:
`informativeFDP {C | Disjoint (Set.Icc a b) C} S_sel Y_test` equals the proportion of selected
indices whose outcome lies in `[a, b]`. -/
theorem informativeFDP_excludeIcc {ι : Type*} (a b : ℝ) (S_sel : Finset ι) (Y_test : ι → ℝ) :
    informativeFDP {C : Set ℝ | Disjoint (Set.Icc a b) C} S_sel Y_test =
      ((#(S_sel.filter fun i ↦ Y_test i ∈ Set.Icc a b) : ℕ) : ℝ) /
        ((max 1 #S_sel : ℕ) : ℝ) := by
  classical
  rw [informativeFDP_def, sUnion_excludeSet,
    show (@Finset.filter ι (fun i ↦ Y_test i ∉ (Set.Icc a b)ᶜ) (Classical.decPred _) S_sel) =
      S_sel.filter (fun i ↦ Y_test i ∈ Set.Icc a b) from by
      ext i; simp only [Finset.mem_filter, Set.mem_compl_iff, not_not]]

/-- Deterministic selection formula: `InfoSP` excluding `[a, b]` with
`locallyWeightedScore μ σ` runs Benjamini--Hochberg on the explicit three-branch adjusted
`p`-values. -/
theorem infoSPSelection_excludeIcc_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ) {a b : ℝ} (hab : a ≤ b) (α : ℝ) :
    let S := locallyWeightedScore μ σ
    infoSPSelection {C : Set ℝ | Disjoint (Set.Icc a b) C} (fullCalibP (fun _ ↦ S) X Y) α =
      bhRejectionSet α fun i ↦
        if μ (X (testIdx i)) < a then fullCalibP (fun _ ↦ S) X Y i a
        else if b < μ (X (testIdx i)) then fullCalibP (fun _ ↦ S) X Y i b else 1 := by
  intro S; rw [infoSPSelection_def]; congr 1; funext i
  exact adjustedPValue_excludeIcc_locallyWeighted S μ σ hσ (fun _ _ ↦ rfl)
    (fun j ↦ X (calIdx j)) (fun j ↦ Y (calIdx j)) (X (testIdx i)) hab

/-- Deterministic interval characterization: every selected
prediction set for `locallyWeightedScore μ σ` excluding `[a, b]` is a finite-quantile closed
interval disjoint from `[a, b]`. -/
theorem infoSPProc_pred_excludeIcc_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | Disjoint (Set.Icc a b) C}
      (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α) :
    let S := locallyWeightedScore μ σ
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
          (μ (X (testIdx i)) + s * σ (X (testIdx i))) ∧
      Disjoint (Set.Icc a b) ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i) := by
  intro S ℐ n_α s
  have huniv : Set.univ ∉ ℐ := fun h ↦
    Set.disjoint_left.mp h (Set.left_mem_Icc.mpr hab) (Set.mem_univ a)
  obtain ⟨_, _, hnα1, hnαn, hinf, hpred⟩ := infoSPSelection_orderStat_bounds ℐ
    (isDownwardClosed_excludeSet (Set.Icc a b)) huniv S X Y hα0 hα1 hi
  exact ⟨hnα1, hnαn, hpred.trans (sublevel_locallyWeighted_eq_Icc μ σ hσ (X (testIdx i)) s), hinf⟩

private theorem measurable_adjustedPValue_excludeIcc_locallyWeighted {n m : ℕ} {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ σ : 𝒳 → ℝ}
    (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ : ∀ x, 0 < σ x)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    {a b : ℝ} (hab : a ≤ b) (j : Fin m) :
    Measurable fun ω ↦ adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C}
      (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) (X ω) (Y ω) j) := by
  let S := locallyWeightedScore μ σ
  have hS_meas := measurable_locallyWeightedScore (n := n) (m := m) hμ hσ_meas
  have h_eq : (fun ω ↦ adjustedPValue {C : Set ℝ | Disjoint (Set.Icc a b) C}
        (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) =
      fun ω ↦ if μ (X ω (testIdx j)) < a then fullCalibP (fun _ ↦ S) (X ω) (Y ω) j a
        else if b < μ (X ω (testIdx j)) then fullCalibP (fun _ ↦ S) (X ω) (Y ω) j b
        else 1 := funext fun ω ↦
    adjustedPValue_excludeIcc_locallyWeighted S μ σ hσ (fun _ _ ↦ rfl)
      (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)) hab
  rw [h_eq]
  have hμX : Measurable fun ω ↦ μ (X ω (testIdx j)) :=
    hμ.comp (measurable_fst.comp ((measurable_pi_apply (testIdx j)).comp hXY_meas))
  exact Measurable.ite (measurableSet_lt hμX measurable_const)
    (measurable_fullCalibP (fun _ ↦ S) X Y hS_meas hXY_meas j a)
    (Measurable.ite (measurableSet_lt measurable_const hμX)
      (measurable_fullCalibP (fun _ ↦ S) X Y hS_meas hXY_meas j b) measurable_const)

section CorAbExcluded
variable {n m : ℕ} (hm : 0 < m) {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ σ : 𝒳 → ℝ} (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ : ∀ x, 0 < σ x)
  {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
  (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
include hm hμ hσ_meas hσ hXY_meas

/-- Interval-exclusion `InfoSP` guarantees under exchangeability: for `m > 0`, locally weighted
score `S y x = |y - μ x| / σ x` with measurable `μ`, `σ` (`σ > 0`), exchangeable `(X, Y)` with
a.s. no score ties, interval `[a, b]` (`a ≤ b`), and level `α ∈ (0, 1)`, `InfoSP` with
`ℐ = {C | Disjoint (Set.Icc a b) C}` satisfies:
(i) explicit three-branch Benjamini--Hochberg selection;
(ii) informative FDR control `≤ α` (with false discovery event `Y_{n+i} ∈ [a, b]`);
(iii) every selected prediction set is `[μ x - S_{(n_α)} σ x, μ x + S_{(n_α)} σ x]` (`1 ≤ n_α ≤ n`)
disjoint from `[a, b]`;
(iv) selective FCR control `≤ α`. -/
theorem cor_abexcluded_infoSP
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S := locallyWeightedScore μ σ
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
    (∀ ω, infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        if μ (X ω (testIdx i)) < a then fullCalibP (fun _ ↦ S) (X ω) (Y ω) i a
        else if b < μ (X ω (testIdx i)) then fullCalibP (fun _ ↦ S) (X ω) (Y ω) i b else 1) ∧
    informativeFDR P ℐ (fun ω ↦ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i =
          Set.Icc (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i)))
            (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) ∧
        Disjoint (Set.Icc a b) ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i)) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro S ℐ
  have hS_meas := measurable_locallyWeightedScore (n := n) (m := m) hμ hσ_meas
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) :=
    fun j ↦ measurable_adjustedPValue_excludeIcc_locallyWeighted hμ hσ_meas hσ hXY_meas hab j
  have hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n ℝ i //
          w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j) :=
    fun _ _ hj _ ↦ measurable_adjustedPValue_excludeIcc_fullCalibPsi
      (locallyWeightedScore_eq_affineAbs μ σ hσ) X Y hab hj _
  have hsU : MeasurableSet (⋃₀ ℐ) := by rw [sUnion_excludeSet]; exact measurableSet_Icc.compl
  exact ⟨fun ω ↦ infoSPSelection_excludeIcc_locallyWeighted hσ (X ω) (Y ω) hab α,
    infoSP_fullCalib_fdr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0 hα1 hsU
      (ae_of_all P fun ω j ↦ isRightContInformativeAt_fullCalibratedPValue ℐ S
        (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)))
      hq_meas hΨ_meas,
    fun ω i hi ↦ infoSPProc_pred_excludeIcc_locallyWeighted hσ (X ω) (Y ω) hab hα0 hα1 hi,
    infoSP_fullCalib_fcr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0.le hα1 hq_meas hΨ_meas⟩

/-- Interval-exclusion `InfoSP` guarantees in the i.i.d. model: specialization of
`cor_abexcluded_infoSP` to independent and identically distributed pairs `(X_k, Y_k)`. -/
theorem cor_abexcluded_infoSP_iid
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) P)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) P P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S := locallyWeightedScore μ σ
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
    (∀ ω, infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        if μ (X ω (testIdx i)) < a then fullCalibP (fun _ ↦ S) (X ω) (Y ω) i a
        else if b < μ (X ω (testIdx i)) then fullCalibP (fun _ ↦ S) (X ω) (Y ω) i b else 1) ∧
    informativeFDR P ℐ (fun ω ↦ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i =
          Set.Icc (μ (X ω (testIdx i)) - s * σ (X ω (testIdx i)))
            (μ (X ω (testIdx i)) + s * σ (X ω (testIdx i))) ∧
        Disjoint (Set.Icc a b) ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i)) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  cor_abexcluded_infoSP hm hμ hσ_meas hσ hXY_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident) hinj hab hα0 hα1

end CorAbExcluded
end ExcludeIccLocallyWeighted

/-! ### 3. Excluding `[a, b]` with CQR score (Remark `rem-excludingintervals-scores`) -/

section ExcludeIccCQR

/-- Deterministic selection formula for excluding `[a, b]` with CQR score
`cqrScore qlo qhi y x = max (qlo x - y) (y - qhi x)`. -/
theorem infoSPSelection_excludeIcc_cqr {n m : ℕ} {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ) {a b : ℝ} (hab : a ≤ b) (α : ℝ) :
    let S := cqrScore qlo qhi
    infoSPSelection {C : Set ℝ | Disjoint (Set.Icc a b) C} (fullCalibP (fun _ ↦ S) X Y) α =
      bhRejectionSet α fun i ↦
        let mid := (qlo (X (testIdx i)) + qhi (X (testIdx i))) / 2
        if mid < a then fullCalibP (fun _ ↦ S) X Y i a
        else if b < mid then fullCalibP (fun _ ↦ S) X Y i b
        else fullCalibP (fun _ ↦ S) X Y i mid := by
  intro S; rw [infoSPSelection_def]; congr 1; funext i
  exact adjustedPValue_excludeIcc_cqr S qlo qhi (fun _ _ ↦ rfl)
    (fun j ↦ X (calIdx j)) (fun j ↦ Y (calIdx j)) (X (testIdx i)) hab

/-- Deterministic interval characterization for excluding `[a, b]` with CQR score: every selected
prediction set has the form `[qlo x - s, qhi x + s]` (`1 ≤ n_α ≤ n`) and is disjoint from `[a, b]`.
-/
theorem infoSPProc_pred_excludeIcc_cqr {n m : ℕ} {𝒳 : Type*} (qlo qhi : 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | Disjoint (Set.Icc a b) C}
      (fullCalibP (fun _ ↦ cqrScore qlo qhi) X Y) α) :
    let S := cqrScore qlo qhi
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
    let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S) X Y) α) * ((n : ℝ) + 1)⌉₊
    let s := calScoreOrderStatReal (fun j ↦ S (Y (calIdx j)) (X (calIdx j))) n_α
    1 ≤ n_α ∧ n_α ≤ n ∧
      (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i =
        Set.Icc (qlo (X (testIdx i)) - s) (qhi (X (testIdx i)) + s) ∧
      Disjoint (Set.Icc a b) ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α).pred i) := by
  intro S ℐ n_α s
  have huniv : Set.univ ∉ ℐ := fun h ↦
    Set.disjoint_left.mp h (Set.left_mem_Icc.mpr hab) (Set.mem_univ a)
  obtain ⟨_, _, hnα1, hnαn, hinf, hpred⟩ := infoSPSelection_orderStat_bounds ℐ
    (isDownwardClosed_excludeSet (Set.Icc a b)) huniv S X Y hα0 hα1 hi
  exact ⟨hnα1, hnαn, hpred.trans (sublevel_cqr_eq_Icc qlo qhi (X (testIdx i)) s), hinf⟩

/-- Conformalized quantile regression interval-exclusion guarantees under exchangeability: all four
guarantees of `InfoSP` excluding `[a, b]` (`a ≤ b`) for the CQR score `cqrScore qlo qhi` with
measurable `qlo, qhi` and `α ∈ (0, 1)`. -/
theorem rem_excludingIntervals_cqr_infoSP {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {qlo qhi : 𝒳 → ℝ} (hqlo : Measurable qlo) (hqhi : Measurable qhi)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      cqrScore qlo qhi (Y ω k) (X ω k))
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let S_cqr := cqrScore qlo qhi
    let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
    (∀ ω, infoSPSelection ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α =
      bhRejectionSet α fun i ↦
        let mid := (qlo (X ω (testIdx i)) + qhi (X ω (testIdx i))) / 2
        if mid < a then fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω) i a
        else if b < mid then fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω) i b
        else fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω) i mid) ∧
    informativeFDR P ℐ (fun ω ↦ infoSPSelection ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α ∧
    (∀ ω, ∀ i ∈ infoSPSelection ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α,
      let n_α := ⌈(1 - infoSPThreshold ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α) *
        ((n : ℝ) + 1)⌉₊
      let s := calScoreOrderStatReal (fun j ↦ S_cqr (Y ω (calIdx j)) (X ω (calIdx j))) n_α
      1 ≤ n_α ∧ n_α ≤ n ∧
        (infoSPProc ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α).pred i =
          Set.Icc (qlo (X ω (testIdx i)) - s) (qhi (X ω (testIdx i)) + s) ∧
        Disjoint (Set.Icc a b) ((infoSPProc ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α).pred i)) ∧
    selectiveFCR P (fun ω ↦ infoSPProc ℐ (fullCalibP (fun _ ↦ S_cqr) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  intro S ℐ
  have hS_meas := measurable_cqrScore (n := n) (m := m) hqlo hqhi
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) := fun j ↦ by
    have h_eq : (fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j)) =
        fun ω ↦
          let mid := (qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2
          if mid < a then fullCalibP (fun _ ↦ S) (X ω) (Y ω) j a
          else if b < mid then fullCalibP (fun _ ↦ S) (X ω) (Y ω) j b
          else fullCalibP (fun _ ↦ S) (X ω) (Y ω) j mid := funext fun ω ↦
      adjustedPValue_excludeIcc_cqr S qlo qhi (fun _ _ ↦ rfl)
        (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)) hab
    rw [h_eq]
    have hX_j : Measurable fun ω ↦ X ω (testIdx j) :=
      measurable_fst.comp ((measurable_pi_apply (testIdx j)).comp hXY_meas)
    have hmid : Measurable fun ω ↦ (qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2 :=
      ((hqlo.comp hX_j).add (hqhi.comp hX_j)).div_const 2
    have hSmid : Measurable fun ω ↦
        S ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) (X ω (testIdx j)) := by
      have h_eq' : (fun ω ↦
            S ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) (X ω (testIdx j))) =
          fun ω ↦ (qlo (X ω (testIdx j)) - qhi (X ω (testIdx j))) / 2 := funext fun ω ↦ by
        rw [show S _ _ = cqrScore qlo qhi _ _ from rfl, cqrScore_def,
          show qlo (X ω (testIdx j)) - (qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2 =
            (qlo (X ω (testIdx j)) - qhi (X ω (testIdx j))) / 2 by ring,
          show (qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2 - qhi (X ω (testIdx j)) =
            (qlo (X ω (testIdx j)) - qhi (X ω (testIdx j))) / 2 by ring, max_self]
      rw [h_eq']; exact ((hqlo.comp hX_j).sub (hqhi.comp hX_j)).div_const 2
    have hp_mid : Measurable fun ω ↦
        fullCalibP (fun _ ↦ S) (X ω) (Y ω) j
          ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) := by
      have h_eq' : (fun ω ↦ fullCalibP (fun _ ↦ S) (X ω) (Y ω) j
            ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2)) =
          fun ω ↦ ((1 + #(@Finset.filter (Fin n)
            (fun r ↦ S ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) (X ω (testIdx j)) ≤
              S (Y ω (calIdx r)) (X ω (calIdx r)))
            (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := funext fun ω ↦ by
        have hp : fullCalibP (fun _ ↦ S) (X ω) (Y ω) j
            ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) =
            fullCalibratedPValue S (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r))
              (X ω (testIdx j)) ((qlo (X ω (testIdx j)) + qhi (X ω (testIdx j))) / 2) := rfl
        rw [hp, fullCalibratedPValue_def]; simp only [Fintype.card_fin]
      rw [h_eq']
      exact measurable_rank_count fun r ↦
        measurableSet_le hSmid (measurable_calScore hS_meas hXY_meas r)
    exact Measurable.ite (measurableSet_lt hmid measurable_const)
      (measurable_fullCalibP (fun _ ↦ S) X Y hS_meas hXY_meas j a)
      (Measurable.ite (measurableSet_lt measurable_const hmid)
        (measurable_fullCalibP (fun _ ↦ S) X Y hS_meas hXY_meas j b) hp_mid)
  have hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : {w : FullCalibCondSpace n ℝ i //
          w ∈ Set.range fun ω ↦ fullCalibW (fun _ ↦ S) (X ω) (Y ω) i} ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w.1 j) :=
    fun _ _ hj _ ↦ measurable_adjustedPValue_excludeIcc_fullCalibPsi
      (cqrScore_eq_affineAbs qlo qhi) X Y hab hj _
  have hsU : MeasurableSet (⋃₀ ℐ) := by rw [sUnion_excludeSet]; exact measurableSet_Icc.compl
  exact ⟨fun ω ↦ infoSPSelection_excludeIcc_cqr qlo qhi (X ω) (Y ω) hab α,
    infoSP_fullCalib_fdr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0 hα1 hsU
      (ae_of_all P fun ω j ↦ isRightContInformativeAt_fullCalibratedPValue ℐ S
        (fun r ↦ X ω (calIdx r)) (fun r ↦ Y ω (calIdx r)) (X ω (testIdx j)))
      hq_meas hΨ_meas,
    fun ω i hi ↦ infoSPProc_pred_excludeIcc_cqr qlo qhi (X ω) (Y ω) hab hα0 hα1 hi,
    infoSP_fullCalib_fcr_le hm (isPermInvariantScore_const S) hS_meas hXY_meas h_exch hinj ℐ
      (isDownwardClosed_excludeSet _) hα0.le hα1 hq_meas hΨ_meas⟩

end ExcludeIccCQR

/-! ### 4. Directional FDR for two-sided regression intervals (Remark `rem:predictioninterval`) -/

section DirectionalFDR

/-- Directional decision rule `D_i = 1{C ⊆ (-∞, a)} + 3 * 1{C ⊆ (b, +∞)}` associated with a
regression prediction set `C : Set ℝ` and reference band `[a, b]`. -/
noncomputable def regressionDirRule (a b : ℝ) (C : Set ℝ) : ℕ :=
  (@ite ℕ (C ⊆ Set.Iio a) (Classical.propDecidable _) 1 0) +
    3 * (@ite ℕ (C ⊆ Set.Ioi b) (Classical.propDecidable _) 1 0)

/-- Definitional equality for `regressionDirRule`. -/
theorem regressionDirRule_def (a b : ℝ) (C : Set ℝ) :
    regressionDirRule a b C =
      (@ite ℕ (C ⊆ Set.Iio a) (Classical.propDecidable _) 1 0) +
        3 * (@ite ℕ (C ⊆ Set.Ioi b) (Classical.propDecidable _) 1 0) := rfl

/-- Directional false discovery proportion for a selective regression prediction procedure `R`:
`(∑_{i ∈ R.sel} (1{D_i = 1 ∧ a < Y i} + 1{D_i = 3 ∧ Y i < b})) / max 1 #R.sel`. -/
noncomputable def regressionDirFDP {ι : Type*} (a b : ℝ) (R : SelectivePredSet ι ℝ)
    (Y : ι → ℝ) : ℝ :=
  (∑ i ∈ R.sel,
    ((@ite ℝ (regressionDirRule a b (R.pred i) = 1 ∧ a < Y i) (Classical.propDecidable _) 1 0) +
      (@ite ℝ (regressionDirRule a b (R.pred i) = 3 ∧ Y i < b) (Classical.propDecidable _) 1 0))) /
    ((max 1 #R.sel : ℕ) : ℝ)

/-- Definitional equality for `regressionDirFDP`. -/
theorem regressionDirFDP_def {ι : Type*} (a b : ℝ) (R : SelectivePredSet ι ℝ) (Y : ι → ℝ) :
    regressionDirFDP a b R Y =
      (∑ i ∈ R.sel,
        ((@ite ℝ (regressionDirRule a b (R.pred i) = 1 ∧ a < Y i)
            (Classical.propDecidable _) 1 0) +
          (@ite ℝ (regressionDirRule a b (R.pred i) = 3 ∧ Y i < b)
            (Classical.propDecidable _) 1 0))) /
      ((max 1 #R.sel : ℕ) : ℝ) := rfl

/-- Directional false discovery rate for a selective regression prediction procedure `R`:
`∫ ω, regressionDirFDP a b (R ω) (Y ω) ∂P`. -/
noncomputable def regressionDirFDR {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : ℝ) (R : Ω → SelectivePredSet ι ℝ) (Y : Ω → ι → ℝ) : ℝ :=
  ∫ ω, regressionDirFDP a b (R ω) (Y ω) ∂P

/-- Definitional equality for `regressionDirFDR`. -/
theorem regressionDirFDR_def {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : ℝ) (R : Ω → SelectivePredSet ι ℝ) (Y : Ω → ι → ℝ) :
    regressionDirFDR P a b R Y = ∫ ω, regressionDirFDP a b (R ω) (Y ω) ∂P := rfl

/-- Pointwise comparison `regressionDirFDP a b R Y ≤ selectiveFCP R Y` for any selective
prediction set procedure `R` and any thresholds `a, b : ℝ`. -/
theorem regressionDirFDP_le_selectiveFCP {ι : Type*} (a b : ℝ) (R : SelectivePredSet ι ℝ)
    (Y : ι → ℝ) : regressionDirFDP a b R Y ≤ selectiveFCP R Y := by
  classical
  rw [regressionDirFDP_def, selectiveFCP_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : regressionDirRule a b (R.pred i) = 1 → R.pred i ⊆ Set.Iio a := by
    rw [regressionDirRule_def]
    by_cases hA : R.pred i ⊆ Set.Iio a <;> by_cases hB : R.pred i ⊆ Set.Ioi b <;> simp [hA, hB]
  have h3 : regressionDirRule a b (R.pred i) = 3 → R.pred i ⊆ Set.Ioi b := by
    rw [regressionDirRule_def]
    by_cases hA : R.pred i ⊆ Set.Iio a <;> by_cases hB : R.pred i ⊆ Set.Ioi b <;> simp [hA, hB]
  by_cases c1 : regressionDirRule a b (R.pred i) = 1 ∧ a < Y i
  · have hnot : Y i ∉ R.pred i := fun hmem ↦ (not_lt.mpr (h1 c1.1 hmem).le) c1.2
    simp [c1, hnot]
  · by_cases c3 : regressionDirRule a b (R.pred i) = 3 ∧ Y i < b
    · have hnot : Y i ∉ R.pred i := fun hmem ↦ (not_lt.mpr (h3 c3.1 hmem).le) c3.2
      simp [c3, hnot]
    · simp only [c1, c3, ↓reduceIte, add_zero]; split_ifs <;> norm_num

/-- On every selected index `i` of `InfoSP` excluding `[a, b]` with `locallyWeightedScore μ σ`,
the directional rule `regressionDirRule a b` evaluates non-degenerately to `1` if `μ x < a` and
`3` otherwise (`b < μ x`). -/
theorem regressionDirRule_infoSP_locallyWeighted {n m : ℕ} {𝒳 : Type*}
    {μ σ : 𝒳 → ℝ} (hσ : ∀ x, 0 < σ x)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → ℝ)
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set ℝ | Disjoint (Set.Icc a b) C}
      (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α) :
    regressionDirRule a b
      ((infoSPProc {C : Set ℝ | Disjoint (Set.Icc a b) C}
        (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α).pred i) =
      if μ (X (testIdx i)) < a then 1 else 3 := by
  classical
  obtain ⟨hnα1, hnαn, hpred, hdisj⟩ :=
    infoSPProc_pred_excludeIcc_locallyWeighted hσ X Y hab hα0 hα1 hi
  set n_α := ⌈(1 - infoSPThreshold {C : Set ℝ | Disjoint (Set.Icc a b) C}
    (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) X Y) α) * ((n : ℝ) + 1)⌉₊
  set s := calScoreOrderStatReal
    (fun j ↦ locallyWeightedScore μ σ (Y (calIdx j)) (X (calIdx j))) n_α
  have hs_nn : 0 ≤ s := by
    rw [show s = calScoreOrderStatReal
      (fun j ↦ locallyWeightedScore μ σ (Y (calIdx j)) (X (calIdx j))) n_α from rfl,
      calScoreOrderStatReal_def]
    split_ifs with h
    · rw [locallyWeightedScore_def]; exact div_nonneg (abs_nonneg _) (hσ _).le
    · exact absurd ⟨hnα1, hnαn⟩ h
  have hrad : 0 ≤ s * σ (X (testIdx i)) := mul_nonneg hs_nn (hσ _).le
  have hμ_mem : μ (X (testIdx i)) ∈ Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
      (μ (X (testIdx i)) + s * σ (X (testIdx i))) := ⟨by linarith, by linarith⟩
  rw [hpred] at hdisj ⊢; rw [regressionDirRule_def]
  by_cases hlt : μ (X (testIdx i)) < a
  · have hsub : Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
        (μ (X (testIdx i)) + s * σ (X (testIdx i))) ⊆ Set.Iio a := fun y hy ↦ by
      by_contra hge
      exact Set.disjoint_left.mp hdisj (Set.left_mem_Icc.mpr hab)
        ⟨by linarith [hμ_mem.1], (not_lt.mp hge).trans hy.2⟩
    have hnot : ¬ Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
        (μ (X (testIdx i)) + s * σ (X (testIdx i))) ⊆ Set.Ioi b := fun h ↦ by
      have : b < μ (X (testIdx i)) := h hμ_mem; linarith
    simp [hlt, hsub, hnot]
  · have hb_lt : b < μ (X (testIdx i)) := by
      by_contra hle; exact Set.disjoint_left.mp hdisj ⟨le_of_not_gt hlt, not_lt.mp hle⟩ hμ_mem
    have hsub : Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
        (μ (X (testIdx i)) + s * σ (X (testIdx i))) ⊆ Set.Ioi b := fun y hy ↦ by
      by_contra hle
      exact Set.disjoint_left.mp hdisj (Set.right_mem_Icc.mpr hab)
        ⟨hy.1.trans (not_lt.mp hle), by linarith [hμ_mem.2]⟩
    have hnot : ¬ Set.Icc (μ (X (testIdx i)) - s * σ (X (testIdx i)))
        (μ (X (testIdx i)) + s * σ (X (testIdx i))) ⊆ Set.Iio a := fun h ↦ by
      have : μ (X (testIdx i)) < a := h hμ_mem; linarith
    simp [hlt, hsub, hnot]

/-- Regression directional FDR control under exchangeability: for `locallyWeightedScore μ σ`
excluding `[a, b]`, `InfoSP` paired with `regressionDirRule` controls directional FDR at `α`. -/
theorem rem_predictionInterval_dirFDR_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : 𝒳 → ℝ} (hμ : Measurable μ) (hσ_meas : Measurable σ) (hσ : ∀ x, 0 < σ x)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → ℝ}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) P)
    (hinj : ∀ᵐ ω ∂P, Function.Injective fun k : Fin (n + m) ↦
      locallyWeightedScore μ σ (Y ω k) (X ω k))
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    regressionDirFDR P a b
      (fun ω ↦ infoSPProc {C : Set ℝ | Disjoint (Set.Icc a b) C}
        (fullCalibP (fun _ ↦ locallyWeightedScore μ σ) (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  classical
  let S := locallyWeightedScore μ σ
  let ℐ : Set (Set ℝ) := {C : Set ℝ | Disjoint (Set.Icc a b) C}
  have hS_meas := measurable_locallyWeightedScore (n := n) (m := m) hμ hσ_meas
  have hq_meas : ∀ j : Fin m,
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω) j) :=
    fun j ↦ measurable_adjustedPValue_excludeIcc_locallyWeighted hμ hσ_meas hσ hXY_meas hab j
  let sel : Ω → Finset (Fin m) := fun ω ↦ infoSPSelection ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α hq_meas
  have hdir_meas : Measurable fun ω ↦
      regressionDirFDP a b (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
        (fun i ↦ Y ω (testIdx i)) := by
    have h_eq : (fun ω ↦
        regressionDirFDP a b (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
          (fun i ↦ Y ω (testIdx i))) =
        fun ω ↦ (∑ i : Fin m, if i ∈ sel ω then
            (if μ (X ω (testIdx i)) < a ∧ a < Y ω (testIdx i) then (1 : ℝ) else 0) +
            (if ¬ μ (X ω (testIdx i)) < a ∧ Y ω (testIdx i) < b then (1 : ℝ) else 0)
          else 0) / ((max 1 #(sel ω) : ℕ) : ℝ) := by
      funext ω; rw [regressionDirFDP_def, infoSPProc_sel]; congr 1; symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hD : regressionDirRule a b
            ((infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α).pred i) =
            if μ (X ω (testIdx i)) < a then 1 else 3 :=
          regressionDirRule_infoSP_locallyWeighted hσ (X ω) (Y ω) hab hα0 hα1 hi
        have hi' : i ∈ sel ω := hi
        rw [hD]
        simp only [hi', ↓reduceIte]
        by_cases hlt : μ (X ω (testIdx i)) < a <;>
          by_cases ha : a < Y ω (testIdx i) <;>
          by_cases hb : Y ω (testIdx i) < b <;> simp [hlt, ha, hb]
      · intro i _ hi
        split_ifs
        rfl
    rw [h_eq]
    have hnum : Measurable fun ω ↦ ∑ i : Fin m, if i ∈ sel ω then
        (if μ (X ω (testIdx i)) < a ∧ a < Y ω (testIdx i) then (1 : ℝ) else 0) +
        (if ¬ μ (X ω (testIdx i)) < a ∧ Y ω (testIdx i) < b then (1 : ℝ) else 0)
        else 0 := Finset.measurable_fun_sum Finset.univ fun i _ ↦ by
      have hmem : MeasurableSet {ω | i ∈ sel ω} :=
        (Set.toFinite {T : Finset (Fin m) | i ∈ T}).measurableSet.preimage hsel_meas
      have hμX : Measurable fun ω ↦ μ (X ω (testIdx i)) :=
        hμ.comp (measurable_fst.comp ((measurable_pi_apply (testIdx i)).comp hXY_meas))
      have hY : Measurable fun ω ↦ Y ω (testIdx i) :=
        measurable_snd.comp ((measurable_pi_apply (testIdx i)).comp hXY_meas)
      exact Measurable.ite hmem
        ((Measurable.ite ((measurableSet_lt hμX measurable_const).inter
            (measurableSet_lt measurable_const hY)) measurable_const measurable_const).add
          (Measurable.ite ((measurableSet_lt hμX measurable_const).compl.inter
            (measurableSet_lt hY measurable_const)) measurable_const measurable_const))
        measurable_const
    have hden : Measurable fun T : Finset (Fin m) ↦ ((max 1 #T : ℕ) : ℝ) :=
      fun _ _ ↦ (Set.toFinite _).measurableSet
    exact hnum.div (hden.comp hsel_meas)
  have hint_dir : Integrable (fun ω ↦
      regressionDirFDP a b (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
        (fun i ↦ Y ω (testIdx i))) P := by
    refine Integrable.of_bound hdir_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ regressionDirFDP a b (infoSPProc ℐ (fullCalibP (fun _ ↦ S) (X ω) (Y ω)) α)
        (fun i ↦ Y ω (testIdx i)) := by
      rw [regressionDirFDP_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    exact (regressionDirFDP_le_selectiveFCP a b _ _).trans (selectiveFCP_le_one _ _)
  have hint_fcp := integrable_selectiveFCP_infoSPProc (μ := P) ℐ α hq_meas
    (fun i ↦ measurable_fullCalibP_true (fun _ ↦ S) X Y hS_meas hXY_meas i)
  have hfcr := (cor_abexcluded_infoSP hm hμ hσ_meas hσ hXY_meas h_exch hinj hab hα0 hα1).2.2.2
  rw [regressionDirFDR_def]
  exact (integral_mono hint_dir hint_fcp fun ω ↦ regressionDirFDP_le_selectiveFCP a b _ _).trans
    hfcr

end DirectionalFDR

end Papers.arxiv_2403_12295
