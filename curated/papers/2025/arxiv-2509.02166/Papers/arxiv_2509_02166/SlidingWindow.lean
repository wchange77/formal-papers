module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum-Range Subset Selection and Sliding-Window Placement

This module formalizes Section III.C ("Algorithm Design") of Zhou et al.,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`):

1. **Minimum-Range Subset Selection Problem (P2)**:
   `CoversAll` requires a nonempty subset `S : Finset ℝ` intersecting every receive antenna's
   candidate set `X m` (`m : Fin M`), `finsetSpan` measures the spatial range
   `max(S) - min(S)`, and `IsMinRangeSelection` characterizes global optimality.
2. **Midpoint Placement Rule**:
   `midpointOfFinset` places the pinching antenna at `(max(S) + min(S)) / 2`, lying within
   `finsetSpan S / 2` of every element of `S` (and hence of at least one candidate in each `X m`),
   while preserving one-sided feasible-region bounds `Set.Ici b` and `Set.Iic b`.
3. **Sliding-Window Algorithm — Exact Global Optimality & Linear Pointer Complexity**:
   `slidingWindowSearch` and `slidingWindowSelectList` (with `slidingWindowSelect` instantiated
   via `sortedCandidates` using `coordLe`) merge tagged candidate positions `(v, m)`, sort by
   coordinate, and scan with two pointers `pL, pR` minimizing spatial span. Under standard Lean
   axioms, `isMinRangeSelection_slidingWindowSelectList` and
   `isMinRangeSelection_slidingWindowSelect` prove exact global optimality whenever `0 < M`, each
   `X m` is nonempty, and `arr` is any sorted permutation of `taggedCandidates X`;
   `midpoint_slidingWindowSelectList_ge`/`le` establish feasible-region preservation; and
   `slidingWindowSteps_le`, `slidingWindowSteps_perm_le`, and `multiPASlidingWindowSteps_perm_le`
   bound pointer increments by `2 * arr.length` (`≤ 2 * M * Z` per PA and
   `≤ (N - 1) * (2 * M * Z)` across `N - 1` sequential PA placements).
4. **Counterexamples to Literal Index-Difference Algorithm 1**:
   `slidingWindowIndexDiffSelect` formalizes Algorithm 1's literal index-difference test
   `pR - pL < W_min`, together with explicit 2-antenna (`X 0 = {0, 10}`, `X 1 = {5, 11}`),
   3-antenna (`X 0 = {0, 10}`, `X 1 = {2.5, 10.1, 10.15}`, `X 2 = {5, 10.2}`), and uniform-size
   (`Ztilde = 3`, `counterexampleX3Uniform`) counterexamples where `pR - pL` selects a suboptimal
   window of span `5` over optimal windows of spans `1` and `0.2`.

## Main declarations

* `Papers.arxiv_2509_02166.CoversAll`, `Papers.arxiv_2509_02166.finsetSpan`,
  `Papers.arxiv_2509_02166.IsMinRangeSelection`.
* `Papers.arxiv_2509_02166.midpointOfFinset`,
  `Papers.arxiv_2509_02166.abs_sub_midpointOfFinset_le_half_span`,
  `Papers.arxiv_2509_02166.exists_near_midpointOfFinset`,
  `Papers.arxiv_2509_02166.midpointOfFinset_ge_of_subset_Ici`,
  `Papers.arxiv_2509_02166.midpointOfFinset_le_of_subset_Iic`.
* `Papers.arxiv_2509_02166.coordLe`, `Papers.arxiv_2509_02166.sortedCandidates`,
  `Papers.arxiv_2509_02166.slidingWindowSearch`,
  `Papers.arxiv_2509_02166.slidingWindowSelectList`,
  `Papers.arxiv_2509_02166.slidingWindowSelect`,
  `Papers.arxiv_2509_02166.isMinRangeSelection_slidingWindowSelectList`,
  `Papers.arxiv_2509_02166.isMinRangeSelection_slidingWindowSelect`,
  `Papers.arxiv_2509_02166.midpoint_slidingWindowSelectList_ge`,
  `Papers.arxiv_2509_02166.midpoint_slidingWindowSelectList_le`,
  `Papers.arxiv_2509_02166.midpoint_slidingWindowSelect_ge`,
  `Papers.arxiv_2509_02166.midpoint_slidingWindowSelect_le`,
  `Papers.arxiv_2509_02166.slidingWindowSteps`,
  `Papers.arxiv_2509_02166.slidingWindowSteps_le`,
  `Papers.arxiv_2509_02166.slidingWindowSteps_perm_le`,
  `Papers.arxiv_2509_02166.slidingWindowSteps_sortedCandidates_le`,
  `Papers.arxiv_2509_02166.multiPASlidingWindowSteps_perm_le`,
  `Papers.arxiv_2509_02166.multiPASlidingWindowSteps_le`.
* `Papers.arxiv_2509_02166.slidingWindowIndexDiffSelect`,
  `Papers.arxiv_2509_02166.counterexampleX2`,
  `Papers.arxiv_2509_02166.not_isMinRangeSelection_slidingWindowIndexDiffSelect_two`,
  `Papers.arxiv_2509_02166.counterexampleX3`,
  `Papers.arxiv_2509_02166.not_isMinRangeSelection_slidingWindowIndexDiffSelect_three`,
  `Papers.arxiv_2509_02166.counterexampleX3Uniform`,
  `Papers.arxiv_2509_02166.not_isMinRangeSelection_slidingWindowIndexDiffSelect_three_uniform`.

## Source correspondence

* Section III.C ("Algorithm Design"), Problem (P2) (Eq. (20)):
  `CoversAll`, `finsetSpan`, `IsMinRangeSelection`.
* Section III.C, Midpoint Placement Rule (`x^o_{\pi(k)} = (max(S^o) + min(S^o)) / 2`):
  `midpointOfFinset`, `abs_sub_midpointOfFinset_le_half_span`, `exists_near_midpointOfFinset`,
  `midpointOfFinset_ge_of_subset_Ici`, `midpointOfFinset_le_of_subset_Iic`.
* Section III.C, Algorithm 1 & Complexity Analysis:
  `coordLe`, `sortedCandidates`, `slidingWindowSearch`, `slidingWindowSelectList`,
  `slidingWindowSelect`, `isMinRangeSelection_slidingWindowSelectList`,
  `isMinRangeSelection_slidingWindowSelect`, `slidingWindowSteps_le`,
  `slidingWindowSteps_perm_le`, `slidingWindowSteps_sortedCandidates_le`,
  `multiPASlidingWindowSteps_perm_le`, `multiPASlidingWindowSteps_le`.

## Formalization Notes

* In Algorithm 1 of `arXiv:2509.02166v1`, the update test
  and window-length tracker are written using the index difference `p_R - p_L < W_{\min}` and
  `W_{\min} = p_R - p_L` rather than the spatial span `x_{p_R} - x_{p_L} < W_{\min}`. Because
  sorted candidate positions are non-uniformly spaced, minimizing `p_R - p_L` can select a
  strictly suboptimal window (formalized in `slidingWindowIndexDiffSelect`,
  `not_isMinRangeSelection_slidingWindowIndexDiffSelect_two`,
  `not_isMinRangeSelection_slidingWindowIndexDiffSelect_three`, and
  `not_isMinRangeSelection_slidingWindowIndexDiffSelect_three_uniform`). Replacing the index
  difference with the spatial span `x_{p_R} - x_{p_L}` yields exact global optimality
  (`isMinRangeSelection_slidingWindowSelectList`, `isMinRangeSelection_slidingWindowSelect`).
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

/-! ### Minimum-Range Subset Selection -/

/-- A subset `S : Finset ℝ` covers all receive antennas `m : Fin M` if `S` is nonempty and
intersects every candidate set `X m`. -/
def CoversAll {M : ℕ} (X : Fin M → Finset ℝ) (S : Finset ℝ) : Prop :=
  S.Nonempty ∧ ∀ m : Fin M, (X m ∩ S).Nonempty

/-- Unfolding characterization of `CoversAll`. -/
theorem coversAll_iff {M : ℕ} {X : Fin M → Finset ℝ} {S : Finset ℝ} :
    CoversAll X S ↔ S.Nonempty ∧ ∀ m : Fin M, ∃ y ∈ X m, y ∈ S := by
  simp [CoversAll, Finset.Nonempty, Finset.mem_inter]

/-- Any superset of a covering subset also covers all receive antennas. -/
theorem CoversAll.mono {M : ℕ} {X : Fin M → Finset ℝ} {S T : Finset ℝ}
    (hS : CoversAll X S) (hST : S ⊆ T) : CoversAll X T := by
  refine ⟨hS.1.mono hST, fun m ↦ ?_⟩
  obtain ⟨y, hy⟩ := hS.2 m
  rw [Finset.mem_inter] at hy
  exact ⟨y, Finset.mem_inter.mpr ⟨hy.1, hST hy.2⟩⟩

/-- Spatial span `max(S) - min(S)` of a finite set of real numbers, defaulting to `0` on `∅`. -/
noncomputable def finsetSpan (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

/-- Evaluation of `finsetSpan` on a nonempty finite set. -/
@[simp]
theorem finsetSpan_of_nonempty {S : Finset ℝ} (hS : S.Nonempty) :
    finsetSpan S = S.max' hS - S.min' hS := dite_eq_left hS

/-- The empty set has zero spatial span. -/
@[simp]
theorem finsetSpan_empty : finsetSpan ∅ = 0 := by simp [finsetSpan]

/-- Any singleton has zero spatial span. -/
theorem finsetSpan_singleton (x : ℝ) : finsetSpan {x} = 0 := by simp

/-- The spatial span of any finite set of real numbers is non-negative. -/
theorem finsetSpan_nonneg (S : Finset ℝ) : 0 ≤ finsetSpan S := by
  by_cases hS : S.Nonempty
  · rw [finsetSpan_of_nonempty hS]; linarith [Finset.min'_le_max' S hS]
  · simp [finsetSpan, hS]

/-- Spatial span is monotone under inclusion of nonempty finite sets. -/
theorem finsetSpan_mono {S T : Finset ℝ} (hS : S.Nonempty) (hST : S ⊆ T) :
    finsetSpan S ≤ finsetSpan T := by
  have hT : T.Nonempty := hS.mono hST
  rw [finsetSpan_of_nonempty hS, finsetSpan_of_nonempty hT]
  have hmin : T.min' hT ≤ S.min' hS :=
    Finset.le_min' S hS (T.min' hT) (fun y hy ↦ Finset.min'_le T y (hST hy))
  have hmax : S.max' hS ≤ T.max' hT :=
    Finset.max'_le S hS (T.max' hT) (fun y hy ↦ Finset.le_max' T y (hST hy))
  linarith

/-- Any two elements of `S` differ in absolute value by at most `finsetSpan S`. -/
theorem abs_sub_le_finsetSpan {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |x - y| ≤ finsetSpan S := by
  rw [finsetSpan_of_nonempty ⟨x, hx⟩]
  exact abs_le.mpr
    ⟨by linarith [Finset.min'_le S x hx, Finset.le_max' S y hy],
     by linarith [Finset.le_max' S x hx, Finset.min'_le S y hy]⟩

/-- Upper bound on `finsetSpan S` from lower and upper element bounds. -/
theorem finsetSpan_le_of_bounds {S : Finset ℝ} (hS : S.Nonempty) {a b : ℝ}
    (ha : ∀ x ∈ S, a ≤ x) (hb : ∀ x ∈ S, x ≤ b) : finsetSpan S ≤ b - a := by
  rw [finsetSpan_of_nonempty hS]
  linarith [Finset.le_min' S hS a ha, Finset.max'_le S hS b hb]

/-- Exact formula for `finsetSpan S` when lower and upper bounds belong to `S`. -/
theorem finsetSpan_eq_of_mem_bounds {S : Finset ℝ} {a b : ℝ}
    (haS : a ∈ S) (hbS : b ∈ S) (ha : ∀ x ∈ S, a ≤ x) (hb : ∀ x ∈ S, x ≤ b) :
    finsetSpan S = b - a := by
  have hS : S.Nonempty := ⟨a, haS⟩
  apply le_antisymm (finsetSpan_le_of_bounds hS ha hb)
  rw [finsetSpan_of_nonempty hS]
  linarith [Finset.min'_le S a haS, Finset.le_max' S b hbS]

/-- Optimality predicate for the minimum-range subset selection problem: `S` covers all
candidate sets `X m` and minimizes `finsetSpan` among all covering subsets. -/
def IsMinRangeSelection {M : ℕ} (X : Fin M → Finset ℝ) (S : Finset ℝ) : Prop :=
  CoversAll X S ∧ ∀ T : Finset ℝ, CoversAll X T → finsetSpan S ≤ finsetSpan T

/-- Unfolding characterization of `IsMinRangeSelection`. -/
theorem isMinRangeSelection_iff {M : ℕ} {X : Fin M → Finset ℝ} {S : Finset ℝ} :
    IsMinRangeSelection X S ↔
      CoversAll X S ∧ ∀ T : Finset ℝ, CoversAll X T → finsetSpan S ≤ finsetSpan T := Iff.rfl

/-! ### Midpoint Placement Rule -/

/-- Midpoint `(max(S) + min(S)) / 2` of a nonempty finite set of real numbers. -/
noncomputable def midpointOfFinset (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  (S.max' hS + S.min' hS) / 2

/-- Definitional unfolding of `midpointOfFinset`. -/
theorem midpointOfFinset_def (S : Finset ℝ) (hS : S.Nonempty) :
    midpointOfFinset S hS = (S.max' hS + S.min' hS) / 2 := rfl

/-- The midpoint of `S` is at least `min(S)`. -/
theorem min'_le_midpointOfFinset (S : Finset ℝ) (hS : S.Nonempty) :
    S.min' hS ≤ midpointOfFinset S hS := by
  unfold midpointOfFinset; linarith [Finset.min'_le_max' S hS]

/-- The midpoint of `S` is at most `max(S)`. -/
theorem midpointOfFinset_le_max' (S : Finset ℝ) (hS : S.Nonempty) :
    midpointOfFinset S hS ≤ S.max' hS := by
  unfold midpointOfFinset; linarith [Finset.min'_le_max' S hS]

/-- Every element of `S` lies within half the spatial span of `midpointOfFinset S hS`. -/
theorem abs_sub_midpointOfFinset_le_half_span (S : Finset ℝ) (hS : S.Nonempty) :
    ∀ y ∈ S, |y - midpointOfFinset S hS| ≤ finsetSpan S / 2 := by
  intro y hy; rw [finsetSpan_of_nonempty hS]; unfold midpointOfFinset
  exact abs_le.mpr
    ⟨by linarith [Finset.min'_le S y hy], by linarith [Finset.le_max' S y hy]⟩

/-- For any covering subset `S`, every receive antenna `m` has a candidate position within
`finsetSpan S / 2` of `midpointOfFinset S hCov.1`. -/
theorem exists_near_midpointOfFinset {M : ℕ} {X : Fin M → Finset ℝ} {S : Finset ℝ}
    (hCov : CoversAll X S) :
    ∀ m : Fin M, ∃ y ∈ X m, |y - midpointOfFinset S hCov.1| ≤ finsetSpan S / 2 := by
  intro m; obtain ⟨y, hy⟩ := hCov.2 m; rw [Finset.mem_inter] at hy
  exact ⟨y, hy.1, abs_sub_midpointOfFinset_le_half_span S hCov.1 y hy.2⟩

/-- If every candidate set `X m` lies in `Set.Ici b` and `S ⊆ ⋃ m, X m` is nonempty, then the
midpoint of `S` lies in `Set.Ici b`. -/
theorem midpointOfFinset_ge_of_subset_Ici {M : ℕ} {X : Fin M → Finset ℝ} {S : Finset ℝ} {b : ℝ}
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Ici b)
    (hSub : (S : Set ℝ) ⊆ ⋃ m : Fin M, (X m : Set ℝ)) (hS : S.Nonempty) :
    b ≤ midpointOfFinset S hS := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hSub (Finset.min'_mem S hS))
  exact le_trans (hX m hm) (min'_le_midpointOfFinset S hS)

/-- If every candidate set `X m` lies in `Set.Iic b` and `S ⊆ ⋃ m, X m` is nonempty, then the
midpoint of `S` lies in `Set.Iic b`. -/
theorem midpointOfFinset_le_of_subset_Iic {M : ℕ} {X : Fin M → Finset ℝ} {S : Finset ℝ} {b : ℝ}
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Iic b)
    (hSub : (S : Set ℝ) ⊆ ⋃ m : Fin M, (X m : Set ℝ)) (hS : S.Nonempty) :
    midpointOfFinset S hS ≤ b := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hSub (Finset.max'_mem S hS))
  exact le_trans (midpointOfFinset_le_max' S hS) (hX m hm)

/-! ### Sliding-Window Algorithm -/

/-- Tagged candidate positions `(v, m)` collected across all receive antennas `m : Fin M`. -/
noncomputable def taggedCandidates {M : ℕ} (X : Fin M → Finset ℝ) : List (ℝ × Fin M) :=
  (List.finRange M).flatMap (fun m ↦ (X m).toList.map (fun v ↦ (v, m)))

/-- Definitional unfolding of `taggedCandidates`. -/
theorem taggedCandidates_def {M : ℕ} (X : Fin M → Finset ℝ) :
    taggedCandidates X =
      (List.finRange M).flatMap (fun m ↦ (X m).toList.map (fun v ↦ (v, m))) := rfl

/-- Boolean coordinate comparison `a.1 ≤ b.1` for tagged candidate pairs `(v, m)`. -/
noncomputable def coordLe {M : ℕ} (a b : ℝ × Fin M) : Bool :=
  @decide (a.1 ≤ b.1) (Classical.propDecidable _)

/-- Definitional unfolding of `coordLe`. -/
theorem coordLe_def {M : ℕ} (a b : ℝ × Fin M) :
    coordLe a b = @decide (a.1 ≤ b.1) (Classical.propDecidable _) := rfl

/-- Boolean `coordLe` evaluates to `true` iff `a.1 ≤ b.1`. -/
@[simp]
theorem coordLe_eq_true {M : ℕ} {a b : ℝ × Fin M} : coordLe a b = true ↔ a.1 ≤ b.1 :=
  (@decide_eq_true_eq (a.1 ≤ b.1) (Classical.propDecidable _)).to_iff

/-- Transitivity of `coordLe`. -/
theorem coordLe_trans {M : ℕ} (a b c : ℝ × Fin M) :
    coordLe a b = true → coordLe b c = true → coordLe a c = true := by
  simp only [coordLe_eq_true]; exact le_trans

/-- Totality of `coordLe`. -/
theorem coordLe_total {M : ℕ} (a b : ℝ × Fin M) : (coordLe a b || coordLe b a) = true := by
  simp only [Bool.or_eq_true, coordLe_eq_true]; exact le_total a.1 b.1

/-- Candidate pairs sorted in non-decreasing order of spatial coordinate `v`. -/
noncomputable def sortedCandidates {M : ℕ} (X : Fin M → Finset ℝ) : List (ℝ × Fin M) :=
  (taggedCandidates X).mergeSort coordLe

/-- Half-open index window `[pL, pR)` extracted from `arr`. -/
def windowSlice {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) : List (ℝ × Fin M) :=
  (arr.drop pL).take (pR - pL)

/-- Finite set of spatial coordinates occurring in the half-open index window `[pL, pR)`. -/
noncomputable def windowFinset {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) : Finset ℝ :=
  ((windowSlice arr pL pR).map Prod.fst).toFinset

/-- Boolean check that every receive antenna `m : Fin M` appears in the window `w`. -/
def windowCoversAllBool {M : ℕ} (w : List (ℝ × Fin M)) : Bool :=
  (List.finRange M).all (fun m ↦ w.any (fun p ↦ decide (p.2 = m)))

/-- Spatial span `(arr[pR - 1]).1 - (arr[pL]).1` of the half-open index window `[pL, pR)` in
`arr` (defaulting to `0` when indices are out of bounds). -/
noncomputable def indexWindowSpan {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) : ℝ :=
  if h : pL < pR ∧ pR ≤ arr.length then
    (arr[pR - 1]'(by omega)).1 - (arr[pL]'(by omega)).1
  else
    0

/-- Updates the incumbent best spatial-span window with `(pL, pR)`. -/
noncomputable def updateBestSpan {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) :
    Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => some (pL, pR)
  | some (bL, bR) =>
    if @decide (indexWindowSpan arr pL pR < indexWindowSpan arr bL bR)
        (Classical.propDecidable _) then
      some (pL, pR)
    else
      some (bL, bR)

/-- Two-pointer sliding-window loop returning `(bestWindow, stepsExecuted)` where `bestWindow`
records the covering index window `[pL, pR)` of minimal spatial span and `stepsExecuted` counts
the total number of pointer increments (`pL := pL + 1` or `pR := pR + 1`). -/
noncomputable def slidingWindowLoop {M : ℕ} (arr : List (ℝ × Fin M)) :
    ℕ → ℕ → ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ) × ℕ
  | 0, _, _, best => (best, 0)
  | fuel + 1, pL, pR, best =>
    if windowCoversAllBool (windowSlice arr pL pR) then
      let res := slidingWindowLoop arr fuel (pL + 1) pR (updateBestSpan arr pL pR best)
      (res.1, res.2 + 1)
    else if pR < arr.length then
      let res := slidingWindowLoop arr fuel pL (pR + 1) best
      (res.1, res.2 + 1)
    else
      (best, 0)

/-- Optimal half-open index window `[pL, pR)` returned by the two-pointer sliding-window search
on `arr`. -/
noncomputable def slidingWindowSearch {M : ℕ} (arr : List (ℝ × Fin M)) : Option (ℕ × ℕ) :=
  (slidingWindowLoop arr (2 * arr.length) 0 0 none).1

/-- Total number of pointer increments executed by `slidingWindowSearch arr`. -/
noncomputable def slidingWindowSteps {M : ℕ} (arr : List (ℝ × Fin M)) : ℕ :=
  (slidingWindowLoop arr (2 * arr.length) 0 0 none).2

/-- Subset of candidate positions extracted from the half-open window returned by
`slidingWindowSearch arr`. -/
noncomputable def slidingWindowSelectList {M : ℕ} (arr : List (ℝ × Fin M)) : Finset ℝ :=
  match slidingWindowSearch arr with
  | none => ∅
  | some (pL, pR) => windowFinset arr pL pR

/-- Subset of candidate positions selected by the spatial-span sliding-window algorithm. -/
noncomputable def slidingWindowSelect {M : ℕ} (X : Fin M → Finset ℝ) : Finset ℝ :=
  slidingWindowSelectList (sortedCandidates X)

/-- Definitional unfolding of `slidingWindowSteps`. -/
theorem slidingWindowSteps_def {M : ℕ} (arr : List (ℝ × Fin M)) :
    slidingWindowSteps arr = (slidingWindowLoop arr (2 * arr.length) 0 0 none).2 := rfl

/-- Definitional unfolding of `slidingWindowSelectList`. -/
theorem slidingWindowSelectList_def {M : ℕ} (arr : List (ℝ × Fin M)) :
    slidingWindowSelectList arr =
      match slidingWindowSearch arr with
      | none => ∅
      | some (pL, pR) => windowFinset arr pL pR := rfl

/-- Equivalence between `slidingWindowSelect X` and
`slidingWindowSelectList (sortedCandidates X)`. -/
theorem slidingWindowSelect_eq_slidingWindowSelectList {M : ℕ} (X : Fin M → Finset ℝ) :
    slidingWindowSelect X = slidingWindowSelectList (sortedCandidates X) := rfl

/-- Definitional unfolding of `slidingWindowSelect`. -/
theorem slidingWindowSelect_def {M : ℕ} (X : Fin M → Finset ℝ) :
    slidingWindowSelect X =
      let arr := sortedCandidates X
      match slidingWindowSearch arr with
      | none => ∅
      | some (pL, pR) => windowFinset arr pL pR := rfl

/-! ### Candidate List Properties and Complexity Bounds -/

/-- Membership characterization for `taggedCandidates X`. -/
theorem mem_taggedCandidates_iff {M : ℕ} (X : Fin M → Finset ℝ) (p : ℝ × Fin M) :
    p ∈ taggedCandidates X ↔ p.1 ∈ X p.2 := by
  simp only [taggedCandidates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_toList]
  exact ⟨by rintro ⟨m, v, hv, rfl⟩; exact hv, fun hp ↦ ⟨p.2, p.1, hp, rfl⟩⟩

/-- Every element of `taggedCandidates X` appears at most once. -/
theorem nodup_taggedCandidates {M : ℕ} (X : Fin M → Finset ℝ) :
    (taggedCandidates X).Nodup := by
  rw [taggedCandidates, List.nodup_flatMap]
  refine ⟨fun m _ ↦ (X m).nodup_toList.map (fun _ _ h ↦ (Prod.mk.inj h).1), ?_⟩
  refine (List.nodup_finRange M).imp (fun {m₁ m₂} hne p hp₁ hp₂ ↦ ?_)
  simp only [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨v₁, _, rfl⟩
  rcases hp₂ with ⟨v₂, _, hEq⟩
  exact hne (Prod.mk.inj hEq).2.symm

private lemma length_flatMap_le {α β : Type*} (f : α → List β) (Z : ℕ)
    (hf : ∀ x, (f x).length ≤ Z) : ∀ l : List α, (l.flatMap f).length ≤ l.length * Z
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    calc (f x).length + (xs.flatMap f).length ≤ Z + xs.length * Z :=
          Nat.add_le_add (hf x) (length_flatMap_le f Z hf xs)
      _ = (xs.length + 1) * Z := by ring

/-- Length upper bound `(taggedCandidates X).length ≤ M * Z` when each `X m` has at most `Z`
elements. -/
theorem length_taggedCandidates_le {M Z : ℕ} (X : Fin M → Finset ℝ)
    (hZ : ∀ m : Fin M, (X m).card ≤ Z) : (taggedCandidates X).length ≤ M * Z := by
  have h := length_flatMap_le (fun m ↦ (X m).toList.map (fun v ↦ (v, m))) Z
    (fun m ↦ by simp [hZ m]) (List.finRange M)
  simpa [taggedCandidates, List.length_finRange] using h

/-- `sortedCandidates X` is a permutation of `taggedCandidates X`. -/
theorem sortedCandidates_perm {M : ℕ} (X : Fin M → Finset ℝ) :
    (sortedCandidates X).Perm (taggedCandidates X) := List.mergeSort_perm _ _

/-- Membership characterization for `sortedCandidates X`. -/
theorem mem_sortedCandidates_iff {M : ℕ} (X : Fin M → Finset ℝ) (p : ℝ × Fin M) :
    p ∈ sortedCandidates X ↔ p.1 ∈ X p.2 := by
  rw [(sortedCandidates_perm X).mem_iff, mem_taggedCandidates_iff]

/-- Every element of `sortedCandidates X` appears at most once. -/
theorem nodup_sortedCandidates {M : ℕ} (X : Fin M → Finset ℝ) :
    (sortedCandidates X).Nodup :=
  (sortedCandidates_perm X).nodup_iff.mpr (nodup_taggedCandidates X)

/-- `sortedCandidates X` is pairwise non-decreasing in the spatial coordinate. -/
theorem pairwise_sortedCandidates {M : ℕ} (X : Fin M → Finset ℝ) :
    (sortedCandidates X).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
  (List.pairwise_mergeSort coordLe_trans coordLe_total (taggedCandidates X)).imp
    fun h ↦ coordLe_eq_true.mp h

private lemma slidingWindowLoop_steps_le {M : ℕ} (arr : List (ℝ × Fin M)) :
    ∀ fuel pL pR best, (slidingWindowLoop arr fuel pL pR best).2 ≤ fuel
  | 0, _, _, _ => le_rfl
  | fuel + 1, pL, pR, best => by
    simp only [slidingWindowLoop]
    split_ifs
    · exact Nat.succ_le_succ (slidingWindowLoop_steps_le arr fuel (pL + 1) pR _)
    · exact Nat.succ_le_succ (slidingWindowLoop_steps_le arr fuel pL (pR + 1) best)
    · exact Nat.zero_le _

/-- Linear pointer-increment bound: the sliding-window search executes at most `2 * arr.length`
pointer steps. -/
theorem slidingWindowSteps_le {M : ℕ} (arr : List (ℝ × Fin M)) :
    slidingWindowSteps arr ≤ 2 * arr.length :=
  slidingWindowLoop_steps_le arr (2 * arr.length) 0 0 none

/-- Per-PA pointer-step bound for any permutation `arr` of `taggedCandidates X`: when each
candidate set `X m` has cardinality at most `Z`, `slidingWindowSteps arr ≤ 2 * M * Z`. -/
theorem slidingWindowSteps_perm_le {M Z : ℕ} (X : Fin M → Finset ℝ) {arr : List (ℝ × Fin M)}
    (hPerm : arr.Perm (taggedCandidates X)) (hZ : ∀ m : Fin M, (X m).card ≤ Z) :
    slidingWindowSteps arr ≤ 2 * M * Z := by
  have hlen : arr.length ≤ M * Z := by
    rw [hPerm.length_eq]; exact length_taggedCandidates_le X hZ
  calc slidingWindowSteps arr ≤ 2 * arr.length := slidingWindowSteps_le arr
    _ ≤ 2 * (M * Z) := Nat.mul_le_mul_left 2 hlen
    _ = 2 * M * Z := (Nat.mul_assoc 2 M Z).symm

/-- Per-PA pointer-step bound: when each of the `M` candidate sets has cardinality at most `Z`,
`slidingWindowSearch` executes at most `2 * M * Z` pointer increments. -/
theorem slidingWindowSteps_sortedCandidates_le {M Z : ℕ} (X : Fin M → Finset ℝ)
    (hZ : ∀ m : Fin M, (X m).card ≤ Z) :
    slidingWindowSteps (sortedCandidates X) ≤ 2 * M * Z :=
  slidingWindowSteps_perm_le X (sortedCandidates_perm X) hZ

/-- Multi-PA pointer-step bound for arbitrary permutations `arr k` of `taggedCandidates (X k)`
across `N - 1` sequential PA placements. -/
theorem multiPASlidingWindowSteps_perm_le {N M Z : ℕ} (X : Fin (N - 1) → Fin M → Finset ℝ)
    (arr : Fin (N - 1) → List (ℝ × Fin M))
    (hPerm : ∀ k : Fin (N - 1), (arr k).Perm (taggedCandidates (X k)))
    (hZ : ∀ k : Fin (N - 1), ∀ m : Fin M, (X k m).card ≤ Z) :
    (∑ k : Fin (N - 1), slidingWindowSteps (arr k)) ≤ (N - 1) * (2 * M * Z) := by
  have hsum : (∑ k : Fin (N - 1), slidingWindowSteps (arr k)) ≤
      ∑ _k : Fin (N - 1), 2 * M * Z :=
    Finset.sum_le_sum fun k _ ↦ slidingWindowSteps_perm_le (X k) (hPerm k) (hZ k)
  simpa using hsum

/-- Multi-PA pointer-step bound: across `N - 1` sequential PA placements, the sliding-window
routine executes at most `(N - 1) * (2 * M * Z)` total pointer increments. -/
theorem multiPASlidingWindowSteps_le {N M Z : ℕ} (X : Fin (N - 1) → Fin M → Finset ℝ)
    (hZ : ∀ k : Fin (N - 1), ∀ m : Fin M, (X k m).card ≤ Z) :
    (∑ k : Fin (N - 1), slidingWindowSteps (sortedCandidates (X k))) ≤ (N - 1) * (2 * M * Z) :=
  multiPASlidingWindowSteps_perm_le X (fun k ↦ sortedCandidates (X k))
    (fun k ↦ sortedCandidates_perm (X k)) hZ

/-! ### Exact Global Optimality and Feasible-Region Preservation -/

private lemma mem_windowSlice_iff {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ)
    (x : ℝ × Fin M) :
    x ∈ windowSlice arr pL pR ↔
      ∃ i, pL ≤ i ∧ i < pR ∧ ∃ (hi : i < arr.length), arr[i]'hi = x := by
  unfold windowSlice
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hk
    refine ⟨pL + k, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
  · rintro ⟨i, hiL, hiR, hi, rfl⟩
    refine ⟨i - pL, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, Nat.lt_min]; omega
    · rw [List.getElem_take, List.getElem_drop]; congr 1; omega

private lemma mem_windowFinset_iff {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) (v : ℝ) :
    v ∈ windowFinset arr pL pR ↔
      ∃ i, pL ≤ i ∧ i < pR ∧ ∃ (hi : i < arr.length), (arr[i]'hi).1 = v := by
  simp only [windowFinset, List.mem_toFinset, List.mem_map, mem_windowSlice_iff]
  exact ⟨by rintro ⟨p, ⟨i, hiL, hiR, hi, rfl⟩, rfl⟩; exact ⟨i, hiL, hiR, hi, rfl⟩,
    by rintro ⟨i, hiL, hiR, hi, rfl⟩; exact ⟨arr[i]'hi, ⟨i, hiL, hiR, hi, rfl⟩, rfl⟩⟩

private lemma windowSlice_subset_of_le {M : ℕ} (arr : List (ℝ × Fin M))
    {pL₁ pL₂ pR₁ pR₂ : ℕ} (hL : pL₁ ≤ pL₂) (hR : pR₂ ≤ pR₁) :
    windowSlice arr pL₂ pR₂ ⊆ windowSlice arr pL₁ pR₁ := fun _ hx ↦ by
  obtain ⟨i, hiL, hiR, hi, rfl⟩ := (mem_windowSlice_iff arr pL₂ pR₂ _).mp hx
  exact (mem_windowSlice_iff arr pL₁ pR₁ _).mpr ⟨i, by omega, by omega, hi, rfl⟩

private lemma windowCoversAllBool_iff {M : ℕ} (w : List (ℝ × Fin M)) :
    windowCoversAllBool w = true ↔ ∀ m : Fin M, ∃ p ∈ w, p.2 = m := by
  simp [windowCoversAllBool, List.all_eq_true, List.any_eq_true, List.mem_finRange]

private lemma windowCoversAllBool_mono {M : ℕ} (arr : List (ℝ × Fin M))
    {pL₁ pL₂ pR₁ pR₂ : ℕ} (hL : pL₁ ≤ pL₂) (hR : pR₂ ≤ pR₁)
    (h : windowCoversAllBool (windowSlice arr pL₂ pR₂) = true) :
    windowCoversAllBool (windowSlice arr pL₁ pR₁) = true := by
  rw [windowCoversAllBool_iff] at h ⊢
  intro m; obtain ⟨p, hp, hpm⟩ := h m
  exact ⟨p, windowSlice_subset_of_le arr hL hR hp, hpm⟩

private lemma lt_of_windowCoversAllBool {M : ℕ} (hM : 0 < M) (arr : List (ℝ × Fin M))
    (pL pR : ℕ) (h : windowCoversAllBool (windowSlice arr pL pR) = true) : pL < pR := by
  obtain ⟨p, hp, _⟩ := (windowCoversAllBool_iff _).mp h ⟨0, hM⟩
  obtain ⟨i, hiL, hiR, _, _⟩ := (mem_windowSlice_iff arr pL pR p).mp hp; omega

private lemma getElem_fst_le_of_le {M : ℕ} {arr : List (ℝ × Fin M)}
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < arr.length) :
    (arr[i]'(lt_of_le_of_lt hij hj)).1 ≤ (arr[j]'hj).1 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hSorted) i j (lt_trans hlt hj) hj hlt

private lemma indexWindowSpan_of_lt {M : ℕ} (arr : List (ℝ × Fin M)) {pL pR : ℕ}
    (h1 : pL < pR) (h2 : pR ≤ arr.length) :
    indexWindowSpan arr pL pR = (arr[pR - 1]'(by omega)).1 - (arr[pL]'(by omega)).1 :=
  dite_eq_left ⟨h1, h2⟩

private lemma indexWindowSpan_mono_right {M : ℕ} {arr : List (ℝ × Fin M)}
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    {pL pR₁ pR₂ : ℕ} (h1 : pL < pR₁) (h12 : pR₁ ≤ pR₂) (h2 : pR₂ ≤ arr.length) :
    indexWindowSpan arr pL pR₁ ≤ indexWindowSpan arr pL pR₂ := by
  rw [indexWindowSpan_of_lt arr h1 (le_trans h12 h2),
    indexWindowSpan_of_lt arr (lt_of_lt_of_le h1 h12) h2]
  linarith [getElem_fst_le_of_le hSorted (i := pR₁ - 1) (j := pR₂ - 1) (by omega) (by omega)]

private lemma finsetSpan_windowFinset_eq {M : ℕ} {arr : List (ℝ × Fin M)}
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    {pL pR : ℕ} (h1 : pL < pR) (h2 : pR ≤ arr.length) :
    finsetSpan (windowFinset arr pL pR) = indexWindowSpan arr pL pR := by
  rw [indexWindowSpan_of_lt arr h1 h2]
  apply finsetSpan_eq_of_mem_bounds
    ((mem_windowFinset_iff arr pL pR _).mpr ⟨pL, le_rfl, h1, by omega, rfl⟩)
    ((mem_windowFinset_iff arr pL pR _).mpr ⟨pR - 1, by omega, by omega, by omega, rfl⟩)
  · intro x hx; rcases (mem_windowFinset_iff arr pL pR x).mp hx with ⟨i, hiL, _, hi, rfl⟩
    exact getElem_fst_le_of_le hSorted hiL hi
  · intro x hx; rcases (mem_windowFinset_iff arr pL pR x).mp hx with ⟨i, _, hiR, hi, rfl⟩
    exact getElem_fst_le_of_le hSorted (by omega) (by omega)

private def ValidWindow {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR : ℕ) : Prop :=
  pL < pR ∧ pR ≤ arr.length ∧ windowCoversAllBool (windowSlice arr pL pR) = true

private lemma updateBestSpan_valid {M : ℕ} {arr : List (ℝ × Fin M)} {pL pR : ℕ}
    {best : Option (ℕ × ℕ)} (hWin : ValidWindow arr pL pR)
    (hbest : ∀ bL bR, best = some (bL, bR) → ValidWindow arr bL bR) :
    ∀ bL bR, updateBestSpan arr pL pR best = some (bL, bR) → ValidWindow arr bL bR := by
  cases best with
  | none => intro bL bR h; cases h; exact hWin
  | some p =>
    intro bL bR h; simp only [updateBestSpan] at h
    split_ifs at h
    · cases h; exact hWin
    · cases h; exact hbest p.1 p.2 rfl

private lemma updateBestSpan_span_le {M : ℕ} (arr : List (ℝ × Fin M)) (pL pR bL bR : ℕ) :
    ∃ bL' bR',
      updateBestSpan arr pL pR (some (bL, bR)) = some (bL', bR') ∧
      indexWindowSpan arr bL' bR' ≤ indexWindowSpan arr pL pR ∧
      indexWindowSpan arr bL' bR' ≤ indexWindowSpan arr bL bR := by
  classical
  simp only [updateBestSpan]
  split_ifs with hlt
  · simp only [decide_eq_true_eq] at hlt; exact ⟨pL, pR, rfl, le_rfl, le_of_lt hlt⟩
  · simp only [decide_eq_true_eq, not_lt] at hlt; exact ⟨bL, bR, rfl, hlt, le_rfl⟩

private lemma slidingWindowLoop_valid {M : ℕ} (hM : 0 < M) (arr : List (ℝ × Fin M)) :
    ∀ fuel pL pR best rL rR,
      pL ≤ pR → pR ≤ arr.length →
      (∀ bL bR, best = some (bL, bR) → ValidWindow arr bL bR) →
      (slidingWindowLoop arr fuel pL pR best).1 = some (rL, rR) → ValidWindow arr rL rR
  | 0, _, _, _, rL, rR, _, _, hbest, hres => by
    simp only [slidingWindowLoop] at hres; exact hbest rL rR hres
  | fuel + 1, pL, pR, best, rL, rR, hpLR, hpR, hbest, hres => by
    simp only [slidingWindowLoop] at hres
    split_ifs at hres with hCov hpR_lt
    · have hpL_lt := lt_of_windowCoversAllBool hM arr pL pR hCov
      exact slidingWindowLoop_valid hM arr fuel (pL + 1) pR _ rL rR (by omega) hpR
        (updateBestSpan_valid ⟨hpL_lt, hpR, hCov⟩ hbest) hres
    · exact slidingWindowLoop_valid hM arr fuel pL (pR + 1) best rL rR
        (by omega) (by omega) hbest hres
    · exact hbest rL rR hres

private lemma slidingWindowLoop_span_mono {M : ℕ} (arr : List (ℝ × Fin M)) :
    ∀ fuel pL pR bL bR,
      ∃ rL rR,
        (slidingWindowLoop arr fuel pL pR (some (bL, bR))).1 = some (rL, rR) ∧
        indexWindowSpan arr rL rR ≤ indexWindowSpan arr bL bR
  | 0, _, _, bL, bR => ⟨bL, bR, rfl, le_rfl⟩
  | fuel + 1, pL, pR, bL, bR => by
    simp only [slidingWindowLoop]
    split_ifs with hCov hpR_lt
    · obtain ⟨bL', bR', hupd, _, hle⟩ := updateBestSpan_span_le arr pL pR bL bR; rw [hupd]
      obtain ⟨rL, rR, hres, hle2⟩ := slidingWindowLoop_span_mono arr fuel (pL + 1) pR bL' bR'
      exact ⟨rL, rR, hres, le_trans hle2 hle⟩
    · exact slidingWindowLoop_span_mono arr fuel pL (pR + 1) bL bR
    · exact ⟨bL, bR, rfl, le_rfl⟩

private lemma lt_rStar_of_not_covers {M : ℕ} {arr : List (ℝ × Fin M)} {pL pR lStar rStar : ℕ}
    (hpL : pL ≤ lStar) (hpR : pR ≤ rStar)
    (hStarCov : windowCoversAllBool (windowSlice arr lStar rStar) = true)
    (hCov : ¬ windowCoversAllBool (windowSlice arr pL pR) = true) : pR < rStar := by
  by_contra hge
  have heq : pR = rStar := by omega
  subst heq; exact hCov (windowCoversAllBool_mono arr hpL le_rfl hStarCov)

private lemma slidingWindowLoop_optimal {M : ℕ} (hM : 0 < M) {arr : List (ℝ × Fin M)}
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    {lStar rStar : ℕ} (hStar : ValidWindow arr lStar rStar) :
    ∀ fuel pL pR best,
      pL ≤ lStar → pR ≤ rStar → pL ≤ pR → 2 * arr.length - (pL + pR) ≤ fuel →
      ∃ rL rR,
        (slidingWindowLoop arr fuel pL pR best).1 = some (rL, rR) ∧
        indexWindowSpan arr rL rR ≤ indexWindowSpan arr lStar rStar
  | 0, _, _, _, _, _, _, _ => by exfalso; have := hStar.1; have := hStar.2.1; omega
  | fuel + 1, pL, pR, best, hpL, hpR, hpLR, hfuel => by
    have hlt_star := hStar.1; have hle_star := hStar.2.1
    simp only [slidingWindowLoop]
    split_ifs with hCov hpR_lt
    · have hpL_lt := lt_of_windowCoversAllBool hM arr pL pR hCov
      by_cases heq : pL = lStar
      · subst heq
        have hSpanLe := indexWindowSpan_mono_right hSorted hpL_lt hpR hle_star
        cases best with
        | none =>
          obtain ⟨rL, rR, hres, hle⟩ := slidingWindowLoop_span_mono arr fuel (pL + 1) pR pL pR
          exact ⟨rL, rR, hres, le_trans hle hSpanLe⟩
        | some b =>
          obtain ⟨bL', bR', hupd, hle1, _⟩ := updateBestSpan_span_le arr pL pR b.1 b.2; rw [hupd]
          obtain ⟨rL, rR, hres, hle2⟩ := slidingWindowLoop_span_mono arr fuel (pL + 1) pR bL' bR'
          exact ⟨rL, rR, hres, le_trans hle2 (le_trans hle1 hSpanLe)⟩
      · exact slidingWindowLoop_optimal hM hSorted hStar fuel (pL + 1) pR _
          (by omega) hpR (by omega) (by omega)
    · have hlt_rStar := lt_rStar_of_not_covers hpL hpR hStar.2.2 hCov
      exact slidingWindowLoop_optimal hM hSorted hStar fuel pL (pR + 1) best
        hpL (by omega) (by omega) (by omega)
    · exfalso; have := lt_rStar_of_not_covers hpL hpR hStar.2.2 hCov; omega

private lemma exists_validWindow_of_coversAll {M : ℕ} (hM : 0 < M) {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} (hMem : ∀ p, p ∈ arr ↔ p.1 ∈ X p.2)
    {T : Finset ℝ} (hT : CoversAll X T) :
    ∃ lStar rStar,
      ValidWindow arr lStar rStar ∧ indexWindowSpan arr lStar rStar ≤ finsetSpan T := by
  classical
  let a := T.min' hT.1; let b := T.max' hT.1
  let coord (i : ℕ) : ℝ := if hi : i < arr.length then (arr[i]'hi).1 else 0
  have hcoord : ∀ i (hi : i < arr.length), coord i = (arr[i]'hi).1 := fun _ hi ↦ dite_eq_left hi
  have hex : ∀ m : Fin M, ∃ i, ∃ (hi : i < arr.length),
      (arr[i]'hi).2 = m ∧ a ≤ coord i ∧ coord i ≤ b := by
    intro m; obtain ⟨y, hy⟩ := hT.2 m; rw [Finset.mem_inter] at hy
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hMem (y, m)).mpr hy.1)
    have hfst : coord i = y := by rw [hcoord i hi]; exact congrArg Prod.fst hget
    exact ⟨i, hi, congrArg Prod.snd hget,
      by rw [hfst]; exact Finset.min'_le T y hy.2, by rw [hfst]; exact Finset.le_max' T y hy.2⟩
  let idxSet : Finset ℕ := (Finset.range arr.length).filter (fun i ↦ a ≤ coord i ∧ coord i ≤ b)
  have hidx_mem : ∀ i < arr.length, a ≤ coord i → coord i ≤ b → i ∈ idxSet := fun i hi ha hb ↦ by
    simp only [idxSet, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, ha, hb⟩
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨i₀, hi₀, _, ha₀, hb₀⟩ := hex ⟨0, hM⟩; exact ⟨i₀, hidx_mem i₀ hi₀ ha₀ hb₀⟩
  let lStar := idxSet.min' hidx_ne; let mStar := idxSet.max' hidx_ne
  have hl_mem := Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)
  have hl_lt := Finset.mem_range.mp hl_mem.1; have hm_lt := Finset.mem_range.mp hm_mem.1
  have hl_le_m := Finset.min'_le_max' idxSet hidx_ne
  have hWin : ValidWindow arr lStar (mStar + 1) := by
    refine ⟨by omega, by omega, (windowCoversAllBool_iff _).mpr (fun m ↦ ?_)⟩
    obtain ⟨i, hi, hm, ha, hb⟩ := hex m; have him := hidx_mem i hi ha hb
    exact ⟨arr[i]'hi, (mem_windowSlice_iff arr lStar (mStar + 1) _).mpr
      ⟨i, Finset.min'_le idxSet i him, Nat.lt_succ_of_le (Finset.le_max' idxSet i him),
       hi, rfl⟩, hm⟩
  refine ⟨lStar, mStar + 1, hWin, ?_⟩
  rw [indexWindowSpan_of_lt arr hWin.1 hWin.2.1, finsetSpan_of_nonempty hT.1]
  have h1 : (arr[(mStar + 1) - 1]'(by omega)).1 = coord mStar := by
    rw [← hcoord _ (by omega)]; rfl
  have h2 : (arr[lStar]'(by omega)).1 = coord lStar := (hcoord lStar hl_lt).symm
  linarith [hl_mem.2.1, hm_mem.2.2, h1, h2]

/-- Any candidate position selected by `slidingWindowSelectList arr` belongs to `⋃ m, X m`
whenever `arr` is a permutation of `taggedCandidates X`. -/
theorem slidingWindowSelectList_subset_iUnion {M : ℕ} {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} (hPerm : arr.Perm (taggedCandidates X)) :
    (slidingWindowSelectList arr : Set ℝ) ⊆ ⋃ m : Fin M, (X m : Set ℝ) := by
  intro v hv; simp only [Finset.mem_coe, slidingWindowSelectList] at hv
  cases hsearch : slidingWindowSearch arr with
  | none => rw [hsearch] at hv; simp at hv
  | some p =>
    rw [hsearch] at hv
    rcases (mem_windowFinset_iff arr p.1 p.2 v).mp hv with ⟨i, _, _, hi, rfl⟩
    exact Set.mem_iUnion.mpr ⟨_, (mem_taggedCandidates_iff X _).mp
      (hPerm.mem_iff.mp (List.getElem_mem hi))⟩

/-- Any candidate position selected by `slidingWindowSelect X` belongs to `⋃ m, X m`. -/
theorem slidingWindowSelect_subset_iUnion {M : ℕ} (X : Fin M → Finset ℝ) :
    (slidingWindowSelect X : Set ℝ) ⊆ ⋃ m : Fin M, (X m : Set ℝ) :=
  slidingWindowSelectList_subset_iUnion (sortedCandidates_perm X)

/-- Exact global optimality of `slidingWindowSelectList arr` for any sorted permutation `arr`
of `taggedCandidates X`, whenever `0 < M` and every candidate set `X m` is nonempty. -/
theorem isMinRangeSelection_slidingWindowSelectList {M : ℕ} {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} (hM : 0 < M) (hX : ∀ m : Fin M, (X m).Nonempty)
    (hPerm : arr.Perm (taggedCandidates X))
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    IsMinRangeSelection X (slidingWindowSelectList arr) := by
  have hMem : ∀ p, p ∈ arr ↔ p.1 ∈ X p.2 := fun p ↦ by
    rw [hPerm.mem_iff, mem_taggedCandidates_iff]
  have hFullCov : ValidWindow arr 0 arr.length := by
    refine ⟨?_, le_rfl, (windowCoversAllBool_iff _).mpr (fun m ↦ ?_)⟩
    · obtain ⟨y₀, hy₀⟩ := hX ⟨0, hM⟩
      exact List.length_pos_of_mem ((hMem (y₀, ⟨0, hM⟩)).mpr hy₀)
    · obtain ⟨y, hy⟩ := hX m
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hMem (y, m)).mpr hy)
      exact ⟨(y, m), (mem_windowSlice_iff arr 0 arr.length _).mpr
        ⟨i, Nat.zero_le i, hi, hi, hget⟩, rfl⟩
  obtain ⟨rL, rR, hsearch, _⟩ := slidingWindowLoop_optimal hM hSorted hFullCov
    (2 * arr.length) 0 0 none le_rfl (Nat.zero_le arr.length) le_rfl (by omega)
  have hValid := slidingWindowLoop_valid hM arr (2 * arr.length) 0 0 none rL rR
    le_rfl (Nat.zero_le _) (fun _ _ h ↦ by cases h) hsearch
  have hrL_lt : rL < arr.length := lt_of_lt_of_le hValid.1 hValid.2.1
  have hSel : slidingWindowSelectList arr = windowFinset arr rL rR := by
    change (match slidingWindowSearch arr with
      | none => ∅ | some (pL, pR) => windowFinset arr pL pR) = windowFinset arr rL rR
    unfold slidingWindowSearch; rw [hsearch]
  have hCov : CoversAll X (slidingWindowSelectList arr) := by
    rw [hSel]
    refine ⟨⟨(arr[rL]'hrL_lt).1,
      (mem_windowFinset_iff arr rL rR _).mpr ⟨rL, le_rfl, hValid.1, hrL_lt, rfl⟩⟩, fun m ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := (windowCoversAllBool_iff _).mp hValid.2.2 m
    rcases (mem_windowSlice_iff arr rL rR p).mp hp with ⟨i, hiL, hiR, hi, rfl⟩
    exact ⟨(arr[i]'hi).1, Finset.mem_inter.mpr
      ⟨(hMem _).mp (List.getElem_mem hi),
       (mem_windowFinset_iff arr rL rR _).mpr ⟨i, hiL, hiR, hi, rfl⟩⟩⟩
  refine ⟨hCov, fun T hT ↦ ?_⟩
  obtain ⟨lStar, rStar, hStar, hStarLe⟩ := exists_validWindow_of_coversAll hM hMem hT
  obtain ⟨rL', rR', hsearch', hOptLe⟩ := slidingWindowLoop_optimal hM hSorted hStar
    (2 * arr.length) 0 0 none (Nat.zero_le lStar) (Nat.zero_le rStar) le_rfl (by omega)
  rcases Prod.mk.inj (Option.some.inj (hsearch'.symm.trans hsearch)) with ⟨rfl, rfl⟩
  rw [hSel, finsetSpan_windowFinset_eq hSorted hValid.1 hValid.2.1]
  exact le_trans hOptLe hStarLe

/-- Exact global optimality of `slidingWindowSelect` for minimum-range subset selection:
whenever `0 < M` and every candidate set `X m` is nonempty, `slidingWindowSelect X` covers all
receive antennas and achieves the minimum spatial span over all covering subsets. -/
theorem isMinRangeSelection_slidingWindowSelect {M : ℕ} {X : Fin M → Finset ℝ}
    (hM : 0 < M) (hX : ∀ m : Fin M, (X m).Nonempty) :
    IsMinRangeSelection X (slidingWindowSelect X) :=
  isMinRangeSelection_slidingWindowSelectList hM hX (sortedCandidates_perm X)
    (pairwise_sortedCandidates X)

/-- Nonemptiness of the subset selected by `slidingWindowSelectList arr` for any sorted
permutation `arr` of `taggedCandidates X` when `0 < M` and each `X m` is nonempty. -/
theorem slidingWindowSelectList_nonempty {M : ℕ} {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} (hM : 0 < M) (hX : ∀ m : Fin M, (X m).Nonempty)
    (hPerm : arr.Perm (taggedCandidates X))
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (slidingWindowSelectList arr).Nonempty :=
  (isMinRangeSelection_slidingWindowSelectList hM hX hPerm hSorted).1.1

/-- Nonemptiness of the subset selected by `slidingWindowSelect` when `0 < M` and each `X m`
is nonempty. -/
theorem slidingWindowSelect_nonempty {M : ℕ} {X : Fin M → Finset ℝ}
    (hM : 0 < M) (hX : ∀ m : Fin M, (X m).Nonempty) :
    (slidingWindowSelect X).Nonempty :=
  slidingWindowSelectList_nonempty hM hX (sortedCandidates_perm X) (pairwise_sortedCandidates X)

/-- Feasible-region preservation (lower bound) for `slidingWindowSelectList arr`. -/
theorem midpoint_slidingWindowSelectList_ge {M : ℕ} {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} {b : ℝ} (hM : 0 < M) (hXne : ∀ m : Fin M, (X m).Nonempty)
    (hPerm : arr.Perm (taggedCandidates X))
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Ici b) :
    b ≤ midpointOfFinset (slidingWindowSelectList arr)
      (slidingWindowSelectList_nonempty hM hXne hPerm hSorted) :=
  midpointOfFinset_ge_of_subset_Ici hX (slidingWindowSelectList_subset_iUnion hPerm)
    (slidingWindowSelectList_nonempty hM hXne hPerm hSorted)

/-- Feasible-region preservation (lower bound): if every candidate set `X m` lies in `Set.Ici b`,
then the midpoint of `slidingWindowSelect X` lies in `Set.Ici b`. -/
theorem midpoint_slidingWindowSelect_ge {M : ℕ} {X : Fin M → Finset ℝ} {b : ℝ}
    (hM : 0 < M) (hXne : ∀ m : Fin M, (X m).Nonempty)
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Ici b) :
    b ≤ midpointOfFinset (slidingWindowSelect X) (slidingWindowSelect_nonempty hM hXne) :=
  midpoint_slidingWindowSelectList_ge hM hXne (sortedCandidates_perm X)
    (pairwise_sortedCandidates X) hX

/-- Feasible-region preservation (upper bound) for `slidingWindowSelectList arr`. -/
theorem midpoint_slidingWindowSelectList_le {M : ℕ} {X : Fin M → Finset ℝ}
    {arr : List (ℝ × Fin M)} {b : ℝ} (hM : 0 < M) (hXne : ∀ m : Fin M, (X m).Nonempty)
    (hPerm : arr.Perm (taggedCandidates X))
    (hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Iic b) :
    midpointOfFinset (slidingWindowSelectList arr)
      (slidingWindowSelectList_nonempty hM hXne hPerm hSorted) ≤ b :=
  midpointOfFinset_le_of_subset_Iic hX (slidingWindowSelectList_subset_iUnion hPerm)
    (slidingWindowSelectList_nonempty hM hXne hPerm hSorted)

/-- Feasible-region preservation (upper bound): if every candidate set `X m` lies in `Set.Iic b`,
then the midpoint of `slidingWindowSelect X` lies in `Set.Iic b`. -/
theorem midpoint_slidingWindowSelect_le {M : ℕ} {X : Fin M → Finset ℝ} {b : ℝ}
    (hM : 0 < M) (hXne : ∀ m : Fin M, (X m).Nonempty)
    (hX : ∀ m : Fin M, (X m : Set ℝ) ⊆ Set.Iic b) :
    midpointOfFinset (slidingWindowSelect X) (slidingWindowSelect_nonempty hM hXne) ≤ b :=
  midpoint_slidingWindowSelectList_le hM hXne (sortedCandidates_perm X)
    (pairwise_sortedCandidates X) hX

/-! ### Counterexamples to Literal Index-Difference Algorithm 1 -/

/-- Two-pointer sliding-window loop implementing the literal index-difference comparison
`pR - pL < W_min` instead of spatial span. -/
def slidingWindowIndexDiffLoop {M : ℕ} (arr : List (ℝ × Fin M)) :
    ℕ → ℕ → ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, _, _, best => best
  | fuel + 1, pL, pR, best =>
    if windowCoversAllBool (windowSlice arr pL pR) then
      let best' := match best with
        | none => some (pL, pR)
        | some (bL, bR) => if pR - pL < bR - bL then some (pL, pR) else some (bL, bR)
      slidingWindowIndexDiffLoop arr fuel (pL + 1) pR best'
    else if pR < arr.length then
      slidingWindowIndexDiffLoop arr fuel pL (pR + 1) best
    else best

/-- Half-open window `[pL, pR)` returned by the literal index-difference sliding-window test. -/
def slidingWindowIndexDiffSearch {M : ℕ} (arr : List (ℝ × Fin M)) : Option (ℕ × ℕ) :=
  slidingWindowIndexDiffLoop arr (2 * arr.length) 0 0 none

/-- Subset of candidate positions selected by the literal index-difference sliding-window test
`pR - pL < W_min`. -/
noncomputable def slidingWindowIndexDiffSelect {M : ℕ} (X : Fin M → Finset ℝ) : Finset ℝ :=
  let arr := sortedCandidates X
  match slidingWindowIndexDiffSearch arr with
  | none => ∅
  | some (pL, pR) => windowFinset arr pL pR

private lemma fst_ne_of_pairwise_lt {M : ℕ} :
    ∀ {l : List (ℝ × Fin M)}, l.Pairwise (fun a b ↦ a.1 < b.1) →
      ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a.1 ≠ b.1
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, h, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at h; simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact ne_of_lt (h.1 b hb)
    · exact ne_of_gt (h.1 a ha)
    · exact fst_ne_of_pairwise_lt h.2 a ha b hb hne

private lemma sortedCandidates_eq_of_strictMono {M : ℕ} (X : Fin M → Finset ℝ)
    (l : List (ℝ × Fin M)) (hStrict : l.Pairwise (fun a b ↦ a.1 < b.1))
    (hMem : ∀ (v : ℝ) (m : Fin M), (v, m) ∈ l ↔ v ∈ X m) : sortedCandidates X = l := by
  have hPairLe := pairwise_sortedCandidates X; have hNodup := nodup_sortedCandidates X
  have hMemIff : ∀ p : ℝ × Fin M, p ∈ sortedCandidates X ↔ p ∈ l := fun p ↦ by
    rw [mem_sortedCandidates_iff, hMem]
  have hPairLt : (sortedCandidates X).Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [List.pairwise_iff_getElem] at hPairLe ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hPairLe i j hi hj hij)
      (fst_ne_of_pairwise_lt hStrict _ ((hMemIff _).mp (List.getElem_mem hi))
        _ ((hMemIff _).mp (List.getElem_mem hj)) (fun heq ↦
          Nat.ne_of_lt hij ((hNodup.getElem_inj_iff (hi := hi) (hj := hj)).mp heq)))
  exact @List.Pairwise.eq_of_mem_iff _ (fun a b : ℝ × Fin M ↦ a.1 < b.1)
    ⟨fun _ _ h₁ h₂ ↦ False.elim (lt_asymm h₁ h₂)⟩ ⟨fun a ↦ lt_irrefl a.1⟩ _ _
    hPairLt hStrict hMemIff

private lemma finsetSpan_pair_of_le {a b : ℝ} (hab : a ≤ b) :
    finsetSpan ({a, b} : Finset ℝ) = b - a :=
  finsetSpan_eq_of_mem_bounds (by simp) (by simp)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨le_rfl, hab⟩)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨hab, le_rfl⟩)

private lemma finsetSpan_triple_of_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    finsetSpan ({a, b, c} : Finset ℝ) = c - a :=
  finsetSpan_eq_of_mem_bounds (by simp) (by simp)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨le_rfl, hab, le_trans hab hbc⟩)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨le_trans hab hbc, hbc, le_rfl⟩)

private lemma finsetSpan_quad_of_le {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    finsetSpan ({a, b, c, d} : Finset ℝ) = d - a :=
  finsetSpan_eq_of_mem_bounds (by simp) (by simp)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨le_rfl, hab, le_trans hab hbc, le_trans hab (le_trans hbc hcd)⟩)
    (by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
        exact ⟨le_trans hab (le_trans hbc hcd), le_trans hbc hcd, hcd, le_rfl⟩)

/-- Two-antenna counterexample (`X 0 = {0, 10}`, `X 1 = {5, 11}`) where the literal
index-difference test `pR - pL < W_min` selects `{0, 5}` (span `5`) instead of `{10, 11}`
(span `1`). -/
noncomputable def counterexampleX2 : Fin 2 → Finset ℝ
  | 0 => {0, 10}
  | 1 => {5, 11}

private lemma sortedCandidates_counterexampleX2 :
    sortedCandidates counterexampleX2 = [(0, 0), (5, 1), (10, 0), (11, 1)] := by
  apply sortedCandidates_eq_of_strictMono
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]; norm_num
  · intro v m; fin_cases m <;> simp [counterexampleX2]

/-- On `counterexampleX2`, `slidingWindowIndexDiffSelect` returns `{0, 5}`. -/
theorem slidingWindowIndexDiffSelect_counterexampleX2 :
    slidingWindowIndexDiffSelect counterexampleX2 = {0, 5} := by
  have hsearch : slidingWindowIndexDiffSearch
      ([(0, 0), (5, 1), (10, 0), (11, 1)] : List (ℝ × Fin 2)) = some (0, 2) := by decide
  simp only [slidingWindowIndexDiffSelect, sortedCandidates_counterexampleX2, hsearch,
    windowFinset, windowSlice]; ext x; simp

/-- The subset `{10, 11}` covers both antennas in `counterexampleX2`. -/
theorem coversAll_counterexampleX2_opt : CoversAll counterexampleX2 {10, 11} := by
  rw [coversAll_iff]; refine ⟨by simp, fun m ↦ ?_⟩; fin_cases m
  · exact ⟨10, by simp [counterexampleX2], by simp⟩
  · exact ⟨11, by simp [counterexampleX2], by simp⟩

/-- The spatial span of `{10, 11}` is `1`, while `slidingWindowIndexDiffSelect counterexampleX2`
has spatial span `5`. -/
theorem finsetSpan_counterexampleX2_witnesses :
    finsetSpan {10, 11} = 1 ∧ finsetSpan (slidingWindowIndexDiffSelect counterexampleX2) = 5 := by
  rw [slidingWindowIndexDiffSelect_counterexampleX2,
    finsetSpan_pair_of_le (by norm_num : (10 : ℝ) ≤ 11),
    finsetSpan_pair_of_le (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

/-- The literal index-difference sliding-window test fails to solve the minimum-range subset
selection problem on `counterexampleX2`. -/
theorem not_isMinRangeSelection_slidingWindowIndexDiffSelect_two :
    ¬ IsMinRangeSelection counterexampleX2 (slidingWindowIndexDiffSelect counterexampleX2) := by
  intro hOpt
  have hle := hOpt.2 {10, 11} coversAll_counterexampleX2_opt
  rw [finsetSpan_counterexampleX2_witnesses.1, finsetSpan_counterexampleX2_witnesses.2] at hle
  norm_num at hle

/-- Three-antenna counterexample (`X 0 = {0, 10}`, `X 1 = {2.5, 10.1, 10.15}`, `X 2 = {5, 10.2}`)
where the index difference `pR - pL` is strictly smaller (`2 < 3` in inclusive 1-based indexing,
`3 < 4` in half-open length) on the suboptimal window `{0, 2.5, 5}` (span `5`) than on the
unique optimal window `{10, 10.1, 10.15, 10.2}` (span `0.2`). -/
noncomputable def counterexampleX3 : Fin 3 → Finset ℝ
  | 0 => {0, 10}
  | 1 => {2.5, 10.1, 10.15}
  | 2 => {5, 10.2}

private lemma sortedCandidates_counterexampleX3 :
    sortedCandidates counterexampleX3 =
      [(0, 0), (2.5, 1), (5, 2), (10, 0), (10.1, 1), (10.15, 1), (10.2, 2)] := by
  apply sortedCandidates_eq_of_strictMono
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]; norm_num
  · intro v m; fin_cases m <;> simp [counterexampleX3]

/-- On `counterexampleX3`, `slidingWindowIndexDiffSelect` returns `{0, 2.5, 5}`. -/
theorem slidingWindowIndexDiffSelect_counterexampleX3 :
    slidingWindowIndexDiffSelect counterexampleX3 = {0, 2.5, 5} := by
  have hsearch : slidingWindowIndexDiffSearch
      ([(0, 0), (2.5, 1), (5, 2), (10, 0), (10.1, 1), (10.15, 1), (10.2, 2)] :
        List (ℝ × Fin 3)) = some (0, 3) := by decide
  simp only [slidingWindowIndexDiffSelect, sortedCandidates_counterexampleX3, hsearch,
    windowFinset, windowSlice]; ext x; simp

/-- On `counterexampleX3`, `{10, 10.1, 10.15, 10.2}` has span `0.2`,
`slidingWindowIndexDiffSelect counterexampleX3` has span `5`, and the inclusive index difference
`(pR - 1) - pL` is strictly smaller on `{0, 2.5, 5}` (`2 < 3`). -/
theorem finsetSpan_counterexampleX3_witnesses :
    finsetSpan {10, 10.1, 10.15, 10.2} = (0.2 : ℝ) ∧
    finsetSpan (slidingWindowIndexDiffSelect counterexampleX3) = 5 ∧
    (3 - 1) - 0 < (7 - 1) - 3 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [finsetSpan_quad_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [slidingWindowIndexDiffSelect_counterexampleX3,
      finsetSpan_triple_of_le (by norm_num) (by norm_num)]; norm_num

/-- The subset `{10, 10.1, 10.15, 10.2}` is globally optimal for `counterexampleX3`. -/
theorem isMinRangeSelection_counterexampleX3_opt :
    IsMinRangeSelection counterexampleX3 {10, 10.1, 10.15, 10.2} := by
  have hCov : CoversAll counterexampleX3 {10, 10.1, 10.15, 10.2} := by
    rw [coversAll_iff]; refine ⟨by simp, fun m ↦ ?_⟩; fin_cases m
    · exact ⟨10, by simp [counterexampleX3], by simp⟩
    · exact ⟨10.1, by simp [counterexampleX3], by simp⟩
    · exact ⟨10.2, by simp [counterexampleX3], by simp⟩
  refine ⟨hCov, fun T hT ↦ ?_⟩
  rw [finsetSpan_counterexampleX3_witnesses.1]
  obtain ⟨y0, hy0X, hy0T⟩ := (coversAll_iff.mp hT).2 0
  obtain ⟨y2, hy2X, hy2T⟩ := (coversAll_iff.mp hT).2 2
  simp only [counterexampleX3, Finset.mem_insert, Finset.mem_singleton] at hy0X hy2X
  have habs : |y2 - y0| ≤ finsetSpan T := abs_sub_le_finsetSpan hy2T hy0T
  rcases hy0X with rfl | rfl <;> rcases hy2X with rfl | rfl
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |5 - 0|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |10.2 - 0|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |5 - 10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |10.2 - 10|) habs

/-- The literal index-difference sliding-window test fails to solve the minimum-range subset
selection problem on `counterexampleX3`. -/
theorem not_isMinRangeSelection_slidingWindowIndexDiffSelect_three :
    ¬ IsMinRangeSelection counterexampleX3 (slidingWindowIndexDiffSelect counterexampleX3) := by
  intro hOpt
  have hle := hOpt.2 {10, 10.1, 10.15, 10.2} isMinRangeSelection_counterexampleX3_opt.1
  rw [finsetSpan_counterexampleX3_witnesses.1, finsetSpan_counterexampleX3_witnesses.2.1] at hle
  norm_num at hle

/-- Uniform-cardinality (`Ztilde = 3`) three-antenna counterexample
(`X 0 = {-10, 0, 10}`, `X 1 = {2.5, 10.1, 10.15}`, `X 2 = {5, 10.2, 20}`) where all candidate
sets have size `3` and the literal index-difference test selects `{0, 2.5, 5}` (span `5`) over the
globally optimal `{10, 10.1, 10.15, 10.2}` (span `0.2`). -/
noncomputable def counterexampleX3Uniform : Fin 3 → Finset ℝ
  | 0 => {-10, 0, 10}
  | 1 => {2.5, 10.1, 10.15}
  | 2 => {5, 10.2, 20}

/-- Every candidate set in `counterexampleX3Uniform` has uniform cardinality `3`. -/
theorem counterexampleX3Uniform_card : ∀ m : Fin 3, (counterexampleX3Uniform m).card = 3 := by
  intro m; fin_cases m <;> simp [counterexampleX3Uniform] <;> norm_num

private lemma sortedCandidates_counterexampleX3Uniform :
    sortedCandidates counterexampleX3Uniform =
      [(-10, 0), (0, 0), (2.5, 1), (5, 2), (10, 0), (10.1, 1), (10.15, 1), (10.2, 2),
        (20, 2)] := by
  apply sortedCandidates_eq_of_strictMono
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]; norm_num
  · intro v m; fin_cases m <;> simp [counterexampleX3Uniform]

/-- On `counterexampleX3Uniform`, `slidingWindowIndexDiffSelect` returns `{0, 2.5, 5}`. -/
theorem slidingWindowIndexDiffSelect_counterexampleX3Uniform :
    slidingWindowIndexDiffSelect counterexampleX3Uniform = {0, 2.5, 5} := by
  have hsearch : slidingWindowIndexDiffSearch
      ([(-10, 0), (0, 0), (2.5, 1), (5, 2), (10, 0), (10.1, 1), (10.15, 1), (10.2, 2),
        (20, 2)] : List (ℝ × Fin 3)) = some (1, 4) := by decide
  simp only [slidingWindowIndexDiffSelect, sortedCandidates_counterexampleX3Uniform, hsearch,
    windowFinset, windowSlice]; ext x; simp

/-- On `counterexampleX3Uniform`, `{10, 10.1, 10.15, 10.2}` has span `0.2`,
`slidingWindowIndexDiffSelect counterexampleX3Uniform` has span `5`, and the inclusive index
difference `(pR - 1) - pL` is strictly smaller on `{0, 2.5, 5}` (`2 < 3`). -/
theorem finsetSpan_counterexampleX3Uniform_witnesses :
    finsetSpan {10, 10.1, 10.15, 10.2} = (0.2 : ℝ) ∧
    finsetSpan (slidingWindowIndexDiffSelect counterexampleX3Uniform) = 5 ∧
    (4 - 1) - 1 < (8 - 1) - 4 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [finsetSpan_quad_of_le (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [slidingWindowIndexDiffSelect_counterexampleX3Uniform,
      finsetSpan_triple_of_le (by norm_num) (by norm_num)]; norm_num

/-- The subset `{10, 10.1, 10.15, 10.2}` is globally optimal for `counterexampleX3Uniform`. -/
theorem isMinRangeSelection_counterexampleX3Uniform_opt :
    IsMinRangeSelection counterexampleX3Uniform {10, 10.1, 10.15, 10.2} := by
  have hCov : CoversAll counterexampleX3Uniform {10, 10.1, 10.15, 10.2} := by
    rw [coversAll_iff]; refine ⟨by simp, fun m ↦ ?_⟩; fin_cases m
    · exact ⟨10, by simp [counterexampleX3Uniform], by simp⟩
    · exact ⟨10.1, by simp [counterexampleX3Uniform], by simp⟩
    · exact ⟨10.2, by simp [counterexampleX3Uniform], by simp⟩
  refine ⟨hCov, fun T hT ↦ ?_⟩
  rw [finsetSpan_counterexampleX3Uniform_witnesses.1]
  obtain ⟨y0, hy0X, hy0T⟩ := (coversAll_iff.mp hT).2 0
  obtain ⟨y2, hy2X, hy2T⟩ := (coversAll_iff.mp hT).2 2
  simp only [counterexampleX3Uniform, Finset.mem_insert, Finset.mem_singleton] at hy0X hy2X
  have habs : |y2 - y0| ≤ finsetSpan T := abs_sub_le_finsetSpan hy2T hy0T
  rcases hy0X with rfl | rfl | rfl <;> rcases hy2X with rfl | rfl | rfl
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |5 - -10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |10.2 - -10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |20 - -10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |5 - 0|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |10.2 - 0|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |20 - 0|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |5 - 10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |10.2 - 10|) habs
  · exact le_trans (by norm_num : (0.2 : ℝ) ≤ |20 - 10|) habs

/-- The literal index-difference sliding-window test fails to solve the minimum-range subset
selection problem on the uniform-cardinality `counterexampleX3Uniform`. -/
theorem not_isMinRangeSelection_slidingWindowIndexDiffSelect_three_uniform :
    ¬ IsMinRangeSelection counterexampleX3Uniform
      (slidingWindowIndexDiffSelect counterexampleX3Uniform) := by
  intro hOpt
  have hle := hOpt.2 {10, 10.1, 10.15, 10.2} isMinRangeSelection_counterexampleX3Uniform_opt.1
  rw [finsetSpan_counterexampleX3Uniform_witnesses.1,
    finsetSpan_counterexampleX3Uniform_witnesses.2.1] at hle
  norm_num at hle

end Papers.arxiv_2509_02166
