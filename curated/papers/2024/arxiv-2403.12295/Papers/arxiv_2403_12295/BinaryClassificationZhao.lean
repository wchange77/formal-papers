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

public import Papers.arxiv_2403_12295.ConformalDependence

import Papers.arxiv_2403_12295.AdjustedPValues

/-!
# Binary Non-Trivial Classification: Zhao $p$-Values and `InfoSP` Equivalence

Foundational layer for Section 5.3 (`\label{subsec:min-iid}`,
`Proposition \label{prop:InfoSPClassif}`) and Section F.4 (`\label{proof:prop:InfoSPClassif}`) of
Gazin, Heller, Marandon, and Roquain, *Selecting informative conformal prediction sets with false
coverage rate control* (`arXiv:2403.12295v2`, `GHRM24_Rev.tex`):

1. Defines score non-minimality (`IsNonMinScore`), Zhao's non-minimal calibration
   conformal $p$-values (`zhaoPValue`, `zhaoCalibP`,
   `\eqref{standardpvalue2}`), the active calibration count `nonMinCalCount`, the
   majorized leave-one-out vector `zhaoMajorizedP`, the leave-one-out BH count
   `zhaoLeaveOneOutCount`, and the truncated per-index FCP expectation term
   `zhaoTruncatedTerm`.
2. Proves the exact coincidence `postProcessClassif_infoSP_fullCalib_eq_zhaoPValue`
   between post-processed `InfoSP` with `fullCalibP` vs `zhaoCalibP` for $K = 2$, the i.i.d.
   tie-elimination lemma `ae_binaryScore_zero_ne_one_of_hasNoScoreTies` when
   $n + m \ge 2$, and the FCP reduction `fcp_postProcess_infoSP_eq_sum_zhao`.

## Main declarations

- `IsNonMinScore`, `isNonMinScore_def`, `isNonMinScore_iff`,
  `isNonMinScore_fin2_iff_eq_max`, `isNonMinScore_fin2_iff_one_half_lt`.
- `zhaoPValue`, `zhaoPValue_def`, `zhaoPValue_pos`,
  `zhaoPValue_le_fullCalibratedPValue`, `zhaoPValue_le_one`,
  `zhaoPValue_mem_Icc`, `zhaoPValue_anti_score`.
- `zhaoCalibP`, `zhaoCalibP_def`, `zhaoCalibP_mem_Icc`.
- `nonMinCalCount`, `nonMinCalCount_def`, `nonMinCalCount_le`.
- `zhaoMajorizedP`, `zhaoMajorizedP_def`,
  `zhaoLeaveOneOutCount`, `zhaoLeaveOneOutCount_def`,
  `one_le_zhaoLeaveOneOutCount`, `zhaoLeaveOneOutCount_le`.
- `zhaoTruncatedTerm`, `zhaoTruncatedTerm_def`,
  `zhaoTruncatedTerm_nonneg`, `zhaoTruncatedTerm_le_one`.
- `adjustedPValue_cardLeOne_fin2`,
  `postProcessClassif_infoSP_fullCalib_eq_zhaoPValue`,
  `ae_binaryScore_zero_ne_one_of_hasNoScoreTies`,
  `fcp_postProcess_infoSP_eq_sum_zhao`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\eqref{standardpvalue2}`: `IsNonMinScore`, `zhaoPValue`, `zhaoCalibP`.
- `\label{proof:prop:InfoSPClassif}` (first half):
  `postProcessClassif_infoSP_fullCalib_eq_zhaoPValue`,
  `ae_binaryScore_zero_ne_one_of_hasNoScoreTies`, `zhaoMajorizedP`, `zhaoLeaveOneOutCount`,
  `zhaoTruncatedTerm`, `fcp_postProcess_infoSP_eq_sum_zhao`.

## Formalization notes

See `Papers/arxiv-2403.12295/BinaryClassificationExactFCR.lean` and
`Papers/arxiv-2403.12295/BinaryClassificationCounterexample.lean` for the exact truncated FCR
formula and counterexample to Proposition 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Non-minimal score predicate, Zhao conformal p-values, and truncated FCP term -/

section ZhaoDefinitions

private theorem calIdx_eq {n m : ℕ} (j : Fin n) : calIdx (m := m) j = Fin.castAdd m j := rfl

private theorem testIdx_eq {n m : ℕ} (i : Fin m) : testIdx (n := n) i = Fin.natAdd n i := rfl

private theorem fullCalibP_eq {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    fullCalibP S X Y i y = fullCalibratedPValue (S X) (fun j : Fin n ↦ X (calIdx j))
      (fun j : Fin n ↦ Y (calIdx j)) (X (testIdx i)) y := rfl

private theorem postProcessClassifFull_sel {ι 𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (Xtest : ι → 𝒳) (R : SelectivePredSet ι 𝒴) :
    (postProcessClassifFull S Xtest R).sel = R.sel := rfl

private noncomputable def scoreArgMin {𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (x : 𝒳) : 𝒴 :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun y ↦ S y x) Finset.univ_nonempty)

private theorem scoreArgMin_le {𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (x : 𝒳) (y : 𝒴) : S (scoreArgMin S x) x ≤ S y x :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ (fun z ↦ S z x)
    Finset.univ_nonempty)).2 y (Finset.mem_univ y)

private theorem postProcessClassifFull_pred {ι 𝒳 𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    (S : 𝒴 → 𝒳 → ℝ) (Xtest : ι → 𝒳) (R : SelectivePredSet ι 𝒴) (i : ι) :
    (postProcessClassifFull S Xtest R).pred i =
      @ite (Set 𝒴) (R.pred i = ∅) (Classical.propDecidable _)
        {scoreArgMin S (Xtest i)} (R.pred i) := rfl

private def otherFin2 (y : Fin 2) : Fin 2 := if y = 0 then 1 else 0

private theorem otherFin2_ne (y : Fin 2) : otherFin2 y ≠ y := by
  fin_cases y <;> decide

private theorem fin2_eq_or_eq_other (y z : Fin 2) : z = y ∨ z = otherFin2 y := by
  fin_cases y <;> fin_cases z <;> simp [otherFin2]

private theorem fin2_eq_one_of_ne_zero {y : Fin 2} (hy : y ≠ 0) : y = 1 := by
  fin_cases y
  · exact absurd rfl hy
  · rfl

/-- Non-minimality of label `y`'s score at `x`: `∃ k, S k x < S y x` (rank `R > 1` in
increasing order of `{S k x}`). -/
def IsNonMinScore {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ) (x : 𝒳) (y : 𝒴) : Prop :=
  ∃ k : 𝒴, S k x < S y x

/-- Definitional equality for `IsNonMinScore`. -/
theorem isNonMinScore_def {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ) (x : 𝒳) (y : 𝒴) :
    IsNonMinScore S x y = ∃ k : 𝒴, S k x < S y x := rfl

/-- Characterization of `IsNonMinScore`. -/
@[simp, grind =]
theorem isNonMinScore_iff {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ) (x : 𝒳) (y : 𝒴) :
    IsNonMinScore S x y ↔ ∃ k : 𝒴, S k x < S y x := Iff.rfl

/-- For binary scores with `S 0 x ≠ S 1 x`, `IsNonMinScore S x y` holds iff
`S y x = max (S 0 x) (S 1 x)`. -/
theorem isNonMinScore_fin2_iff_eq_max {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ) {x : 𝒳}
    (hne : S 0 x ≠ S 1 x) (y : Fin 2) :
    IsNonMinScore S x y ↔ S y x = max (S 0 x) (S 1 x) := by
  by_cases hy : y = 0
  · subst hy
    simp only [isNonMinScore_iff]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact absurd hk (lt_irrefl _)
      · rw [fin2_eq_one_of_ne_zero hk0] at hk
        exact (max_eq_left hk.le).symm
    · intro h
      refine ⟨1, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exfalso; exact hne (h.trans (max_eq_right hlt.le))
      · exact hgt
  · rw [fin2_eq_one_of_ne_zero hy]
    simp only [isNonMinScore_iff]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact (max_eq_right hk.le).symm
      · rw [fin2_eq_one_of_ne_zero hk0] at hk
        exact absurd hk (lt_irrefl _)
    · intro h
      refine ⟨0, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exfalso; exact hne (h.trans (max_eq_left hgt.le)).symm

/-- For binary scores with `S 0 x + S 1 x = 1`, `IsNonMinScore S x y` holds iff
`1 / 2 < S y x`. -/
theorem isNonMinScore_fin2_iff_one_half_lt {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ) {x : 𝒳}
    (hsum : S 0 x + S 1 x = 1) (y : Fin 2) :
    IsNonMinScore S x y ↔ 1 / 2 < S y x := by
  by_cases hy : y = 0
  · subst hy
    simp only [isNonMinScore_iff]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact absurd hk (lt_irrefl _)
      · rw [fin2_eq_one_of_ne_zero hk0] at hk; linarith
    · intro h; refine ⟨1, ?_⟩; linarith
  · rw [fin2_eq_one_of_ne_zero hy]
    simp only [isNonMinScore_iff]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; linarith
      · rw [fin2_eq_one_of_ne_zero hk0] at hk; exact absurd hk (lt_irrefl _)
    · intro h; refine ⟨0, ?_⟩; linarith

private theorem scoreArgMin_fin2_lt_other {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ) {x : 𝒳}
    (hne : S 0 x ≠ S 1 x) :
    S (scoreArgMin S x) x < S (otherFin2 (scoreArgMin S x)) x := by
  have hle := scoreArgMin_le S x (otherFin2 (scoreArgMin S x))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  by_cases h0 : scoreArgMin S x = 0
  · have hother : otherFin2 0 = 1 := rfl
    rw [h0, hother] at heq; exact hne heq
  · have h1 : scoreArgMin S x = 1 := fin2_eq_one_of_ne_zero h0
    have hother : otherFin2 1 = 0 := rfl
    rw [h1, hother] at heq; exact hne heq.symm

private theorem scoreArgMin_fin2_eq_iff {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ) {x : 𝒳}
    (hne : S 0 x ≠ S 1 x) (y : Fin 2) :
    scoreArgMin S x = y ↔ ¬ IsNonMinScore S x y := by
  constructor
  · rintro rfl ⟨k, hk⟩
    exact (not_lt.mpr (scoreArgMin_le S x k)) hk
  · intro hnot
    rcases fin2_eq_or_eq_other (scoreArgMin S x) y with rfl | hy
    · rfl
    · exfalso; apply hnot
      refine ⟨scoreArgMin S x, ?_⟩
      rw [hy]
      exact scoreArgMin_fin2_lt_other S hne

private theorem otherFin2_scoreArgMin_eq_max {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ) {x : 𝒳}
    (hne : S 0 x ≠ S 1 x) :
    S (otherFin2 (scoreArgMin S x)) x = max (S 0 x) (S 1 x) := by
  rw [← isNonMinScore_fin2_iff_eq_max S hne]
  exact ⟨scoreArgMin S x, scoreArgMin_fin2_lt_other S hne⟩

private theorem nontrivialClassif_eq_cardLeOne :
    ({C : Set (Fin 2) | C.ncard ≤ 1} : Set (Set (Fin 2))) = {C : Set (Fin 2) | C ≠ Set.univ} := by
  ext C
  simp only [Set.mem_ofPred_eq, ne_eq]
  constructor
  · intro hle huniv
    subst huniv
    have h2 : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
    omega
  · intro hne
    have hex : ∃ y : Fin 2, y ∉ C := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hex
    have hsub : C ⊆ {otherFin2 y} := by
      intro z hz
      rcases fin2_eq_or_eq_other y z with rfl | rfl
      · exact absurd hz hy
      · exact Set.mem_singleton _
    exact (Set.ncard_le_ncard hsub).trans (by simp)

/-- Explicit formula for the non-trivial binary classification adjusted `p`-value
(`ℐ = {C : Set (Fin 2) | C.ncard ≤ 1}`): equals `min (p 0) (p 1)` whenever `p 0, p 1 ∈ [0, 1]`. -/
theorem adjustedPValue_cardLeOne_fin2 {p : Fin 2 → ℝ}
    (hp : ∀ y : Fin 2, p y ∈ Set.Icc (0 : ℝ) 1) :
    adjustedPValue {C : Set (Fin 2) | C.ncard ≤ 1} p = min (p 0) (p 1) := by
  rw [nontrivialClassif_eq_cardLeOne, adjustedPValue_nontrivialClassif hp]
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le p (Finset.mem_univ 0)) (Finset.inf'_le p (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty p fun y _ ↦ ?_
    fin_cases y
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Non-minimal-rank calibration conformal `p`-value:
`((1 + #{j | IsNonMinScore S (Xcal j) (Ycal j) ∧ S y x ≤ S (Ycal j) (Xcal j)}) : ℝ) / (#κ + 1)`.
-/
noncomputable def zhaoPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ := by
  classical
  exact ((1 + #(Finset.univ.filter fun j : κ ↦
    IsNonMinScore S (Xcal j) (Ycal j) ∧ S y x ≤ S (Ycal j) (Xcal j)) : ℕ) : ℝ) /
      ((Fintype.card κ + 1 : ℕ) : ℝ)

/-- Definitional equality for `zhaoPValue`. -/
theorem zhaoPValue_def {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    zhaoPValue S Xcal Ycal x y =
      ((1 + #(@Finset.filter κ
        (fun j : κ ↦ IsNonMinScore S (Xcal j) (Ycal j) ∧ S y x ≤ S (Ycal j) (Xcal j))
        (Classical.decPred _) Finset.univ) : ℕ) : ℝ) / ((Fintype.card κ + 1 : ℕ) : ℝ) := by
  classical
  unfold zhaoPValue
  convert rfl

/-- Lower bound `1 / (#κ + 1) ≤ zhaoPValue`. -/
theorem one_div_le_zhaoPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    1 / ((Fintype.card κ + 1 : ℕ) : ℝ) ≤ zhaoPValue S Xcal Ycal x y := by
  classical
  rw [zhaoPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  omega

/-- Positivity of `zhaoPValue`. -/
theorem zhaoPValue_pos {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 < zhaoPValue S Xcal Ycal x y :=
  lt_of_lt_of_le (by positivity) (one_div_le_zhaoPValue S Xcal Ycal x y)

/-- Pointwise dominance `zhaoPValue ≤ fullCalibratedPValue`. -/
theorem zhaoPValue_le_fullCalibratedPValue {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    zhaoPValue S Xcal Ycal x y ≤ fullCalibratedPValue S Xcal Ycal x y := by
  classical
  rw [zhaoPValue_def, fullCalibratedPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.2

/-- Upper bound `zhaoPValue ≤ 1`. -/
theorem zhaoPValue_le_one {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    zhaoPValue S Xcal Ycal x y ≤ 1 :=
  (zhaoPValue_le_fullCalibratedPValue S Xcal Ycal x y).trans
    (fullCalibratedPValue_le_one S Xcal Ycal x y)

/-- `zhaoPValue` takes values in `[0, 1]`. -/
theorem zhaoPValue_mem_Icc {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) (x : 𝒳) (y : 𝒴) :
    zhaoPValue S Xcal Ycal x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(zhaoPValue_pos S Xcal Ycal x y).le, zhaoPValue_le_one S Xcal Ycal x y⟩

/-- `zhaoPValue` is antitone in the test score `S y x`. -/
theorem zhaoPValue_anti_score {κ 𝒳 𝒴 : Type*} [Fintype κ] (S : 𝒴 → 𝒳 → ℝ)
    (Xcal : κ → 𝒳) (Ycal : κ → 𝒴) {x x' : 𝒳} {y y' : 𝒴} (h : S y x ≤ S y' x') :
    zhaoPValue S Xcal Ycal x' y' ≤ zhaoPValue S Xcal Ycal x y := by
  classical
  rw [zhaoPValue_def, zhaoPValue_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, h.trans hj.2⟩

/-- Indexed Zhao non-minimal calibration conformal `p`-value at test point `i` and label `y`. -/
noncomputable def zhaoCalibP {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) : ℝ :=
  zhaoPValue (S X) (fun j : Fin n ↦ X (calIdx j)) (fun j : Fin n ↦ Y (calIdx j))
    (X (testIdx i)) y

/-- Definitional equality for `zhaoCalibP`. -/
theorem zhaoCalibP_def {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    zhaoCalibP S X Y i y = zhaoPValue (S X) (fun j : Fin n ↦ X (calIdx j))
      (fun j : Fin n ↦ Y (calIdx j)) (X (testIdx i)) y := rfl

/-- `zhaoCalibP` takes values in `[0, 1]`. -/
theorem zhaoCalibP_mem_Icc {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (y : 𝒴) :
    zhaoCalibP S X Y i y ∈ Set.Icc (0 : ℝ) 1 :=
  zhaoPValue_mem_Icc _ _ _ _ _

/-- Number of calibration indices `j : Fin n` whose true-label score is strictly above the
minimum score (`R_j > 1`). -/
noncomputable def nonMinCalCount {n m : ℕ} {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴) : ℕ := by
  classical
  exact #(Finset.univ.filter fun j : Fin n ↦ IsNonMinScore S (X (calIdx j)) (Y (calIdx j)))

/-- Definitional equality for `nonMinCalCount`. -/
theorem nonMinCalCount_def {n m : ℕ} {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴) :
    nonMinCalCount S X Y =
      #(@Finset.filter (Fin n) (fun j : Fin n ↦ IsNonMinScore S (X (calIdx j)) (Y (calIdx j)))
        (Classical.decPred _) Finset.univ) := by
  classical
  unfold nonMinCalCount
  convert rfl

/-- `nonMinCalCount S X Y ≤ n`. -/
theorem nonMinCalCount_le {n m : ℕ} {𝒳 𝒴 : Type*} (S : 𝒴 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴) :
    nonMinCalCount S X Y ≤ n := by
  classical
  rw [nonMinCalCount_def]
  simpa using Finset.card_filter_le Finset.univ
    (fun j : Fin n ↦ IsNonMinScore S (X (calIdx j)) (Y (calIdx j)))

/-- Leave-one-out majorized `p`-value vector `q'` at test index `i` for binary classification:
`0` at `j = i`, and `(1 / (n + 1)) * #{s ∈ A_i | max (S 0 (X_{n+j})) (S 1 (X_{n+j})) ≤ s}`
at `j ≠ i`, where `A_i` combines the non-minimal calibration scores with `S (Y_{n+i}) (X_{n+i})`. -/
noncomputable def zhaoMajorizedP {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (i : Fin m) (j : Fin m) : ℝ := by
  classical
  exact if j = i then 0
  else ((#(Finset.univ.filter fun l : Fin n ↦
    IsNonMinScore S (X (calIdx l)) (Y (calIdx l)) ∧
      max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (calIdx l)) (X (calIdx l))) +
    (if max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (testIdx i)) (X (testIdx i))
      then 1 else 0) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

/-- Definitional equality for `zhaoMajorizedP`. -/
theorem zhaoMajorizedP_def {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (i : Fin m) (j : Fin m) :
    zhaoMajorizedP S X Y i j =
      if j = i then 0
      else ((#(@Finset.filter (Fin n) (fun l : Fin n ↦
        IsNonMinScore S (X (calIdx l)) (Y (calIdx l)) ∧
          max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (calIdx l)) (X (calIdx l)))
        (Classical.decPred _) Finset.univ) +
        (if max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (testIdx i)) (X (testIdx i))
          then 1 else 0) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  unfold zhaoMajorizedP
  convert rfl

/-- Specialization of `zhaoMajorizedP` at the left-out coordinate `i`: equals `0`. -/
@[simp]
theorem zhaoMajorizedP_self {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (i : Fin m) :
    zhaoMajorizedP S X Y i i = 0 := by
  rw [zhaoMajorizedP_def]
  simp

/-- Specialization of `zhaoMajorizedP` at `j ≠ i`. -/
theorem zhaoMajorizedP_of_ne {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) {i j : Fin m} (hji : j ≠ i) :
    zhaoMajorizedP S X Y i j =
      ((#(@Finset.filter (Fin n) (fun l : Fin n ↦
        IsNonMinScore S (X (calIdx l)) (Y (calIdx l)) ∧
          max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (calIdx l)) (X (calIdx l)))
        (Classical.decPred _) Finset.univ) +
        (if max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (testIdx i)) (X (testIdx i))
          then 1 else 0) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [zhaoMajorizedP_def]
  simp [hji]

/-- Leave-one-out Benjamini--Hochberg rejection count `K_i = bhCount α (zhaoMajorizedP S X Y i)`.
-/
noncomputable def zhaoLeaveOneOutCount {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) : ℕ :=
  bhCount α (zhaoMajorizedP S X Y i)

/-- Definitional equality for `zhaoLeaveOneOutCount`. -/
theorem zhaoLeaveOneOutCount_def {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) :
    zhaoLeaveOneOutCount S X Y α i = bhCount α (zhaoMajorizedP S X Y i) := rfl

/-- For `0 ≤ α` and `0 < m`, `1 ≤ zhaoLeaveOneOutCount S X Y α i`. -/
theorem one_le_zhaoLeaveOneOutCount {n m : ℕ} (hm : 0 < m) {𝒳 : Type*}
    (S : Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    {α : ℝ} (hα : 0 ≤ α) (i : Fin m) :
    1 ≤ zhaoLeaveOneOutCount S X Y α i := by
  classical
  rw [zhaoLeaveOneOutCount_def, bhCount_def]
  refine le_stepUpCount_of_le_card_filter _ _ le_rfl (by simpa using Nat.succ_le_of_lt hm) ?_
  refine Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
  rw [zhaoMajorizedP_self]
  exact bhThreshold_nonneg (Fin m) hα 1

/-- Upper bound `zhaoLeaveOneOutCount S X Y α i ≤ m`. -/
theorem zhaoLeaveOneOutCount_le {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) :
    zhaoLeaveOneOutCount S X Y α i ≤ m := by
  rw [zhaoLeaveOneOutCount_def, bhCount_def]
  simpa using stepUpCount_le_card (bhThreshold (Fin m) α) (zhaoMajorizedP S X Y i)

/-- Truncated conditional FCP contribution at test index `i` for binary non-trivial
classification: `min ⌊(n + 1) * α * K_i / m⌋₊ (n' + 1) / ((n' + 1) * K_i)` when
`IsNonMinScore S (X (testIdx i)) (Y (testIdx i))`, and `0` otherwise. -/
noncomputable def zhaoTruncatedTerm {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) : ℝ := by
  classical
  exact if IsNonMinScore S (X (testIdx i)) (Y (testIdx i)) then
    ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
        (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)))
        (nonMinCalCount S X Y + 1) : ℕ) : ℝ) /
      (((nonMinCalCount S X Y + 1 : ℕ) : ℝ) *
        (zhaoLeaveOneOutCount S X Y α i : ℝ))
  else 0

/-- Definitional equality for `zhaoTruncatedTerm`. -/
theorem zhaoTruncatedTerm_def {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) :
    zhaoTruncatedTerm S X Y α i =
      @ite ℝ (IsNonMinScore S (X (testIdx i)) (Y (testIdx i))) (Classical.propDecidable _)
        (((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
            (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)))
            (nonMinCalCount S X Y + 1) : ℕ) : ℝ) /
          (((nonMinCalCount S X Y + 1 : ℕ) : ℝ) *
            (zhaoLeaveOneOutCount S X Y α i : ℝ)))
        0 := rfl

/-- Nonnegativity of `zhaoTruncatedTerm`. -/
theorem zhaoTruncatedTerm_nonneg {n m : ℕ} {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) (α : ℝ) (i : Fin m) :
    0 ≤ zhaoTruncatedTerm S X Y α i := by
  rw [zhaoTruncatedTerm_def]
  split_ifs <;> positivity

/-- Upper bound `zhaoTruncatedTerm ≤ 1` whenever `0 < m` and `0 ≤ α`. -/
theorem zhaoTruncatedTerm_le_one {n m : ℕ} (hm : 0 < m) {𝒳 : Type*} (S : Fin 2 → 𝒳 → ℝ)
    (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2) {α : ℝ} (hα : 0 ≤ α) (i : Fin m) :
    zhaoTruncatedTerm S X Y α i ≤ 1 := by
  rw [zhaoTruncatedTerm_def]
  split_ifs
  · have hK1 : (1 : ℝ) ≤ (zhaoLeaveOneOutCount S X Y α i : ℝ) := by
      exact_mod_cast one_le_zhaoLeaveOneOutCount hm S X Y hα i
    rw [div_le_one (by positivity)]
    have hmin_le : ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
        (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)))
        (nonMinCalCount S X Y + 1) : ℕ) : ℝ) ≤ ((nonMinCalCount S X Y + 1 : ℕ) : ℝ) := by
      exact_mod_cast min_le_right _ _
    calc ((min _ _ : ℕ) : ℝ) ≤ ((nonMinCalCount S X Y + 1 : ℕ) : ℝ) := hmin_le
      _ = ((nonMinCalCount S X Y + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((nonMinCalCount S X Y + 1 : ℕ) : ℝ) * (zhaoLeaveOneOutCount S X Y α i : ℝ) :=
        mul_le_mul_of_nonneg_left hK1 (by positivity)
  · exact zero_le_one

end ZhaoDefinitions

/-! ### 2. Measurability helpers, InfoSP equivalence with Zhao p-values, and FCP reduction -/

section EquivalenceAndReduction

/-- Measurability of `{ω | IsNonMinScore S (X ω) (Y ω)}` for binary measurable scores. -/
theorem measurable_isNonMinScore_fin2 {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {ω | IsNonMinScore S (X ω) (Y ω)} := by
  have h_eq : {ω | IsNonMinScore S (X ω) (Y ω)} =
      ({ω | Y ω = 0} ∩ {ω | S 1 (X ω) < S 0 (X ω)}) ∪
      ({ω | Y ω = 1} ∩ {ω | S 0 (X ω) < S 1 (X ω)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, isNonMinScore_iff]
    by_cases hy : Y ω = 0
    · have hy_ne : Y ω ≠ 1 := by rw [hy]; decide
      refine ⟨fun ⟨k, hk⟩ ↦ Or.inl ⟨hy, ?_⟩, fun h ↦ h.elim
        (fun h0 ↦ ⟨1, by rw [hy]; exact h0.2⟩) (fun h1 ↦ absurd h1.1 hy_ne)⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [hy] at hk; exact absurd hk (lt_irrefl _)
      · rw [fin2_eq_one_of_ne_zero hk0, hy] at hk; exact hk
    · have hy1 := fin2_eq_one_of_ne_zero hy
      refine ⟨fun ⟨k, hk⟩ ↦ Or.inr ⟨hy1, ?_⟩, fun h ↦ h.elim
        (fun h0 ↦ absurd h0.1 hy) (fun h1 ↦ ⟨0, by rw [hy1]; exact h1.2⟩)⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [hy1] at hk; exact hk
      · rw [fin2_eq_one_of_ne_zero hk0, hy1] at hk; exact absurd hk (lt_irrefl _)
  rw [h_eq]
  have hY0 : MeasurableSet {ω | Y ω = 0} :=
    (MeasurableSet.of_discrete (s := ({0} : Set (Fin 2)))).preimage hY
  have hY1 : MeasurableSet {ω | Y ω = 1} :=
    (MeasurableSet.of_discrete (s := ({1} : Set (Fin 2)))).preimage hY
  exact (hY0.inter (measurableSet_lt ((hS_meas 1).comp hX) ((hS_meas 0).comp hX))).union
    (hY1.inter (measurableSet_lt ((hS_meas 0).comp hX) ((hS_meas 1).comp hX)))

/-- Measurability of `ω ↦ S (Y ω) (X ω)` for binary measurable scores. -/
theorem measurable_score_eval {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → 𝒳} {Y : Ω → Fin 2} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ S (Y ω) (X ω) := by
  have h_eq : (fun ω ↦ S (Y ω) (X ω)) =
      fun ω ↦ if Y ω = 0 then S 0 (X ω) else S 1 (X ω) := by
    ext ω
    by_cases hy : Y ω = 0
    · simp [hy]
    · simp [fin2_eq_one_of_ne_zero hy]
  rw [h_eq]
  exact Measurable.ite ((MeasurableSet.of_discrete (s := ({0} : Set (Fin 2)))).preimage hY)
    ((hS_meas 0).comp hX) ((hS_meas 1).comp hX)

/-- Measurability of `ω ↦ zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i))`. -/
theorem measurable_zhaoCalibP_true {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) (i : Fin m) :
    Measurable fun ω ↦ zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i)) := by
  classical
  have h_eq : (fun ω ↦ zhaoCalibP (fun _ ↦ S) (X ω) (Y ω) i (Y ω (testIdx i))) =
      fun ω ↦ ((1 + ∑ j : Fin n, if IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j)) ∧
          S (Y ω (testIdx i)) (X ω (testIdx i)) ≤ S (Y ω (calIdx j)) (X ω (calIdx j))
        then (1 : ℕ) else 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    ext ω
    rw [zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin, Finset.card_filter]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> tauto
  rw [h_eq]
  have hsum : Measurable fun ω ↦ ∑ j : Fin n,
      if IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j)) ∧
          S (Y ω (testIdx i)) (X ω (testIdx i)) ≤ S (Y ω (calIdx j)) (X ω (calIdx j))
        then (1 : ℕ) else 0 := by
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    have h1 := measurable_isNonMinScore_fin2 hS_meas
      ((measurable_pi_apply (calIdx j)).comp hX) ((measurable_pi_apply (calIdx j)).comp hY)
    have h2 := measurableSet_le
      (measurable_score_eval hS_meas ((measurable_pi_apply (testIdx i)).comp hX)
        ((measurable_pi_apply (testIdx i)).comp hY))
      (measurable_score_eval hS_meas ((measurable_pi_apply (calIdx j)).comp hX)
        ((measurable_pi_apply (calIdx j)).comp hY))
    exact Measurable.ite (h1.inter h2) measurable_const measurable_const
  exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
    (measurable_const.add hsum)).div_const _

/-- Measurability of `ω ↦ nonMinCalCount S (X ω) (Y ω)`. -/
theorem measurable_nonMinCalCount {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω ↦ nonMinCalCount S (X ω) (Y ω) := by
  classical
  rw [show (fun ω ↦ nonMinCalCount S (X ω) (Y ω)) = fun ω ↦ ∑ j : Fin n,
      if IsNonMinScore S (X ω (calIdx j)) (Y ω (calIdx j)) then (1 : ℕ) else 0 by
    ext ω; rw [nonMinCalCount_def, Finset.card_filter]]
  refine Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurable_isNonMinScore_fin2 hS_meas
    ((measurable_pi_apply (calIdx j)).comp hX) ((measurable_pi_apply (calIdx j)).comp hY)

/-- Measurability of `ω ↦ zhaoLeaveOneOutCount S (X ω) (Y ω) α i`. -/
theorem measurable_zhaoLeaveOneOutCount {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) (α : ℝ) (i : Fin m) :
    Measurable fun ω ↦ zhaoLeaveOneOutCount S (X ω) (Y ω) α i := by
  classical
  simp_rw [zhaoLeaveOneOutCount_def]
  refine measurable_bhCount α fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [measurable_const]
  · have h_eq : (fun ω ↦ zhaoMajorizedP S (X ω) (Y ω) i j) = fun ω ↦
        (((∑ l : Fin n, if IsNonMinScore S (X ω (calIdx l)) (Y ω (calIdx l)) ∧
            max (S 0 (X ω (testIdx j))) (S 1 (X ω (testIdx j))) ≤
              S (Y ω (calIdx l)) (X ω (calIdx l)) then (1 : ℕ) else 0) +
          (if max (S 0 (X ω (testIdx j))) (S 1 (X ω (testIdx j))) ≤
            S (Y ω (testIdx i)) (X ω (testIdx i)) then 1 else 0) : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ) := by
      ext ω
      rw [zhaoMajorizedP_of_ne _ _ _ hji, Finset.card_filter]
      congr 3
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> tauto
    rw [h_eq]
    have hmax_j : Measurable fun ω ↦ max (S 0 (X ω (testIdx j))) (S 1 (X ω (testIdx j))) :=
      ((hS_meas 0).comp ((measurable_pi_apply (testIdx j)).comp hX)).max
        ((hS_meas 1).comp ((measurable_pi_apply (testIdx j)).comp hX))
    have hsum : Measurable fun ω ↦ ∑ l : Fin n,
        if IsNonMinScore S (X ω (calIdx l)) (Y ω (calIdx l)) ∧
            max (S 0 (X ω (testIdx j))) (S 1 (X ω (testIdx j))) ≤
              S (Y ω (calIdx l)) (X ω (calIdx l)) then (1 : ℕ) else 0 := by
      refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
      have h1 := measurable_isNonMinScore_fin2 hS_meas
        ((measurable_pi_apply (calIdx l)).comp hX) ((measurable_pi_apply (calIdx l)).comp hY)
      have h2 := measurableSet_le hmax_j
        (measurable_score_eval hS_meas ((measurable_pi_apply (calIdx l)).comp hX)
          ((measurable_pi_apply (calIdx l)).comp hY))
      exact Measurable.ite (h1.inter h2) measurable_const measurable_const
    have htest : Measurable fun ω ↦
        if max (S 0 (X ω (testIdx j))) (S 1 (X ω (testIdx j))) ≤
          S (Y ω (testIdx i)) (X ω (testIdx i)) then (1 : ℕ) else 0 :=
      Measurable.ite (measurableSet_le hmax_j
        (measurable_score_eval hS_meas ((measurable_pi_apply (testIdx i)).comp hX)
          ((measurable_pi_apply (testIdx i)).comp hY)))
        measurable_const measurable_const
    exact ((Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp (hsum.add htest)).div_const _

/-- Measurability of `ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i`. -/
theorem measurable_zhaoTruncatedTerm {n m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) (α : ℝ) (i : Fin m) :
    Measurable fun ω ↦ zhaoTruncatedTerm S (X ω) (Y ω) α i := by
  simp_rw [zhaoTruncatedTerm_def]
  refine Measurable.ite (measurable_isNonMinScore_fin2 hS_meas
    ((measurable_pi_apply (testIdx i)).comp hX) ((measurable_pi_apply (testIdx i)).comp hY))
    ?_ measurable_const
  have hK := measurable_zhaoLeaveOneOutCount hS_meas hX hY α i
  have hn' := measurable_nonMinCalCount hS_meas hX hY
  have hfl_nat : Measurable fun ω ↦
      Nat.floor (((n + 1 : ℕ) : ℝ) * α *
        (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦
      Nat.floor (((n + 1 : ℕ) : ℝ) * α * (k : ℝ) / (m : ℝ)))).comp hK
  have hmin_nat : Measurable fun ω ↦
      min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
        (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)))
        (nonMinCalCount S (X ω) (Y ω) + 1) :=
    hfl_nat.min (hn'.add measurable_const)
  have hnum : Measurable fun ω ↦
      ((min (Nat.floor (((n + 1 : ℕ) : ℝ) * α *
        (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) / (m : ℝ)))
        (nonMinCalCount S (X ω) (Y ω) + 1) : ℕ) : ℝ) :=
    (measurable_of_countable (α := ℕ) Nat.cast).comp hmin_nat
  have hnp1 : Measurable fun ω ↦ ((nonMinCalCount S (X ω) (Y ω) + 1 : ℕ) : ℝ) :=
    (Measurable.of_discrete (f := fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ))).comp hn'
  have hK_real : Measurable fun ω ↦ (zhaoLeaveOneOutCount S (X ω) (Y ω) α i : ℝ) :=
    (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp hK
  exact hnum.div (hnp1.mul hK_real)

private theorem fullCalibP_eq_zhaoCalibP_at_max {n m : ℕ} {𝒳 : Type*}
    (S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (hsum : ∀ k : Fin (n + m), S X 0 (X k) + S X 1 (X k) = 1)
    (hne : ∀ k : Fin (n + m), S X 0 (X k) ≠ S X 1 (X k)) (i : Fin m) :
    let yMax := otherFin2 (scoreArgMin (S X) (X (testIdx i)))
    fullCalibP S X Y i yMax = zhaoCalibP S X Y i yMax := by
  classical
  intro yMax
  rw [fullCalibP_eq, fullCalibratedPValue_def, zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin]
  congr 3
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmax : S X yMax (X (testIdx i)) = max (S X 0 (X (testIdx i))) (S X 1 (X (testIdx i))) :=
    otherFin2_scoreArgMin_eq_max (S X) (hne (testIdx i))
  have hi_gt : 1 / 2 < S X yMax (X (testIdx i)) := by
    rw [hmax]
    rcases lt_or_gt_of_ne (hne (testIdx i)) with h01 | h10
    · rw [max_eq_right h01.le]; linarith [hsum (testIdx i)]
    · rw [max_eq_left h10.le]; linarith [hsum (testIdx i)]
  by_cases hle : S X yMax (X (testIdx i)) ≤ S X (Y (calIdx j)) (X (calIdx j))
  · have hnm : IsNonMinScore (S X) (X (calIdx j)) (Y (calIdx j)) :=
      (isNonMinScore_fin2_iff_one_half_lt (S X) (hsum (calIdx j)) (Y (calIdx j))).mpr
        (hi_gt.trans_le hle)
    split_ifs <;> tauto
  · split_ifs <;> tauto

private theorem adjustedPValue_zhaoCalibP_eq_max {n m : ℕ} {𝒳 : Type*}
    (S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (i : Fin m) :
    let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
    let yMax := otherFin2 (scoreArgMin (S X) (X (testIdx i)))
    adjustedPValue ℐ (zhaoCalibP S X Y i) = zhaoCalibP S X Y i yMax := by
  intro ℐ yMax
  let yMin := scoreArgMin (S X) (X (testIdx i))
  have hpZ_le : zhaoCalibP S X Y i yMax ≤ zhaoCalibP S X Y i yMin := by
    rw [zhaoCalibP_def, zhaoCalibP_def]
    exact zhaoPValue_anti_score (S X) _ _ (scoreArgMin_le (S X) (X (testIdx i)) yMax)
  rw [adjustedPValue_cardLeOne_fin2 fun y ↦ zhaoCalibP_mem_Icc S X Y i y]
  by_cases hy : yMin = 0
  · have hMax : yMax = 1 := by simp [yMax, yMin, otherFin2, hy]
    rw [hMax, hy] at hpZ_le
    rw [hMax]
    exact min_eq_right hpZ_le
  · have hMin : yMin = 1 := fin2_eq_one_of_ne_zero hy
    have hMax : yMax = 0 := by simp [yMax, yMin, otherFin2, hMin]
    rw [hMax, hMin] at hpZ_le
    rw [hMax]
    exact min_eq_left hpZ_le

private theorem adjustedPValue_fullCalibP_eq_zhaoCalibP {n m : ℕ} {𝒳 : Type*}
    (S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (hsum : ∀ k : Fin (n + m), S X 0 (X k) + S X 1 (X k) = 1)
    (hne : ∀ k : Fin (n + m), S X 0 (X k) ≠ S X 1 (X k)) (i : Fin m) :
    let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
    adjustedPValue ℐ (fullCalibP S X Y i) = adjustedPValue ℐ (zhaoCalibP S X Y i) := by
  intro ℐ
  let yMin := scoreArgMin (S X) (X (testIdx i))
  let yMax := otherFin2 yMin
  have hpF_le : fullCalibP S X Y i yMax ≤ fullCalibP S X Y i yMin := by
    rw [fullCalibP_eq, fullCalibP_eq]
    exact fullCalibratedPValue_anti_score (S X) _ _ (scoreArgMin_le (S X) (X (testIdx i)) yMax)
  have hpF_min : min (fullCalibP S X Y i 0) (fullCalibP S X Y i 1) = fullCalibP S X Y i yMax := by
    by_cases hy : yMin = 0
    · have hMax : yMax = 1 := by simp [yMax, yMin, otherFin2, hy]
      rw [hMax, hy] at hpF_le; rw [hMax]; exact min_eq_right hpF_le
    · have hMin : yMin = 1 := fin2_eq_one_of_ne_zero hy
      have hMax : yMax = 0 := by simp [yMax, yMin, otherFin2, hMin]
      rw [hMax, hMin] at hpF_le; rw [hMax]; exact min_eq_left hpF_le
  rw [adjustedPValue_cardLeOne_fin2 fun y ↦ by
      rw [fullCalibP_eq]; exact fullCalibratedPValue_mem_Icc _ _ _ _ _,
    adjustedPValue_zhaoCalibP_eq_max, hpF_min]
  exact fullCalibP_eq_zhaoCalibP_at_max S X Y hsum hne i

private theorem postProcess_zhao_pred_of_mem {n m : ℕ} {𝒳 : Type*}
    (S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    {α : ℝ} (hα : 0 ≤ α) {i : Fin m}
    (hi : i ∈ infoSPSelection {C : Set (Fin 2) | C.ncard ≤ 1} (zhaoCalibP S X Y) α) :
    let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
    let yMin := scoreArgMin (S X) (X (testIdx i))
    let pZ := zhaoCalibP S X Y
    otherFin2 yMin ∉ conformalPredSet (pZ i) (infoSPThreshold ℐ pZ α) ∧
      @ite (Set (Fin 2)) (conformalPredSet (pZ i) (infoSPThreshold ℐ pZ α) = ∅)
        (Classical.propDecidable _) {yMin} (conformalPredSet (pZ i) (infoSPThreshold ℐ pZ α)) =
        {yMin} := by
  intro ℐ yMin pZ
  let yMax := otherFin2 yMin
  have hq_val : adjustedPValue ℐ (pZ i) = pZ i yMax :=
    adjustedPValue_zhaoCalibP_eq_max S X Y i
  have hqi_le : pZ i yMax ≤ infoSPThreshold ℐ pZ α := by
    rw [← hq_val]
    have hi_bh : i ∈ bhRejectionSet α fun j ↦ adjustedPValue ℐ (pZ j) := hi
    rw [bhRejectionSet_def, mem_stepUpSet_iff] at hi_bh
    have hcard : #(infoSPSelection ℐ pZ α) = bhCount α fun j ↦ adjustedPValue ℐ (pZ j) :=
      card_bhRejectionSet hα _
    rw [infoSPThreshold_def, hcard, ← bhThreshold_def]
    exact hi_bh.2
  have hnot_max : yMax ∉ conformalPredSet (pZ i) (infoSPThreshold ℐ pZ α) := by
    rw [mem_conformalPredSet_iff, not_lt]; exact hqi_le
  refine ⟨hnot_max, ?_⟩
  by_cases hem : conformalPredSet (pZ i) (infoSPThreshold ℐ pZ α) = ∅
  · simp [hem]
  · split_ifs
    ext y
    rcases fin2_eq_or_eq_other yMin y with rfl | rfl
    · constructor
      · intro _; exact Set.mem_singleton _
      · intro _
        obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hem
        rcases fin2_eq_or_eq_other yMin z with rfl | rfl
        · exact hz
        · exact absurd hz hnot_max
    · exact ⟨fun h ↦ absurd h hnot_max, fun h ↦ absurd h (otherFin2_ne yMin)⟩

/-- Equivalence of post-processed `InfoSP` using `fullCalibP` vs `zhaoCalibP` for binary
non-trivial classification (`K = 2`, `ℐ = {C | C.ncard ≤ 1}`). -/
theorem postProcessClassif_infoSP_fullCalib_eq_zhaoPValue {n m : ℕ} {𝒳 : Type*}
    (S : (Fin (n + m) → 𝒳) → Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (hsum : ∀ k : Fin (n + m), S X 0 (X k) + S X 1 (X k) = 1)
    (hne : ∀ k : Fin (n + m), S X 0 (X k) ≠ S X 1 (X k))
    {α : ℝ} (hα : 0 ≤ α) :
    postProcessClassifFull (S X) (fun i ↦ X (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (fullCalibP S X Y) α) =
      postProcessClassifFull (S X) (fun i ↦ X (testIdx i))
        (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (zhaoCalibP S X Y) α) := by
  let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
  let pF := fullCalibP S X Y
  let pZ := zhaoCalibP S X Y
  have hq_eq : (fun i : Fin m ↦ adjustedPValue ℐ (pF i)) =
      fun i : Fin m ↦ adjustedPValue ℐ (pZ i) :=
    funext fun i ↦ adjustedPValue_fullCalibP_eq_zhaoCalibP S X Y hsum hne i
  have hsel_eq : infoSPSelection ℐ pF α = infoSPSelection ℐ pZ α := by
    rw [infoSPSelection_def, infoSPSelection_def, hq_eq]
  have hthr_eq : infoSPThreshold ℐ pF α = infoSPThreshold ℐ pZ α := by
    rw [infoSPThreshold_def, infoSPThreshold_def, hsel_eq]
  have hpred_eq : (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pF α)).pred =
      (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred := by
    funext i
    rw [postProcessClassifFull_pred, postProcessClassifFull_pred, infoSPProc_pred,
      infoSPProc_pred, hthr_eq]
    let yMin := scoreArgMin (S X) (X (testIdx i))
    let yMax := otherFin2 yMin
    have hp_max_eq : pF i yMax = pZ i yMax := fullCalibP_eq_zhaoCalibP_at_max S X Y hsum hne i
    have hq_val : adjustedPValue ℐ (pZ i) = pZ i yMax := adjustedPValue_zhaoCalibP_eq_max S X Y i
    by_cases hi : i ∈ infoSPSelection ℐ pZ α
    · obtain ⟨hnot_Z, hcol_Z⟩ := postProcess_zhao_pred_of_mem S X Y hα hi
      rw [mem_conformalPredSet_iff] at hnot_Z
      have hnot_F : yMax ∉ conformalPredSet (pF i) (infoSPThreshold ℐ pZ α) := by
        rw [mem_conformalPredSet_iff, not_lt, hp_max_eq]
        exact not_lt.mp hnot_Z
      have hcol_F : @ite (Set (Fin 2))
          (conformalPredSet (pF i) (infoSPThreshold ℐ pZ α) = ∅) (Classical.propDecidable _)
          {yMin} (conformalPredSet (pF i) (infoSPThreshold ℐ pZ α)) = {yMin} := by
        by_cases hem : conformalPredSet (pF i) (infoSPThreshold ℐ pZ α) = ∅
        · simp [hem]
        · split_ifs
          ext y
          rcases fin2_eq_or_eq_other yMin y with rfl | rfl
          · constructor
            · intro _; exact Set.mem_singleton _
            · intro _
              obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hem
              rcases fin2_eq_or_eq_other yMin z with rfl | rfl
              · exact hz
              · exact absurd hz hnot_F
          · exact ⟨fun h ↦ absurd h hnot_F, fun h ↦ absurd h (otherFin2_ne yMin)⟩
      rw [hcol_F, hcol_Z]
    · have h_univ : ∀ (p : Fin 2 → ℝ), (∀ y : Fin 2, infoSPThreshold ℐ pZ α < p y) →
          conformalPredSet p (infoSPThreshold ℐ pZ α) = Set.univ := by
        intro p hp_gt; ext y; simp [mem_conformalPredSet_iff, hp_gt y]
      have ht_lt : ∀ y : Fin 2,
          infoSPThreshold ℐ pZ α < pZ i y ∧ infoSPThreshold ℐ pZ α < pF i y := by
        have hle_Z : pZ i yMax ≤ pZ i yMin := by
          rw [show pZ i yMax = zhaoCalibP S X Y i yMax from rfl,
            show pZ i yMin = zhaoCalibP S X Y i yMin from rfl, zhaoCalibP_def, zhaoCalibP_def]
          exact zhaoPValue_anti_score (S X) _ _ (scoreArgMin_le (S X) (X (testIdx i)) yMax)
        have hle_F : pF i yMax ≤ pF i yMin := by
          rw [show pF i yMax = fullCalibP S X Y i yMax from rfl,
            show pF i yMin = fullCalibP S X Y i yMin from rfl, fullCalibP_eq, fullCalibP_eq]
          exact fullCalibratedPValue_anti_score (S X) _ _
            (scoreArgMin_le (S X) (X (testIdx i)) yMax)
        have ht_lt_max : infoSPThreshold ℐ pZ α < pZ i yMax := by
          by_cases hem : infoSPSelection ℐ pZ α = ∅
          · have ht0 : infoSPThreshold ℐ pZ α = 0 := by rw [infoSPThreshold_def, hem]; simp
            rw [ht0]; exact zhaoPValue_pos _ _ _ _ _
          · have hpos : 0 < bhCount α fun j ↦ adjustedPValue ℐ (pZ j) := by
              rw [← card_bhRejectionSet hα]
              exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
            have hi_bh : ¬ i ∈ bhRejectionSet α fun j ↦ adjustedPValue ℐ (pZ j) := hi
            rw [bhRejectionSet_def, mem_stepUpSet_iff] at hi_bh
            have hnot : ¬ adjustedPValue ℐ (pZ i) ≤
                bhThreshold (Fin m) α (bhCount α fun j ↦ adjustedPValue ℐ (pZ j)) :=
              fun hle ↦ hi_bh ⟨hpos, hle⟩
            rw [hq_val, bhThreshold_def, ← card_bhRejectionSet hα] at hnot
            exact lt_of_not_ge hnot
        intro y
        rcases fin2_eq_or_eq_other yMin y with rfl | rfl
        · exact ⟨ht_lt_max.trans_le hle_Z, (ht_lt_max.trans_eq hp_max_eq.symm).trans_le hle_F⟩
        · exact ⟨ht_lt_max, ht_lt_max.trans_eq hp_max_eq.symm⟩
      rw [h_univ (pF i) (fun y ↦ (ht_lt y).2), h_univ (pZ i) (fun y ↦ (ht_lt y).1)]
  rcases h1 : postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pF α) with
    ⟨sel₁, pred₁⟩
  rcases h2 : postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α) with
    ⟨sel₂, pred₂⟩
  have hs : sel₁ = sel₂ := by
    have ha : (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pF α)).sel =
        sel₁ := by rw [h1]
    have hb : (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).sel =
        sel₂ := by rw [h2]
    rw [← ha, ← hb, postProcessClassifFull_sel, postProcessClassifFull_sel, infoSPProc_sel,
      infoSPProc_sel]
    exact hsel_eq
  have hp : pred₁ = pred₂ := by
    have ha : (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pF α)).pred =
        pred₁ := by rw [h1]
    have hb : (postProcessClassifFull (S X) (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred =
        pred₂ := by rw [h2]
    rw [← ha, ← hb]
    exact hpred_eq
  subst hs hp
  rfl

/-- Under i.i.d. observations `(X_j, Y_j)` with `2 ≤ n + m`, `S 0 x + S 1 x = 1`, and a.s. no
score ties (`HasNoScoreTies`), `S 0 (X ω k) ≠ S 1 (X ω k)` holds almost surely for all
`k : Fin (n + m)`. -/
theorem ae_binaryScore_zero_ne_one_of_hasNoScoreTies {n m : ℕ} (hnm : 2 ≤ n + m)
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω}
    {S : Fin 2 → 𝒳 → ℝ} (hS_meas : ∀ k : Fin 2, Measurable (S k))
    (hS_sum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → Fin 2}
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : HasNoScoreTies S (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ) :
    ∀ᵐ ω ∂μ, ∀ k : Fin (n + m), S 0 (X ω k) ≠ S 1 (X ω k) := by
  let idx₀ : Fin (n + m) := ⟨0, by omega⟩
  let idx₁ : Fin (n + m) := ⟨1, by omega⟩
  have h01 : idx₀ ≠ idx₁ := by simp [idx₀, idx₁, Fin.ext_iff]
  let A : Set (𝒳 × Fin 2) := {p | S 0 p.1 = S 1 p.1}
  have hA_meas : MeasurableSet A :=
    measurableSet_eq_fun ((hS_meas 0).comp measurable_fst) ((hS_meas 1).comp measurable_fst)
  let E : Fin (n + m) → Set Ω := fun k ↦ {ω | S 0 (X ω k) = S 1 (X ω k)}
  have hE_pre : ∀ k, E k = (fun ω ↦ (X ω k, Y ω k)) ⁻¹' A := fun k ↦ rfl
  have hE_eq : ∀ k : Fin (n + m), μ (E k) = μ (E idx₀) := fun k ↦ by
    rw [hE_pre k, hE_pre idx₀]
    exact (h_ident k idx₀).measure_mem_eq hA_meas
  have h_sub : E idx₀ ∩ E idx₁ ⊆
      {ω | ¬ Function.Injective fun k : Fin (n + m) ↦ S (Y ω k) (X ω k)} := by
    intro ω ⟨h0, h1⟩ hinj_ω
    have h0' : S 0 (X ω idx₀) = S 1 (X ω idx₀) := h0
    have h1' : S 0 (X ω idx₁) = S 1 (X ω idx₁) := h1
    have hs0 : S 0 (X ω idx₀) = 1 / 2 := by linarith [hS_sum (X ω idx₀), h0']
    have hs1 : S 1 (X ω idx₀) = 1 / 2 := by linarith [hS_sum (X ω idx₀), h0']
    have ht0 : S 0 (X ω idx₁) = 1 / 2 := by linarith [hS_sum (X ω idx₁), h1']
    have ht1 : S 1 (X ω idx₁) = 1 / 2 := by linarith [hS_sum (X ω idx₁), h1']
    have heq : S (Y ω idx₀) (X ω idx₀) = S (Y ω idx₁) (X ω idx₁) := by
      by_cases hya : Y ω idx₀ = 0 <;> by_cases hyb : Y ω idx₁ = 0
      · simp [hya, hyb, hs0, ht0]
      · simp [hya, fin2_eq_one_of_ne_zero hyb, hs0, ht1]
      · simp [fin2_eq_one_of_ne_zero hya, hyb, hs1, ht0]
      · simp [fin2_eq_one_of_ne_zero hya, fin2_eq_one_of_ne_zero hyb, hs1, ht1]
    exact h01 (hinj_ω heq)
  have h_inter0 : μ (E idx₀ ∩ E idx₁) = 0 :=
    measure_mono_null h_sub (ae_iff.mp ((hasNoScoreTies_iff S _ _ μ).mp hinj))
  have hind01 : IndepFun (fun ω ↦ (X ω idx₀, Y ω idx₀)) (fun ω ↦ (X ω idx₁, Y ω idx₁)) μ :=
    h_indep.indepFun h01
  have h_mul : μ (E idx₀ ∩ E idx₁) = μ (E idx₀) * μ (E idx₁) := by
    rw [hE_pre idx₀, hE_pre idx₁]
    exact hind01.measure_inter_preimage_eq_mul A A hA_meas hA_meas
  rw [hE_eq idx₁] at h_mul
  have h_sq0 : μ (E idx₀) * μ (E idx₀) = 0 := by rw [← h_mul, h_inter0]
  have h0 : μ (E idx₀) = 0 := mul_self_eq_zero.mp h_sq0
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  simpa [E] using (hE_eq k).trans h0

/-- Exact FCP decomposition for post-processed `InfoSP` in binary non-trivial classification
whenever `S 0 (X k) + S 1 (X k) = 1`, `S 0 (X k) ≠ S 1 (X k)`, and `0 ≤ α`. -/
theorem fcp_postProcess_infoSP_eq_sum_zhao {n m : ℕ} (hm : 0 < m) {𝒳 : Type*}
    (S : Fin 2 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → Fin 2)
    (hsum : ∀ x : 𝒳, S 0 x + S 1 x = 1)
    (hne : ∀ k : Fin (n + m), S 0 (X k) ≠ S 1 (X k))
    {α : ℝ} (hα : 0 ≤ α) :
    let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
    selectiveFCP
        (postProcessClassifFull S (fun i ↦ X (testIdx i))
          (infoSPProc ℐ (fullCalibP (fun _ ↦ S) X Y) α))
        (fun i ↦ Y (testIdx i)) =
      ∑ i : Fin m,
        @ite ℝ (IsNonMinScore S (X (testIdx i)) (Y (testIdx i))) (Classical.propDecidable _)
          (if zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) ≤
              α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)
            then (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ else 0)
          0 := by
  classical
  intro ℐ
  have heq_proc := postProcessClassif_infoSP_fullCalib_eq_zhaoPValue (fun _ ↦ S) X Y
    (fun k ↦ hsum (X k)) hne hα
  rw [heq_proc, selectiveFCP_def, postProcessClassifFull_sel, infoSPProc_sel]
  let pZ := zhaoCalibP (fun _ ↦ S) X Y
  let qZ : Fin m → ℝ := fun i ↦ adjustedPValue ℐ (pZ i)
  let sel : Finset (Fin m) := infoSPSelection ℐ pZ α
  have hsum_sel :
      ((#(@Finset.filter (Fin m) (fun i ↦ Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i)
          (Classical.decPred _) sel) : ℕ) : ℝ) / ((max 1 #sel : ℕ) : ℝ) =
      ∑ i : Fin m,
        if i ∈ sel ∧ Y (testIdx i) ∉
            (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i
          then ((max 1 #sel : ℕ) : ℝ)⁻¹ else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div,
      ← Finset.sum_subset (Finset.subset_univ sel)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi, div_eq_mul_inv]
    · intro i _ hi
      simp [hi]
  rw [show ((#(@Finset.filter (Fin m) (fun i ↦ Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i))
            (infoSPProc ℐ (zhaoCalibP (fun _ ↦ S) X Y) α)).pred i)
          (Classical.decPred _) (infoSPSelection ℐ (zhaoCalibP (fun _ ↦ S) X Y) α)) : ℕ) :
        ℝ) / ((max 1 #(infoSPSelection ℐ (zhaoCalibP (fun _ ↦ S) X Y) α) : ℕ) : ℝ) =
      ((#(@Finset.filter (Fin m) (fun i ↦ Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i)
          (Classical.decPred _) sel) : ℕ) : ℝ) / ((max 1 #sel : ℕ) : ℝ) from rfl, hsum_sel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let yMin := scoreArgMin S (X (testIdx i))
  let yMax := otherFin2 yMin
  have hpred_mem : i ∈ sel →
      (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i = {yMin} := by
    intro hi
    rw [postProcessClassifFull_pred, infoSPProc_pred]
    exact (postProcess_zhao_pred_of_mem (fun _ ↦ S) X Y hα hi).2
  by_cases hnonmin : IsNonMinScore S (X (testIdx i)) (Y (testIdx i))
  · have hY_eq_max : Y (testIdx i) = yMax := by
      rcases fin2_eq_or_eq_other yMin (Y (testIdx i)) with hmin | hmax
      · exfalso
        exact ((scoreArgMin_fin2_eq_iff S (hne (testIdx i)) (Y (testIdx i))).mp hmin.symm) hnonmin
      · exact hmax
    have hq_val : qZ i = pZ i (Y (testIdx i)) := by
      rw [show qZ i = adjustedPValue ℐ (pZ i) from rfl,
        adjustedPValue_zhaoCalibP_eq_max (fun _ ↦ S) X Y i, hY_eq_max]
    have hmaj : ∀ j : Fin m,
        (qZ j ≤ qZ i → zhaoMajorizedP S X Y i j ≤ qZ j) ∧
          (qZ i < qZ j → zhaoMajorizedP S X Y i j = qZ j) := by
      intro j
      have hqZ_j : qZ j = pZ j (otherFin2 (scoreArgMin S (X (testIdx j)))) :=
        adjustedPValue_zhaoCalibP_eq_max (fun _ ↦ S) X Y j
      have hSmax_j : S (otherFin2 (scoreArgMin S (X (testIdx j)))) (X (testIdx j)) =
          max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) :=
        otherFin2_scoreArgMin_eq_max S (hne (testIdx j))
      by_cases hji : j = i
      · subst hji
        refine ⟨fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
        rw [zhaoMajorizedP_self, hq_val]
        exact (zhaoPValue_pos _ _ _ _ _).le
      · have hq'_le : zhaoMajorizedP S X Y i j ≤ qZ j := by
          rw [hqZ_j, zhaoMajorizedP_of_ne _ _ _ hji]
          simp only [pZ, zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          norm_cast
          have hcard_le :
              #(@Finset.filter (Fin n) (fun l : Fin n ↦
                IsNonMinScore S (X (calIdx l)) (Y (calIdx l)) ∧
                  max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤ S (Y (calIdx l)) (X (calIdx l)))
                (Classical.decPred _) Finset.univ) ≤
              #(@Finset.filter (Fin n) (fun l : Fin n ↦
                IsNonMinScore S (X (calIdx l)) (Y (calIdx l)) ∧
                  S (otherFin2 (scoreArgMin S (X (testIdx j)))) (X (testIdx j)) ≤
                    S (Y (calIdx l)) (X (calIdx l)))
                (Classical.decPred _) Finset.univ) := by
            rw [Finset.card_filter, Finset.card_filter]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [hSmax_j]
          split_ifs <;> omega
        refine ⟨fun _ ↦ hq'_le, fun hlt ↦ ?_⟩
        have h_le : max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤
            S (Y (testIdx i)) (X (testIdx i)) := by
          by_contra hnot
          have hlt_score : S (Y (testIdx i)) (X (testIdx i)) ≤
              max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) := (not_le.mp hnot).le
          have hle_q : qZ j ≤ qZ i := by
            rw [hqZ_j, hq_val]
            simp only [pZ, zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            norm_cast
            refine Nat.add_le_add_left ?_ 1
            rw [Finset.card_filter, Finset.card_filter]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            split_ifs with ha hb
            · exact le_rfl
            · exfalso; apply hb
              refine ⟨ha.1, ?_⟩
              rw [hSmax_j] at ha
              exact hlt_score.trans ha.2
            · exact Nat.zero_le _
            · exact le_rfl
          exact (not_le.mpr hlt) hle_q
        rw [zhaoMajorizedP_of_ne _ _ _ hji, hqZ_j]
        have h_ite1 : (if max (S 0 (X (testIdx j))) (S 1 (X (testIdx j))) ≤
            S (Y (testIdx i)) (X (testIdx i)) then 1 else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd h_le h
        rw [h_ite1, add_comm _ 1]
        simp only [pZ, zhaoCalibP_def, zhaoPValue_def, Fintype.card_fin]
        congr 1
        norm_cast
        congr 1
        rw [Finset.card_filter, Finset.card_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hSmax_j]
    have hbh := bhCount_eq_and_le_iff_of_majorized i hmaj hα
    have hK_eq : bhCount α (zhaoMajorizedP S X Y i) = zhaoLeaveOneOutCount S X Y α i := rfl
    have hK_pos : 1 ≤ zhaoLeaveOneOutCount S X Y α i :=
      one_le_zhaoLeaveOneOutCount hm S X Y hα i
    have hthr_eq : bhThreshold (Fin m) α (bhCount α (zhaoMajorizedP S X Y i)) =
        α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ) := by
      rw [bhThreshold_def, Fintype.card_fin, hK_eq]
    by_cases hi : i ∈ sel
    · have hnot_mem : Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i := by
        rw [hpred_mem hi, Set.mem_singleton_iff, hY_eq_max]
        exact otherFin2_ne yMin
      have hi_bh : i ∈ bhRejectionSet α qZ := hi
      have hqi_le : pZ i (Y (testIdx i)) ≤ α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ) := by
        rw [← hq_val, ← hthr_eq]
        exact ((hbh.2.2.2).mp hi_bh)
      have hcard_sel : #sel = zhaoLeaveOneOutCount S X Y α i := by
        change #(bhRejectionSet α qZ) = _
        rw [card_bhRejectionSet hα qZ, ← hK_eq]
        exact hbh.2.1 ((hbh.2.2.2).mp hi_bh)
      have hlhs : (if i ∈ sel ∧ Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i
          then ((max 1 #sel : ℕ) : ℝ)⁻¹ else 0) =
          (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hnot_mem⟩ h, hcard_sel, max_eq_right hK_pos]
      have hrhs : (@ite ℝ (IsNonMinScore S (X (testIdx i)) (Y (testIdx i)))
          (Classical.propDecidable _)
          (if zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) ≤
              α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)
            then (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ else 0)
          0) = (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hnonmin h,
          ite_eq_left_iff.mpr fun h ↦ absurd hqi_le h]
      rw [hlhs, hrhs]
    · have hnot_le :
          ¬ pZ i (Y (testIdx i)) ≤ α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ) := by
        rw [← hq_val, ← hthr_eq]
        exact fun hle ↦ hi ((hbh.2.2.2).mpr hle)
      have hlhs : (if i ∈ sel ∧ Y (testIdx i) ∉
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i
          then ((max 1 #sel : ℕ) : ℝ)⁻¹ else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi
      have hrhs : (@ite ℝ (IsNonMinScore S (X (testIdx i)) (Y (testIdx i)))
          (Classical.propDecidable _)
          (if zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) ≤
              α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)
            then (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ else 0)
          0) = 0 := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hnonmin h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]
      rw [hlhs, hrhs]
  · have hlhs : (if i ∈ sel ∧ Y (testIdx i) ∉
        (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i
        then ((max 1 #sel : ℕ) : ℝ)⁻¹ else 0) = 0 := by
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso
      have hmem : Y (testIdx i) ∈
          (postProcessClassifFull S (fun i ↦ X (testIdx i)) (infoSPProc ℐ pZ α)).pred i := by
        rw [hpred_mem h.1, Set.mem_singleton_iff]
        exact ((scoreArgMin_fin2_eq_iff S (hne (testIdx i)) (Y (testIdx i))).mpr hnonmin).symm
      exact h.2 hmem
    have hrhs : (@ite ℝ (IsNonMinScore S (X (testIdx i)) (Y (testIdx i)))
        (Classical.propDecidable _)
        (if zhaoCalibP (fun _ ↦ S) X Y i (Y (testIdx i)) ≤
            α * (zhaoLeaveOneOutCount S X Y α i : ℝ) / (m : ℝ)
          then (zhaoLeaveOneOutCount S X Y α i : ℝ)⁻¹ else 0)
        0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnonmin
    rw [hlhs, hrhs]

end EquivalenceAndReduction

end Papers.arxiv_2403_12295
