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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2509_02166.CentralPlacement
public import Papers.arxiv_2509_02166.PhaseAlignment
public import Papers.arxiv_2509_02166.SlidingWindow
public import Papers.arxiv_2509_02166.SystemModel

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Two-Stage Pinching Antenna Placement Synthesis

This module synthesizes Sections II and III.A–C of Zhou, Xiao, Liu, Tegos, Diamantoulakis, and
Karagiannidis, "Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `zStart`, `phaseDerivApprox_pos_iff`, `phaseDerivApprox_nonpos_of_le`, `antennaCandidateSet`,
  `antennaCandidateSet_mem_iff`, `antennaCandidateSet_card`, `antennaCandidateSet_card_of_near`,
  `antennaCandidateSet_nonempty`, `antennaCandidateSet_subset_Ici`,
  `antennaCandidateSet_subset_Ici_of_near`, `antennaCandidateSet_subset_Iic`,
  `antennaCandidateSet_subset_Iic_of_near`: Proposition 1's `phaseDerivApprox`-based per-antenna
  feasible candidate sets $\mathcal{X}_m$ of cardinality $\tilde{Z}$ lying in the outward
  half-line of the reference boundary $x_{\pi(k)}^s$.
* `mergeWithCount`, `mergeSortWithCount`, `mergeSortWithCount_perm`,
  `mergeSortWithCount_pairwise`, `mergeSortWithCount_coordLe_perm`,
  `mergeSortWithCount_coordLe_pairwise`, `mergeSortWithCount_le`,
  `mergeSortWithCount_taggedCandidates_le`: binary merge-sort comparison-count bound
  $\mathcal{O}(M \tilde{Z} \log(M \tilde{Z}))$ under `coordLe`.
* `stepCandidateSets`, `twoStageStep`, `twoStageStep_def`, `twoStagePlacement`,
  `twoStagePlacement_preserves_prefix`, `twoStagePlacement_center`,
  `twoStagePlacement_step_minRange`, `twoStagePlacement_spacing`,
  `twoStagePlacement_spacing_of_near`, `twoStagePlacement_feasible`,
  `twoStagePlacement_feasible_of_near`, `twoStagePlacement_complexity`,
  `twoStagePlacement_total_complexity`: end-to-end two-stage placement procedure wired directly to
  `mergeSortWithCount coordLe` and `slidingWindowSelectList`, together with global optimality for
  Problem (P2), half-wavelength array spacing, full waveguide feasibility, and overall
  $\mathcal{O}(N M \tilde{Z} \log(M \tilde{Z}))$ work bound across $N - 1$ placements.
* `twoStageStep_singleAntenna_eq`, `twoStageStep_singleAntenna_minimal`,
  `twoStageStep_singleAntenna_eq_singleAntennaStepPosition`,
  `cumulativeApproxChannel_twoStagePlacement_eq`,
  `twoStagePlacement_step_incrementalGain_sub_max_le`,
  `twoStagePlacement_step_incrementalGain_sub_max_le_of_near`,
  `twoStagePlacement_channelNormSq_sub_totalIncrementalGain_le`: Remark 1 single-antenna
  equivalence and incremental-gain / `channelNormSq` approximation bridges.

## Source correspondence

* Per-antenna candidate sets $\mathcal{X}_m$ and integer index selection: Section III.B–C,
  Proposition 1, Eq. (17) (`zStart`, `phaseDerivApprox_pos_iff`, `antennaCandidateSet`,
  `antennaCandidateSet_card`, `antennaCandidateSet_subset_Ici`, `antennaCandidateSet_subset_Iic`).
* Remark 1 single-antenna specialization ($M = 1, \tilde{Z} = 1$): Section III.B
  (`twoStageStep_singleAntenna_eq`, `twoStageStep_singleAntenna_minimal`,
  `twoStageStep_singleAntenna_eq_singleAntennaStepPosition`).
* End-to-end two-stage algorithm, gain bounds, and complexity: Section III.B–C (`twoStageStep`,
  `twoStagePlacement`, `twoStagePlacement_step_minRange`, `twoStagePlacement_spacing`,
  `twoStagePlacement_feasible`, `twoStagePlacement_complexity`,
  `twoStagePlacement_total_complexity`, `twoStagePlacement_step_incrementalGain_sub_max_le`,
  `twoStagePlacement_channelNormSq_sub_totalIncrementalGain_le`).
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators

/-! ### Per-Antenna Feasible Candidate Sets -/

/-- Starting integer phase-alignment index on the outward right (`isRight = true`) or left
(`isRight = false`) side of the reference boundary `xRef`. -/
noncomputable def zStart (Θ θs : ℝ) (isRight : Bool) : ℤ :=
  if isRight then ⌊(θs - Θ) / (2 * Real.pi)⌋ + 1 else ⌈(θs - Θ) / (2 * Real.pi)⌉ - 1

/-- Definitional unfolding of `zStart`. -/
theorem zStart_def (Θ θs : ℝ) (isRight : Bool) :
    zStart Θ θs isRight =
      if isRight then ⌊(θs - Θ) / (2 * Real.pi)⌋ + 1 else ⌈(θs - Θ) / (2 * Real.pi)⌉ - 1 := rfl

/-- Exact positivity characterization for `phaseDerivApprox` under positive physical parameters:
`0 < phaseDerivApprox c fc neff d xRef xTildeM` if and only if `xTildeM - xRef < neff * d`. -/
theorem phaseDerivApprox_pos_iff {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (hneff : 0 < neff) (xRef xTildeM : ℝ) :
    0 < phaseDerivApprox c fc neff d xRef xTildeM ↔ xTildeM - xRef < neff * d := by
  rw [phaseDerivApprox_def]
  have hlam : 0 < freeSpaceWavelength c fc := freeSpaceWavelength_pos hc hfc
  have hlamg : 0 < guidedWavelength c fc neff := guidedWavelength_pos hc hfc hneff
  have hk0 : 0 < 2 * Real.pi / freeSpaceWavelength c fc := by positivity
  have hguided : 2 * Real.pi / guidedWavelength c fc neff =
      (2 * Real.pi / freeSpaceWavelength c fc) * neff := by
    rw [div_eq_iff hlamg.ne', guidedWavelength_def]
    have hlam_ne : freeSpaceWavelength c fc ≠ 0 := hlam.ne'
    field_simp
  have hfactor : (2 * Real.pi / freeSpaceWavelength c fc) * ((xRef - xTildeM) / d) +
      2 * Real.pi / guidedWavelength c fc neff =
      (2 * Real.pi / freeSpaceWavelength c fc) * (((xRef - xTildeM) + neff * d) / d) := by
    rw [hguided]
    have hd_ne : d ≠ 0 := hd.ne'
    field_simp
  rw [hfactor, mul_pos_iff_of_pos_left hk0, div_pos_iff_of_pos_right hd]
  constructor <;> intro h <;> linarith

/-- Nonpositivity of `phaseDerivApprox` whenever `neff * d ≤ xTildeM - xRef`. -/
theorem phaseDerivApprox_nonpos_of_le {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hd : 0 < d) (hneff : 0 < neff) {xRef xTildeM : ℝ} (hle : neff * d ≤ xTildeM - xRef) :
    phaseDerivApprox c fc neff d xRef xTildeM ≤ 0 :=
  not_lt.mp fun hpos ↦
    not_le_of_gt ((phaseDerivApprox_pos_iff hc hfc hd hneff xRef xTildeM).mp hpos) hle

/-- Per-antenna feasible candidate pinching-antenna positions `X m` of size `Ztilde` generated
from Proposition 1's linearized phase-alignment equation using `phaseDerivApprox` on the outward
side of `xRef`. -/
noncomputable def antennaCandidateSet (c fc neff d xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ)
    (Ztilde : ℕ) (isRight : Bool) : Finset ℝ :=
  let Θ : ℝ := Classical.choose (exists_polar_neg_I hPrev)
  let θs : ℝ := channelPhaseDelay c fc neff d xf xRef xTildeM
  let θ' : ℝ := phaseDerivApprox c fc neff d xRef xTildeM
  Finset.univ.image fun j : Fin Ztilde ↦
    candidatePosition Θ θs θ' xRef
      (if isRight then zStart Θ θs true + (j.1 : ℤ) else zStart Θ θs false - (j.1 : ℤ))

/-- Definitional unfolding of `antennaCandidateSet`. -/
theorem antennaCandidateSet_def (c fc neff d xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ)
    (Ztilde : ℕ) (isRight : Bool) :
    antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde isRight =
      let Θ : ℝ := Classical.choose (exists_polar_neg_I hPrev)
      let θs : ℝ := channelPhaseDelay c fc neff d xf xRef xTildeM
      let θ' : ℝ := phaseDerivApprox c fc neff d xRef xTildeM
      Finset.univ.image fun j : Fin Ztilde ↦
        candidatePosition Θ θs θ' xRef
          (if isRight then zStart Θ θs true + (j.1 : ℤ) else zStart Θ θs false - (j.1 : ℤ)) :=
  rfl

private lemma candidatePosition_injective_int {Θ θs θ' xRef : ℝ} (hθ' : θ' ≠ 0) :
    Function.Injective (candidatePosition Θ θs θ' xRef) := by
  intro z₁ z₂ hEq
  have h1 := candidatePosition_solves_linearized Θ θs θ' xRef hθ' z₁
  have h2 := candidatePosition_solves_linearized Θ θs θ' xRef hθ' z₂
  rw [hEq, h2] at h1
  exact Int.cast_injective
    (mul_right_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) (by linarith))

/-- Membership characterization for `antennaCandidateSet` in terms of arithmetic shifts from
`zStart`. -/
theorem antennaCandidateSet_mem_iff {c fc neff d xf xRef : ℝ} {hPrev : ℂ} {xTildeM : ℝ}
    {Ztilde : ℕ} {isRight : Bool} {y : ℝ} :
    y ∈ antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde isRight ↔
      ∃ j : Fin Ztilde, y =
        candidatePosition (Classical.choose (exists_polar_neg_I hPrev))
          (channelPhaseDelay c fc neff d xf xRef xTildeM)
          (phaseDerivApprox c fc neff d xRef xTildeM) xRef
          (zStart (Classical.choose (exists_polar_neg_I hPrev))
            (channelPhaseDelay c fc neff d xf xRef xTildeM) isRight) +
        (if isRight = true then (1 : ℝ) else -1) * (j.1 : ℝ) *
          (2 * Real.pi / phaseDerivApprox c fc neff d xRef xTildeM) := by
  rw [antennaCandidateSet_def]
  simp only [candidatePosition_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; refine ⟨j, ?_⟩
    cases isRight <;> simp <;> ring
  · rintro ⟨j, rfl⟩; refine ⟨j, ?_⟩
    cases isRight <;> simp <;> ring

/-- When `phaseDerivApprox c fc neff d xRef xTildeM ≠ 0`, `antennaCandidateSet` contains `Ztilde`
distinct candidate positions. -/
theorem antennaCandidateSet_card {c fc neff d : ℝ} (xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ)
    (Ztilde : ℕ) (isRight : Bool) (hθ' : phaseDerivApprox c fc neff d xRef xTildeM ≠ 0) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde isRight).card = Ztilde := by
  rw [antennaCandidateSet_def]
  rw [Finset.card_image_of_injective _ fun j₁ j₂ hEq ↦ ?_, Finset.card_fin]
  have hz := candidatePosition_injective_int hθ' hEq
  cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> exact Fin.ext (by omega)

/-- Under the small-lateral-offset condition `|xRef - xTildeM| < d` (with `1 ≤ neff` and
`0 < c, fc, d`), `antennaCandidateSet` contains `Ztilde` distinct candidate positions. -/
theorem antennaCandidateSet_card_of_near {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hd : 0 < d) (hneff : 1 ≤ neff) (xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ) (Ztilde : ℕ)
    (isRight : Bool) (hNear : |xRef - xTildeM| < d) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde isRight).card = Ztilde :=
  antennaCandidateSet_card xf xRef hPrev xTildeM Ztilde isRight
    (phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff hNear).ne'

/-- Whenever `0 < Ztilde`, `antennaCandidateSet` is nonempty. -/
theorem antennaCandidateSet_nonempty (c fc neff d xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ)
    {Ztilde : ℕ} (hZ : 0 < Ztilde) (isRight : Bool) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde isRight).Nonempty :=
  Finset.Nonempty.image ⟨⟨0, hZ⟩, Finset.mem_univ _⟩ _

/-- On the right branch (`isRight = true`), when `0 < phaseDerivApprox c fc neff d xRef xTildeM`,
every candidate position in `antennaCandidateSet` lies in `Set.Ici xRef`. -/
theorem antennaCandidateSet_subset_Ici {c fc neff d : ℝ} (xf xRef : ℝ) (hPrev : ℂ)
    (xTildeM : ℝ) (Ztilde : ℕ) (hθ' : 0 < phaseDerivApprox c fc neff d xRef xTildeM) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde true : Set ℝ) ⊆
      Set.Ici xRef := by
  intro y hy
  rw [Finset.mem_coe, antennaCandidateSet_def] at hy
  simp only [↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨j, rfl⟩
  set Θ := Classical.choose (exists_polar_neg_I hPrev)
  set θs := channelPhaseDelay c fc neff d xf xRef xTildeM
  refine Set.mem_Ici.mpr (le_of_lt ((candidatePosition_gt_ref_iff _ _ _ _ hθ' _).mpr ?_))
  have hfl := Int.lt_floor_add_one ((θs - Θ) / (2 * Real.pi))
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
    (by dsimp only [zStart]; simp; linarith :
      (θs - Θ) / (2 * Real.pi) < ((zStart Θ θs true + (j.1 : ℤ) : ℤ) : ℝ))]

/-- Right-branch containment in `Set.Ici xRef` under the small-lateral-offset condition
`|xRef - xTildeM| < d`. -/
theorem antennaCandidateSet_subset_Ici_of_near {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hd : 0 < d) (hneff : 1 ≤ neff) (xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ) (Ztilde : ℕ)
    (hNear : |xRef - xTildeM| < d) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde true : Set ℝ) ⊆
      Set.Ici xRef :=
  antennaCandidateSet_subset_Ici xf xRef hPrev xTildeM Ztilde
    (phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff hNear)

/-- On the left branch (`isRight = false`), when `0 < phaseDerivApprox c fc neff d xRef xTildeM`,
every candidate position in `antennaCandidateSet` lies in `Set.Iic xRef`. -/
theorem antennaCandidateSet_subset_Iic {c fc neff d : ℝ} (xf xRef : ℝ) (hPrev : ℂ)
    (xTildeM : ℝ) (Ztilde : ℕ) (hθ' : 0 < phaseDerivApprox c fc neff d xRef xTildeM) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde false : Set ℝ) ⊆
      Set.Iic xRef := by
  intro y hy
  rw [Finset.mem_coe, antennaCandidateSet_def] at hy
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨j, rfl⟩
  set Θ := Classical.choose (exists_polar_neg_I hPrev)
  set θs := channelPhaseDelay c fc neff d xf xRef xTildeM
  refine Set.mem_Iic.mpr (le_of_lt ((candidatePosition_lt_ref_iff _ _ _ _ hθ' _).mpr ?_))
  have hcl := Int.ceil_lt_add_one ((θs - Θ) / (2 * Real.pi))
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
    (by dsimp only [zStart]; simp; linarith :
      ((zStart Θ θs false - (j.1 : ℤ) : ℤ) : ℝ) < (θs - Θ) / (2 * Real.pi))]

/-- Left-branch containment in `Set.Iic xRef` under the small-lateral-offset condition
`|xRef - xTildeM| < d`. -/
theorem antennaCandidateSet_subset_Iic_of_near {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hd : 0 < d) (hneff : 1 ≤ neff) (xf xRef : ℝ) (hPrev : ℂ) (xTildeM : ℝ) (Ztilde : ℕ)
    (hNear : |xRef - xTildeM| < d) :
    (antennaCandidateSet c fc neff d xf xRef hPrev xTildeM Ztilde false : Set ℝ) ⊆
      Set.Iic xRef :=
  antennaCandidateSet_subset_Iic xf xRef hPrev xTildeM Ztilde
    (phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff hNear)

/-! ### Binary Merge Sort with Comparison Counting -/

/-- Merges two lists according to `r` while accumulating the number of element comparisons. -/
def mergeWithCount {α : Type*} (r : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if r x y then
      let res := mergeWithCount r xs (y :: ys)
      (x :: res.1, res.2 + 1)
    else
      let res := mergeWithCount r (x :: xs) ys
      (y :: res.1, res.2 + 1)

private lemma mergeWithCount_perm {α : Type*} (r : α → α → Bool) (xs ys : List α) :
    (mergeWithCount r xs ys).1.Perm (xs ++ ys) := by
  fun_induction mergeWithCount r xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h res ih => exact ih.cons x
  | case4 x xs y ys h res ih =>
    simpa only [List.cons_append] using (ih.cons y).trans List.perm_middle.symm

private lemma mergeWithCount_count_le {α : Type*} (r : α → α → Bool) (xs ys : List α) :
    (mergeWithCount r xs ys).2 ≤ xs.length + ys.length := by
  fun_induction mergeWithCount r xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h res ih => dsimp only [res]; simp only [List.length_cons] at ih ⊢; omega
  | case4 x xs y ys h res ih => dsimp only [res]; simp only [List.length_cons] at ih ⊢; omega

private lemma mergeWithCount_pairwise {α : Type*} {r : α → α → Bool}
    (hr_trans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (hr_total : ∀ a b, r a b = true ∨ r b a = true)
    {xs ys : List α}
    (hxs : xs.Pairwise (fun a b ↦ r a b = true))
    (hys : ys.Pairwise (fun a b ↦ r a b = true)) :
    (mergeWithCount r xs ys).1.Pairwise (fun a b ↦ r a b = true) := by
  fun_induction mergeWithCount r xs ys with
  | case1 ys => exact hys
  | case2 x xs => exact hxs
  | case3 x xs y ys h res ih =>
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz ↦ ?_, ih hxs.2 hys⟩
    have hz' : z ∈ xs ++ y :: ys := (mergeWithCount_perm r xs (y :: ys)).mem_iff.mp hz
    rcases List.mem_append.mp hz' with hzx | hzy
    · exact hxs.1 z hzx
    · rcases List.mem_cons.mp hzy with rfl | hzy'
      · exact h
      · exact hr_trans x y z h ((List.pairwise_cons.mp hys).1 z hzy')
  | case4 x xs y ys h res ih =>
    rw [List.pairwise_cons] at hys ⊢
    have hyx : r y x = true := (hr_total x y).resolve_left (by simp [h])
    refine ⟨fun z hz ↦ ?_, ih hxs hys.2⟩
    have hz' : z ∈ x :: xs ++ ys := (mergeWithCount_perm r (x :: xs) ys).mem_iff.mp hz
    rcases List.mem_append.mp hz' with hzx | hzy
    · rcases List.mem_cons.mp hzx with rfl | hzx'
      · exact hyx
      · exact hr_trans y x z hyx ((List.pairwise_cons.mp hxs).1 z hzx')
    · exact hys.1 z hzy

/-- Top-down binary merge sort returning `(sortedList, comparisonCount)`. -/
def mergeSortWithCount {α : Type*} (r : α → α → Bool) (l : List α) : List α × ℕ :=
  if _h : l.length < 2 then
    (l, 0)
  else
    let mid := l.length / 2
    let left := mergeSortWithCount r (l.take mid)
    let right := mergeSortWithCount r (l.drop mid)
    let merged := mergeWithCount r left.1 right.1
    (merged.1, left.2 + right.2 + merged.2)
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Output list of `mergeSortWithCount` is a permutation of the input list. -/
theorem mergeSortWithCount_perm {α : Type*} (r : α → α → Bool) (l : List α) :
    (mergeSortWithCount r l).1.Perm l := by
  fun_induction mergeSortWithCount r l with
  | case1 l h => exact List.Perm.refl l
  | case2 l h mid left right merged ihL ihR =>
    have htake : l.take mid ++ l.drop mid = l := List.take_append_drop mid l
    exact (mergeWithCount_perm r left.1 right.1).trans
      ((ihL.append ihR).trans (by rw [htake]))

/-- Output list of `mergeSortWithCount` is sorted under any transitive total comparator `r`. -/
theorem mergeSortWithCount_pairwise {α : Type*} {r : α → α → Bool}
    (hr_trans : ∀ a b c, r a b = true → r b c = true → r a c = true)
    (hr_total : ∀ a b, r a b = true ∨ r b a = true) (l : List α) :
    (mergeSortWithCount r l).1.Pairwise (fun a b ↦ r a b = true) := by
  fun_induction mergeSortWithCount r l with
  | case1 l h =>
    rcases l with _ | ⟨x, xs⟩
    · simp
    · rcases xs with _ | ⟨y, ys⟩
      · simp
      · simp at h
  | case2 l h mid left right merged ihL ihR =>
    exact mergeWithCount_pairwise hr_trans hr_total ihL ihR

/-- Output list of `mergeSortWithCount coordLe (taggedCandidates X)` is a permutation of
`taggedCandidates X`. -/
theorem mergeSortWithCount_coordLe_perm {M : ℕ} (X : Fin M → Finset ℝ) :
    (mergeSortWithCount coordLe (taggedCandidates X)).1.Perm (taggedCandidates X) :=
  mergeSortWithCount_perm coordLe (taggedCandidates X)

/-- Output list of `mergeSortWithCount coordLe (taggedCandidates X)` is pairwise non-decreasing
in the spatial coordinate. -/
theorem mergeSortWithCount_coordLe_pairwise {M : ℕ} (X : Fin M → Finset ℝ) :
    (mergeSortWithCount coordLe (taggedCandidates X)).1.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
  (mergeSortWithCount_pairwise coordLe_trans
    (fun a b ↦ by simpa using coordLe_total a b) (taggedCandidates X)).imp
    fun h ↦ coordLe_eq_true.mp h

private lemma mergeSortWithCount_count_le_pow {α : Type*} (r : α → α → Bool) :
    ∀ (k : ℕ) (l : List α), l.length ≤ 2 ^ k → (mergeSortWithCount r l).2 ≤ k * l.length
  | 0, l, hl => by
    rw [mergeSortWithCount]
    have hlt : l.length < 2 := by simpa using Nat.lt_succ_of_le hl
    simp [hlt]
  | k + 1, l, hl => by
    rw [mergeSortWithCount]
    by_cases hlt : l.length < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      set mid := l.length / 2
      have hpow : l.length ≤ 2 * 2 ^ k := by simpa [Nat.pow_succ, Nat.mul_comm] using hl
      have hL_len : (l.take mid).length ≤ 2 ^ k := by simp only [List.length_take]; omega
      have hR_len : (l.drop mid).length ≤ 2 ^ k := by simp only [List.length_drop]; omega
      have hL := mergeSortWithCount_count_le_pow r k (l.take mid) hL_len
      have hR := mergeSortWithCount_count_le_pow r k (l.drop mid) hR_len
      have hM_cnt := mergeWithCount_count_le r
        (mergeSortWithCount r (l.take mid)).1 (mergeSortWithCount r (l.drop mid)).1
      rw [(mergeSortWithCount_perm r (l.take mid)).length_eq,
        (mergeSortWithCount_perm r (l.drop mid)).length_eq] at hM_cnt
      have hsum_len : (l.take mid).length + (l.drop mid).length = l.length := by
        simp only [List.length_take, List.length_drop]; omega
      calc (mergeSortWithCount r (l.take mid)).2 + (mergeSortWithCount r (l.drop mid)).2 +
            (mergeWithCount r (mergeSortWithCount r (l.take mid)).1
              (mergeSortWithCount r (l.drop mid)).1).2
        _ ≤ k * (l.take mid).length + k * (l.drop mid).length +
              ((l.take mid).length + (l.drop mid).length) := by omega
        _ = (k + 1) * l.length := by
            rw [← Nat.mul_add, hsum_len, Nat.add_mul, Nat.one_mul]

/-- Binary merge sort performs at most `l.length * Nat.clog 2 l.length` comparisons. -/
theorem mergeSortWithCount_le {α : Type*} (r : α → α → Bool) (l : List α) :
    (mergeSortWithCount r l).2 ≤ l.length * Nat.clog 2 l.length := by
  have hle := mergeSortWithCount_count_le_pow r (Nat.clog 2 l.length) l
    (Nat.le_pow_clog (by decide : 1 < 2) l.length)
  simpa [Nat.mul_comm] using hle

/-- Per-PA sorting comparison bound: sorting `taggedCandidates X` when each candidate set has
cardinality at most `Ztilde` takes at most `M * Ztilde * Nat.clog 2 (M * Ztilde)` comparisons. -/
theorem mergeSortWithCount_taggedCandidates_le {M Ztilde : ℕ} (r : ℝ × Fin M → ℝ × Fin M → Bool)
    (X : Fin M → Finset ℝ) (hZ : ∀ m : Fin M, (X m).card ≤ Ztilde) :
    (mergeSortWithCount r (taggedCandidates X)).2 ≤ M * Ztilde * Nat.clog 2 (M * Ztilde) := by
  have hlen : (taggedCandidates X).length ≤ M * Ztilde := by
    have hrec : ∀ (l : List (Fin M)),
        (l.flatMap fun m ↦ (X m).toList.map fun v ↦ (v, m)).length ≤ l.length * Ztilde := by
      intro l
      induction l with
      | nil => simp
      | cons m ms ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, Finset.length_toList,
          List.length_cons]
        have hm := hZ m
        nlinarith
    rw [taggedCandidates_def]
    simpa [List.length_finRange] using hrec (List.finRange M)
  have hclog : Nat.clog 2 (taggedCandidates X).length ≤ Nat.clog 2 (M * Ztilde) :=
    Nat.clog_mono_right 2 hlen
  exact (mergeSortWithCount_le r (taggedCandidates X)).trans
    (Nat.mul_le_mul hlen hclog)

/-! ### End-to-End Two-Stage Pinching Antenna Placement -/

/-- Every deployment step `k` with `0 < k.1` places an antenna distinct from `centerIndex N`. -/
lemma placementOrder_ne_centerIndex {N : ℕ} {k : Fin N} (hk : 0 < k.1) :
    (placementOrder N k).1 ≠ centerIndex N := by
  intro heq
  have hN : 0 < N := Nat.zero_lt_of_lt k.2
  have : k.1 = 0 := congr_arg Fin.val ((placementOrderPerm N).injective
    (Fin.ext (heq.trans (placementOrder_zero N hN).symm)))
  omega

/-- Already-placed inward neighbor index of `n : Fin N` when `n.1 ≠ centerIndex N`. -/
def inwardNeighborIndex {N : ℕ} (n : Fin N) (hn : n.1 ≠ centerIndex N) : Fin N :=
  if hgt : centerIndex N < n.1 then ⟨n.1 - 1, by omega⟩
  else ⟨n.1 + 1, succ_lt_of_lt_centerIndex (by omega)⟩

/-- Value of `inwardNeighborIndex` to the right of `centerIndex N`. -/
theorem inwardNeighborIndex_of_gt {N : ℕ} (n : Fin N) (hn : n.1 ≠ centerIndex N)
    (hgt : centerIndex N < n.1) : inwardNeighborIndex n hn = ⟨n.1 - 1, by omega⟩ :=
  dite_eq_left hgt

/-- Value of `inwardNeighborIndex` to the left of `centerIndex N`. -/
theorem inwardNeighborIndex_of_lt {N : ℕ} (n : Fin N) (hn : n.1 ≠ centerIndex N)
    (hlt : n.1 < centerIndex N) :
    inwardNeighborIndex n hn = ⟨n.1 + 1, succ_lt_of_lt_centerIndex hlt⟩ := by
  unfold inwardNeighborIndex; exact dite_eq_right (not_lt.mpr hlt.le)

private lemma exists_prev_inwardNeighbor {N : ℕ} (k : Fin N) (hk : 0 < k.1) :
    ∃ j : Fin N, j.1 < k.1 ∧
      placementOrder N j =
        inwardNeighborIndex (placementOrder N k) (placementOrder_ne_centerIndex hk) := by
  have hn := placementOrder_ne_centerIndex hk
  obtain ⟨hgt_imp, hlt_imp⟩ := placementOrder_prev_placed k hk
  rcases lt_trichotomy (centerIndex N) (placementOrder N k).1 with hgt | heq | hlt
  · obtain ⟨j, hjlt, hjEq⟩ := hgt_imp hgt
    exact ⟨j, hjlt, by rw [inwardNeighborIndex_of_gt _ hn hgt]; ext; dsimp only; omega⟩
  · exact absurd heq.symm hn
  · obtain ⟨j, hjlt, hjEq⟩ := hlt_imp hlt
    exact ⟨j, hjlt, by rw [inwardNeighborIndex_of_lt _ hn hlt]; ext; exact hjEq⟩

/-- Per-step family of candidate position sets `X m` (`m : Fin M`) generated at deployment step
`k : Fin N` (`0 < k.1`). -/
noncomputable def stepCandidateSets {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (x : Fin N → ℝ) (m : Fin M) : Finset ℝ :=
  let n : Fin N := placementOrder N k
  have hn : n.1 ≠ centerIndex N := placementOrder_ne_centerIndex hk
  let xRef : ℝ := refBoundary (freeSpaceWavelength c fc) N (x (inwardNeighborIndex n hn)) n
  antennaCandidateSet c fc neff d xf xRef
    (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde m) k.1)
    (xTilde m) Ztilde (decide (centerIndex N < n.1))

/-- Definitional unfolding of `stepCandidateSets`. -/
theorem stepCandidateSets_def {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (x : Fin N → ℝ) (m : Fin M) :
    stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk x m =
      let n : Fin N := placementOrder N k
      have hn : n.1 ≠ centerIndex N := placementOrder_ne_centerIndex hk
      let xRef : ℝ := refBoundary (freeSpaceWavelength c fc) N (x (inwardNeighborIndex n hn)) n
      antennaCandidateSet c fc neff d xf xRef
        (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde m) k.1)
        (xTilde m) Ztilde (decide (centerIndex N < n.1)) := rfl

/-- Single sequential placement step updating `x : Fin N → ℝ` at `n = placementOrder N k`
(`0 < k.1`) with the midpoint of the minimum-range sliding-window selection run on
`(mergeSortWithCount coordLe (taggedCandidates X)).1`. -/
noncomputable def twoStageStep {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  let n : Fin N := placementOrder N k
  have hn : n.1 ≠ centerIndex N := placementOrder_ne_centerIndex hk
  let xRef : ℝ := refBoundary (freeSpaceWavelength c fc) N (x (inwardNeighborIndex n hn)) n
  let X : Fin M → Finset ℝ :=
    stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk x
  let arr : List (ℝ × Fin M) := (mergeSortWithCount coordLe (taggedCandidates X)).1
  let S : Finset ℝ := slidingWindowSelectList arr
  Function.update x n (if hS : S.Nonempty then midpointOfFinset S hS else xRef)

/-- Definitional unfolding of `twoStageStep`. -/
theorem twoStageStep_def {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (x : Fin N → ℝ) :
    twoStageStep Ztilde c fc neff d xf xCenter xTilde k hk x =
      let n : Fin N := placementOrder N k
      have hn : n.1 ≠ centerIndex N := placementOrder_ne_centerIndex hk
      let xRef : ℝ := refBoundary (freeSpaceWavelength c fc) N (x (inwardNeighborIndex n hn)) n
      let X : Fin M → Finset ℝ :=
        stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk x
      let arr : List (ℝ × Fin M) := (mergeSortWithCount coordLe (taggedCandidates X)).1
      let S : Finset ℝ := slidingWindowSelectList arr
      Function.update x n (if hS : S.Nonempty then midpointOfFinset S hS else xRef) := rfl

/-- End-to-end two-stage pinching antenna placement procedure: places all antennas initially at
`xCenter` (`k = 0`) and applies `twoStageStep` sequentially for `k = 1, ..., N - 1`. -/
noncomputable def twoStagePlacement (N : ℕ) {M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun _ ↦ xCenter
  | k + 1 =>
    if hk : k + 1 < N then
      twoStageStep Ztilde c fc neff d xf xCenter xTilde ⟨k + 1, hk⟩ (Nat.succ_pos k)
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde k)
    else
      twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde k

/-- Base step of `twoStagePlacement` at `k = 0`. -/
@[simp]
theorem twoStagePlacement_zero (N : ℕ) {M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) :
    twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde 0 = fun _ ↦ xCenter := rfl

/-- Step recurrence of `twoStagePlacement` for `k + 1 < N`. -/
theorem twoStagePlacement_succ_of_lt (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) (k : ℕ) (hk : k + 1 < N) :
    twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k + 1) =
      twoStageStep Ztilde c fc neff d xf xCenter xTilde ⟨k + 1, hk⟩ (Nat.succ_pos k)
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde k) := by
  dsimp only [twoStagePlacement]; exact dite_eq_left hk

/-- Value assigned by `twoStageStep` at the active index `placementOrder N k`. -/
theorem twoStageStep_apply_self {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1) (x : Fin N → ℝ)
    (hS : (slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
      (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk x))).1).Nonempty) :
    twoStageStep Ztilde c fc neff d xf xCenter xTilde k hk x (placementOrder N k) =
      midpointOfFinset (slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
        (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk x))).1) hS := by
  rw [twoStageStep_def]; dsimp only; rw [Function.update_self, dite_eq_left hS]

/-- Coordinates distinct from `placementOrder N k` are unchanged by `twoStageStep`. -/
theorem twoStageStep_apply_of_ne {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1) (x : Fin N → ℝ)
    {i : Fin N} (hi : i ≠ placementOrder N k) :
    twoStageStep Ztilde c fc neff d xf xCenter xTilde k hk x i = x i :=
  Function.update_of_ne hi _ x

/-- Prefix preservation: once pinching antenna `placementOrder N ⟨j, _⟩` is placed at step `j`,
subsequent steps `k ≥ j` leave its coordinate unchanged. -/
theorem twoStagePlacement_preserves_prefix (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) {j k : ℕ} (hjk : j ≤ k) (hk : k < N) :
    twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde k
        (placementOrder N ⟨j, lt_of_le_of_lt hjk hk⟩) =
      twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j
        (placementOrder N ⟨j, lt_of_le_of_lt hjk hk⟩) := by
  induction k with
  | zero => rcases Nat.le_zero.mp hjk with rfl; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hjlt
    · rfl
    · rw [twoStagePlacement_succ_of_lt N Ztilde c fc neff d xf xCenter xTilde k hk]
      have hne : placementOrder N ⟨j, lt_of_le_of_lt hjk hk⟩ ≠ placementOrder N ⟨k + 1, hk⟩ :=
        fun hEq ↦ by
          have : j = k + 1 := congr_arg Fin.val ((placementOrderPerm N).injective hEq)
          omega
      rw [twoStageStep_apply_of_ne _ _ _ _ _ _ _ _ _ _ _ hne]
      exact ih (Nat.lt_succ_iff.mp hjlt) (Nat.lt_of_succ_lt hk)

/-- The initial central pinching antenna at `centerIndex N` remains fixed at `xCenter` across
all steps of `twoStagePlacement`. -/
theorem twoStagePlacement_center (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) (hN : 0 < N) (k : ℕ) :
    twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde k
        ⟨centerIndex N, centerIndex_lt hN⟩ = xCenter := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [twoStagePlacement]; split_ifs with hk
    · have hne : (⟨centerIndex N, centerIndex_lt hN⟩ : Fin N) ≠ placementOrder N ⟨k + 1, hk⟩ :=
        fun hEq ↦ placementOrder_ne_centerIndex (k := ⟨k + 1, hk⟩) (Nat.succ_pos k)
          (congr_arg Fin.val hEq.symm)
      rw [twoStageStep_apply_of_ne _ _ _ _ _ _ _ _ _ _ _ hne, ih]
    · exact ih

/-- At every sequential step `k : Fin N` (`0 < k.1`) with `0 < M` and `0 < Ztilde`,
`slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates X)).1` solves the
minimum-range subset selection problem to global optimality. -/
theorem twoStagePlacement_step_minRange (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) (hM : 0 < M) (hZ : 0 < Ztilde)
    (k : Fin N) (hk : 0 < k.1) :
    let X := stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk
      (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1))
    IsMinRangeSelection X
      (slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates X)).1) :=
  isMinRangeSelection_slidingWindowSelectList hM
    (fun _ ↦ antennaCandidateSet_nonempty _ _ _ _ _ _ _ _ hZ _)
    (mergeSortWithCount_coordLe_perm _) (mergeSortWithCount_coordLe_pairwise _)

private lemma twoStagePlacement_prev_eq_final (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1) :
    twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
        (inwardNeighborIndex (placementOrder N k) (placementOrder_ne_centerIndex hk)) =
      twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
        (inwardNeighborIndex (placementOrder N k) (placementOrder_ne_centerIndex hk)) := by
  obtain ⟨j, hjlt, hjEq⟩ := exists_prev_inwardNeighbor k hk; rw [← hjEq]
  exact (twoStagePlacement_preserves_prefix N Ztilde c fc neff d xf xCenter xTilde
    (by omega : j.1 ≤ k.1 - 1) (by omega)).trans
    (twoStagePlacement_preserves_prefix N Ztilde c fc neff d xf xCenter xTilde
      (by omega : j.1 ≤ N - 1) (by omega)).symm

/-- End-to-end half-wavelength spacing preservation: when `0 < M`, `0 < Ztilde`, and
`phaseDerivApprox` is strictly positive at each step's reference boundary, the completed placement
satisfies `x_{i+1} - x_i ≥ λ / 2` across all adjacent pinching antennas. -/
theorem twoStagePlacement_spacing (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hM : 0 < M) (hZ : 0 < Ztilde) (xf xCenter : ℝ) (xTilde : Fin M → ℝ)
    (hθ' : ∀ (k : Fin N) (hk : 0 < k.1) (m : Fin M),
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      0 < phaseDerivApprox c fc neff d xRef (xTilde m)) :
    let x := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
    ∀ (i : ℕ) (hi : i + 1 < N),
      freeSpaceWavelength c fc / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  dsimp only; let P := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde
  refine spacing_of_step_bounds (freeSpaceWavelength c fc) (P (N - 1)) fun ⟨k, hkN⟩ hk ↦ ?_
  rcases k with _ | m
  · simp at hk
  · set kFin : Fin N := ⟨m + 1, hkN⟩
    set X := stepCandidateSets Ztilde c fc neff d xf xCenter xTilde kFin hk (P m)
    set arr := (mergeSortWithCount coordLe (taggedCandidates X)).1
    have hXne : ∀ i : Fin M, (X i).Nonempty := fun _ ↦
      antennaCandidateSet_nonempty _ _ _ _ _ _ _ _ hZ _
    have hPerm : arr.Perm (taggedCandidates X) := mergeSortWithCount_coordLe_perm X
    have hSorted : arr.Pairwise (fun a b ↦ a.1 ≤ b.1) := mergeSortWithCount_coordLe_pairwise X
    have hS : (slidingWindowSelectList arr).Nonempty :=
      slidingWindowSelectList_nonempty hM hXne hPerm hSorted
    have hx_val : P (N - 1) (placementOrder N kFin) =
        midpointOfFinset (slidingWindowSelectList arr) hS := by
      dsimp only [P]
      rw [twoStagePlacement_preserves_prefix N Ztilde c fc neff d xf xCenter xTilde
          (by omega : m + 1 ≤ N - 1) (Nat.sub_lt (Nat.zero_lt_of_lt hkN) zero_lt_one),
        twoStagePlacement_succ_of_lt N Ztilde c fc neff d xf xCenter xTilde m hkN]
      exact twoStageStep_apply_self Ztilde c fc neff d xf xCenter xTilde kFin hk _ hS
    have hprev := twoStagePlacement_prev_eq_final N Ztilde c fc neff d xf xCenter xTilde kFin hk
    change P m _ = P (N - 1) _ at hprev
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · rw [hx_val]
      refine midpoint_slidingWindowSelectList_ge hM hXne hPerm hSorted
        (b := refBoundary (freeSpaceWavelength c fc) N
          (P (N - 1) ⟨(placementOrder N kFin).1 - 1, by omega⟩) (placementOrder N kFin)) fun i ↦ ?_
      dsimp only [X, stepCandidateSets]
      rw [decide_eq_true hgt,
        ← inwardNeighborIndex_of_gt _ (placementOrder_ne_centerIndex hk) hgt, ← hprev]
      exact antennaCandidateSet_subset_Ici _ _ _ _ _ (hθ' kFin hk i)
    · rw [hx_val]
      refine midpoint_slidingWindowSelectList_le hM hXne hPerm hSorted
        (b := refBoundary (freeSpaceWavelength c fc) N
          (P (N - 1) ⟨(placementOrder N kFin).1 + 1, succ_lt_of_lt_centerIndex hlt⟩)
          (placementOrder N kFin)) fun i ↦ ?_
      dsimp only [X, stepCandidateSets]
      rw [decide_eq_false (not_lt.mpr hlt.le),
        ← inwardNeighborIndex_of_lt _ (placementOrder_ne_centerIndex hk) hlt, ← hprev]
      exact antennaCandidateSet_subset_Iic _ _ _ _ _ (hθ' kFin hk i)

/-- End-to-end half-wavelength spacing preservation under the small-lateral-offset condition
`|xRef - xTilde m| < d` at every step (with `0 < c, fc, d`, `1 ≤ neff`, `0 < M, Ztilde`). -/
theorem twoStagePlacement_spacing_of_near (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hneff : 1 ≤ neff) (hd : 0 < d)
    (hM : 0 < M) (hZ : 0 < Ztilde) (xf xCenter : ℝ) (xTilde : Fin M → ℝ)
    (hNear : ∀ (k : Fin N) (hk : 0 < k.1) (m : Fin M),
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      |xRef - xTilde m| < d) :
    let x := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
    ∀ (i : ℕ) (hi : i + 1 < N),
      freeSpaceWavelength c fc / 2 ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
  twoStagePlacement_spacing N Ztilde hM hZ xf xCenter xTilde fun k hk m ↦
    phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff (hNear k hk m)

/-- Any placement satisfying nonnegative adjacent spacing is monotone non-decreasing. -/
lemma monotone_of_adj_spacing {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {x : Fin N → ℝ}
    (hsp : ∀ (i : ℕ) (hi : i + 1 < N), δ ≤ x ⟨i + 1, hi⟩ - x ⟨i, Nat.lt_of_succ_lt hi⟩) :
    Monotone x := by
  intro ⟨i_val, hi_lt⟩ ⟨j_val, hj_lt⟩ hij; change i_val ≤ j_val at hij
  induction j_val with
  | zero => rcases Nat.le_zero.mp hij with rfl; exact le_rfl
  | succ m ih =>
    by_cases him : i_val ≤ m
    · linarith [hsp m hj_lt, ih (Nat.lt_of_succ_lt hj_lt) him]
    · have heq : i_val = m + 1 := by omega
      subst heq; exact le_rfl

/-- Full waveguide feasibility `IsFeasiblePlacement` when the outermost placed antennas lie
within `[xf, xe]` and `phaseDerivApprox` is strictly positive at each step's reference
boundary. -/
theorem twoStagePlacement_feasible (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hM : 0 < M) (hZ : 0 < Ztilde) (hN : 0 < N) (xf xe xCenter : ℝ) (xTilde : Fin M → ℝ)
    (hxf : xf ≤ twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1) ⟨0, hN⟩)
    (hxe : twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ xe)
    (hθ' : ∀ (k : Fin N) (hk : 0 < k.1) (m : Fin M),
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      0 < phaseDerivApprox c fc neff d xRef (xTilde m)) :
    IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe
      (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)) := by
  have hsp := twoStagePlacement_spacing N Ztilde hM hZ xf xCenter xTilde hθ'
  have hmono := monotone_of_adj_spacing
    (div_nonneg (freeSpaceWavelength_pos hc hfc).le two_pos.le) hsp
  exact ⟨hsp, fun n ↦ ⟨hxf.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le n.1))),
    (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt n.2))).trans hxe⟩⟩

/-- Full waveguide feasibility `IsFeasiblePlacement` under the small-lateral-offset condition
`|xRef - xTilde m| < d` at every step and outermost endpoint bounds `[xf, xe]`. -/
theorem twoStagePlacement_feasible_of_near (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hneff : 1 ≤ neff) (hd : 0 < d)
    (hM : 0 < M) (hZ : 0 < Ztilde) (hN : 0 < N) (xf xe xCenter : ℝ) (xTilde : Fin M → ℝ)
    (hxf : xf ≤ twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1) ⟨0, hN⟩)
    (hxe : twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ xe)
    (hNear : ∀ (k : Fin N) (hk : 0 < k.1) (m : Fin M),
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      |xRef - xTilde m| < d) :
    IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe
      (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)) :=
  twoStagePlacement_feasible N Ztilde hc hfc hM hZ hN xf xe xCenter xTilde hxf hxe
    fun k hk m ↦ phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff (hNear k hk m)

/-- Across the `N - 1` sequential placement steps, the total number of sliding-window pointer
increments on the sorted candidate lists `(mergeSortWithCount coordLe (taggedCandidates ...)).1`
is at most `(N - 1) * (2 * M * Ztilde)`. -/
theorem twoStagePlacement_complexity (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) :
    (∑ j : Fin (N - 1), slidingWindowSteps
      (mergeSortWithCount coordLe (taggedCandidates
        (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
          (Nat.succ_pos j.1)
          (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))).1) ≤
      (N - 1) * (2 * M * Ztilde) :=
  multiPASlidingWindowSteps_perm_le _ _ (fun _ ↦ mergeSortWithCount_coordLe_perm _)
    fun _ _ ↦ Finset.card_image_le.trans (by simp)

/-- Combined `O(N M Ztilde log(M Ztilde))` sequential placement work bound: across `N - 1`
deployments, the total number of `mergeSortWithCount coordLe` comparisons plus sliding-window
pointer increments on the exact same sorted list is at most
`(N - 1) * (M * Ztilde * Nat.clog 2 (M * Ztilde) + 2 * M * Ztilde)`. -/
theorem twoStagePlacement_total_complexity (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) :
    (∑ j : Fin (N - 1),
      let sorted := mergeSortWithCount coordLe (taggedCandidates
        (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
          (Nat.succ_pos j.1)
          (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))
      sorted.2 + slidingWindowSteps sorted.1) ≤
      (N - 1) * (M * Ztilde * Nat.clog 2 (M * Ztilde) + 2 * M * Ztilde) := by
  have hsort : (∑ j : Fin (N - 1),
      (mergeSortWithCount coordLe (taggedCandidates
        (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
          (Nat.succ_pos j.1)
          (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))).2) ≤
      (N - 1) * (M * Ztilde * Nat.clog 2 (M * Ztilde)) := by
    have hstep : ∀ j : Fin (N - 1),
        (mergeSortWithCount coordLe (taggedCandidates
          (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
            (Nat.succ_pos j.1)
            (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))).2 ≤
          M * Ztilde * Nat.clog 2 (M * Ztilde) :=
      fun j ↦ mergeSortWithCount_taggedCandidates_le coordLe _
        fun _ ↦ Finset.card_image_le.trans (by simp)
    calc (∑ j : Fin (N - 1),
          (mergeSortWithCount coordLe (taggedCandidates
            (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde ⟨j.1 + 1, by omega⟩
              (Nat.succ_pos j.1)
              (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde j.1)))).2)
      _ ≤ ∑ _j : Fin (N - 1), M * Ztilde * Nat.clog 2 (M * Ztilde) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (N - 1) * (M * Ztilde * Nat.clog 2 (M * Ztilde)) := by simp
  have hscan := twoStagePlacement_complexity N Ztilde c fc neff d xf xCenter xTilde
  dsimp only
  rw [Finset.sum_add_distrib]
  nlinarith

/-! ### Remark 1 Single-Antenna Equivalence and Channel Gain Bridges -/

/-- Remark 1 (`M = 1, Ztilde = 1`): for a single receive antenna and a single candidate per step,
`twoStageStep` selects the unique `candidatePosition` with integer shift `zStart`. -/
theorem twoStageStep_singleAntenna_eq {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin 1 → ℝ) (k : Fin N) (hk : 0 < k.1) (x : Fin N → ℝ) :
    let n := placementOrder N k
    let xRef := refBoundary (freeSpaceWavelength c fc) N
      (x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    let Θ := Classical.choose (exists_polar_neg_I
      (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde 0) k.1))
    let θsRaw := channelPhaseDelay c fc neff d xf xRef (xTilde 0)
    let θ' := phaseDerivApprox c fc neff d xRef (xTilde 0)
    twoStageStep 1 c fc neff d xf xCenter xTilde k hk x n =
      candidatePosition Θ θsRaw θ' xRef (zStart Θ θsRaw (decide (centerIndex N < n.1))) := by
  dsimp only
  set n := placementOrder N k
  set X := stepCandidateSets 1 c fc neff d xf xCenter xTilde k hk x
  set arr := (mergeSortWithCount coordLe (taggedCandidates X)).1
  set S := slidingWindowSelectList arr
  set xRef := refBoundary (freeSpaceWavelength c fc) N
    (x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
  set Θ := Classical.choose (exists_polar_neg_I
    (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde 0) k.1))
  set θsRaw := channelPhaseDelay c fc neff d xf xRef (xTilde 0)
  set θ' := phaseDerivApprox c fc neff d xRef (xTilde 0)
  set a := candidatePosition Θ θsRaw θ' xRef (zStart Θ θsRaw (decide (centerIndex N < n.1)))
  have hXne : ∀ m : Fin 1, (X m).Nonempty := fun _ ↦
    antennaCandidateSet_nonempty _ _ _ _ _ _ _ _ one_pos _
  have hS : S.Nonempty := slidingWindowSelectList_nonempty one_pos hXne
    (mergeSortWithCount_coordLe_perm X) (mergeSortWithCount_coordLe_pairwise X)
  have hSub : ∀ y ∈ S, y = a := by
    intro y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp
      (slidingWindowSelectList_subset_iUnion (mergeSortWithCount_coordLe_perm X) hy)
    have hm0 : m = 0 := Subsingleton.elim m 0
    subst hm0
    have hm' : y ∈ X 0 := hm
    dsimp only [X] at hm'
    rw [stepCandidateSets_def, antennaCandidateSet_def] at hm'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm'
    rcases hm' with ⟨j, rfl⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    dsimp only [a, n, xRef, Θ, θsRaw, θ']
    cases decide (centerIndex N < (placementOrder N k).1) <;> simp
  have hmin : S.min' hS = a := hSub _ (Finset.min'_mem S hS)
  have hmax : S.max' hS = a := hSub _ (Finset.max'_mem S hS)
  rw [twoStageStep_apply_self 1 c fc neff d xf xCenter xTilde k hk x hS,
    midpointOfFinset_def, hmax, hmin]
  ring

/-- Remark 1 minimal outward clearance (`M = 1, Ztilde = 1`): whenever `0 < θ'`, the single-antenna
`twoStageStep` coordinate strictly clears `xRef` on the outward side within one linearized period
`2π / θ'`. -/
theorem twoStageStep_singleAntenna_minimal {N : ℕ} (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin 1 → ℝ) (k : Fin N) (hk : 0 < k.1) (x : Fin N → ℝ)
    (hθ' : 0 < phaseDerivApprox c fc neff d
      (refBoundary (freeSpaceWavelength c fc) N
        (x (inwardNeighborIndex (placementOrder N k) (placementOrder_ne_centerIndex hk)))
        (placementOrder N k)) (xTilde 0)) :
    let n := placementOrder N k
    let xRef := refBoundary (freeSpaceWavelength c fc) N
      (x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    let θ' := phaseDerivApprox c fc neff d xRef (xTilde 0)
    let y := twoStageStep 1 c fc neff d xf xCenter xTilde k hk x n
    (centerIndex N < n.1 → xRef < y ∧ y ≤ xRef + 2 * Real.pi / θ') ∧
      (n.1 < centerIndex N → xRef - 2 * Real.pi / θ' ≤ y ∧ y < xRef) := by
  dsimp only
  set n := placementOrder N k
  set xRef := refBoundary (freeSpaceWavelength c fc) N
    (x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
  set Θ := Classical.choose (exists_polar_neg_I
    (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde 0) k.1))
  set θsRaw := channelPhaseDelay c fc neff d xf xRef (xTilde 0)
  set θ' := phaseDerivApprox c fc neff d xRef (xTilde 0)
  set α : ℝ := (θsRaw - Θ) / (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hα_mul : 2 * α * Real.pi = θsRaw - Θ := by
    dsimp only [α]; rw [mul_right_comm, mul_div_cancel₀ _ h2pi.ne']
  constructor
  · intro hgt
    rw [twoStageStep_singleAntenna_eq, decide_eq_true hgt, zStart_def, ite_eq_left rfl,
      candidatePosition_def]
    have hfl1 : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
    have hfl2 : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
    have hnum_pos : 0 < Θ + 2 * ((⌊α⌋ + 1 : ℤ) : ℝ) * Real.pi - θsRaw := by
      push_cast
      have hmul : 2 * α * Real.pi < 2 * ((⌊α⌋ : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
      linarith
    have hnum_le : Θ + 2 * ((⌊α⌋ + 1 : ℤ) : ℝ) * Real.pi - θsRaw ≤ 2 * Real.pi := by
      push_cast
      have hmul : 2 * (⌊α⌋ : ℝ) * Real.pi ≤ 2 * α * Real.pi := by nlinarith [Real.pi_pos]
      linarith
    exact ⟨lt_add_of_pos_left xRef (div_pos hnum_pos hθ'),
      by rw [add_comm xRef]; exact add_le_add_left (div_le_div_of_nonneg_right hnum_le hθ'.le) xRef⟩
  · intro hlt
    rw [twoStageStep_singleAntenna_eq, decide_eq_false (not_lt.mpr hlt.le), zStart_def,
      ite_eq_right Bool.false_ne_true, candidatePosition_def]
    have hcl1 : (⌈α⌉ : ℝ) < α + 1 := Int.ceil_lt_add_one α
    have hcl2 : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
    have hnum_ge : -(2 * Real.pi) ≤ Θ + 2 * ((⌈α⌉ - 1 : ℤ) : ℝ) * Real.pi - θsRaw := by
      push_cast
      have hmul : 2 * α * Real.pi ≤ 2 * (⌈α⌉ : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      linarith
    have hnum_neg : Θ + 2 * ((⌈α⌉ - 1 : ℤ) : ℝ) * Real.pi - θsRaw < 0 := by
      push_cast
      have hmul : 2 * ((⌈α⌉ : ℝ) - 1) * Real.pi < 2 * α * Real.pi := by nlinarith [Real.pi_pos]
      linarith
    refine ⟨?_, add_lt_of_neg_of_le (div_neg_of_neg_of_pos hnum_neg hθ') le_rfl⟩
    rw [sub_eq_add_neg, add_comm xRef, ← neg_div]
    exact add_le_add_left (div_le_div_of_nonneg_right hnum_ge hθ'.le) xRef

/-- Remark 1 exact equivalence (`M = 1, Ztilde = 1`): `twoStageStep` coincides with the closed-form
`singleAntennaStepPosition` (`z = 1` on the right branch, `z = -1` on the left branch) whenever the
wrapped accumulated phase `Θ` and wrapped reference phase `wrapTwoPi θsRaw` satisfy the matching
branch ordering (`Θ ≤ wrapTwoPi θsRaw` when `centerIndex N < n.1`, and `wrapTwoPi θsRaw ≤ Θ` when
`n.1 < centerIndex N`). -/
theorem twoStageStep_singleAntenna_eq_singleAntennaStepPosition {N : ℕ}
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin 1 → ℝ) (k : Fin N) (hk : 0 < k.1)
    (x : Fin N → ℝ) :
    let n := placementOrder N k
    let xPrev := x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))
    let xRef := refBoundary (freeSpaceWavelength c fc) N xPrev n
    let Θ := Classical.choose (exists_polar_neg_I
      (cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde 0) k.1))
    let θsRaw := channelPhaseDelay c fc neff d xf xRef (xTilde 0)
    (centerIndex N < n.1 → Θ ≤ wrapTwoPi θsRaw →
      twoStageStep 1 c fc neff d xf xCenter xTilde k hk x n =
        singleAntennaStepPosition c fc neff d xf Θ xPrev (xTilde 0) n) ∧
    (n.1 < centerIndex N → wrapTwoPi θsRaw ≤ Θ →
      twoStageStep 1 c fc neff d xf xCenter xTilde k hk x n =
        singleAntennaStepPosition c fc neff d xf Θ xPrev (xTilde 0) n) := by
  dsimp only
  set n := placementOrder N k
  set xPrev := x (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))
  set xRef := refBoundary (freeSpaceWavelength c fc) N xPrev n
  set hPrev := cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x (xTilde 0) k.1
  set Θ := Classical.choose (exists_polar_neg_I hPrev)
  set θsRaw := channelPhaseDelay c fc neff d xf xRef (xTilde 0)
  set q : ℤ := ⌊θsRaw / (2 * Real.pi)⌋
  set u : ℝ := (wrapTwoPi θsRaw - Θ) / (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hΘ0 : 0 ≤ Θ := (exists_polar_neg_I hPrev).choose_spec.1
  have hΘ2 : Θ < 2 * Real.pi := (exists_polar_neg_I hPrev).choose_spec.2.1
  have hΘ_fl : ⌊Θ / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hΘ0 h2pi.le, (div_lt_one h2pi).mpr hΘ2⟩
  have hwrapΘ : wrapTwoPi Θ = Θ := by
    rw [wrapTwoPi_def, hΘ_fl, Int.cast_zero, mul_zero, sub_zero]
  have huq : (θsRaw - Θ) / (2 * Real.pi) = u + (q : ℝ) := by
    dsimp only [u]; rw [wrapTwoPi_def]; field_simp; ring
  constructor
  · intro hgt hcmp
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hcmp) h2pi.le
    have hu1 : u < 1 := (div_lt_one h2pi).mpr (by linarith [wrapTwoPi_lt θsRaw])
    have hu_fl : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩
    have hz : zStart Θ θsRaw true - q = 1 := by
      rw [zStart_def, ite_eq_left rfl, huq, Int.floor_add_intCast, hu_fl]
      omega
    rw [twoStageStep_singleAntenna_eq, decide_eq_true hgt, candidatePosition_eq_wrapTwoPi,
      singleAntennaStepPosition_def, ite_eq_left hgt, hwrapΘ, hz]
  · intro hlt hcmp
    have hu0 : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcmp) h2pi.le
    have hu1 : (-1 : ℝ) < u := by
      rw [lt_div_iff₀ h2pi]
      linarith [wrapTwoPi_nonneg θsRaw]
    have hu_cl : ⌈u⌉ = 0 := Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hz : zStart Θ θsRaw false - q = -1 := by
      rw [zStart_def, ite_eq_right Bool.false_ne_true, huq, Int.ceil_add_intCast, hu_cl]
      omega
    rw [twoStageStep_singleAntenna_eq, decide_eq_false (not_lt.mpr hlt.le),
      candidatePosition_eq_wrapTwoPi, singleAntennaStepPosition_def,
      ite_eq_right (not_lt.mpr hlt.le), hwrapΘ, hz]

/-- Prefix invariance for `cumulativeApproxChannel`: for any `k ≤ N`, the cumulative
approximated channel over the first `k` deployed antennas in the completed placement
`twoStagePlacement ... (N - 1)` agrees with that in `twoStagePlacement ... (k - 1)`. -/
theorem cumulativeApproxChannel_twoStagePlacement_eq (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    (c fc neff d xf xCenter : ℝ) (xTilde : Fin M → ℝ) (xTildeM : ℝ) {k : ℕ} (hk : k ≤ N) :
    cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N)
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)) xTildeM k =
      cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N)
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k - 1)) xTildeM k := by
  rw [cumulativeApproxChannel_def, cumulativeApproxChannel_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i.1 < k := (Finset.mem_filter.mp hi).2
  have h1 : twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
      (placementOrder N i) =
      twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde i.1 (placementOrder N i) := by
    simpa only [Fin.eta] using
      twoStagePlacement_preserves_prefix N Ztilde c fc neff d xf xCenter xTilde
        (j := i.1) (k := N - 1) (by omega) (by omega)
  have h2 : twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k - 1)
      (placementOrder N i) =
      twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde i.1 (placementOrder N i) := by
    simpa only [Fin.eta] using
      twoStagePlacement_preserves_prefix N Ztilde c fc neff d xf xCenter xTilde
        (j := i.1) (k := k - 1) (by omega) (by omega)
  rw [h1, h2]

private lemma twoStageStep_congr_k {N M : ℕ} (Ztilde : ℕ) (c fc neff d xf xCenter : ℝ)
    (xTilde : Fin M → ℝ) {k₁ k₂ : Fin N} (hk₁ : 0 < k₁.1) (hk₂ : 0 < k₂.1) (heq : k₁ = k₂)
    (x : Fin N → ℝ) :
    twoStageStep Ztilde c fc neff d xf xCenter xTilde k₁ hk₁ x =
      twoStageStep Ztilde c fc neff d xf xCenter xTilde k₂ hk₂ x := by
  subst heq; rfl

/-- Step-wise incremental channel-gain loss bound for `twoStagePlacement`: at step `k : Fin N`
(`0 < k.1`), the deficit relative to ideal coherent combining is controlled by the minimum-range
window half-span `δ = finsetSpan S / 2`, curvature error, and `phaseDerivApprox` approximation
error. -/
theorem twoStagePlacement_step_incrementalGain_sub_max_le (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hM : 0 < M) (hZ : 0 < Ztilde)
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) (hd : 0 < d)
    (xf xCenter : ℝ) (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (hθ' : ∀ m : Fin M,
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      phaseDerivApprox c fc neff d xRef (xTilde m) ≠ 0) :
    let P := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde
    let n := placementOrder N k
    let xRef := refBoundary (freeSpaceWavelength c fc) N
      (P (k.1 - 1) (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    let hPrev : Fin M → ℂ := fun m ↦
      cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) (P (k.1 - 1))
        (xTilde m) k.1
    let l : Fin M → ℝ := fun m ↦ approxPathLoss c fc d xCenter (xTilde m)
    let x := P k.1 n
    let S := slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
      (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk (P (k.1 - 1))))).1
    let δ := finsetSpan S / 2
    ∑ m : Fin M, (‖hPrev m‖ + l m) ^ 2 -
      totalIncrementalGain hPrev l (fun m ↦ channelPhaseDelay c fc neff d xf x (xTilde m)) ≤
      ∑ m : Fin M, ‖hPrev m‖ * l m *
        (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
          (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
            |x - xRef|) ^ 2 := by
  dsimp only
  set P := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde
  set n := placementOrder N k
  set xRef := refBoundary (freeSpaceWavelength c fc) N
    (P (k.1 - 1) (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
  set hPrev : Fin M → ℂ := fun m ↦
    cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) (P (k.1 - 1))
      (xTilde m) k.1
  set l : Fin M → ℝ := fun m ↦ approxPathLoss c fc d xCenter (xTilde m)
  set x := P k.1 n
  set X := stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk (P (k.1 - 1))
  set S := slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates X)).1
  set δ := finsetSpan S / 2
  have hMin : IsMinRangeSelection X S :=
    twoStagePlacement_step_minRange N Ztilde c fc neff d xf xCenter xTilde hM hZ k hk
  have hCovAll : CoversAll X S := (isMinRangeSelection_iff.mp hMin).1
  have hS : S.Nonempty := hCovAll.1
  have hk_eq : k.1 = (k.1 - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hk_lt : (k.1 - 1) + 1 < N := hk_eq ▸ k.2
  have hk_fin : (⟨(k.1 - 1) + 1, hk_lt⟩ : Fin N) = k := Fin.ext hk_eq.symm
  have hx_eq : x = midpointOfFinset S hS := by
    have hrec := congrArg (fun f : Fin N → ℝ ↦ f n)
      (twoStagePlacement_succ_of_lt N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1) hk_lt)
    have hp_eq : P k.1 n = P ((k.1 - 1) + 1) n := congrArg (fun t ↦ P t n) hk_eq
    have hstep_eq := congrArg (fun f : Fin N → ℝ ↦ f n)
      (twoStageStep_congr_k Ztilde c fc neff d xf xCenter xTilde
        (Nat.succ_pos (k.1 - 1)) hk hk_fin (P (k.1 - 1)))
    dsimp only [x, P] at hp_eq ⊢
    rw [hp_eq, hrec, hstep_eq]
    exact twoStageStep_apply_self Ztilde c fc neff d xf xCenter xTilde k hk (P (k.1 - 1)) hS
  have hCov : ∀ m : Fin M, ∃ z : ℤ,
      |x - candidatePosition (Classical.choose (exists_polar_neg_I (hPrev m)))
        (channelPhaseDelay c fc neff d xf xRef (xTilde m))
        (phaseDerivApprox c fc neff d xRef (xTilde m)) xRef z| ≤ δ := by
    intro m
    obtain ⟨y, hyX, hyDist⟩ := exists_near_midpointOfFinset hCovAll m
    dsimp only [X] at hyX
    rw [stepCandidateSets_def, antennaCandidateSet_def] at hyX
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hyX
    rcases hyX with ⟨j, rfl⟩
    refine ⟨if decide (centerIndex N < n.1) then
        zStart (Classical.choose (exists_polar_neg_I (hPrev m)))
          (channelPhaseDelay c fc neff d xf xRef (xTilde m)) true + (j.1 : ℤ)
      else
        zStart (Classical.choose (exists_polar_neg_I (hPrev m)))
          (channelPhaseDelay c fc neff d xf xRef (xTilde m)) false - (j.1 : ℤ), ?_⟩
    rw [hx_eq, abs_sub_comm]
    exact hyDist
  exact totalIncrementalGain_sub_max_le_of_covering hc hfc hneff hd hPrev
    (fun m ↦ approxPathLoss_nonneg c fc d xCenter (xTilde m)) xTilde x hθ' hCov

/-- Step-wise incremental channel-gain loss bound under the small-lateral-offset condition
`|xRef - xTilde m| < d` (with `1 ≤ neff`). -/
theorem twoStagePlacement_step_incrementalGain_sub_max_le_of_near (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc neff d : ℝ} (hM : 0 < M) (hZ : 0 < Ztilde)
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 1 ≤ neff) (hd : 0 < d)
    (xf xCenter : ℝ) (xTilde : Fin M → ℝ) (k : Fin N) (hk : 0 < k.1)
    (hNear : ∀ m : Fin M,
      let n := placementOrder N k
      let xRef := refBoundary (freeSpaceWavelength c fc) N
        (twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (k.1 - 1)
          (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
      |xRef - xTilde m| < d) :
    let P := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde
    let n := placementOrder N k
    let xRef := refBoundary (freeSpaceWavelength c fc) N
      (P (k.1 - 1) (inwardNeighborIndex n (placementOrder_ne_centerIndex hk))) n
    let hPrev : Fin M → ℂ := fun m ↦
      cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) (P (k.1 - 1))
        (xTilde m) k.1
    let l : Fin M → ℝ := fun m ↦ approxPathLoss c fc d xCenter (xTilde m)
    let x := P k.1 n
    let S := slidingWindowSelectList (mergeSortWithCount coordLe (taggedCandidates
      (stepCandidateSets Ztilde c fc neff d xf xCenter xTilde k hk (P (k.1 - 1))))).1
    let δ := finsetSpan S / 2
    ∑ m : Fin M, (‖hPrev m‖ + l m) ^ 2 -
      totalIncrementalGain hPrev l (fun m ↦ channelPhaseDelay c fc neff d xf x (xTilde m)) ≤
      ∑ m : Fin M, ‖hPrev m‖ * l m *
        (|phaseDerivApprox c fc neff d xRef (xTilde m)| * δ +
          (Real.pi / (freeSpaceWavelength c fc * d)) * (x - xRef) ^ 2 +
          (Real.pi / freeSpaceWavelength c fc) * (|xRef - xTilde m| ^ 3 / d ^ 3) *
            |x - xRef|) ^ 2 :=
  twoStagePlacement_step_incrementalGain_sub_max_le N Ztilde hM hZ hc hfc
    (by linarith : 0 < neff) hd xf xCenter xTilde k hk fun m ↦
      (phaseDerivApprox_pos_of_abs_lt hc hfc hd hneff (hNear m)).ne'

/-- Global `channelNormSq` approximation bridge for `twoStagePlacement`: under uniform PA spread
`|x n - xCenter| ≤ R`, `channelNormSq` of `x = twoStagePlacement ... (N - 1)` tracks the
final-step `totalIncrementalGain` within `2 * M * N^2 * pathLossConst c fc * R / d^3`. -/
theorem twoStagePlacement_channelNormSq_sub_totalIncrementalGain_le (N : ℕ) {M : ℕ} (Ztilde : ℕ)
    {c fc d R : ℝ} (hN : 0 < N) (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d)
    (neff xf xCenter : ℝ) (xTilde : Fin M → ℝ)
    (hSpread : ∀ n : Fin N,
      |twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1) n - xCenter| ≤ R) :
    let x := twoStagePlacement N Ztilde c fc neff d xf xCenter xTilde (N - 1)
    |channelNormSq c fc neff d xf x xTilde -
      totalIncrementalGain
        (fun m ↦ cumulativeApproxChannel c fc neff d xf xCenter (placementOrder N) x
          (xTilde m) (N - 1))
        (fun m ↦ approxPathLoss c fc d xCenter (xTilde m))
        (fun m ↦ channelPhaseDelay c fc neff d xf
          (x (placementOrder N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) (xTilde m))| ≤
      2 * (M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc * R / d ^ 3 :=
  abs_channelNormSq_sub_totalIncrementalGain_le_of_spread hN hc hfc hd neff xf xCenter
    (placementOrderPerm N) _ xTilde hSpread

end Papers.arxiv_2509_02166
