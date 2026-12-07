module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_14323.GreedySearch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witness and Source Discrepancy Counterexamples

Formalizes the concrete $N = 10, K = 3, M = 4$ cache updating network and optimal assignment from
Tables I and II of `arXiv:2012.14323v1` (verifying joint satisfiability with strictly positive
integer update rates and strictly positive freshness), together with four minimal non-degenerate
counterexamples on genuine `CacheNetwork` instances witnessing each statement discrepancy recorded
in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2012_14323.tableINetwork`, `tableIAssign`, `tableIIntRates`,
  `tableIAssign_isCapacityFeasible`, `tableI_joint_satisfiability`: concrete 10-file, 3-relay,
  4-user cache updating network witness with strictly positive integer rates and objective value.
- `Papers.arxiv_2012_14323.erratum1_closed_form_exceeds_budget`: one-shot closed-form water-
  filling without active-set pruning violates the relay update-rate budget constraint.
- `Papers.arxiv_2012_14323.erratum2_unweighted_rupa_violates_upper_bound`: unweighted RUPA
  (`unweightedRupaRates`) fails to upper-bound AFOCUP under nonuniform file request probabilities.
- `Papers.arxiv_2012_14323.erratum3_freshness_coefficient_depends_on_scheme`: water-filling
  optimal file freshness depends on co-cached files on the same relay, making the relaxed
  objective nonlinear in `x`.
- `Papers.arxiv_2012_14323.erratum4_strict_positive_composition_excludes_optimal`: restricting
  compositions to strictly positive parts (`∀ k, 0 < c k`) on a network with strictly positive
  parameters excludes the optimal weak composition leaving a low-preference relay empty.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section IV Tables I & II: `tableINetwork`, `tableIAssign`, `tableIIntRates`,
  `tableIAssign_isCapacityFeasible`, `tableI_joint_satisfiability`.
- Section III.C & Appendix A (–):
  `err1Net`, `erratum1_closed_form_exceeds_budget`.
- Section III.C (, –): `err2Net`,
  `erratum2_unweighted_rupa_violates_upper_bound`.
- Section III.C: `err3Net`,
  `erratum3_freshness_coefficient_depends_on_scheme`.
- Section III.C (`CS`, Algorithm 2): `err4Net`,
  `erratum4_strict_positive_composition_excludes_optimal`.

## Formalization Notes

Provides the machine-checked counterexamples referenced in `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2012_14323

/-! ### 1. Intended-Domain Witness (10 Files, 3 Relays, 4 Users) -/

section TableIWitness

/-- File-to-user ownership map for the 10-file, 4-user benchmark network (0-indexed). -/
def tableIOwner : Fin 10 → Fin 4
  | 0 | 1 | 2 => 0
  | 3 | 4 | 5 => 1
  | 6 | 7 => 2
  | 8 | 9 => 3

/-- User update request rates for the 10-file benchmark network. -/
def tableIUserRate : Fin 10 → ℝ
  | 0 => 8 | 1 => 10 | 2 => 12
  | 3 => 6 | 4 => 12 | 5 => 8
  | 6 => 10 | 7 => 10
  | 8 => 12 | 9 => 6

/-- Server update rates for the 10-file benchmark network. -/
def tableIServerRate : Fin 10 → ℝ
  | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 6 | 4 => 4
  | 5 => 3 | 6 => 6 | 7 => 4 | 8 => 5 | 9 => 6

/-- Global file request probabilities inducing the per-user conditional file distributions. -/
def tableIFileProb : Fin 10 → ℝ
  | 0 => 3 / 40 | 1 => 3 / 40 | 2 => 4 / 40
  | 3 => 2 / 40 | 4 => 3 / 40 | 5 => 5 / 40
  | 6 => 4 / 40 | 7 => 6 / 40
  | 8 => 5 / 40 | 9 => 5 / 40

/-- User-to-relay request preference matrix for the 4-user, 3-relay benchmark network. -/
def tableIRelayPref : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 5 / 10 | 0, 1 => 3 / 10 | 0, 2 => 2 / 10
  | 1, 0 => 3 / 10 | 1, 1 => 5 / 10 | 1, 2 => 2 / 10
  | 2, 0 => 2 / 10 | 2, 1 => 5 / 10 | 2, 2 => 3 / 10
  | 3, 0 => 4 / 10 | 3, 1 => 3 / 10 | 3, 2 => 3 / 10

/-- Relay storage capacities `(6, 5, 4)` for the 3-relay benchmark network. -/
def tableIRelayCap : Fin 3 → ℕ
  | 0 => 6 | 1 => 5 | 2 => 4

/-- Relay total update rate budgets `(12, 10, 8)` for the 3-relay benchmark network. -/
def tableIRelayBudget : Fin 3 → ℝ
  | 0 => 12 | 1 => 10 | 2 => 8

/-- Concrete $N = 10, K = 3, M = 4$ cache updating network instance. -/
def tableINetwork : CacheNetwork (Fin 3) (Fin 4) (Fin 10) where
  owner := tableIOwner
  owner_surj u := by
    fin_cases u
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨8, rfl⟩
  relayCap := tableIRelayCap
  relayBudget := tableIRelayBudget
  relayBudget_nonneg k := by fin_cases k <;> norm_num [tableIRelayBudget]
  serverRate := tableIServerRate
  serverRate_pos f := by fin_cases f <;> norm_num [tableIServerRate]
  userRate := tableIUserRate
  userRate_nonneg f := by fin_cases f <;> norm_num [tableIUserRate]
  fileProb := tableIFileProb
  fileProb_dist := by
    refine isProbDist_iff.mpr ⟨fun f ↦ ?_, ?_⟩
    · fin_cases f <;> norm_num [tableIFileProb]
    · simp [Fin.sum_univ_succ, tableIFileProb]
      norm_num
  fileProb_pos f := by fin_cases f <;> norm_num [tableIFileProb]
  relayPref := tableIRelayPref
  relayPref_dist u := by
    refine isProbDist_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · fin_cases u <;> fin_cases k <;> norm_num [tableIRelayPref]
    · fin_cases u <;> simp [Fin.sum_univ_three, tableIRelayPref] <;> norm_num

/-- File-to-relay assignment placing 5, 3, and 2 files on relays 0, 1, and 2 respectively. -/
def tableIAssign : Fin 10 → Fin 3
  | 0 | 1 | 2 | 3 | 8 => 0
  | 4 | 5 | 7 => 1
  | 6 | 9 => 2

/-- Strictly positive integer relay update rate allocation for `tableIAssign` obeying budgets
`5 * 2 = 10 ≤ 12`, `3 * 3 = 9 ≤ 10`, and `2 * 4 = 8 ≤ 8`. -/
def tableIIntRates : Fin 3 → Fin 10 → ℕ
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 8 => 2
  | 1, 4 | 1, 5 | 1, 7 => 3
  | 2, 6 | 2, 9 => 4
  | _, _ => 0

/-- `tableIAssign` satisfies all relay storage capacity constraints of `tableINetwork`. -/
theorem tableIAssign_isCapacityFeasible : tableINetwork.IsCapacityFeasible tableIAssign := by
  intro k
  fin_cases k <;> decide

/-- Intended-domain joint satisfiability witness on `tableINetwork`: `(schemeOfAssign tableIAssign,
tableIIntRates)` is integer-AFOCUP-feasible with strictly positive average freshness, bounded above
by `weightedRupaRates` and by `greedySearchValue`. -/
theorem tableI_joint_satisfiability :
    tableINetwork.IsAFOCUPFeasible
      (tableINetwork.schemeOfAssign tableIAssign) tableIIntRates ∧
    0 < tableINetwork.afocupObj
      (tableINetwork.schemeOfAssign tableIAssign)
      (fun k f ↦ (tableIIntRates k f : ℝ)) ∧
    tableINetwork.IsBudgetFeasibleRates
      (tableINetwork.schemeOfAssign tableIAssign)
      (weightedRupaRates tableINetwork tableIAssign) ∧
    tableINetwork.afocupObj
      (tableINetwork.schemeOfAssign tableIAssign)
      (fun k f ↦ (tableIIntRates k f : ℝ)) ≤
      tableINetwork.afocupObj
        (tableINetwork.schemeOfAssign tableIAssign)
        (weightedRupaRates tableINetwork tableIAssign) ∧
    tableINetwork.afocupObj
      (tableINetwork.schemeOfAssign tableIAssign)
      (weightedRupaRates tableINetwork tableIAssign) ≤
      greedySearchValue tableINetwork (weightedRupaRates tableINetwork) := by
  have hfeas : tableINetwork.IsAFOCUPFeasible
      (tableINetwork.schemeOfAssign tableIAssign) tableIIntRates := by
    rw [CacheNetwork.isAFOCUPFeasible_def]
    refine ⟨(tableINetwork.isBinaryScheme_schemeOfAssign_iff tableIAssign).mpr
      tableIAssign_isCapacityFeasible, ?_⟩
    rw [tableINetwork.isBudgetFeasibleRates_schemeOfAssign_iff]
    refine ⟨fun _ _ ↦ Nat.cast_nonneg _, fun k ↦ ?_⟩
    rw [← Nat.cast_sum]
    fin_cases k
    · change ↑(∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 0),
          tableIIntRates 0 f) ≤ tableINetwork.relayBudget 0
      have hs : ∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 0),
          tableIIntRates 0 f = 10 := by decide
      rw [hs]; norm_num [tableINetwork, tableIRelayBudget]
    · change ↑(∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 1),
          tableIIntRates 1 f) ≤ tableINetwork.relayBudget 1
      have hs : ∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 1),
          tableIIntRates 1 f = 9 := by decide
      rw [hs]; norm_num [tableINetwork, tableIRelayBudget]
    · change ↑(∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 2),
          tableIIntRates 2 f) ≤ tableINetwork.relayBudget 2
      have hs : ∑ f ∈ Finset.univ.filter (fun f ↦ tableIAssign f = 2),
          tableIIntRates 2 f = 8 := by decide
      rw [hs]; norm_num [tableINetwork, tableIRelayBudget]
  obtain ⟨a, hcap, hx, hbud, hle_rupa⟩ := theorem1_weighted_upper_bound tableINetwork hfeas
  have ha_eq : tableIAssign = a := tableINetwork.schemeOfAssign_injective hx
  subst ha_eq
  have hpos :
      0 < tableINetwork.afocupObj
        (tableINetwork.schemeOfAssign tableIAssign)
        (fun k f ↦ (tableIIntRates k f : ℝ)) := by
    rw [tableINetwork.afocupObj_schemeOfAssign]
    refine mul_pos (by positivity)
      (Finset.sum_pos (fun f _ ↦ ?_) Finset.univ_nonempty)
    have hmem : f ∈ tableINetwork.userFiles (tableINetwork.owner f) :=
      tableINetwork.mem_userFiles_iff.mpr rfl
    have hufp_pos : 0 < tableINetwork.userFileProb (tableINetwork.owner f) f :=
      tableINetwork.userFileProb_pos_of_mem hmem
    have hpref_pos : 0 < tableINetwork.relayPref (tableINetwork.owner f) (tableIAssign f) := by
      fin_cases f <;>
        simp [tableINetwork, tableIOwner, tableIAssign, tableIRelayPref]
    have hu_pos : 0 < tableINetwork.userRate f := by
      fin_cases f <;> simp [tableINetwork, tableIUserRate]
    have hr_pos : 0 < (tableIIntRates (tableIAssign f) f : ℝ) := by
      fin_cases f <;> simp [tableIAssign, tableIIntRates]
    exact mul_pos (mul_pos hpref_pos hufp_pos)
      (pairFreshness_pos hu_pos (tableINetwork.serverRate_pos f) hr_pos)
  exact ⟨hfeas, hpos, hbud, hle_rupa,
    le_greedySearchValue tableINetwork (weightedRupaRates tableINetwork) hcap⟩

end TableIWitness

/-! ### 2. Minimal Non-Degenerate Discrepancy Counterexamples -/

section Counterexamples

/-- Uniform distribution `(1/2, 1/2)` on `Fin 2`. -/
theorem uniform_fin2_dist : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  simp

/-- Point-mass distribution on `Fin 1`. -/
theorem unit_fin1_dist : IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩

/-- Skewed `(1/10, 9/10)` distribution on `Fin 2`. -/
theorem skewed_fin2_dist :
    IsProbDist (fun f : Fin 2 ↦ if f = 0 then (1 / 10 : ℝ) else 9 / 10) := by
  refine isProbDist_iff.mpr ⟨fun f ↦ by fin_cases f <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

/-- Skewed `(9/10, 1/10)` strictly positive relay preference distribution on `Fin 2`. -/
theorem skewed_relay_fin2_dist :
    IsProbDist (fun k : Fin 2 ↦ if k = 0 then (9 / 10 : ℝ) else 1 / 10) := by
  refine isProbDist_iff.mpr ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

/-- Two-file single-relay counterexample network with `G_0 = 2`, `userRate = (2, 18)`, and
`serverRate = (2, 18)`. -/
def err1Net : CacheNetwork (Fin 1) (Fin 1) (Fin 2) where
  owner := fun _ ↦ 0
  owner_surj := fun u ↦ ⟨0, Subsingleton.elim _ u⟩
  relayCap := fun _ ↦ 2
  relayBudget := fun _ ↦ 2
  relayBudget_nonneg := fun _ ↦ by norm_num
  serverRate := fun f ↦ if f = 0 then 2 else 18
  serverRate_pos := fun f ↦ by fin_cases f <;> norm_num
  userRate := fun f ↦ if f = 0 then 2 else 18
  userRate_nonneg := fun f ↦ by fin_cases f <;> norm_num
  fileProb := fun _ ↦ 1 / 2
  fileProb_dist := uniform_fin2_dist
  fileProb_pos := fun _ ↦ by norm_num
  relayPref := fun _ _ ↦ 1
  relayPref_dist := fun _ ↦ unit_fin1_dist

private lemma err1Net_relayBudget (k : Fin 1) : err1Net.relayBudget k = 2 := rfl
private lemma err1Net_serverRate (f : Fin 2) :
    err1Net.serverRate f = if f = 0 then 2 else 18 := rfl
private lemma err1Net_userRate (f : Fin 2) :
    err1Net.userRate f = if f = 0 then 2 else 18 := rfl

/-- Applying the one-shot closed-form water-filling formula
$\max\bigl((\beta / \alpha)\sqrt{\frac{\lambda_u \lambda_s}{\lambda_u + \lambda_s}} - \lambda_s,
0\bigr)$ without iterative active-set pruning violates the relay budget constraint: on `err1Net`
(`G_0 = 2`, `λ_u = λ_s = (2, 18)`), the unpruned formula yields `(7/2, 0)` with sum `7/2 > 2`,
whereas `unweightedRupaRates` satisfies the budget bound `≤ 2`. -/
theorem erratum1_closed_form_exceeds_budget :
    let u : Fin 2 → ℝ := err1Net.userRate
    let s : Fin 2 → ℝ := err1Net.serverRate
    let G : ℝ := err1Net.relayBudget 0
    let α : ℝ := ∑ j : Fin 2, Real.sqrt ((u j * s j) / (u j + s j))
    let β : ℝ := G + ∑ j : Fin 2, s j
    let rawClosedForm : Fin 2 → ℝ :=
      fun j ↦ max ((β / α) * Real.sqrt ((u j * s j) / (u j + s j)) - s j) 0
    G < ∑ j : Fin 2, rawClosedForm j ∧
      ∑ j : Fin 2, unweightedRupaRates err1Net (fun _ ↦ 0) 0 j ≤ G := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Fin.sum_univ_two, err1Net_relayBudget, err1Net_serverRate, err1Net_userRate,
      ↓reduceIte, Fin.isValue, one_ne_zero]
    have hsq1 : Real.sqrt ((2 * 2 : ℝ) / (2 + 2)) = 1 := by norm_num
    have hsq9 : Real.sqrt ((18 * 18 : ℝ) / (18 + 18)) = 3 := by
      have h9 : ((18 * 18 : ℝ) / (18 + 18)) = 3 ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    rw [hsq1, hsq9]
    norm_num
  · have hbud := (err1Net.isBudgetFeasibleRates_schemeOfAssign_iff (fun _ ↦ 0)
      (unweightedRupaRates err1Net (fun _ ↦ 0))).mp
      (isBudgetFeasibleRates_unweightedRupaRates err1Net (fun _ ↦ 0))
    have h0 := hbud.2 0
    simpa using h0

/-- Two-file single-relay counterexample network with nonuniform file request probabilities
`p = (1/10, 9/10)`, `G_0 = 2`, and `userRate = serverRate = (2, 2)`. -/
def err2Net : CacheNetwork (Fin 1) (Fin 1) (Fin 2) where
  owner := fun _ ↦ 0
  owner_surj := fun u ↦ ⟨0, Subsingleton.elim _ u⟩
  relayCap := fun _ ↦ 2
  relayBudget := fun _ ↦ 2
  relayBudget_nonneg := fun _ ↦ by norm_num
  serverRate := fun _ ↦ 2
  serverRate_pos := fun _ ↦ by norm_num
  userRate := fun _ ↦ 2
  userRate_nonneg := fun _ ↦ by norm_num
  fileProb := fun f ↦ if f = 0 then 1 / 10 else 9 / 10
  fileProb_dist := skewed_fin2_dist
  fileProb_pos := fun f ↦ by fin_cases f <;> norm_num
  relayPref := fun _ _ ↦ 1
  relayPref_dist := fun _ ↦ unit_fin1_dist

private lemma err2Net_owner (f : Fin 2) : err2Net.owner f = 0 := rfl
private lemma err2Net_relayBudget (k : Fin 1) : err2Net.relayBudget k = 2 := rfl
private lemma err2Net_serverRate (f : Fin 2) : err2Net.serverRate f = 2 := rfl
private lemma err2Net_userRate (f : Fin 2) : err2Net.userRate f = 2 := rfl
private lemma err2Net_fileProb (f : Fin 2) :
    err2Net.fileProb f = if f = 0 then 1 / 10 else 9 / 10 := rfl
private lemma err2Net_relayPref (u : Fin 1) (k : Fin 1) : err2Net.relayPref u k = 1 := rfl

/-- When file request probabilities are nonuniform (`p = (1/10, 9/10)`), unweighted RUPA
(`unweightedRupaRates`, using user-update factors $\mu_j = 1/2$ without probability weights)
allocates `(1, 1)` with objective `1/6`, strictly below the feasible integer allocation `(0, 2)`
which achieves `9/40 > 1/6`. -/
theorem erratum2_unweighted_rupa_violates_upper_bound :
    let a : Fin 2 → Fin 1 := fun _ ↦ 0
    let x := err2Net.schemeOfAssign a
    let lamInt : Fin 1 → Fin 2 → ℕ := fun _ f ↦ if f = 0 then 0 else 2
    err2Net.IsAFOCUPFeasible x lamInt ∧
    err2Net.afocupObj x (unweightedRupaRates err2Net a) <
      err2Net.afocupObj x (fun k f ↦ (lamInt k f : ℝ)) := by
  dsimp only
  set a : Fin 2 → Fin 1 := fun _ ↦ 0
  set x := err2Net.schemeOfAssign a
  set lamInt : Fin 1 → Fin 2 → ℕ := fun _ f ↦ if f = 0 then 0 else 2
  have hcap : err2Net.IsCapacityFeasible a := by
    intro k
    fin_cases k
    decide
  have hfeas : err2Net.IsAFOCUPFeasible x lamInt := by
    rw [CacheNetwork.isAFOCUPFeasible_def]
    refine ⟨(err2Net.isBinaryScheme_schemeOfAssign_iff a).mpr hcap, ?_⟩
    rw [err2Net.isBudgetFeasibleRates_schemeOfAssign_iff]
    refine ⟨fun _ _ ↦ Nat.cast_nonneg _, fun k ↦ ?_⟩
    fin_cases k
    simp [Fin.sum_univ_two, a, lamInt, err2Net_relayBudget]
  have hset : relayFileSet err2Net a 0 = Finset.univ := by ext r; simp [a]
  have hunw_eq : ∀ f : Fin 2, unweightedRupaRates err2Net a 0 f = 1 := by
    intro f
    have hint : ∀ g ∈ relayFileSet err2Net a 0,
        ((∑ r ∈ relayFileSet err2Net a 0,
            Real.sqrt ((err2Net.userRate r * err2Net.serverRate r) /
              (err2Net.userRate r + err2Net.serverRate r))) /
          (err2Net.relayBudget 0 + ∑ r ∈ relayFileSet err2Net a 0, err2Net.serverRate r)) ^ 2 <
          userUpdateFactor (err2Net.userRate g) (err2Net.serverRate g) / err2Net.serverRate g := by
      intro g _
      rw [hset]
      simp only [Fin.sum_univ_two, err2Net_userRate, err2Net_serverRate, err2Net_relayBudget,
        userUpdateFactor_def]
      norm_num
    have hf : f ∈ relayFileSet err2Net a 0 := by simp [a]
    have hcf := unweightedRupaRates_eq_closed_form err2Net a 0 hint hf
    rw [hset] at hcf
    simp only [Fin.sum_univ_two, err2Net_userRate, err2Net_serverRate, err2Net_relayBudget] at hcf
    rw [hcf]
    norm_num
  have hufp : ∀ f : Fin 2, err2Net.userFileProb 0 f = err2Net.fileProb f := by
    intro f
    have hu_set : err2Net.userFiles 0 = Finset.univ := by ext r; simp [err2Net_owner]
    rw [err2Net.userFileProb_of_owner (f := f) (u := 0) rfl, hu_set]
    fin_cases f <;> simp [Fin.sum_univ_two, err2Net_fileProb] <;> norm_num
  have hobj_unw : err2Net.afocupObj x (unweightedRupaRates err2Net a) = 1 / 6 := by
    rw [err2Net.afocupObj_schemeOfAssign]
    simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_two, a,
      hunw_eq, err2Net_owner, hufp]
    simp [err2Net_relayPref, err2Net_fileProb, err2Net_userRate,
      err2Net_serverRate, pairFreshness_def]
    norm_num
  have hobj_int : err2Net.afocupObj x (fun k f ↦ (lamInt k f : ℝ)) = 9 / 40 := by
    rw [err2Net.afocupObj_schemeOfAssign]
    simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_two, a,
      lamInt, err2Net_owner, hufp]
    simp [err2Net_relayPref, err2Net_fileProb, err2Net_userRate,
      err2Net_serverRate, pairFreshness_def]
    norm_num
  refine ⟨hfeas, ?_⟩
  rw [hobj_unw, hobj_int]
  norm_num

/-- Two-relay, two-file symmetric network with uniform popularity and relay preferences. -/
def err3Net : CacheNetwork (Fin 2) (Fin 1) (Fin 2) where
  owner := fun _ ↦ 0
  owner_surj := fun u ↦ ⟨0, Subsingleton.elim _ u⟩
  relayCap := fun _ ↦ 2
  relayBudget := fun _ ↦ 2
  relayBudget_nonneg := fun _ ↦ by norm_num
  serverRate := fun _ ↦ 2
  serverRate_pos := fun _ ↦ by norm_num
  userRate := fun _ ↦ 2
  userRate_nonneg := fun _ ↦ by norm_num
  fileProb := fun _ ↦ 1 / 2
  fileProb_dist := uniform_fin2_dist
  fileProb_pos := fun _ ↦ by norm_num
  relayPref := fun _ _ ↦ 1 / 2
  relayPref_dist := fun _ ↦ uniform_fin2_dist

private lemma err3Net_owner (f : Fin 2) : err3Net.owner f = 0 := rfl
private lemma err3Net_relayBudget (k : Fin 2) : err3Net.relayBudget k = 2 := rfl
private lemma err3Net_serverRate (f : Fin 2) : err3Net.serverRate f = 2 := rfl
private lemma err3Net_userRate (f : Fin 2) : err3Net.userRate f = 2 := rfl
private lemma err3Net_fileProb (f : Fin 2) : err3Net.fileProb f = 1 / 2 := rfl
private lemma err3Net_relayPref (u : Fin 1) (k : Fin 2) : err3Net.relayPref u k = 1 / 2 := rfl

/-- The water-filling optimal freshness of file `0` at relay `0` depends on whether file `1` is
co-cached at relay `0` (`1/12` under `a₁ = (0, 0)` versus `1/8` under `a₂ = (0, 1)`, for both
`weightedRupaRates` and `unweightedRupaRates`), showing that the relaxed objective is nonlinear
in `x`. -/
theorem erratum3_freshness_coefficient_depends_on_scheme :
    let a₁ : Fin 2 → Fin 2 := fun _ ↦ 0
    let a₂ : Fin 2 → Fin 2 := fun f ↦ f
    let f₀ : Fin 2 := 0
    let u₀ : Fin 1 := 0
    let r₀ : Fin 2 := 0
    err3Net.relayPref u₀ r₀ *
        pairFreshness (err3Net.userRate f₀) (err3Net.serverRate f₀)
          (weightedRupaRates err3Net a₁ r₀ f₀) ≠
      err3Net.relayPref u₀ r₀ *
        pairFreshness (err3Net.userRate f₀) (err3Net.serverRate f₀)
          (weightedRupaRates err3Net a₂ r₀ f₀) ∧
    err3Net.relayPref u₀ r₀ *
        pairFreshness (err3Net.userRate f₀) (err3Net.serverRate f₀)
          (unweightedRupaRates err3Net a₁ r₀ f₀) ≠
      err3Net.relayPref u₀ r₀ *
        pairFreshness (err3Net.userRate f₀) (err3Net.serverRate f₀)
          (unweightedRupaRates err3Net a₂ r₀ f₀) := by
  dsimp only
  set a₁ : Fin 2 → Fin 2 := fun _ ↦ 0
  set a₂ : Fin 2 → Fin 2 := fun f ↦ f
  have hufp : ∀ f : Fin 2, err3Net.userFileProb 0 f = 1 / 2 := by
    intro f
    have hset : err3Net.userFiles 0 = Finset.univ := by ext r; simp [err3Net_owner]
    rw [err3Net.userFileProb_of_owner (f := f) (u := 0) rfl, hset]
    simp [err3Net_fileProb]
  have hp_unif : ∀ a : Fin 2 → Fin 2, ∀ g ∈ relayFileSet err3Net a 0,
      err3Net.relayPref (err3Net.owner g) 0 * err3Net.userFileProb (err3Net.owner g) g = 1 / 4 := by
    intro a g _
    simp [err3Net_owner, err3Net_relayPref, hufp]
    norm_num
  have hr₁ : weightedRupaRates err3Net a₁ 0 0 = 1 ∧ unweightedRupaRates err3Net a₁ 0 0 = 1 := by
    have hset : relayFileSet err3Net a₁ 0 = Finset.univ := by ext r; simp [a₁]
    have hint : ∀ g ∈ relayFileSet err3Net a₁ 0,
        ((∑ r ∈ relayFileSet err3Net a₁ 0,
            Real.sqrt ((err3Net.userRate r * err3Net.serverRate r) /
              (err3Net.userRate r + err3Net.serverRate r))) /
          (err3Net.relayBudget 0 + ∑ r ∈ relayFileSet err3Net a₁ 0, err3Net.serverRate r)) ^ 2 <
          userUpdateFactor (err3Net.userRate g) (err3Net.serverRate g) / err3Net.serverRate g := by
      intro g _
      rw [hset]
      simp only [Fin.sum_univ_two, err3Net_userRate, err3Net_serverRate, err3Net_relayBudget,
        userUpdateFactor_def]
      norm_num
    have hf0 : (0 : Fin 2) ∈ relayFileSet err3Net a₁ 0 := by simp [a₁]
    have hcf := theorem1_uniform_prob_interior_closed_form err3Net a₁ 0 (by norm_num)
      (hp_unif a₁) hint hf0
    rw [hset] at hcf
    simp only [Fin.sum_univ_two, err3Net_userRate, err3Net_serverRate, err3Net_relayBudget] at hcf
    refine ⟨?_, ?_⟩
    · rw [hcf.1]; norm_num
    · rw [hcf.2]; norm_num
  have hr₂ : weightedRupaRates err3Net a₂ 0 0 = 2 ∧ unweightedRupaRates err3Net a₂ 0 0 = 2 := by
    have hset : relayFileSet err3Net a₂ 0 = {0} := by
      ext r
      fin_cases r <;> simp [a₂]
    have hint : ∀ g ∈ relayFileSet err3Net a₂ 0,
        ((∑ r ∈ relayFileSet err3Net a₂ 0,
            Real.sqrt ((err3Net.userRate r * err3Net.serverRate r) /
              (err3Net.userRate r + err3Net.serverRate r))) /
          (err3Net.relayBudget 0 + ∑ r ∈ relayFileSet err3Net a₂ 0, err3Net.serverRate r)) ^ 2 <
          userUpdateFactor (err3Net.userRate g) (err3Net.serverRate g) / err3Net.serverRate g := by
      intro g hg
      rw [hset] at hg ⊢
      simp only [Finset.sum_singleton, err3Net_userRate, err3Net_serverRate, err3Net_relayBudget,
        userUpdateFactor_def]
      norm_num
    have hf0 : (0 : Fin 2) ∈ relayFileSet err3Net a₂ 0 := by simp [a₂]
    have hcf := theorem1_uniform_prob_interior_closed_form err3Net a₂ 0 (by norm_num)
      (hp_unif a₂) hint hf0
    rw [hset] at hcf
    simp only [Finset.sum_singleton, err3Net_userRate, err3Net_serverRate,
      err3Net_relayBudget] at hcf
    refine ⟨?_, ?_⟩
    · rw [hcf.1]; norm_num
    · rw [hcf.2]; norm_num
  rw [hr₁.1, hr₂.1, hr₁.2, hr₂.2]
  simp [err3Net_relayPref, err3Net_userRate, err3Net_serverRate, pairFreshness_def]
  norm_num

/-- Two-relay, two-file network with strictly positive parameters (`relayPref 0 = (9/10, 1/10)`,
`G = (2, 2)`, `C = (2, 2)`, `λ_u = λ_s = (2, 2)`). -/
def err4Net : CacheNetwork (Fin 2) (Fin 1) (Fin 2) where
  owner := fun _ ↦ 0
  owner_surj := fun u ↦ ⟨0, Subsingleton.elim _ u⟩
  relayCap := fun _ ↦ 2
  relayBudget := fun _ ↦ 2
  relayBudget_nonneg := fun _ ↦ by norm_num
  serverRate := fun _ ↦ 2
  serverRate_pos := fun _ ↦ by norm_num
  userRate := fun _ ↦ 2
  userRate_nonneg := fun _ ↦ by norm_num
  fileProb := fun _ ↦ 1 / 2
  fileProb_dist := uniform_fin2_dist
  fileProb_pos := fun _ ↦ by norm_num
  relayPref := fun _ k ↦ if k = 0 then 9 / 10 else 1 / 10
  relayPref_dist := fun _ ↦ skewed_relay_fin2_dist

private lemma err4Net_owner (f : Fin 2) : err4Net.owner f = 0 := rfl
private lemma err4Net_relayCap (k : Fin 2) : err4Net.relayCap k = 2 := rfl
private lemma err4Net_relayBudget (k : Fin 2) : err4Net.relayBudget k = 2 := rfl
private lemma err4Net_serverRate (f : Fin 2) : err4Net.serverRate f = 2 := rfl
private lemma err4Net_userRate (f : Fin 2) : err4Net.userRate f = 2 := rfl
private lemma err4Net_fileProb (f : Fin 2) : err4Net.fileProb f = 1 / 2 := rfl
private lemma err4Net_relayPref (u : Fin 1) (k : Fin 2) :
    err4Net.relayPref u k = if k = 0 then 9 / 10 else 1 / 10 := rfl

/-- Restricting compositions to strictly positive parts (`∀ k, 0 < c k`) on `err4Net` (where all
network parameters, budgets, and relay preferences `(9/10, 1/10)` are strictly positive) limits the
relaxed objective to at most `1/8`, whereas the capacity-feasible weak composition `c = (2, 0)`
assigns both files to relay `0` and achieves `3/20 > 1/8`. -/
theorem erratum4_strict_positive_composition_excludes_optimal :
    let cOpt : Fin 2 → ℕ := ![2, 0]
    let pId : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    IsFeasibleComposition err4Net.relayCap 2 cOpt ∧
    ∀ (p : Equiv.Perm (Fin 2)) (c : Fin 2 → ℕ),
      (∀ k : Fin 2, 0 < c k) →
      IsFeasibleComposition err4Net.relayCap 2 c →
      err4Net.afocupObj (err4Net.schemeOfAssign (sliceAssign p c))
          (weightedRupaRates err4Net (sliceAssign p c)) <
        err4Net.afocupObj (err4Net.schemeOfAssign (sliceAssign pId cOpt))
          (weightedRupaRates err4Net (sliceAssign pId cOpt)) := by
  dsimp only
  set cOpt : Fin 2 → ℕ := ![2, 0]
  set pId : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  have hcompOpt : IsFeasibleComposition err4Net.relayCap 2 cOpt := by
    rw [isFeasibleComposition_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [cOpt, err4Net_relayCap]
    · simp [Fin.sum_univ_two, cOpt]
  have hassignOpt : sliceAssign pId cOpt = fun _ ↦ 0 := by
    ext f
    fin_cases f <;> decide
  have hufp : ∀ f : Fin 2, err4Net.userFileProb 0 f = 1 / 2 := by
    intro f
    have hset : err4Net.userFiles 0 = Finset.univ := by ext r; simp [err4Net_owner]
    rw [err4Net.userFileProb_of_owner (f := f) (u := 0) rfl, hset]
    simp [err4Net_fileProb]
  have hopt_val :
      err4Net.afocupObj (err4Net.schemeOfAssign (sliceAssign pId cOpt))
        (weightedRupaRates err4Net (sliceAssign pId cOpt)) = 3 / 20 := by
    rw [hassignOpt]
    set a₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    have hset : relayFileSet err4Net a₀ 0 = Finset.univ := by ext r; simp [a₀]
    have hp_unif : ∀ g ∈ relayFileSet err4Net a₀ 0,
        err4Net.relayPref (err4Net.owner g) 0 *
          err4Net.userFileProb (err4Net.owner g) g = 9 / 20 := by
      intro g _
      simp [err4Net_owner, err4Net_relayPref, hufp]
      norm_num
    have hint : ∀ g ∈ relayFileSet err4Net a₀ 0,
        ((∑ r ∈ relayFileSet err4Net a₀ 0,
            Real.sqrt ((err4Net.userRate r * err4Net.serverRate r) /
              (err4Net.userRate r + err4Net.serverRate r))) /
          (err4Net.relayBudget 0 + ∑ r ∈ relayFileSet err4Net a₀ 0, err4Net.serverRate r)) ^ 2 <
          userUpdateFactor (err4Net.userRate g) (err4Net.serverRate g) / err4Net.serverRate g := by
      intro g _
      rw [hset]
      simp only [Fin.sum_univ_two, err4Net_userRate, err4Net_serverRate, err4Net_relayBudget,
        userUpdateFactor_def]
      norm_num
    have hr : ∀ f : Fin 2, weightedRupaRates err4Net a₀ 0 f = 1 := by
      intro f
      have hf : f ∈ relayFileSet err4Net a₀ 0 := by simp [a₀]
      have hcf := (theorem1_uniform_prob_interior_closed_form err4Net a₀ 0 (by norm_num)
        hp_unif hint hf).1
      rw [hset] at hcf
      simp only [Fin.sum_univ_two, err4Net_userRate, err4Net_serverRate,
        err4Net_relayBudget] at hcf
      rw [hcf]
      norm_num
    rw [err4Net.afocupObj_schemeOfAssign]
    simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_two, a₀, hr]
    simp [err4Net_owner, err4Net_relayPref, err4Net_userRate, err4Net_serverRate,
      pairFreshness_def, hufp]
    norm_num
  refine ⟨hcompOpt, fun p c hpos hcomp ↦ ?_⟩
  rw [hopt_val]
  rw [isFeasibleComposition_iff] at hcomp
  have hc0 : c 0 = 1 := by
    have hsum := hcomp.2
    simp only [Fin.sum_univ_two] at hsum
    have h0 := hpos 0
    have h1 := hpos 1
    omega
  have hc1 : c 1 = 1 := by
    have hsum := hcomp.2
    simp only [Fin.sum_univ_two] at hsum
    omega
  have hbound :
      err4Net.afocupObj (err4Net.schemeOfAssign (sliceAssign p c))
        (weightedRupaRates err4Net (sliceAssign p c)) ≤ 1 / 8 := by
    rw [err4Net.afocupObj_schemeOfAssign]
    simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, err4Net_owner, hufp]
    have hbud := (err4Net.isBudgetFeasibleRates_schemeOfAssign_iff (sliceAssign p c)
      (weightedRupaRates err4Net (sliceAssign p c))).mp
      (isBudgetFeasibleRates_weightedRupaRates err4Net (sliceAssign p c))
    have hpf_le : ∀ f : Fin 2,
        pairFreshness (err4Net.userRate f) (err4Net.serverRate f)
          (weightedRupaRates err4Net (sliceAssign p c) (sliceAssign p c f) f) ≤ 1 / 4 := by
      intro f
      let k := sliceAssign p c f
      have hr_le : weightedRupaRates err4Net (sliceAssign p c) k f ≤ 2 := by
        have hsum := hbud.2 k
        rw [err4Net_relayBudget] at hsum
        have hmem : f ∈ Finset.univ.filter (fun g : Fin 2 ↦ sliceAssign p c g = k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩
        exact le_trans (Finset.single_le_sum (fun g _ ↦ hbud.1 k g) hmem) hsum
      have hmono := mono_pairFreshness_relay (err4Net.userRate_nonneg f)
        (err4Net.serverRate_pos f) (hbud.1 k f) hr_le
      have hval2 : pairFreshness (err4Net.userRate f) (err4Net.serverRate f) 2 = 1 / 4 := by
        simp [err4Net_userRate, err4Net_serverRate, pairFreshness_def]
        norm_num
      linarith
    have hterm : ∀ f : Fin 2,
        err4Net.relayPref 0 (sliceAssign p c f) * (1 / 2) *
          pairFreshness (err4Net.userRate f) (err4Net.serverRate f)
            (weightedRupaRates err4Net (sliceAssign p c) (sliceAssign p c f) f) ≤
        if sliceAssign p c f = 0 then (9 / 80 : ℝ) else 1 / 80 := by
      intro f
      have hpf := hpf_le f
      rcases Fin.exists_fin_two.mp ⟨sliceAssign p c f, rfl⟩ with h0 | h1
      · rw [h0] at hpf ⊢
        simp only [↓reduceIte, err4Net_relayPref]
        linarith
      · rw [h1] at hpf ⊢
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, err4Net_relayPref]
        linarith
    have hsplit :
        ∑ f : Fin 2, (if sliceAssign p c f = 0 then (9 / 80 : ℝ) else 1 / 80) = 1 / 8 := by
      have hrewrite :
          ∀ f : Fin 2,
            (if sliceAssign p c f = 0 then (9 / 80 : ℝ) else 1 / 80) =
              1 / 80 + if sliceAssign p c f = 0 then (1 / 10 : ℝ) else 0 := by
        intro f
        split_ifs <;> norm_num
      simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
        sliceAssign_card_eq p hcomp.2 0, hc0, nsmul_eq_mul]
      norm_num
    exact (Finset.sum_le_sum fun f _ ↦ hterm f).trans (le_of_eq hsplit)
  linarith

end Counterexamples

end Papers.arxiv_2012_14323
