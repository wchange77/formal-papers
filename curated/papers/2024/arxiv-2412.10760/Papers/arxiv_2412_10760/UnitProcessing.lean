module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Berger, Arman Rouhani, Marc Schröder,
   "Fixed Order Scheduling with Deadlines", arXiv:2412.10760, https://arxiv.org/abs/2412.10760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10760.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Optimality of First-Fit for Unit Processing Times

This module formalizes Section 3.1 (`main.tex:238-322`) of Andre Berger, Arman Rouhani, and
Marc Schröder, *Fixed Order Scheduling with Deadlines* (`arXiv:2412.10760`): for unit
processing times (`P | r_j = r, p_j = 1, d_j, π* | m`), the First-Fit algorithm produces an
optimal schedule in `O(n^2)` time.

## Main definitions

* `Papers.arxiv_2412_10760.spot`: the position `s(j) = |{k ≤ j | τ(k) = τ(j)}|` of job `j` on
  its assigned machine.
* `Papers.arxiv_2412_10760.ffSteps`: total number of machine feasibility checks performed by
  the First-Fit scan across all `n` jobs (`∑ j, (ffSchedule I j + 1)`).

## Main results

* `ff_unit_loads_antitone` (Claim 1): for unit processing times,
  First-Fit machine loads are non-increasing (`L_0 ≥ L_1 ≥ ⋯`).
* `exists_optimal_agree_prefix_unit` (Claim 2): for every prefix `0..k-1`, there exists an
  optimal schedule agreeing with First-Fit on the first `k` jobs.
* `ff_optimal_unit` and `ff_solves_unit_optimally` (Theorem 1): First-Fit solves the unit
  processing time problem optimally (`FF(I) = OPT(I)`) using at most `n(n + 1)/2 ≤ n^2` machine
  checks.
-/

public section

namespace Papers.arxiv_2412_10760

/-- The spot `s(j) = |{k ∈ J | k ≤ j ∧ τ(k) = τ(j)}|` of job `j` on its assigned machine
(`main.tex:247`). -/
def spot {n : ℕ} {α : Type*} [DecidableEq α] (τ : Fin n → α) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => k ≤ j ∧ τ k = τ j)).card

/-- For unit processing times, the completion time of job `j` equals its spot. -/
theorem completionTime_eq_spot_of_unit {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} (hunit : ∀ j, I.p j = 1) (τ : Fin n → α) (j : Fin n) :
    completionTime I τ j = spot τ j := by
  rw [completionTime_eq_sum]
  unfold spot
  simp [hunit]

/-- For unit processing times, the prefix load equals the number of preceding jobs on `m`. -/
theorem prefixLoad_eq_card_of_unit {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} (hunit : ∀ j, I.p j = 1) (τ : Fin n → α) (j : Fin n) (m : α) :
    prefixLoad I τ j m = (Finset.univ.filter (fun k => k < j ∧ τ k = m)).card := by
  rw [prefixLoad_eq_sum]
  simp [hunit]

/-- For unit processing times, the load of machine `m` equals its job count. -/
theorem machineLoad_eq_card_of_unit {n : ℕ} {α : Type*} [DecidableEq α]
    {I : Instance n} (hunit : ∀ j, I.p j = 1) (τ : Fin n → α) (m : α) :
    machineLoad I τ m = (machineJobs τ m).card := by
  rw [machineLoad_eq_sum]
  simp [hunit]

/-! ### Claim 1: Non-increasing loads under First-Fit -/

private theorem ff_unit_prefixCount_antitone {n : ℕ} {I : Instance n}
    (hunit : ∀ j, I.p j = 1) :
    ∀ k ≤ n, Antitone (fun m =>
      (Finset.univ.filter (fun r : Fin n => r.val < k ∧ ffSchedule I r = m)).card) := by
  intro k hk
  induction k with
  | zero =>
    intro m₁ m₂ _
    simp
  | succ k ih =>
    have hk_lt : k < n := hk
    have ih' := ih (Nat.le_of_succ_le hk)
    let j₀ : Fin n := ⟨k, hk_lt⟩
    let m₀ : ℕ := ffSchedule I j₀
    have hstep : ∀ m,
        (Finset.univ.filter (fun r : Fin n => r.val < k + 1 ∧ ffSchedule I r = m)).card =
        (Finset.univ.filter (fun r : Fin n => r.val < k ∧ ffSchedule I r = m)).card +
          if m = m₀ then 1 else 0 := by
      intro m
      by_cases hm : m = m₀
      · subst hm
        have hnot : j₀ ∉ Finset.univ.filter (fun r : Fin n => r.val < k ∧ ffSchedule I r = m₀) := by
          simp [j₀]
        have heq : Finset.univ.filter (fun r : Fin n => r.val < k + 1 ∧ ffSchedule I r = m₀) =
            insert j₀ (Finset.univ.filter (fun r : Fin n => r.val < k ∧ ffSchedule I r = m₀)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]
          constructor
          · rintro ⟨hlt, hsched⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | heq'
            · exact Or.inr ⟨hlt', hsched⟩
            · exact Or.inl heq'
          · rintro (heq' | ⟨hlt', hsched⟩)
            · refine ⟨by omega, ?_⟩
              have hr : r = j₀ := Fin.ext heq'
              rw [hr]
            · exact ⟨Nat.lt_succ_of_lt hlt', hsched⟩
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp
      · simp only [hm, ↓reduceIte, add_zero]
        congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hsched⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | heq'
          · exact ⟨hlt', hsched⟩
          · have hr : r = j₀ := Fin.ext heq'
            rw [hr] at hsched
            exact absurd hsched.symm hm
        · rintro ⟨hlt', hsched⟩
          exact ⟨Nat.lt_succ_of_lt hlt', hsched⟩
    intro m₁ m₂ hle
    dsimp only
    rw [hstep m₁, hstep m₂]
    have hprev := ih' hle
    dsimp only at hprev
    by_cases hm₂ : m₂ = m₀
    · subst hm₂
      by_cases hm₁ : m₁ = m₀
      · subst hm₁; simp
      · have hlt : m₁ < m₀ := lt_of_le_of_ne hle hm₁
        have hfit := ffSchedule_fit I j₀
        have hmin := ffSchedule_minimal I j₀ hlt
        rw [prefixLoad_eq_card_of_unit hunit, hunit] at hfit hmin
        have hpl_eq : ∀ m,
            (Finset.univ.filter (fun r : Fin n => r < j₀ ∧ ffSchedule I r = m)).card =
            (Finset.univ.filter (fun r : Fin n => r.val < k ∧ ffSchedule I r = m)).card := by
          intro m; rfl
        rw [hpl_eq m₀] at hfit
        rw [hpl_eq m₁] at hmin
        simp only [hm₁, ↓reduceIte, add_zero]
        omega
    · simp only [hm₂, ↓reduceIte, add_zero]
      omega

/-- **Claim 1** (`\label{lm:sorted-loads}`, `main.tex:250-255`): for unit processing times,
applying the First-Fit algorithm yields non-increasing machine loads `L_0 ≥ L_1 ≥ ⋯`. -/
theorem ff_unit_loads_antitone {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1) :
    Antitone (machineLoad I (ffSchedule I)) := by
  intro m₁ m₂ hle
  rw [machineLoad_eq_card_of_unit hunit, machineLoad_eq_card_of_unit hunit]
  have h := ff_unit_prefixCount_antitone hunit n le_rfl hle
  have hconv : ∀ m, (machineJobs (ffSchedule I) m).card =
      (Finset.univ.filter (fun r : Fin n => r.val < n ∧ ffSchedule I r = m)).card := by
    intro m
    rw [machineJobs_eq_filter]
    congr 1
    ext r
    simp
  rw [hconv m₁, hconv m₂]
  exact h

/-- Prefix-load monotonicity for unit processing times: before every job `k`, First-Fit machine
loads are non-increasing in machine index. -/
theorem ff_unit_prefixLoad_antitone {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1)
    (k : Fin n) : Antitone (prefixLoad I (ffSchedule I) k) := by
  intro m₁ m₂ hle
  rw [prefixLoad_eq_card_of_unit hunit, prefixLoad_eq_card_of_unit hunit]
  exact ff_unit_prefixCount_antitone hunit k.val (le_of_lt k.isLt) hle

/-! ### Claim 2: Exchange argument for unit processing times -/

private theorem card_filter_le_split {n : ℕ} (j₀ j : Fin n) (P : Fin n → Prop) [DecidablePred P]
    (hle : j₀ ≤ j) :
    (Finset.univ.filter (fun x => x ≤ j ∧ P x)).card =
      (Finset.univ.filter (fun x => x < j₀ ∧ P x)).card +
      (Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ P x)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hxj, hP⟩
      rcases lt_or_ge x j₀ with hlt | hge
      · exact Or.inl ⟨hlt, hP⟩
      · exact Or.inr ⟨hge, hxj, hP⟩
    · rintro (⟨hlt, hP⟩ | ⟨_, hxj, hP⟩)
      · exact ⟨le_trans (le_of_lt hlt) hle, hP⟩
      · exact ⟨hxj, hP⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact not_lt_of_ge hx2.1 hx1.1

private theorem card_filter_le_split_strict {n : ℕ} (j₀ j : Fin n) (P : Fin n → Prop)
    [DecidablePred P] (hlt : j₀ < j) :
    (Finset.univ.filter (fun x => x ≤ j ∧ P x)).card =
      (Finset.univ.filter (fun x => x < j₀ ∧ P x)).card +
      (if P j₀ then 1 else 0) +
      (Finset.univ.filter (fun x => j₀ < x ∧ x ≤ j ∧ P x)).card := by
  rw [card_filter_le_split j₀ j P (le_of_lt hlt), add_assoc]
  congr 1
  by_cases hP : P j₀
  · simp only [hP, ↓reduceIte]
    have hnot : j₀ ∉ Finset.univ.filter (fun x => j₀ < x ∧ x ≤ j ∧ P x) := by simp
    have heq : Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ P x) =
        insert j₀ (Finset.univ.filter (fun x => j₀ < x ∧ x ≤ j ∧ P x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hge, hxj, hPx⟩
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨hgt, hxj, hPx⟩
      · rintro (rfl | ⟨hgt, hxj, hPx⟩)
        · exact ⟨le_rfl, le_of_lt hlt, hP⟩
        · exact ⟨le_of_lt hgt, hxj, hPx⟩
    rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
  · simp only [hP, ↓reduceIte, zero_add]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hge, hxj, hPx⟩
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact absurd hPx hP
      · exact ⟨hgt, hxj, hPx⟩
    · rintro ⟨hgt, hxj, hPx⟩
      exact ⟨le_of_lt hgt, hxj, hPx⟩

private theorem unit_exchange_step {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1)
    {τ : Fin n → ℕ} (hfeas : IsFeasibleSchedule I τ) (hopt : openMachineCount τ = opt I)
    {k : ℕ} (hk : k < n) (hagree : ∀ j : Fin n, j.val < k → τ j = ffSchedule I j) :
    ∃ τ' : Fin n → ℕ, IsFeasibleSchedule I τ' ∧ openMachineCount τ' = opt I ∧
      ∀ j : Fin n, j.val < k + 1 → τ' j = ffSchedule I j := by
  let j₀ : Fin n := ⟨k, hk⟩
  let m : ℕ := ffSchedule I j₀
  let m' : ℕ := τ j₀
  by_cases heq : m = m'
  · refine ⟨τ, hfeas, hopt, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq'
    · exact hagree j hlt
    · have hj_eq : j = j₀ := Fin.ext heq'
      rw [hj_eq]
      exact heq.symm
  have hne' : m' ≠ m := Ne.symm heq
  -- Show `m < m'` because `τ` agrees with `ffSchedule I` before `j₀`
  have hpl_eq : ∀ q, prefixLoad I τ j₀ q = prefixLoad I (ffSchedule I) j₀ q :=
    fun q => prefixLoad_congr I (fun x hx => hagree x hx) q
  have hm_lt : m < m' := by
    have hfit_m' : prefixLoad I (ffSchedule I) j₀ m' + I.p j₀ ≤ I.d j₀ := by
      rw [← hpl_eq m', ← completionTime_eq_prefixLoad_add]
      exact hfeas.le_deadline j₀
    by_contra hnot
    have hlt' : m' < m := lt_of_le_of_ne (Nat.not_lt.1 hnot) hne'
    have hrej := ffSchedule_minimal I j₀ hlt'
    omega
  -- Spots before `j₀`: `r` on `m` and `r'` on `m'`, with `r' ≤ r` by Claim 1
  let r : ℕ := (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m)).card
  let r' : ℕ := (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m')).card
  have hr_eq : r = prefixLoad I (ffSchedule I) j₀ m := by
    rw [← hpl_eq m, prefixLoad_eq_card_of_unit hunit]
  have hr'_eq : r' = prefixLoad I (ffSchedule I) j₀ m' := by
    rw [← hpl_eq m', prefixLoad_eq_card_of_unit hunit]
  have hr_le : r' ≤ r := by
    rw [hr_eq, hr'_eq]
    exact ff_unit_prefixLoad_antitone hunit j₀ (le_of_lt hm_lt)
  have hfit_j0 : r + 1 ≤ I.d j₀ := by
    have hfit := ffSchedule_fit I j₀
    rw [← hr_eq, hunit j₀] at hfit
    exact hfit
  have hfeas_spot : ∀ (σ : Fin n → ℕ), (∀ j, spot σ j ≤ I.d j) → IsFeasibleSchedule I σ := by
    intro σ h
    rw [isFeasibleSchedule_iff]
    intro j
    rw [completionTime_eq_spot_of_unit hunit]
    exact h j
  have hspot_τ : ∀ j, spot τ j ≤ I.d j := by
    intro j
    rw [← completionTime_eq_spot_of_unit hunit]
    exact hfeas.le_deadline j
  have hopt_of_le : ∀ (σ : Fin n → ℕ), IsFeasibleSchedule I σ →
      openMachineCount σ ≤ openMachineCount τ → openMachineCount σ = opt I := by
    intro σ hσ hle
    have hge := opt_le_openMachineCount hσ
    omega
  -- Split into `r = r'` vs `r' < r`
  rcases eq_or_lt_of_le hr_le with hreq | hrlt
  · -- Case `s = s*` (`r' = r`): swap `m` and `m'` on all jobs `≥ j₀`
    let τ' : Fin n → ℕ := fun x =>
      if x < j₀ then τ x
      else if τ x = m then m'
      else if τ x = m' then m
      else τ x
    have hτ'_lt : ∀ x, x < j₀ → τ' x = τ x := fun x hx => by simp only [τ', hx, ↓reduceIte]
    have hτ'_j0 : τ' j₀ = m := by
      change (if j₀ < j₀ then τ j₀ else if m' = m then m' else if m' = m' then m else m') = m
      simp only [lt_irrefl, hne', ↓reduceIte]
    have hagree' : ∀ j : Fin n, j.val < k + 1 → τ' j = ffSchedule I j := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq'
      · rw [hτ'_lt j hlt]
        exact hagree j hlt
      · have hj_eq : j = j₀ := Fin.ext heq'
        rw [hj_eq, hτ'_j0]
    have hfeas' : IsFeasibleSchedule I τ' := by
      refine hfeas_spot τ' fun j => ?_
      rcases lt_trichotomy j j₀ with hlt | rfl | hgt
      · have hsame : spot τ' j = spot τ j := by
          unfold spot
          rw [hτ'_lt j hlt]
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hxj, hx⟩ => ⟨hxj, by rwa [hτ'_lt x (lt_of_le_of_lt hxj hlt)] at hx⟩,
            fun ⟨hxj, hx⟩ => ⟨hxj, by rwa [hτ'_lt x (lt_of_le_of_lt hxj hlt)]⟩⟩
        rw [hsame]
        exact hspot_τ j
      · have hsp : spot τ' j₀ = r + 1 := by
          unfold spot
          rw [hτ'_j0]
          have heq_s : Finset.univ.filter (fun x : Fin n => x ≤ j₀ ∧ τ' x = m) =
              insert j₀ (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hxle, hxm⟩
              rcases eq_or_lt_of_le hxle with rfl | hxlt
              · exact Or.inl rfl
              · rw [hτ'_lt x hxlt] at hxm
                exact Or.inr ⟨hxlt, hxm⟩
            · rintro (rfl | ⟨hxlt, hxm⟩)
              · exact ⟨le_rfl, hτ'_j0⟩
              · exact ⟨le_of_lt hxlt, by rw [hτ'_lt x hxlt]; exact hxm⟩
          rw [heq_s, Finset.card_insert_of_notMem (by simp)]
        rw [hsp]
        exact hfit_j0
      · have hpre_eq : ∀ q,
            (Finset.univ.filter (fun x => x < j₀ ∧ τ' x = q)).card =
            (Finset.univ.filter (fun x => x < j₀ ∧ τ x = q)).card := by
          intro q; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [hτ'_lt x hx] at h⟩,
            fun ⟨hx, h⟩ => ⟨hx, by rwa [hτ'_lt x hx]⟩⟩
        have hsp_eq : spot τ' j = spot τ j := by
          unfold spot
          rw [card_filter_le_split j₀ j (fun x => τ' x = τ' j) (le_of_lt hgt),
            card_filter_le_split j₀ j (fun x => τ x = τ j) (le_of_lt hgt)]
          by_cases hjm : τ j = m
          · have hτ'j : τ' j = m' := by
              simp only [τ', not_lt_of_gt hgt, hjm, ↓reduceIte]
            rw [hτ'j, hjm, hpre_eq m']
            have h2 : Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ τ' x = m') =
                Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ τ x = m) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hge, hle, hx⟩
                refine ⟨hge, hle, ?_⟩
                simp only [τ', not_lt_of_ge hge, ↓reduceIte] at hx
                split_ifs at hx with h1 h2
                · exact h1
                · exact absurd hx heq
                · exact absurd hx h2
              · rintro ⟨hge, hle, hx⟩
                refine ⟨hge, hle, ?_⟩
                simp only [τ', not_lt_of_ge hge, hx, ↓reduceIte]
            rw [h2]
            change r' + _ = r + _
            rw [hreq]
          · by_cases hjm' : τ j = m'
            · have hτ'j : τ' j = m := by
                simp only [τ', not_lt_of_gt hgt, hjm', hne', ↓reduceIte]
              rw [hτ'j, hjm', hpre_eq m]
              have h2 : Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ τ' x = m) =
                  Finset.univ.filter (fun x => j₀ ≤ x ∧ x ≤ j ∧ τ x = m') := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hge, hle, hx⟩
                  refine ⟨hge, hle, ?_⟩
                  simp only [τ', not_lt_of_ge hge, ↓reduceIte] at hx
                  split_ifs at hx with h1 h2
                  · exact absurd hx hne'
                  · exact h2
                  · exact absurd hx h1
                · rintro ⟨hge, hle, hx⟩
                  refine ⟨hge, hle, ?_⟩
                  simp only [τ', not_lt_of_ge hge, hx, hne', ↓reduceIte]
              rw [h2]
              change r + _ = r' + _
              rw [hreq]
            · have hτ'j : τ' j = τ j := by
                simp only [τ', not_lt_of_gt hgt, hjm, hjm', ↓reduceIte]
              rw [hτ'j, hpre_eq (τ j)]
              congr 1; congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hge, hle, hx⟩
                refine ⟨hge, hle, ?_⟩
                simp only [τ', not_lt_of_ge hge, ↓reduceIte] at hx
                split_ifs at hx with h1 h2
                · exact absurd hx.symm hjm'
                · exact absurd hx.symm hjm
                · exact hx
              · rintro ⟨hge, hle, hx⟩
                refine ⟨hge, hle, ?_⟩
                simp only [τ', not_lt_of_ge hge, hx, hjm, hjm', ↓reduceIte]
        rw [hsp_eq]
        exact hspot_τ j
    have hcnt' : openMachineCount τ' ≤ openMachineCount τ := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · have hglob : τ' = Equiv.swap m m' ∘ τ := by
          funext x
          by_cases hlt : x < j₀
          · have hnm : τ x ≠ m := by
              intro hxm
              have : 0 < r := Finset.card_pos.2
                ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hxm⟩⟩
              omega
            have hnm' : τ x ≠ m' := by
              intro hxm'
              have : 0 < r' := Finset.card_pos.2
                ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hxm'⟩⟩
              omega
            rw [hτ'_lt x hlt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hnm hnm']
          · simp only [τ', hlt, ↓reduceIte, Function.comp_apply]
            by_cases h1 : τ x = m
            · simp [h1]
            · by_cases h2 : τ x = m'
              · simp [h2, hne']
              · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hglob, openMachineCount_comp_injective τ (Equiv.swap m m').injective]
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hrpos
        have hm_open : m ∈ openMachines τ :=
          mem_openMachines.2 ⟨x₀, (Finset.mem_filter.1 hx₀).2.2⟩
        have hm'_open : m' ∈ openMachines τ := mem_openMachines.2 ⟨j₀, rfl⟩
        refine openMachineCount_le_of_subset fun q hq => ?_
        rcases mem_openMachines.1 hq with ⟨x, rfl⟩
        dsimp only [τ']
        split_ifs
        · exact mem_openMachines.2 ⟨x, rfl⟩
        · exact hm'_open
        · exact hm_open
        · exact mem_openMachines.2 ⟨x, rfl⟩
    exact ⟨τ', hfeas', hopt_of_le τ' hfeas' hcnt', hagree'⟩
  · -- Case `s* < s` (`r' < r`): both `m` and `m'` are already open in `τ`
    have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hrlt
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hrpos
    have hm_open : m ∈ openMachines τ :=
      mem_openMachines.2 ⟨x₀, (Finset.mem_filter.1 hx₀).2.2⟩
    have hm'_open : m' ∈ openMachines τ := mem_openMachines.2 ⟨j₀, rfl⟩
    let Bm : Finset (Fin n) := Finset.univ.filter (fun x => j₀ < x ∧ τ x = m)
    let Bm' : Finset (Fin n) := Finset.univ.filter (fun x => j₀ < x ∧ τ x = m')
    rcases Bm.eq_empty_or_nonempty with hBm_empty | hBm_ne
    · -- No job at spot `s` of `m`: simply relocate `j₀` to `m`
      let τ' : Fin n → ℕ := fun x => if x = j₀ then m else τ x
      have hagree' : ∀ j : Fin n, j.val < k + 1 → τ' j = ffSchedule I j := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq'
        · have hne : j ≠ j₀ := ne_of_lt hlt
          simp only [τ', hne, ↓reduceIte]
          exact hagree j hlt
        · have hj_eq : j = j₀ := Fin.ext heq'
          subst hj_eq
          simp [τ', m]
      have hfeas' : IsFeasibleSchedule I τ' := by
        refine hfeas_spot τ' fun j => ?_
        by_cases hj0 : j = j₀
        · subst hj0
          have hsp : spot τ' j₀ = r + 1 := by
            unfold spot
            have hτ'j0 : τ' j₀ = m := by simp [τ']
            rw [hτ'j0]
            have heq_s : Finset.univ.filter (fun x : Fin n => x ≤ j₀ ∧ τ' x = m) =
                insert j₀ (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m)) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hle, hx⟩
                rcases eq_or_lt_of_le hle with rfl | hlt
                · exact Or.inl rfl
                · simp only [τ', ne_of_lt hlt, ↓reduceIte] at hx
                  exact Or.inr ⟨hlt, hx⟩
              · rintro (rfl | ⟨hlt, hx⟩)
                · exact ⟨le_rfl, hτ'j0⟩
                · exact ⟨le_of_lt hlt, by simp only [τ', ne_of_lt hlt, ↓reduceIte, hx]⟩
            rw [heq_s, Finset.card_insert_of_notMem (by simp)]
          rw [hsp]
          exact hfit_j0
        · refine le_trans ?_ (hspot_τ j)
          unfold spot
          have hτ'j : τ' j = τ j := by simp only [τ', hj0, ↓reduceIte]
          rw [hτ'j]
          refine Finset.card_le_card ?_
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨hxle, hxeq⟩
          refine ⟨hxle, ?_⟩
          by_cases hx0 : x = j₀
          · subst hx0
            simp only [τ', ↓reduceIte] at hxeq
            have hlt : j₀ < j := lt_of_le_of_ne hxle (Ne.symm hj0)
            have hmem : j ∈ Bm := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hxeq.symm⟩
            rw [hBm_empty] at hmem
            exact absurd hmem (Finset.notMem_empty j)
          · simp only [τ', hx0, ↓reduceIte] at hxeq
            exact hxeq
      have hcnt' : openMachineCount τ' ≤ openMachineCount τ := by
        refine openMachineCount_le_of_subset fun q hq => ?_
        rcases mem_openMachines.1 hq with ⟨x, rfl⟩
        dsimp only [τ']
        split_ifs
        · exact hm_open
        · exact mem_openMachines.2 ⟨x, rfl⟩
      exact ⟨τ', hfeas', hopt_of_le τ' hfeas' hcnt', hagree'⟩
    · -- `Bm` is nonempty: let `k' = min Bm` (job at spot `s` on `m`)
      let k' : Fin n := Bm.min' hBm_ne
      have hk'_mem : k' ∈ Bm := Finset.min'_mem Bm hBm_ne
      have hk'_gt : j₀ < k' := (Finset.mem_filter.1 hk'_mem).2.1
      have hk'_eq : τ k' = m := (Finset.mem_filter.1 hk'_mem).2.2
      have hk'_min : ∀ x ∈ Bm, k' ≤ x := fun x hx => Finset.min'_le Bm x hx
      have hk'_spot : spot τ k' = r + 1 := by
        unfold spot
        rw [hk'_eq, card_filter_le_split_strict j₀ k' (fun x => τ x = m) hk'_gt]
        have hnot0 : ¬ τ j₀ = m := hne'
        have hmid : Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ k' ∧ τ x = m) = {k'} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hgt, hle, hxm⟩
            have hge := hk'_min x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hxm⟩)
            exact le_antisymm hle hge
          · rintro rfl
            exact ⟨hk'_gt, le_rfl, hk'_eq⟩
        simp only [hnot0, ↓reduceIte, hmid, Finset.card_singleton]
        omega
      let Up : Finset (Fin n) := Bm'.filter (fun x => x < k')
      rcases le_or_gt Up.card (r - r') with hcase1 | hcase2
      · -- Case (I): `|Up| ≤ s - s*`: swap `j₀` and `k'`
        let τ' : Fin n → ℕ := fun x =>
          if x = j₀ then m else if x = k' then m' else τ x
        have hagree' : ∀ j : Fin n, j.val < k + 1 → τ' j = ffSchedule I j := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq'
          · have h1 : j ≠ j₀ := ne_of_lt hlt
            have h2 : j ≠ k' := ne_of_lt (lt_trans hlt hk'_gt)
            simp only [τ', h1, h2, ↓reduceIte]
            exact hagree j hlt
          · have hj_eq : j = j₀ := Fin.ext heq'
            subst hj_eq
            simp [τ', m]
        have hfeas' : IsFeasibleSchedule I τ' := by
          refine hfeas_spot τ' fun j => ?_
          by_cases hj0 : j = j₀
          · subst hj0
            have hsp : spot τ' j₀ = r + 1 := by
              unfold spot
              have hτ'j0 : τ' j₀ = m := by simp [τ']
              rw [hτ'j0]
              have heq_s : Finset.univ.filter (fun x : Fin n => x ≤ j₀ ∧ τ' x = m) =
                  insert j₀ (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hle, hx⟩
                  rcases eq_or_lt_of_le hle with rfl | hlt
                  · exact Or.inl rfl
                  · have hne1 : x ≠ j₀ := ne_of_lt hlt
                    have hne2 : x ≠ k' := ne_of_lt (lt_trans hlt hk'_gt)
                    simp only [τ', hne1, hne2, ↓reduceIte] at hx
                    exact Or.inr ⟨hlt, hx⟩
                · rintro (rfl | ⟨hlt, hx⟩)
                  · exact ⟨le_rfl, hτ'j0⟩
                  · have hne1 : x ≠ j₀ := ne_of_lt hlt
                    have hne2 : x ≠ k' := ne_of_lt (lt_trans hlt hk'_gt)
                    exact ⟨le_of_lt hlt, by simp only [τ', hne1, hne2, ↓reduceIte, hx]⟩
              rw [heq_s, Finset.card_insert_of_notMem (by simp)]
            rw [hsp]
            exact hfit_j0
          · by_cases hjk' : j = k'
            · subst hjk'
              have hτ'k' : τ' k' = m' := by
                simp only [τ', ne_of_gt hk'_gt, ↓reduceIte]
              have hsp : spot τ' k' = r' + Up.card + 1 := by
                unfold spot
                rw [hτ'k', card_filter_le_split_strict j₀ k' (fun x => τ' x = m') hk'_gt]
                have h1 : (Finset.univ.filter (fun x => x < j₀ ∧ τ' x = m')).card = r' := by
                  congr 1; ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun ⟨hx, h⟩ => ⟨hx, by
                      simp only [τ', ne_of_lt hx, ne_of_lt (lt_trans hx hk'_gt), ↓reduceIte] at h
                      exact h⟩,
                    fun ⟨hx, h⟩ => ⟨hx, by
                      simp only [τ', ne_of_lt hx, ne_of_lt (lt_trans hx hk'_gt), ↓reduceIte, h]⟩⟩
                have h2 : ¬ τ' j₀ = m' := by simp [τ', heq]
                have h3 : Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ k' ∧ τ' x = m') =
                    insert k' Up := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Up, Bm']
                  constructor
                  · rintro ⟨hgt, hle, hx⟩
                    rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact Or.inl rfl
                    · simp only [τ', ne_of_gt hgt, ne_of_lt hlt, ↓reduceIte] at hx
                      exact Or.inr ⟨⟨hgt, hx⟩, hlt⟩
                  · rintro (rfl | ⟨⟨hgt, hx⟩, hlt⟩)
                    · exact ⟨hk'_gt, le_rfl, hτ'k'⟩
                    · exact ⟨hgt, le_of_lt hlt,
                        by simp only [τ', ne_of_gt hgt, ne_of_lt hlt, ↓reduceIte, hx]⟩
                have hnot : k' ∉ Up := by simp [Up]
                simp only [h1, h2, ↓reduceIte, add_zero, h3, Finset.card_insert_of_notMem hnot]
                omega
              have hdk' := hspot_τ k'
              rw [hk'_spot] at hdk'
              rw [hsp]
              omega
            · -- `j ≠ j₀` and `j ≠ k'`
              refine le_trans ?_ (hspot_τ j)
              unfold spot
              have hτ'j : τ' j = τ j := by simp only [τ', hj0, hjk', ↓reduceIte]
              rw [hτ'j]
              rcases lt_or_gt_of_ne hj0 with hjlt | hjgt
              · have heq_s : Finset.univ.filter (fun x => x ≤ j ∧ τ' x = τ j) =
                    Finset.univ.filter (fun x => x ≤ j ∧ τ x = τ j) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun ⟨hxle, hx⟩ => ⟨hxle, by
                      have h1 : x ≠ j₀ := ne_of_lt (lt_of_le_of_lt hxle hjlt)
                      have h2 : x ≠ k' := ne_of_lt (lt_trans (lt_of_le_of_lt hxle hjlt) hk'_gt)
                      simp only [τ', h1, h2, ↓reduceIte] at hx
                      exact hx⟩,
                    fun ⟨hxle, hx⟩ => ⟨hxle, by
                      have h1 : x ≠ j₀ := ne_of_lt (lt_of_le_of_lt hxle hjlt)
                      have h2 : x ≠ k' := ne_of_lt (lt_trans (lt_of_le_of_lt hxle hjlt) hk'_gt)
                      simp only [τ', h1, h2, ↓reduceIte, hx]⟩⟩
                rw [heq_s]
              · by_cases hjm : τ j = m
                · have hk'lt : k' < j := lt_of_le_of_ne
                    (hk'_min j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjgt, hjm⟩)) (Ne.symm hjk')
                  rw [hjm]
                  have h1 : Finset.univ.filter (fun x => x ≤ j ∧ τ' x = m) =
                      insert j₀ ((Finset.univ.filter (fun x => x ≤ j ∧ τ x = m)).erase k') := by
                    ext x
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_erase]
                    constructor
                    · rintro ⟨hxle, hx⟩
                      by_cases hx0 : x = j₀
                      · exact Or.inl hx0
                      · by_cases hxk' : x = k'
                        · subst hxk'
                          simp only [τ', ne_of_gt hk'_gt, ↓reduceIte] at hx
                          exact absurd hx hne'
                        · simp only [τ', hx0, hxk', ↓reduceIte] at hx
                          exact Or.inr ⟨hxk', hxle, hx⟩
                    · rintro (rfl | ⟨hxk', hxle, hx⟩)
                      · exact ⟨le_of_lt hjgt, by simp [τ']⟩
                      · have hx0 : x ≠ j₀ := fun h => by subst h; exact hne' hx
                        exact ⟨hxle, by simp only [τ', hx0, hxk', ↓reduceIte, hx]⟩
                  have hk'_in : k' ∈ Finset.univ.filter (fun x => x ≤ j ∧ τ x = m) :=
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_lt hk'lt, hk'_eq⟩
                  have hj0_not : j₀ ∉ (Finset.univ.filter (fun x => x ≤ j ∧ τ x = m)).erase k' := by
                    simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ,
                      true_and, not_and]
                    exact fun _ _ => hne'
                  rw [h1, Finset.card_insert_of_notMem hj0_not, Finset.card_erase_of_mem hk'_in]
                  have hpos : 0 < (Finset.univ.filter (fun x => x ≤ j ∧ τ x = m)).card :=
                    Finset.card_pos.2 ⟨k', hk'_in⟩
                  omega
                · by_cases hjm' : τ j = m'
                  · rw [hjm']
                    rcases lt_or_gt_of_ne hjk' with hjltk' | hjgtk'
                    · refine Finset.card_le_card ?_
                      intro x hx
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                      rcases hx with ⟨hxle, hx⟩
                      have hxk' : x ≠ k' := ne_of_lt (lt_of_le_of_lt hxle hjltk')
                      by_cases hx0 : x = j₀
                      · subst hx0; simp only [τ', ↓reduceIte] at hx; exact absurd hx heq
                      · simp only [τ', hx0, hxk', ↓reduceIte] at hx
                        exact ⟨hxle, hx⟩
                    · have h1 : Finset.univ.filter (fun x => x ≤ j ∧ τ' x = m') =
                          insert k' ((Finset.univ.filter
                            (fun x => x ≤ j ∧ τ x = m')).erase j₀) := by
                        ext x
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                          Finset.mem_erase]
                        constructor
                        · rintro ⟨hxle, hx⟩
                          by_cases hxk' : x = k'
                          · exact Or.inl hxk'
                          · by_cases hx0 : x = j₀
                            · subst hx0; simp only [τ', ↓reduceIte] at hx; exact absurd hx heq
                            · simp only [τ', hx0, hxk', ↓reduceIte] at hx
                              exact Or.inr ⟨hx0, hxle, hx⟩
                        · rintro (rfl | ⟨hx0, hxle, hx⟩)
                          · exact ⟨le_of_lt hjgtk', by simp only [τ', ne_of_gt hk'_gt, ↓reduceIte]⟩
                          · have hxk' : x ≠ k' := fun h => by
                              subst h; exact heq (hk'_eq.symm.trans hx)
                            exact ⟨hxle, by simp only [τ', hx0, hxk', ↓reduceIte, hx]⟩
                      have hj0_in : j₀ ∈ Finset.univ.filter (fun x => x ≤ j ∧ τ x = m') :=
                        Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_lt hjgt, rfl⟩
                      have hk'_not :
                          k' ∉ (Finset.univ.filter (fun x => x ≤ j ∧ τ x = m')).erase j₀ := by
                        simp [hk'_eq, heq]
                      rw [h1, Finset.card_insert_of_notMem hk'_not, Finset.card_erase_of_mem hj0_in]
                      have hpos : 0 < (Finset.univ.filter (fun x => x ≤ j ∧ τ x = m')).card :=
                        Finset.card_pos.2 ⟨j₀, hj0_in⟩
                      omega
                  · have heq_s : Finset.univ.filter (fun x => x ≤ j ∧ τ' x = τ j) =
                        Finset.univ.filter (fun x => x ≤ j ∧ τ x = τ j) := by
                      ext x
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨hxle, hx⟩
                        refine ⟨hxle, ?_⟩
                        dsimp only [τ'] at hx
                        split_ifs at hx with h1 h2
                        · exact absurd hx.symm hjm
                        · exact absurd hx.symm hjm'
                        · exact hx
                      · rintro ⟨hxle, hx⟩
                        refine ⟨hxle, ?_⟩
                        have h1 : x ≠ j₀ := fun h => by subst h; exact hjm' hx.symm
                        have h2 : x ≠ k' := fun h => by
                          subst h; exact hjm (hk'_eq.symm.trans hx).symm
                        simp only [τ', h1, h2, ↓reduceIte, hx]
                    rw [heq_s]
        have hcnt' : openMachineCount τ' ≤ openMachineCount τ := by
          refine openMachineCount_le_of_subset fun q hq => ?_
          rcases mem_openMachines.1 hq with ⟨x, rfl⟩
          dsimp only [τ']
          split_ifs
          · exact hm_open
          · exact hm'_open
          · exact mem_openMachines.2 ⟨x, rfl⟩
        exact ⟨τ', hfeas', hopt_of_le τ' hfeas' hcnt', hagree'⟩
      · -- Case (II): `|Up| > r - r'`: take first `r - r'` jobs of `Up` as `Up1`
        let e : Fin Up.card ↪o Fin n := Up.orderEmbOfFin rfl
        let Up1 : Finset (Fin n) :=
          (Finset.univ.filter (fun idx : Fin Up.card => idx.val < r - r')).image e
        have hUp1_sub_Up : Up1 ⊆ Up := by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨idx, _, rfl⟩
          exact Finset.orderEmbOfFin_mem Up rfl idx
        have hUp1_card : Up1.card = r - r' := by
          rw [Finset.card_image_of_injective _ e.injective]
          let f : Fin (r - r') ↪ Fin Up.card :=
            ⟨fun i => ⟨i.val, lt_trans i.isLt hcase2⟩, fun a b h => Fin.ext (by simpa using h)⟩
          have hf : Finset.univ.filter (fun idx : Fin Up.card => idx.val < r - r') =
              Finset.univ.map f := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
            exact ⟨fun h => ⟨⟨idx.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
          rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hUp1_lt_k' : ∀ x ∈ Up1, x < k' := fun x hx =>
          (Finset.mem_filter.1 (hUp1_sub_Up hx)).2
        have hUp1_mem_Bm' : ∀ x ∈ Up1, x ∈ Bm' := fun x hx =>
          (Finset.mem_filter.1 (hUp1_sub_Up hx)).1
        have hUp1_lt_rest : ∀ x ∈ Up1, ∀ y ∈ Bm', y ∉ Up1 → x < y := by
          intro x hx y hy hy_not
          by_cases hyUp : y ∈ Up
          · have hy_range : y ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]; exact hyUp
            rcases Finset.mem_image.1 hx with ⟨ix, hix, rfl⟩
            rcases hy_range with ⟨iy, rfl⟩
            have hix_lt : ix.val < r - r' := (Finset.mem_filter.1 hix).2
            have hiy_ge : r - r' ≤ iy.val := by
              by_contra hlt
              exact hy_not (Finset.mem_image.2 ⟨iy, Finset.mem_filter.2
                ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩, rfl⟩)
            exact e.strictMono (Fin.lt_def.2 (lt_of_lt_of_le hix_lt hiy_ge))
          · have hge : k' ≤ y := by
              by_contra hlt
              exact hyUp (Finset.mem_filter.2 ⟨hy, Nat.lt_of_not_ge hlt⟩)
            exact lt_of_lt_of_le (hUp1_lt_k' x hx) hge
        -- Define `τ'`: `j₀ ↦ m`, `Bm ↦ m'`, `Up1 ↦ m'`, `Bm' \ Up1 ↦ m`
        let τ' : Fin n → ℕ := fun x =>
          if x < j₀ then τ x
          else if x = j₀ then m
          else if τ x = m then m'
          else if τ x = m' then (if x ∈ Up1 then m' else m)
          else τ x
        have hτ'_lt : ∀ x, x < j₀ → τ' x = τ x := fun x hx => by simp only [τ', hx, ↓reduceIte]
        have hτ'_j0 : τ' j₀ = m := by simp [τ']
        have hagree' : ∀ j : Fin n, j.val < k + 1 → τ' j = ffSchedule I j := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq'
          · rw [hτ'_lt j hlt]
            exact hagree j hlt
          · have hj_eq : j = j₀ := Fin.ext heq'
            rw [hj_eq, hτ'_j0]
        have hfeas' : IsFeasibleSchedule I τ' := by
          refine hfeas_spot τ' fun j => ?_
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · have hsame : spot τ' j = spot τ j := by
              unfold spot
              rw [hτ'_lt j hlt]
              congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hxle, hx⟩ => ⟨hxle, by rwa [hτ'_lt x (lt_of_le_of_lt hxle hlt)] at hx⟩,
                fun ⟨hxle, hx⟩ => ⟨hxle, by rwa [hτ'_lt x (lt_of_le_of_lt hxle hlt)]⟩⟩
            rw [hsame]
            exact hspot_τ j
          · have hsp : spot τ' j₀ = r + 1 := by
              unfold spot
              rw [hτ'_j0]
              have heq_s : Finset.univ.filter (fun x : Fin n => x ≤ j₀ ∧ τ' x = m) =
                  insert j₀ (Finset.univ.filter (fun x : Fin n => x < j₀ ∧ τ x = m)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hle, hx⟩
                  rcases eq_or_lt_of_le hle with rfl | hxlt
                  · exact Or.inl rfl
                  · rw [hτ'_lt x hxlt] at hx
                    exact Or.inr ⟨hxlt, hx⟩
                · rintro (rfl | ⟨hxlt, hx⟩)
                  · exact ⟨le_rfl, hτ'_j0⟩
                  · exact ⟨le_of_lt hxlt, by rw [hτ'_lt x hxlt]; exact hx⟩
              rw [heq_s, Finset.card_insert_of_notMem (by simp)]
            rw [hsp]
            exact hfit_j0
          · have hpre_eq : ∀ q,
                (Finset.univ.filter (fun x => x < j₀ ∧ τ' x = q)).card =
                (Finset.univ.filter (fun x => x < j₀ ∧ τ x = q)).card := by
              intro q; congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [hτ'_lt x hx] at h⟩,
                fun ⟨hx, h⟩ => ⟨hx, by rwa [hτ'_lt x hx]⟩⟩
            by_cases hjm : τ j = m
            · have hk'le : k' ≤ j := hk'_min j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hjm⟩)
              have hτ'j : τ' j = m' := by
                simp only [τ', not_lt_of_gt hgt, ne_of_gt hgt, hjm, ↓reduceIte]
              have hsp : spot τ' j = spot τ j := by
                unfold spot
                rw [hτ'j, hjm,
                  card_filter_le_split_strict j₀ j (fun x => τ' x = m') hgt,
                  card_filter_le_split_strict j₀ j (fun x => τ x = m) hgt,
                  hpre_eq m']
                have hj0_1 : ¬ τ' j₀ = m' := by rw [hτ'_j0]; exact heq
                have hj0_2 : ¬ τ j₀ = m := hne'
                simp only [hj0_1, hj0_2, ↓reduceIte, add_zero]
                have htail : Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ j ∧ τ' x = m') =
                    Up1 ∪ Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ j ∧ τ x = m) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨hxgt, hxle, hx⟩
                    simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, ↓reduceIte] at hx
                    split_ifs at hx with h1 h2 h3
                    · exact Or.inr ⟨hxgt, hxle, h1⟩
                    · exact Or.inl h3
                    · exact absurd hx heq
                    · exact absurd hx h2
                  · rintro (hx1 | ⟨hxgt, hxle, hx⟩)
                    · have hmem := hUp1_mem_Bm' x hx1
                      have hxgt := (Finset.mem_filter.1 hmem).2.1
                      have hxm' := (Finset.mem_filter.1 hmem).2.2
                      have hxle : x ≤ j := le_trans (le_of_lt (hUp1_lt_k' x hx1)) hk'le
                      refine ⟨hxgt, hxle, ?_⟩
                      simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, hxm', hne', hx1, ↓reduceIte]
                    · refine ⟨hxgt, hxle, ?_⟩
                      simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, hx, ↓reduceIte]
                have hdisj : Disjoint Up1
                    (Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ j ∧ τ x = m)) := by
                  rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  have hxm' := (Finset.mem_filter.1 (hUp1_mem_Bm' x hx1)).2.2
                  have hxm := (Finset.mem_filter.1 hx2).2.2.2
                  exact heq (hxm.symm.trans hxm')
                rw [htail, Finset.card_union_of_disjoint hdisj, hUp1_card]
                change r' + (r - r' + _) = r + _
                omega
              rw [hsp]
              exact hspot_τ j
            · by_cases hjm' : τ j = m'
              · by_cases hj1 : j ∈ Up1
                · have hτ'j : τ' j = m' := by
                    simp only [τ', not_lt_of_gt hgt, ne_of_gt hgt, hjm', hne', hj1, ↓reduceIte]
                  refine le_trans ?_ (hspot_τ j)
                  unfold spot
                  rw [hτ'j, hjm']
                  refine Finset.card_le_card ?_
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  rcases hx with ⟨hxle, hx⟩
                  refine ⟨hxle, ?_⟩
                  rcases lt_trichotomy x j₀ with hxlt | rfl | hxgt
                  · rwa [hτ'_lt x hxlt] at hx
                  · rfl
                  · simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, ↓reduceIte] at hx
                    split_ifs at hx with h1 h2 h3
                    · have hge := hk'_min x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxgt, h1⟩)
                      have hlt := hUp1_lt_k' j hj1
                      exact absurd (le_trans hge hxle) (not_le_of_gt hlt)
                    · exact h2
                    · exact absurd hx heq
                    · exact hx
                · have hτ'j : τ' j = m := by
                    simp only [τ', not_lt_of_gt hgt, ne_of_gt hgt, hjm', hne', hj1, ↓reduceIte]
                  have hsp : spot τ' j = spot τ j := by
                    unfold spot
                    rw [hτ'j, hjm',
                      card_filter_le_split_strict j₀ j (fun x => τ' x = m) hgt,
                      card_filter_le_split_strict j₀ j (fun x => τ x = m') hgt,
                      hpre_eq m]
                    have hj0_2 : τ j₀ = m' := rfl
                    simp only [hτ'_j0, hj0_2, ↓reduceIte]
                    have htail1 :
                        Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ j ∧ τ' x = m) =
                        Finset.univ.filter (fun x : Fin n =>
                          j₀ < x ∧ x ≤ j ∧ τ x = m' ∧ x ∉ Up1) := by
                      ext x
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨hxgt, hxle, hx⟩
                        simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, ↓reduceIte] at hx
                        split_ifs at hx with h1 h2 h3
                        · exact absurd hx hne'
                        · exact absurd hx hne'
                        · exact ⟨hxgt, hxle, h2, h3⟩
                        · exact absurd hx h1
                      · rintro ⟨hxgt, hxle, hxm', hxnot⟩
                        refine ⟨hxgt, hxle, ?_⟩
                        simp only [τ', not_lt_of_gt hxgt, ne_of_gt hxgt, hxm', hne', hxnot,
                          ↓reduceIte]
                    have htail2 :
                        Finset.univ.filter (fun x : Fin n => j₀ < x ∧ x ≤ j ∧ τ x = m') =
                        Up1 ∪ Finset.univ.filter (fun x : Fin n =>
                          j₀ < x ∧ x ≤ j ∧ τ x = m' ∧ x ∉ Up1) := by
                      ext x
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                      constructor
                      · rintro ⟨hxgt, hxle, hxm'⟩
                        by_cases hx1 : x ∈ Up1
                        · exact Or.inl hx1
                        · exact Or.inr ⟨hxgt, hxle, hxm', hx1⟩
                      · rintro (hx1 | ⟨hxgt, hxle, hxm', _⟩)
                        · have hmem := hUp1_mem_Bm' x hx1
                          have hxgt := (Finset.mem_filter.1 hmem).2.1
                          have hxm' := (Finset.mem_filter.1 hmem).2.2
                          have hxle : x ≤ j := le_of_lt (hUp1_lt_rest x hx1 j
                            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hjm'⟩) hj1)
                          exact ⟨hxgt, hxle, hxm'⟩
                        · exact ⟨hxgt, hxle, hxm'⟩
                    have hdisj : Disjoint Up1 (Finset.univ.filter (fun x : Fin n =>
                        j₀ < x ∧ x ≤ j ∧ τ x = m' ∧ x ∉ Up1)) := by
                      rw [Finset.disjoint_left]
                      intro x hx1 hx2
                      exact (Finset.mem_filter.1 hx2).2.2.2.2 hx1
                    rw [htail1, htail2, Finset.card_union_of_disjoint hdisj, hUp1_card]
                    change r + 1 + _ = r' + 1 + (r - r' + _)
                    omega
                  rw [hsp]
                  exact hspot_τ j
              · have hτ'j : τ' j = τ j := by
                  simp only [τ', not_lt_of_gt hgt, ne_of_gt hgt, hjm, hjm', ↓reduceIte]
                have hsp : spot τ' j = spot τ j := by
                  unfold spot
                  rw [hτ'j]
                  congr 1; ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hxle, hx⟩
                    refine ⟨hxle, ?_⟩
                    dsimp only [τ'] at hx
                    split_ifs at hx with h1 h2 h3 h4 h5
                    · exact hx
                    · exact absurd hx.symm hjm
                    · exact absurd hx.symm hjm'
                    · exact absurd hx.symm hjm'
                    · exact absurd hx.symm hjm
                    · exact hx
                  · rintro ⟨hxle, hx⟩
                    refine ⟨hxle, ?_⟩
                    have h3 : x ≠ j₀ := fun h => by subst h; exact hjm' hx.symm
                    simp only [τ', h3, hx, hjm, hjm', ↓reduceIte, ite_self]
                rw [hsp]
                exact hspot_τ j
        have hcnt' : openMachineCount τ' ≤ openMachineCount τ := by
          refine openMachineCount_le_of_subset fun q hq => ?_
          rcases mem_openMachines.1 hq with ⟨x, rfl⟩
          dsimp only [τ']
          split_ifs
          · exact mem_openMachines.2 ⟨x, rfl⟩
          · exact hm_open
          · exact hm'_open
          · exact hm'_open
          · exact hm_open
          · exact mem_openMachines.2 ⟨x, rfl⟩
        exact ⟨τ', hfeas', hopt_of_le τ' hfeas' hcnt', hagree'⟩

/-- **Claim 2** (`main.tex:260-262`): for unit processing times and every prefix length `k ≤ n`,
there exists an optimal schedule `τ` that agrees with the First-Fit schedule on the first `k`
jobs `0, ..., k - 1`. -/
theorem exists_optimal_agree_prefix_unit {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1) :
    ∀ k ≤ n, ∃ τ : Fin n → ℕ, IsFeasibleSchedule I τ ∧ openMachineCount τ = opt I ∧
      ∀ j : Fin n, j.val < k → τ j = ffSchedule I j := by
  intro k hk
  induction k with
  | zero =>
    obtain ⟨τ₀, hfeas, hcnt⟩ := exists_optimal_schedule I
    refine ⟨Fin.val ∘ τ₀, isFeasibleSchedule_comp_injective hfeas Fin.val_injective, ?_,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    rw [openMachineCount_comp_injective τ₀ Fin.val_injective, hcnt]
  | succ k ih =>
    obtain ⟨τ, hfeas, hcnt, hagree⟩ := ih (Nat.le_of_succ_le hk)
    exact unit_exchange_step hunit hfeas hcnt hk hagree

/-! ### Theorem 1: Optimality and `O(n^2)` running time of First-Fit -/

/-- **Theorem 1 (Optimality)** (`main.tex:241-243`): for unit processing times
`P | r_j = r, p_j = 1, d_j, π* | m`, the First-Fit algorithm produces an optimal schedule
(`FF(I) = OPT(I)`). -/
theorem ff_optimal_unit {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1) :
    ffCount I = opt I := by
  obtain ⟨τ, _, hcnt, hagree⟩ := exists_optimal_agree_prefix_unit hunit n le_rfl
  have heq : τ = ffSchedule I := funext fun j => hagree j j.isLt
  rw [ffCount_eq_openMachineCount, ← heq]
  exact hcnt

/-- Total number of machine feasibility checks performed by the First-Fit scan: for each job
`j`, First-Fit tests machines `0, 1, ..., ffSchedule I j` (`ffSchedule I j + 1` checks). -/
def ffSteps {n : ℕ} (I : Instance n) : ℕ :=
  ∑ j : Fin n, (ffSchedule I j + 1)

private theorem two_mul_sum_fin_succ : ∀ n : ℕ,
    2 * ∑ j : Fin n, (j.val + 1) = n * (n + 1)
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [two_mul_sum_fin_succ m]
    linarith

/-- First-Fit performs at most `n(n + 1)/2` machine checks. -/
theorem ffSteps_le_triangular {n : ℕ} (I : Instance n) :
    ffSteps I ≤ n * (n + 1) / 2 := by
  have h1 : ffSteps I ≤ ∑ j : Fin n, (j.val + 1) :=
    Finset.sum_le_sum fun j _ => Nat.add_le_add_right (ffSchedule_le_val I j) 1
  have h2 := two_mul_sum_fin_succ n
  omega

/-- First-Fit runs in `O(n^2)` machine checks (`ffSteps I ≤ n^2`). -/
theorem ffSteps_le_sq {n : ℕ} (I : Instance n) : ffSteps I ≤ n ^ 2 := by
  have h := ffSteps_le_triangular I
  have h2 : n * (n + 1) ≤ 2 * (n * n) := by
    cases n with
    | zero => decide
    | succ m => nlinarith
  have h3 : n * (n + 1) / 2 ≤ n * n := by omega
  simpa only [sq] using le_trans h h3

/-- **Theorem 1** (`main.tex:241-243`): for unit processing times, First-Fit outputs a feasible
optimal schedule (`FF(I) = OPT(I)`) using at most `n^2` machine checks (`O(n^2)` time). -/
theorem ff_solves_unit_optimally {n : ℕ} {I : Instance n} (hunit : ∀ j, I.p j = 1) :
    IsFeasibleSchedule I (ffSchedule I) ∧ ffCount I = opt I ∧ ffSteps I ≤ n ^ 2 :=
  ⟨ffSchedule_isFeasible I, ff_optimal_unit hunit, ffSteps_le_sq I⟩

/-- Non-degenerate intended-domain witness for **Theorem 1**: there exists a `3`-job unit
processing-time instance (`p = (1, 1, 1)`, `d = (2, 2, 1)`) requiring `OPT(I) = FF(I) = 2`
machines. -/
theorem exists_nontrivial_unit_instance :
    ∃ I : Instance 3, (∀ j, I.p j = 1) ∧ opt I = 2 ∧ ffCount I = 2 := by
  let I : Instance 3 :=
    { p := fun _ => 1
      d := fun j => if j.val < 2 then 2 else 1
      p_pos := fun _ => Nat.zero_lt_one
      p_le_d := fun j => by
        rcases j with ⟨v, hv⟩
        split_ifs <;> omega }
  have hunit : ∀ j, I.p j = 1 := fun _ => rfl
  have hle : opt I ≤ 2 := by
    let τ : Fin 3 → Fin 2 := fun j => if j.val < 2 then 0 else 1
    have hfeas : IsFeasibleSchedule I τ := by
      rw [isFeasibleSchedule_iff]
      intro j
      rw [completionTime_eq_sum]
      rcases j with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv' with rfl | rfl | rfl <;> decide +revert
    exact opt_le_of_feasible_fin hfeas
  have hge : 2 ≤ opt I := by
    have hpos := opt_pos (by decide : 0 < 3) I
    by_contra hlt
    have h1 : opt I = 1 := by omega
    obtain ⟨σ, hσ, -⟩ := exists_optimal_surjective_schedule I
    have hct := hσ.le_deadline ⟨2, by decide⟩
    rw [completionTime_eq_sum] at hct
    have hall : Finset.univ.filter (fun k : Fin 3 =>
        k ≤ ⟨2, by decide⟩ ∧ σ k = σ ⟨2, by decide⟩) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨show k.val ≤ 2 by omega, ?_⟩
      have h0 := (σ k).isLt
      have h1' := (σ ⟨2, by decide⟩).isLt
      exact Fin.ext (by omega)
    rw [hall] at hct
    have hsum : (∑ k : Fin 3, I.p k) = 3 := by decide
    have hd2 : I.d ⟨2, by decide⟩ = 1 := rfl
    omega
  have hopt : opt I = 2 := by omega
  exact ⟨I, hunit, hopt, by rw [ff_optimal_unit hunit, hopt]⟩

end Papers.arxiv_2412_10760
