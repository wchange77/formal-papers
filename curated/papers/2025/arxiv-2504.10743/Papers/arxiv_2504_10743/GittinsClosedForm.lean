module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Moseley, Heather Newman, Kirk
   Pruhs, Rudy Zhou, "Robust Gittins for Stochastic Scheduling", arXiv:2504.10743 (v1),
   https://arxiv.org/abs/2504.10743v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Papers.arxiv_2504_10743.GittinsPolicy

/-!
# Closed-Form Expected Cost of Scaled and Standard Gittins Policies

This module establishes the Megow–Vredeveld closed-form expected total completion time formula for
both `α`-scaled Gittins quantum schedules (`scaledGippQuanta α μ_pred`, used directly in the
analysis of Robust Gittins in `general-error-arxiv.tex:151-154`) and standard Gittins (`GIPP`,
Lemma `lem: closed-form-gipp` in `arxiv-main.tex:567-574`).

## Main declarations

- `scaledQuantumContrib`: pathwise work contribution of a scaled quantum on realization `P`.
- `completionTime_scaledGipp_toReal`: pathwise decomposition of job completion time under
  `quantumPolicy (scaledGippQuanta α μ_pred)` across the disjointified prefix blocks
  `gippBlock μ_pred j idx` (`H'(j, i)`).
- `expectedCost_scaledGipp_eq`: closed-form expected cost of
  `quantumPolicy (scaledGippQuanta α μ_pred)` on true instance `μ_true` whenever
  `∀ j, maxSupport (μ_true j) ≤ α * maxSupport (μ_pred j)` (`general-error-arxiv.tex:151-154`).
- `gippCost_eq_sum_expectation` and `gippCost_eq_sum_investment`: both stated forms of
  Lemma `lem: closed-form-gipp` (`arxiv-main.tex:567-574`).

## Source correspondence

Corresponds to `arxiv-main.tex` and
`general-error-arxiv.tex` (`arXiv:2504.10743v1`):

- `\label{lem: closed-form-gipp}` (`arxiv-main.tex:567-574`): `gippCost_eq_sum_expectation`,
  `gippCost_eq_sum_investment`.
- `general-error-arxiv.tex:151-154` (`α`-scaled closed form): `expectedCost_scaledGipp_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

/-! ### Helper lemmas on `jobStart`, `jobLen`, and `numQuanta` -/

private lemma numQuanta_eq (μ : Measure ℝ) :
    numQuanta μ = (jobQuantumPairs μ).length := numQuanta_def μ

private lemma jobStart_eq (μ : Measure ℝ) {idx : ℕ} (hidx : idx < numQuanta μ) :
    jobStart μ idx = ((jobQuantumPairs μ)[idx]'hidx).1 := by
  simp only [jobStart_def, numQuanta_eq] at hidx ⊢
  split_ifs
  rfl

private lemma jobLen_eq (μ : Measure ℝ) {idx : ℕ} (hidx : idx < numQuanta μ) :
    jobLen μ idx = ((jobQuantumPairs μ)[idx]'hidx).2 := by
  simp only [jobLen_def, numQuanta_eq] at hidx ⊢
  split_ifs
  rfl

private lemma jobStart_zero_eq {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    (h0 : 0 < numQuanta μ) :
    jobStart μ 0 = 0 := by
  rw [jobStart_eq μ h0]
  simpa using jobQuantumPairs_start_eq_sum h 0 h0

private lemma jobStart_add_jobLen_eq_succ {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    {m : ℕ} (hm1 : m + 1 < numQuanta μ) :
    jobStart μ m + jobLen μ m = jobStart μ (m + 1) := by
  have hm : m < numQuanta μ := Nat.lt_of_succ_lt hm1
  rw [jobStart_eq μ hm, jobLen_eq μ hm, jobStart_eq μ hm1,
    jobQuantumPairs_start_eq_sum h m hm, jobQuantumPairs_start_eq_sum h (m + 1) hm1,
    List.take_add_one, List.getElem?_eq_getElem hm]
  simp [add_comm]

private lemma jobStart_last_add_jobLen_eq {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    (hpos : 0 < numQuanta μ) :
    jobStart μ (numQuanta μ - 1) + jobLen μ (numQuanta μ - 1) = maxSupport μ := by
  have hlast : numQuanta μ - 1 < numQuanta μ := Nat.sub_lt hpos Nat.zero_lt_one
  rw [jobStart_eq μ hlast, jobLen_eq μ hlast, jobQuantumPairs_start_eq_sum h _ hlast]
  have hsum := (jobQuantumPairs_support_and_complete h).2
  have htake : (jobQuantumPairs μ).take (numQuanta μ - 1) ++
      [((jobQuantumPairs μ)[numQuanta μ - 1]'hlast)] = jobQuantumPairs μ := by
    have h1 := List.take_append_drop (numQuanta μ - 1) (jobQuantumPairs μ)
    have h2 : (jobQuantumPairs μ).drop (numQuanta μ - 1) =
        [((jobQuantumPairs μ)[numQuanta μ - 1]'hlast)] := by
      rw [List.drop_eq_getElem_cons hlast]
      have hnil : (jobQuantumPairs μ).drop (numQuanta μ - 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff, ← numQuanta_eq]
        omega
      rw [hnil]
    rwa [h2] at h1
  rw [← hsum]
  conv_rhs => rw [← htake]
  simp [add_comm]

private lemma jobStart_mono {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    {a b : ℕ} (hab : a ≤ b) (hb : b < numQuanta μ) :
    jobStart μ a ≤ jobStart μ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha : a < numQuanta μ := lt_trans hlt hb
    have hpw := List.pairwise_iff_getElem.mp (jobQuantumPairs_pairwise h) a b ha hb hlt
    have hlen0 : 0 ≤ ((jobQuantumPairs μ)[a]'ha).2 :=
      ((jobQuantumPairs_support_and_complete h).1 _ (List.getElem_mem ha)).1.le
    rw [jobStart_eq μ ha, jobStart_eq μ hb]
    linarith [hpw.1]

private lemma jobStart_add_jobLen_le {μ : Measure ℝ} (h : IsFiniteSupportNonnegDist μ)
    {a b : ℕ} (hab : a < b) (hb : b < numQuanta μ) :
    jobStart μ a + jobLen μ a ≤ jobStart μ b := by
  have ha : a < numQuanta μ := lt_trans hab hb
  have hpw := List.pairwise_iff_getElem.mp (jobQuantumPairs_pairwise h) a b ha hb hab
  rw [jobStart_eq μ ha, jobLen_eq μ ha, jobStart_eq μ hb]
  exact hpw.1

/-! ### Pathwise completion time of scaled Gittins schedules -/

/-- Work contributed by a single scaled indexed quantum `iq` (`α ≥ 0`) on realization `P`. -/
@[expose]
def scaledQuantumContrib {J : Type*} (α : ℝ) (iq : IndexedQuantum J) (P : J → ℝ) : ℝ :=
  (Ioi (α * iq.start)).indicator
    (fun x ↦ min (x - α * iq.start) (α * iq.len)) (P iq.job)

lemma scaledQuantumContrib_nonneg {J : Type*} {α : ℝ} (hα : 0 ≤ α) {iq : IndexedQuantum J}
    (hlen : 0 ≤ iq.len) (P : J → ℝ) :
    0 ≤ scaledQuantumContrib α iq P := by
  dsimp [scaledQuantumContrib]
  by_cases hx : α * iq.start < P iq.job
  · rw [Set.indicator_of_mem hx]
    exact le_min (by linarith) (mul_nonneg hα hlen)
  · rw [Set.indicator_of_notMem hx]

private lemma mem_gippOrder_len_pos {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) {iq : IndexedQuantum J} (hiq : iq ∈ gippOrder μ) :
    0 < iq.len := by
  have hm := (mem_gippOrder_iff μ iq).mp hiq
  simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
  rcases hm with ⟨idx, hidx, heq⟩
  rw [← congrArg IndexedQuantum.len heq]
  exact ((jobQuantumPairs_support_and_complete (hμ iq.job)).1 _ (List.getElem_mem hidx)).1

private lemma gippBlock_sublist {J : Type*} [Fintype J] (μ : J → Measure ℝ) (j : J) (idx : ℕ) :
    (gippBlock μ j idx).Sublist (gippOrder μ) := by
  cases idx with
  | zero => exact List.take_sublist _ _
  | succ k => exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

private lemma quantumRunTimeAux_append_done {J : Type*} [DecidableEq J]
    (y : J → ℝ) (L₁ L₂ : List (Quantum J)) (P : J → ℝ) (j : J) :
    (∀ k, 0 ≤ y k) →
    (P j ≤ y j + totalQuantumLen L₁ j) →
    quantumRunTimeAux y (L₁ ++ L₂) P j = quantumRunTimeAux y L₁ P j := by
  induction L₁ generalizing y with
  | nil =>
    intro _ hcap
    simp only [totalQuantumLen_nil, add_zero] at hcap
    cases L₂ with
    | nil => simp [quantumRunTimeAux_nil]
    | cons q qs => simp [quantumRunTimeAux_nil, quantumRunTimeAux_cons, hcap]
  | cons q qs ih =>
    intro hy0 hcap
    simp only [List.cons_append, quantumRunTimeAux_cons]
    by_cases hdone : P j ≤ y j
    · simp [hdone]
    · simp only [hdone, ↓reduceIte]
      push Not at hdone
      set avail := max 0 (min (P q.job - y q.job) (max 0 q.len))
      set y' := Function.update y q.job (y q.job + avail)
      have hy'0 : ∀ k, 0 ≤ y' k := by
        intro k
        by_cases hkq : k = q.job
        · subst hkq
          simp only [y', Function.update_self]
          linarith [hy0 q.job, le_max_left 0 (min (P q.job - y q.job) (max 0 q.len))]
        · dsimp [y']
          rw [Function.update_of_ne hkq]
          exact hy0 k
      have hcap' : P j ≤ y' j + totalQuantumLen qs j := by
        by_cases hqj : q.job = j
        · subst hqj
          rw [totalQuantumLen_cons_eq qs rfl] at hcap
          simp only [y', Function.update_self]
          have havail_eq : avail = min (P q.job - y q.job) (max 0 q.len) :=
            max_eq_right (le_min (by linarith) (le_max_left _ _))
          rw [havail_eq]
          rcases le_total (P q.job - y q.job) (max 0 q.len) with h1 | h1
          · rw [min_eq_left h1]
            linarith [totalQuantumLen_nonneg qs q.job]
          · rw [min_eq_right h1]
            linarith
        · rw [totalQuantumLen_cons_ne qs hqj] at hcap
          dsimp [y']
          rwa [Function.update_of_ne (Ne.symm hqj)]
      rw [ih y' hy'0 hcap']

/-- Sequential start-time consistency along a list of `IndexedQuantum`s. -/
private def ValidStartSeq {J : Type*} [DecidableEq J]
    (nextStart : J → ℝ) : List (IndexedQuantum J) → Prop
  | [] => True
  | iq :: iqs =>
      iq.start = nextStart iq.job ∧
        ValidStartSeq (Function.update nextStart iq.job (iq.start + iq.len)) iqs

private def finalStart {J : Type*} [DecidableEq J]
    (nextStart : J → ℝ) : List (IndexedQuantum J) → (J → ℝ)
  | [] => nextStart
  | iq :: iqs => finalStart (Function.update nextStart iq.job (iq.start + iq.len)) iqs

private lemma validStartSeq_append {J : Type*} [DecidableEq J] :
    ∀ (L₁ L₂ : List (IndexedQuantum J)) (nextStart : J → ℝ),
      ValidStartSeq nextStart (L₁ ++ L₂) ↔
        ValidStartSeq nextStart L₁ ∧ ValidStartSeq (finalStart nextStart L₁) L₂
  | [], L₂, nextStart => by simp [ValidStartSeq, finalStart]
  | iq :: iqs, L₂, nextStart => by
    simp only [List.cons_append, ValidStartSeq, finalStart, and_assoc]
    rw [validStartSeq_append iqs L₂]

private lemma validStartSeq_of_range' {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) :
    ∀ (L : List (IndexedQuantum J)) (offset : J → ℕ),
      (∀ iq ∈ L, iq ∈ gippOrder μ) →
      (∀ k, (L.filter fun iq ↦ decide (iq.job = k)).map IndexedQuantum.idx =
        List.range' (offset k) (L.countP fun iq ↦ decide (iq.job = k))) →
      ValidStartSeq (fun k ↦ jobStart (μ k) (offset k)) L := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    trivial
  | cons iq iqs ih =>
    intro offset hmem hrange
    have hiq_mem : iq ∈ gippOrder μ := hmem iq (List.mem_cons_self ..)
    have hrange_self := hrange iq.job
    simp only [List.filter_cons, List.countP_cons, decide_eq_true_eq, ↓reduceIte,
      List.map_cons, List.range'_succ] at hrange_self
    have hiq_idx : iq.idx = offset iq.job := (List.cons.inj hrange_self).1
    have hiq_in_job := (mem_gippOrder_iff μ iq).mp hiq_mem
    simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hiq_in_job
    rcases hiq_in_job with ⟨ia, hia, heq_ia⟩
    have hia_n : ia < numQuanta (μ iq.job) := (numQuanta_eq _).symm ▸ hia
    have hia_eq : ia = offset iq.job := by
      rw [← hiq_idx]
      exact congrArg IndexedQuantum.idx heq_ia
    have hiq_start : iq.start = jobStart (μ iq.job) ia := by
      rw [jobStart_eq (μ iq.job) hia_n]
      exact (congrArg IndexedQuantum.start heq_ia).symm
    have hiq_len : iq.len = jobLen (μ iq.job) ia := by
      rw [jobLen_eq (μ iq.job) hia_n]
      exact (congrArg IndexedQuantum.len heq_ia).symm
    refine ⟨by dsimp; rwa [← hia_eq], ?_⟩
    set offset' := Function.update offset iq.job (ia + 1)
    have hupd_eq : Function.update (fun k ↦ jobStart (μ k) (offset k)) iq.job (iq.start + iq.len) =
        fun k ↦ jobStart (μ k) (offset' k) := by
      ext k
      by_cases hkj : k = iq.job
      · subst hkj
        simp only [offset', Function.update_self, hiq_start, hiq_len]
        by_cases hia1 : ia + 1 < numQuanta (μ iq.job)
        · exact jobStart_add_jobLen_eq_succ (hμ iq.job) hia1
        · have hia_last : ia = numQuanta (μ iq.job) - 1 := by
            rw [numQuanta_def] at hia_n hia1 ⊢; omega
          have hnot_lt : ¬ numQuanta (μ iq.job) - 1 + 1 < (jobQuantumPairs (μ iq.job)).length := by
            rw [numQuanta_eq] at hia1 ⊢; omega
          rw [hia_last, jobStart_last_add_jobLen_eq (hμ iq.job)
            (by rw [numQuanta_def] at hia_n ⊢; omega)]
          simp only [jobStart_def, hnot_lt, ↓reduceDIte]
      · simp only [offset', Function.update_of_ne hkj]
    rw [hupd_eq]
    refine ih offset' (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) fun k ↦ ?_
    by_cases hkj : k = iq.job
    · subst hkj
      simp only [offset', Function.update_self]
      rw [hia_eq]
      exact (List.cons.inj hrange_self).2
    · simp only [offset', Function.update_of_ne hkj]
      have hk := hrange k
      simp only [List.filter_cons, List.countP_cons, decide_eq_true_eq, Ne.symm hkj,
        ↓reduceIte] at hk
      exact hk

private lemma sublist_range_eq_range_of_downward {L : List ℕ} {N : ℕ}
    (hsub : L.Sublist (List.range N)) (hdown : ∀ {a b : ℕ}, a < b → b ∈ L → a ∈ L) :
    L = List.range L.length := by
  have hnd : L.Nodup := hsub.nodup List.nodup_range
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
  refine ((List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr ?_).eq_of_pairwise
    (fun a _ b _ h1 h2 ↦ by omega) hsorted List.pairwise_lt_range
  intro x
  rw [List.mem_range]
  constructor
  · intro hx
    have hsub_fin : Finset.range x ⊆ L.toFinset := by
      intro y hy
      rw [List.mem_toFinset]
      exact hdown (Finset.mem_range.mp hy) hx
    have hcard := Finset.card_le_card hsub_fin
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd] at hcard
    by_contra hge
    push Not at hge
    have hx_not : x ∉ Finset.range x := Finset.notMem_range_self
    have hlen_eq : x = L.length := le_antisymm hcard hge
    have hfin_eq : Finset.range x = L.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin
        (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen_eq])
    exact hx_not (hfin_eq ▸ List.mem_toFinset.mpr hx)
  · intro hx_lt
    by_contra hx_not
    have hsub_fin : L.toFinset ⊆ Finset.range x := by
      intro y hy
      rw [List.mem_toFinset] at hy
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hx_not hy
      · exact hx_not (hdown hgt hy)
    have hcard := Finset.card_le_card hsub_fin
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd] at hcard
    omega

private lemma validStartSeq_take_gippOrder {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) (M : ℕ) :
    ValidStartSeq (fun _ ↦ 0) ((gippOrder μ).take M) := by
  have hzero : (fun k : J ↦ jobStart (μ k) 0) = fun _ ↦ 0 := by
    ext k
    by_cases h0 : 0 < numQuanta (μ k)
    · exact jobStart_zero_eq (hμ k) h0
    · simp only [jobStart_def, numQuanta_eq] at h0 ⊢
      split_ifs
      have hnil : jobQuantumPairs (μ k) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsum := (jobQuantumPairs_support_and_complete (hμ k)).2
      rw [hnil] at hsum
      simpa using hsum.symm
  rw [← hzero]
  refine validStartSeq_of_range' hμ _ (fun _ ↦ 0)
    (fun iq hiq ↦ (List.take_sublist _ _).subset hiq) fun k ↦ ?_
  have hsub_all : (((gippOrder μ).take M).filter fun iq ↦ decide (iq.job = k)).Sublist
      ((gippOrder μ).filter fun iq ↦ decide (iq.job = k)) :=
    (List.take_sublist _ _).filter _
  have hperm_all : ((gippOrder μ).filter fun iq ↦ decide (iq.job = k)).Perm
      (jobIndexedQuanta μ k) := by
    rw [List.perm_ext_iff_of_nodup ((gippOrder_nodup μ).filter _) _]
    · intro iq
      simp only [List.mem_filter, decide_eq_true_eq, mem_gippOrder_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ h2 ▸ h1, fun h1 ↦ ?_⟩
      have hjob : iq.job = k := by
        simp only [jobIndexedQuanta_def, List.mem_mapIdx] at h1
        rcases h1 with ⟨_, _, rfl⟩
        rfl
      exact ⟨hjob ▸ h1, hjob⟩
    · simp only [jobIndexedQuanta_def]
      rw [List.nodup_iff_injective_get]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      simp only [List.get_eq_getElem, List.getElem_mapIdx] at heq
      ext
      exact congrArg IndexedQuantum.idx heq
  have hsorted_filt : ((gippOrder μ).filter fun iq ↦ decide (iq.job = k)).Pairwise
      (fun a b ↦ a.idx < b.idx) := by
    refine ((gippOrder_sorted hμ).filter _).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact hab.2 (ha.2.trans hb.2.symm)
  have hsorted_job : (jobIndexedQuanta μ k).Pairwise (fun a b ↦ a.idx < b.idx) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [jobIndexedQuanta_def, List.getElem_mapIdx]
    exact hij
  have hfilt_eq : ((gippOrder μ).filter fun iq ↦ decide (iq.job = k)) = jobIndexedQuanta μ k :=
    hperm_all.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (Nat.lt_asymm h1 h2))
      hsorted_filt hsorted_job
  have hidx_sub : ((((gippOrder μ).take M).filter fun iq ↦ decide (iq.job = k)).map
      IndexedQuantum.idx).Sublist (List.range (numQuanta (μ k))) := by
    have hmap_sub := hsub_all.map IndexedQuantum.idx
    rw [hfilt_eq] at hmap_sub
    have hjob_map : (jobIndexedQuanta μ k).map IndexedQuantum.idx =
        List.range (numQuanta (μ k)) := by
      rw [List.ext_getElem_iff]
      refine ⟨by simp [jobIndexedQuanta_length], fun i hi1 hi2 ↦ by
        simp [jobIndexedQuanta_def]⟩
    rwa [hjob_map] at hmap_sub
  have hdown : ∀ {a b : ℕ}, a < b →
      b ∈ (((gippOrder μ).take M).filter fun iq ↦ decide (iq.job = k)).map IndexedQuantum.idx →
      a ∈ (((gippOrder μ).take M).filter fun iq ↦ decide (iq.job = k)).map IndexedQuantum.idx := by
    intro a b hab hb_mem
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hb_mem ⊢
    rcases hb_mem with ⟨iqb, ⟨hiqb_take, hiqb_k⟩, rfl⟩
    have hiqb_mem := (mem_gippOrder_iff μ iqb).mp ((List.take_sublist _ _).subset hiqb_take)
    rw [hiqb_k] at hiqb_mem
    simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hiqb_mem
    rcases hiqb_mem with ⟨ib, hib, heq_b⟩
    have hib_eq : iqb.idx = ib := (congrArg IndexedQuantum.idx heq_b).symm
    have hib_n : ib < numQuanta (μ k) := (numQuanta_eq _).symm ▸ hib
    have ha_lt : a < numQuanta (μ k) := by omega
    have hpos_a := gippPos_lt μ k ha_lt
    have hpos_b := gippPos_lt μ k hib_n
    have hpos_lt : gippPos μ k a < gippPos μ k ib :=
      gippPos_strictMono hμ k (by omega) hib_n
    have heq_pos_b : (gippOrder μ)[gippPos μ k ib]'hpos_b = iqb := by
      rw [gippPos_getElem μ k hib_n]
      simpa [jobIndexedQuanta_def] using heq_b
    rw [List.mem_iff_getElem] at hiqb_take
    rcases hiqb_take with ⟨m, hm_len, hm_eq⟩
    simp only [List.length_take, List.getElem_take] at hm_len hm_eq
    have hm_lt : m < (gippOrder μ).length := lt_of_lt_of_le hm_len (Nat.min_le_right _ _)
    have hm_eq_pos : m = gippPos μ k ib := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp (gippOrder_nodup μ) m (gippPos μ k ib) hm_lt hpos_b hlt
          (hm_eq.trans heq_pos_b.symm)
      · exact List.pairwise_iff_getElem.mp (gippOrder_nodup μ) (gippPos μ k ib) m hpos_b hm_lt hgt
          (heq_pos_b.trans hm_eq.symm)
    refine ⟨(gippOrder μ)[gippPos μ k a]'hpos_a, ⟨?_, ?_⟩, ?_⟩
    · rw [List.mem_iff_getElem]
      have hpa_lt_take : gippPos μ k a < ((gippOrder μ).take M).length := by
        simp only [List.length_take] at hm_len ⊢; omega
      exact ⟨gippPos μ k a, hpa_lt_take, by simp⟩
    · rw [gippPos_getElem μ k ha_lt]; simp [jobIndexedQuanta_def]
    · rw [gippPos_getElem μ k ha_lt]; simp [jobIndexedQuanta_def]
  rw [sublist_range_eq_range_of_downward hidx_sub hdown, List.length_map,
    ← List.countP_eq_length_filter, List.range_eq_range']

private lemma quantumRunTimeAux_validStartSeq_append {J : Type*} [DecidableEq J]
    {α : ℝ} (hα : 0 ≤ α) :
    ∀ (L₁ L₂ : List (IndexedQuantum J)) (nextStart : J → ℝ) (y P : J → ℝ) (j : J),
      (∀ k, 0 ≤ nextStart k) →
      (∀ k, 0 ≤ P k) →
      (∀ k, y k = min (P k) (α * nextStart k)) →
      (∀ iq ∈ L₁, 0 ≤ iq.len) →
      (∀ iq ∈ L₁, iq.job = j → α * (iq.start + iq.len) < P j) →
      ValidStartSeq nextStart L₁ →
      y j < P j →
      quantumRunTimeAux y ((L₁ ++ L₂).map (IndexedQuantum.toScaledQuantum α)) P j =
        (L₁.map (fun iq ↦ scaledQuantumContrib α iq P)).sum +
          quantumRunTimeAux (fun k ↦ min (P k) (α * finalStart nextStart L₁ k))
            (L₂.map (IndexedQuantum.toScaledQuantum α)) P j := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ nextStart y P j _ _ hy _ _ _ _
    have hy_eq : y = fun k ↦ min (P k) (α * finalStart nextStart [] k) := by
      ext k; simp [finalStart, hy k]
    simp [hy_eq]
  | cons iq iqs ih =>
    intro L₂ nextStart y P j hns0 hP0 hy hlen hnotdone hseq hyj_lt
    simp only [List.cons_append, List.map_cons, quantumRunTimeAux_cons,
      IndexedQuantum.toScaledQuantum_job, IndexedQuantum.toScaledQuantum_len,
      List.sum_cons, finalStart]
    have hnotdone_j : ¬ (P j ≤ y j) := not_le.mpr hyj_lt
    simp only [hnotdone_j, ↓reduceIte]
    have hiq_mem : iq ∈ iq :: iqs := List.mem_cons_self ..
    have hiq_len : 0 ≤ iq.len := hlen iq hiq_mem
    obtain ⟨hiq_start, hseq_tail⟩ := hseq
    have hy_iq : y iq.job = min (P iq.job) (α * iq.start) := by
      rw [hy iq.job, hiq_start]
    set avail := max 0 (min (P iq.job - y iq.job) (max 0 (α * iq.len)))
    have havail_eq : avail = scaledQuantumContrib α iq P := by
      dsimp [avail, scaledQuantumContrib]
      rw [max_eq_right (mul_nonneg hα hiq_len), hy_iq]
      by_cases hx : α * iq.start < P iq.job
      · rw [Set.indicator_of_mem hx, min_eq_right hx.le]
        exact max_eq_right (le_min (by linarith) (mul_nonneg hα hiq_len))
      · rw [Set.indicator_of_notMem hx]
        push Not at hx
        rw [min_eq_left hx, sub_self]
        exact max_eq_left (min_le_of_left_le le_rfl)
    set nextStart' := Function.update nextStart iq.job (iq.start + iq.len)
    set y' := Function.update y iq.job (y iq.job + avail)
    have hns'0 : ∀ k, 0 ≤ nextStart' k := by
      intro k
      by_cases hkq : k = iq.job
      · subst hkq
        simp only [nextStart', Function.update_self, hiq_start]
        linarith [hns0 iq.job]
      · dsimp [nextStart']; rw [Function.update_of_ne hkq]; exact hns0 k
    have hy' : ∀ k, y' k = min (P k) (α * nextStart' k) := by
      intro k
      by_cases hkq : k = iq.job
      · subst hkq
        simp only [y', nextStart', Function.update_self, hy_iq]
        have hav_min : avail = min (P iq.job - min (P iq.job) (α * iq.start)) (α * iq.len) := by
          dsimp [avail]
          rw [max_eq_right (mul_nonneg hα hiq_len), hy_iq]
          exact max_eq_right (le_min (sub_nonneg.mpr (min_le_left _ _)) (mul_nonneg hα hiq_len))
        rw [hav_min]
        have hsum_eq : α * (iq.start + iq.len) = α * iq.start + α * iq.len := by ring
        rw [hsum_eq]
        rcases le_total (P iq.job) (α * iq.start) with h1 | h1
        · rw [min_eq_left h1, sub_self, min_eq_left (mul_nonneg hα hiq_len), add_zero,
            min_eq_left (by linarith [mul_nonneg hα hiq_len])]
        · rw [min_eq_right h1]
          rcases le_total (P iq.job - α * iq.start) (α * iq.len) with h2 | h2
          · rw [min_eq_left h2, min_eq_left (by linarith)]
            ring
          · rw [min_eq_right h2, min_eq_right (by linarith)]
      · dsimp [y', nextStart']
        rw [Function.update_of_ne hkq, Function.update_of_ne hkq]
        exact hy k
    have hy'j_lt : y' j < P j := by
      by_cases hqj : iq.job = j
      · subst hqj
        rw [hy' iq.job]
        have hns'_val : nextStart' iq.job = iq.start + iq.len := by simp [nextStart']
        rw [hns'_val]
        have hlt_end : α * (iq.start + iq.len) < P iq.job := hnotdone iq hiq_mem rfl
        exact lt_of_le_of_lt (min_le_right _ _) hlt_end
      · dsimp [y']
        rw [Function.update_of_ne (Ne.symm hqj)]
        exact hyj_lt
    rw [havail_eq, ih L₂ nextStart' y' P j hns'0 hP0 hy'
      (fun iq' hiq' ↦ hlen iq' (List.mem_cons_of_mem _ hiq'))
      (fun iq' hiq' hqj ↦ hnotdone iq' (List.mem_cons_of_mem _ hiq') hqj)
      hseq_tail hy'j_lt, add_assoc]

/-- Pathwise completion time of job `j` under `quantumPolicy (scaledGippQuanta α μ_pred)` when
`0 ≤ α`, `0 ≤ P k` for all `k`, and `P j ≤ α * maxSupport (μ_pred j)`. -/
theorem completionTime_scaledGipp_toReal {J : Type*} [Fintype J]
    {μ_pred : J → Measure ℝ} (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    {α : ℝ} (hα : 0 ≤ α) {P : J → ℝ} (hP0 : ∀ k, 0 ≤ P k)
    {j : J} (hPcap : P j ≤ α * maxSupport (μ_pred j)) :
    (completionTime (quantumPolicy (scaledGippQuanta α μ_pred)).y P j).toReal =
      ∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
        (Ioi (α * jobStart (μ_pred j) idx)).indicator
          (fun _ ↦ ((gippBlock μ_pred j idx).map
            (fun iq ↦ scaledQuantumContrib α iq P)).sum) (P j) := by
  classical
  have htot : totalQuantumLen (scaledGippQuanta α μ_pred) j = α * maxSupport (μ_pred j) :=
    totalQuantumLen_scaledGippQuanta hμ_pred hα j
  rw [completionTime_quantumPolicy_eq (scaledGippQuanta α μ_pred) (hP0 j) (htot ▸ hPcap),
    ENNReal.toReal_ofReal (quantumRunTimeAux_nonneg 0 _ P j)]
  rcases eq_or_lt_of_le (hP0 j) with hPj0 | hPj_pos
  · have hrun0 : quantumRunTimeAux 0 (scaledGippQuanta α μ_pred) P j = 0 := by
      cases hq : scaledGippQuanta α μ_pred with
      | nil => simp [quantumRunTimeAux_nil]
      | cons q qs => simp [quantumRunTimeAux_cons, ← hPj0]
    rw [hrun0]
    symm
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    have hidx_lt : idx < numQuanta (μ_pred j) := Finset.mem_range.mp hidx
    have hlen_pos0 : 0 < numQuanta (μ_pred j) := Nat.zero_lt_of_lt hidx_lt
    have hstart0 : 0 ≤ jobStart (μ_pred j) idx :=
      (jobStart_zero_eq (hμ_pred j) hlen_pos0).symm ▸
        jobStart_mono (hμ_pred j) (Nat.zero_le idx) hidx_lt
    have hnot : P j ∉ Ioi (α * jobStart (μ_pred j) idx) := by
      rw [← hPj0, mem_Ioi, not_lt]
      exact mul_nonneg hα hstart0
    exact Set.indicator_of_notMem hnot _
  · have hlen_pos : 0 < numQuanta (μ_pred j) := by
      by_contra hle
      push Not at hle
      have hnil : jobQuantumPairs (μ_pred j) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← numQuanta_eq]; omega)
      have hmax0 : maxSupport (μ_pred j) = 0 := by
        have hsum := (jobQuantumPairs_support_and_complete (hμ_pred j)).2
        rw [hnil] at hsum
        simpa using hsum.symm
      rw [hmax0, mul_zero] at hPcap
      linarith
    have hex_idx : ∃ idx < numQuanta (μ_pred j),
        α * jobStart (μ_pred j) idx < P j ∧
          P j ≤ α * (jobStart (μ_pred j) idx + jobLen (μ_pred j) idx) := by
      have hlast_idx : numQuanta (μ_pred j) - 1 < numQuanta (μ_pred j) :=
        Nat.sub_lt hlen_pos Nat.zero_lt_one
      have hlast_sum := jobStart_last_add_jobLen_eq (hμ_pred j) hlen_pos
      have hex_le : ∃ idx < numQuanta (μ_pred j),
          P j ≤ α * (jobStart (μ_pred j) idx + jobLen (μ_pred j) idx) :=
        ⟨numQuanta (μ_pred j) - 1, hlast_idx, by rwa [hlast_sum]⟩
      let idxStar := Nat.find hex_le
      have hspec := Nat.find_spec hex_le
      refine ⟨idxStar, hspec.1, ?_, hspec.2⟩
      cases hidx_eq : idxStar with
      | zero =>
        rw [jobStart_zero_eq (hμ_pred j) hlen_pos, mul_zero]
        exact hPj_pos
      | succ m =>
        have hsucc_lt : m + 1 < numQuanta (μ_pred j) := by omega
        have hm_lt : m < numQuanta (μ_pred j) := Nat.lt_of_succ_lt hsucc_lt
        have hm_not : α * (jobStart (μ_pred j) m + jobLen (μ_pred j) m) < P j := by
          have hmin := Nat.find_min hex_le (show m < idxStar by omega)
          push Not at hmin
          exact hmin hm_lt
        rwa [← jobStart_add_jobLen_eq_succ (hμ_pred j) hsucc_lt]
    rcases hex_idx with ⟨idxStar, hidxStar_lt, hgt_start, hle_end⟩
    have hrhs_eq :
        (∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
          (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ ((gippBlock μ_pred j idx).map
              (fun iq ↦ scaledQuantumContrib α iq P)).sum) (P j)) =
        ((gippPrefix μ_pred j idxStar).map (fun iq ↦ scaledQuantumContrib α iq P)).sum := by
      have hsplit : Finset.range (numQuanta (μ_pred j)) =
          Finset.range (idxStar + 1) ∪ Finset.Ico (idxStar + 1) (numQuanta (μ_pred j)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (idxStar + 1))
          (Finset.Ico (idxStar + 1) (numQuanta (μ_pred j))) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail0 : ∑ idx ∈ Finset.Ico (idxStar + 1) (numQuanta (μ_pred j)),
          (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ ((gippBlock μ_pred j idx).map
              (fun iq ↦ scaledQuantumContrib α iq P)).sum) (P j) = 0 := by
        refine Finset.sum_eq_zero fun idx hidx ↦ ?_
        rw [Finset.mem_Ico] at hidx
        have hidx_gt : idxStar < idx := hidx.1
        have hnot : P j ∉ Ioi (α * jobStart (μ_pred j) idx) := by
          rw [mem_Ioi, not_lt]
          have hge := mul_le_mul_of_nonneg_left
            (jobStart_add_jobLen_le (hμ_pred j) hidx_gt hidx.2) hα
          exact hle_end.trans hge
        exact Set.indicator_of_notMem hnot _
      rw [htail0, add_zero]
      have hhead_eq : ∑ idx ∈ Finset.range (idxStar + 1),
          (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ ((gippBlock μ_pred j idx).map
              (fun iq ↦ scaledQuantumContrib α iq P)).sum) (P j) =
          ∑ idx ∈ Finset.range (idxStar + 1),
            ((gippBlock μ_pred j idx).map (fun iq ↦ scaledQuantumContrib α iq P)).sum := by
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        have hidx_le : idx ≤ idxStar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx)
        have hmem_ioi : P j ∈ Ioi (α * jobStart (μ_pred j) idx) := by
          rw [mem_Ioi]
          have hle := mul_le_mul_of_nonneg_left
            (jobStart_mono (hμ_pred j) hidx_le hidxStar_lt) hα
          exact lt_of_le_of_lt hle hgt_start
        exact Set.indicator_of_mem hmem_ioi _
      rw [hhead_eq, Finset.sum_range, ← List.sum_ofFn]
      have hmap_range : (List.ofFn fun idx : Fin (idxStar + 1) ↦
            ((gippBlock μ_pred j idx.1).map (fun iq ↦ scaledQuantumContrib α iq P)).sum) =
          (List.range (idxStar + 1)).map
            (fun idx ↦ ((gippBlock μ_pred j idx).map
              (fun iq ↦ scaledQuantumContrib α iq P)).sum) := by
        rw [List.ext_getElem_iff]
        refine ⟨by simp, fun i hi1 hi2 ↦ ?_⟩
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hflat_sum : ∀ L : List ℕ,
          (L.map fun idx ↦ ((gippBlock μ_pred j idx).map
            (fun iq ↦ scaledQuantumContrib α iq P)).sum).sum =
          ((L.flatMap (gippBlock μ_pred j)).map
            (fun iq ↦ scaledQuantumContrib α iq P)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih => simp [ih]
      rw [hmap_range, hflat_sum,
        flatMap_gippBlock_eq_gippPrefix hμ_pred j idxStar hidxStar_lt]
    rw [hrhs_eq]
    set posStar := gippPos μ_pred j idxStar
    have hpos_lt : posStar < (gippOrder μ_pred).length := gippPos_lt μ_pred j hidxStar_lt
    have hsplit_ord : scaledGippQuanta α μ_pred =
        ((gippPrefix μ_pred j idxStar).map (IndexedQuantum.toScaledQuantum α)) ++
        (((gippOrder μ_pred).drop (posStar + 1)).map (IndexedQuantum.toScaledQuantum α)) := by
      rw [scaledGippQuanta_def, gippPrefix_def, ← List.map_append, List.take_append_drop]
    rw [hsplit_ord]
    have hpref_sub : (gippPrefix μ_pred j idxStar).Sublist (gippOrder μ_pred) :=
      List.take_sublist _ _
    have htake_pos_sub : ((gippOrder μ_pred).take posStar).Sublist (gippOrder μ_pred) :=
      List.take_sublist _ _
    have htake_pos_j_lt : ∀ iq ∈ (gippOrder μ_pred).take posStar, iq.job = j →
        ∃ ia < idxStar, ∃ hia : ia < numQuanta (μ_pred j),
          iq = (jobIndexedQuanta μ_pred j)[ia]'(by rw [jobIndexedQuanta_length]; exact hia) := by
      intro iq hiq hjob
      have hm := (mem_gippOrder_iff μ_pred iq).mp (htake_pos_sub.subset hiq)
      rw [hjob] at hm
      simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
      rcases hm with ⟨ia, hia, heq⟩
      have hia_n : ia < numQuanta (μ_pred j) := (numQuanta_eq _).symm ▸ hia
      refine ⟨ia, ?_, hia_n, ?_⟩
      · by_contra hge
        push Not at hge
        have hpos_ia_lt := gippPos_lt μ_pred j hia_n
        have hpos_order : posStar ≤ gippPos μ_pred j ia := by
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact le_rfl
          · exact (gippPos_strictMono hμ_pred j hgt hia_n).le
        have heq_ia : (gippOrder μ_pred)[gippPos μ_pred j ia]'hpos_ia_lt = iq := by
          rw [gippPos_getElem μ_pred j hia_n, jobIndexedQuanta_getElem _ _ _ hia]
          exact heq
        rw [List.mem_iff_getElem] at hiq
        rcases hiq with ⟨m, hm_len, hm_eq⟩
        simp only [List.length_take, List.getElem_take] at hm_len hm_eq
        have hm_lt_pos : m < posStar := lt_of_lt_of_le hm_len (Nat.min_le_left _ _)
        have hm_lt_all : m < (gippOrder μ_pred).length := by omega
        have hnd := List.pairwise_iff_getElem.mp (gippOrder_nodup μ_pred)
          m (gippPos μ_pred j ia) hm_lt_all hpos_ia_lt (by omega)
        exact hnd (hm_eq.trans heq_ia.symm)
      · rw [jobIndexedQuanta_getElem _ _ _ hia]
        exact heq.symm
    have hcap_pref : P j ≤ 0 + totalQuantumLen
        ((gippPrefix μ_pred j idxStar).map (IndexedQuantum.toScaledQuantum α)) j := by
      rw [zero_add]
      have hall_in_pref : ∀ (ia : ℕ) (hia : ia < numQuanta (μ_pred j)), ia ≤ idxStar →
          (jobIndexedQuanta μ_pred j)[ia]'(by rw [jobIndexedQuanta_length]; exact hia) ∈
            gippPrefix μ_pred j idxStar := by
        intro ia hia hia_le
        rw [← gippPos_getElem μ_pred j hia, List.mem_iff_getElem]
        have hpos_le : gippPos μ_pred j ia ≤ posStar := by
          rcases eq_or_lt_of_le hia_le with rfl | hlt
          · exact le_rfl
          · exact (gippPos_strictMono hμ_pred j hlt hidxStar_lt).le
        have hlt_take : gippPos μ_pred j ia < (gippPrefix μ_pred j idxStar).length := by
          rw [gippPrefix_def, List.length_take]; omega
        exact ⟨gippPos μ_pred j ia, hlt_take, by simp [gippPrefix_def]⟩
      have hnd_pref : (gippPrefix μ_pred j idxStar).Nodup :=
        hpref_sub.nodup (gippOrder_nodup μ_pred)
      have htot_sum : totalQuantumLen
          ((gippPrefix μ_pred j idxStar).map (IndexedQuantum.toScaledQuantum α)) j =
          ∑ iq ∈ (gippPrefix μ_pred j idxStar).toFinset,
            if iq.job = j then α * iq.len else 0 := by
        have hlist : ∀ L : List (IndexedQuantum J),
            (∀ iq ∈ L, 0 ≤ iq.len) →
            totalQuantumLen (L.map (IndexedQuantum.toScaledQuantum α)) j =
              (L.map fun iq ↦ if iq.job = j then α * iq.len else 0).sum := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons iq iqs ih =>
            intro hlen
            simp only [List.map_cons]
            by_cases hqj : iq.job = j
            · have hqj' : (iq.toScaledQuantum α).job = j := by simpa using hqj
              rw [totalQuantumLen_cons_eq _ hqj',
                ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))]
              simp [hqj, max_eq_right (mul_nonneg hα (hlen iq (List.mem_cons_self ..)))]
            · have hqj' : (iq.toScaledQuantum α).job ≠ j := by simpa using hqj
              rw [totalQuantumLen_cons_ne _ hqj',
                ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))]
              simp [hqj]
        rw [hlist _ (fun iq hiq ↦ (mem_gippOrder_len_pos hμ_pred (hpref_sub.subset hiq)).le),
          List.sum_toFinset _ hnd_pref]
      rw [htot_sum]
      let emb : ℕ → IndexedQuantum J := fun ia ↦
        if h : ia < numQuanta (μ_pred j) then
          (jobIndexedQuanta μ_pred j)[ia]'(by rw [jobIndexedQuanta_length]; exact h)
        else { job := j, idx := ia, start := 0, len := 0, qRank := 0 }
      have hinj : Set.InjOn emb (Finset.range (idxStar + 1) : Set ℕ) := by
        intro a ha b hb heq
        have ha' : a < numQuanta (μ_pred j) := lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hidxStar_lt
        have hb' : b < numQuanta (μ_pred j) := lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hidxStar_lt
        simp only [emb, ha', hb', ↓reduceDIte] at heq
        have hidx_eq := congrArg IndexedQuantum.idx heq
        simp only [jobIndexedQuanta_def, List.getElem_mapIdx] at hidx_eq
        exact hidx_eq
      have hsum_le :
          (∑ ia ∈ Finset.range (idxStar + 1), α * jobLen (μ_pred j) ia) ≤
            ∑ iq ∈ (gippPrefix μ_pred j idxStar).toFinset,
              if iq.job = j then α * iq.len else 0 := by
        have hrew : ∑ ia ∈ Finset.range (idxStar + 1), α * jobLen (μ_pred j) ia =
            ∑ ia ∈ Finset.range (idxStar + 1),
              (fun iq : IndexedQuantum J ↦ if iq.job = j then α * iq.len else 0) (emb ia) := by
          refine Finset.sum_congr rfl fun ia hia ↦ ?_
          have hia' : ia < numQuanta (μ_pred j) := lt_of_le_of_lt
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hia)) hidxStar_lt
          rw [jobLen_eq (μ_pred j) hia']
          simp only [emb, hia', ↓reduceDIte, jobIndexedQuanta_def, List.getElem_mapIdx, ↓reduceIte]
          rfl
        have himg := Finset.sum_image
          (f := fun iq : IndexedQuantum J ↦ if iq.job = j then α * iq.len else 0)
          (s := Finset.range (idxStar + 1)) (g := emb) (fun a ha b hb hab ↦ hinj ha hb hab)
        rw [hrew, ← himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun iq hiq _ ↦ ?_
        · intro iq hiq
          rcases Finset.mem_image.mp hiq with ⟨ia, hia, rfl⟩
          have hia' : ia < numQuanta (μ_pred j) := lt_of_le_of_lt
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hia)) hidxStar_lt
          simp only [emb, hia', ↓reduceDIte, List.mem_toFinset]
          exact hall_in_pref ia hia' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hia))
        · split_ifs
          · rw [List.mem_toFinset] at hiq
            exact mul_nonneg hα (mem_gippOrder_len_pos hμ_pred (hpref_sub.subset hiq)).le
          · exact le_rfl
      have hrange_sum : ∑ ia ∈ Finset.range (idxStar + 1), α * jobLen (μ_pred j) ia =
          α * (jobStart (μ_pred j) idxStar + jobLen (μ_pred j) idxStar) := by
        rw [← Finset.mul_sum, Finset.sum_range_succ, add_comm]
        congr 1
        rw [jobStart_eq (μ_pred j) hidxStar_lt,
          jobQuantumPairs_start_eq_sum (hμ_pred j) idxStar hidxStar_lt]
        have hidx_len : idxStar < (jobQuantumPairs (μ_pred j)).length :=
          (numQuanta_eq _).symm ▸ hidxStar_lt
        have htake_sum : (((jobQuantumPairs (μ_pred j)).take idxStar).map Prod.snd).sum =
            ∑ ia ∈ Finset.range idxStar, jobLen (μ_pred j) ia := by
          rw [Finset.sum_range, ← List.sum_ofFn]
          congr 1
          rw [List.ext_getElem_iff]
          refine ⟨by simp [hidx_len.le], fun i hi1 hi2 ↦ ?_⟩
          have hi_lt : i < numQuanta (μ_pred j) := by
            simp only [List.length_map, List.length_take] at hi1
            rw [numQuanta_eq]
            omega
          simp [jobLen_eq (μ_pred j) hi_lt]
          rfl
        rw [htake_sum, add_comm]
      exact hle_end.trans (hrange_sum ▸ hsum_le)
    rw [quantumRunTimeAux_append_done 0 _ _ P j (fun _ ↦ le_rfl) hcap_pref]
    set iqStar := (gippOrder μ_pred)[posStar]'hpos_lt
    have hiqStar_eq : iqStar =
        (jobIndexedQuanta μ_pred j)[idxStar]'(by rw [jobIndexedQuanta_length]; exact hidxStar_lt) :=
      gippPos_getElem μ_pred j hidxStar_lt
    have hpref_snoc :
        gippPrefix μ_pred j idxStar = (gippOrder μ_pred).take posStar ++ [iqStar] := by
      change (gippOrder μ_pred).take (posStar + 1) = (gippOrder μ_pred).take posStar ++ [iqStar]
      rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt]
      simp [iqStar]
    have htake_notdone : ∀ iq ∈ (gippOrder μ_pred).take posStar, iq.job = j →
        α * (iq.start + iq.len) < P j := by
      intro iq hiq hjob
      rcases htake_pos_j_lt iq hiq hjob with ⟨ia, hia_lt, hia, rfl⟩
      have hsum_le :
          jobStart (μ_pred j) ia + jobLen (μ_pred j) ia ≤ jobStart (μ_pred j) idxStar :=
        jobStart_add_jobLen_le (hμ_pred j) hia_lt hidxStar_lt
      have hmul_le : α * (jobStart (μ_pred j) ia + jobLen (μ_pred j) ia) ≤
          α * jobStart (μ_pred j) idxStar :=
        mul_le_mul_of_nonneg_left hsum_le hα
      have hstart_eq : ((jobIndexedQuanta μ_pred j)[ia]'(by
          rw [jobIndexedQuanta_length]; exact hia)).start = jobStart (μ_pred j) ia := by
        rw [jobStart_eq (μ_pred j) hia]
        simp [jobIndexedQuanta_def]
        rfl
      have hlen_eq : ((jobIndexedQuanta μ_pred j)[ia]'(by
          rw [jobIndexedQuanta_length]; exact hia)).len = jobLen (μ_pred j) ia := by
        rw [jobLen_eq (μ_pred j) hia]
        simp [jobIndexedQuanta_def]
        rfl
      rw [hstart_eq, hlen_eq]
      exact lt_of_le_of_lt hmul_le hgt_start
    have hseq_pref :
        ValidStartSeq (fun _ ↦ 0) ((gippOrder μ_pred).take posStar ++ [iqStar]) := by
      rw [← hpref_snoc]
      change ValidStartSeq (fun _ ↦ 0) ((gippOrder μ_pred).take (posStar + 1))
      exact validStartSeq_take_gippOrder hμ_pred (posStar + 1)
    obtain ⟨hseq_take, hseq_star⟩ :=
      (validStartSeq_append ((gippOrder μ_pred).take posStar) [iqStar] (fun _ ↦ 0)).mp hseq_pref
    rw [hpref_snoc]
    conv_rhs => rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [quantumRunTimeAux_validStartSeq_append hα ((gippOrder μ_pred).take posStar) [iqStar]
      (fun _ ↦ 0) 0 P j (fun _ ↦ le_rfl) hP0 (fun k ↦ by simp [hP0 k])
      (fun iq hiq ↦ (mem_gippOrder_len_pos hμ_pred (htake_pos_sub.subset hiq)).le)
      (fun iq hiq hjob ↦ htake_notdone iq hiq hjob) hseq_take hPj_pos]
    congr 1
    have hiqStar_job : iqStar.job = j := by simp [hiqStar_eq, jobIndexedQuanta_def]
    have hiqStar_start :
        iqStar.start = finalStart (fun _ ↦ 0) ((gippOrder μ_pred).take posStar) j := by
      have h1 := hseq_star.1
      rwa [hiqStar_job] at h1
    have hiqStar_len0 : 0 ≤ iqStar.len :=
      (mem_gippOrder_len_pos hμ_pred (List.getElem_mem hpos_lt)).le
    have hstart_lt_Pj : α * iqStar.start < P j := by
      have hs : iqStar.start = jobStart (μ_pred j) idxStar := by
        rw [jobStart_eq (μ_pred j) hidxStar_lt]
        simp [hiqStar_eq, jobIndexedQuanta_def]
        rfl
      rwa [hs]
    simp only [List.map_singleton, quantumRunTimeAux_cons, quantumRunTimeAux_nil,
      IndexedQuantum.toScaledQuantum_job, IndexedQuantum.toScaledQuantum_len, hiqStar_job]
    have hy_star : min (P j) (α * finalStart (fun _ ↦ 0) ((gippOrder μ_pred).take posStar) j) =
        α * iqStar.start := by
      rw [← hiqStar_start, min_eq_right hstart_lt_Pj.le]
    simp only [hy_star, add_zero]
    dsimp [scaledQuantumContrib]
    rw [hiqStar_job, Set.indicator_of_mem hstart_lt_Pj]
    simp only [not_le.mpr hstart_lt_Pj, ↓reduceIte, max_eq_right (mul_nonneg hα hiqStar_len0)]
    exact max_eq_right (le_min (sub_nonneg.mpr hstart_lt_Pj.le) (mul_nonneg hα hiqStar_len0))

/-! ### Finite-support product expectation and closed-form cost (`lem: closed-form-gipp`) -/

/-- Evaluates an expectation under `jobMeasure μ` over finitely-supported distributions as a finite
product-atom sum over `Fintype.piFinset (fun k ↦ atoms (μ k))`. -/
lemma integral_jobMeasure_eq_sum_piFinset {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) (F : (J → ℝ) → ℝ) :
    (∫ P, F P ∂jobMeasure μ) =
      ∑ P ∈ Fintype.piFinset (fun k ↦ atoms (μ k)),
        (∏ k : J, (μ k).real {P k}) * F P := by
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  have hprob_job : IsProbabilityMeasure (jobMeasure μ) := isProbabilityMeasure_jobMeasure μ
  let Ω := Fintype.piFinset (fun k : J ↦ atoms (μ k))
  have hae : ∀ᵐ P ∂jobMeasure μ, P ∈ (Ω : Set (J → ℝ)) := by
    filter_upwards [ae_mem_atoms_jobMeasure hμ] with P hP
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hP)
  have hcompl0 : jobMeasure μ (Ω : Set (J → ℝ))ᶜ = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
  have hint : Integrable F (jobMeasure μ) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ω : Set (J → ℝ)), integrableOn_union]
    exact ⟨IntegrableOn.of_finite (Finset.finite_toSet Ω), IntegrableOn.of_measure_zero hcompl0⟩
  have hsplit : (∫ P, F P ∂jobMeasure μ) =
      (∫ P in (Ω : Set (J → ℝ)), F P ∂jobMeasure μ) +
        ∫ P in (Ω : Set (J → ℝ))ᶜ, F P ∂jobMeasure μ :=
    (integral_add_compl (Finset.measurableSet Ω) hint).symm
  rw [hsplit, setIntegral_measure_zero _ hcompl0, add_zero]
  have hfin : ∀ S : Finset (J → ℝ),
      (∫ P in (S : Set (J → ℝ)), F P ∂jobMeasure μ) =
        ∑ P ∈ S, (∏ k : J, (μ k).real {P k}) * F P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hdisj : Disjoint ({a} : Set (J → ℝ)) (S : Set (J → ℝ)) :=
        Set.disjoint_singleton_left.mpr (by simpa using ha)
      have hint_a : IntegrableOn F {a} (jobMeasure μ) :=
        IntegrableOn.of_finite (Set.finite_singleton a)
      have hint_S : IntegrableOn F (S : Set (J → ℝ)) (jobMeasure μ) :=
        IntegrableOn.of_finite (Finset.finite_toSet S)
      have hsing : (∫ P in ({a} : Set (J → ℝ)), F P ∂jobMeasure μ) =
          (∏ k : J, (μ k).real {a k}) * F a := by
        have hcongr : (∫ P in ({a} : Set (J → ℝ)), F P ∂jobMeasure μ) =
            ∫ _ in ({a} : Set (J → ℝ)), F a ∂jobMeasure μ :=
          setIntegral_congr_fun (measurableSet_singleton a)
            (fun P hP ↦ congrArg F (Set.mem_singleton_iff.mp hP))
        rw [hcongr, setIntegral_const, smul_eq_mul, jobMeasure_def, measureReal_def,
          Measure.pi_singleton, ENNReal.toReal_prod]
        rfl
      rw [Finset.coe_insert, Set.insert_eq,
        setIntegral_union hdisj (Finset.measurableSet S) hint_a hint_S,
        hsing, Finset.sum_insert ha, ih]
  exact hfin Ω

/-- Closed-form expected total completion time of `quantumPolicy (scaledGippQuanta α μ_pred)` on
true instance `μ_true` when `∀ j, maxSupport (μ_true j) ≤ α * maxSupport (μ_pred j)`
(`general-error-arxiv.tex:151-154`). -/
theorem expectedCost_scaledGipp_eq {J : Type*} [Fintype J]
    {μ_true μ_pred : J → Measure ℝ}
    (hμ_true : ∀ k, IsFiniteSupportNonnegDist (μ_true k))
    (hμ_pred : ∀ k, IsFiniteSupportNonnegDist (μ_pred k))
    {α : ℝ} (hα : 0 ≤ α)
    (hcap : ∀ k, maxSupport (μ_true k) ≤ α * maxSupport (μ_pred k)) :
    expectedCost μ_true (quantumPolicy (scaledGippQuanta α μ_pred)) =
      ENNReal.ofReal (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
        ((gippBlock μ_pred j idx).map fun iq ↦
          ∫ P, (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ_true).sum) := by
  classical
  have hprob_true : ∀ k, IsProbabilityMeasure (μ_true k) :=
    fun k ↦ (hμ_true k).isProbabilityMeasure
  have hprob_job : IsProbabilityMeasure (jobMeasure μ_true) :=
    isProbabilityMeasure_jobMeasure μ_true
  rw [expectedCost_def]
  have hae_atoms := ae_mem_atoms_jobMeasure hμ_true
  let Ω := Fintype.piFinset (fun k : J ↦ atoms (μ_true k))
  have hterm : ∀ j : J,
      (∫⁻ P, completionTime (quantumPolicy (scaledGippQuanta α μ_pred)).y P j
        ∂jobMeasure μ_true) =
        ENNReal.ofReal (∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
          ((gippBlock μ_pred j idx).map fun iq ↦
            ∫ P, (Ioi (α * jobStart (μ_pred j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ_true).sum) := by
    intro j
    let g_j : (J → ℝ) → ℝ := fun P ↦
      ∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
        (Ioi (α * jobStart (μ_pred j) idx)).indicator
          (fun _ ↦ ((gippBlock μ_pred j idx).map
            (fun iq ↦ scaledQuantumContrib α iq P)).sum) (P j)
    have hae_eq :
        (fun P ↦ completionTime (quantumPolicy (scaledGippQuanta α μ_pred)).y P j)
          =ᵐ[jobMeasure μ_true] fun P ↦ ENNReal.ofReal (g_j P) := by
      filter_upwards [hae_atoms] with P hP
      have hP0 : ∀ k, 0 ≤ P k := fun k ↦ nonneg_of_mem_atoms (hμ_true k) (hP k)
      have hPcap : P j ≤ α * maxSupport (μ_pred j) :=
        (le_maxSupport_of_mem_atoms (hμ_true j) (hP j)).trans (hcap j)
      have hfin : completionTime (quantumPolicy (scaledGippQuanta α μ_pred)).y P j ≠ ⊤ := by
        rw [completionTime_quantumPolicy_eq (scaledGippQuanta α μ_pred) (hP0 j)
          ((totalQuantumLen_scaledGippQuanta hμ_pred hα j).symm ▸ hPcap)]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin,
        completionTime_scaledGipp_toReal hμ_pred hα hP0 hPcap]
    have hg_nonneg : ∀ P, 0 ≤ g_j P := by
      intro P
      refine Finset.sum_nonneg fun idx _ ↦ ?_
      by_cases hx : α * jobStart (μ_pred j) idx < P j
      · rw [Set.indicator_of_mem hx]
        exact List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨iq, hiq, rfl⟩
          exact scaledQuantumContrib_nonneg hα
            (mem_gippOrder_len_pos hμ_pred ((gippBlock_sublist μ_pred j idx).subset hiq)).le P
      · rw [Set.indicator_of_notMem hx]
    have hg_meas : Measurable g_j := by
      refine Finset.measurable_sum _ fun idx _ ↦ ?_
      refine Measurable.indicator ?_ (measurableSet_Ioi.preimage (measurable_pi_apply j))
      have hlist_meas : ∀ L : List (IndexedQuantum J),
          Measurable fun P : J → ℝ ↦ (L.map fun iq ↦ scaledQuantumContrib α iq P).sum := by
        intro L
        induction L with
        | nil => simp [measurable_const]
        | cons iq iqs ih =>
          simp only [List.map_cons, List.sum_cons, scaledQuantumContrib]
          refine Measurable.add ?_ ih
          refine Measurable.indicator ?_
            (measurableSet_Ioi.preimage (measurable_pi_apply iq.job))
          exact ((measurable_pi_apply iq.job).sub measurable_const).min measurable_const
      exact hlist_meas (gippBlock μ_pred j idx)
    have hg_int : Integrable g_j (jobMeasure μ_true) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable
        (∑ idx ∈ Finset.range (numQuanta (μ_pred j)),
          ((gippBlock μ_pred j idx).map fun iq ↦ α * max 0 iq.len).sum)
        (Filter.Eventually.of_forall fun P ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nonneg P)]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      by_cases hx : α * jobStart (μ_pred j) idx < P j
      · rw [Set.indicator_of_mem hx]
        have hlist_le : ∀ L : List (IndexedQuantum J),
            (L.map fun iq ↦ scaledQuantumContrib α iq P).sum ≤
              (L.map fun iq ↦ α * max 0 iq.len).sum := by
          intro L
          induction L with
          | nil => simp
          | cons iq iqs ih =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ ih
            dsimp [scaledQuantumContrib]
            by_cases hxq : α * iq.start < P iq.job
            · rw [Set.indicator_of_mem hxq]
              exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
            · rw [Set.indicator_of_notMem hxq]
              exact mul_nonneg hα (le_max_left _ _)
        exact hlist_le (gippBlock μ_pred j idx)
      · rw [Set.indicator_of_notMem hx]
        exact List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨iq, _, rfl⟩
          exact mul_nonneg hα (le_max_left _ _)
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
      integral_jobMeasure_eq_sum_piFinset hμ_true]
    congr 1
    simp_rw [g_j, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hlist_comm : ∀ L : List (IndexedQuantum J),
        (∑ P ∈ Ω, (∏ k : J, (μ_true k).real {P k}) *
          (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ (L.map fun iq ↦ scaledQuantumContrib α iq P).sum) (P j)) =
        (L.map fun iq ↦ ∑ P ∈ Ω, (∏ k : J, (μ_true k).real {P k}) *
          (Ioi (α * jobStart (μ_pred j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib α iq P) (P j)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons iq iqs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        by_cases hx : α * jobStart (μ_pred j) idx < P j
        · simp [Set.indicator_of_mem (show P j ∈ Ioi _ from hx), mul_add]
        · simp [Set.indicator_of_notMem (show P j ∉ Ioi _ from hx)]
    rw [hlist_comm]
    congr 1
    refine List.map_congr_left fun iq _ ↦ ?_
    exact (integral_jobMeasure_eq_sum_piFinset hμ_true _).symm
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← ENNReal.ofReal_sum_of_nonneg]
  intro j _
  refine Finset.sum_nonneg fun idx _ ↦ List.sum_nonneg fun r hr ↦ ?_
  rcases List.mem_map.mp hr with ⟨iq, hiq, rfl⟩
  have hlen0 : 0 ≤ iq.len :=
    (mem_gippOrder_len_pos hμ_pred ((gippBlock_sublist μ_pred j idx).subset hiq)).le
  refine integral_nonneg fun P ↦ ?_
  by_cases hx : α * jobStart (μ_pred j) idx < P j
  · rw [Set.indicator_of_mem (show P j ∈ Ioi _ from hx)]
    exact scaledQuantumContrib_nonneg hα hlen0 P
  · simp [Set.indicator_of_notMem (show P j ∉ Ioi _ from hx)]

/-- Factorization of a single cross-job block term under independence of `P j` and `P k` (`k ≠ j`).
-/
lemma integral_indicator_scaledQuantumContrib_of_ne {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k))
    {α : ℝ} {j : J} {y : ℝ} {iq : IndexedQuantum J} (hne : iq.job ≠ j) :
    (∫ P, (Ioi y).indicator (fun _ ↦ scaledQuantumContrib α iq P) (P j) ∂jobMeasure μ) =
      (μ j).real (Ioi y) * workGain (μ iq.job) (α * iq.len) (α * iq.start) := by
  classical
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  rw [integral_jobMeasure_eq_sum_piFinset hμ]
  let φ : J → ℝ → ℝ := fun m x ↦
    (μ m).real {x} *
      ((if m = j then (Ioi y).indicator (fun _ ↦ (1 : ℝ)) x else 1) *
       (if m = iq.job then
         (Ioi (α * iq.start)).indicator (fun z ↦ min (z - α * iq.start) (α * iq.len)) x else 1))
  have hterm_eq : ∀ P : J → ℝ,
      (∏ m : J, (μ m).real {P m}) *
        (Ioi y).indicator (fun _ ↦ scaledQuantumContrib α iq P) (P j) =
      ∏ m : J, φ m (P m) := by
    intro P
    dsimp [φ]
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ m : J, if m = j then (Ioi y).indicator (fun _ ↦ (1 : ℝ)) (P m) else 1) =
        (Ioi y).indicator (fun _ ↦ (1 : ℝ)) (P j) := by
      rw [Finset.prod_ite_eq']
      simp
    have h2 : (∏ m : J, if m = iq.job then
        (Ioi (α * iq.start)).indicator
          (fun z ↦ min (z - α * iq.start) (α * iq.len)) (P m) else 1) =
        scaledQuantumContrib α iq P := by
      rw [Finset.prod_ite_eq']
      simp [scaledQuantumContrib]
    have hprod12 :
        (∏ m : J,
          (if m = j then (Ioi y).indicator (fun _ ↦ (1 : ℝ)) (P m) else 1) *
          (if m = iq.job then
            (Ioi (α * iq.start)).indicator
              (fun z ↦ min (z - α * iq.start) (α * iq.len)) (P m)
          else 1)) =
        (Ioi y).indicator (fun _ ↦ (1 : ℝ)) (P j) * scaledQuantumContrib α iq P := by
      rw [Finset.prod_mul_distrib, h1, h2]
    rw [hprod12]
    congr 1
    by_cases hx : y < P j <;> simp [Set.indicator, hx]
  simp_rw [hterm_eq]
  rw [← Finset.prod_univ_sum]
  have hother : ∀ m : J, m ≠ j → m ≠ iq.job → ∑ x ∈ atoms (μ m), φ m x = 1 := by
    intro m hmj hmk
    simp only [φ, hmj, hmk, ↓reduceIte, mul_one]
    exact sum_atoms_real (hμ m)
  have hj_sum : ∑ x ∈ atoms (μ j), φ j x = (μ j).real (Ioi y) := by
    have hj_ne : j ≠ iq.job := hne.symm
    simp only [φ, ↓reduceIte, hj_ne, mul_one]
    rw [measureReal_eq_sum_atoms (hμ j) (Ioi y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ Ioi y <;> simp [Set.indicator, hx]
  have hk_sum : ∑ x ∈ atoms (μ iq.job), φ iq.job x =
      workGain (μ iq.job) (α * iq.len) (α * iq.start) := by
    simp only [φ, hne, ↓reduceIte, one_mul]
    rw [workGain_eq_sum_atoms (hμ iq.job), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : α * iq.start < x
    · have hmem : x ∈ Ioi (α * iq.start) := hx
      simp [Set.indicator, hmem, hx]
    · have hnot : x ∉ Ioi (α * iq.start) := hx
      simp [Set.indicator, hnot, hx]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hj_sum]
  have hk_mem : iq.job ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hk_mem, hk_sum]
  have hrest : ∏ m ∈ (Finset.univ.erase j).erase iq.job, ∑ x ∈ atoms (μ m), φ m x = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have h1 := Finset.mem_erase.mp hm
    have h2 := Finset.mem_erase.mp h1.2
    exact hother m h2.1 h1.1
  rw [hrest, mul_one]

/-- Factorization of a single diagonal block term (`iq.job = j`). -/
lemma integral_indicator_scaledQuantumContrib_of_eq {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k))
    {j : J} {y : ℝ} {iq : IndexedQuantum J} (hjob : iq.job = j) (hstart : iq.start = y) :
    (∫ P, (Ioi y).indicator (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ) =
      workGain (μ j) iq.len y := by
  classical
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  rw [integral_jobMeasure_eq_sum_piFinset hμ]
  let φ : J → ℝ → ℝ := fun m x ↦
    (μ m).real {x} *
      (if m = j then (Ioi y).indicator (fun z ↦ min (z - y) iq.len) x else 1)
  have hterm_eq : ∀ P : J → ℝ,
      (∏ m : J, (μ m).real {P m}) *
        (Ioi y).indicator (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) =
      ∏ m : J, φ m (P m) := by
    intro P
    dsimp [φ]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    dsimp [scaledQuantumContrib]
    rw [hjob, hstart, one_mul, one_mul]
    by_cases hx : y < P j <;> simp [Set.indicator, hx]
  simp_rw [hterm_eq]
  rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hj_sum : ∑ x ∈ atoms (μ j), φ j x = workGain (μ j) iq.len y := by
    simp only [φ, ↓reduceIte]
    rw [workGain_eq_sum_atoms (hμ j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : y < x
    · have hmem : x ∈ Ioi y := hx
      simp [Set.indicator, hmem, hx]
    · have hnot : x ∉ Ioi y := hx
      simp [Set.indicator, hnot, hx]
  have hrest : ∏ m ∈ Finset.univ.erase j, ∑ x ∈ atoms (μ m), φ m x = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    simp only [φ, hmj, ↓reduceIte, mul_one]
    exact sum_atoms_real (hμ m)
  rw [hj_sum, hrest, mul_one]

/-- First closed-form expression of Lemma `lem: closed-form-gipp` (`arxiv-main.tex:571`):
`GIPP(I, I) = ∑_j ∑_i ∑_{(k, l) ∈ H'(j, i)} 𝔼[1_{P_j > y_{j,i}} · 1_{P_k > y_{k,l}}
  · min(P_k - y_{k,l}, q_{k,l})]`. -/
theorem gippCost_eq_sum_expectation {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) :
    gippCost μ μ =
      ENNReal.ofReal (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          ∫ P, (Ioi (jobStart (μ j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum) := by
  rw [gippCost_def, gippPolicy_def, gippQuanta_def]
  have h := expectedCost_scaledGipp_eq hμ hμ zero_le_one (fun k ↦ by simp)
  simpa only [one_mul] using h

/-- Second closed-form expression of Lemma `lem: closed-form-gipp` (`arxiv-main.tex:572`):
`GIPP(I, I) = ∑_j ∑_i ∑_{(k, l) ∈ H'(j, i)} ℙ(P_j > y_{j,i}, P_k > y_{k,l})
  · I_k(q_{k,l}, y_{k,l})`, splitting each block `H'(j, i)` into its unique self-quantum
`(j, q_{j,i})` and off-diagonal quanta `k ≠ j`. -/
theorem gippCost_eq_sum_investment {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) :
    gippCost μ μ =
      ENNReal.ofReal (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((μ j).real (Ioi (jobStart (μ j) idx)) *
            investment (μ j) (jobLen (μ j) idx) (jobStart (μ j) idx) +
          ((gippBlock μ j idx).map fun iq ↦
            if iq.job = j then 0
            else (μ j).real (Ioi (jobStart (μ j) idx)) *
              (μ iq.job).real (Ioi iq.start) * investment (μ iq.job) iq.len iq.start).sum)) := by
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hμ k).isProbabilityMeasure
  rw [gippCost_eq_sum_expectation hμ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hidx_lt : idx < numQuanta (μ j) := Finset.mem_range.mp hidx
  have hblk := mem_gippBlock_job_eq_iff hμ j hidx_lt
  set selfIq := (jobIndexedQuanta μ j)[idx]'(by rw [jobIndexedQuanta_length]; exact hidx_lt)
  have hself_job : selfIq.job = j := by simp [selfIq, jobIndexedQuanta_def]
  have hself_start : selfIq.start = jobStart (μ j) idx := by
    rw [jobStart_eq (μ j) hidx_lt]
    simp [selfIq, jobIndexedQuanta_def]
    rfl
  have hself_len : selfIq.len = jobLen (μ j) idx := by
    rw [jobLen_eq (μ j) hidx_lt]
    simp [selfIq, jobIndexedQuanta_def]
    rfl
  have hlist_eval : ∀ L : List (IndexedQuantum J),
      L.Nodup → (∀ iq ∈ L, iq ∈ gippOrder μ) →
      selfIq ∈ L → (∀ iq ∈ L, iq.job = j → iq = selfIq) →
      (L.map fun iq ↦
        ∫ P, (Ioi (jobStart (μ j) idx)).indicator
          (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum =
      (μ j).real (Ioi (jobStart (μ j) idx)) *
          investment (μ j) (jobLen (μ j) idx) (jobStart (μ j) idx) +
        (L.map fun iq ↦
          if iq.job = j then 0
          else (μ j).real (Ioi (jobStart (μ j) idx)) *
            (μ iq.job).real (Ioi iq.start) * investment (μ iq.job) iq.len iq.start).sum := by
    intro L
    induction L with
    | nil => intro _ _ hmem _; simp at hmem
    | cons iq iqs ih =>
      intro hnd hord hmem huniq
      obtain ⟨hnot_in, hnd_tail⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hqj : iq.job = j
      · have hiq_eq : iq = selfIq := huniq iq (List.mem_cons_self ..) hqj
        subst hiq_eq
        have hnot_in_tail : selfIq ∉ iqs := hnot_in
        have htail_ne : ∀ iq' ∈ iqs, iq'.job ≠ j := by
          intro iq' hiq' hq'
          exact hnot_in_tail (huniq iq' (List.mem_cons_of_mem _ hiq') hq' ▸ hiq')
        have htail_eq :
            (iqs.map fun iq' ↦
              ∫ P, (Ioi (jobStart (μ j) idx)).indicator
                (fun _ ↦ scaledQuantumContrib 1 iq' P) (P j) ∂jobMeasure μ).sum =
            (iqs.map fun iq' ↦
              if iq'.job = j then 0
              else (μ j).real (Ioi (jobStart (μ j) idx)) *
                (μ iq'.job).real (Ioi iq'.start) *
                investment (μ iq'.job) iq'.len iq'.start).sum := by
          congr 1
          refine List.map_congr_left fun iq' hiq' ↦ ?_
          have hne' := htail_ne iq' hiq'
          simp only [hne', ↓reduceIte]
          rw [integral_indicator_scaledQuantumContrib_of_ne hμ hne',
            one_mul, one_mul, ← mul_investment_eq_workGain, mul_assoc]
        simp only [hself_job, ↓reduceIte, zero_add]
        rw [integral_indicator_scaledQuantumContrib_of_eq hμ hself_job hself_start,
          hself_len, mul_investment_eq_workGain, htail_eq]
      · have hmem_tail : selfIq ∈ iqs := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd hself_job hqj
          · exact ht
        rw [integral_indicator_scaledQuantumContrib_of_ne hμ hqj,
          one_mul, one_mul, ← mul_investment_eq_workGain, mul_assoc,
          ih hnd_tail (fun x hx ↦ hord x (List.mem_cons_of_mem _ hx)) hmem_tail
            (fun x hx ↦ huniq x (List.mem_cons_of_mem _ hx))]
        simp only [hqj, ↓reduceIte]
        ring
  exact hlist_eval (gippBlock μ j idx) hblk.2.1
    (fun iq hiq ↦ (gippBlock_sublist μ j idx).subset hiq) hblk.1 hblk.2.2

end Papers.arxiv_2504_10743
