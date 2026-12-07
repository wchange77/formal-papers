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


public import Papers.arxiv_2504_10743.TwoJobGittinsDelay

/-!
# Optimality of the Gittins Index Priority Policy (`prop: gittins_opt`)

This module formalizes Theorem `prop: gittins_opt` (`arxiv-main.tex:229-231`): for any instance
`μ : J → Measure ℝ` of independent finitely-supported nonnegative job-size distributions, the
Gittins Index Priority Policy (`gippPolicy μ`) achieves the minimum expected total completion time
among all continuous-time deterministic and randomized nonanticipatory scheduling policies.

## Main declarations

- `gippCost_le_expectedCost`: `gippCost μ μ ≤ expectedCost μ π` for all deterministic
  `π : NonanticipatoryPolicy J` (`prop: gittins_opt`).
- `gippCost_eq_iInf_expectedCost`: `gippCost μ μ = ⨅ π : NonanticipatoryPolicy J, expectedCost μ π`.
- `gippCost_le_expectedCostRandomized`: `gippCost μ μ ≤ expectedCostRandomized μ ρ` for all
  randomized nonanticipatory policies `ρ`.

## Source correspondence

Corresponds to `arxiv-main.tex` (`arXiv:2504.10743v1`):

- `\label{prop: gittins_opt}` (`arxiv-main.tex:229-231`): `gippCost_le_expectedCost`,
  `gippCost_eq_iInf_expectedCost`, `gippCost_le_expectedCostRandomized`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set ENNReal

namespace Papers.arxiv_2504_10743

private def twoJobDelayOne {J : Type*} [DecidableEq J] (μ : J → Measure ℝ) (j k : J) :
    List (IndexedQuantum J) → ℝ
  | [] => 0
  | iq :: iqs =>
    (if iq.job = k then (μ j).real (Ioi (nextStartOf μ j iqs)) * workGain (μ k) iq.len iq.start
    else 0) + twoJobDelayOne μ j k iqs

private lemma twoJobDelay_eq_add_twoJobDelayOne {J : Type*} [DecidableEq J]
    (μ : J → Measure ℝ) {j k : J} (hjk : j ≠ k) :
    ∀ S : List (IndexedQuantum J), (∀ iq ∈ S, iq.job = j ∨ iq.job = k) →
      twoJobDelay μ j k S = twoJobDelayOne μ j k S + twoJobDelayOne μ k j S
  | [], _ => by simp [twoJobDelayOne]
  | iq :: iqs, hmem => by
    have hih := twoJobDelay_eq_add_twoJobDelayOne μ hjk iqs
      (fun a ha ↦ hmem a (List.mem_cons_of_mem _ ha))
    simp only [twoJobDelay_cons, twoJobDelayOne]
    rcases hmem iq (List.mem_cons_self ..) with rfl | hq
    · simp [hjk, hih]; ring
    · simp [hq, hjk.symm, hih]; ring

private lemma twoJobDelayOne_filter_eq {J : Type*} [DecidableEq J]
    (μ : J → Measure ℝ) {j k : J} :
    ∀ S : List (IndexedQuantum J),
      twoJobDelayOne μ j k (S.filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) =
        twoJobDelayOne μ j k S
  | [] => rfl
  | iq :: iqs => by
    simp only [List.filter_cons, twoJobDelayOne]
    by_cases hjk : iq.job = j ∨ iq.job = k
    · simp only [hjk, decide_true, ↓reduceIte, twoJobDelayOne]
      rw [nextStartOf_filter_eq μ j k j (Or.inl rfl) iqs, twoJobDelayOne_filter_eq μ iqs]
    · have hne_k : iq.job ≠ k := fun h ↦ hjk (Or.inr h)
      rw [decide_eq_false hjk]
      simp only [Bool.false_eq_true, ↓reduceIte, hne_k, zero_add]
      exact twoJobDelayOne_filter_eq μ iqs

private lemma twoJobDelayOne_tail_eq_zero {J : Type*} [DecidableEq J]
    {μ : J → Measure ℝ} (j k : J) (hμ : IsFiniteSupportNonnegDist (μ j)) :
    ∀ S : List (IndexedQuantum J), (∀ iq ∈ S, iq.job ≠ j) →
      twoJobDelayOne μ j k S = 0
  | [], _ => rfl
  | iq :: iqs, hne => by
    have htail : ∀ a ∈ iqs, a.job ≠ j := fun a ha ↦ hne a (List.mem_cons_of_mem _ ha)
    have hfind : iqs.find? (fun a ↦ decide (a.job = j)) = none := by
      rw [List.find?_eq_none]
      intro a ha
      simpa using htail a ha
    have hns : nextStartOf μ j iqs = maxSupport (μ j) := by
      rw [nextStartOf_def, hfind]
    simp only [twoJobDelayOne, hns, measureReal_Ioi_maxSupport hμ, zero_mul, ite_self, zero_add]
    exact twoJobDelayOne_tail_eq_zero j k hμ iqs htail

private lemma twoJobDelayOne_append_singleton_of_forall_ne {J : Type*} [DecidableEq J]
    (μ : J → Measure ℝ) {j k : J} (hjk : j ≠ k) (selfIq : IndexedQuantum J)
    (hself : selfIq.job = j) (R : List (IndexedQuantum J)) :
    ∀ B₀ : List (IndexedQuantum J), (∀ a ∈ B₀, a.job ≠ j) →
      twoJobDelayOne μ j k (B₀ ++ selfIq :: R) =
        ((B₀ ++ [selfIq]).map fun iq ↦
          if iq.job = k then (μ j).real (Ioi selfIq.start) * workGain (μ k) iq.len iq.start
          else 0).sum + twoJobDelayOne μ j k R
  | [], _ => by
    have hne : selfIq.job ≠ k := hself ▸ hjk
    simp [twoJobDelayOne, hne]
  | a :: as, hne => by
    have ha_ne : a.job ≠ j := hne a (List.mem_cons_self ..)
    have has_ne : ∀ b ∈ as, b.job ≠ j := fun b hb ↦ hne b (List.mem_cons_of_mem _ hb)
    have hfind : (as ++ selfIq :: R).find? (fun iq ↦ decide (iq.job = j)) = some selfIq := by
      rw [List.find?_append]
      have hnone : as.find? (fun iq ↦ decide (iq.job = j)) = none := by
        rw [List.find?_eq_none]
        intro b hb
        simpa using has_ne b hb
      rw [hnone]
      simp [hself]
    have hns : nextStartOf μ j (as ++ selfIq :: R) = selfIq.start := by
      rw [nextStartOf_def, hfind]
    have hih := twoJobDelayOne_append_singleton_of_forall_ne μ hjk selfIq hself R as has_ne
    simp only [List.cons_append, twoJobDelayOne, hns, List.map_cons, List.sum_cons]
    linarith

private lemma gippBlock_split_last {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) (j : J) {idx : ℕ}
    (hidx : idx < numQuanta (μ j)) :
    ∃ B₀ : List (IndexedQuantum J),
      (∀ a ∈ B₀, a.job ≠ j) ∧
      gippBlock μ j idx = B₀ ++ [(jobIndexedQuanta μ j)[idx]'(by
        rw [jobIndexedQuanta_length]; exact hidx)] := by
  have hblk := mem_gippBlock_job_eq_iff hμ j hidx
  set selfIq := (jobIndexedQuanta μ j)[idx]'(by rw [jobIndexedQuanta_length]; exact hidx)
  have hne_nil : gippBlock μ j idx ≠ [] := List.ne_nil_of_mem hblk.1
  have hdrop : (gippBlock μ j idx).dropLast ++
      [(gippBlock μ j idx).getLast hne_nil] = gippBlock μ j idx :=
    List.dropLast_append_getLast hne_nil
  have hlast : (gippBlock μ j idx).getLast hne_nil = selfIq := by
    have hp := gippPos_lt μ j hidx
    have heq := gippPos_getElem μ j hidx
    cases idx with
    | zero =>
      simp only [gippBlock_zero, gippPrefix_def] at hne_nil ⊢
      have hlen : ((gippOrder μ).take (gippPos μ j 0 + 1)).length = gippPos μ j 0 + 1 := by
        simp [Nat.min_eq_left (by omega : gippPos μ j 0 + 1 ≤ (gippOrder μ).length)]
      rw [List.getLast_eq_getElem]
      simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
      exact heq
    | succ k =>
      have hk : k < numQuanta (μ j) := Nat.lt_of_succ_lt hidx
      have hpos_lt : gippPos μ j k < gippPos μ j (k + 1) := gippPos_strictMono hμ j (by omega) hidx
      simp only [gippBlock_succ] at hne_nil ⊢
      have hlen : (((gippOrder μ).drop (gippPos μ j k + 1)).take
          (gippPos μ j (k + 1) - gippPos μ j k)).length =
          gippPos μ j (k + 1) - gippPos μ j k := by
        rw [List.length_take, List.length_drop]
        omega
      rw [List.getLast_eq_getElem]
      have hpos_eq : gippPos μ j k + 1 + (gippPos μ j (k + 1) - gippPos μ j k - 1) =
          gippPos μ j (k + 1) := by omega
      simp only [hlen, List.getElem_take, List.getElem_drop]
      have hget : ∀ a b (ha : a < (gippOrder μ).length) (hb : b < (gippOrder μ).length),
          a = b → (gippOrder μ)[a]'ha = (gippOrder μ)[b]'hb := by
        rintro a b ha hb rfl; rfl
      exact (hget _ _ _ hp hpos_eq).trans heq
  rw [hlast] at hdrop
  refine ⟨(gippBlock μ j idx).dropLast, fun a ha ↦ ?_, hdrop.symm⟩
  intro haj
  have ha_blk : a ∈ gippBlock μ j idx := hdrop ▸ List.mem_append_left _ ha
  have ha_eq := hblk.2.2 a ha_blk haj
  subst ha_eq
  have hnd := hblk.2.1
  rw [← hdrop, List.nodup_append] at hnd
  exact hnd.2.2 selfIq ha selfIq (List.mem_singleton_self _) rfl

private lemma gippOrder_split_tail {J : Type*} [Fintype J] {μ : J → Measure ℝ}
    (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) (j : J) :
    let n := numQuanta (μ j)
    let tail := if _h : 0 < n then (gippOrder μ).drop (gippPos μ j (n - 1) + 1) else gippOrder μ
    gippOrder μ = (List.range n).flatMap (gippBlock μ j) ++ tail ∧
      ∀ iq ∈ tail, iq.job ≠ j := by
  classical
  dsimp only
  by_cases hn : 0 < numQuanta (μ j)
  · simp only [hn, ↓reduceDIte]
    have hlast : numQuanta (μ j) - 1 < numQuanta (μ j) := Nat.sub_lt hn Nat.zero_lt_one
    have hflat := flatMap_gippBlock_eq_gippPrefix hμ j (numQuanta (μ j) - 1) hlast
    have hsucc : numQuanta (μ j) - 1 + 1 = numQuanta (μ j) := Nat.sub_add_cancel hn
    rw [hsucc] at hflat
    rw [hflat, gippPrefix_def]
    refine ⟨(List.take_append_drop _ _).symm, fun iq hiq hjob ↦ ?_⟩
    have hsub := List.drop_sublist (gippPos μ j (numQuanta (μ j) - 1) + 1) (gippOrder μ)
    have hm := (mem_gippOrder_iff μ iq).mp (hsub.subset hiq)
    rw [hjob] at hm
    simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
    rcases hm with ⟨ia, hia, heq⟩
    have hia_n : ia < numQuanta (μ j) := (numQuanta_def _).symm ▸ hia
    have hpos_le : gippPos μ j ia ≤ gippPos μ j (numQuanta (μ j) - 1) := by
      rcases eq_or_lt_of_le (show ia ≤ numQuanta (μ j) - 1 by omega) with rfl | hlt
      · exact le_rfl
      · exact (gippPos_strictMono hμ j hlt hlast).le
    have hpos_lt := gippPos_lt μ j hia_n
    have heq_pos : (gippOrder μ)[gippPos μ j ia]'hpos_lt = iq := by
      have hgp := gippPos_getElem μ j hia_n
      simp only [jobIndexedQuanta_def, List.getElem_mapIdx] at hgp
      exact hgp.trans heq
    rw [List.mem_iff_getElem] at hiq
    rcases hiq with ⟨m, hm_len, hm_eq⟩
    simp only [List.length_drop, List.getElem_drop] at hm_len hm_eq
    have hne := List.pairwise_iff_getElem.mp (gippOrder_nodup μ)
      (gippPos μ j ia) (gippPos μ j (numQuanta (μ j) - 1) + 1 + m) hpos_lt (by omega) (by omega)
    exact hne (heq_pos.trans hm_eq.symm)
  · have hn0 : numQuanta (μ j) = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hn, ↓reduceDIte]
    rw [hn0, List.range_zero, List.flatMap_nil, List.nil_append]
    refine ⟨rfl, fun iq hiq hjob ↦ ?_⟩
    have hm := (mem_gippOrder_iff μ iq).mp hiq
    rw [hjob] at hm
    simp only [jobIndexedQuanta_def, List.mem_mapIdx] at hm
    rcases hm with ⟨ia, hia, _⟩
    rw [← numQuanta_def, hn0] at hia
    exact Nat.not_lt_zero ia hia

private lemma directedCrossCost_eq_twoJobDelayOne {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) {j k : J} (hjk : j ≠ k) :
    twoJobDelayOne μ j k (gippOrder μ) =
      ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = k then
            (μ j).real (Ioi (jobStart (μ j) idx)) * workGain (μ k) iq.len iq.start
          else 0).sum := by
  set n := numQuanta (μ j)
  set tail := if _h : 0 < n then (gippOrder μ).drop (gippPos μ j (n - 1) + 1) else gippOrder μ
  obtain ⟨hsplit, htail_ne⟩ := gippOrder_split_tail hμ j
  change gippOrder μ = (List.range n).flatMap (gippBlock μ j) ++ tail at hsplit
  have htail0 : twoJobDelayOne μ j k tail = 0 :=
    twoJobDelayOne_tail_eq_zero j k (hμ j) tail htail_ne
  have hind : ∀ idx ≤ n,
      twoJobDelayOne μ j k (((List.range' idx (n - idx)).flatMap (gippBlock μ j)) ++ tail) =
        ∑ i ∈ Finset.Ico idx n,
          ((gippBlock μ j i).map fun iq ↦
            if iq.job = k then
              (μ j).real (Ioi (jobStart (μ j) i)) * workGain (μ k) iq.len iq.start
            else 0).sum := by
    intro idx hle
    have hd : ∃ d, n - idx = d := ⟨n - idx, rfl⟩
    rcases hd with ⟨d, hd⟩
    induction d generalizing idx with
    | zero =>
      have hidx_eq : idx = n := by omega
      subst hidx_eq
      simp [htail0]
    | succ d' ih =>
      have hidx_lt : idx < n := by omega
      have hrange' : List.range' idx (d' + 1) = idx :: List.range' (idx + 1) d' :=
        List.range'_succ
      rw [hd, hrange', List.flatMap_cons, List.append_assoc]
      obtain ⟨B₀, hB₀_ne, hblk_eq⟩ := gippBlock_split_last hμ j hidx_lt
      set selfIq := (jobIndexedQuanta μ j)[idx]'(by rw [jobIndexedQuanta_length]; exact hidx_lt)
      have hself_job : selfIq.job = j := by simp [selfIq, jobIndexedQuanta_def]
      have hself_start : selfIq.start = jobStart (μ j) idx := by
        have hlen_pairs : idx < (jobQuantumPairs (μ j)).length := (numQuanta_def _).symm ▸ hidx_lt
        simp only [selfIq, jobIndexedQuanta_def, List.getElem_mapIdx, jobStart_def, hlen_pairs,
          ↓reduceDIte]
      rw [hblk_eq, List.append_assoc, List.singleton_append]
      rw [twoJobDelayOne_append_singleton_of_forall_ne μ hjk selfIq hself_job _ B₀ hB₀_ne,
        ← hblk_eq, hself_start]
      have hd' : d' = n - (idx + 1) := by omega
      rw [hd', ih (idx + 1) hidx_lt (by omega)]
      have hico : Finset.Ico idx n = insert idx (Finset.Ico (idx + 1) n) :=
        Finset.insert_Ico_succ_left_eq_Ico hidx_lt |>.symm
      rw [hico, Finset.sum_insert (by simp)]
  have h0 := hind 0 (Nat.zero_le n)
  rw [Nat.sub_zero, ← List.range_eq_range', ← hsplit, Nat.Ico_zero_eq_range] at h0
  exact h0


private lemma sum_piFinset_prob_eq_one {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) :
    ∑ P ∈ Fintype.piFinset (fun m : J ↦ atoms (μ m)), ∏ m : J, (μ m).real {P m} = 1 := by
  have h1 := integral_jobMeasure_eq_sum_piFinset hμ (fun _ : J → ℝ ↦ (1 : ℝ))
  have hprob : IsProbabilityMeasure (jobMeasure μ) := by
    have : ∀ m, IsProbabilityMeasure (μ m) := fun m ↦ (hμ m).isProbabilityMeasure
    exact isProbabilityMeasure_jobMeasure μ
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  exact h1.symm

private lemma sum_piFinset_average_pair {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m))
    {j k : J} (hjk : j ≠ k) (G : (J → ℝ) → ℝ) :
    (∑ P ∈ Fintype.piFinset (fun m : J ↦ atoms (μ m)),
      (∏ m : J, (μ m).real {P m}) * G P) =
    ∑ P ∈ Fintype.piFinset (fun m : J ↦ atoms (μ m)), (∏ m : J, (μ m).real {P m}) *
      ∑ p₁ ∈ atoms (μ j), ∑ p₂ ∈ atoms (μ k), (μ j).real {p₁} * (μ k).real {p₂} *
        G (Function.update (Function.update P j p₁) k p₂) := by
  let Ω := Fintype.piFinset (fun m : J ↦ atoms (μ m))
  let S := Ω ×ˢ (atoms (μ j) ×ˢ atoms (μ k))
  let swap : (J → ℝ) × ℝ × ℝ → (J → ℝ) × ℝ × ℝ := fun x ↦
    (Function.update (Function.update x.1 j x.2.1) k x.2.2, x.1 j, x.1 k)
  let weight : (J → ℝ) × ℝ × ℝ → ℝ := fun x ↦
    (∏ m : J, (μ m).real {x.1 m}) * ((μ j).real {x.2.1} * (μ k).real {x.2.2})
  have hswap_in : ∀ x ∈ S, swap x ∈ S := by
    intro ⟨P, p₁, p₂⟩ hx
    dsimp [swap]
    simp only [S, Finset.mem_product, Ω, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun m ↦ ?_, hx.1 j, hx.1 k⟩
    by_cases hmk : m = k
    · subst hmk; simp [hx.2.2]
    · by_cases hmj : m = j
      · subst hmj; simp [Function.update_of_ne hmk, hx.2.1]
      · simp [Function.update_of_ne hmk, Function.update_of_ne hmj, hx.1 m]
  have hswap_inv : ∀ x ∈ S, swap (swap x) = x := by
    intro ⟨P, p₁, p₂⟩ _
    dsimp [swap]
    have hj_upd : Function.update (Function.update P j p₁) k p₂ j = p₁ := by
      rw [Function.update_of_ne hjk, Function.update_self]
    have hk_upd : Function.update (Function.update P j p₁) k p₂ k = p₂ :=
      Function.update_self ..
    rw [hj_upd, hk_upd]
    refine Prod.ext (funext fun m ↦ ?_) rfl
    by_cases hmk : m = k
    · subst hmk; simp
    · by_cases hmj : m = j
      · subst hmj; simp [Function.update_of_ne hmk]
      · simp [Function.update_of_ne hmk, Function.update_of_ne hmj]
  have hswap_weight : ∀ x : (J → ℝ) × ℝ × ℝ, weight (swap x) = weight x := by
    intro ⟨P, p₁, p₂⟩
    dsimp [weight, swap]
    have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    have hprod_eq :
        ∏ m ∈ (Finset.univ.erase j).erase k,
            (μ m).real {Function.update (Function.update P j p₁) k p₂ m} =
          ∏ m ∈ (Finset.univ.erase j).erase k, (μ m).real {P m} := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have h1 := Finset.mem_erase.mp hm
      have h2 := Finset.mem_erase.mp h1.2
      rw [Function.update_of_ne h1.1, Function.update_of_ne h2.1]
    rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hk_mem,
      ← Finset.mul_prod_erase (s := Finset.univ) (f := fun m ↦ (μ m).real {P m}) hj_mem,
      ← Finset.mul_prod_erase (s := Finset.univ.erase j) (f := fun m ↦ (μ m).real {P m}) hk_mem,
      hprod_eq, Function.update_of_ne hjk, Function.update_self, Function.update_self]
    ring
  have hbij : ∑ x ∈ S, weight x * G (swap x).1 = ∑ x ∈ S, weight x * G x.1 := by
    refine Finset.sum_bij (fun x _ ↦ swap x) hswap_in
      (fun x hx y hy hxy ↦ by rw [← hswap_inv x hx, ← hswap_inv y hy, hxy])
      (fun y hy ↦ ⟨swap y, hswap_in y hy, hswap_inv y hy⟩)
      (fun x _ ↦ by rw [hswap_weight x])
  have hlhs_eq : ∑ x ∈ S, weight x * G x.1 =
      ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) * G P := by
    dsimp [S, weight]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.sum_product]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_atoms_real (hμ j),
      sum_atoms_real (hμ k), one_mul]
  have hrhs_eq : ∑ x ∈ S, weight x * G (swap x).1 =
      ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
        ∑ p₁ ∈ atoms (μ j), ∑ p₂ ∈ atoms (μ k), (μ j).real {p₁} * (μ k).real {p₂} *
          G (Function.update (Function.update P j p₁) k p₂) := by
    dsimp [S, weight, swap]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    ring
  rw [← hlhs_eq, ← hrhs_eq, hbij]

private lemma gippCost_real_decomposition {J : Type*} [Fintype J] [DecidableEq J]
    {μ : J → Measure ℝ} (hμ : ∀ m, IsFiniteSupportNonnegDist (μ m)) :
    gippCost μ μ = ENNReal.ofReal (
      (∑ j : J, ∫ P, P j ∂jobMeasure μ) +
      (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
        twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k))) := by
  have hprob : ∀ m, IsProbabilityMeasure (μ m) := fun m ↦ (hμ m).isProbabilityMeasure
  rw [gippCost_eq_sum_expectation hμ]
  congr 1
  have hdiag : ∀ j : J,
      (∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = j then
            ∫ P, (Ioi (jobStart (μ j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ
          else 0).sum) = ∫ P, P j ∂jobMeasure μ := by
    intro j
    have hterm : ∀ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = j then
            ∫ P, (Ioi (jobStart (μ j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ
          else 0).sum = workGain (μ j) (jobLen (μ j) idx) (jobStart (μ j) idx) := by
      intro idx hidx
      have hidx_lt : idx < numQuanta (μ j) := Finset.mem_range.mp hidx
      have hblk := mem_gippBlock_job_eq_iff hμ j hidx_lt
      set selfIq := (jobIndexedQuanta μ j)[idx]'(by rw [jobIndexedQuanta_length]; exact hidx_lt)
      have hself_job : selfIq.job = j := by simp [selfIq, jobIndexedQuanta_def]
      have hlen_pairs : idx < (jobQuantumPairs (μ j)).length := (numQuanta_def _).symm ▸ hidx_lt
      have hself_start : selfIq.start = jobStart (μ j) idx := by
        simp only [selfIq, jobIndexedQuanta_def, List.getElem_mapIdx, jobStart_def, hlen_pairs,
          ↓reduceDIte]
      have hself_len : selfIq.len = jobLen (μ j) idx := by
        simp only [selfIq, jobIndexedQuanta_def, List.getElem_mapIdx, jobLen_def, hlen_pairs,
          ↓reduceDIte]
      have hlist : ∀ L : List (IndexedQuantum J),
          L.Nodup → selfIq ∈ L → (∀ iq ∈ L, iq.job = j → iq = selfIq) →
          (L.map fun iq ↦
            if iq.job = j then
              ∫ P, (Ioi (jobStart (μ j) idx)).indicator
                (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ
            else 0).sum =
            workGain (μ j) (jobLen (μ j) idx) (jobStart (μ j) idx) := by
        intro L
        induction L with
        | nil => intro _ hm _; simp at hm
        | cons iq iqs ih =>
          intro hnd hm huniq
          obtain ⟨hnot_in, hnd_tail⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hqj : iq.job = j
          · have hiq_eq : iq = selfIq := huniq iq (List.mem_cons_self ..) hqj
            subst hiq_eq
            have htail0 : (iqs.map fun iq' ↦
                if iq'.job = j then
                  ∫ P, (Ioi (jobStart (μ j) idx)).indicator
                    (fun _ ↦ scaledQuantumContrib 1 iq' P) (P j) ∂jobMeasure μ
                else 0).sum = 0 := by
              refine List.sum_eq_zero fun r hr ↦ ?_
              rcases List.mem_map.mp hr with ⟨iq', hiq', rfl⟩
              have hne' : iq'.job ≠ j := by
                intro hq'
                exact hnot_in (huniq iq' (List.mem_cons_of_mem _ hiq') hq' ▸ hiq')
              simp [hne']
            simp only [hself_job, ↓reduceIte, htail0, add_zero]
            rw [integral_indicator_scaledQuantumContrib_of_eq hμ hself_job hself_start, hself_len]
          · have hmem_tail : selfIq ∈ iqs := by
              rcases List.mem_cons.mp hm with rfl | ht
              · exact absurd hself_job hqj
              · exact ht
            simp only [hqj, ↓reduceIte, zero_add]
            exact ih hnd_tail hmem_tail fun x hx ↦ huniq x (List.mem_cons_of_mem _ hx)
      exact hlist (gippBlock μ j idx) hblk.2.1 hblk.1 hblk.2.2
    rw [Finset.sum_congr rfl hterm]
    have hsplit_wg : ∀ m ≤ numQuanta (μ j),
        (∑ idx ∈ Finset.range m, workGain (μ j) (jobLen (μ j) idx) (jobStart (μ j) idx)) =
          if m = 0 then 0 else
            workGain (μ j) (jobStart (μ j) (m - 1) + jobLen (μ j) (m - 1)) 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
        by_cases hm' : m' = 0
        · subst hm'
          have hlen_pos : 0 < numQuanta (μ j) := hm
          have hlen_pairs : 0 < (jobQuantumPairs (μ j)).length := (numQuanta_def _).symm ▸ hlen_pos
          have hs0 : jobStart (μ j) 0 = 0 := by
            simp only [jobStart_def, hlen_pairs, ↓reduceDIte]
            exact jobQuantumPairs_start_eq_sum (hμ j) 0 hlen_pairs
          simp [hs0]
        · simp only [hm', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hm1 : m' - 1 < numQuanta (μ j) := by omega
          have hm_lt : m' < numQuanta (μ j) := hm
          have hlen1 : m' - 1 < (jobQuantumPairs (μ j)).length := (numQuanta_def _).symm ▸ hm1
          have hlen2 : m' < (jobQuantumPairs (μ j)).length := (numQuanta_def _).symm ▸ hm_lt
          have hs_succ : jobStart (μ j) (m' - 1) + jobLen (μ j) (m' - 1) = jobStart (μ j) m' := by
            simp only [jobStart_def, jobLen_def, hlen1, hlen2, ↓reduceDIte]
            rw [jobQuantumPairs_start_eq_sum (hμ j) (m' - 1) hlen1,
              jobQuantumPairs_start_eq_sum (hμ j) m' hlen2]
            have htake : (jobQuantumPairs (μ j)).take m' =
                (jobQuantumPairs (μ j)).take (m' - 1) ++
                  [(jobQuantumPairs (μ j))[m' - 1]'hlen1] := by
              have hm_eq : m' = (m' - 1) + 1 := by omega
              conv_lhs => rw [hm_eq, List.take_add_one, List.getElem?_eq_getElem hlen1]
              simp
            rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          have h0_s1 : 0 ≤ jobStart (μ j) m' := by
            simp only [jobStart_def, hlen2, ↓reduceDIte]
            rw [jobQuantumPairs_start_eq_sum (hμ j) m' hlen2]
            exact List.sum_nonneg fun r hr ↦ by
              rcases List.mem_map.mp hr with ⟨yq, hyq, rfl⟩
              exact ((jobQuantumPairs_support_and_complete (hμ j)).1 yq
                ((List.take_sublist _ _).subset hyq)).1.le
          have h0_l2 : 0 ≤ jobLen (μ j) m' := by
            simp only [jobLen_def, hlen2, ↓reduceDIte]
            exact ((jobQuantumPairs_support_and_complete (hμ j)).1 _
              (List.getElem_mem hlen2)).1.le
          have hsp := workGain_split (hμ j) 0 (q := jobStart (μ j) m' + jobLen (μ j) m')
            h0_s1 (by linarith)
          rw [zero_add, add_sub_cancel_left] at hsp
          rw [hs_succ, ← hsp]
    rw [hsplit_wg (numQuanta (μ j)) le_rfl]
    by_cases hn0 : numQuanta (μ j) = 0
    · simp only [hn0, ↓reduceIte]
      have hnil : jobQuantumPairs (μ j) = [] :=
        List.eq_nil_of_length_eq_zero (numQuanta_def (μ j) ▸ hn0)
      have hsum0 := (jobQuantumPairs_support_and_complete (hμ j)).2
      rw [hnil] at hsum0
      have hmax0 : maxSupport (μ j) = 0 := by simpa using hsum0.symm
      rw [integral_jobMeasure_eq_sum_piFinset hμ]
      symm
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      have hPj0 : P j = 0 := le_antisymm
        (hmax0 ▸ le_maxSupport_of_mem_atoms (hμ j) ((Fintype.mem_piFinset.mp hP) j))
        (nonneg_of_mem_atoms (hμ j) ((Fintype.mem_piFinset.mp hP) j))
      simp [hPj0]
    · simp only [hn0, ↓reduceIte]
      have hn_pos : 0 < numQuanta (μ j) := Nat.pos_of_ne_zero hn0
      have hlast : numQuanta (μ j) - 1 < numQuanta (μ j) := Nat.sub_lt hn_pos Nat.zero_lt_one
      have hlen_last : numQuanta (μ j) - 1 < (jobQuantumPairs (μ j)).length :=
        (numQuanta_def _).symm ▸ hlast
      have htot_eq : jobStart (μ j) (numQuanta (μ j) - 1) +
          jobLen (μ j) (numQuanta (μ j) - 1) = maxSupport (μ j) := by
        simp only [jobStart_def, jobLen_def, hlen_last, ↓reduceDIte]
        rw [jobQuantumPairs_start_eq_sum (hμ j) _ hlen_last]
        have htake : (jobQuantumPairs (μ j)).take (numQuanta (μ j) - 1) ++
            [(jobQuantumPairs (μ j))[numQuanta (μ j) - 1]'hlen_last] = jobQuantumPairs (μ j) := by
          have h1 : (jobQuantumPairs (μ j)).take (numQuanta (μ j) - 1 + 1) =
              jobQuantumPairs (μ j) :=
            List.take_of_length_le (by rw [← numQuanta_def]; omega)
          rw [List.take_add_one, List.getElem?_eq_getElem hlen_last, Option.toList_some] at h1
          exact h1
        have hsum := (jobQuantumPairs_support_and_complete (hμ j)).2
        rw [← hsum]
        conv_rhs => rw [← htake]
        rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [htot_eq, workGain_eq_sum_atoms (hμ j), integral_jobMeasure_eq_sum_piFinset hμ]
      have hsum_P : ∑ P ∈ Fintype.piFinset (fun m : J ↦ atoms (μ m)),
          (∏ m : J, (μ m).real {P m}) * P j =
          ∑ x ∈ atoms (μ j), (μ j).real {x} * x := by
        have h1 : ∀ P ∈ Fintype.piFinset (fun m : J ↦ atoms (μ m)),
            (∏ m : J, (μ m).real {P m}) * P j =
              (∏ m : J, (μ m).real {P m}) * P j := fun _ _ ↦ rfl
        let f : J → ℝ → ℝ := fun m x ↦ if m = j then (μ j).real {x} * x else (μ m).real {x}
        have hterm : ∀ P : J → ℝ, (∏ m : J, (μ m).real {P m}) * P j = ∏ m : J, f m (P m) := by
          intro P
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (s := Finset.univ) (f := fun m ↦ f m (P m)) (Finset.mem_univ j)]
          have hrest : ∏ m ∈ Finset.univ.erase j, f m (P m) =
              ∏ m ∈ Finset.univ.erase j, (μ m).real {P m} :=
            Finset.prod_congr rfl fun m hm ↦ by simp [f, (Finset.mem_erase.mp hm).1]
          rw [hrest]
          simp only [f, ↓reduceIte]
          ring
        simp_rw [hterm]
        rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest : ∏ m ∈ Finset.univ.erase j, ∑ x ∈ atoms (μ m), f m x = 1 := by
          refine Finset.prod_eq_one fun m hm ↦ ?_
          simp only [f, (Finset.mem_erase.mp hm).1, ↓reduceIte]
          exact sum_atoms_real (hμ m)
        rw [hrest, mul_one]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [f]
      rw [hsum_P, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hx0 : 0 < x
      · have hle : x ≤ maxSupport (μ j) := le_maxSupport_of_mem_atoms (hμ j) hx
        simp only [hx0, ↓reduceIte, sub_zero, min_eq_left hle]
      · have hx_eq : x = 0 := le_antisymm (not_lt.mp hx0) (nonneg_of_mem_atoms (hμ j) hx)
        rw [hx_eq]
        simp
  have hoff :
      (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = j then 0
          else ∫ P, (Ioi (jobStart (μ j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum) =
      (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
        twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) := by
    let C : J → J → ℝ := fun j k ↦
      ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = k then
            (μ j).real (Ioi (jobStart (μ j) idx)) * workGain (μ k) iq.len iq.start
          else 0).sum
    have hlhs_eq :
        (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
          ((gippBlock μ j idx).map fun iq ↦
            if iq.job = j then 0
            else ∫ P, (Ioi (jobStart (μ j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum) =
        ∑ j : J, ∑ k ∈ Finset.univ.erase j, C j k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hlist : ∀ L : List (IndexedQuantum J),
          (L.map fun iq ↦
            if iq.job = j then 0
            else ∫ P, (Ioi (jobStart (μ j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum =
          ∑ k ∈ Finset.univ.erase j, (L.map fun iq ↦
            if iq.job = k then
              (μ j).real (Ioi (jobStart (μ j) idx)) * workGain (μ k) iq.len iq.start
            else 0).sum := by
        intro L
        induction L with
        | nil => simp
        | cons iq iqs ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1
          by_cases hqj : iq.job = j
          · simp only [hqj, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
            simp [hne]
          · simp only [hqj, ↓reduceIte]
            rw [Finset.sum_eq_single iq.job]
            · simp only [↓reduceIte]
              rw [integral_indicator_scaledQuantumContrib_of_ne hμ hqj, one_mul, one_mul]
            · intro k _ hkq
              simp [hkq.symm]
            · intro hmem
              exact absurd (Finset.mem_erase.mpr ⟨hqj, Finset.mem_univ _⟩) hmem
      exact hlist (gippBlock μ j idx)
    have hrhs_eq :
        ∑ j : J, ∑ k ∈ Finset.univ.erase j,
          twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) =
        ∑ j : J, ∑ k ∈ Finset.univ.erase j, (C j k + C k j) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      set L := (gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)
      have hmemL : ∀ iq ∈ L, iq.job = j ∨ iq.job = k := fun iq hiq ↦ by
        simp only [L, List.mem_filter, decide_eq_true_eq] at hiq
        exact hiq.2
      rw [twoJobDelay_eq_add_twoJobDelayOne μ hjk L hmemL, twoJobDelayOne_filter_eq]
      have hL_symm : L = (gippOrder μ).filter fun iq ↦ decide (iq.job = k ∨ iq.job = j) := by
        refine List.filter_congr fun iq _ ↦ by simp [or_comm]
      rw [hL_symm, twoJobDelayOne_filter_eq]
      rw [directedCrossCost_eq_twoJobDelayOne hμ hjk,
        directedCrossCost_eq_twoJobDelayOne hμ hjk.symm]
    have hdouble :
        ∑ j : J, ∑ k ∈ Finset.univ.erase j, (C j k + C k j) =
          2 * ∑ j : J, ∑ k ∈ Finset.univ.erase j, C j k := by
      simp_rw [Finset.sum_add_distrib]
      have hswap : ∑ j : J, ∑ k ∈ Finset.univ.erase j, C k j =
          ∑ j : J, ∑ k ∈ Finset.univ.erase j, C j k := by
        have h1 : ∀ f : J → J → ℝ,
            ∑ j : J, ∑ k ∈ Finset.univ.erase j, f j k =
              ∑ j : J, ∑ k : J, if j = k then 0 else f j k := by
          intro f
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ (fun k ↦ if j = k then 0 else f j k)
            (Finset.mem_univ j)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
        rw [h1 (fun j k ↦ C k j), Finset.sum_comm]
        simp_rw [eq_comm]
        rw [← h1 C]
      rw [hswap]
      ring
    rw [hlhs_eq, hrhs_eq, hdouble]
    ring
  have hsplit_all :
      (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          ∫ P, (Ioi (jobStart (μ j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum) =
      (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = j then
            ∫ P, (Ioi (jobStart (μ j) idx)).indicator
              (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ
          else 0).sum) +
      (∑ j : J, ∑ idx ∈ Finset.range (numQuanta (μ j)),
        ((gippBlock μ j idx).map fun iq ↦
          if iq.job = j then 0
          else ∫ P, (Ioi (jobStart (μ j) idx)).indicator
            (fun _ ↦ scaledQuantumContrib 1 iq P) (P j) ∂jobMeasure μ).sum) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    induction gippBlock μ j idx with
    | nil => simp
    | cons iq iqs ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hqj : iq.job = j <;> simp [hqj] <;> linarith
  rw [hsplit_all, Finset.sum_congr rfl (fun j _ ↦ hdiag j), hoff]

/-- **Theorem (`prop: gittins_opt`, deterministic policies)**: for any instance
`μ : J → Measure ℝ` of independent finitely-supported nonnegative job-size distributions, `GIPP`
minimizes expected total completion time among all continuous-time nonanticipatory policies. -/
theorem gippCost_le_expectedCost {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k))
    (π : NonanticipatoryPolicy J) :
    gippCost μ μ ≤ expectedCost μ π := by
  classical
  by_cases hfin : expectedCost μ π = ⊤
  · rw [hfin]; exact le_top
  · have hprob : ∀ m, IsProbabilityMeasure (μ m) := fun m ↦ (hμ m).isProbabilityMeasure
    have hprob_job : IsProbabilityMeasure (jobMeasure μ) := isProbabilityMeasure_jobMeasure μ
    let Ω := Fintype.piFinset (fun m : J ↦ atoms (μ m))
    have hae : ∀ᵐ P ∂jobMeasure μ, P ∈ (Ω : Set (J → ℝ)) := by
      filter_upwards [ae_mem_atoms_jobMeasure hμ] with P hP
      exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hP)
    have hcompl0 : jobMeasure μ (Ω : Set (J → ℝ))ᶜ = 0 := by
      rw [ae_iff] at hae; convert hae using 2
    have hexp_eq : expectedCost μ π =
        ENNReal.ofReal (∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
          ∑ j : J, (completionTime π.y P j).toReal) := by
      rw [expectedCost_def]
      have hterm : ∀ j : J, (∫⁻ P, completionTime π.y P j ∂jobMeasure μ) =
          ENNReal.ofReal (∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            (completionTime π.y P j).toReal) := by
        intro j
        have hadd : (∫⁻ P, completionTime π.y P j ∂jobMeasure μ) =
            (∫⁻ P in (Ω : Set (J → ℝ)), completionTime π.y P j ∂jobMeasure μ) +
              ∫⁻ P in (Ω : Set (J → ℝ))ᶜ, completionTime π.y P j ∂jobMeasure μ :=
          (lintegral_add_compl _ (Finset.measurableSet Ω)).symm
        rw [hadd, setLIntegral_measure_zero _ _ hcompl0, add_zero, lintegral_finset]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        have hP_atoms : ∀ m, P m ∈ atoms (μ m) := Fintype.mem_piFinset.mp hP
        have hfin_P := completionTime_lt_top_of_mem_atoms hμ hfin hP_atoms j
        rw [jobMeasure_def, Measure.pi_singleton, mul_comm, ENNReal.ofReal_mul
          (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg), ENNReal.ofReal_toReal hfin_P]
        congr 1
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (μ i) _)]
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) ENNReal.toReal_nonneg)]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ by rw [← Finset.mul_sum]
    have hpoint : ∀ P ∈ Ω,
        (∑ j : J, P j) + (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
          (π.y (completionTime π.y P j).toReal P k + π.y (completionTime π.y P k).toReal P j) ≤
        ∑ j : J, (completionTime π.y P j).toReal := by
      intro P hP
      have hP_atoms : ∀ m, P m ∈ atoms (μ m) := Fintype.mem_piFinset.mp hP
      have hCj : ∀ j : J, P j + ∑ k ∈ Finset.univ.erase j,
          π.y (completionTime π.y P j).toReal P k ≤ (completionTime π.y P j).toReal := by
        intro j
        have hlip := π.lip_machine 0 (completionTime π.y P j).toReal ENNReal.toReal_nonneg P
        simp_rw [π.zero_left 0 le_rfl, sub_zero] at hlip
        have heq := Finset.add_sum_erase Finset.univ
          (fun k ↦ π.y (completionTime π.y P j).toReal P k) (Finset.mem_univ j)
        have hself := work_completionTime_toReal_eq (nonneg_of_mem_atoms (hμ j) (hP_atoms j))
          (completionTime_lt_top_of_mem_atoms hμ hfin hP_atoms j)
        linarith
      have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hCj j
      rw [Finset.sum_add_distrib] at hsum_j
      have hdouble :
          ∑ j : J, ∑ k ∈ Finset.univ.erase j,
            (π.y (completionTime π.y P j).toReal P k + π.y (completionTime π.y P k).toReal P j) =
          2 * ∑ j : J, ∑ k ∈ Finset.univ.erase j, π.y (completionTime π.y P j).toReal P k := by
        simp_rw [Finset.sum_add_distrib]
        have hswap :
            ∑ j : J, ∑ k ∈ Finset.univ.erase j, π.y (completionTime π.y P k).toReal P j =
            ∑ j : J, ∑ k ∈ Finset.univ.erase j, π.y (completionTime π.y P j).toReal P k := by
          have h1 : ∀ f : J → J → ℝ,
              ∑ j : J, ∑ k ∈ Finset.univ.erase j, f j k =
                ∑ j : J, ∑ k : J, if j = k then 0 else f j k := by
            intro f
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ (fun k ↦ if j = k then 0 else f j k)
              (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
          rw [h1 (fun j k ↦ π.y (completionTime π.y P k).toReal P j), Finset.sum_comm]
          simp_rw [eq_comm]
          rw [← h1 (fun j k ↦ π.y (completionTime π.y P j).toReal P k)]
        rw [hswap]
        ring
      linarith
    have hpair_exp : ∀ j : J, ∀ k ∈ Finset.univ.erase j,
        twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) ≤
          ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            (π.y (completionTime π.y P j).toReal P k +
              π.y (completionTime π.y P k).toReal P j) := by
      intro j k hk
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      rw [sum_piFinset_average_pair hμ hjk]
      have hpoint_P : ∀ P ∈ Ω,
          twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) ≤
          ∑ p₁ ∈ atoms (μ j), ∑ p₂ ∈ atoms (μ k), (μ j).real {p₁} * (μ k).real {p₂} *
            (π.y (completionTime π.y (Function.update (Function.update P j p₁) k p₂) j).toReal
                (Function.update (Function.update P j p₁) k p₂) k +
              π.y (completionTime π.y (Function.update (Function.update P j p₁) k p₂) k).toReal
                (Function.update (Function.update P j p₁) k p₂) j) := by
        intro P hP
        have hP_atoms : ∀ m, P m ∈ atoms (μ m) := Fintype.mem_piFinset.mp hP
        let P' := Function.update (Function.update P j (maxSupport (μ j))) k (maxSupport (μ k))
        have hP'_atoms : ∀ m, P' m ∈ atoms (μ m) := by
          intro m
          by_cases hmk : m = k
          · rw [hmk]; simp only [P', Function.update_self]; exact mem_atoms_maxSupport (hμ k)
          · by_cases hmj : m = j
            · rw [hmj]; simp only [P', Function.update_of_ne hjk, Function.update_self]
              exact mem_atoms_maxSupport (hμ j)
            · simp [P', Function.update_of_ne hmk, Function.update_of_ne hmj, hP_atoms m]
        have hfin'_j := completionTime_lt_top_of_mem_atoms hμ hfin hP'_atoms j
        have hfin'_k := completionTime_lt_top_of_mem_atoms hμ hfin hP'_atoms k
        have hP'j_eq : P' j = maxSupport (μ j) := by
          simp [P', Function.update_of_ne hjk]
        have hP'k_eq : P' k = maxSupport (μ k) := by
          simp [P']
        let x : ℝ → ℝ := fun t ↦ π.y t P' j
        let y : ℝ → ℝ := fun t ↦ π.y t P' k
        have hx_reach : ∃ T ≥ 0, maxSupport (μ j) ≤ x T := by
          refine ⟨(completionTime π.y P' j).toReal, ENNReal.toReal_nonneg, ?_⟩
          rw [← hP'j_eq]
          exact (work_completionTime_toReal_eq
            (nonneg_of_mem_atoms (hμ j) (hP'_atoms j)) hfin'_j).ge
        have hy_reach : ∃ T ≥ 0, maxSupport (μ k) ≤ y T := by
          refine ⟨(completionTime π.y P' k).toReal, ENNReal.toReal_nonneg, ?_⟩
          rw [← hP'k_eq]
          exact (work_completionTime_toReal_eq
            (nonneg_of_mem_atoms (hμ k) (hP'_atoms k)) hfin'_k).ge
        have hphi_eq :
            (∑ p₁ ∈ atoms (μ j), ∑ p₂ ∈ atoms (μ k), (μ j).real {p₁} * (μ k).real {p₂} *
              (π.y (completionTime π.y (Function.update (Function.update P j p₁) k p₂) j).toReal
                  (Function.update (Function.update P j p₁) k p₂) k +
                π.y (completionTime π.y (Function.update (Function.update P j p₁) k p₂) k).toReal
                  (Function.update (Function.update P j p₁) k p₂) j)) =
            phi (μ j) (μ k) x y 0 0 := by
          rw [phi_def]
          refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
          congr 1
          let Q := Function.update (Function.update P j p₁) k p₂
          have hQ_atoms : ∀ m, Q m ∈ atoms (μ m) := by
            intro m
            by_cases hmk : m = k
            · subst hmk; simp [Q, hp₂]
            · by_cases hmj : m = j
              · subst hmj; simp [Q, Function.update_of_ne hmk, hp₁]
              · simp [Q, Function.update_of_ne hmk, Function.update_of_ne hmj, hP_atoms m]
          have hQj : Q j = p₁ := by simp [Q, Function.update_of_ne hjk]
          have hQk : Q k = p₂ := by simp [Q]
          have hother : ∀ m : J, m ≠ j → m ≠ k → Q m = P' m := fun m hmj hmk ↦ by
            simp [Q, P', Function.update_of_ne hmj, Function.update_of_ne hmk]
          have htwo := nonanticipatory_two_job_path π hother
            (hQj ▸ nonneg_of_mem_atoms (hμ j) hp₁)
            (hQk ▸ nonneg_of_mem_atoms (hμ k) hp₂)
            (hQj ▸ hP'j_eq ▸ le_maxSupport_of_mem_atoms (hμ j) hp₁)
            (hQk ▸ hP'k_eq ▸ le_maxSupport_of_mem_atoms (hμ k) hp₂)
            (completionTime_lt_top_of_mem_atoms hμ hfin hQ_atoms j)
            (completionTime_lt_top_of_mem_atoms hμ hfin hQ_atoms k)
            hfin'_j hfin'_k
          dsimp only at htwo
          rw [hQj, hQk] at htwo
          change π.y (completionTime π.y Q j).toReal Q k +
              π.y (completionTime π.y Q k).toReal Q j =
            min p₂ (y (hitTime x p₁)) + min p₁ (x (hitTime y p₂)) at htwo
          rw [htwo]
          by_cases hpos : 0 < p₁ ∧ 0 < p₂
          · simp only [hpos.1, hpos.2, and_self, ↓reduceIte, sub_zero]
            have hy_nn : 0 ≤ y (hitTime x p₁) := π.nonneg _ P' k
            have hx_nn : 0 ≤ x (hitTime y p₂) := π.nonneg _ P' j
            rw [max_eq_right hy_nn, max_eq_right hx_nn]
          · simp only [hpos, ↓reduceIte]
            rcases not_and_or.mp hpos with hp1_0 | hp2_0
            · have hp1_eq : p₁ = 0 := le_antisymm (not_lt.mp hp1_0) (nonneg_of_mem_atoms (hμ j) hp₁)
              have hht : hitTime x p₁ = 0 :=
                hitTime_eq_zero_of_nonpos (π.zero_left 0 le_rfl P' j) hp1_eq.le
              have hy0 : y (hitTime x p₁) = 0 := by rw [hht]; exact π.zero_left 0 le_rfl P' k
              have hp2_nn : 0 ≤ p₂ := nonneg_of_mem_atoms (hμ k) hp₂
              have hx_nn : 0 ≤ x (hitTime y p₂) := π.nonneg _ P' j
              rw [hy0, hp1_eq, min_eq_right hp2_nn, min_eq_left hx_nn, add_zero]
            · have hp2_eq : p₂ = 0 := le_antisymm (not_lt.mp hp2_0) (nonneg_of_mem_atoms (hμ k) hp₂)
              have hht : hitTime y p₂ = 0 :=
                hitTime_eq_zero_of_nonpos (π.zero_left 0 le_rfl P' k) hp2_eq.le
              have hx0 : x (hitTime y p₂) = 0 := by rw [hht]; exact π.zero_left 0 le_rfl P' j
              have hp1_nn : 0 ≤ p₁ := nonneg_of_mem_atoms (hμ j) hp₁
              have hy_nn : 0 ≤ y (hitTime x p₁) := π.nonneg _ P' k
              rw [hx0, hp2_eq, min_eq_left hy_nn, min_eq_right hp1_nn, add_zero]
        rw [hphi_eq]
        obtain ⟨hpw_L, hmem_L, hsuf_L⟩ := gippOrder_filter_pair_props hμ (j := j) (k := k)
        have hdel := twoJobDelay_le_phi hμ hjk
          (fun t ht ↦ π.zero_left t ht P' j) (fun _ _ hst ↦ π.mono_time _ _ hst P' j)
          (π.continuous_time P' j) hx_reach
          (fun t ht ↦ π.zero_left t ht P' k) (fun _ _ hst ↦ π.mono_time _ _ hst P' k)
          (π.continuous_time P' k) hy_reach _ hpw_L hmem_L hsuf_L
        have hns_j := nextStartOf_filter_pair_eq_zero hμ (j := j) (k := k) (Or.inl rfl)
        have hns_k := nextStartOf_filter_pair_eq_zero hμ (j := j) (k := k) (Or.inr rfl)
        rwa [hns_j, hns_k] at hdel
      calc
        twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k))
            = (∑ P ∈ Ω, ∏ m : J, (μ m).real {P m}) *
                twoJobDelay μ j k
                  ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) := by
              rw [sum_piFinset_prob_eq_one hμ, one_mul]
        _ = ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
              twoJobDelay μ j k
                ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) :=
              Finset.sum_mul ..
        _ ≤ _ := Finset.sum_le_sum fun P hP ↦
              mul_le_mul_of_nonneg_left (hpoint_P P hP)
                (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
    rw [gippCost_real_decomposition hμ, hexp_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiag_exp : (∑ j : J, ∫ P, P j ∂jobMeasure μ) =
        ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) * ∑ j : J, P j := by
      simp_rw [integral_jobMeasure_eq_sum_piFinset hμ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ by rw [← Finset.mul_sum]
    have hoff_exp :
        (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
          twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) ≤
        ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
          ((1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
            (π.y (completionTime π.y P j).toReal P k +
              π.y (completionTime π.y P k).toReal P j)) := by
      have h1 : (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
            twoJobDelay μ j k ((gippOrder μ).filter fun iq ↦ decide (iq.job = j ∨ iq.job = k)) ≤
          (1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
            ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
              (π.y (completionTime π.y P j).toReal P k + π.y (completionTime π.y P k).toReal P j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ hpair_exp j k hk)
          (by norm_num)
      have hrew_erase : ∀ (F : J → J → ℝ),
          ∑ j : J, ∑ k ∈ Finset.univ.erase j, F j k =
            ∑ j : J, ∑ k : J, if k = j then 0 else F j k := by
        intro F
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ if k = j then 0 else F j k)
          (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      refine h1.trans_eq ?_
      rw [hrew_erase (fun j k ↦ ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
        (π.y (completionTime π.y P j).toReal P k + π.y (completionTime π.y P k).toReal P j))]
      have hif_sum : ∀ j k : J,
          (if k = j then (0 : ℝ) else ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            (π.y (completionTime π.y P j).toReal P k +
              π.y (completionTime π.y P k).toReal P j)) =
          ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            (if k = j then 0 else
              (π.y (completionTime π.y P j).toReal P k +
                π.y (completionTime π.y P k).toReal P j)) := by
        intro j k
        by_cases hkj : k = j <;> simp [hkj]
      simp_rw [hif_sum]
      have hswap_inner :
          (∑ j : J, ∑ k : J, ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            (if k = j then 0 else
              (π.y (completionTime π.y P j).toReal P k +
                π.y (completionTime π.y P k).toReal P j))) =
          ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
            ∑ j : J, ∑ k : J, if k = j then 0 else
              (π.y (completionTime π.y P j).toReal P k +
                π.y (completionTime π.y P k).toReal P j) := by
        have hstep : ∀ j : J,
            (∑ k : J, ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
              (if k = j then 0 else
                (π.y (completionTime π.y P j).toReal P k +
                  π.y (completionTime π.y P k).toReal P j))) =
            ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) *
              ∑ k : J, if k = j then 0 else
                (π.y (completionTime π.y P j).toReal P k +
                  π.y (completionTime π.y P k).toReal P j) := by
          intro j
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ ↦ by rw [← Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ ↦ by rw [← Finset.mul_sum]
      rw [hswap_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← hrew_erase (fun j k ↦ π.y (completionTime π.y P j).toReal P k +
        π.y (completionTime π.y P k).toReal P j)]
      ring
    have hcomb := add_le_add hdiag_exp.le hoff_exp
    rw [← Finset.sum_add_distrib] at hcomb
    have hle_sum : (∑ P ∈ Ω, ((∏ m : J, (μ m).real {P m}) * ∑ j : J, P j +
          (∏ m : J, (μ m).real {P m}) * ((1 / 2) * ∑ j : J, ∑ k ∈ Finset.univ.erase j,
            (π.y (completionTime π.y P j).toReal P k +
              π.y (completionTime π.y P k).toReal P j)))) ≤
        ∑ P ∈ Ω, (∏ m : J, (μ m).real {P m}) * ∑ j : J, (completionTime π.y P j).toReal := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint P hP)
        (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
    exact hcomb.trans hle_sum

/-- **Theorem (`prop: gittins_opt`, `OPT` characterization)**: `gippCost μ μ` equals the infimum of
expected total completion time over all deterministic continuous-time nonanticipatory policies. -/
theorem gippCost_eq_iInf_expectedCost {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k)) :
    gippCost μ μ = ⨅ π : NonanticipatoryPolicy J, expectedCost μ π :=
  le_antisymm (le_iInf fun π ↦ gippCost_le_expectedCost hμ π)
    (iInf_le (fun π ↦ expectedCost μ π) (gippPolicy μ))

/-- **Theorem (`prop: gittins_opt`, randomized policies)**: `gippCost μ μ` is also at most the
expected total completion time of any randomized continuous-time nonanticipatory policy `ρ`. -/
theorem gippCost_le_expectedCostRandomized {J : Type*} [Fintype J]
    {μ : J → Measure ℝ} (hμ : ∀ k, IsFiniteSupportNonnegDist (μ k))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandomizedPolicy J Ω) :
    gippCost μ μ ≤ expectedCostRandomized μ ρ := by
  have : IsProbabilityMeasure ρ.prob := ρ.isProbabilityMeasure
  rw [expectedCostRandomized_def]
  calc
    gippCost μ μ = gippCost μ μ * ρ.prob univ := by simp
    _ = ∫⁻ _, gippCost μ μ ∂ρ.prob := (lintegral_const _).symm
    _ ≤ ∫⁻ ω, expectedCost μ (ρ.policy ω) ∂ρ.prob :=
          lintegral_mono fun ω ↦ gippCost_le_expectedCost hμ (ρ.policy ω)

end Papers.arxiv_2504_10743
