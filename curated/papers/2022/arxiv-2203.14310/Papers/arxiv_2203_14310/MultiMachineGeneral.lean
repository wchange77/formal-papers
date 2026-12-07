module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.MultiMachineGeneralEpoch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine `O_m(n^{1 - 1/m} log³ n)` Dynamic Interval Scheduling (§3.2)

This module completes Section 3.2 (`main.tex:1120-1245`) on top of `MultiMachineGeneralEpoch`:
local split-insert (`generalDisInsertLocalWithCost`), local delete
(`generalDisDeleteLocalWithCost`), the executable `StateTransitionImpl` (`multiMachineDisImpl`),
and the `Amortized` certificate `theorem_multi_machine` (and adaptive-client corollary
`theorem_multi_machine_client`) for every `m ≥ 3`.

## Main definitions

- `generalDisInsertLocalWithCost`, `generalDisDeleteLocalWithCost`, `generalDisStep`.
- `generalDisConst`, `generalDisCharge`, `multiMachineDisImpl`.

## Main results

- `generalDisInsertLocalWithCost_spec`, `generalDisDeleteLocalWithCost_spec`.
- `theorem_multi_machine`, `theorem_multi_machine_client`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GeneralMultiMachineMain

variable {α : Type} [LinearOrder α]

/-- Local insertion into `GeneralDisState`: rebuilds the target part in `O_m(B^(m - 1) log³ E)`,
splitting it in half into two parts of size `B` whenever its size reaches `2 * B`. -/
@[expose] noncomputable def generalDisInsertLocalWithCost {m : ℕ} (hm : 3 ≤ m)
    (c : GeneralDisState α m) (I : Interval α) : GeneralDisState α m × ℕ :=
  let B := genB m c.epochN
  let rk := StaticMap.rankWithCost I c.sepMap
  let jIdx := rk.1
  let S' := insert I c.allItems
  if hj : jIdx < c.parts.size then
    let P' := insert I (c.parts[jIdx]'hj).1
    if P'.card < 2 * B then
      let bp := GeneralPart.buildWithCost P' hm
      let parts' := c.parts.set jIdx (P', bp.1) hj
      (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, parts'⟩, rk.2 + bp.2 + 1)
    else
      let sorted := P'.sort (· ≤ ·)
      let L₁ := sorted.take B
      let L₂ := sorted.drop B
      match L₂ with
      | [] =>
        let bp := GeneralPart.buildWithCost P' hm
        let parts' := c.parts.set jIdx (P', bp.1) hj
        (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, parts'⟩, rk.2 + bp.2 + 1)
      | sNew :: rest =>
        let P₁ := L₁.toFinset
        let P₂ := (sNew :: rest).toFinset
        let seps' := insertFinSep c.seps jIdx sNew
        let sm' := buildFinSepMapWithCost seps'
        let bp₁ := GeneralPart.buildWithCost P₁ hm
        let bp₂ := GeneralPart.buildWithCost P₂ hm
        let parts' := replaceWithTwo c.parts jIdx (P₁, bp₁.1) (P₂, bp₂.1)
        (⟨c.epochN, c.opsInEpoch + 1, S', seps', sm'.1, parts'⟩,
          rk.2 + 4 * B + sm'.2 + bp₁.2 + bp₂.2 + c.parts.size + 1)
  else
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, c.parts⟩, rk.2 + 1)

private theorem buildWithCost_le_genPartC {m : ℕ} (hm : 3 ≤ m) {P : Finset (Interval α)}
    (hd : DistinctEndpoints P) {B L : ℕ} (hB1 : 1 ≤ B) (hP : P.card ≤ 2 * B)
    (hlog : Nat.log 2 (2 * P.card + 4) + 5 ≤ L) :
    (GeneralPart.buildWithCost P hm).2 ≤ genPartC m * B ^ (m - 1) * L ^ 3 := by
  have hb := (GeneralPart.buildWithCost_spec hd hm).2
  have h2P : (2 * P.card + 1) ^ (m - 1) ≤ 5 ^ (m - 1) * B ^ (m - 1) := by
    have : 2 * P.card + 1 ≤ 5 * B := by omega
    calc (2 * P.card + 1) ^ (m - 1)
        ≤ (5 * B) ^ (m - 1) := Nat.pow_le_pow_left this (m - 1)
      _ = 5 ^ (m - 1) * B ^ (m - 1) := mul_pow 5 B (m - 1)
  have hcb := Nat.pow_le_pow_left hlog 3
  have h1 : 4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 ≤
      genPartC m * B ^ (m - 1) * L ^ 3 := by
    rw [genPartC_eq]
    have : 4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 ≤
        5000 * (m + 2) * (m ^ 2 + m + 1) * 5 ^ (m - 1) * B ^ (m - 1) * L ^ 3 := by
      have ha : 4500 * (m + 2) * (m ^ 2 + m + 1) ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_right (5 ^ (m - 1) * B ^ (m - 1) * L ^ 3) ha
      nlinarith only [hmul]
    exact this
  calc (GeneralPart.buildWithCost P hm).2
      ≤ 4500 * (m + 2) * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) *
          (Nat.log 2 (2 * P.card + 4) + 5) ^ 3 := hb
    _ ≤ 4500 * (m + 2) * (m ^ 2 + m + 1) * (5 ^ (m - 1) * B ^ (m - 1)) * L ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2P) hcb
    _ ≤ genPartC m * B ^ (m - 1) * L ^ 3 := h1

theorem generalDisInsertLocalWithCost_spec {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    {c : GeneralDisState α m} (hr : c.Rep hm S) (I : Interval α)
    (hd' : DistinctEndpoints (insert I S)) :
    let res := generalDisInsertLocalWithCost hm c I
    res.1.CoreRep hm (insert I S) ∧
    res.2 + genDisPotential m (insert I S) res.1 ≤
      genDisPotential m S c +
        2 * genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 := by
  have hcore := hr.2
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hall, hsort, hsepm, hsz, hexcess, hparts⟩ := hr
  set E := c.epochN
  set B := genB m E
  set L := genLog E
  have hB2 : 2 ≤ B := two_le_genB (by omega) hE1
  have hL6 : 6 ≤ L := by dsimp only [L]; rw [genLog_eq]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  have hLcb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL6, hLsq]
  have hBpow : 1 ≤ B ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hpsz : c.parts.size ≤ 2 * B ^ (m - 1) + 1 := parts_size_le_of_core hcore
  obtain ⟨hrk_eq, hrk_c⟩ := hsepm.rankWithCost_spec hsort I
  set jIdx := (StaticMap.rankWithCost I c.sepMap).1
  have hj_eq : jIdx = (finPartIndex c.seps I).1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by have := (finPartIndex c.seps I).2; omega
  set jFin : Fin (c.seps.length + 1) := finPartIndex c.seps I
  have hP_old := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hP_old_j : (c.parts[jIdx]'hj_lt).1 = S.filter (fun K => finPartIndex c.seps K = jFin) := by
    simpa [hj_eq] using hP_old.1
  have hP_old_card : (c.parts[jIdx]'hj_lt).1.card < 2 * B := by
    simpa [hj_eq] using hP_old.2.1
  set P' := insert I (c.parts[jIdx]'hj_lt).1
  have hP'_eq : P' = (insert I S).filter (fun K => finPartIndex c.seps K = jFin) := by
    ext K; simp only [P', hP_old_j, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hKS, hKj⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr hKS, hKj⟩
    · rintro ⟨rfl | hKS, hKj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hKS, hKj⟩
  have hP'_sub : P' ⊆ insert I S := by rw [hP'_eq]; exact Finset.filter_subset _ _
  have hP'_card_le : P'.card ≤ 2 * B := by
    have h1 : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card + 1 := Finset.card_insert_le _ _
    omega
  have hS'_le : (insert I S).card ≤ S.card + 1 := Finset.card_insert_le I S
  have hS_le_S' : S.card ≤ (insert I S).card := Finset.card_le_card (Finset.subset_insert I S)
  have hlimE : genLim E ≤ E := genLim_le_self hE1
  have hB_le_E : B ≤ E + 1 := by
    dsimp only [B]; rw [genB_eq]
    have hpow := natNthRoot_pow_le (by omega : 1 ≤ m) E
    by_cases h0 : natNthRoot m E = 0
    · omega
    · have h1 : natNthRoot m E ≤ (natNthRoot m E) ^ m := by
        calc natNthRoot m E = (natNthRoot m E) ^ 1 := (pow_one _).symm
          _ ≤ (natNthRoot m E) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hlog_sub : ∀ Q : Finset (Interval α), Q ⊆ P' →
      Nat.log 2 (2 * Q.card + 4) + 5 ≤ L := by
    intro Q hQ
    have h1 : Q.card ≤ (insert I S).card := Finset.card_le_card (hQ.trans hP'_sub)
    have h2 : 2 * Q.card + 4 ≤ 4 * E + 8 := by omega
    have := Nat.log_mono_right (b := 2) h2
    dsimp only [L]; rw [genLog_eq]; omega
  have hrk_L : (StaticMap.rankWithCost I c.sepMap).2 ≤ L := by
    have hseps_E : c.seps.length ≤ 4 * E + 8 := by
      have h1 : B * c.parts.size ≤ 2 * E + B := by omega
      have h2 : 2 * (c.seps.length + 1) ≤ B * c.parts.size := by
        rw [hsz]; exact Nat.mul_le_mul_right _ hB2
      omega
    have := Nat.log_mono_right (b := 2) hseps_E
    dsimp only [L]; rw [genLog_eq]; omega
  have hpot_inc : genPotUnit m * B ^ (m - 1) * L ^ 3 * (c.opsInEpoch + 1) =
      genPotUnit m * B ^ (m - 1) * L ^ 3 * c.opsInEpoch +
      genPotUnit m * B ^ (m - 1) * L ^ 3 := by ring
  have h3_le_pot : 3 * genPartC m * B ^ (m - 1) * L ^ 3 ≤ genPotUnit m * B ^ (m - 1) * L ^ 3 := by
    have h1 : 3 * genPartC m ≤ genPotUnit m := three_mul_genPartC_le_genPotUnit m
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  unfold generalDisInsertLocalWithCost
  dsimp only
  simp only [show (StaticMap.rankWithCost I c.sepMap).1 < c.parts.size from hj_lt, ↓reduceDIte]
  split_ifs with hlt2B
  · -- Non-split branch: `P'.card < 2 * B`
    obtain ⟨hbp_rep, _⟩ := GeneralPart.buildWithCost_spec (hd'.subset hP'_sub) hm
    have hbp_cL := buildWithCost_le_genPartC hm (hd'.subset hP'_sub) (by omega : 1 ≤ B)
      hP'_card_le (hlog_sub P' Finset.Subset.rfl)
    refine ⟨⟨hE1, by dsimp only [E] at *; omega, by dsimp only [E] at *; omega,
      fun h2 => by have := hS_lo h2; dsimp only [E] at this ⊢; omega, by rw [hall], hsort, hsepm,
      by rw [Array.size_set]; exact hsz, ?_, fun k hk => ?_⟩, ?_⟩
    · rw [Array.size_set]
      have hex := excessSum_set_eq B c.parts hj_lt (P', (GeneralPart.buildWithCost P' hm).1)
      dsimp only at hex
      have hcard_inc : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card + 1 := Finset.card_insert_le _ _
      change B * c.parts.size +
        excessSum B (c.parts.set jIdx (P', (GeneralPart.buildWithCost P' hm).1) hj_lt) ≤
        E + B + (c.opsInEpoch + 1)
      omega
    · by_cases hkj : k = jFin
      · subst hkj
        rw [Array.getElem_set]
        split_ifs with h
        · clear h
          exact ⟨hP'_eq, hlt2B, hbp_rep⟩
        · exact False.elim (h hj_eq)
      · have hk_ne : (StaticMap.rankWithCost I c.sepMap).1 ≠ k.1 :=
          fun h => hkj (Fin.ext (h.symm.trans hj_eq))
        have hk_orig : k.1 < c.parts.size := by simpa using hk
        have hpk := hparts k hk_orig
        have hfilt_ne : (insert I S).filter (fun K => finPartIndex c.seps K = k) =
            S.filter (fun K => finPartIndex c.seps K = k) := by
          ext K; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hKS, hKk⟩
            · exact False.elim (hkj hKk.symm)
            · exact ⟨hKS, hKk⟩
          · rintro ⟨hKS, hKk⟩; exact ⟨Or.inr hKS, hKk⟩
        rw [Array.getElem_set]
        simp only [hk_ne, ↓reduceIte, hfilt_ne]
        exact hpk
    · simp only [genDisPotential_eq]
      have hL1 : L + 1 ≤ genPartC m * B ^ (m - 1) * L ^ 3 := by
        have h1 : L + 1 ≤ 2 * L ^ 3 := by nlinarith only [hL6, hLsq, hLcb]
        have h2 : 2 ≤ genPartC m * B ^ (m - 1) := by
          have hc : 2 ≤ genPartC m := by
            rw [genPartC_eq]
            have hp : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
            have hm2 : 2 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith only [hm]
            exact le_trans hm2 (Nat.le_mul_of_pos_right _ hp)
          exact le_trans hc (Nat.le_mul_of_pos_right _ hBpow)
        nlinarith only [h1, h2]
      dsimp only [E, B, L] at hrk_L hbp_cL hpot_inc h3_le_pot hL1 ⊢
      nlinarith only [hrk_L, hbp_cL, hpot_inc, h3_le_pot, hL1]
  · -- Split branch: `P'.card = 2 * B`, so `P.card = 2 * B - 1`!
    change ¬ P'.card < 2 * B at hlt2B
    have hP'_card_eq : P'.card = 2 * B := by omega
    have hP_old_eq : (c.parts[jIdx]'hj_lt).1.card = 2 * B - 1 := by
      have h1 : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card + 1 := Finset.card_insert_le _ _
      omega
    set sorted := P'.sort (· ≤ ·)
    have hsorted_len : sorted.length = 2 * B := by rw [Finset.length_sort, hP'_card_eq]
    have hsorted_pw : sorted.Pairwise (· < ·) :=
      ((Finset.pairwise_sort P' (· ≤ ·)).and (Finset.sort_nodup P' (· ≤ ·))).imp
        fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    have hdrop_ne : sorted.drop B ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_drop, hsorted_len] at this
      simp at this; omega
    obtain ⟨sNew, rest, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hdrop_goal : ((insert I (c.parts[jIdx]'hj_lt).1).sort (· ≤ ·)).drop (genB m c.epochN) =
        sNew :: rest := hdrop
    rw [hdrop_goal]
    dsimp only
    have hsplit : sorted.take B ++ sNew :: rest = sorted := by
      rw [← hdrop, List.take_append_drop]
    have hL1_len : (sorted.take B).length = B := by rw [List.length_take, hsorted_len]; omega
    have hL2_len : (sNew :: rest).length = B := by
      have := congrArg List.length hdrop; rw [List.length_drop, hsorted_len] at this; omega
    have hpw_app := List.pairwise_append.mp (hsplit.symm ▸ hsorted_pw)
    have hL1_lt_s : ∀ x ∈ sorted.take B, x < sNew :=
      fun x hx => hpw_app.2.2 x hx sNew (List.mem_cons_self ..)
    have hs_le_L2 : ∀ x ∈ sNew :: rest, sNew ≤ x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw_app.2.1).1 x hxr)
    set P₁ := (sorted.take B).toFinset
    set P₂ := (sNew :: rest).toFinset
    have hP1_sub : P₁ ⊆ P' := fun x hx => by
      rw [List.mem_toFinset] at hx
      exact (Finset.mem_sort _).mp (hsplit ▸ List.mem_append_left _ hx)
    have hP2_sub : P₂ ⊆ P' := fun x hx => by
      rw [List.mem_toFinset] at hx
      exact (Finset.mem_sort _).mp (hsplit ▸ List.mem_append_right _ hx)
    have hP1_card : P₁.card ≤ B := le_trans (List.toFinset_card_le _) (le_of_eq hL1_len)
    have hP2_card : P₂.card ≤ B := le_trans (List.toFinset_card_le _) (le_of_eq hL2_len)
    have hlo : ∀ h : 0 < jIdx, c.seps[jIdx - 1]'(by omega) < sNew := by
      intro hjpos
      have h0lt : 0 < (sorted.take B).length := by omega
      set x0 := (sorted.take B)[0]'h0lt
      have hx0_in : x0 ∈ P' := hP1_sub (List.mem_toFinset.mpr (List.getElem_mem h0lt))
      have hx0_rk : finSepRank c.seps x0 = jIdx := by
        rw [hP'_eq, Finset.mem_filter] at hx0_in
        exact (congrArg Fin.val hx0_in.2).trans hj_eq.symm
      have hsep_le : c.seps[jIdx - 1]'(by omega) ≤ x0 :=
        finSep_le_of_lt_finSepRank hsort (by rw [hx0_rk]; omega) (by omega)
      exact lt_of_le_of_lt hsep_le (hL1_lt_s x0 (List.getElem_mem h0lt))
    have hhi : ∀ h : jIdx < c.seps.length, sNew < c.seps[jIdx]'h := by
      intro hjlt
      have hs_in : sNew ∈ P' := hP2_sub (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hs_rk : finSepRank c.seps sNew = jIdx := by
        rw [hP'_eq, Finset.mem_filter] at hs_in
        exact (congrArg Fin.val hs_in.2).trans hj_eq.symm
      have hlt := lt_finSep_of_finSepRank_lt hsort (x := sNew) (by rw [hs_rk]; exact hjlt)
      simpa [hs_rk] using hlt
    have hj_le_seps : jIdx ≤ c.seps.length := by omega
    have hsort' := insertFinSep_pairwise hsort hj_le_seps hlo hhi
    have hseps'_len := insertFinSep_length hj_le_seps sNew
    obtain ⟨hsm'_v, hsm'_c⟩ := buildFinSepMapWithCost_spec hsort'
    obtain ⟨hbp1_rep, _⟩ := GeneralPart.buildWithCost_spec (hd'.subset (hP1_sub.trans hP'_sub)) hm
    obtain ⟨hbp2_rep, _⟩ := GeneralPart.buildWithCost_spec (hd'.subset (hP2_sub.trans hP'_sub)) hm
    have hbp1_cL := buildWithCost_le_genPartC hm (hd'.subset (hP1_sub.trans hP'_sub))
      (by omega : 1 ≤ B) (by omega) (hlog_sub P₁ hP1_sub)
    have hbp2_cL := buildWithCost_le_genPartC hm (hd'.subset (hP2_sub.trans hP'_sub))
      (by omega : 1 ≤ B) (by omega) (hlog_sub P₂ hP2_sub)
    set seps' := insertFinSep c.seps jIdx sNew
    set parts' := replaceWithTwo c.parts jIdx (P₁, (GeneralPart.buildWithCost P₁ hm).1)
      (P₂, (GeneralPart.buildWithCost P₂ hm).1)
    have hparts'_sz : parts'.size = c.parts.size + 1 := replaceWithTwo_size c.parts hj_lt _ _
    refine ⟨⟨hE1, by dsimp only [E] at *; omega, by dsimp only [E] at *; omega,
      fun h2 => by have := hS_lo h2; dsimp only [E] at this ⊢; omega, by rw [hall], hsort', hsm'_v,
      by rw [hparts'_sz, hseps'_len, hsz], ?_, fun k hk => ?_⟩, ?_⟩
    · have hex := excessSum_replaceWithTwo B c.parts hj_lt
        (P₁, (GeneralPart.buildWithCost P₁ hm).1) (P₂, (GeneralPart.buildWithCost P₂ hm).1)
      dsimp only at hex
      have h01 : P₁.card - B = 0 := by omega
      have h02 : P₂.card - B = 0 := by omega
      have hold : (c.parts[jIdx]'hj_lt).1.card - B = B - 1 := by omega
      rw [h01, h02, hold] at hex
      change excessSum B parts' + (B - 1) = excessSum B c.parts + 0 + 0 at hex
      change B * parts'.size + excessSum B parts' ≤ E + B + (c.opsInEpoch + 1)
      rw [hparts'_sz]
      have hmul : B * (c.parts.size + 1) = B * c.parts.size + B := by ring
      rw [hmul]; omega
    · rw [replaceWithTwo_getElem c.parts hj_lt _ _ k.1 hk]
      have hfilt_eq : ∀ (K : Interval α),
          finPartIndex seps' K = k ↔
            (if finSepRank c.seps K < jIdx then finSepRank c.seps K
             else if finSepRank c.seps K = jIdx then (if sNew ≤ K then jIdx + 1 else jIdx)
             else finSepRank c.seps K + 1) = k.1 := fun K => by
        rw [Fin.ext_iff]
        change finSepRank seps' K = k.1 ↔ _
        rw [finSepRank_insertFinSep hsort hj_le_seps hlo hhi K]
      split_ifs with hk1 hk2 hk3
      · have hko : k.1 < c.parts.size := by omega
        have hpk := hparts ⟨k.1, by omega⟩ hko
        have hfeq : (c.parts[k.1]'hko).1 =
            (insert I S).filter (fun K => finPartIndex seps' K = k) := by
          rw [hpk.1]; ext K; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hKS, hKrk⟩
            have hrkK : finSepRank c.seps K = k.1 := congrArg Fin.val hKrk
            refine ⟨Or.inr hKS, (hfilt_eq K).mpr ?_⟩
            simp [hrkK, hk1]
          · rintro ⟨hK, hKrk⟩
            have h1 := (hfilt_eq K).mp hKrk
            have hrkK : finSepRank c.seps K = k.1 := by
              split_ifs at h1 <;> omega
            rcases hK with rfl | hKS
            · have : jIdx = k.1 := hj_eq.trans hrkK; omega
            · exact ⟨hKS, Fin.ext hrkK⟩
        exact ⟨hfeq, hpk.2.1, hpk.2.2⟩
      · have hfeq : P₁ = (insert I S).filter (fun K => finPartIndex seps' K = k) := by
          ext K; rw [Finset.mem_filter]
          constructor
          · intro hK1
            have hKP' := hP1_sub hK1
            have hKS' := hP'_sub hKP'
            rw [hP'_eq, Finset.mem_filter] at hKP'
            have hrkK : finSepRank c.seps K = jIdx := (congrArg Fin.val hKP'.2).trans hj_eq.symm
            have hKlt : ¬ sNew ≤ K := not_le_of_gt (hL1_lt_s K (List.mem_toFinset.mp hK1))
            refine ⟨hKS', (hfilt_eq K).mpr ?_⟩
            simp [hrkK, hKlt, hk2]
          · rintro ⟨hKS', hKrk⟩
            have h1 := (hfilt_eq K).mp hKrk
            have hrkK : finSepRank c.seps K = jIdx ∧ ¬ sNew ≤ K := by
              split_ifs at h1 with ha hb hc
              · omega
              · omega
              · exact ⟨hb, hc⟩
              · omega
            have hKP' : K ∈ P' := by
              rw [hP'_eq, Finset.mem_filter]
              exact ⟨hKS', Fin.ext (hrkK.1.trans hj_eq)⟩
            have hKsort : K ∈ sorted := (Finset.mem_sort _).mpr hKP'
            rw [← hsplit, List.mem_append] at hKsort
            rcases hKsort with hL1 | hL2
            · exact List.mem_toFinset.mpr hL1
            · exact False.elim (hrkK.2 (hs_le_L2 K hL2))
        exact ⟨hfeq, show P₁.card < 2 * B by omega, hbp1_rep⟩
      · have hfeq : P₂ = (insert I S).filter (fun K => finPartIndex seps' K = k) := by
          ext K; rw [Finset.mem_filter]
          constructor
          · intro hK2
            have hKP' := hP2_sub hK2
            have hKS' := hP'_sub hKP'
            rw [hP'_eq, Finset.mem_filter] at hKP'
            have hrkK : finSepRank c.seps K = jIdx := (congrArg Fin.val hKP'.2).trans hj_eq.symm
            have hKle : sNew ≤ K := hs_le_L2 K (List.mem_toFinset.mp hK2)
            refine ⟨hKS', (hfilt_eq K).mpr ?_⟩
            simp [hrkK, hKle, hk3]
          · rintro ⟨hKS', hKrk⟩
            have h1 := (hfilt_eq K).mp hKrk
            have hrkK : finSepRank c.seps K = jIdx ∧ sNew ≤ K := by
              split_ifs at h1 with ha hb hc
              · omega
              · exact ⟨hb, hc⟩
              · omega
              · omega
            have hKP' : K ∈ P' := by
              rw [hP'_eq, Finset.mem_filter]
              exact ⟨hKS', Fin.ext (hrkK.1.trans hj_eq)⟩
            have hKsort : K ∈ sorted := (Finset.mem_sort _).mpr hKP'
            rw [← hsplit, List.mem_append] at hKsort
            rcases hKsort with hL1 | hL2
            · exact False.elim (not_lt_of_ge hrkK.2 (hL1_lt_s K hL1))
            · exact List.mem_toFinset.mpr hL2
        exact ⟨hfeq, show P₂.card < 2 * B by omega, hbp2_rep⟩
      · have hk_sz : k.1 < c.parts.size + 1 := by
          change k.1 < parts'.size at hk; omega
        have hko : k.1 - 1 < c.parts.size := by omega
        have hpk := hparts ⟨k.1 - 1, by omega⟩ hko
        have hfeq : (c.parts[k.1 - 1]'hko).1 =
            (insert I S).filter (fun K => finPartIndex seps' K = k) := by
          rw [hpk.1]; ext K; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hKS, hKrk⟩
            have hrkK : finSepRank c.seps K = k.1 - 1 := congrArg Fin.val hKrk
            refine ⟨Or.inr hKS, (hfilt_eq K).mpr ?_⟩
            have hgt1 : ¬ finSepRank c.seps K < jIdx := by omega
            have hne1 : finSepRank c.seps K ≠ jIdx := by omega
            simp only [hgt1, hne1, ↓reduceIte]; omega
          · rintro ⟨hK, hKrk⟩
            have h1 := (hfilt_eq K).mp hKrk
            have hrkK : finSepRank c.seps K = k.1 - 1 := by
              split_ifs at h1 <;> omega
            rcases hK with rfl | hKS
            · have : jIdx = k.1 - 1 := hj_eq.trans hrkK; omega
            · exact ⟨hKS, Fin.ext hrkK⟩
        exact ⟨hfeq, hpk.2.1, hpk.2.2⟩
    · simp only [genDisPotential_eq]
      have hB_le_pow : B ≤ B ^ (m - 1) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hLcb1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hover : (StaticMap.rankWithCost I c.sepMap).2 + 4 * B +
          (buildFinSepMapWithCost seps').2 + c.parts.size + 1 ≤
          genPartC m * B ^ (m - 1) * L ^ 3 := by
        have h1 : (StaticMap.rankWithCost I c.sepMap).2 + 4 * B +
            (buildFinSepMapWithCost seps').2 + c.parts.size + 1 ≤
            L + 4 * B + (4 * (c.seps.length + 1) + 2) + c.parts.size + 1 := by
          rw [← hseps'_len]; omega
        have h2 : L + 4 * B + (4 * (c.seps.length + 1) + 2) + c.parts.size + 1 ≤
            L + 4 * B + 10 * B ^ (m - 1) + 8 := by omega
        have h3 : L + 4 * B + 10 * B ^ (m - 1) + 8 ≤ 25 * B ^ (m - 1) * L ^ 3 := by
          have ha : L ≤ B ^ (m - 1) * L ^ 3 := by
            have : L ≤ L ^ 3 := le_trans hLsq hLcb
            exact le_trans this (Nat.le_mul_of_pos_left _ hBpow)
          have hb : 4 * B ≤ 4 * B ^ (m - 1) * L ^ 3 := by
            have := Nat.mul_le_mul_left 4 hB_le_pow
            exact le_trans this (Nat.le_mul_of_pos_right _ hLcb1)
          have hc : 10 * B ^ (m - 1) ≤ 10 * B ^ (m - 1) * L ^ 3 :=
            Nat.le_mul_of_pos_right _ hLcb1
          have hd : 8 ≤ 8 * B ^ (m - 1) * L ^ 3 := by
            have := Nat.mul_pos hBpow hLcb1
            nlinarith only [this]
          nlinarith only [ha, hb, hc, hd]
        have h25 : 25 ≤ genPartC m := by
          rw [genPartC_eq]
          have h1' : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
          have h2' : 25 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith only [hm]
          exact le_trans h2' (Nat.le_mul_of_pos_right _ h1')
        exact le_trans (le_trans h1 h2) (le_trans h3 (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ h25)))
      dsimp only [E, B, L] at hover hbp1_cL hbp2_cL hpot_inc h3_le_pot ⊢
      nlinarith only [hover, hbp1_cL, hbp2_cL, hpot_inc, h3_le_pot]

/-- Local deletion from `GeneralDisState`: rebuilds the target part in `O_m(B^(m - 1) log³ E)`. -/
@[expose] noncomputable def generalDisDeleteLocalWithCost {m : ℕ} (hm : 3 ≤ m)
    (c : GeneralDisState α m) (I : Interval α) : GeneralDisState α m × ℕ :=
  let rk := StaticMap.rankWithCost I c.sepMap
  let jIdx := rk.1
  let S' := c.allItems.erase I
  if hj : jIdx < c.parts.size then
    let P' := (c.parts[jIdx]'hj).1.erase I
    let bp := GeneralPart.buildWithCost P' hm
    let parts' := c.parts.set jIdx (P', bp.1) hj
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, parts'⟩, rk.2 + bp.2 + 1)
  else
    (⟨c.epochN, c.opsInEpoch + 1, S', c.seps, c.sepMap, c.parts⟩, rk.2 + 1)

theorem generalDisDeleteLocalWithCost_spec {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {c : GeneralDisState α m} (hr : c.Rep hm S) (I : Interval α) :
    let res := generalDisDeleteLocalWithCost hm c I
    res.1.CoreRep hm (S.erase I) ∧
    res.2 + genDisPotential m (S.erase I) res.1 ≤
      genDisPotential m S c +
        2 * genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hall, hsort, hsepm, hsz, hexcess, hparts⟩ := hr
  set E := c.epochN
  set B := genB m E
  set L := genLog E
  have hB2 : 2 ≤ B := two_le_genB (by omega) hE1
  have hL6 : 6 ≤ L := by dsimp only [L]; rw [genLog_eq]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL6]
  have hLcb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL6, hLsq]
  have hBpow : 1 ≤ B ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hrk_eq, hrk_c⟩ := hsepm.rankWithCost_spec hsort I
  set jIdx := (StaticMap.rankWithCost I c.sepMap).1
  have hj_eq : jIdx = (finPartIndex c.seps I).1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by have := (finPartIndex c.seps I).2; omega
  set jFin : Fin (c.seps.length + 1) := finPartIndex c.seps I
  have hP_old := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hP_old_j : (c.parts[jIdx]'hj_lt).1 = S.filter (fun K => finPartIndex c.seps K = jFin) := by
    simpa [hj_eq] using hP_old.1
  have hP_old_card : (c.parts[jIdx]'hj_lt).1.card < 2 * B := by
    simpa [hj_eq] using hP_old.2.1
  set P' := (c.parts[jIdx]'hj_lt).1.erase I
  have hP'_eq : P' = (S.erase I).filter (fun K => finPartIndex c.seps K = jFin) := by
    ext K; simp only [P', hP_old_j, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hKS, hKj⟩; exact ⟨⟨hne, hKS⟩, hKj⟩
    · rintro ⟨⟨hne, hKS⟩, hKj⟩; exact ⟨hne, hKS, hKj⟩
  have hP'_sub : P' ⊆ S := by
    rw [hP'_eq]; exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨hbp_rep, _⟩ := GeneralPart.buildWithCost_spec (hd.subset hP'_sub) hm
  have hP'_card : P'.card < 2 * B := lt_of_le_of_lt Finset.card_erase_le hP_old_card
  have hS'_le : (S.erase I).card ≤ S.card := Finset.card_erase_le
  have hS_le_S' : S.card ≤ (S.erase I).card + 1 := by
    by_cases hIS : I ∈ S
    · have := Finset.card_erase_add_one hIS; omega
    · rw [Finset.erase_eq_of_notMem hIS]; omega
  have hlimE : genLim E ≤ E := genLim_le_self hE1
  have hB_le_E : B ≤ E + 1 := by
    dsimp only [B]; rw [genB_eq]
    have hpow := natNthRoot_pow_le (by omega : 1 ≤ m) E
    by_cases h0 : natNthRoot m E = 0
    · omega
    · have h1 : natNthRoot m E ≤ (natNthRoot m E) ^ m := by
        calc natNthRoot m E = (natNthRoot m E) ^ 1 := (pow_one _).symm
          _ ≤ (natNthRoot m E) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hlogP' : Nat.log 2 (2 * P'.card + 4) + 5 ≤ L := by
    have h1 : P'.card ≤ S.card := Finset.card_le_card hP'_sub
    have := Nat.log_mono_right (b := 2) (show 2 * P'.card + 4 ≤ 4 * E + 8 by omega)
    dsimp only [L]; rw [genLog_eq]; omega
  have hbp_cL := buildWithCost_le_genPartC hm (hd.subset hP'_sub) (by omega : 1 ≤ B)
    (le_of_lt hP'_card) hlogP'
  have hrk_L : (StaticMap.rankWithCost I c.sepMap).2 ≤ L := by
    have hseps_E : c.seps.length ≤ 4 * E + 8 := by
      have h1 : B * c.parts.size ≤ 2 * E + B := by omega
      have h2 : 2 * (c.seps.length + 1) ≤ B * c.parts.size := by
        rw [hsz]; exact Nat.mul_le_mul_right _ hB2
      omega
    have := Nat.log_mono_right (b := 2) hseps_E
    dsimp only [L]; rw [genLog_eq]; omega
  unfold generalDisDeleteLocalWithCost
  dsimp only
  simp only [show (StaticMap.rankWithCost I c.sepMap).1 < c.parts.size from hj_lt, ↓reduceDIte]
  refine ⟨⟨hE1, by dsimp only [E] at *; omega, by dsimp only [E] at *; omega,
    fun h2 => by have := hS_lo h2; dsimp only [E] at this ⊢; omega, by rw [hall], hsort, hsepm,
    by rw [Array.size_set]; exact hsz, ?_, fun k hk => ?_⟩, ?_⟩
  · rw [Array.size_set]
    have hex := excessSum_set_eq B c.parts hj_lt (P', (GeneralPart.buildWithCost P' hm).1)
    dsimp only at hex
    have hle : P'.card ≤ (c.parts[jIdx]'hj_lt).1.card := Finset.card_erase_le
    change B * c.parts.size +
      excessSum B (c.parts.set jIdx (P', (GeneralPart.buildWithCost P' hm).1) hj_lt) ≤
      E + B + (c.opsInEpoch + 1)
    omega
  · by_cases hkj : k = jFin
    · subst hkj
      rw [Array.getElem_set]
      split_ifs with h
      · clear h
        exact ⟨hP'_eq, hP'_card, hbp_rep⟩
      · exact False.elim (h hj_eq)
    · have hk_ne : (StaticMap.rankWithCost I c.sepMap).1 ≠ k.1 :=
        fun h => hkj (Fin.ext (h.symm.trans hj_eq))
      have hk_orig : k.1 < c.parts.size := by simpa using hk
      have hpk := hparts k hk_orig
      have hfilt_ne : (S.erase I).filter (fun K => finPartIndex c.seps K = k) =
          S.filter (fun K => finPartIndex c.seps K = k) := by
        ext K; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hKS⟩, hKk⟩; exact ⟨hKS, hKk⟩
        · rintro ⟨hKS, hKk⟩; exact ⟨⟨fun heq => hkj (heq ▸ hKk).symm, hKS⟩, hKk⟩
      rw [Array.getElem_set]
      simp only [hk_ne, ↓reduceIte, hfilt_ne]
      exact hpk
  · simp only [genDisPotential_eq]
    have hpot_inc : genPotUnit m * B ^ (m - 1) * L ^ 3 * (c.opsInEpoch + 1) =
        genPotUnit m * B ^ (m - 1) * L ^ 3 * c.opsInEpoch +
        genPotUnit m * B ^ (m - 1) * L ^ 3 := by ring
    have h2_le_pot : 2 * genPartC m * B ^ (m - 1) * L ^ 3 ≤
        genPotUnit m * B ^ (m - 1) * L ^ 3 := by
      have h1 : 2 * genPartC m ≤ genPotUnit m := by
        have := three_mul_genPartC_le_genPotUnit m; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    have hL1 : L + 1 ≤ genPartC m * B ^ (m - 1) * L ^ 3 := by
      have h1 : L + 1 ≤ 2 * L ^ 3 := by nlinarith only [hL6, hLsq, hLcb]
      have h2 : 2 ≤ genPartC m * B ^ (m - 1) := by
        have hc : 2 ≤ genPartC m := by
          rw [genPartC_eq]
          have hp : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
          have hm2 : 2 ≤ 5000 * (m + 2) * (m ^ 2 + m + 1) := by nlinarith only [hm]
          exact le_trans hm2 (Nat.le_mul_of_pos_right _ hp)
        exact le_trans hc (Nat.le_mul_of_pos_right _ hBpow)
      nlinarith only [h1, h2]
    dsimp only [E, B, L] at hrk_L hbp_cL hpot_inc h2_le_pot hL1 ⊢
    nlinarith only [hrk_L, hbp_cL, hpot_inc, h2_le_pot, hL1]

/-! ### Executable `StateTransitionImpl`, `theorem_multi_machine` & `theorem_combined` -/

/-- Full executable step function for the `O_m(n^{1 - 1/m} log³ n)` `m`-machine DIS structure
(`3 ≤ m`, §3.2). -/
@[expose] noncomputable def generalDisStep {m : ℕ} (hm : 3 ≤ m) (c : GeneralDisState α m) :
    (o : DisOp α) → StepResult (GeneralDisState α m) ℕ o.Result
  | .insert I =>
    let loc := generalDisInsertLocalWithCost hm c I
    let reb := maybeRebuildGeneralEpochWithCost hm loc.1.allItems loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .delete I =>
    let loc := generalDisDeleteLocalWithCost hm c I
    let reb := maybeRebuildGeneralEpochWithCost hm loc.1.allItems loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .query =>
    let q := generalDisQueryWithCost hm c
    ⟨c, q.1, q.2⟩

/-- Explicit `m`-only amortized constant for `generalDisCharge`. -/
@[expose] def generalDisConst (m : ℕ) : ℕ := 500 * 2 ^ (m - 1) * genPotUnit m

/-- Amortized per-operation charge for `m ≥ 3` machines:
`O_m((⌊|S|^{1/m}⌋ + 1)^(m - 1) * (log₂(|S| + 2) + 1)³)`. -/
@[expose] def generalDisCharge (m : ℕ) (S : Finset (Interval α)) (_ : DisOp α) : ℕ :=
  generalDisConst m * (natNthRoot m S.card + 1) ^ (m - 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3

/-- Closed-form formula for `generalDisCharge`. -/
theorem generalDisCharge_eq (m : ℕ) (S : Finset (Interval α)) (o : DisOp α) :
    generalDisCharge m S o =
      generalDisConst m * (natNthRoot m S.card + 1) ^ (m - 1) *
        (Nat.log 2 (S.card + 2) + 1) ^ 3 := rfl

private theorem epoch_charge_le_generalDisCharge {m : ℕ} {hm : 3 ≤ m} {S : Finset (Interval α)}
    {c : GeneralDisState α m} (hr : c.Rep hm S) (o : DisOp α) :
    2 * genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 ≤
      generalDisCharge m S o := by
  have hE := hr.epochN_le
  have hB := genB_le_two_mul (by omega : 1 ≤ m) hE
  have hL := genLog_le_six_mul hE
  have hBpow : (genB m c.epochN) ^ (m - 1) ≤
      2 ^ (m - 1) * (natNthRoot m S.card + 1) ^ (m - 1) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hB (m - 1)
  have hLcb : (genLog c.epochN) ^ 3 ≤ 216 * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hL 3
    have h2 : (6 * (Nat.log 2 (S.card + 2) + 1)) ^ 3 =
        216 * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by ring
    omega
  have hm1 := Nat.mul_le_mul hBpow hLcb
  unfold generalDisCharge generalDisConst
  calc 2 * genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3
      = 2 * genPotUnit m * ((genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3) := by ring
    _ ≤ 2 * genPotUnit m *
          (2 ^ (m - 1) * (natNthRoot m S.card + 1) ^ (m - 1) *
            (216 * (Nat.log 2 (S.card + 2) + 1) ^ 3)) :=
        Nat.mul_le_mul_left _ hm1
    _ = 432 * 2 ^ (m - 1) * genPotUnit m * (natNthRoot m S.card + 1) ^ (m - 1) *
          (Nat.log 2 (S.card + 2) + 1) ^ 3 := by ring
    _ ≤ 500 * 2 ^ (m - 1) * genPotUnit m * (natNthRoot m S.card + 1) ^ (m - 1) *
          (Nat.log 2 (S.card + 2) + 1) ^ 3 := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ (by omega)

/-- Executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α m` (`3 ≤ m`, §3.2). -/
@[expose] noncomputable def multiMachineDisImpl {m : ℕ} (hm : 3 ≤ m) :
    StateTransitionImpl (disSpec α m) (Execution.ofStep (generalDisStep (α := α) hm)) :=
  StateTransitionImpl.ofStep (D := disSpec α m) (GeneralDisState.Rep hm) (generalDisStep hm)
    fun {S c} o hr hv => by
      cases o with
      | insert I =>
        have hd' : DistinctEndpoints (insert I S) := hv
        have hloc := (generalDisInsertLocalWithCost_spec hr I hd').1
        have hall_eq : (generalDisInsertLocalWithCost hm c I).1.allItems = insert I S :=
          hloc.2.2.2.2.1
        have hreb := (maybeRebuildGeneralEpochWithCost_spec hd' hloc).1
        refine ⟨rfl, ?_⟩
        change GeneralDisState.Rep hm (insert I S)
          (maybeRebuildGeneralEpochWithCost hm
            (generalDisInsertLocalWithCost hm c I).1.allItems
            (generalDisInsertLocalWithCost hm c I).1).1
        rw [hall_eq]; exact hreb
      | delete I =>
        have hd : DistinctEndpoints S := hv
        have hloc := (generalDisDeleteLocalWithCost_spec hd hr I).1
        have hall_eq : (generalDisDeleteLocalWithCost hm c I).1.allItems = S.erase I :=
          hloc.2.2.2.2.1
        have hreb :=
          (maybeRebuildGeneralEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).1
        refine ⟨rfl, ?_⟩
        change GeneralDisState.Rep hm (S.erase I)
          (maybeRebuildGeneralEpochWithCost hm
            (generalDisDeleteLocalWithCost hm c I).1.allItems
            (generalDisDeleteLocalWithCost hm c I).1).1
        rw [hall_eq]; exact hreb
      | query =>
        have hd : DistinctEndpoints S := hv
        obtain ⟨hq, _⟩ := generalDisQueryWithCost_spec hd hr
        exact ⟨by simpa [generalDisStep, disSpec_stepFn_query] using hq, hr⟩

/-- **General `m`-Machine Theorem (§3.2, `main.tex:1120-1245`)**: For every `m ≥ 3`, the concrete
structure `multiMachineDisImpl hm` implements `m`-machine Dynamic Interval Scheduling
(`disSpec α m`) with an `Amortized` certificate whose per-operation charge is
`O_m((⌊|S|^{1/m}⌋ + 1)^(m - 1) * (log₂(|S| + 2) + 1)³)` across `insert`, `delete`, and `query`. -/
theorem theorem_multi_machine {m : ℕ} (hm : 3 ≤ m) :
    Amortized (multiMachineDisImpl (α := α) hm) id (genDisPotential m) (generalDisCharge m) := by
  refine Amortized.ofFn fun {S c o a c' trace} hr hv he => ?_
  have hr' : GeneralDisState.Rep hm S c := hr
  have he' : generalDisStep hm c o = ⟨c', a, trace⟩ := he
  cases o with
  | insert I =>
    have hd' : DistinctEndpoints (insert I S) := hv
    obtain ⟨hloc, hloc_cost⟩ := generalDisInsertLocalWithCost_spec hr' I hd'
    have hall_eq : (generalDisInsertLocalWithCost hm c I).1.allItems = insert I S :=
      hloc.2.2.2.2.1
    have hreb := (maybeRebuildGeneralEpochWithCost_spec hd' hloc).2
    simp only [generalDisStep, hall_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α m).stepFn S (.insert I)).1 = insert I S := rfl
    rw [hstep]
    have hch := epoch_charge_le_generalDisCharge hr' (.insert I)
    dsimp only [id]; omega
  | delete I =>
    have hd : DistinctEndpoints S := hv
    obtain ⟨hloc, hloc_cost⟩ := generalDisDeleteLocalWithCost_spec hd hr' I
    have hall_eq : (generalDisDeleteLocalWithCost hm c I).1.allItems = S.erase I :=
      hloc.2.2.2.2.1
    have hreb :=
      (maybeRebuildGeneralEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).2
    simp only [generalDisStep, hall_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α m).stepFn S (.delete I)).1 = S.erase I := rfl
    rw [hstep]
    have hch := epoch_charge_le_generalDisCharge hr' (.delete I)
    dsimp only [id]; omega
  | query =>
    have hd : DistinctEndpoints S := hv
    obtain ⟨_, hq_cost⟩ := generalDisQueryWithCost_spec hd hr'
    simp only [generalDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α m).stepFn S .query).1 = S := rfl
    rw [hstep]
    have hch := epoch_charge_le_generalDisCharge hr' .query
    have h3 : 3 * genPartC m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 ≤
        2 * genPotUnit m * (genB m c.epochN) ^ (m - 1) * (genLog c.epochN) ^ 3 := by
      have h1 : 3 * genPartC m ≤ 2 * genPotUnit m := by
        have := three_mul_genPartC_le_genPotUnit m; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    dsimp only [id]; omega

/-- Adaptive-client corollary of `theorem_multi_machine`: starting from `∅`, any valid adaptive
client executes with exact `optISPlus m` answers and zero initial potential. -/
theorem theorem_multi_machine_client {m : ℕ} (hm : 3 ≤ m) {β : Type}
    (p : (disSpec α m).Client β)
    (hv : (disSpec α m).ValidHistory ∅ ((disSpec α m).clientHistory ∅ p)) :
    ∃ c' traces,
      Executes (Execution.ofStep (generalDisStep (α := α) hm)) p (GeneralDisState.empty hm)
        ((disSpec α m).clientResult ∅ p) c' traces ∧
      GeneralDisState.Rep hm ((disSpec α m).clientState ∅ p) c' ∧
      total id traces ≤
        (disSpec α m).totalCost (generalDisCharge m) ∅ ((disSpec α m).clientHistory ∅ p) := by
  obtain ⟨c', traces, hexec, hrep, hbound⟩ :=
    (theorem_multi_machine (α := α) hm).exists_executes p (GeneralDisState.rep_empty hm) hv
  have hpot0 : genDisPotential m (∅ : Finset (Interval α)) (GeneralDisState.empty hm) = 0 :=
    genDisPotential_empty hm
  rw [hpot0, Nat.add_zero] at hbound
  exact ⟨c', traces, hexec, hrep, le_trans (Nat.le_add_right _ _) hbound⟩

end GeneralMultiMachineMain

end Papers.arxiv_2203_14310
