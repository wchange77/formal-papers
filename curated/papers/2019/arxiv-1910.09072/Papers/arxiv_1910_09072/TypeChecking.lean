module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.TypeCheckingHalf2

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Theorem 2: ω-NSST Type Checking is in `PSPACE`

This module completes the `PSPACE` proof of **Theorem 2 (`thm:typecheck`, `main.tex:920-975`)** by
proving `exists_h2WitnessCheck_iff` and `hasImageFailure_mem_PSPACE`, then combining Half 1
(`hasDomainFailure_mem_PSPACE`) and Half 2 (`hasImageFailure_mem_PSPACE`) under Boolean closure of
`PSPACE` (`Cslib.Complexity.compl_mem_PSPACE`, `Cslib.Complexity.inter_mem_PSPACE`).

We also provide an executable `Bool` decision procedure `typeCheckingBool` and computable
`DecidablePred (· ∈ TypeCheckingProblem)`.

## Main definitions
- `Papers.arxiv_1910_09072.typeCheckingBool`: executable Savitch-based decision procedure for
  the ω-NSST type-checking problem.

## Main results
- `Papers.arxiv_1910_09072.hasImageFailure_mem_PSPACE`:
  `{ inst | HasImageFailureLasso inst } ∈ Cslib.Complexity.PSPACE encTypeCheckingInstance`.
- `Papers.arxiv_1910_09072.typeChecking_mem_PSPACE` (**Theorem 2 / `thm:typecheck`**):
  `TypeCheckingProblem ∈ Cslib.Complexity.PSPACE encTypeCheckingInstance`.
- `Papers.arxiv_1910_09072.decidableTypeChecking`: computable decidability of
  `TypeCheckingProblem`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

public section

/-- Computable Savitch-based decision procedure for the ω-NSST type-checking problem. -/
@[expose] def typeCheckingBool (inst : TypeCheckingInstance) : Bool :=
  !hasDomainFailureBool inst && !hasImageFailureBool inst

/-- Exact equivalence between `h2WitnessCheck` and `HasImageFailureLasso`. -/
theorem exists_h2WitnessCheck_iff (inst : TypeCheckingInstance) :
    (∃ w : List Bool, w.length = h2WitnessWidth (toRawTC inst) ∧
        h2WitnessCheck (toRawTC inst) w = true) ↔
      HasImageFailureLasso inst := by
  set raw := toRawTC inst
  set h2W := h2StateWidth raw
  set s₁ := inst.M₁.numStates
  set s₂ := inst.M₂.numStates
  have hs1_raw : raw.2.2.1.1 = s₁ := rfl
  have hs2_raw : raw.2.2.2.2.1 = s₂ := rfl
  constructor
  · rintro ⟨w, hwlen, hchk⟩
    rw [h2WitnessCheck_eq_true_iff] at hchk
    simp only [hs1_raw, hs2_raw] at hchk
    rcases hchk with ⟨hiV, hiI, haV, hnV, hanS, hacc1, hstT, hgrow, hnot2, hstem, hcyc⟩
    have hli : (bitSlice w 0 h2W).length = h2W :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw]; omega)
    have hla : (bitSlice w h2W h2W).length = h2W :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw]; omega)
    have hln : (bitSlice w (2 * h2W) h2W).length = h2W :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw]; omega)
    have hls1 : (bitSlice w (3 * h2W) s₁).length = s₁ :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw]; omega)
    have hls2 : (bitSlice w (3 * h2W + s₁ + 1) s₂).length = s₂ :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw]; omega)
    have hlvs : (bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂).length = s₂ :=
      bitSlice_length_of_le (by rw [hwlen, h2WitnessWidth_eq, hs1_raw, hs2_raw])
    obtain ⟨initSt, hinitSt⟩ := (h2Valid_iff inst hli).mp hiV
    obtain ⟨ancSt, hancSt⟩ := (h2Valid_iff inst hla).mp haV
    obtain ⟨nextSt, hnextSt⟩ := (h2Valid_iff inst hln).mp hnV
    rw [hinitSt] at hiI hstem
    rw [hancSt] at hanS hstem hcyc
    rw [hnextSt] at hanS hcyc
    obtain ⟨h1m, h1t, h1m2, h1tbl⟩ := (h2IsInit_enc inst initSt).mp hiI
    obtain ⟨c₀, hc₀⟩ := (h2HasStepWith_enc inst ancSt nextSt _ hlvs).mp hanS
    obtain ⟨u₁, ρ₁, h1_0, h1_last, h1_st⟩ := (h2_stem_iff inst initSt ancSt).mp hstem
    rw [h2GetQ1_enc, h2GetST_enc] at hcyc
    have hancAcc_eq : ((raw.2.2.2.1.2.2.2.2.1).any (· == ancSt.2.1.val)) =
        decide (ancSt.2.1 ∈ inst.T.accept) :=
      Bool.eq_iff_iff.mpr (by simp [raw, toRawTC_T, rawNBT_accept, Fin.val_inj])
    rw [hancAcc_eq] at hcyc
    obtain ⟨u_rest, ρ_rest, vis_rest, hr_0, hr_last, hr_st, hr_s1, hr_t, hr_s2⟩ :=
      (h2_cycle_iff inst nextSt ancSt (singletonBits s₁ ancSt.1.val) (bitSlice w (3 * h2W) s₁)
        (decide (ancSt.2.1 ∈ inst.T.accept)) (w.getD (3 * h2W + s₁) false)
        (bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂) (bitSlice w (3 * h2W + s₁ + 1) s₂)
        (singletonBits_length _ _) hls1 hlvs hls2).mp hcyc
    let u₂ : List (Fin inst.inAlpha) := c₀ :: u_rest
    let ρ₂ : Fin (u₂.length + 1) → Half2State inst := fun i =>
      if h : i.val = 0 then ancSt else ρ_rest ⟨i.val - 1, by simp [u₂]; omega⟩
    let vis₂ : Fin u₂.length → Fin s₂ → Bool := fun i =>
      if h : i.val = 0 then fun r => (bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂).getD r.val false
      else vis_rest ⟨i.val - 1, by have := i.isLt; simp [u₂] at this; omega⟩
    have hvis₂_eq : ∀ r : Fin s₂,
        ((List.finRange u₂.length).any fun i => vis₂ i r) =
          (bitSlice w (3 * h2W + s₁ + 1) s₂).getD r.val false := fun r => by
      rw [hr_s2 r]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hi⟩
        cases hv : i.val with
        | zero => simp only [vis₂, hv, ↓reduceDIte] at hi; exact Or.inl hi
        | succ j =>
          have hj : j < u_rest.length := by have := i.isLt; simp [u₂] at this; omega
          simp only [vis₂, hv, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hi
          exact Or.inr ⟨⟨j, hj⟩, hi⟩
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp [u₂]⟩, by simpa [vis₂] using h0⟩
        · exact ⟨⟨j.val + 1, by simp [u₂, j.isLt]⟩, by
            simp only [vis₂, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; exact hj⟩
    refine ⟨ancSt, u₁, ρ₁, u₂, ρ₂, vis₂, h1_0.symm ▸ h1m, h1_0.symm ▸ h1t, h1_0.symm ▸ h1m2,
      fun y => h1_0.symm ▸ h1tbl y, h1_last, h1_st, by simp [u₂], by simp [ρ₂], ?_, fun i => ?_,
      ?_, ?_, ?_, ?_⟩
    · simp only [ρ₂, u₂, List.length_cons, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel]; exact hr_last
    · cases hi : i.val with
      | zero =>
        have h0 : ρ₂ i.castSucc = ancSt := by simp only [ρ₂, Fin.val_castSucc, hi, ↓reduceDIte]
        have h1 : ρ₂ i.succ = nextSt := by
          simp only [ρ₂, Fin.val_succ, hi, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
          exact hr_0
        have hc : u₂[i] = c₀ := by simp [u₂, hi]
        have hv : vis₂ i = fun r => (bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂).getD r.val false := by
          simp only [vis₂, hi, ↓reduceDIte]
        rw [h0, h1, hc, hv]; exact hc₀
      | succ j =>
        have hj : j < u_rest.length := by have := i.isLt; simp [u₂] at this; omega
        have h0 : ρ₂ i.castSucc = ρ_rest (⟨j, hj⟩ : Fin u_rest.length).castSucc := by
          simp only [ρ₂, Fin.val_castSucc, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rfl
        have h1 : ρ₂ i.succ = ρ_rest (⟨j, hj⟩ : Fin u_rest.length).succ := by
          simp only [ρ₂, Fin.val_succ, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rfl
        have hc : u₂[i] = u_rest[j]'hj := by simp [u₂, hi]
        have hv : vis₂ i = vis_rest ⟨j, hj⟩ := by
          simp only [vis₂, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        rw [h0, h1, hc, hv]; exact hr_st ⟨j, hj⟩
    · change rawMatchesAccSet (rawDMA inst.M₁) (bitSlice w (3 * h2W) s₁) = true at hacc1
      rw [rawMatchesAccSet_rawDMA] at hacc1
      convert hacc1 using 1
      congr 1; funext r
      rw [hr_s1 r, singletonBits_getD r.isLt]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨i, hi⟩
        cases hv : i.val with
        | zero =>
          simp only [ρ₂, Fin.val_castSucc, hv, ↓reduceDIte] at hi
          exact Or.inl (congrArg Fin.val hi.symm)
        | succ j =>
          have hj : j < u_rest.length := by have := i.isLt; simp [u₂] at this; omega
          simp only [ρ₂, Fin.val_castSucc, hv, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel] at hi
          exact Or.inr ⟨⟨j, hj⟩, hi⟩
      · rintro (hr_anc | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp [u₂]⟩, by simp [ρ₂, Fin.ext hr_anc]⟩
        · refine ⟨⟨j.val + 1, by simp [u₂, j.isLt]⟩, ?_⟩
          simp only [ρ₂, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact hj
    · rw [hr_t] at hstT
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
        true_and] at hstT
      rcases hstT with hanc | ⟨j, hj⟩
      · exact ⟨⟨0, by simp [u₂]⟩, by simpa [ρ₂] using hanc⟩
      · refine ⟨⟨j.val + 1, by simp [u₂, j.isLt]⟩, ?_⟩
        simp only [ρ₂, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        exact hj
    · simp only [List.any_eq_true, id_eq] at hgrow
      obtain ⟨b, hb_mem, rfl⟩ := hgrow
      rw [List.mem_iff_getElem] at hb_mem
      obtain ⟨r, hr, hget⟩ := hb_mem
      have hr' : r < s₂ := by rw [← hls2]; exact hr
      have hmem : ((List.finRange u₂.length).any fun i => vis₂ i ⟨r, hr'⟩) = true := by
        rw [hvis₂_eq ⟨r, hr'⟩, getD_eq_getElem _ _ hr]; exact hget
      simp only [List.any_eq_true, List.mem_finRange, true_and] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, ⟨r, hr'⟩, hi⟩
    · change rawMatchesAccSet (rawDMA inst.M₂) (bitSlice w (3 * h2W + s₁ + 1) s₂) = false at hnot2
      rw [rawMatchesAccSet_rawDMA] at hnot2
      convert hnot2 using 1
      congr 1; funext r; exact hvis₂_eq r
  · rintro ⟨ancSt, u₁, ρ₁, u₂, ρ₂, vis₂, h1m, h1t, h1m2, h1tbl, h1last, h1st, hu2pos,
      h2_0, h2_last, h2_st, hmatch1, ⟨iAccT, hiAccT⟩, ⟨iGrow, rGrow, hGrow⟩, hnotMatch2⟩
    cases u₂ with
    | nil => simp at hu2pos
    | cons c₀ u_rest =>
      let initSt := ρ₁ 0
      let nextSt := ρ₂ ⟨1, by simp⟩
      let seen1B : List Bool := (List.range s₁).map fun r =>
        if hr : r < s₁ then
          (List.finRange (c₀ :: u_rest).length).any fun i => decide ((ρ₂ i.castSucc).1 = ⟨r, hr⟩)
        else false
      let seen2B : List Bool := (List.range s₂).map fun r =>
        if hr : r < s₂ then (List.finRange (c₀ :: u_rest).length).any fun i => vis₂ i ⟨r, hr⟩
        else false
      let vs0B : List Bool := (List.finRange s₂).map (vis₂ ⟨0, by simp⟩)
      have hs1_len : seen1B.length = s₁ := by simp [seen1B]
      have hs2_len : seen2B.length = s₂ := by simp [seen2B]
      have hvs0_len : vs0B.length = s₂ := by simp [vs0B]
      let w : List Bool :=
        encH2State inst initSt ++ encH2State inst ancSt ++ encH2State inst nextSt ++
          seen1B ++ [true] ++ seen2B ++ vs0B
      have hwlen : w.length = h2WitnessWidth raw := by
        simp only [w, h2WitnessWidth_eq, List.length_append, List.length_singleton,
          encH2State_length, hs1_len, hs2_len, hvs0_len, hs1_raw, hs2_raw]
        change h2W + h2W + h2W + s₁ + 1 + s₂ + s₂ = 3 * h2W + s₁ + 1 + s₂ + s₂; omega
      have hb0 : bitSlice w 0 h2W = encH2State inst initSt := by
        simp only [w, List.append_assoc]
        rw [bitSlice_append_left (by simp [encH2State_length, h2W, raw])]
        simpa [encH2State_length, h2W, raw] using bitSlice_self (a := encH2State inst initSt)
      have hb1 : bitSlice w h2W h2W = encH2State inst ancSt := by
        simp only [w, List.append_assoc]
        rw [bitSlice_append_right (by simp [encH2State_length, h2W, raw]),
          encH2State_length, Nat.sub_self,
          bitSlice_append_left (by simp [encH2State_length, h2W, raw])]
        simpa [encH2State_length, h2W, raw] using bitSlice_self (a := encH2State inst ancSt)
      have hb2 : bitSlice w (2 * h2W) h2W = encH2State inst nextSt := by
        have hlen2 : (encH2State inst initSt ++ encH2State inst ancSt).length = 2 * h2W := by
          simp [encH2State_length, h2W, raw]; omega
        have hw' : w = (encH2State inst initSt ++ encH2State inst ancSt) ++
            (encH2State inst nextSt ++ seen1B ++ [true] ++ seen2B ++ vs0B) := by
          simp [w, List.append_assoc]
        rw [hw', bitSlice_append_right (by omega), hlen2, Nat.sub_self]
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          bitSlice_append_left (by simp [encH2State_length, h2W, raw])]
        simpa [encH2State_length, h2W, raw] using bitSlice_self (a := encH2State inst nextSt)
      have hb3 : bitSlice w (3 * h2W) s₁ = seen1B := by
        have hlen3 : (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt).length = 3 * h2W := by
          simp [encH2State_length, h2W, raw]; omega
        have hw' : w = (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt) ++ (seen1B ++ [true] ++ seen2B ++ vs0B) := by
          simp [w, List.append_assoc]
        rw [hw', bitSlice_append_right (by omega), hlen3, Nat.sub_self]
        rw [List.append_assoc, List.append_assoc, bitSlice_append_left (by omega)]
        simpa [hs1_len] using bitSlice_self (a := seen1B)
      have hbt : w.getD (3 * h2W + s₁) false = true := by
        have hlen4 : (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B).length = 3 * h2W + s₁ := by
          simp [encH2State_length, hs1_len, h2W, raw]; omega
        have hw' : w = (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B) ++ ([true] ++ seen2B ++ vs0B) := by
          simp [w, List.append_assoc]
        have hlt4 : 3 * h2W + s₁ < ((encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B) ++ ([true] ++ seen2B ++ vs0B)).length := by
          rw [List.length_append, hlen4]; simp
        have hsub : 3 * h2W + s₁ - (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B).length = 0 := by omega
        rw [hw', getD_eq_getElem _ _ hlt4, List.getElem_append_right (by omega)]
        simp only [hsub]
        rfl
      have hb4 : bitSlice w (3 * h2W + s₁ + 1) s₂ = seen2B := by
        have hlen5 : (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B ++ [true]).length = 3 * h2W + s₁ + 1 := by
          simp [encH2State_length, hs1_len, h2W, raw]; omega
        have hw' : w = (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B ++ [true]) ++ (seen2B ++ vs0B) := by
          simp [w, List.append_assoc]
        rw [hw', bitSlice_append_right (by omega), hlen5, Nat.sub_self,
          bitSlice_append_left (by omega)]
        simpa [hs2_len] using bitSlice_self (a := seen2B)
      have hb5 : bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂ = vs0B := by
        have hlen6 : (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B ++ [true] ++ seen2B).length =
            3 * h2W + s₁ + 1 + s₂ := by
          simp [encH2State_length, hs1_len, hs2_len, h2W, raw]; omega
        rw [show w = (encH2State inst initSt ++ encH2State inst ancSt ++
            encH2State inst nextSt ++ seen1B ++ [true] ++ seen2B) ++ vs0B from rfl,
          bitSlice_append_right (by omega), hlen6, Nat.sub_self]
        simpa [hvs0_len] using bitSlice_self (a := vs0B)
      refine ⟨w, hwlen, ?_⟩
      rw [h2WitnessCheck_eq_true_iff]
      simp only [hs1_raw, hs2_raw]
      rw [hb0, hb1, hb2, hb3, hbt, hb4, hb5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · exact (h2Valid_iff inst (encH2State_length inst initSt)).mpr ⟨initSt, rfl⟩
      · exact (h2IsInit_enc inst initSt).mpr ⟨h1m, h1t, h1m2, h1tbl⟩
      · exact (h2Valid_iff inst (encH2State_length inst ancSt)).mpr ⟨ancSt, rfl⟩
      · exact (h2Valid_iff inst (encH2State_length inst nextSt)).mpr ⟨nextSt, rfl⟩
      · refine (h2HasStepWith_enc inst ancSt nextSt vs0B hvs0_len).mpr ⟨c₀, ?_⟩
        have hst0 := h2_st ⟨0, by simp⟩
        have hvs0_eq : (fun r : Fin s₂ => vs0B.getD r.val false) = vis₂ ⟨0, by simp⟩ := by
          funext r
          rw [getD_eq_getElem _ _ (by rw [hvs0_len]; exact r.isLt)]
          simp [vs0B]
        rw [hvs0_eq]
        simpa [h2_0, nextSt] using hst0
      · change rawMatchesAccSet (rawDMA inst.M₁) seen1B = true
        rw [rawMatchesAccSet_rawDMA]
        convert hmatch1 using 1
        congr 1; funext r
        have hr : r.val < s₁ := r.isLt
        rw [getD_eq_getElem _ _ (by rw [hs1_len]; exact hr)]
        simp [seen1B, hr]
      · simp only [List.any_eq_true, id_eq]
        have hr : rGrow.val < s₂ := rGrow.isLt
        refine ⟨true, ?_, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨rGrow.val, by rw [hs2_len]; exact hr, ?_⟩
        simp only [seen2B, List.getElem_map, List.getElem_range, hr, ↓reduceDIte, List.any_eq_true,
          List.mem_finRange, true_and]
        exact ⟨iGrow, hGrow⟩
      · change rawMatchesAccSet (rawDMA inst.M₂) seen2B = false
        rw [rawMatchesAccSet_rawDMA]
        convert hnotMatch2 using 1
        congr 1; funext r
        have hr : r.val < s₂ := r.isLt
        rw [getD_eq_getElem _ _ (by rw [hs2_len]; exact hr)]
        simp [seen2B, hr]
      · exact (h2_stem_iff inst initSt ancSt).mpr ⟨u₁, ρ₁, rfl, h1last, h1st⟩
      · rw [h2GetQ1_enc, h2GetST_enc]
        have hancAcc_eq : ((raw.2.2.2.1.2.2.2.2.1).any (· == ancSt.2.1.val)) =
            decide (ancSt.2.1 ∈ inst.T.accept) :=
          Bool.eq_iff_iff.mpr (by simp [raw, toRawTC_T, rawNBT_accept, Fin.val_inj])
        rw [hancAcc_eq]
        refine (h2_cycle_iff inst nextSt ancSt (singletonBits s₁ ancSt.1.val) seen1B
          (decide (ancSt.2.1 ∈ inst.T.accept)) true vs0B seen2B
          (singletonBits_length _ _) hs1_len hvs0_len hs2_len).mpr
          ⟨u_rest, fun i => ρ₂ ⟨i.val + 1, by simp; omega⟩,
            fun i => vis₂ ⟨i.val + 1, by simp [i.isLt]⟩,
            rfl, h2_last, fun i => ?_, fun r => ?_, ?_, fun r => ?_⟩
        · exact h2_st ⟨i.val + 1, by simp [i.isLt]⟩
        · have hr : r.val < s₁ := r.isLt
          rw [getD_eq_getElem _ _ (by rw [hs1_len]; exact hr), singletonBits_getD r.isLt]
          simp only [seen1B, List.getElem_map, List.getElem_range, hr, ↓reduceDIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨i, hi⟩
            cases hv : i.val with
            | zero =>
              have h0i : i.castSucc = 0 := Fin.ext hv
              rw [h0i, h2_0] at hi; exact Or.inl (congrArg Fin.val hi.symm)
            | succ j =>
              have hj : j < u_rest.length := by have := i.isLt; simp at this; omega
              have hji : i.castSucc = ⟨j + 1, by simp; omega⟩ := Fin.ext hv
              rw [hji] at hi
              exact Or.inr ⟨⟨j, hj⟩, hi⟩
          · rintro (hr_anc | ⟨j, hj⟩)
            · exact ⟨⟨0, by simp⟩, by simpa [h2_0] using (Fin.ext hr_anc).symm⟩
            · exact ⟨⟨j.val + 1, by simp [j.isLt]⟩, hj⟩
        · symm
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
            true_and]
          cases hv : iAccT.val with
          | zero =>
            have h0i : iAccT.castSucc = 0 := Fin.ext hv
            rw [h0i, h2_0] at hiAccT; exact Or.inl hiAccT
          | succ j =>
            have hj : j < u_rest.length := by have := iAccT.isLt; simp at this; omega
            have hji : iAccT.castSucc = ⟨j + 1, by simp; omega⟩ := Fin.ext hv
            rw [hji] at hiAccT
            exact Or.inr ⟨⟨j, hj⟩, hiAccT⟩
        · have hr : r.val < s₂ := r.isLt
          rw [getD_eq_getElem _ _ (by rw [hs2_len]; exact hr),
            getD_eq_getElem _ _ (by rw [hvs0_len]; exact hr)]
          simp only [seen2B, vs0B, List.getElem_map, List.getElem_range, List.getElem_finRange,
            hr, ↓reduceDIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, hi⟩
            cases hv : i.val with
            | zero =>
              have h0i : i = ⟨0, by simp⟩ := Fin.ext hv
              rw [h0i] at hi; exact Or.inl hi
            | succ j =>
              have hj : j < u_rest.length := by have := i.isLt; simp at this; omega
              have hji : i = ⟨j + 1, by simp [hj]⟩ := Fin.ext hv
              rw [hji] at hi
              exact Or.inr ⟨⟨j, hj⟩, hi⟩
          · rintro (h0 | ⟨j, hj⟩)
            · exact ⟨⟨0, by simp⟩, h0⟩
            · exact ⟨⟨j.val + 1, by simp [j.isLt]⟩, hj⟩

/-- Equivalence of `hasImageFailureBool` with `HasImageFailureLasso`. -/
theorem hasImageFailureBool_iff (inst : TypeCheckingInstance) :
    hasImageFailureBool inst = true ↔ HasImageFailureLasso inst := by
  rw [hasImageFailureBool_eq_true_iff]
  exact exists_h2WitnessCheck_iff inst

/-- Equivalence of `typeCheckingBool` with membership in `TypeCheckingProblem`. -/
theorem typeCheckingBool_iff (inst : TypeCheckingInstance) :
    typeCheckingBool inst = true ↔ inst ∈ TypeCheckingProblem := by
  rw [mem_typeCheckingProblem_iff, typeCheckingBool, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq,
    hasDomainFailureBool_iff, hasImageFailureBool_iff]

/-- Computable decidability of the ω-NSST type-checking problem. -/
instance decidableTypeChecking : DecidablePred (· ∈ TypeCheckingProblem) :=
  fun inst => decidable_of_iff (typeCheckingBool inst = true) (typeCheckingBool_iff inst)

/-! ### `PSPACE` Proof of Theorem 2 -/

/-- Half 2 (`HasImageFailureLasso`) belongs to `PSPACE encTypeCheckingInstance`. -/
theorem hasImageFailure_mem_PSPACE :
    { inst : TypeCheckingInstance | HasImageFailureLasso inst } ∈
      PSPACE encTypeCheckingInstance := by
  have hred : PolyTimeReducible encTypeCheckingInstance encRawTC
      { inst | HasImageFailureLasso inst }
      { raw | ∃ w : List Bool, w.length = h2WitnessWidth raw ∧ h2WitnessCheck raw w = true } :=
    ⟨toRawTC, ComputableInPolyTime.of_eq fun _ => rfl,
      fun inst => (exists_h2WitnessCheck_iff inst).symm⟩
  exact hred.mem_PSPACE hasImageFailure_raw_mem_PSPACE

/-- **Theorem 2 (`thm:typecheck`, `main.tex:920-975`)**:
The type-checking problem for nondeterministic streaming ω-string transducers (`FinNBT`) with
input and target languages given by deterministic Muller automata (`FinDMA`) is in `PSPACE`. -/
theorem typeChecking_mem_PSPACE :
    TypeCheckingProblem ∈ PSPACE encTypeCheckingInstance := by
  have hcompl := inter_mem_PSPACE
    (compl_mem_PSPACE hasDomainFailure_mem_PSPACE)
    (compl_mem_PSPACE hasImageFailure_mem_PSPACE)
  convert hcompl using 1
  ext inst
  exact mem_typeCheckingProblem_iff inst

end

end Papers.arxiv_1910_09072
