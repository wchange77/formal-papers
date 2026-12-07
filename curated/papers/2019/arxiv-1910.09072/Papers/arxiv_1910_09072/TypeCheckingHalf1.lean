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

public import Papers.arxiv_1910_09072.TypeCheckingEnc

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Half 1 of Type Checking in `PSPACE`: Domain Inclusion Failure

This module proves that detecting domain-inclusion failure (`HasDomainFailureLasso`, i.e.,
`M₁.lang ⊈ relDom T.rel`) belongs to `Cslib.Complexity.PSPACE encTypeCheckingInstance` by encoding
`Half1State` (product of `M₁` with the Kupferman–Vardi odd-ranking complement of `domainNBA T`)
into fixed-width thermometer bit strings and applying Savitch's reachability algorithm
(`Cslib.Reachability.exists_polyBounded_space_savitch`) under polynomially bounded existential
quantification (`Cslib.Complexity.setOf_exists_mem_PSPACE`).

## Main definitions
- `Papers.arxiv_1910_09072.h1StateWidth`, `h1HasStep`, `h1CycleEdge`, `h1WitnessCheck`,
  `hasDomainFailureBool`: fixed-width Savitch decision procedure for Half 1.

## Main results
- `Papers.arxiv_1910_09072.hasDomainFailureBool_iff`:
  `hasDomainFailureBool inst = true ↔ HasDomainFailureLasso inst`.
- `Papers.arxiv_1910_09072.hasDomainFailure_mem_PSPACE`:
  `{ inst | HasDomainFailureLasso inst } ∈ Cslib.Complexity.PSPACE encTypeCheckingInstance`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

public section

/-! ### Half 1 Bit-String Representation -/

/-- Bit width of a single `Half1State` (`q₁, S, O, f`). -/
@[expose] def h1StateWidth (raw : RawTCInstance) : ℕ :=
  let s₁ := raw.2.2.1.1
  let d := rawDomainNumStates raw.2.2.2.1
  s₁ + d + d + d * (2 * d + 1)

/-- Canonical bit-string encoding of a `Half1State inst`. -/
@[expose] def encH1State (inst : TypeCheckingInstance) (st : Half1State inst) : List Bool :=
  let s₁ := inst.M₁.numStates
  let d := domainNumStates inst.T
  encFin s₁ st.1 ++
    (List.finRange d).map st.2.1 ++
    (List.finRange d).map st.2.2.1 ++
    (List.finRange d).flatMap fun q => encFin (2 * d + 1) (st.2.2.2 q)

theorem encH1State_length (inst : TypeCheckingInstance) (st : Half1State inst) :
    (encH1State inst st).length = h1StateWidth (toRawTC inst) := by
  simp only [encH1State, h1StateWidth, toRawTC_M1, toRawTC_T, rawDMA_numStates,
    rawDomainNumStates_rawNBT, List.length_append, encFin_length, List.length_map,
    List.length_finRange, List.length_flatMap]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]

/-- Extract `q₁` from a Half 1 state bit string. -/
@[expose] def h1GetQ1 (raw : RawTCInstance) (b : List Bool) : ℕ :=
  readNat (bitSlice b 0 raw.2.2.1.1)

/-- Extract `S q` from a Half 1 state bit string. -/
@[expose] def h1GetS (raw : RawTCInstance) (b : List Bool) (q : ℕ) : Bool :=
  b.getD (raw.2.2.1.1 + q) false

/-- Extract `O q` from a Half 1 state bit string. -/
@[expose] def h1GetO (raw : RawTCInstance) (b : List Bool) (q : ℕ) : Bool :=
  b.getD (raw.2.2.1.1 + rawDomainNumStates raw.2.2.2.1 + q) false

/-- Extract rank `f q` from a Half 1 state bit string. -/
@[expose] def h1GetRank (raw : RawTCInstance) (b : List Bool) (q : ℕ) : ℕ :=
  let s₁ := raw.2.2.1.1
  let d := rawDomainNumStates raw.2.2.2.1
  readNat (bitSlice b (s₁ + 2 * d + q * (2 * d + 1)) (2 * d + 1))

/-- Canonical validity predicate for a Half 1 state bit string. -/
@[expose] def h1Valid (raw : RawTCInstance) (b : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let d := rawDomainNumStates raw.2.2.2.1
  isValidFin s₁ (bitSlice b 0 s₁) &&
    (List.range d).all fun q =>
      isValidFin (2 * d + 1) (bitSlice b (s₁ + 2 * d + q * (2 * d + 1)) (2 * d + 1))

/-- Raw `kvValidRank` check on a Half 1 state bit string. -/
@[expose] def h1KVValidRank (raw : RawTCInstance) (b : List Bool) : Bool :=
  let d := rawDomainNumStates raw.2.2.2.1
  (List.range d).all fun q =>
    !h1GetS raw b q || !rawDomainAccept raw.2.2.2.1 q || (h1GetRank raw b q % 2 == 0)

/-- Raw initial-state check for Half 1 (`q₁ = M₁.init` and `kvInit`). -/
@[expose] def h1IsInit (raw : RawTCInstance) (b : List Bool) : Bool :=
  let d := rawDomainNumStates raw.2.2.2.1
  (h1GetQ1 raw b == raw.2.2.1.2.1) &&
    ((List.range d).all fun q => h1GetS raw b q == rawDomainInit raw.2.2.2.1 q) &&
    ((List.range d).all fun q => !h1GetO raw b q) &&
    h1KVValidRank raw b

/-- Raw accepting-state check for Half 1 (`kvAccept`: `O = ∅`). -/
@[expose] def h1IsAccept (raw : RawTCInstance) (b : List Bool) : Bool :=
  (List.range (rawDomainNumStates raw.2.2.2.1)).all fun q => !h1GetO raw b q

/-- Raw Half 1 transition test `∃ c, half1Step inst u c v = true`, plus validity of endpoints. -/
@[expose] def h1HasStep (raw : RawTCInstance) (b b' : List Bool) : Bool :=
  let d := rawDomainNumStates raw.2.2.2.1
  let oEmpty := (List.range d).all fun q => !h1GetO raw b q
  h1Valid raw b && h1Valid raw b' &&
  (List.range raw.1).any fun c =>
    (h1GetQ1 raw b' == rawDMATrans raw.2.2.1 (h1GetQ1 raw b) c) &&
    ((List.range d).all fun q' =>
      h1GetS raw b' q' == (List.range d).any fun q =>
        h1GetS raw b q && rawDomainStep raw.2.2.2.1 q c q') &&
    h1KVValidRank raw b' &&
    ((List.range d).all fun q => !h1GetS raw b q ||
      (List.range d).all fun q' => !rawDomainStep raw.2.2.2.1 q c q' ||
        decide (h1GetRank raw b' q' ≤ h1GetRank raw b q)) &&
    ((List.range d).all fun q' =>
      h1GetO raw b' q' ==
        ((if oEmpty then
            (List.range d).any fun q => h1GetS raw b q && rawDomainStep raw.2.2.2.1 q c q'
          else (List.range d).any fun q => h1GetO raw b q && rawDomainStep raw.2.2.2.1 q c q') &&
         (h1GetRank raw b' q' % 2 == 0)))

/-- Edge test for the Half 1 cycle graph on `(state ++ seen₁)` of width `h1W + s₁`. -/
@[expose] def h1CycleEdge (raw : RawTCInstance) (u v : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let w := h1StateWidth raw
  let uSt := bitSlice u 0 w
  let vSt := bitSlice v 0 w
  let uSeen := bitSlice u w s₁
  let vSeen := bitSlice v w s₁
  let q₁ := h1GetQ1 raw uSt
  h1HasStep raw uSt vSt &&
    ((List.range s₁).all fun r => vSeen.getD r false == (uSeen.getD r false || (r == q₁)))

/-- Total existential witness width for Half 1: `(init, anchor, next, seen₁)`. -/
@[expose] def h1WitnessWidth (raw : RawTCInstance) : ℕ :=
  3 * h1StateWidth raw + raw.2.2.1.1

/-- Local (polynomial-time) acceptance check on a Half 1 witness `w`. -/
@[expose] def h1WitnessLocal (raw : RawTCInstance) (w : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let h1W := h1StateWidth raw
  let initB := bitSlice w 0 h1W
  let ancB := bitSlice w h1W h1W
  let nextB := bitSlice w (2 * h1W) h1W
  let seenB := bitSlice w (3 * h1W) s₁
  h1Valid raw initB && h1IsInit raw initB &&
    h1Valid raw ancB && h1IsAccept raw ancB &&
    h1Valid raw nextB && h1HasStep raw ancB nextB &&
    rawMatchesAccSet raw.2.2.1 seenB

/-- Full Half 1 witness check using Savitch for stem and cycle reachability. -/
@[expose] def h1WitnessCheck (raw : RawTCInstance) (w : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let h1W := h1StateWidth raw
  let initB := bitSlice w 0 h1W
  let ancB := bitSlice w h1W h1W
  let nextB := bitSlice w (2 * h1W) h1W
  let seenB := bitSlice w (3 * h1W) s₁
  let cycW := h1W + s₁
  let cycSrc := nextB ++ singletonBits s₁ (h1GetQ1 raw ancB)
  let cycDst := ancB ++ seenB
  h1WitnessLocal raw w &&
    savitch (h1HasStep raw) h1W h1W initB ancB &&
    savitch (h1CycleEdge raw) cycW cycW cycSrc cycDst

/-- Computable Savitch-based decision procedure for Half 1 (`HasDomainFailureLasso`). -/
@[expose] def hasDomainFailureBool (inst : TypeCheckingInstance) : Bool :=
  let raw := toRawTC inst
  (Cslib.BitString.enumList (h1WitnessWidth raw)).any (h1WitnessCheck raw)

/-! ### Bit-Slice Field Extraction Lemmas for `encH1State` -/

private theorem h1GetQ1_enc (inst : TypeCheckingInstance) (st : Half1State inst) :
    h1GetQ1 (toRawTC inst) (encH1State inst st) = st.1.val := by
  simp only [h1GetQ1, encH1State, toRawTC_M1, rawDMA_numStates]
  rw [List.append_assoc, List.append_assoc,
    bitSlice_append_left (by simp [encFin_length])]
  rw [show bitSlice (encFin inst.M₁.numStates st.1) 0 inst.M₁.numStates =
    encFin inst.M₁.numStates st.1 by
    simpa [encFin_length] using bitSlice_self (a := encFin inst.M₁.numStates st.1)]
  exact readNat_encFin _ _

private theorem h1GetS_enc (inst : TypeCheckingInstance) (st : Half1State inst)
    (q : Fin (domainNumStates inst.T)) :
    h1GetS (toRawTC inst) (encH1State inst st) q.val = st.2.1 q := by
  have hlen := encH1State_length inst st
  simp only [h1StateWidth, toRawTC_M1, toRawTC_T, rawDMA_numStates,
    rawDomainNumStates_rawNBT] at hlen
  have hqlt : q.val < domainNumStates inst.T := q.isLt
  have htot : inst.M₁.numStates + q.val < (encH1State inst st).length := by
    rw [hlen]; omega
  simp only [h1GetS, toRawTC_M1, rawDMA_numStates]
  rw [getD_eq_getElem _ _ htot]
  simp only [encH1State]
  have hlt1 : inst.M₁.numStates + q.val <
      (encFin inst.M₁.numStates st.1 ++
        (List.finRange (domainNumStates inst.T)).map st.2.1).length := by
    simp [encFin_length, hqlt]
  have hlt2 : inst.M₁.numStates + q.val <
      (encFin inst.M₁.numStates st.1 ++ (List.finRange (domainNumStates inst.T)).map st.2.1 ++
        (List.finRange (domainNumStates inst.T)).map st.2.2.1).length := by
    simp [encFin_length]; omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
    List.getElem_append_right (by simp [encFin_length])]
  simp [encFin_length]

private theorem h1GetO_enc (inst : TypeCheckingInstance) (st : Half1State inst)
    (q : Fin (domainNumStates inst.T)) :
    h1GetO (toRawTC inst) (encH1State inst st) q.val = st.2.2.1 q := by
  have hlen := encH1State_length inst st
  simp only [h1StateWidth, toRawTC_M1, toRawTC_T, rawDMA_numStates,
    rawDomainNumStates_rawNBT] at hlen
  have hqlt : q.val < domainNumStates inst.T := q.isLt
  have htot : inst.M₁.numStates + domainNumStates inst.T + q.val < (encH1State inst st).length := by
    rw [hlen]; omega
  simp only [h1GetO, toRawTC_M1, toRawTC_T, rawDMA_numStates, rawDomainNumStates_rawNBT]
  rw [getD_eq_getElem _ _ htot]
  simp only [encH1State]
  have hpre : (encFin inst.M₁.numStates st.1 ++
      (List.finRange (domainNumStates inst.T)).map st.2.1).length =
      inst.M₁.numStates + domainNumStates inst.T := by simp [encFin_length]
  have hlt2 : inst.M₁.numStates + domainNumStates inst.T + q.val <
      (encFin inst.M₁.numStates st.1 ++ (List.finRange (domainNumStates inst.T)).map st.2.1 ++
        (List.finRange (domainNumStates inst.T)).map st.2.2.1).length := by
    rw [List.length_append, hpre, List.length_map, List.length_finRange]; omega
  rw [List.getElem_append_left hlt2, List.getElem_append_right (by omega)]
  simp [hpre]

private theorem h1GetRank_enc (inst : TypeCheckingInstance) (st : Half1State inst)
    (q : Fin (domainNumStates inst.T)) :
    h1GetRank (toRawTC inst) (encH1State inst st) q.val = (st.2.2.2 q).val := by
  simp only [h1GetRank, encH1State, toRawTC_M1, toRawTC_T, rawDMA_numStates,
    rawDomainNumStates_rawNBT]
  have hpre : (encFin inst.M₁.numStates st.1 ++
      (List.finRange (domainNumStates inst.T)).map st.2.1 ++
      (List.finRange (domainNumStates inst.T)).map st.2.2.1).length =
      inst.M₁.numStates + 2 * domainNumStates inst.T := by
    simp [encFin_length]; omega
  rw [bitSlice_append_right (by omega), hpre, Nat.add_sub_cancel_left,
    flatMap_encFin_slice, readNat_encFin]

private theorem encH1State_injective (inst : TypeCheckingInstance) :
    Function.Injective (encH1State inst) := by
  intro s₁ s₂ h
  have h1 : s₁.1 = s₂.1 := Fin.ext (by rw [← h1GetQ1_enc inst s₁, h, h1GetQ1_enc inst s₂])
  have hS : s₁.2.1 = s₂.2.1 := funext fun q => by
    rw [← h1GetS_enc inst s₁ q, h, h1GetS_enc inst s₂ q]
  have hO : s₁.2.2.1 = s₂.2.2.1 := funext fun q => by
    rw [← h1GetO_enc inst s₁ q, h, h1GetO_enc inst s₂ q]
  have hf : s₁.2.2.2 = s₂.2.2.2 := funext fun q => Fin.ext (by
    rw [← h1GetRank_enc inst s₁ q, h, h1GetRank_enc inst s₂ q])
  exact Prod.ext h1 (Prod.ext hS (Prod.ext hO hf))

private theorem h1Valid_iff (inst : TypeCheckingInstance) {b : List Bool}
    (hlen : b.length = h1StateWidth (toRawTC inst)) :
    h1Valid (toRawTC inst) b = true ↔ ∃ st : Half1State inst, b = encH1State inst st := by
  set s₁ := inst.M₁.numStates
  set d := domainNumStates inst.T
  have hd_eq : inst.T.numStates * (inst.T.numVars + 1) * 3 = d := rfl
  have hrawW : h1StateWidth (toRawTC inst) = s₁ + d + d + d * (2 * d + 1) := rfl
  constructor
  · intro hv
    simp only [h1Valid, toRawTC_M1, toRawTC_T, rawDMA_numStates, rawDomainNumStates_rawNBT,
      Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
    rcases hv with ⟨hq1v, hrkv⟩
    have hq1_len : (bitSlice b 0 s₁).length = s₁ :=
      bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
    obtain ⟨q₁, hq₁⟩ := (isValidFin_iff hq1_len).mp hq1v
    have hrank_ex : ∀ q : Fin d, ∃ r : Fin (2 * d + 1),
        bitSlice b (s₁ + 2 * d + q.val * (2 * d + 1)) (2 * d + 1) = encFin (2 * d + 1) r := by
      intro q
      have hlen_q : (bitSlice b (s₁ + 2 * d + q.val * (2 * d + 1)) (2 * d + 1)).length =
          2 * d + 1 := by
        have hmul : (q.val + 1) * (2 * d + 1) ≤ d * (2 * d + 1) :=
          Nat.mul_le_mul_right _ q.isLt
        have hexp : (q.val + 1) * (2 * d + 1) = q.val * (2 * d + 1) + (2 * d + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        exact bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
      exact (isValidFin_iff hlen_q).mp (hrkv q.val q.isLt)
    choose f hf using hrank_ex
    let st : Half1State inst := (q₁, fun q => b.getD (s₁ + q.val) false,
      fun q => b.getD (s₁ + d + q.val) false, f)
    refine ⟨st, ?_⟩
    apply List.ext_getElem
    · rw [hlen, encH1State_length]
    · intro i hi1 hi2
      by_cases h1 : i < s₁
      · have hbi : b[i]'hi1 = (bitSlice b 0 s₁).getD i false := by
          rw [bitSlice_getD h1, Nat.zero_add, getD_eq_getElem _ _ hi1]
        rw [hbi, hq₁, getD_eq_getElem _ _ (by rw [encFin_length]; exact h1)]
        simp only [encH1State, st, List.append_assoc]
        rw [List.getElem_append_left (by rw [encFin_length]; exact h1)]
      · by_cases h2 : i < s₁ + d
        · let q : Fin d := ⟨i - s₁, by omega⟩
          have hst_i : (encH1State inst st)[i]'hi2 = st.2.1 q := by
            have := h1GetS_enc inst st q
            simp only [h1GetS, toRawTC_M1, rawDMA_numStates] at this
            rw [getD_eq_getElem _ _ (by rw [encH1State_length]; omega)] at this
            have heqi : inst.M₁.numStates + q.val = i := by simp only [q, s₁]; omega
            simpa [heqi] using this
          rw [hst_i]
          simp only [st, q, show s₁ + (i - s₁) = i by omega, getD_eq_getElem _ _ hi1]
        · by_cases h3 : i < s₁ + 2 * d
          · let q : Fin d := ⟨i - (s₁ + d), by omega⟩
            have hst_i : (encH1State inst st)[i]'hi2 = st.2.2.1 q := by
              have := h1GetO_enc inst st q
              simp only [h1GetO, toRawTC_M1, toRawTC_T, rawDMA_numStates,
                rawDomainNumStates_rawNBT] at this
              rw [getD_eq_getElem _ _ (by rw [encH1State_length]; omega)] at this
              have heqi : inst.M₁.numStates + domainNumStates inst.T + q.val = i := by
                simp only [q, s₁, d]; omega
              simpa [heqi] using this
            rw [hst_i]
            simp only [st, q, show s₁ + d + (i - (s₁ + d)) = i by omega, getD_eq_getElem _ _ hi1]
          · let off := i - (s₁ + 2 * d)
            have hpos : 0 < 2 * d + 1 := by omega
            have hqlt : off / (2 * d + 1) < d := by
              rw [Nat.div_lt_iff_lt_mul hpos]; omega
            let q : Fin d := ⟨off / (2 * d + 1), hqlt⟩
            let j := off % (2 * d + 1)
            have hjlt : j < 2 * d + 1 := Nat.mod_lt _ hpos
            have hi_eq : s₁ + 2 * d + q.val * (2 * d + 1) + j = i := by
              have hdm := Nat.div_add_mod off (2 * d + 1)
              have hcomm : q.val * (2 * d + 1) = (2 * d + 1) * (off / (2 * d + 1)) := by
                simp only [q]; exact Nat.mul_comm _ _
              omega
            have hmul : (q.val + 1) * (2 * d + 1) ≤ d * (2 * d + 1) :=
              Nat.mul_le_mul_right _ q.isLt
            have hexp : (q.val + 1) * (2 * d + 1) = q.val * (2 * d + 1) + (2 * d + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hbi : b[i]'hi1 =
                (bitSlice b (s₁ + 2 * d + q.val * (2 * d + 1)) (2 * d + 1)).getD j false := by
              rw [bitSlice_getD hjlt, hi_eq, getD_eq_getElem _ _ hi1]
            have hpre_len : (encFin s₁ st.1 ++ (List.finRange d).map st.2.1 ++
                (List.finRange d).map st.2.2.1).length = s₁ + 2 * d := by
              simp [encFin_length]; omega
            have hflat_len : ((List.finRange d).flatMap fun r => encFin (2 * d + 1) (f r)).length =
                d * (2 * d + 1) := by
              simp only [List.length_flatMap, encFin_length, List.map_const', List.sum_replicate,
                smul_eq_mul, List.length_finRange]
            have hst_i : (encH1State inst st)[i]'hi2 = (encFin (2 * d + 1) (f q)).getD j false := by
              have hslice := flatMap_encFin_slice f q
              have hidx : (encH1State inst st)[i]'hi2 =
                  ((List.finRange d).flatMap fun r => encFin (2 * d + 1) (f r))[
                    q.val * (2 * d + 1) + j]'(by rw [hflat_len]; omega) := by
                simp only [encH1State, st]
                rw [List.getElem_append_right (by rw [hpre_len]; omega)]
                congr 1; rw [hpre_len]; omega
              rw [hidx, ← hslice, bitSlice_getD hjlt,
                getD_eq_getElem _ _ (by rw [hflat_len]; omega)]
            rw [hbi, hf q, hst_i]
  · rintro ⟨st, rfl⟩
    simp only [h1Valid, toRawTC_M1, toRawTC_T, rawDMA_numStates, rawDomainNumStates_rawNBT,
      Bool.and_eq_true, List.all_eq_true, List.mem_range]
    constructor
    · simp only [encH1State, List.append_assoc]
      rw [bitSlice_append_left (by simp [encFin_length]),
        show bitSlice (encFin s₁ st.1) 0 s₁ = encFin s₁ st.1 by
          simpa [encFin_length] using bitSlice_self (a := encFin s₁ st.1)]
      exact isValidFin_encFin s₁ st.1
    · intro q hq
      have hpre_len : (encFin s₁ st.1 ++ (List.finRange d).map st.2.1 ++
          (List.finRange d).map st.2.2.1).length = s₁ + 2 * d := by
        simp [encFin_length]; omega
      simp only [encH1State]
      rw [bitSlice_append_right (by rw [hpre_len]; omega), hpre_len,
        show s₁ + 2 * d + q * (2 * d + 1) - (s₁ + 2 * d) = q * (2 * d + 1) by omega,
        flatMap_encFin_slice st.2.2.2 ⟨q, hq⟩]
      exact isValidFin_encFin _ _

private theorem h1KVValidRank_enc (inst : TypeCheckingInstance) (st : Half1State inst) :
    h1KVValidRank (toRawTC inst) (encH1State inst st) =
      kvValidRank (domainNBA inst.T) st.2.1 st.2.2.2 := by
  refine Eq.trans ?_ (kvValidRank_eq_all (domainNBA inst.T) st.2.1 st.2.2.2).symm
  simp only [h1KVValidRank]
  change ((List.range (domainNumStates inst.T)).all fun q => _) = _
  rw [← map_finRange_val, List.all_map]
  congr 1; funext q
  simp only [Function.comp_def, h1GetS_enc, h1GetRank_enc]
  have ha := rawDomainAccept_rawNBT inst.T q
  change rawDomainAccept (toRawTC inst).2.2.2.1 q.val = (domainNBA inst.T).accept q at ha
  rw [ha]
  exact congrArg (fun b => !st.2.1 q || !(domainNBA inst.T).accept q || b)
    (Bool.eq_iff_iff.mpr (by simp))

private theorem h1IsInit_enc (inst : TypeCheckingInstance) (st : Half1State inst) :
    h1IsInit (toRawTC inst) (encH1State inst st) =
      (decide (st.1 = inst.M₁.init) && kvInit (domainNBA inst.T) st.2) := by
  refine Eq.trans ?_
    (congrArg (decide (st.1 = inst.M₁.init) && ·) (kvInit_eq_and (domainNBA inst.T) st.2).symm)
  simp only [h1IsInit, h1GetQ1_enc, h1KVValidRank_enc]
  have h1 : (st.1.val == (toRawTC inst).2.2.1.2.1) = decide (st.1 = inst.M₁.init) :=
    Bool.eq_iff_iff.mpr (by simp [toRawTC_M1, rawDMA_init, Fin.ext_iff])
  have h2 : ((List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q =>
      h1GetS (toRawTC inst) (encH1State inst st) q ==
        rawDomainInit (toRawTC inst).2.2.2.1 q) =
      ((List.finRange (domainNBA inst.T).numStates).all fun q =>
        st.2.1 q == (domainNBA inst.T).init q) := by
    change ((List.range (domainNumStates inst.T)).all fun q => _) = _
    rw [← map_finRange_val, List.all_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetS_enc]
    have hi := rawDomainInit_rawNBT inst.T q
    change rawDomainInit (toRawTC inst).2.2.2.1 q.val = (domainNBA inst.T).init q at hi
    rw [hi]
  have h3 : ((List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q =>
      !h1GetO (toRawTC inst) (encH1State inst st) q) =
      ((List.finRange (domainNBA inst.T).numStates).all fun q => !st.2.2.1 q) := by
    change ((List.range (domainNumStates inst.T)).all fun q => _) = _
    rw [← map_finRange_val, List.all_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetO_enc]
  rw [h1, h2, h3]
  simp only [Bool.and_assoc]

private theorem h1IsAccept_enc (inst : TypeCheckingInstance) (st : Half1State inst) :
    h1IsAccept (toRawTC inst) (encH1State inst st) = kvAccept (domainNBA inst.T) st.2 := by
  refine Eq.trans ?_ (kvAccept_eq_all (domainNBA inst.T) st.2).symm
  simp only [h1IsAccept]
  change ((List.range (domainNumStates inst.T)).all fun q => _) = _
  rw [← map_finRange_val, List.all_map]
  congr 1; funext q
  simp only [Function.comp_def, h1GetO_enc]

private theorem h1HasStep_enc (inst : TypeCheckingInstance) (u v : Half1State inst) :
    h1HasStep (toRawTC inst) (encH1State inst u) (encH1State inst v) =
      (List.finRange inst.inAlpha).any fun c => half1Step inst u c v := by
  have hvu : h1Valid (toRawTC inst) (encH1State inst u) = true :=
    (h1Valid_iff inst (encH1State_length inst u)).mpr ⟨u, rfl⟩
  have hvv : h1Valid (toRawTC inst) (encH1State inst v) = true :=
    (h1Valid_iff inst (encH1State_length inst v)).mpr ⟨v, rfl⟩
  simp only [h1HasStep, hvu, hvv, Bool.true_and]
  change ((List.range inst.inAlpha).any fun c => _) = _
  rw [← map_finRange_val, List.any_map]
  congr 1; funext c
  simp only [Function.comp_def, half1Step_eq_and, h1GetQ1_enc, h1KVValidRank_enc]
  refine Eq.trans ?_ (congrArg (decide (v.1 = inst.M₁.trans u.1 c) && ·)
    (kvStep_eq_and (domainNBA inst.T) u.2 c v.2).symm)
  have hd_eq : rawDomainNumStates (toRawTC inst).2.2.2.1 = domainNumStates inst.T := rfl
  have htr_m1 : rawDMATrans (toRawTC inst).2.2.1 u.1.val c.val = (inst.M₁.trans u.1 c).val :=
    rawDMATrans_rawDMA inst.M₁ u.1 c
  have hq1 : (v.1.val == rawDMATrans (toRawTC inst).2.2.1 u.1.val c.val) =
      decide (v.1 = inst.M₁.trans u.1 c) := by
    rw [htr_m1]; exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  have hsuccS : ∀ q' : Fin (domainNumStates inst.T),
      ((List.range (domainNumStates inst.T)).any fun q =>
        h1GetS (toRawTC inst) (encH1State inst u) q &&
          rawDomainStep (toRawTC inst).2.2.2.1 q c.val q'.val) =
      kvSuccSet (domainNBA inst.T) u.2.1 c q' := fun q' => by
    refine Eq.trans ?_ (kvSuccSet_apply (domainNBA inst.T) u.2.1 c q').symm
    rw [← map_finRange_val, List.any_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetS_enc]
    have hs := rawDomainStep_rawNBT inst.T q c q'
    change rawDomainStep (toRawTC inst).2.2.2.1 q.val c.val q'.val =
      (domainNBA inst.T).trans q c q' at hs
    rw [hs]
  have hsuccO : ∀ q' : Fin (domainNumStates inst.T),
      ((List.range (domainNumStates inst.T)).any fun q =>
        h1GetO (toRawTC inst) (encH1State inst u) q &&
          rawDomainStep (toRawTC inst).2.2.2.1 q c.val q'.val) =
      kvSuccSet (domainNBA inst.T) u.2.2.1 c q' := fun q' => by
    refine Eq.trans ?_ (kvSuccSet_apply (domainNBA inst.T) u.2.2.1 c q').symm
    rw [← map_finRange_val, List.any_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetO_enc]
    have hs := rawDomainStep_rawNBT inst.T q c q'
    change rawDomainStep (toRawTC inst).2.2.2.1 q.val c.val q'.val =
      (domainNBA inst.T).trans q c q' at hs
    rw [hs]
  have hS : ((List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q' =>
      h1GetS (toRawTC inst) (encH1State inst v) q' ==
        (List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).any fun q =>
          h1GetS (toRawTC inst) (encH1State inst u) q &&
            rawDomainStep (toRawTC inst).2.2.2.1 q c.val q') =
      ((List.finRange (domainNBA inst.T).numStates).all fun q' =>
        v.2.1 q' == kvSuccSet (domainNBA inst.T) u.2.1 c q') := by
    rw [hd_eq, ← map_finRange_val, List.all_map]
    congr 1; funext q'
    simp only [Function.comp_def, h1GetS_enc]
    rw [map_finRange_val, hsuccS q']
  have hSR : ((List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q =>
      !h1GetS (toRawTC inst) (encH1State inst u) q ||
        (List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q' =>
          !rawDomainStep (toRawTC inst).2.2.2.1 q c.val q' ||
            decide (h1GetRank (toRawTC inst) (encH1State inst v) q' ≤
              h1GetRank (toRawTC inst) (encH1State inst u) q)) =
      kvStepRank (domainNBA inst.T) u.2.1 c u.2.2.2 v.2.2.2 := by
    refine Eq.trans ?_ (kvStepRank_eq_all (domainNBA inst.T) u.2.1 c u.2.2.2 v.2.2.2).symm
    rw [hd_eq, ← map_finRange_val, List.all_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetS_enc]
    congr 1
    rw [List.all_map]
    congr 1; funext q'
    simp only [Function.comp_def, h1GetRank_enc]
    have hs := rawDomainStep_rawNBT inst.T q c q'
    change rawDomainStep (toRawTC inst).2.2.2.1 q.val c.val q'.val =
      (domainNBA inst.T).trans q c q' at hs
    rw [hs]
  have hOemp : ((List.range (domainNumStates inst.T)).all fun q =>
      !h1GetO (toRawTC inst) (encH1State inst u) q) =
      ((List.finRange (domainNBA inst.T).numStates).all fun q => !u.2.2.1 q) := by
    rw [← map_finRange_val, List.all_map]
    congr 1; funext q
    simp only [Function.comp_def, h1GetO_enc]
  have hNO : ((List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q' =>
      h1GetO (toRawTC inst) (encH1State inst v) q' ==
        ((if (List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).all fun q =>
            !h1GetO (toRawTC inst) (encH1State inst u) q
          then (List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).any fun q =>
            h1GetS (toRawTC inst) (encH1State inst u) q &&
              rawDomainStep (toRawTC inst).2.2.2.1 q c.val q'
          else (List.range (rawDomainNumStates (toRawTC inst).2.2.2.1)).any fun q =>
            h1GetO (toRawTC inst) (encH1State inst u) q &&
              rawDomainStep (toRawTC inst).2.2.2.1 q c.val q') &&
          (h1GetRank (toRawTC inst) (encH1State inst v) q' % 2 == 0))) =
      ((List.finRange (domainNBA inst.T).numStates).all fun q' =>
        v.2.2.1 q' == kvNextO (domainNBA inst.T) u.2.1 u.2.2.1 c v.2.2.2 q') := by
    rw [hd_eq, ← map_finRange_val, List.all_map]
    congr 1; funext q'
    refine Eq.trans ?_
      (congrArg (v.2.2.1 q' == ·)
        (kvNextO_apply (domainNBA inst.T) u.2.1 u.2.2.1 c v.2.2.2 q').symm)
    simp only [Function.comp_def, h1GetO_enc, h1GetRank_enc]
    rw [map_finRange_val, hOemp, hsuccS q', hsuccO q']
    have hev : ((v.2.2.2 q').val % 2 == 0) = decide ((v.2.2.2 q').val % 2 = 0) :=
      Bool.eq_iff_iff.mpr (by simp)
    rw [hev]
  rw [hq1, hS, hSR, hNO]
  simp only [Bool.and_assoc]

/-! ### Exact Equivalence Between `h1WitnessCheck` and `HasDomainFailureLasso` -/

private theorem h1_stem_iff (inst : TypeCheckingInstance) (s₀ anchor : Half1State inst) :
    savitch (h1HasStep (toRawTC inst)) (h1StateWidth (toRawTC inst)) (h1StateWidth (toRawTC inst))
        (encH1State inst s₀) (encH1State inst anchor) = true ↔
      ∃ (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half1State inst),
        ρ₁ 0 = s₀ ∧ ρ₁ (Fin.last u₁.length) = anchor ∧
        ∀ i : Fin u₁.length, half1Step inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) = true := by
  rw [savitch_iff_reflTransGen (encH1State_length inst s₀) (encH1State_length inst anchor)]
  constructor
  · intro hreach
    have hgen : ∀ b, Relation.ReflTransGen
        (fun a b => a.length = h1StateWidth (toRawTC inst) ∧
          b.length = h1StateWidth (toRawTC inst) ∧ h1HasStep (toRawTC inst) a b = true)
        (encH1State inst s₀) b →
        ∀ st : Half1State inst, b = encH1State inst st →
          ∃ (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half1State inst),
            ρ₁ 0 = s₀ ∧ ρ₁ (Fin.last u₁.length) = st ∧
            ∀ i : Fin u₁.length, half1Step inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) = true := by
      intro b hb
      induction hb with
      | refl =>
        intro st hst
        have heq : s₀ = st := encH1State_injective inst hst
        subst heq
        exact ⟨[], fun _ => s₀, rfl, rfl, fun i => Fin.elim0 i⟩
      | @tail mid b' _ hstep ih =>
        intro st hst
        subst hst
        have hmid_val : h1Valid (toRawTC inst) mid = true := by
          have := hstep.2.2
          simp only [h1HasStep, Bool.and_eq_true] at this
          exact this.1.1
        obtain ⟨midSt, rfl⟩ := (h1Valid_iff inst hstep.1).mp hmid_val
        obtain ⟨u₁, ρ₁, h0, hlast, hst1⟩ := ih midSt rfl
        have hstep' := hstep.2.2
        rw [h1HasStep_enc, List.any_eq_true] at hstep'
        obtain ⟨c, _, hc⟩ := hstep'
        refine ⟨u₁ ++ [c], fun i =>
          if h : i.val ≤ u₁.length then ρ₁ ⟨i.val, by omega⟩ else st,
          by simp [h0], by simp, fun i => ?_⟩
        by_cases hi : i.val < u₁.length
        · have h1 : i.val ≤ u₁.length := by omega
          have h2 : i.val + 1 ≤ u₁.length := by omega
          simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
          change half1Step inst (ρ₁ ⟨i.val, by omega⟩) (u₁ ++ [c])[i.val]
            (ρ₁ ⟨i.val + 1, by omega⟩) = true
          rw [List.getElem_append_left hi]
          exact hst1 ⟨i.val, hi⟩
        · have hieq : i.val = u₁.length := by have := i.isLt; simp at this; omega
          simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
            Nat.not_succ_le_self]
          change half1Step inst (ρ₁ ⟨u₁.length, _⟩) (u₁ ++ [c])[i.val] st = true
          have hget_c : (u₁ ++ [c])[i.val]'(by have := i.isLt; exact this) = c := by
            rw [List.getElem_append_right (by omega)]; simp [hieq]
          rw [hget_c]
          have hlast' : (⟨u₁.length, Nat.lt_succ_self _⟩ : Fin (u₁.length + 1)) =
              Fin.last u₁.length := rfl
          rw [hlast', hlast]; exact hc
    exact hgen _ hreach anchor rfl
  · rintro ⟨u₁, ρ₁, h0, hlast, hst⟩
    suffices ∀ (k : ℕ) (hk : k ≤ u₁.length),
        Relation.ReflTransGen
          (fun a b => a.length = h1StateWidth (toRawTC inst) ∧
            b.length = h1StateWidth (toRawTC inst) ∧ h1HasStep (toRawTC inst) a b = true)
          (encH1State inst s₀) (encH1State inst (ρ₁ ⟨k, by omega⟩)) by
      have h := this u₁.length le_rfl
      have hcast : (⟨u₁.length, Nat.lt_succ_self _⟩ : Fin (u₁.length + 1)) =
          Fin.last u₁.length := rfl
      rwa [hcast, hlast] at h
    intro k hk
    induction k with
    | zero =>
      have : (⟨0, Nat.zero_lt_succ _⟩ : Fin (u₁.length + 1)) = 0 := rfl
      rw [this, h0]
    | succ k ih =>
      refine Relation.ReflTransGen.tail (ih (by omega))
        ⟨encH1State_length inst _, encH1State_length inst _, ?_⟩
      rw [h1HasStep_enc, List.any_eq_true]
      exact ⟨u₁[k]'(by omega), List.mem_finRange _, hst ⟨k, by omega⟩⟩

private theorem h1_cycle_iff (inst : TypeCheckingInstance) (next anchor : Half1State inst)
    (seen₀ seen : List Bool) (hseen₀ : seen₀.length = inst.M₁.numStates)
    (hseen : seen.length = inst.M₁.numStates) :
    savitch (h1CycleEdge (toRawTC inst))
        (h1StateWidth (toRawTC inst) + inst.M₁.numStates)
        (h1StateWidth (toRawTC inst) + inst.M₁.numStates)
        (encH1State inst next ++ seen₀) (encH1State inst anchor ++ seen) = true ↔
      ∃ (u : List (Fin inst.inAlpha)) (ρ : Fin (u.length + 1) → Half1State inst),
        ρ 0 = next ∧ ρ (Fin.last u.length) = anchor ∧
        (∀ i : Fin u.length, half1Step inst (ρ i.castSucc) u[i] (ρ i.succ) = true) ∧
        ∀ r : Fin inst.M₁.numStates, seen.getD r.val false =
          (seen₀.getD r.val false ||
            (List.finRange u.length).any fun i => decide ((ρ i.castSucc).1 = r)) := by
  set raw := toRawTC inst
  set h1W := h1StateWidth raw
  set s₁ := inst.M₁.numStates
  rw [savitch_iff_reflTransGen (by simp [encH1State_length, hseen₀, h1W, raw, s₁])
    (by simp [encH1State_length, hseen, h1W, raw, s₁])]
  constructor
  · intro hreach
    have hgen : ∀ b, Relation.ReflTransGen
        (fun a b => a.length = h1W + s₁ ∧ b.length = h1W + s₁ ∧ h1CycleEdge raw a b = true)
        (encH1State inst next ++ seen₀) b →
        ∀ (st : Half1State inst) (sn : List Bool), sn.length = s₁ →
          b = encH1State inst st ++ sn →
          ∃ (u : List (Fin inst.inAlpha)) (ρ : Fin (u.length + 1) → Half1State inst),
            ρ 0 = next ∧ ρ (Fin.last u.length) = st ∧
            (∀ i : Fin u.length, half1Step inst (ρ i.castSucc) u[i] (ρ i.succ) = true) ∧
            ∀ r : Fin s₁, sn.getD r.val false =
              (seen₀.getD r.val false ||
                (List.finRange u.length).any fun i => decide ((ρ i.castSucc).1 = r)) := by
      intro b hb
      induction hb with
      | refl =>
        intro st sn hsn heq
        have hst_eq : encH1State inst next = encH1State inst st := by
          have := congrArg (List.take h1W) heq
          simpa [List.take_append_of_le_length, encH1State_length, h1W, raw] using this
        have hsn_eq : seen₀ = sn := by
          have := congrArg (List.drop h1W) heq
          simpa [List.drop_append, encH1State_length, h1W, raw] using this
        have hne : next = st := encH1State_injective inst hst_eq
        subst hne hsn_eq
        exact ⟨[], fun _ => next, rfl, rfl, fun i => Fin.elim0 i, fun r => by simp⟩
      | @tail mid b' _ hstep ih =>
        intro st sn hsn hb'
        subst hb'
        have hedge := hstep.2.2
        simp only [h1CycleEdge, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hedge
        rcases hedge with ⟨hstepSt, hupd⟩
        have hmid_split : mid = bitSlice mid 0 h1W ++ bitSlice mid h1W s₁ :=
          bitSlice_append_split hstep.1
        have hmid_val : h1Valid raw (bitSlice mid 0 h1W) = true := by
          simp only [h1HasStep, Bool.and_eq_true] at hstepSt
          exact hstepSt.1.1
        have hmid_len : (bitSlice mid 0 h1W).length = h1W :=
          bitSlice_length_of_le (by rw [hstep.1]; omega)
        have hmid_sn_len : (bitSlice mid h1W s₁).length = s₁ :=
          bitSlice_length_of_le (by rw [hstep.1])
        obtain ⟨midSt, hmidSt⟩ := (h1Valid_iff inst hmid_len).mp hmid_val
        have hmid_eq : mid = encH1State inst midSt ++ bitSlice mid h1W s₁ := by
          conv_lhs => rw [hmid_split, hmidSt]
        obtain ⟨u, ρ, h0, hlast, hst_u, hsn_u⟩ :=
          ih midSt (bitSlice mid h1W s₁) hmid_sn_len hmid_eq
        have hbst : bitSlice (encH1State inst st ++ sn) 0 h1W = encH1State inst st := by
          rw [bitSlice_append_left (by simp [encH1State_length, h1W, raw])]
          simpa [encH1State_length, h1W, raw] using bitSlice_self (a := encH1State inst st)
        have hbsn : bitSlice (encH1State inst st ++ sn) h1W s₁ = sn := by
          rw [bitSlice_append_right (by simp [encH1State_length, h1W, raw]),
            encH1State_length, Nat.sub_self]
          simpa [hsn] using bitSlice_self (a := sn)
        rw [hmidSt, hbst] at hstepSt
        rw [h1HasStep_enc, List.any_eq_true] at hstepSt
        obtain ⟨c, _, hc⟩ := hstepSt
        refine ⟨u ++ [c], fun i =>
          if h : i.val ≤ u.length then ρ ⟨i.val, by omega⟩ else st,
          by simp [h0], by simp, fun i => ?_, fun r => ?_⟩
        · by_cases hi : i.val < u.length
          · have h1 : i.val ≤ u.length := by omega
            have h2 : i.val + 1 ≤ u.length := by omega
            simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
            change half1Step inst (ρ ⟨i.val, by omega⟩) (u ++ [c])[i.val]
              (ρ ⟨i.val + 1, by omega⟩) = true
            rw [List.getElem_append_left hi]
            exact hst_u ⟨i.val, hi⟩
          · have hieq : i.val = u.length := by have := i.isLt; simp at this; omega
            simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
              Nat.not_succ_le_self]
            change half1Step inst (ρ ⟨u.length, _⟩) (u ++ [c])[i.val] st = true
            have hget_c : (u ++ [c])[i.val]'(by have := i.isLt; exact this) = c := by
              rw [List.getElem_append_right (by omega)]; simp [hieq]
            rw [hget_c]
            have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                Fin.last u.length := rfl
            rw [hlast', hlast]; exact hc
        · have hr_upd := hupd r.val r.isLt
          have hs1 : raw.2.2.1.1 = s₁ := rfl
          simp only [hs1] at hr_upd
          rw [hbsn, hmidSt, h1GetQ1_enc] at hr_upd
          rw [beq_iff_eq] at hr_upd
          rw [hr_upd, hsn_u r, Bool.or_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro (⟨i, hi⟩ | hrmid)
            · refine ⟨⟨i.val, by simp⟩, ?_⟩
              have hle : i.val ≤ u.length := Nat.le_of_lt i.isLt
              simp only [Fin.val_castSucc, hle, ↓reduceDIte]
              exact hi
            · refine ⟨⟨u.length, by simp⟩, ?_⟩
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              simpa [hlast', hlast] using (Fin.ext hrmid).symm
          · rintro ⟨i, hi⟩
            by_cases hlt : i.val < u.length
            · left
              have hle : i.val ≤ u.length := Nat.le_of_lt hlt
              simp only [Fin.val_castSucc, hle, ↓reduceDIte] at hi
              exact ⟨⟨i.val, hlt⟩, hi⟩
            · right
              have hieq : i.val = u.length := by have := i.isLt; simp at this; omega
              simp only [Fin.val_castSucc, hieq, le_refl, ↓reduceDIte] at hi
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              rw [hlast', hlast] at hi
              exact congrArg Fin.val hi.symm
    exact hgen _ hreach anchor seen hseen rfl
  · rintro ⟨u, ρ, h0, hlast, hst, hseen_eq⟩
    let snAt (k : ℕ) (hk : k ≤ u.length) : List Bool :=
      (List.range s₁).map fun r =>
        seen₀.getD r false ||
          (List.range k).any fun i =>
            if hi : i < u.length then (ρ ⟨i, by omega⟩).1.val == r else false
    have hsnAt_len : ∀ k hk, (snAt k hk).length = s₁ := fun k hk => by simp [snAt]
    suffices ∀ (k : ℕ) (hk : k ≤ u.length),
        Relation.ReflTransGen
          (fun a b => a.length = h1W + s₁ ∧ b.length = h1W + s₁ ∧ h1CycleEdge raw a b = true)
          (encH1State inst next ++ seen₀) (encH1State inst (ρ ⟨k, by omega⟩) ++ snAt k hk) by
      have h := this u.length le_rfl
      have hcast : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
          Fin.last u.length := rfl
      have hsn_last : snAt u.length le_rfl = seen := by
        refine List.ext_getElem (by rw [hsnAt_len _ le_rfl, hseen]) fun r hr1 hr2 => ?_
        have hr : r < s₁ := by omega
        have h1 : seen[r]'hr2 = seen.getD r false := (getD_eq_getElem _ _ hr2).symm
        rw [h1, hseen_eq ⟨r, hr⟩]
        simp only [snAt, List.getElem_map, List.getElem_range]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
          decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          simp only [hi, ↓reduceDIte, beq_iff_eq] at heq
          exact ⟨⟨i, hi⟩, Fin.ext heq⟩
        · rintro ⟨i, hi⟩
          exact ⟨i.val, i.isLt, by
            simp only [i.isLt, ↓reduceDIte, beq_iff_eq]
            exact congrArg Fin.val hi⟩
      rwa [hcast, hlast, hsn_last] at h
    intro k hk
    induction k with
    | zero =>
      have h0eq : (⟨0, by omega⟩ : Fin (u.length + 1)) = 0 := rfl
      have hsn0 : snAt 0 hk = seen₀ := by
        refine List.ext_getElem (by rw [hsnAt_len _ hk, hseen₀]) fun r hr1 hr2 => ?_
        simp only [snAt, List.getElem_map, List.getElem_range, List.range_zero, List.any_nil,
          Bool.or_false]
        exact getD_eq_getElem _ _ hr2
      rw [h0eq, h0, hsn0]
    | succ k ih =>
      refine Relation.ReflTransGen.tail (ih (by omega))
        ⟨by simp [encH1State_length, hsnAt_len, h1W, raw],
         by simp [encH1State_length, hsnAt_len, h1W, raw], ?_⟩
      simp only [h1CycleEdge, Bool.and_eq_true, List.all_eq_true, List.mem_range]
      have hs1 : raw.2.2.1.1 = s₁ := rfl
      simp only [hs1]
      have hfst : ∀ (st : Half1State inst) (sn : List Bool),
          bitSlice (encH1State inst st ++ sn) 0 h1W = encH1State inst st := fun st sn => by
        rw [bitSlice_append_left (by simp [encH1State_length, h1W, raw])]
        simpa [encH1State_length, h1W, raw] using bitSlice_self (a := encH1State inst st)
      have hsnd : ∀ (st : Half1State inst) (sn : List Bool), sn.length = s₁ →
          bitSlice (encH1State inst st ++ sn) h1W s₁ = sn := fun st sn hsn => by
        rw [bitSlice_append_right (by simp [encH1State_length, h1W, raw]),
          encH1State_length, Nat.sub_self]
        simpa [hsn] using bitSlice_self (a := sn)
      rw [hfst, hfst, hsnd _ _ (hsnAt_len k (by omega)), hsnd _ _ (hsnAt_len (k + 1) hk),
        h1HasStep_enc, h1GetQ1_enc]
      refine ⟨List.any_eq_true.mpr ⟨u[k]'(by omega), List.mem_finRange _, hst ⟨k, by omega⟩⟩,
        fun r hr => ?_⟩
      rw [getD_eq_getElem _ _ (by rw [hsnAt_len (k + 1) hk]; exact hr),
        getD_eq_getElem _ _ (by rw [hsnAt_len k (by omega)]; exact hr)]
      simp only [snAt, List.getElem_map, List.getElem_range, beq_iff_eq]
      rw [Bool.or_assoc]; congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨i, hi, heq⟩
        by_cases hlt : i < k
        · exact Or.inl ⟨i, hlt, heq⟩
        · have hieq : i = k := by omega
          rw [hieq] at heq
          simp only [show k < u.length by omega, ↓reduceDIte, beq_iff_eq] at heq
          exact Or.inr heq.symm
      · rintro (⟨i, hi, heq⟩ | heq)
        · exact ⟨i, by omega, heq⟩
        · exact ⟨k, by omega, by simp [show k < u.length by omega, heq]⟩

/-- Exact equivalence between `h1WitnessCheck` and `HasDomainFailureLasso`. -/
theorem exists_h1WitnessCheck_iff (inst : TypeCheckingInstance) :
    (∃ w : List Bool, w.length = h1WitnessWidth (toRawTC inst) ∧
        h1WitnessCheck (toRawTC inst) w = true) ↔
      HasDomainFailureLasso inst := by
  set raw := toRawTC inst
  set h1W := h1StateWidth raw
  set s₁ := inst.M₁.numStates
  constructor
  · rintro ⟨w, hwlen, hchk⟩
    simp only [h1WitnessCheck, h1WitnessLocal, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hiV, hiI⟩, haV⟩, haA⟩, hnV⟩, hanS⟩, haccM⟩, hstem⟩, hcyc⟩
    have hlen_i : (bitSlice w 0 h1W).length = h1W :=
      bitSlice_length_of_le (by rw [hwlen, h1WitnessWidth]; omega)
    have hlen_a : (bitSlice w h1W h1W).length = h1W :=
      bitSlice_length_of_le (by rw [hwlen, h1WitnessWidth]; omega)
    have hlen_n : (bitSlice w (2 * h1W) h1W).length = h1W :=
      bitSlice_length_of_le (by rw [hwlen, h1WitnessWidth]; omega)
    have hlen_s : (bitSlice w (3 * h1W) s₁).length = s₁ := by
      have hs1 : raw.2.2.1.1 = s₁ := rfl
      exact bitSlice_length_of_le (by rw [hwlen, h1WitnessWidth, hs1])
    obtain ⟨initSt, hinitSt⟩ := (h1Valid_iff inst hlen_i).mp hiV
    obtain ⟨ancSt, hancSt⟩ := (h1Valid_iff inst hlen_a).mp haV
    obtain ⟨nextSt, hnextSt⟩ := (h1Valid_iff inst hlen_n).mp hnV
    rw [hinitSt] at hiI hstem
    rw [hancSt] at haA hanS hstem hcyc
    rw [hnextSt] at hanS hcyc
    rw [h1IsInit_enc, Bool.and_eq_true, decide_eq_true_eq] at hiI
    rw [h1IsAccept_enc] at haA
    rw [h1HasStep_enc, List.any_eq_true] at hanS
    obtain ⟨c₀, _, hc₀⟩ := hanS
    obtain ⟨u₁, ρ₁, h1_0, h1_last, h1_st⟩ := (h1_stem_iff inst initSt ancSt).mp hstem
    rw [h1GetQ1_enc] at hcyc
    obtain ⟨u_rest, ρ_rest, hr_0, hr_last, hr_st, hr_seen⟩ :=
      (h1_cycle_iff inst nextSt ancSt (singletonBits s₁ ancSt.1.val)
        (bitSlice w (3 * h1W) s₁) (singletonBits_length _ _) hlen_s).mp hcyc
    let u₂ : List (Fin inst.inAlpha) := c₀ :: u_rest
    let ρ₂ : Fin (u₂.length + 1) → Half1State inst := fun i =>
      if h : i.val = 0 then ancSt else ρ_rest ⟨i.val - 1, by simp [u₂]; omega⟩
    refine ⟨ancSt, u₁, ρ₁, u₂, ρ₂, ?_, ?_, h1_last, h1_st, haA, by simp [u₂],
      by simp [ρ₂], ?_, fun i => ?_, ?_⟩
    · rw [h1_0]; exact hiI.1
    · rw [h1_0]; exact hiI.2
    · simp only [ρ₂, u₂, List.length_cons, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel]
      exact hr_last
    · cases hi : i.val with
      | zero =>
        have h0 : ρ₂ i.castSucc = ancSt := by simp only [ρ₂, Fin.val_castSucc, hi, ↓reduceDIte]
        have h1 : ρ₂ i.succ = nextSt := by
          simp only [ρ₂, Fin.val_succ, hi, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
          exact hr_0
        have hc : u₂[i] = c₀ := by simp [u₂, hi]
        rw [h0, h1, hc]; exact hc₀
      | succ j =>
        have hj : j < u_rest.length := by have := i.isLt; simp [u₂] at this; omega
        have h0 : ρ₂ i.castSucc = ρ_rest (⟨j, hj⟩ : Fin u_rest.length).castSucc := by
          simp only [ρ₂, Fin.val_castSucc, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rfl
        have h1 : ρ₂ i.succ = ρ_rest (⟨j, hj⟩ : Fin u_rest.length).succ := by
          simp only [ρ₂, Fin.val_succ, hi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          rfl
        have hc : u₂[i] = u_rest[j]'hj := by simp [u₂, hi]
        rw [h0, h1, hc]; exact hr_st ⟨j, hj⟩
    · change rawMatchesAccSet (rawDMA inst.M₁) (bitSlice w (3 * h1W) s₁) = true at haccM
      rw [rawMatchesAccSet_rawDMA] at haccM
      convert haccM using 1
      congr 1; funext r
      rw [hr_seen r, singletonBits_getD r.isLt]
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
        · refine ⟨⟨0, by simp [u₂]⟩, ?_⟩
          simp [ρ₂, Fin.ext hr_anc]
        · refine ⟨⟨j.val + 1, by simp [u₂, j.isLt]⟩, ?_⟩
          simp only [ρ₂, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact hj
  · rintro ⟨ancSt, u₁, ρ₁, u₂, ρ₂, h1m, h1kv, h1last, h1st, hancA, hu2pos,
      h2_0, h2_last, h2_st, hmatch⟩
    cases u₂ with
    | nil => simp at hu2pos
    | cons c₀ u_rest =>
      let initSt := ρ₁ 0
      let nextSt := ρ₂ ⟨1, by simp⟩
      let seenB : List Bool := (List.range s₁).map fun r =>
        if hr : r < s₁ then
          (List.finRange (c₀ :: u_rest).length).any fun i => decide ((ρ₂ i.castSucc).1 = ⟨r, hr⟩)
        else false
      have hseenB_len : seenB.length = s₁ := by simp [seenB]
      let w : List Bool :=
        encH1State inst initSt ++ encH1State inst ancSt ++ encH1State inst nextSt ++ seenB
      have hwlen : w.length = h1WitnessWidth raw := by
        simp only [w, h1WitnessWidth, List.length_append, encH1State_length, hseenB_len,
          raw, toRawTC_M1, rawDMA_numStates, s₁]; omega
      have hb0 : bitSlice w 0 h1W = encH1State inst initSt := by
        simp only [w, List.append_assoc]
        rw [bitSlice_append_left (by simp [encH1State_length, h1W, raw])]
        simpa [encH1State_length, h1W, raw] using bitSlice_self (a := encH1State inst initSt)
      have hb1 : bitSlice w h1W h1W = encH1State inst ancSt := by
        simp only [w, List.append_assoc]
        rw [bitSlice_append_right (by simp [encH1State_length, h1W, raw]),
          encH1State_length, Nat.sub_self,
          bitSlice_append_left (by simp [encH1State_length, h1W, raw])]
        simpa [encH1State_length, h1W, raw] using bitSlice_self (a := encH1State inst ancSt)
      have hb2 : bitSlice w (2 * h1W) h1W = encH1State inst nextSt := by
        simp only [w]
        rw [bitSlice_append_left (by simp [encH1State_length, h1W, raw]; omega),
          bitSlice_append_right (by simp [encH1State_length, h1W, raw]; omega)]
        have hlen2 : (encH1State inst initSt ++ encH1State inst ancSt).length = 2 * h1W := by
          simp [encH1State_length, h1W, raw]; omega
        rw [hlen2, Nat.sub_self]
        simpa [encH1State_length, h1W, raw] using bitSlice_self (a := encH1State inst nextSt)
      have hb3 : bitSlice w (3 * h1W) s₁ = seenB := by
        simp only [w]
        have hlen3 : (encH1State inst initSt ++ encH1State inst ancSt ++
            encH1State inst nextSt).length = 3 * h1W := by
          simp [encH1State_length, h1W, raw]; omega
        rw [bitSlice_append_right (by rw [hlen3]), hlen3, Nat.sub_self]
        simpa [hseenB_len] using bitSlice_self (a := seenB)
      refine ⟨w, hwlen, ?_⟩
      simp only [h1WitnessCheck, h1WitnessLocal, Bool.and_eq_true]
      change (((((((h1Valid raw (bitSlice w 0 h1W) = true ∧
        h1IsInit raw (bitSlice w 0 h1W) = true) ∧
        h1Valid raw (bitSlice w h1W h1W) = true) ∧
        h1IsAccept raw (bitSlice w h1W h1W) = true) ∧
        h1Valid raw (bitSlice w (2 * h1W) h1W) = true) ∧
        h1HasStep raw (bitSlice w h1W h1W) (bitSlice w (2 * h1W) h1W) = true) ∧
        rawMatchesAccSet raw.2.2.1 (bitSlice w (3 * h1W) s₁) = true) ∧
        savitch (h1HasStep raw) h1W h1W (bitSlice w 0 h1W) (bitSlice w h1W h1W) = true) ∧
        savitch (h1CycleEdge raw) (h1W + s₁) (h1W + s₁)
          (bitSlice w (2 * h1W) h1W ++ singletonBits s₁ (h1GetQ1 raw (bitSlice w h1W h1W)))
          (bitSlice w h1W h1W ++ bitSlice w (3 * h1W) s₁) = true
      rw [hb0, hb1, hb2, hb3]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact (h1Valid_iff inst (encH1State_length inst initSt)).mpr ⟨initSt, rfl⟩
      · rw [h1IsInit_enc]; simp [initSt, h1m, h1kv]
      · exact (h1Valid_iff inst (encH1State_length inst ancSt)).mpr ⟨ancSt, rfl⟩
      · rw [h1IsAccept_enc]; exact hancA
      · exact (h1Valid_iff inst (encH1State_length inst nextSt)).mpr ⟨nextSt, rfl⟩
      · rw [h1HasStep_enc, List.any_eq_true]
        refine ⟨c₀, List.mem_finRange _, ?_⟩
        have hst0 := h2_st ⟨0, by simp⟩
        simpa [h2_0, nextSt] using hst0
      · change rawMatchesAccSet (rawDMA inst.M₁) seenB = true
        rw [rawMatchesAccSet_rawDMA]
        convert hmatch using 1
        congr 1; funext r
        have hr : r.val < s₁ := r.isLt
        rw [getD_eq_getElem _ _ (by rw [hseenB_len]; exact hr)]
        simp [seenB, hr]
      · exact (h1_stem_iff inst initSt ancSt).mpr ⟨u₁, ρ₁, rfl, h1last, h1st⟩
      · rw [h1GetQ1_enc]
        refine (h1_cycle_iff inst nextSt ancSt (singletonBits s₁ ancSt.1.val) seenB
          (singletonBits_length _ _) hseenB_len).mpr
          ⟨u_rest, fun i => ρ₂ ⟨i.val + 1, by simp; omega⟩, rfl, h2_last, fun i => ?_, fun r => ?_⟩
        · exact h2_st ⟨i.val + 1, by simp [i.isLt]⟩
        · have hr : r.val < s₁ := r.isLt
          rw [getD_eq_getElem _ _ (by rw [hseenB_len]; exact hr),
            singletonBits_getD r.isLt]
          simp only [seenB, List.getElem_map, List.getElem_range, hr, ↓reduceDIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨i, hi⟩
            cases hv : i.val with
            | zero =>
              have h0i : i.castSucc = 0 := Fin.ext hv
              rw [h0i, h2_0] at hi
              exact Or.inl (congrArg Fin.val hi.symm)
            | succ j =>
              have hj : j < u_rest.length := by have := i.isLt; simp at this; omega
              have hji : i.castSucc = ⟨j + 1, by simp; omega⟩ := Fin.ext hv
              rw [hji] at hi
              exact Or.inr ⟨⟨j, hj⟩, hi⟩
          · rintro (hr_anc | ⟨j, hj⟩)
            · exact ⟨⟨0, by simp⟩, by simpa [h2_0] using (Fin.ext hr_anc).symm⟩
            · exact ⟨⟨j.val + 1, by simp [j.isLt]⟩, hj⟩

/-- Equivalence of `hasDomainFailureBool` with `HasDomainFailureLasso`. -/
theorem hasDomainFailureBool_iff (inst : TypeCheckingInstance) :
    hasDomainFailureBool inst = true ↔ HasDomainFailureLasso inst := by
  simp only [hasDomainFailureBool, List.any_eq_true, Cslib.BitString.mem_enumList]
  exact exists_h1WitnessCheck_iff inst

/-! ### Polynomial-Time Certificates for Half 1 & `PSPACE` Membership -/

@[fun_prop]
private theorem computableInPolyTime_h1StateWidth {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} (hraw : ComputableInPolyTime raw enc encRawTC) :
    ComputableInPolyTime (fun x => h1StateWidth (raw x)) enc encUnary := by
  unfold h1StateWidth; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h1GetQ1 {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h1GetQ1 (raw x) (b x)) enc encUnary := by
  unfold h1GetQ1; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h1GetS {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool} {q : α → ℕ}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => h1GetS (raw x) (b x) (q x)) enc encBool := by
  unfold h1GetS; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h1GetO {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool} {q : α → ℕ}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => h1GetO (raw x) (b x) (q x)) enc encBool := by
  unfold h1GetO; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h1GetRank {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool} {q : α → ℕ}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => h1GetRank (raw x) (b x) (q x)) enc encUnary := by
  unfold h1GetRank; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h1Valid {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h1Valid (raw x) (b x)) enc encBool := by
  unfold h1Valid
  have h1 : ComputableInPolyTime
      (fun x => isValidFin (raw x).2.2.1.1 (bitSlice (b x) 0 (raw x).2.2.1.1))
      enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q =>
        isValidFin (2 * rawDomainNumStates (raw x).2.2.2.1 + 1)
          (bitSlice (b x) ((raw x).2.2.1.1 + 2 * rawDomainNumStates (raw x).2.2.2.1 +
            q * (2 * rawDomainNumStates (raw x).2.2.2.1 + 1))
            (2 * rawDomainNumStates (raw x).2.2.2.1 + 1))) enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

@[fun_prop]
private theorem computableInPolyTime_h1KVValidRank {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h1KVValidRank (raw x) (b x)) enc encBool := by
  unfold h1KVValidRank
  simp only [rawDomainAccept_eq]
  exact ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
private theorem computableInPolyTime_h1IsInit {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h1IsInit (raw x) (b x)) enc encBool := by
  unfold h1IsInit
  have h1 : ComputableInPolyTime (fun x => h1GetQ1 (raw x) (b x) == (raw x).2.2.1.2.1)
      enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q =>
        h1GetS (raw x) (b x) q == rawDomainInit (raw x).2.2.2.1 q) enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime (fun x =>
      (List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q =>
        !h1GetO (raw x) (b x) q) enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime (fun x => h1KVValidRank (raw x) (b x)) enc encBool := by fun_prop
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)

@[fun_prop]
private theorem computableInPolyTime_h1IsAccept {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h1IsAccept (raw x) (b x)) enc encBool := by
  unfold h1IsAccept
  exact ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
private theorem computableInPolyTime_h1HasStep {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b b' : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hb' : ComputableInPolyTime b' enc encBits) :
    ComputableInPolyTime (fun x => h1HasStep (raw x) (b x) (b' x)) enc encBool := by
  unfold h1HasStep
  dsimp only
  have hv : ComputableInPolyTime (fun x => h1Valid (raw x) (b x) && h1Valid (raw x) (b' x))
      enc encBool := by fun_prop
  have hany : ComputableInPolyTime (fun x =>
      (List.range (raw x).1).any fun c =>
        (h1GetQ1 (raw x) (b' x) == rawDMATrans (raw x).2.2.1 (h1GetQ1 (raw x) (b x)) c) &&
        ((List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q' =>
          h1GetS (raw x) (b' x) q' ==
            (List.range (rawDomainNumStates (raw x).2.2.2.1)).any fun q =>
              h1GetS (raw x) (b x) q && rawDomainStep (raw x).2.2.2.1 q c q') &&
        h1KVValidRank (raw x) (b' x) &&
        ((List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q =>
          !h1GetS (raw x) (b x) q ||
            (List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q' =>
              !rawDomainStep (raw x).2.2.2.1 q c q' ||
                decide (h1GetRank (raw x) (b' x) q' ≤ h1GetRank (raw x) (b x) q)) &&
        ((List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q' =>
          h1GetO (raw x) (b' x) q' ==
            ((if (List.range (rawDomainNumStates (raw x).2.2.2.1)).all fun q =>
                !h1GetO (raw x) (b x) q
              then (List.range (rawDomainNumStates (raw x).2.2.2.1)).any fun q =>
                h1GetS (raw x) (b x) q && rawDomainStep (raw x).2.2.2.1 q c q'
              else (List.range (rawDomainNumStates (raw x).2.2.2.1)).any fun q =>
                h1GetO (raw x) (b x) q && rawDomainStep (raw x).2.2.2.1 q c q') &&
             (h1GetRank (raw x) (b' x) q' % 2 == 0)))) enc encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    let encC := encPair enc encUnary
    have h1 : ComputableInPolyTime (fun p : α × ℕ =>
        h1GetQ1 (raw p.1) (b' p.1) == rawDMATrans (raw p.1).2.2.1 (h1GetQ1 (raw p.1) (b p.1)) p.2)
        encC encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).all fun q' =>
          h1GetS (raw p.1) (b' p.1) q' ==
            (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).any fun q =>
              h1GetS (raw p.1) (b p.1) q && rawDomainStep (raw p.1).2.2.2.1 q p.2 q')
        encC encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hs1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => h1GetS (raw r.1.1) (b' r.1.1) r.2)
          (encPair encC encUnary) encBool := by fun_prop
      have hs2 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          (List.range (rawDomainNumStates (raw r.1.1).2.2.2.1)).any fun q =>
            h1GetS (raw r.1.1) (b r.1.1) q && rawDomainStep (raw r.1.1).2.2.2.1 q r.1.2 r.2)
          (encPair encC encUnary) encBool :=
        ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.beq hs1 hs2
    have h3 : ComputableInPolyTime (fun p : α × ℕ => h1KVValidRank (raw p.1) (b' p.1))
        encC encBool := by fun_prop
    have h4 : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).all fun q =>
          !h1GetS (raw p.1) (b p.1) q ||
            (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).all fun q' =>
              !rawDomainStep (raw p.1).2.2.2.1 q p.2 q' ||
                decide (h1GetRank (raw p.1) (b' p.1) q' ≤ h1GetRank (raw p.1) (b p.1) q))
        encC encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have ha : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => !h1GetS (raw r.1.1) (b r.1.1) r.2)
          (encPair encC encUnary) encBool := by fun_prop
      have hb_in : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          (List.range (rawDomainNumStates (raw r.1.1).2.2.2.1)).all fun q' =>
            !rawDomainStep (raw r.1.1).2.2.2.1 r.2 r.1.2 q' ||
              decide (h1GetRank (raw r.1.1) (b' r.1.1) q' ≤
                h1GetRank (raw r.1.1) (b r.1.1) r.2))
          (encPair encC encUnary) encBool :=
        ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.bool_or' ha hb_in
    have h5 : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).all fun q' =>
          h1GetO (raw p.1) (b' p.1) q' ==
            ((if (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).all fun q =>
                !h1GetO (raw p.1) (b p.1) q
              then (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).any fun q =>
                h1GetS (raw p.1) (b p.1) q && rawDomainStep (raw p.1).2.2.2.1 q p.2 q'
              else (List.range (rawDomainNumStates (raw p.1).2.2.2.1)).any fun q =>
                h1GetO (raw p.1) (b p.1) q && rawDomainStep (raw p.1).2.2.2.1 q p.2 q') &&
             (h1GetRank (raw p.1) (b' p.1) q' % 2 == 0))) encC encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      let encR := encPair encC encUnary
      have ho : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => h1GetO (raw r.1.1) (b' r.1.1) r.2)
          encR encBool := by fun_prop
      have hemp : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          (List.range (rawDomainNumStates (raw r.1.1).2.2.2.1)).all fun q =>
            !h1GetO (raw r.1.1) (b r.1.1) q) encR encBool :=
        ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
      have hth : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          (List.range (rawDomainNumStates (raw r.1.1).2.2.2.1)).any fun q =>
            h1GetS (raw r.1.1) (b r.1.1) q && rawDomainStep (raw r.1.1).2.2.2.1 q r.1.2 r.2)
          encR encBool :=
        ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
      have hel : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          (List.range (rawDomainNumStates (raw r.1.1).2.2.2.1)).any fun q =>
            h1GetO (raw r.1.1) (b r.1.1) q && rawDomainStep (raw r.1.1).2.2.2.1 q r.1.2 r.2)
          encR encBool :=
        ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
      have hite := ComputableInPolyTime.ite' hemp hth hel
      have hev : ComputableInPolyTime (fun r : (α × ℕ) × ℕ =>
          h1GetRank (raw r.1.1) (b' r.1.1) r.2 % 2 == 0) encR encBool := by fun_prop
      exact ComputableInPolyTime.beq ho (ComputableInPolyTime.bool_and.comp (hite.prod hev))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)).prod h5)
  exact ComputableInPolyTime.bool_and.comp (hv.prod hany)

private theorem computableInPolyTime_h1CycleEdge :
    ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      h1CycleEdge q.1 q.2.1 q.2.2) (encEdgeArgs encRawTC) encBool := by
  unfold h1CycleEdge
  dsimp only
  have h1 : ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      h1HasStep q.1 (bitSlice q.2.1 0 (h1StateWidth q.1)) (bitSlice q.2.2 0 (h1StateWidth q.1)))
      (encEdgeArgs encRawTC) encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      (List.range q.1.2.2.1.1).all fun r =>
        (bitSlice q.2.2 (h1StateWidth q.1) q.1.2.2.1.1).getD r false ==
          ((bitSlice q.2.1 (h1StateWidth q.1) q.1.2.2.1.1).getD r false ||
            (r == h1GetQ1 q.1 (bitSlice q.2.1 0 (h1StateWidth q.1)))))
      (encEdgeArgs encRawTC) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-- Half 1 (`HasDomainFailureLasso`) belongs to `PSPACE encTypeCheckingInstance`. -/
theorem hasDomainFailure_mem_PSPACE :
    { inst : TypeCheckingInstance | HasDomainFailureLasso inst } ∈
      PSPACE encTypeCheckingInstance := by
  let encPairIn := encPair encRawTC encBits
  have hlen_w : ∀ p : RawTCInstance × List Bool,
      p.2.length = h1WitnessWidth p.1 →
      (bitSlice p.2 0 (h1StateWidth p.1)).length = h1StateWidth p.1 ∧
      (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1)).length = h1StateWidth p.1 ∧
      (bitSlice p.2 (2 * h1StateWidth p.1) (h1StateWidth p.1)).length = h1StateWidth p.1 ∧
      (bitSlice p.2 (3 * h1StateWidth p.1) p.1.2.2.1.1).length = p.1.2.2.1.1 := by
    intro p hp
    exact ⟨bitSlice_length_of_le (by rw [hp, h1WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h1WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h1WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h1WitnessWidth])⟩
  have hlocal_P : { p : RawTCInstance × List Bool | h1WitnessLocal p.1 p.2 = true } ∈
      PSPACE encPairIn := by
    refine P_subset_PSPACE ⟨fun p => h1WitnessLocal p.1 p.2, ?_, fun _ => Iff.rfl⟩
    unfold h1WitnessLocal; dsimp only; fun_prop
  have hstem_PS : { p : RawTCInstance × List Bool |
      savitch (h1HasStep p.1) (h1StateWidth p.1) (h1StateWidth p.1)
        (padTo (h1StateWidth p.1) (bitSlice p.2 0 (h1StateWidth p.1)))
        (padTo (h1StateWidth p.1) (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1))) =
      true } ∈ PSPACE encPairIn :=
    setOf_savitch_mem_PSPACE (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => padTo_length _ _) (fun _ => padTo_length _ _)
  have hcyc_src_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      padTo (h1StateWidth p.1) (bitSlice p.2 (2 * h1StateWidth p.1) (h1StateWidth p.1)) ++
        singletonBits p.1.2.2.1.1
          (h1GetQ1 p.1 (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1))))
      encPairIn encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)
  have hcyc_dst_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      padTo (h1StateWidth p.1) (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1)) ++
        padTo p.1.2.2.1.1 (bitSlice p.2 (3 * h1StateWidth p.1) p.1.2.2.1.1))
      encPairIn encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)
  have hcyc_PS : { p : RawTCInstance × List Bool |
      savitch (h1CycleEdge p.1) (h1StateWidth p.1 + p.1.2.2.1.1) (h1StateWidth p.1 + p.1.2.2.1.1)
        (padTo (h1StateWidth p.1) (bitSlice p.2 (2 * h1StateWidth p.1) (h1StateWidth p.1)) ++
          singletonBits p.1.2.2.1.1
            (h1GetQ1 p.1 (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1))))
        (padTo (h1StateWidth p.1) (bitSlice p.2 (h1StateWidth p.1) (h1StateWidth p.1)) ++
          padTo p.1.2.2.1.1 (bitSlice p.2 (3 * h1StateWidth p.1) p.1.2.2.1.1)) =
      true } ∈ PSPACE encPairIn :=
    setOf_savitch_mem_PSPACE computableInPolyTime_h1CycleEdge (by fun_prop) (by fun_prop)
      hcyc_src_pt hcyc_dst_pt
      (fun _ => by simp [padTo_length, singletonBits_length])
      (fun _ => by simp [padTo_length])
  have hjoint := inter_mem_PSPACE hlocal_P (inter_mem_PSPACE hstem_PS hcyc_PS)
  have hex_raw : { raw : RawTCInstance |
      ∃ w : List Bool, w.length = h1WitnessWidth raw ∧ h1WitnessCheck raw w = true } ∈
      PSPACE encRawTC := by
    have hraw := setOf_exists_mem_PSPACE hjoint
      (show ComputableInPolyTime h1WitnessWidth encRawTC encUnary by
        unfold h1WitnessWidth; fun_prop)
    convert hraw using 1
    ext raw
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hlen_w (raw, w) hw
    simp only [h1WitnessCheck, Bool.and_eq_true, padTo_eq h0, padTo_eq h1, padTo_eq h2,
      padTo_eq h3, and_assoc]
  have hred : PolyTimeReducible encTypeCheckingInstance encRawTC
      { inst | HasDomainFailureLasso inst }
      { raw | ∃ w : List Bool, w.length = h1WitnessWidth raw ∧ h1WitnessCheck raw w = true } :=
    ⟨toRawTC, ComputableInPolyTime.of_eq fun _ => rfl,
      fun inst => (exists_h1WitnessCheck_iff inst).symm⟩
  exact hred.mem_PSPACE hex_raw

end

end Papers.arxiv_1910_09072
