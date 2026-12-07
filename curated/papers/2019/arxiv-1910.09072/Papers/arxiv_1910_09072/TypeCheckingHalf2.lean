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

public import Papers.arxiv_1910_09072.TypeCheckingDMASum

import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Bit-String Encoding, Savitch Equivalence & `PSPACE` Certificate for Half 2

This module defines the fixed-width bit-string representation of Half 2 states (`h2StateWidth`,
`encH2State`, `h2HasStep`, `h2CycleEdge`, `h2WitnessCheck`, `hasImageFailureBool`), proves exact
equivalences between Savitch reachability on the encoded Half 2 transition/cycle graphs and runs
of `Half2StepWith`, and certifies `hasImageFailure_raw_mem_PSPACE`.

## Main definitions
- `Papers.arxiv_1910_09072.h2StateWidth`, `encH2State`, `h2Valid`, `h2IsInit`, `h2TransMatches`,
  `h2TransVis`, `h2HasStep`, `h2HasStepWith`, `h2CycleEdge`, `h2WitnessWidth`, `h2WitnessLocal`,
  `h2WitnessCheck`, `hasImageFailureBool`: Half 2 bit-string encoding and witness predicate.

## Main results
- `Papers.arxiv_1910_09072.h2_stem_iff`: exact equivalence of Savitch stem reachability with
  finite `Half2StepWith` runs.
- `Papers.arxiv_1910_09072.h2_cycle_iff`: exact equivalence of Savitch cycle reachability with
  `M₁`/`T`/`M₂`-tracking `Half2StepWith` runs.
- `Papers.arxiv_1910_09072.hasImageFailure_raw_mem_PSPACE`: the raw Half 2 witness language
  belongs to `PSPACE encRawTC`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

public section

/-! ### Half 2 Bit-String Representation -/

/-- Bit width of one `Half2State` (`q₁, sT, q₂, tbl`). -/
@[expose] def h2StateWidth (raw : RawTCInstance) : ℕ :=
  let s₁ := raw.2.2.1.1
  let sT := raw.2.2.2.1.1
  let xT := raw.2.2.2.1.2.1
  let s₂ := raw.2.2.2.2.1
  s₁ + sT + s₂ + xT * dmaSumWidth s₂

/-- Canonical bit-string encoding of a `Half2State inst`. -/
@[expose] def encH2State (inst : TypeCheckingInstance) (st : Half2State inst) : List Bool :=
  encFin inst.M₁.numStates st.1 ++
    encFin inst.T.numStates st.2.1 ++
    encFin inst.M₂.numStates st.2.2.1 ++
    (List.finRange inst.T.numVars).flatMap fun y => encDMASum (st.2.2.2 y)

theorem encH2State_length (inst : TypeCheckingInstance) (st : Half2State inst) :
    (encH2State inst st).length = h2StateWidth (toRawTC inst) := by
  simp only [encH2State, h2StateWidth, toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates,
    rawNBT_numStates, rawNBT_numVars, List.length_append, encFin_length]
  rw [flatMap_const_length _ _ (dmaSumWidth inst.M₂.numStates) (fun _ _ => encDMASum_length _),
    List.length_finRange]

/-- Extract `q₁` from a Half 2 state bit string. -/
@[expose] def h2GetQ1 (raw : RawTCInstance) (b : List Bool) : ℕ :=
  readNat (bitSlice b 0 raw.2.2.1.1)

/-- Extract `sT` from a Half 2 state bit string. -/
@[expose] def h2GetST (raw : RawTCInstance) (b : List Bool) : ℕ :=
  readNat (bitSlice b raw.2.2.1.1 raw.2.2.2.1.1)

/-- Extract `q₂` from a Half 2 state bit string. -/
@[expose] def h2GetQ2 (raw : RawTCInstance) (b : List Bool) : ℕ :=
  readNat (bitSlice b (raw.2.2.1.1 + raw.2.2.2.1.1) raw.2.2.2.2.1)

/-- Extract the concatenated `DMASum` variable table from a Half 2 state bit string. -/
@[expose] def h2GetTbl (raw : RawTCInstance) (b : List Bool) : List Bool :=
  let off := raw.2.2.1.1 + raw.2.2.2.1.1 + raw.2.2.2.2.1
  bitSlice b off (raw.2.2.2.1.2.1 * dmaSumWidth raw.2.2.2.2.1)

/-- Extract the `y`-th variable's `DMASum` bit string from a Half 2 state bit string. -/
@[expose] def h2GetVar (raw : RawTCInstance) (b : List Bool) (y : ℕ) : List Bool :=
  let off := raw.2.2.1.1 + raw.2.2.2.1.1 + raw.2.2.2.2.1
  let w := dmaSumWidth raw.2.2.2.2.1
  bitSlice b (off + y * w) w

/-- Canonical validity predicate for a Half 2 state bit string. -/
@[expose] def h2Valid (raw : RawTCInstance) (b : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let sT := raw.2.2.2.1.1
  let xT := raw.2.2.2.1.2.1
  let s₂ := raw.2.2.2.2.1
  isValidFin s₁ (bitSlice b 0 s₁) &&
    isValidFin sT (bitSlice b s₁ sT) &&
    isValidFin s₂ (bitSlice b (s₁ + sT) s₂) &&
    (List.range xT).all fun y => dmaSumValid s₂ (h2GetVar raw b y)

/-- Raw initial-state check for Half 2. -/
@[expose] def h2IsInit (raw : RawTCInstance) (b : List Bool) : Bool :=
  let xT := raw.2.2.2.1.2.1
  let s₂ := raw.2.2.2.2.1
  (h2GetQ1 raw b == raw.2.2.1.2.1) &&
    raw.2.2.2.1.2.2.2.1.any (· == h2GetST raw b) &&
    (h2GetQ2 raw b == raw.2.2.2.2.2.1) &&
    (List.range xT).all fun y => h2GetVar raw b y == rawDMASumNil s₂

/-- Check whether one raw SST transition `tr` carries Half 2 state `b` to `b'`. -/
@[expose] def h2TransMatches (raw : RawTCInstance) (tr : RawTrans) (b b' : List Bool) : Bool :=
  let xT := raw.2.2.2.1.2.1
  let outV := raw.2.2.2.1.2.2.1
  let M₂ := raw.2.2.2.2
  let s₂ := M₂.1
  let tbl := h2GetTbl raw b
  let tailSum := rawEvalDMASum M₂ tbl (tr.2.2.2.getD outV []).tail
  (tr.1 == h2GetST raw b) &&
    (tr.2.2.1 == h2GetST raw b') &&
    (h2GetQ1 raw b' == rawDMATrans raw.2.2.1 (h2GetQ1 raw b) tr.2.1) &&
    (h2GetQ2 raw b' == dmaSumGetEnd s₂ tailSum (h2GetQ2 raw b)) &&
    (List.range xT).all fun y => h2GetVar raw b' y == rawEvalDMASum M₂ tbl (tr.2.2.2.getD y [])

/-- Visited `M₂`-state bitmask (length `s₂`) emitted by transition `tr` from Half 2 state `b`. -/
@[expose] def h2TransVis (raw : RawTCInstance) (tr : RawTrans) (b : List Bool) : List Bool :=
  let outV := raw.2.2.2.1.2.2.1
  let M₂ := raw.2.2.2.2
  let s₂ := M₂.1
  let tailSum := rawEvalDMASum M₂ (h2GetTbl raw b) (tr.2.2.2.getD outV []).tail
  bitSlice tailSum (s₂ * s₂ + h2GetQ2 raw b * s₂) s₂

/-- Raw Half 2 stem edge test. -/
@[expose] def h2HasStep (raw : RawTCInstance) (b b' : List Bool) : Bool :=
  h2Valid raw b && h2Valid raw b' &&
    raw.2.2.2.1.2.2.2.2.2.any fun tr => h2TransMatches raw tr b b'

/-- Raw Half 2 one-step test with prescribed visited `M₂`-state bitmask `vs`. -/
@[expose] def h2HasStepWith (raw : RawTCInstance) (b b' vs : List Bool) : Bool :=
  h2Valid raw b && h2Valid raw b' &&
    raw.2.2.2.1.2.2.2.2.2.any fun tr =>
      h2TransMatches raw tr b b' && (vs == h2TransVis raw tr b)

/-- Edge test for the Half 2 cycle graph on `(state ++ seen₁ ++ [seenT] ++ seen₂)`. -/
@[expose] def h2CycleEdge (raw : RawTCInstance) (u v : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let s₂ := raw.2.2.2.2.1
  let w := h2StateWidth raw
  let uSt := bitSlice u 0 w
  let vSt := bitSlice v 0 w
  let uS1 := bitSlice u w s₁
  let vS1 := bitSlice v w s₁
  let uST := u.getD (w + s₁) false
  let vST := v.getD (w + s₁) false
  let uS2 := bitSlice u (w + s₁ + 1) s₂
  let vS2 := bitSlice v (w + s₁ + 1) s₂
  let q₁ := h2GetQ1 raw uSt
  let isAccT := raw.2.2.2.1.2.2.2.2.1.any (· == h2GetST raw uSt)
  h2Valid raw uSt && h2Valid raw vSt &&
    raw.2.2.2.1.2.2.2.2.2.any fun tr =>
      let vis := h2TransVis raw tr uSt
      h2TransMatches raw tr uSt vSt &&
        ((List.range s₁).all fun r => vS1.getD r false == (uS1.getD r false || (r == q₁))) &&
        (vST == (uST || isAccT)) &&
        ((List.range s₂).all fun r => vS2.getD r false == (uS2.getD r false || vis.getD r false))

/-- Total existential witness width for Half 2:
`(init, anchor, next, seen₁, seenT, seen₂, vs₀)`. -/
@[expose] def h2WitnessWidth (raw : RawTCInstance) : ℕ :=
  3 * h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1 + raw.2.2.2.2.1

/-- Local (polynomial-time) acceptance check on a Half 2 witness `w`. -/
@[expose] def h2WitnessLocal (raw : RawTCInstance) (w : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let s₂ := raw.2.2.2.2.1
  let h2W := h2StateWidth raw
  let initB := bitSlice w 0 h2W
  let ancB := bitSlice w h2W h2W
  let nextB := bitSlice w (2 * h2W) h2W
  let seen1B := bitSlice w (3 * h2W) s₁
  let seenTB := w.getD (3 * h2W + s₁) false
  let seen2B := bitSlice w (3 * h2W + s₁ + 1) s₂
  let vs0B := bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂
  h2Valid raw initB && h2IsInit raw initB &&
    h2Valid raw ancB && h2Valid raw nextB &&
    h2HasStepWith raw ancB nextB vs0B &&
    rawMatchesAccSet raw.2.2.1 seen1B &&
    seenTB &&
    seen2B.any id &&
    !rawMatchesAccSet raw.2.2.2.2 seen2B

/-- Full Half 2 witness check using Savitch for stem and cycle reachability. -/
@[expose] def h2WitnessCheck (raw : RawTCInstance) (w : List Bool) : Bool :=
  let s₁ := raw.2.2.1.1
  let s₂ := raw.2.2.2.2.1
  let h2W := h2StateWidth raw
  let initB := bitSlice w 0 h2W
  let ancB := bitSlice w h2W h2W
  let nextB := bitSlice w (2 * h2W) h2W
  let seen1B := bitSlice w (3 * h2W) s₁
  let seenTB := w.getD (3 * h2W + s₁) false
  let seen2B := bitSlice w (3 * h2W + s₁ + 1) s₂
  let vs0B := bitSlice w (3 * h2W + s₁ + 1 + s₂) s₂
  let cycW := h2W + s₁ + 1 + s₂
  let ancAccT := raw.2.2.2.1.2.2.2.2.1.any (· == h2GetST raw ancB)
  let cycSrc := nextB ++ singletonBits s₁ (h2GetQ1 raw ancB) ++ [ancAccT] ++ vs0B
  let cycDst := ancB ++ seen1B ++ [seenTB] ++ seen2B
  h2WitnessLocal raw w &&
    savitch (h2HasStep raw) h2W h2W initB ancB &&
    savitch (h2CycleEdge raw) cycW cycW cycSrc cycDst

/-- Computable Savitch-based decision procedure for Half 2 (`HasImageFailureLasso`). -/
@[expose] def hasImageFailureBool (inst : TypeCheckingInstance) : Bool :=
  let raw := toRawTC inst
  (Cslib.BitString.enumList (h2WitnessWidth raw)).any (h2WitnessCheck raw)

/-! ### Bit-Slice Field Extraction Lemmas for `encH2State` -/

theorem h2GetQ1_enc (inst : TypeCheckingInstance) (st : Half2State inst) :
    h2GetQ1 (toRawTC inst) (encH2State inst st) = st.1.val := by
  simp only [h2GetQ1, encH2State, toRawTC_M1, rawDMA_numStates]
  rw [List.append_assoc, List.append_assoc, bitSlice_append_left (by simp [encFin_length])]
  rw [show bitSlice (encFin inst.M₁.numStates st.1) 0 inst.M₁.numStates =
    encFin inst.M₁.numStates st.1 by
    simpa [encFin_length] using bitSlice_self (a := encFin inst.M₁.numStates st.1)]
  exact readNat_encFin _ _

theorem h2GetST_enc (inst : TypeCheckingInstance) (st : Half2State inst) :
    h2GetST (toRawTC inst) (encH2State inst st) = st.2.1.val := by
  simp only [h2GetST, encH2State, toRawTC_M1, toRawTC_T, rawDMA_numStates, rawNBT_numStates]
  rw [List.append_assoc, List.append_assoc,
    bitSlice_append_right (by simp [encFin_length]), encFin_length, Nat.sub_self,
    bitSlice_append_left (by simp [encFin_length])]
  rw [show bitSlice (encFin inst.T.numStates st.2.1) 0 inst.T.numStates =
    encFin inst.T.numStates st.2.1 by
    simpa [encFin_length] using bitSlice_self (a := encFin inst.T.numStates st.2.1)]
  exact readNat_encFin _ _

private theorem h2GetQ2_enc (inst : TypeCheckingInstance) (st : Half2State inst) :
    h2GetQ2 (toRawTC inst) (encH2State inst st) = st.2.2.1.val := by
  simp only [h2GetQ2, encH2State, toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates,
    rawNBT_numStates]
  have hlen : (encFin inst.M₁.numStates st.1 ++ encFin inst.T.numStates st.2.1).length =
      inst.M₁.numStates + inst.T.numStates := by simp [encFin_length]
  rw [List.append_assoc, bitSlice_append_right (by omega), hlen, Nat.sub_self,
    bitSlice_append_left (by simp [encFin_length])]
  rw [show bitSlice (encFin inst.M₂.numStates st.2.2.1) 0 inst.M₂.numStates =
    encFin inst.M₂.numStates st.2.2.1 by
    simpa [encFin_length] using bitSlice_self (a := encFin inst.M₂.numStates st.2.2.1)]
  exact readNat_encFin _ _

private theorem h2GetTbl_enc (inst : TypeCheckingInstance) (st : Half2State inst) :
    h2GetTbl (toRawTC inst) (encH2State inst st) =
      (List.finRange inst.T.numVars).flatMap fun y => encDMASum (st.2.2.2 y) := by
  simp only [h2GetTbl, encH2State, toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates,
    rawNBT_numStates, rawNBT_numVars]
  have hpre : (encFin inst.M₁.numStates st.1 ++ encFin inst.T.numStates st.2.1 ++
      encFin inst.M₂.numStates st.2.2.1).length =
      inst.M₁.numStates + inst.T.numStates + inst.M₂.numStates := by simp [encFin_length]; omega
  have htbl : ((List.finRange inst.T.numVars).flatMap fun y => encDMASum (st.2.2.2 y)).length =
      inst.T.numVars * dmaSumWidth inst.M₂.numStates := by
    rw [flatMap_const_length _ _ (dmaSumWidth inst.M₂.numStates) (fun _ _ => encDMASum_length _),
      List.length_finRange]
  rw [bitSlice_append_right (by omega), hpre, Nat.sub_self]
  simpa [htbl] using bitSlice_self (a := (List.finRange inst.T.numVars).flatMap
    fun y => encDMASum (st.2.2.2 y))

private theorem h2GetVar_enc (inst : TypeCheckingInstance) (st : Half2State inst)
    (y : Fin inst.T.numVars) :
    h2GetVar (toRawTC inst) (encH2State inst st) y.val = encDMASum (st.2.2.2 y) := by
  simp only [h2GetVar, encH2State, toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates,
    rawNBT_numStates]
  have hpre : (encFin inst.M₁.numStates st.1 ++ encFin inst.T.numStates st.2.1 ++
      encFin inst.M₂.numStates st.2.2.1).length =
      inst.M₁.numStates + inst.T.numStates + inst.M₂.numStates := by simp [encFin_length]; omega
  rw [bitSlice_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  exact flatMap_slice_of_const_len (fun i => encDMASum (st.2.2.2 i))
    (fun i => encDMASum_length _) y

private theorem encH2State_injective (inst : TypeCheckingInstance) :
    Function.Injective (encH2State inst) := by
  intro s₁ s₂ h
  have h1 : s₁.1 = s₂.1 := Fin.ext (by rw [← h2GetQ1_enc inst s₁, h, h2GetQ1_enc inst s₂])
  have hT : s₁.2.1 = s₂.2.1 := Fin.ext (by rw [← h2GetST_enc inst s₁, h, h2GetST_enc inst s₂])
  have h2 : s₁.2.2.1 = s₂.2.2.1 :=
    Fin.ext (by rw [← h2GetQ2_enc inst s₁, h, h2GetQ2_enc inst s₂])
  have htbl : s₁.2.2.2 = s₂.2.2.2 := funext fun y => encDMASum_injective (by
    rw [← h2GetVar_enc inst s₁ y, h, h2GetVar_enc inst s₂ y])
  exact Prod.ext h1 (Prod.ext hT (Prod.ext h2 htbl))

theorem h2Valid_iff (inst : TypeCheckingInstance) {b : List Bool}
    (hlen : b.length = h2StateWidth (toRawTC inst)) :
    h2Valid (toRawTC inst) b = true ↔ ∃ st : Half2State inst, b = encH2State inst st := by
  set s₁ := inst.M₁.numStates
  set sT := inst.T.numStates
  set xT := inst.T.numVars
  set s₂ := inst.M₂.numStates
  set dw := dmaSumWidth s₂
  have hrawW : h2StateWidth (toRawTC inst) = s₁ + sT + s₂ + xT * dw := rfl
  constructor
  · intro hv
    simp only [h2Valid, toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates, rawNBT_numStates,
      rawNBT_numVars, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
    rcases hv with ⟨⟨⟨hq1v, hstv⟩, hq2v⟩, htblv⟩
    have hl1 : (bitSlice b 0 s₁).length = s₁ :=
      bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
    have hlT : (bitSlice b s₁ sT).length = sT :=
      bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
    have hl2 : (bitSlice b (s₁ + sT) s₂).length = s₂ :=
      bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
    obtain ⟨q₁, hq₁⟩ := (isValidFin_iff hl1).mp hq1v
    obtain ⟨stT, hstT⟩ := (isValidFin_iff hlT).mp hstv
    obtain ⟨q₂, hq₂⟩ := (isValidFin_iff hl2).mp hq2v
    have hvar_ex : ∀ y : Fin xT, ∃ g : DMASum s₂,
        bitSlice b (s₁ + sT + s₂ + y.val * dw) dw = encDMASum g := by
      intro y
      have hly : (bitSlice b (s₁ + sT + s₂ + y.val * dw) dw).length = dw := by
        have hmul : (y.val + 1) * dw ≤ xT * dw := Nat.mul_le_mul_right dw y.isLt
        have hexp : (y.val + 1) * dw = y.val * dw + dw := by rw [Nat.add_mul, Nat.one_mul]
        exact bitSlice_length_of_le (by rw [hlen, hrawW]; omega)
      exact (dmaSumValid_iff hly).mp (htblv y.val y.isLt)
    choose tbl htbl using hvar_ex
    let st : Half2State inst := (q₁, stT, q₂, tbl)
    refine ⟨st, ?_⟩
    apply List.ext_getElem
    · rw [hlen, encH2State_length]
    · intro i hi1 hi2
      by_cases h1 : i < s₁
      · have hbi : b[i]'hi1 = (bitSlice b 0 s₁).getD i false := by
          rw [bitSlice_getD h1, Nat.zero_add, getD_eq_getElem _ _ hi1]
        rw [hbi, hq₁, getD_eq_getElem _ _ (by rw [encFin_length]; exact h1)]
        simp only [encH2State, st]
        rw [List.getElem_append_left (by simp [encFin_length]; omega),
          List.getElem_append_left (by simp [encFin_length]; omega),
          List.getElem_append_left (by rw [encFin_length]; exact h1)]
      · by_cases hT : i < s₁ + sT
        · have hbi : b[i]'hi1 = (bitSlice b s₁ sT).getD (i - s₁) false := by
            rw [bitSlice_getD (by omega), show s₁ + (i - s₁) = i by omega,
              getD_eq_getElem _ _ hi1]
          rw [hbi, hstT, getD_eq_getElem _ _ (by rw [encFin_length]; omega)]
          simp only [encH2State, st]
          rw [List.getElem_append_left (by simp [encFin_length]; omega),
            List.getElem_append_left (by simp [encFin_length]; omega),
            List.getElem_append_right (by rw [encFin_length]; omega)]
          congr 1; rw [encFin_length]
        · by_cases h2 : i < s₁ + sT + s₂
          · have hbi : b[i]'hi1 = (bitSlice b (s₁ + sT) s₂).getD (i - (s₁ + sT)) false := by
              rw [bitSlice_getD (by omega), show s₁ + sT + (i - (s₁ + sT)) = i by omega,
                getD_eq_getElem _ _ hi1]
            rw [hbi, hq₂, getD_eq_getElem _ _ (by rw [encFin_length]; omega)]
            have h12 : (encFin s₁ q₁ ++ encFin sT stT).length = s₁ + sT := by
              simp [encFin_length]
            simp only [encH2State, st]
            rw [List.getElem_append_left (by simp [encFin_length]; omega),
              List.getElem_append_right (by rw [h12]; omega)]
            congr 1; rw [h12]
          · have hdw_pos : 0 < dw := dmaSumWidth_pos (by have := q₂.isLt; omega)
            let off := i - (s₁ + sT + s₂)
            have hoff : off < xT * dw := by rw [hlen, hrawW] at hi1; omega
            have hylt : off / dw < xT := by rw [Nat.div_lt_iff_lt_mul hdw_pos]; omega
            let y : Fin xT := ⟨off / dw, hylt⟩
            let j := off % dw
            have hjlt : j < dw := Nat.mod_lt _ hdw_pos
            have hi_eq : s₁ + sT + s₂ + y.val * dw + j = i := by
              have := Nat.div_add_mod off dw
              have hcomm : y.val * dw = dw * (off / dw) := by simp only [y]; exact Nat.mul_comm _ _
              omega
            have hmul : (y.val + 1) * dw ≤ xT * dw :=
              Nat.mul_le_mul_right dw (Nat.succ_le_of_lt y.isLt)
            have hexp : (y.val + 1) * dw = y.val * dw + dw := by rw [Nat.add_mul, Nat.one_mul]
            have hbi : b[i]'hi1 =
                (bitSlice b (s₁ + sT + s₂ + y.val * dw) dw).getD j false := by
              rw [bitSlice_getD hjlt, hi_eq, getD_eq_getElem _ _ hi1]
            have hpre : (encFin s₁ q₁ ++ encFin sT stT ++ encFin s₂ q₂).length =
                s₁ + sT + s₂ := by
              simp [encFin_length]; omega
            have hflat_len : ((List.finRange xT).flatMap fun k => encDMASum (tbl k)).length =
                xT * dw := by
              rw [flatMap_const_length _ _ dw (fun _ _ => encDMASum_length _), List.length_finRange]
            have hgi : (encH2State inst st)[i]'hi2 = (encDMASum (tbl y)).getD j false := by
              have hsl := flatMap_slice_of_const_len (m := dw) (fun k => encDMASum (tbl k))
                (fun _ => encDMASum_length _) y
              have hidx : (encH2State inst st)[i]'hi2 =
                  ((List.finRange xT).flatMap fun k => encDMASum (tbl k))[y.val * dw + j]'(by
                    rw [hflat_len]; omega) := by
                simp only [encH2State, st]
                rw [List.getElem_append_right (by rw [hpre]; omega)]
                congr 1; rw [hpre]; omega
              rw [hidx, ← hsl, getD_eq_getElem _ _ (by
                simp only [List.length_take, List.length_drop, Nat.lt_min]
                exact ⟨hjlt, by rw [hflat_len]; omega⟩)]
              simp only [List.getElem_take, List.getElem_drop]
            rw [hbi, htbl y, hgi]
  · rintro ⟨st, rfl⟩
    simp only [h2Valid, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun y hy => ?_⟩
    · simp only [toRawTC_M1, rawDMA_numStates, encH2State, List.append_assoc]
      rw [bitSlice_append_left (by simp [encFin_length]),
        show bitSlice (encFin s₁ st.1) 0 s₁ = encFin s₁ st.1 by
          simpa [encFin_length] using bitSlice_self (a := encFin s₁ st.1)]
      exact isValidFin_encFin s₁ st.1
    · simp only [toRawTC_M1, toRawTC_T, rawDMA_numStates, rawNBT_numStates, encH2State,
        List.append_assoc]
      rw [bitSlice_append_right (by simp [encFin_length]), encFin_length, Nat.sub_self,
        bitSlice_append_left (by simp [encFin_length]),
        show bitSlice (encFin sT st.2.1) 0 sT = encFin sT st.2.1 by
          simpa [encFin_length] using bitSlice_self (a := encFin sT st.2.1)]
      exact isValidFin_encFin sT st.2.1
    · simp only [toRawTC_M1, toRawTC_T, toRawTC_M2, rawDMA_numStates, rawNBT_numStates, encH2State]
      have h12 : (encFin s₁ st.1 ++ encFin sT st.2.1).length = s₁ + sT := by simp [encFin_length]
      rw [List.append_assoc (encFin s₁ st.1 ++ encFin sT st.2.1),
        bitSlice_append_right (by omega), h12, Nat.sub_self,
        bitSlice_append_left (by simp [encFin_length]),
        show bitSlice (encFin s₂ st.2.2.1) 0 s₂ = encFin s₂ st.2.2.1 by
          simpa [encFin_length] using bitSlice_self (a := encFin s₂ st.2.2.1)]
      exact isValidFin_encFin s₂ st.2.2.1
    · have hy' : y < inst.T.numVars := hy
      have hv := h2GetVar_enc inst st ⟨y, hy'⟩
      rw [hv]
      exact (dmaSumValid_iff (encDMASum_length _)).mpr ⟨st.2.2.2 ⟨y, hy'⟩, rfl⟩

theorem h2IsInit_enc (inst : TypeCheckingInstance) (st : Half2State inst) :
    h2IsInit (toRawTC inst) (encH2State inst st) = true ↔
      st.1 = inst.M₁.init ∧ st.2.1 ∈ inst.T.init ∧ st.2.2.1 = inst.M₂.init ∧
        ∀ y, st.2.2.2 y = dmaSumNil inst.M₂.numStates := by
  simp only [h2IsInit, h2GetQ1_enc, h2GetST_enc, h2GetQ2_enc, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, ⟨tv, htv, hteq⟩⟩, h2⟩, htbl⟩
    change tv ∈ List.map Fin.val inst.T.init at htv
    rw [List.mem_map] at htv
    obtain ⟨t, ht, rfl⟩ := htv
    refine ⟨Fin.ext h1, ?_, Fin.ext h2, fun y => ?_⟩
    · have : st.2.1 = t := Fin.ext hteq.symm; rwa [this]
    · have hy := htbl y.val y.isLt
      rw [h2GetVar_enc inst st y, rawDMASumNil_eq_enc] at hy
      exact encDMASum_injective hy
  · rintro ⟨h1, ht, h2, htbl⟩
    refine ⟨⟨⟨congrArg Fin.val h1,
      ⟨st.2.1.val, List.mem_map.mpr ⟨st.2.1, ht, rfl⟩, rfl⟩⟩,
      congrArg Fin.val h2⟩, fun y hy => ?_⟩
    have hy' : y < inst.T.numVars := hy
    rw [h2GetVar_enc inst st ⟨y, hy'⟩, htbl ⟨y, hy'⟩, rawDMASumNil_eq_enc]
    rfl

private theorem h2TransVis_enc (inst : TypeCheckingInstance) (u : Half2State inst)
    (tr : Fin inst.T.numStates × Fin inst.inAlpha ×
      VarUpdate (Fin inst.T.numVars) (Fin inst.outAlpha) × Fin inst.T.numStates) :
    h2TransVis (toRawTC inst) (tr.1.val, tr.2.1.val, tr.2.2.2.val,
        (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym)
      (encH2State inst u) =
      (List.finRange inst.M₂.numStates).map
        ((evalDMASum inst.M₂ u.2.2.2 (tr.2.2.1 inst.T.outVar).tail).2 u.2.2.1) := by
  simp only [h2TransVis, h2GetTbl_enc, h2GetQ2_enc]
  change bitSlice (rawEvalDMASum (rawDMA inst.M₂)
      ((List.finRange inst.T.numVars).flatMap fun y => encDMASum (u.2.2.2 y))
      (((List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym).getD
        inst.T.outVar.val []).tail)
    (inst.M₂.numStates * inst.M₂.numStates + u.2.2.1.val * inst.M₂.numStates) inst.M₂.numStates = _
  have hget : (List.map (fun y => List.map rawSym (tr.2.2.1 y))
      (List.finRange inst.T.numVars)).getD inst.T.outVar.val [] =
      List.map rawSym (tr.2.2.1 inst.T.outVar) := by
    rw [getD_eq_getElem _ _ (by simp [inst.T.outVar.isLt])]; simp
  rw [hget, ← List.map_tail, rawEvalDMASum_eq_enc]
  set s₂ := inst.M₂.numStates
  set g : DMASum s₂ := evalDMASum inst.M₂ u.2.2.2 (tr.2.2.1 inst.T.outVar).tail
  change bitSlice (encDMASum g) (s₂ * s₂ + u.2.2.1.val * s₂) s₂ =
    (List.finRange s₂).map (g.2 u.2.2.1)
  exact bitSlice_encDMASum_vis g u.2.2.1

private theorem h2TransMatches_enc (inst : TypeCheckingInstance) (u v : Half2State inst)
    (tr : Fin inst.T.numStates × Fin inst.inAlpha ×
      VarUpdate (Fin inst.T.numVars) (Fin inst.outAlpha) × Fin inst.T.numStates) :
    h2TransMatches (toRawTC inst) (tr.1.val, tr.2.1.val, tr.2.2.2.val,
        (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym)
      (encH2State inst u) (encH2State inst v) = true ↔
      tr.1 = u.2.1 ∧ tr.2.2.2 = v.2.1 ∧ v.1 = inst.M₁.trans u.1 tr.2.1 ∧
      v.2.2.1 = (evalDMASum inst.M₂ u.2.2.2 (tr.2.2.1 inst.T.outVar).tail).1 u.2.2.1 ∧
      ∀ y, v.2.2.2 y = evalDMASum inst.M₂ u.2.2.2 (tr.2.2.1 y) := by
  have hget : ∀ y : Fin inst.T.numVars,
      (List.map (fun y => List.map rawSym (tr.2.2.1 y))
        (List.finRange inst.T.numVars)).getD y.val [] =
        List.map rawSym (tr.2.2.1 y) := fun y => by
    rw [getD_eq_getElem _ _ (by simp [y.isLt])]; simp
  simp only [h2TransMatches, h2GetTbl_enc, h2GetST_enc, h2GetQ1_enc, h2GetQ2_enc,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  change ((((tr.1.val = u.2.1.val ∧ tr.2.2.2.val = v.2.1.val) ∧
      v.1.val = rawDMATrans (rawDMA inst.M₁) u.1.val tr.2.1.val) ∧
      v.2.2.1.val = dmaSumGetEnd inst.M₂.numStates
        (rawEvalDMASum (rawDMA inst.M₂)
          ((List.finRange inst.T.numVars).flatMap fun y => encDMASum (u.2.2.2 y))
          ((List.map (fun y => List.map rawSym (tr.2.2.1 y))
            (List.finRange inst.T.numVars)).getD inst.T.outVar.val []).tail)
        u.2.2.1.val) ∧
      ∀ y < inst.T.numVars,
        h2GetVar (toRawTC inst) (encH2State inst v) y =
          rawEvalDMASum (rawDMA inst.M₂)
            ((List.finRange inst.T.numVars).flatMap fun y => encDMASum (u.2.2.2 y))
            ((List.map (fun y => List.map rawSym (tr.2.2.1 y))
              (List.finRange inst.T.numVars)).getD y [])) ↔ _
  rw [hget inst.T.outVar, ← List.map_tail, rawEvalDMASum_eq_enc, dmaSumGetEnd_enc,
    rawDMATrans_rawDMA]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext h4, fun y => ?_⟩
    have hy := h5 y.val y.isLt
    rw [h2GetVar_enc inst v y, hget y, rawEvalDMASum_eq_enc] at hy
    exact encDMASum_injective hy
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨congrArg Fin.val h1, congrArg Fin.val h2⟩, congrArg Fin.val h3⟩,
      congrArg Fin.val h4⟩, fun y hy => ?_⟩
    rw [h2GetVar_enc inst v ⟨y, hy⟩, hget ⟨y, hy⟩, rawEvalDMASum_eq_enc, h5 ⟨y, hy⟩]

theorem h2HasStepWith_enc (inst : TypeCheckingInstance) (u v : Half2State inst)
    (vs : List Bool) (hvs_len : vs.length = inst.M₂.numStates) :
    h2HasStepWith (toRawTC inst) (encH2State inst u) (encH2State inst v) vs = true ↔
      ∃ c : Fin inst.inAlpha, Half2StepWith inst u c v (fun r => vs.getD r.val false) := by
  have hvu := (h2Valid_iff inst (encH2State_length inst u)).mpr ⟨u, rfl⟩
  have hvv := (h2Valid_iff inst (encH2State_length inst v)).mpr ⟨v, rfl⟩
  simp only [h2HasStepWith, hvu, hvv, Bool.true_and]
  change (List.map (fun tr => (tr.1.val, tr.2.1.val, tr.2.2.2.val,
      (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym)) inst.T.trans).any
      (fun tr => h2TransMatches (toRawTC inst) tr (encH2State inst u) (encH2State inst v) &&
        (vs == h2TransVis (toRawTC inst) tr (encH2State inst u))) = true ↔ _
  simp only [List.any_map, List.any_eq_true, Function.comp_def, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨s, c, uT, s'⟩, hmem, hm, hvs⟩
    rw [h2TransMatches_enc] at hm
    rcases hm with ⟨hs, hs', hq1, hq2, htbl⟩
    subst hs hs'
    rw [h2TransVis_enc] at hvs
    refine ⟨c, hq1, uT, hmem, hq2, htbl, funext fun r => ?_⟩
    rw [hvs, getD_eq_getElem _ _ (by simp [r.isLt])]
    simp
  · rintro ⟨c, hq1, uT, hmem, hq2, htbl, hvs⟩
    refine ⟨(u.2.1, c, uT, v.2.1), hmem, ?_, ?_⟩
    · rw [h2TransMatches_enc]; exact ⟨rfl, rfl, hq1, hq2, htbl⟩
    · rw [h2TransVis_enc]
      refine List.ext_getElem (by simp [hvs_len]) fun r hr1 hr2 => ?_
      have hr : r < inst.M₂.numStates := by omega
      have h1 : vs[r]'hr1 = vs.getD r false := (getD_eq_getElem _ _ hr1).symm
      rw [h1, show vs.getD r false = (fun q : Fin inst.M₂.numStates => vs.getD q.val false) ⟨r, hr⟩
        from rfl, hvs]
      simp

private theorem h2HasStep_enc (inst : TypeCheckingInstance) (u v : Half2State inst) :
    h2HasStep (toRawTC inst) (encH2State inst u) (encH2State inst v) = true ↔
      ∃ (c : Fin inst.inAlpha) (vs : Fin inst.M₂.numStates → Bool),
        Half2StepWith inst u c v vs := by
  have hvu := (h2Valid_iff inst (encH2State_length inst u)).mpr ⟨u, rfl⟩
  have hvv := (h2Valid_iff inst (encH2State_length inst v)).mpr ⟨v, rfl⟩
  simp only [h2HasStep, hvu, hvv, Bool.true_and]
  change (List.map (fun tr => (tr.1.val, tr.2.1.val, tr.2.2.2.val,
      (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym)) inst.T.trans).any
      (fun tr =>
        h2TransMatches (toRawTC inst) tr (encH2State inst u) (encH2State inst v)) = true ↔ _
  simp only [List.any_map, List.any_eq_true, Function.comp_def]
  constructor
  · rintro ⟨⟨s, c, uT, s'⟩, hmem, hm⟩
    rw [h2TransMatches_enc] at hm
    rcases hm with ⟨hs, hs', hq1, hq2, htbl⟩
    subst hs hs'
    exact ⟨c, _, hq1, uT, hmem, hq2, htbl, rfl⟩
  · rintro ⟨c, vs, hq1, uT, hmem, hq2, htbl, _⟩
    refine ⟨(u.2.1, c, uT, v.2.1), hmem, ?_⟩
    rw [h2TransMatches_enc]; exact ⟨rfl, rfl, hq1, hq2, htbl⟩

/-! ### Exact Savitch Equivalences for Half 2 Stem and Cycle Graphs -/

/-- Exact equivalence of Savitch stem reachability with finite `Half2StepWith` runs. -/
theorem h2_stem_iff (inst : TypeCheckingInstance) (s₀ anchor : Half2State inst) :
    savitch (h2HasStep (toRawTC inst)) (h2StateWidth (toRawTC inst)) (h2StateWidth (toRawTC inst))
        (encH2State inst s₀) (encH2State inst anchor) = true ↔
      ∃ (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half2State inst),
        ρ₁ 0 = s₀ ∧ ρ₁ (Fin.last u₁.length) = anchor ∧
        ∀ i : Fin u₁.length, ∃ vs, Half2StepWith inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) vs := by
  rw [savitch_iff_reflTransGen (encH2State_length inst s₀) (encH2State_length inst anchor)]
  constructor
  · intro hreach
    have hgen : ∀ b, Relation.ReflTransGen
        (fun a b => a.length = h2StateWidth (toRawTC inst) ∧
          b.length = h2StateWidth (toRawTC inst) ∧ h2HasStep (toRawTC inst) a b = true)
        (encH2State inst s₀) b →
        ∀ st : Half2State inst, b = encH2State inst st →
          ∃ (u₁ : List (Fin inst.inAlpha)) (ρ₁ : Fin (u₁.length + 1) → Half2State inst),
            ρ₁ 0 = s₀ ∧ ρ₁ (Fin.last u₁.length) = st ∧
            ∀ i : Fin u₁.length, ∃ vs, Half2StepWith inst (ρ₁ i.castSucc) u₁[i] (ρ₁ i.succ) vs := by
      intro b hb
      induction hb with
      | refl =>
        intro st hst
        have heq : s₀ = st := encH2State_injective inst hst
        subst heq
        exact ⟨[], fun _ => s₀, rfl, rfl, fun i => Fin.elim0 i⟩
      | @tail mid b' _ hstep ih =>
        intro st hst
        subst hst
        have hmid_val : h2Valid (toRawTC inst) mid = true := by
          have := hstep.2.2
          simp only [h2HasStep, Bool.and_eq_true] at this
          exact this.1.1
        obtain ⟨midSt, rfl⟩ := (h2Valid_iff inst hstep.1).mp hmid_val
        obtain ⟨u₁, ρ₁, h0, hlast, hst1⟩ := ih midSt rfl
        obtain ⟨c, vs, hc⟩ := (h2HasStep_enc inst midSt st).mp hstep.2.2
        refine ⟨u₁ ++ [c], fun i =>
          if h : i.val ≤ u₁.length then ρ₁ ⟨i.val, by omega⟩ else st,
          by simp [h0], by simp, fun i => ?_⟩
        by_cases hi : i.val < u₁.length
        · have h1 : i.val ≤ u₁.length := by omega
          have h2 : i.val + 1 ≤ u₁.length := by omega
          simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
          change ∃ vs', Half2StepWith inst (ρ₁ ⟨i.val, by omega⟩) (u₁ ++ [c])[i.val]
            (ρ₁ ⟨i.val + 1, by omega⟩) vs'
          rw [List.getElem_append_left hi]
          exact hst1 ⟨i.val, hi⟩
        · have hieq : i.val = u₁.length := by have := i.isLt; simp at this; omega
          simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
            Nat.not_succ_le_self]
          change ∃ vs', Half2StepWith inst (ρ₁ ⟨u₁.length, _⟩) (u₁ ++ [c])[i.val] st vs'
          have hget_c : (u₁ ++ [c])[i.val]'(by have := i.isLt; exact this) = c := by
            rw [List.getElem_append_right (by omega)]; simp [hieq]
          rw [hget_c]
          have hlast' : (⟨u₁.length, Nat.lt_succ_self _⟩ : Fin (u₁.length + 1)) =
              Fin.last u₁.length := rfl
          rw [hlast', hlast]; exact ⟨vs, hc⟩
    exact hgen _ hreach anchor rfl
  · rintro ⟨u₁, ρ₁, h0, hlast, hst⟩
    suffices ∀ (k : ℕ) (hk : k ≤ u₁.length),
        Relation.ReflTransGen
          (fun a b => a.length = h2StateWidth (toRawTC inst) ∧
            b.length = h2StateWidth (toRawTC inst) ∧ h2HasStep (toRawTC inst) a b = true)
          (encH2State inst s₀) (encH2State inst (ρ₁ ⟨k, by omega⟩)) by
      have h := this u₁.length le_rfl
      have hcast : (⟨u₁.length, Nat.lt_succ_self _⟩ : Fin (u₁.length + 1)) =
          Fin.last u₁.length := rfl
      rwa [hcast, hlast] at h
    intro k hk
    induction k with
    | zero =>
      have : (⟨0, by omega⟩ : Fin (u₁.length + 1)) = 0 := rfl
      rw [this, h0]
    | succ k ih =>
      obtain ⟨vs, hvs⟩ := hst ⟨k, by omega⟩
      refine Relation.ReflTransGen.tail (ih (by omega))
        ⟨encH2State_length inst _, encH2State_length inst _,
          (h2HasStep_enc inst _ _).mpr ⟨u₁[k]'(by omega), vs, hvs⟩⟩

/-- Exact equivalence of Savitch cycle reachability with `M₁`/`T`/`M₂`-tracking runs. -/
theorem h2_cycle_iff (inst : TypeCheckingInstance) (next anchor : Half2State inst)
    (s1₀ s1 : List Bool) (st₀ st : Bool) (s2₀ s2 : List Bool)
    (hs1₀ : s1₀.length = inst.M₁.numStates) (hs1 : s1.length = inst.M₁.numStates)
    (hs2₀ : s2₀.length = inst.M₂.numStates) (hs2 : s2.length = inst.M₂.numStates) :
    savitch (h2CycleEdge (toRawTC inst))
        (h2StateWidth (toRawTC inst) + inst.M₁.numStates + 1 + inst.M₂.numStates)
        (h2StateWidth (toRawTC inst) + inst.M₁.numStates + 1 + inst.M₂.numStates)
        (encH2State inst next ++ s1₀ ++ [st₀] ++ s2₀)
        (encH2State inst anchor ++ s1 ++ [st] ++ s2) = true ↔
      ∃ (u : List (Fin inst.inAlpha)) (ρ : Fin (u.length + 1) → Half2State inst)
        (vis : Fin u.length → Fin inst.M₂.numStates → Bool),
        ρ 0 = next ∧ ρ (Fin.last u.length) = anchor ∧
        (∀ i : Fin u.length, Half2StepWith inst (ρ i.castSucc) u[i] (ρ i.succ) (vis i)) ∧
        (∀ r : Fin inst.M₁.numStates, s1.getD r.val false =
          (s1₀.getD r.val false ||
            (List.finRange u.length).any fun i => decide ((ρ i.castSucc).1 = r))) ∧
        (st = (st₀ || (List.finRange u.length).any fun i =>
          decide ((ρ i.castSucc).2.1 ∈ inst.T.accept))) ∧
        (∀ r : Fin inst.M₂.numStates, s2.getD r.val false =
          (s2₀.getD r.val false || (List.finRange u.length).any fun i => vis i r)) := by
  set raw := toRawTC inst
  set h2W := h2StateWidth raw
  set m₁ := inst.M₁.numStates
  set m₂ := inst.M₂.numStates
  set totW := h2W + m₁ + 1 + m₂
  have hm1_raw : raw.2.2.1.1 = m₁ := rfl
  have hm2_raw : raw.2.2.2.2.1 = m₂ := rfl
  have hpack_len : ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (b : List Bool),
      a.length = m₁ → b.length = m₂ → (encH2State inst x ++ a ++ [t] ++ b).length = totW :=
    fun x a t b ha hb => by simp [encH2State_length, ha, hb, h2W, raw, totW]; omega
  have hslice_st : ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (b : List Bool),
      bitSlice (encH2State inst x ++ a ++ [t] ++ b) 0 h2W = encH2State inst x := fun x a t b => by
    rw [List.append_assoc, List.append_assoc,
      bitSlice_append_left (by simp [encH2State_length, h2W, raw])]
    simpa [encH2State_length, h2W, raw] using bitSlice_self (a := encH2State inst x)
  have hslice_s1 : ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (b : List Bool),
      a.length = m₁ →
      bitSlice (encH2State inst x ++ a ++ [t] ++ b) h2W m₁ = a := fun x a t b ha => by
    rw [List.append_assoc, List.append_assoc,
      bitSlice_append_right (by simp [encH2State_length, h2W, raw]),
      encH2State_length, Nat.sub_self, bitSlice_append_left (by omega)]
    simpa [ha] using bitSlice_self (a := a)
  have hslice_t : ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (b : List Bool),
      a.length = m₁ →
      (encH2State inst x ++ a ++ [t] ++ b).getD (h2W + m₁) false = t := fun x a t b ha => by
    have hpre : (encH2State inst x ++ a).length = h2W + m₁ := by
      simp [encH2State_length, ha, h2W, raw]
    have hlt : h2W + m₁ < (encH2State inst x ++ a ++ ([t] ++ b)).length := by
      rw [List.length_append, hpre]; simp
    have hsub : h2W + m₁ - (encH2State inst x ++ a).length = 0 := by omega
    rw [List.append_assoc (encH2State inst x ++ a),
      getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
    simp only [hsub]
    rfl
  have hslice_s2 : ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (b : List Bool),
      a.length = m₁ → b.length = m₂ →
      bitSlice (encH2State inst x ++ a ++ [t] ++ b) (h2W + m₁ + 1) m₂ = b :=
    fun x a t b ha hb => by
      have hpre : (encH2State inst x ++ a ++ [t]).length = h2W + m₁ + 1 := by
        simp [encH2State_length, ha, h2W, raw]; omega
      rw [bitSlice_append_right (by omega), hpre, Nat.sub_self]
      simpa [hb] using bitSlice_self (a := b)
  rw [savitch_iff_reflTransGen (hpack_len _ _ _ _ hs1₀ hs2₀) (hpack_len _ _ _ _ hs1 hs2)]
  constructor
  · intro hreach
    have hgen : ∀ b, Relation.ReflTransGen
        (fun a b => a.length = totW ∧ b.length = totW ∧ h2CycleEdge raw a b = true)
        (encH2State inst next ++ s1₀ ++ [st₀] ++ s2₀) b →
        ∀ (x : Half2State inst) (a : List Bool) (t : Bool) (d : List Bool),
          a.length = m₁ → d.length = m₂ → b = encH2State inst x ++ a ++ [t] ++ d →
          ∃ (u : List (Fin inst.inAlpha)) (ρ : Fin (u.length + 1) → Half2State inst)
            (vis : Fin u.length → Fin m₂ → Bool),
            ρ 0 = next ∧ ρ (Fin.last u.length) = x ∧
            (∀ i : Fin u.length, Half2StepWith inst (ρ i.castSucc) u[i] (ρ i.succ) (vis i)) ∧
            (∀ r : Fin m₁, a.getD r.val false =
              (s1₀.getD r.val false ||
                (List.finRange u.length).any fun i => decide ((ρ i.castSucc).1 = r))) ∧
            (t = (st₀ || (List.finRange u.length).any
              fun i => decide ((ρ i.castSucc).2.1 ∈ inst.T.accept))) ∧
            (∀ r : Fin m₂, d.getD r.val false =
              (s2₀.getD r.val false || (List.finRange u.length).any fun i => vis i r)) := by
      intro b hb
      induction hb with
      | refl =>
        intro x a t d ha hd heq
        have hx : next = x := encH2State_injective inst (by
          have := congrArg (fun l => bitSlice l 0 h2W) heq
          rwa [hslice_st, hslice_st] at this)
        have ha_eq : s1₀ = a := by
          have := congrArg (fun l => bitSlice l h2W m₁) heq
          rwa [hslice_s1 _ _ _ _ hs1₀, hslice_s1 _ _ _ _ ha] at this
        have ht_eq : st₀ = t := by
          have := congrArg (fun l => l.getD (h2W + m₁) false) heq
          rwa [hslice_t _ _ _ _ hs1₀, hslice_t _ _ _ _ ha] at this
        have hd_eq : s2₀ = d := by
          have := congrArg (fun l => bitSlice l (h2W + m₁ + 1) m₂) heq
          rwa [hslice_s2 _ _ _ _ hs1₀ hs2₀, hslice_s2 _ _ _ _ ha hd] at this
        subst hx ha_eq ht_eq hd_eq
        exact ⟨[], fun _ => next, fun i => Fin.elim0 i, rfl, rfl, fun i => Fin.elim0 i,
          fun _ => by simp, by simp, fun _ => by simp⟩
      | @tail mid b' _ hstep ih =>
        intro x a t d ha hd hb'
        subst hb'
        have hedge := hstep.2.2
        simp only [h2CycleEdge, hm1_raw, hm2_raw, Bool.and_eq_true] at hedge
        rcases hedge with ⟨⟨hmidV, _⟩, htr_any⟩
        have hmid_st_len : (bitSlice mid 0 h2W).length = h2W :=
          bitSlice_length_of_le (by rw [hstep.1]; omega)
        have hmid_s1_len : (bitSlice mid h2W m₁).length = m₁ :=
          bitSlice_length_of_le (by rw [hstep.1]; omega)
        have hmid_s2_len : (bitSlice mid (h2W + m₁ + 1) m₂).length = m₂ :=
          bitSlice_length_of_le (by rw [hstep.1])
        obtain ⟨midSt, hmidSt⟩ := (h2Valid_iff inst hmid_st_len).mp hmidV
        let midS1 := bitSlice mid h2W m₁
        let midT := mid.getD (h2W + m₁) false
        let midS2 := bitSlice mid (h2W + m₁ + 1) m₂
        have hmid_eq : mid = encH2State inst midSt ++ midS1 ++ [midT] ++ midS2 := by
          have hmst : (encH2State inst midSt).length = h2W := encH2State_length inst midSt
          have hms1 : midS1.length = m₁ := hmid_s1_len
          have hms2 : midS2.length = m₂ := hmid_s2_len
          apply List.ext_getElem
          · rw [hstep.1, hpack_len _ _ _ _ hmid_s1_len hmid_s2_len]
          · intro i hi1 hi2
            by_cases h1 : i < h2W
            · have hlhs : mid[i]'hi1 = (bitSlice mid 0 h2W).getD i false := by
                rw [bitSlice_getD h1, Nat.zero_add, getD_eq_getElem _ _ hi1]
              rw [hlhs, hmidSt, getD_eq_getElem _ _ (by rw [hmst]; exact h1)]
              rw [List.getElem_append_left (by simp only [List.length_append,
                    List.length_singleton, hmst, hms1]; omega),
                List.getElem_append_left (by simp only [List.length_append, hmst, hms1]; omega),
                List.getElem_append_left (by rw [hmst]; exact h1)]
            · by_cases h2 : i < h2W + m₁
              · have hlhs : mid[i]'hi1 = midS1.getD (i - h2W) false := by
                  rw [bitSlice_getD (by omega), show h2W + (i - h2W) = i by omega,
                    getD_eq_getElem _ _ hi1]
                rw [hlhs, getD_eq_getElem _ _ (by rw [hms1]; omega)]
                rw [List.getElem_append_left (by simp only [List.length_append,
                      List.length_singleton, hmst, hms1]; omega),
                  List.getElem_append_left (by simp only [List.length_append, hmst, hms1]; omega),
                  List.getElem_append_right (by rw [hmst]; omega)]
                congr 1; rw [hmst]
              · by_cases h3 : i = h2W + m₁
                · subst h3
                  have hgt := hslice_t midSt midS1 midT midS2 hmid_s1_len
                  rw [getD_eq_getElem _ _ hi2] at hgt
                  rw [hgt]
                  exact (getD_eq_getElem _ _ hi1).symm
                · have hpre : (encH2State inst midSt ++ midS1 ++ [midT]).length =
                      h2W + m₁ + 1 := by
                    simp only [List.length_append, List.length_singleton, hmst, hms1]
                  have hlhs : mid[i]'hi1 = midS2.getD (i - (h2W + m₁ + 1)) false := by
                    rw [bitSlice_getD (by rw [hstep.1] at hi1; omega),
                      show h2W + m₁ + 1 + (i - (h2W + m₁ + 1)) = i by omega,
                      getD_eq_getElem _ _ hi1]
                  rw [hlhs, getD_eq_getElem _ _ (by rw [hms2]; rw [hstep.1] at hi1; omega),
                    List.getElem_append_right (by omega)]
                  congr 1; rw [hpre]
        obtain ⟨u, ρ, vis, h0, hlast, hst_u, hs1_u, ht_u, hs2_u⟩ :=
          ih midSt midS1 midT midS2 hmid_s1_len hmid_s2_len hmid_eq
        rw [hmidSt, hslice_st, hslice_s1 _ _ _ _ ha, hslice_t _ _ _ _ ha,
          hslice_s2 _ _ _ _ ha hd, h2GetQ1_enc, h2GetST_enc] at htr_any
        change (List.map (fun tr => (tr.1.val, tr.2.1.val, tr.2.2.2.val,
            (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym))
          inst.T.trans).any _ = true at htr_any
        simp only [List.any_map, List.any_eq_true, Function.comp_def,
          Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at htr_any
        obtain ⟨⟨s, c, uT, s'⟩, hmem, ⟨⟨⟨hm, hs1_upd⟩, ht_upd⟩, hs2_upd⟩⟩ := htr_any
        rw [h2TransMatches_enc] at hm
        rcases hm with ⟨hs, hs', hq1, hq2, htbl⟩
        subst hs hs'
        have hstep_new : Half2StepWith inst midSt c x
            ((evalDMASum inst.M₂ midSt.2.2.2 (uT inst.T.outVar).tail).2 midSt.2.2.1) :=
          ⟨hq1, uT, hmem, hq2, htbl, rfl⟩
        let visNew : Fin (u ++ [c]).length → Fin m₂ → Bool := fun i =>
          if hi : i.val < u.length then vis ⟨i.val, hi⟩
          else (evalDMASum inst.M₂ midSt.2.2.2 (uT inst.T.outVar).tail).2 midSt.2.2.1
        refine ⟨u ++ [c], fun i =>
          if h : i.val ≤ u.length then ρ ⟨i.val, by omega⟩ else x, visNew,
          by simp [h0], by simp, fun i => ?_, fun r => ?_, ?_, fun r => ?_⟩
        · by_cases hi : i.val < u.length
          · have h1 : i.val ≤ u.length := by omega
            have h2 : i.val + 1 ≤ u.length := by omega
            simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2, visNew, hi]
            change Half2StepWith inst (ρ ⟨i.val, by omega⟩) (u ++ [c])[i.val]
              (ρ ⟨i.val + 1, by omega⟩) (vis ⟨i.val, hi⟩)
            rw [List.getElem_append_left hi]
            exact hst_u ⟨i.val, hi⟩
          · have hieq : i.val = u.length := by have := i.isLt; simp at this; omega
            simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
              Nat.not_succ_le_self, visNew, lt_irrefl]
            change Half2StepWith inst (ρ ⟨u.length, _⟩) (u ++ [c])[i.val] x _
            have hget_c : (u ++ [c])[i.val]'(by have := i.isLt; exact this) = c := by
              rw [List.getElem_append_right (by omega)]; simp [hieq]
            rw [hget_c]
            have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                Fin.last u.length := rfl
            rw [hlast', hlast]; exact hstep_new
        · have hr := hs1_upd r.val r.isLt
          change a.getD r.val false = (midS1.getD r.val false || (r.val == midSt.1.val)) at hr
          rw [hr, hs1_u r, Bool.or_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro (⟨i, hi⟩ | hrmid)
            · refine ⟨⟨i.val, by simp⟩, ?_⟩
              simp only [Fin.val_castSucc, Nat.le_of_lt i.isLt, ↓reduceDIte]
              exact hi
            · refine ⟨⟨u.length, by simp⟩, ?_⟩
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              simpa [hlast', hlast] using (Fin.ext hrmid).symm
          · rintro ⟨i, hi⟩
            by_cases hlt : i.val < u.length
            · left; simp only [Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceDIte] at hi
              exact ⟨⟨i.val, hlt⟩, hi⟩
            · right
              have hieq : i.val = u.length := by have := i.isLt; simp at this; omega
              simp only [Fin.val_castSucc, hieq, le_refl, ↓reduceDIte] at hi
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              rw [hlast', hlast] at hi; exact congrArg Fin.val hi.symm
        · have hacc_eq : ((List.map Fin.val inst.T.accept).any (· == midSt.2.1.val)) =
              decide (midSt.2.1 ∈ inst.T.accept) :=
            Bool.eq_iff_iff.mpr (by simp [Fin.val_inj])
          change t = (midT || (List.map Fin.val inst.T.accept).any (· == midSt.2.1.val)) at ht_upd
          rw [ht_upd, hacc_eq, ht_u, Bool.or_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
            decide_eq_true_eq]
          constructor
          · rintro (⟨i, hi⟩ | hmid)
            · refine ⟨⟨i.val, by simp⟩, ?_⟩
              simp only [Fin.val_castSucc, Nat.le_of_lt i.isLt, ↓reduceDIte]
              exact hi
            · refine ⟨⟨u.length, by simp⟩, ?_⟩
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              simpa [hlast', hlast] using hmid
          · rintro ⟨i, hi⟩
            by_cases hlt : i.val < u.length
            · left; simp only [Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceDIte] at hi
              exact ⟨⟨i.val, hlt⟩, hi⟩
            · right
              have hieq : i.val = u.length := by have := i.isLt; simp at this; omega
              simp only [Fin.val_castSucc, hieq, le_refl, ↓reduceDIte] at hi
              have hlast' : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := rfl
              rw [hlast', hlast] at hi; exact hi
        · have hr := hs2_upd r.val r.isLt
          have hr2 : r.val < inst.M₂.numStates := r.isLt
          have htv := h2TransVis_enc inst midSt (midSt.2.1, c, uT, x.2.1)
          change d.getD r.val false = (midS2.getD r.val false ||
            (h2TransVis (toRawTC inst) _ (encH2State inst midSt)).getD r.val false) at hr
          have htv_get : (h2TransVis (toRawTC inst)
              (midSt.2.1.val, c.val, x.2.1.val,
                (List.finRange inst.T.numVars).map fun y => (uT y).map rawSym)
              (encH2State inst midSt)).getD r.val false =
              (evalDMASum inst.M₂ midSt.2.2.2 (uT inst.T.outVar).tail).2 midSt.2.2.1 r := by
            rw [htv, getD_eq_getElem _ _ (by simp [hr2])]
            simp only [List.getElem_map, List.getElem_finRange]
            rfl
          rw [htv_get] at hr
          rw [hr, hs2_u r, Bool.or_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
          constructor
          · rintro (⟨i, hi⟩ | hrmid)
            · exact ⟨⟨i.val, by simp⟩, by simp only [visNew, i.isLt, ↓reduceDIte]; exact hi⟩
            · exact ⟨⟨u.length, by simp⟩, by
                simp only [visNew, lt_irrefl, ↓reduceDIte]; exact hrmid⟩
          · rintro ⟨i, hi⟩
            by_cases hlt : i.val < u.length
            · left; simp only [visNew, hlt, ↓reduceDIte] at hi; exact ⟨⟨i.val, hlt⟩, hi⟩
            · right; simp only [visNew, hlt, ↓reduceDIte] at hi; exact hi
    exact hgen _ hreach anchor s1 st s2 hs1 hs2 rfl
  · rintro ⟨u, ρ, vis, h0, hlast, hst, hs1_eq, ht_eq, hs2_eq⟩
    let s1At (k : ℕ) (hk : k ≤ u.length) : List Bool :=
      (List.range m₁).map fun r =>
        s1₀.getD r false ||
          (List.range k).any fun i =>
            if hi : i < u.length then (ρ ⟨i, by omega⟩).1.val == r else false
    let tAt (k : ℕ) (hk : k ≤ u.length) : Bool :=
      st₀ || (List.range k).any fun i =>
        if hi : i < u.length then decide ((ρ ⟨i, by omega⟩).2.1 ∈ inst.T.accept) else false
    let s2At (k : ℕ) (hk : k ≤ u.length) : List Bool :=
      (List.range m₂).map fun r =>
        s2₀.getD r false ||
          (List.range k).any fun i =>
            if hi : i < u.length then
              if hr : r < m₂ then vis ⟨i, hi⟩ ⟨r, hr⟩ else false
            else false
    have hs1At_len : ∀ k hk, (s1At k hk).length = m₁ := fun _ _ => by simp [s1At]
    have hs2At_len : ∀ k hk, (s2At k hk).length = m₂ := fun _ _ => by simp [s2At]
    suffices ∀ (k : ℕ) (hk : k ≤ u.length),
        Relation.ReflTransGen
          (fun a b => a.length = totW ∧ b.length = totW ∧ h2CycleEdge raw a b = true)
          (encH2State inst next ++ s1₀ ++ [st₀] ++ s2₀)
          (encH2State inst (ρ ⟨k, by omega⟩) ++ s1At k hk ++ [tAt k hk] ++ s2At k hk) by
      have h := this u.length le_rfl
      have hcast : (⟨u.length, Nat.lt_succ_self _⟩ : Fin (u.length + 1)) =
          Fin.last u.length := rfl
      have hs1_last : s1At u.length le_rfl = s1 := by
        refine List.ext_getElem (by rw [hs1At_len _ le_rfl, hs1]) fun r hr1 hr2 => ?_
        have hr : r < m₁ := by omega
        have h1 : s1[r]'hr2 = s1.getD r false := (getD_eq_getElem _ _ hr2).symm
        rw [h1, hs1_eq ⟨r, hr⟩]
        simp only [s1At, List.getElem_map, List.getElem_range]
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩; simp only [hi, ↓reduceDIte, beq_iff_eq] at heq
          exact ⟨⟨i, hi⟩, Fin.ext heq⟩
        · rintro ⟨i, hi⟩
          exact ⟨i.val, i.isLt, by
            simp only [i.isLt, ↓reduceDIte, beq_iff_eq]; exact congrArg Fin.val hi⟩
      have ht_last : tAt u.length le_rfl = st := by
        rw [ht_eq]; simp only [tAt]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩; simp only [hi, ↓reduceDIte, decide_eq_true_eq] at heq
          exact ⟨⟨i, hi⟩, heq⟩
        · rintro ⟨i, hi⟩
          exact ⟨i.val, i.isLt, by simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq]; exact hi⟩
      have hs2_last : s2At u.length le_rfl = s2 := by
        refine List.ext_getElem (by rw [hs2At_len _ le_rfl, hs2]) fun r hr1 hr2 => ?_
        have hr : r < m₂ := by omega
        have h1 : s2[r]'hr2 = s2.getD r false := (getD_eq_getElem _ _ hr2).symm
        rw [h1, hs2_eq ⟨r, hr⟩]
        simp only [s2At, List.getElem_map, List.getElem_range]
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and]
        constructor
        · rintro ⟨i, hi, heq⟩; simp only [hi, hr, ↓reduceDIte] at heq; exact ⟨⟨i, hi⟩, heq⟩
        · rintro ⟨i, hi⟩
          exact ⟨i.val, i.isLt, by simp only [i.isLt, hr, ↓reduceDIte]; exact hi⟩
      rwa [hcast, hlast, hs1_last, ht_last, hs2_last] at h
    intro k hk
    induction k with
    | zero =>
      have h0eq : (⟨0, by omega⟩ : Fin (u.length + 1)) = 0 := rfl
      have h1 : s1At 0 hk = s1₀ :=
        List.ext_getElem (by rw [hs1At_len 0 hk, hs1₀]) fun r _ hr2 => by
          simp only [s1At, List.getElem_map, List.getElem_range, List.range_zero, List.any_nil,
            Bool.or_false]
          exact getD_eq_getElem _ _ hr2
      have h2 : tAt 0 hk = st₀ := by simp [tAt]
      have h3 : s2At 0 hk = s2₀ :=
        List.ext_getElem (by rw [hs2At_len 0 hk, hs2₀]) fun r _ hr2 => by
          simp only [s2At, List.getElem_map, List.getElem_range, List.range_zero, List.any_nil,
            Bool.or_false]
          exact getD_eq_getElem _ _ hr2
      rw [h0eq, h0, h1, h2, h3]
    | succ k ih =>
      obtain ⟨hq1, uT, hmem, hq2, htbl, hvis_k⟩ := hst ⟨k, by omega⟩
      refine Relation.ReflTransGen.tail (ih (by omega))
        ⟨hpack_len _ _ _ _ (hs1At_len _ (by omega)) (hs2At_len _ (by omega)),
         hpack_len _ _ _ _ (hs1At_len _ hk) (hs2At_len _ hk), ?_⟩
      unfold h2CycleEdge
      dsimp only
      rw [hm1_raw, hm2_raw]
      have hh2W : h2StateWidth raw = h2W := rfl
      rw [hh2W, hslice_st, hslice_st,
        hslice_s1 _ _ _ _ (hs1At_len (k + 1) hk), hslice_s1 _ _ _ _ (hs1At_len k (by omega)),
        hslice_t _ _ _ _ (hs1At_len (k + 1) hk), hslice_t _ _ _ _ (hs1At_len k (by omega)),
        hslice_s2 _ _ _ _ (hs1At_len (k + 1) hk) (hs2At_len (k + 1) hk),
        hslice_s2 _ _ _ _ (hs1At_len k (by omega)) (hs2At_len k (by omega)),
        h2GetQ1_enc, h2GetST_enc]
      simp only [Bool.and_eq_true]
      refine ⟨⟨(h2Valid_iff inst (encH2State_length inst _)).mpr ⟨_, rfl⟩,
        (h2Valid_iff inst (encH2State_length inst _)).mpr ⟨_, rfl⟩⟩, ?_⟩
      change (List.map (fun tr => (tr.1.val, tr.2.1.val, tr.2.2.2.val,
          (List.finRange inst.T.numVars).map fun y => (tr.2.2.1 y).map rawSym))
        inst.T.trans).any _ = true
      simp only [List.any_map, List.any_eq_true, Function.comp_def,
        Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨((ρ ⟨k, by omega⟩).2.1, u[k]'(by omega), uT, (ρ ⟨k + 1, by omega⟩).2.1),
        hmem, ⟨⟨⟨?_, fun r hr => ?_⟩, ?_⟩, fun r hr => ?_⟩⟩
      · rw [h2TransMatches_enc]; exact ⟨rfl, rfl, hq1, hq2, htbl⟩
      · rw [getD_eq_getElem _ _ (by rw [hs1At_len (k + 1) hk]; exact hr),
          getD_eq_getElem _ _ (by rw [hs1At_len k (by omega)]; exact hr)]
        simp only [s1At, List.getElem_map, List.getElem_range]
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
      · have hacc_eq : ((List.map Fin.val inst.T.accept).any (· == (ρ ⟨k, by omega⟩).2.1.val)) =
            decide ((ρ ⟨k, by omega⟩).2.1 ∈ inst.T.accept) :=
          Bool.eq_iff_iff.mpr (by simp [Fin.val_inj])
        change tAt (k + 1) hk =
          (tAt k (by omega) ||
            (List.map Fin.val inst.T.accept).any (· == (ρ ⟨k, by omega⟩).2.1.val))
        rw [hacc_eq]; simp only [tAt]; rw [Bool.or_assoc]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, heq⟩
          by_cases hlt : i < k
          · exact Or.inl ⟨i, hlt, heq⟩
          · have hieq : i = k := by omega
            rw [hieq] at heq
            simp only [show k < u.length by omega, ↓reduceDIte, decide_eq_true_eq] at heq
            exact Or.inr heq
        · rintro (⟨i, hi, heq⟩ | heq)
          · exact ⟨i, by omega, heq⟩
          · exact ⟨k, by omega, by simp [show k < u.length by omega, heq]⟩
      · have hr2 : r < inst.M₂.numStates := hr
        have htv := h2TransVis_enc inst (ρ ⟨k, by omega⟩)
          ((ρ ⟨k, by omega⟩).2.1, u[k]'(by omega), uT, (ρ ⟨k + 1, by omega⟩).2.1)
        change (s2At (k + 1) hk).getD r false = ((s2At k (by omega)).getD r false ||
          (h2TransVis (toRawTC inst) _ (encH2State inst (ρ ⟨k, by omega⟩))).getD r false)
        rw [htv,
          getD_eq_getElem _ _ (by rw [hs2At_len (k + 1) hk]; exact hr),
          getD_eq_getElem _ _ (by rw [hs2At_len k (by omega)]; exact hr),
          getD_eq_getElem _ _ (by simp [hr2])]
        simp only [s2At, List.getElem_map, List.getElem_range, List.getElem_finRange]
        rw [Bool.or_assoc]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨i, hi, heq⟩
          by_cases hlt : i < k
          · exact Or.inl ⟨i, hlt, heq⟩
          · have hieq : i = k := by omega
            rw [hieq] at heq
            simp only [show k < u.length by omega, hr, ↓reduceDIte] at heq
            exact Or.inr (by
              simp only [Fin.cast_mk]
              have hv := congrFun hvis_k ⟨r, hr2⟩
              exact hv ▸ heq)
        · rintro (⟨i, hi, heq⟩ | heq)
          · exact ⟨i, by omega, heq⟩
          · exact ⟨k, by omega, by
              simp only [show k < u.length by omega, hr, ↓reduceDIte]
              simp only [Fin.cast_mk] at heq
              have hv := congrFun hvis_k ⟨r, hr2⟩
              exact hv.symm ▸ heq⟩

/-! ### Semantic API & `PSPACE` Certificate for Half 2 -/

theorem h2WitnessWidth_eq (raw : RawTCInstance) :
    h2WitnessWidth raw =
      3 * h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1 + raw.2.2.2.2.1 := rfl

theorem h2WitnessCheck_eq_true_iff (raw : RawTCInstance) (w : List Bool) :
    h2WitnessCheck raw w = true ↔
      h2Valid raw (bitSlice w 0 (h2StateWidth raw)) = true ∧
      h2IsInit raw (bitSlice w 0 (h2StateWidth raw)) = true ∧
      h2Valid raw (bitSlice w (h2StateWidth raw) (h2StateWidth raw)) = true ∧
      h2Valid raw (bitSlice w (2 * h2StateWidth raw) (h2StateWidth raw)) = true ∧
      h2HasStepWith raw (bitSlice w (h2StateWidth raw) (h2StateWidth raw))
        (bitSlice w (2 * h2StateWidth raw) (h2StateWidth raw))
        (bitSlice w (3 * h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1) raw.2.2.2.2.1) =
        true ∧
      rawMatchesAccSet raw.2.2.1 (bitSlice w (3 * h2StateWidth raw) raw.2.2.1.1) = true ∧
      w.getD (3 * h2StateWidth raw + raw.2.2.1.1) false = true ∧
      (bitSlice w (3 * h2StateWidth raw + raw.2.2.1.1 + 1) raw.2.2.2.2.1).any id = true ∧
      rawMatchesAccSet raw.2.2.2.2
        (bitSlice w (3 * h2StateWidth raw + raw.2.2.1.1 + 1) raw.2.2.2.2.1) = false ∧
      savitch (h2HasStep raw) (h2StateWidth raw) (h2StateWidth raw)
        (bitSlice w 0 (h2StateWidth raw))
        (bitSlice w (h2StateWidth raw) (h2StateWidth raw)) = true ∧
      savitch (h2CycleEdge raw)
        (h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1)
        (h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1)
        (bitSlice w (2 * h2StateWidth raw) (h2StateWidth raw) ++
          singletonBits raw.2.2.1.1
            (h2GetQ1 raw (bitSlice w (h2StateWidth raw) (h2StateWidth raw))) ++
          [raw.2.2.2.1.2.2.2.2.1.any
            (· == h2GetST raw (bitSlice w (h2StateWidth raw) (h2StateWidth raw)))] ++
          bitSlice w (3 * h2StateWidth raw + raw.2.2.1.1 + 1 + raw.2.2.2.2.1) raw.2.2.2.2.1)
        (bitSlice w (h2StateWidth raw) (h2StateWidth raw) ++
          bitSlice w (3 * h2StateWidth raw) raw.2.2.1.1 ++
          [w.getD (3 * h2StateWidth raw + raw.2.2.1.1) false] ++
          bitSlice w (3 * h2StateWidth raw + raw.2.2.1.1 + 1) raw.2.2.2.2.1) = true := by
  simp only [h2WitnessCheck, h2WitnessLocal, Bool.and_eq_true, Bool.not_eq_true', and_assoc]

theorem hasImageFailureBool_eq_true_iff (inst : TypeCheckingInstance) :
    hasImageFailureBool inst = true ↔
      ∃ w : List Bool, w.length = h2WitnessWidth (toRawTC inst) ∧
        h2WitnessCheck (toRawTC inst) w = true := by
  simp only [hasImageFailureBool, List.any_eq_true, Cslib.BitString.mem_enumList]

@[fun_prop]
private theorem computableInPolyTime_h2StateWidth {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} (hraw : ComputableInPolyTime raw enc encRawTC) :
    ComputableInPolyTime (fun x => h2StateWidth (raw x)) enc encUnary := by
  unfold h2StateWidth; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2GetQ1 {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2GetQ1 (raw x) (b x)) enc encUnary := by
  unfold h2GetQ1; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2GetST {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2GetST (raw x) (b x)) enc encUnary := by
  unfold h2GetST; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2GetQ2 {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2GetQ2 (raw x) (b x)) enc encUnary := by
  unfold h2GetQ2; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2GetTbl {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2GetTbl (raw x) (b x)) enc encBits := by
  unfold h2GetTbl; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2GetVar {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool} {y : α → ℕ}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun x => h2GetVar (raw x) (b x) (y x)) enc encBits := by
  unfold h2GetVar; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2Valid {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2Valid (raw x) (b x)) enc encBool := by
  unfold h2Valid
  have h1 : ComputableInPolyTime (fun x =>
      isValidFin (raw x).2.2.1.1 (bitSlice (b x) 0 (raw x).2.2.1.1) &&
      isValidFin (raw x).2.2.2.1.1 (bitSlice (b x) (raw x).2.2.1.1 (raw x).2.2.2.1.1) &&
      isValidFin (raw x).2.2.2.2.1
        (bitSlice (b x) ((raw x).2.2.1.1 + (raw x).2.2.2.1.1) (raw x).2.2.2.2.1))
      enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (List.range (raw x).2.2.2.1.2.1).all fun y =>
        dmaSumValid (raw x).2.2.2.2.1 (h2GetVar (raw x) (b x) y)) enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

@[fun_prop]
private theorem computableInPolyTime_h2IsInit {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2IsInit (raw x) (b x)) enc encBool := by
  unfold h2IsInit
  have h1 : ComputableInPolyTime (fun x => h2GetQ1 (raw x) (b x) == (raw x).2.2.1.2.1)
      enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (raw x).2.2.2.1.2.2.2.1.any (· == h2GetST (raw x) (b x))) enc encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime (fun x => h2GetQ2 (raw x) (b x) == (raw x).2.2.2.2.2.1)
      enc encBool := by fun_prop
  have h4 : ComputableInPolyTime (fun x =>
      (List.range (raw x).2.2.2.1.2.1).all fun y =>
        h2GetVar (raw x) (b x) y == rawDMASumNil (raw x).2.2.2.2.1) enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)

@[fun_prop]
private theorem computableInPolyTime_h2TransMatches {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {tr : α → RawTrans} {b b' : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (htr : ComputableInPolyTime tr enc encRawTrans)
    (hb : ComputableInPolyTime b enc encBits)
    (hb' : ComputableInPolyTime b' enc encBits) :
    ComputableInPolyTime (fun x => h2TransMatches (raw x) (tr x) (b x) (b' x)) enc encBool := by
  unfold h2TransMatches; dsimp only
  have h1 : ComputableInPolyTime (fun x =>
      ((tr x).1 == h2GetST (raw x) (b x)) &&
      ((tr x).2.2.1 == h2GetST (raw x) (b' x)) &&
      (h2GetQ1 (raw x) (b' x) == rawDMATrans (raw x).2.2.1 (h2GetQ1 (raw x) (b x)) (tr x).2.1) &&
      (h2GetQ2 (raw x) (b' x) ==
        dmaSumGetEnd (raw x).2.2.2.2.1
          (rawEvalDMASum (raw x).2.2.2.2 (h2GetTbl (raw x) (b x))
            ((tr x).2.2.2.getD (raw x).2.2.2.1.2.2.1 []).tail)
          (h2GetQ2 (raw x) (b x)))) enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (List.range (raw x).2.2.2.1.2.1).all fun y =>
        h2GetVar (raw x) (b' x) y ==
          rawEvalDMASum (raw x).2.2.2.2 (h2GetTbl (raw x) (b x)) ((tr x).2.2.2.getD y []))
      enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

@[fun_prop]
private theorem computableInPolyTime_h2TransVis {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {tr : α → RawTrans} {b : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (htr : ComputableInPolyTime tr enc encRawTrans)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => h2TransVis (raw x) (tr x) (b x)) enc encBits := by
  unfold h2TransVis; dsimp only; fun_prop

@[fun_prop]
private theorem computableInPolyTime_h2HasStep {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b b' : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hb' : ComputableInPolyTime b' enc encBits) :
    ComputableInPolyTime (fun x => h2HasStep (raw x) (b x) (b' x)) enc encBool := by
  unfold h2HasStep
  have hv : ComputableInPolyTime (fun x => h2Valid (raw x) (b x) && h2Valid (raw x) (b' x))
      enc encBool := by fun_prop
  have hany : ComputableInPolyTime (fun x =>
      (raw x).2.2.2.1.2.2.2.2.2.any fun tr => h2TransMatches (raw x) tr (b x) (b' x))
      enc encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (hv.prod hany)

@[fun_prop]
private theorem computableInPolyTime_h2HasStepWith {α : Type} {enc : α ↪ List Bool}
    {raw : α → RawTCInstance} {b b' vs : α → List Bool}
    (hraw : ComputableInPolyTime raw enc encRawTC)
    (hb : ComputableInPolyTime b enc encBits)
    (hb' : ComputableInPolyTime b' enc encBits)
    (hvs : ComputableInPolyTime vs enc encBits) :
    ComputableInPolyTime (fun x => h2HasStepWith (raw x) (b x) (b' x) (vs x)) enc encBool := by
  unfold h2HasStepWith
  have hv : ComputableInPolyTime (fun x => h2Valid (raw x) (b x) && h2Valid (raw x) (b' x))
      enc encBool := by fun_prop
  have hany : ComputableInPolyTime (fun x =>
      (raw x).2.2.2.1.2.2.2.2.2.any fun tr =>
        h2TransMatches (raw x) tr (b x) (b' x) && (vs x == h2TransVis (raw x) tr (b x)))
      enc encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_and.comp (hv.prod hany)

private theorem computableInPolyTime_h2CycleEdge :
    ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      h2CycleEdge q.1 q.2.1 q.2.2) (encEdgeArgs encRawTC) encBool := by
  unfold h2CycleEdge; dsimp only
  let encQ := encEdgeArgs encRawTC
  have hv : ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      h2Valid q.1 (bitSlice q.2.1 0 (h2StateWidth q.1)) &&
      h2Valid q.1 (bitSlice q.2.2 0 (h2StateWidth q.1))) encQ encBool := by fun_prop
  have hany : ComputableInPolyTime (fun q : RawTCInstance × List Bool × List Bool =>
      q.1.2.2.2.1.2.2.2.2.2.any fun tr =>
        h2TransMatches q.1 tr (bitSlice q.2.1 0 (h2StateWidth q.1))
          (bitSlice q.2.2 0 (h2StateWidth q.1)) &&
        ((List.range q.1.2.2.1.1).all fun r =>
          (bitSlice q.2.2 (h2StateWidth q.1) q.1.2.2.1.1).getD r false ==
            ((bitSlice q.2.1 (h2StateWidth q.1) q.1.2.2.1.1).getD r false ||
              (r == h2GetQ1 q.1 (bitSlice q.2.1 0 (h2StateWidth q.1))))) &&
        (q.2.2.getD (h2StateWidth q.1 + q.1.2.2.1.1) false ==
          (q.2.1.getD (h2StateWidth q.1 + q.1.2.2.1.1) false ||
            q.1.2.2.2.1.2.2.2.2.1.any
              (· == h2GetST q.1 (bitSlice q.2.1 0 (h2StateWidth q.1))))) &&
        ((List.range q.1.2.2.2.2.1).all fun r =>
          (bitSlice q.2.2 (h2StateWidth q.1 + q.1.2.2.1.1 + 1) q.1.2.2.2.2.1).getD r false ==
            ((bitSlice q.2.1 (h2StateWidth q.1 + q.1.2.2.1.1 + 1) q.1.2.2.2.2.1).getD r false ||
              (h2TransVis q.1 tr (bitSlice q.2.1 0 (h2StateWidth q.1))).getD r false)))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    let encQT := encPair encQ encRawTrans
    have h1 : ComputableInPolyTime (fun p : (RawTCInstance × List Bool × List Bool) × RawTrans =>
        h2TransMatches p.1.1 p.2 (bitSlice p.1.2.1 0 (h2StateWidth p.1.1))
          (bitSlice p.1.2.2 0 (h2StateWidth p.1.1))) encQT encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (RawTCInstance × List Bool × List Bool) × RawTrans =>
        (List.range p.1.1.2.2.1.1).all fun r =>
          (bitSlice p.1.2.2 (h2StateWidth p.1.1) p.1.1.2.2.1.1).getD r false ==
            ((bitSlice p.1.2.1 (h2StateWidth p.1.1) p.1.1.2.2.1.1).getD r false ||
              (r == h2GetQ1 p.1.1 (bitSlice p.1.2.1 0 (h2StateWidth p.1.1))))) encQT encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
    have hacc : ComputableInPolyTime (fun p : (RawTCInstance × List Bool × List Bool) × RawTrans =>
        p.1.1.2.2.2.1.2.2.2.2.1.any
          (· == h2GetST p.1.1 (bitSlice p.1.2.1 0 (h2StateWidth p.1.1)))) encQT encBool :=
      ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
    have h3 : ComputableInPolyTime (fun p : (RawTCInstance × List Bool × List Bool) × RawTrans =>
        p.1.2.2.getD (h2StateWidth p.1.1 + p.1.1.2.2.1.1) false ==
          (p.1.2.1.getD (h2StateWidth p.1.1 + p.1.1.2.2.1.1) false ||
            p.1.1.2.2.2.1.2.2.2.2.1.any
              (· == h2GetST p.1.1 (bitSlice p.1.2.1 0 (h2StateWidth p.1.1))))) encQT encBool :=
      ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.bool_or' (by fun_prop) hacc)
    have h4 : ComputableInPolyTime (fun p : (RawTCInstance × List Bool × List Bool) × RawTrans =>
        (List.range p.1.1.2.2.2.2.1).all fun r =>
          (bitSlice p.1.2.2 (h2StateWidth p.1.1 + p.1.1.2.2.1.1 + 1)
              p.1.1.2.2.2.2.1).getD r false ==
            ((bitSlice p.1.2.1 (h2StateWidth p.1.1 + p.1.1.2.2.1.1 + 1)
                p.1.1.2.2.2.2.1).getD r false ||
              (h2TransVis p.1.1 p.2 (bitSlice p.1.2.1 0 (h2StateWidth p.1.1))).getD r false))
        encQT encBool :=
      ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)
  exact ComputableInPolyTime.bool_and.comp (hv.prod hany)

/-- The raw existential Half 2 witness language belongs to `PSPACE encRawTC`. -/
theorem hasImageFailure_raw_mem_PSPACE :
    { raw : RawTCInstance |
        ∃ w : List Bool, w.length = h2WitnessWidth raw ∧ h2WitnessCheck raw w = true } ∈
      PSPACE encRawTC := by
  let encPairIn := encPair encRawTC encBits
  have hlen_w : ∀ p : RawTCInstance × List Bool,
      p.2.length = h2WitnessWidth p.1 →
      (bitSlice p.2 0 (h2StateWidth p.1)).length = h2StateWidth p.1 ∧
      (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)).length = h2StateWidth p.1 ∧
      (bitSlice p.2 (2 * h2StateWidth p.1) (h2StateWidth p.1)).length = h2StateWidth p.1 ∧
      (bitSlice p.2 (3 * h2StateWidth p.1) p.1.2.2.1.1).length = p.1.2.2.1.1 ∧
      (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1) p.1.2.2.2.2.1).length =
        p.1.2.2.2.2.1 ∧
      (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
        p.1.2.2.2.2.1).length = p.1.2.2.2.2.1 := by
    intro p hp
    exact ⟨bitSlice_length_of_le (by rw [hp, h2WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h2WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h2WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h2WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h2WitnessWidth]; omega),
      bitSlice_length_of_le (by rw [hp, h2WitnessWidth])⟩
  have hlocal_P : { p : RawTCInstance × List Bool | h2WitnessLocal p.1 p.2 = true } ∈
      PSPACE encPairIn := by
    refine P_subset_PSPACE ⟨fun p => h2WitnessLocal p.1 p.2, ?_, fun _ => Iff.rfl⟩
    unfold h2WitnessLocal; dsimp only
    have hgrow : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
        (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1) p.1.2.2.2.2.1).any id)
        encPairIn encBool :=
      ComputableInPolyTime.bitsAnyWithInput (by fun_prop) (by fun_prop)
    have hrest : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
        h2Valid p.1 (bitSlice p.2 0 (h2StateWidth p.1)) &&
        h2IsInit p.1 (bitSlice p.2 0 (h2StateWidth p.1)) &&
        h2Valid p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)) &&
        h2Valid p.1 (bitSlice p.2 (2 * h2StateWidth p.1) (h2StateWidth p.1)) &&
        h2HasStepWith p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1))
          (bitSlice p.2 (2 * h2StateWidth p.1) (h2StateWidth p.1))
          (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
            p.1.2.2.2.2.1) &&
        rawMatchesAccSet p.1.2.2.1 (bitSlice p.2 (3 * h2StateWidth p.1) p.1.2.2.1.1) &&
        p.2.getD (3 * h2StateWidth p.1 + p.1.2.2.1.1) false) encPairIn encBool := by fun_prop
    have hnot2 : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
        !rawMatchesAccSet p.1.2.2.2.2
          (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1) p.1.2.2.2.2.1))
        encPairIn encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hrest.prod hgrow)).prod hnot2)
  have hstem_PS : { p : RawTCInstance × List Bool |
      savitch (h2HasStep p.1) (h2StateWidth p.1) (h2StateWidth p.1)
        (padTo (h2StateWidth p.1) (bitSlice p.2 0 (h2StateWidth p.1)))
        (padTo (h2StateWidth p.1) (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1))) =
      true } ∈ PSPACE encPairIn :=
    setOf_savitch_mem_PSPACE (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ => padTo_length _ _) (fun _ => padTo_length _ _)
  have hancAcc_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      [p.1.2.2.2.1.2.2.2.2.1.any
        (· == h2GetST p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)))])
      encPairIn encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [b])
      (encIn := encBool) (encOut := encBits)).comp
      (ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop))
  have hseenT_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      [p.2.getD (3 * h2StateWidth p.1 + p.1.2.2.1.1) false]) encPairIn encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [b])
      (encIn := encBool) (encOut := encBits)).comp (by fun_prop)
  have hcyc_src_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      padTo (h2StateWidth p.1) (bitSlice p.2 (2 * h2StateWidth p.1) (h2StateWidth p.1)) ++
        singletonBits p.1.2.2.1.1
          (h2GetQ1 p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1))) ++
        [p.1.2.2.2.1.2.2.2.2.1.any
          (· == h2GetST p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)))] ++
        padTo p.1.2.2.2.2.1
          (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
            p.1.2.2.2.2.1)) encPairIn encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)) hancAcc_pt) (by fun_prop)
  have hcyc_dst_pt : ComputableInPolyTime (fun p : RawTCInstance × List Bool =>
      padTo (h2StateWidth p.1) (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)) ++
        padTo p.1.2.2.1.1 (bitSlice p.2 (3 * h2StateWidth p.1) p.1.2.2.1.1) ++
        [p.2.getD (3 * h2StateWidth p.1 + p.1.2.2.1.1) false] ++
        padTo p.1.2.2.2.2.1
          (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1) p.1.2.2.2.2.1))
      encPairIn encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)) hseenT_pt) (by fun_prop)
  have hcyc_PS : { p : RawTCInstance × List Bool |
      savitch (h2CycleEdge p.1)
        (h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
        (h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
        (padTo (h2StateWidth p.1) (bitSlice p.2 (2 * h2StateWidth p.1) (h2StateWidth p.1)) ++
          singletonBits p.1.2.2.1.1
            (h2GetQ1 p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1))) ++
          [p.1.2.2.2.1.2.2.2.2.1.any
            (· == h2GetST p.1 (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)))] ++
          padTo p.1.2.2.2.2.1
            (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1 + p.1.2.2.2.2.1)
              p.1.2.2.2.2.1))
        (padTo (h2StateWidth p.1) (bitSlice p.2 (h2StateWidth p.1) (h2StateWidth p.1)) ++
          padTo p.1.2.2.1.1 (bitSlice p.2 (3 * h2StateWidth p.1) p.1.2.2.1.1) ++
          [p.2.getD (3 * h2StateWidth p.1 + p.1.2.2.1.1) false] ++
          padTo p.1.2.2.2.2.1
            (bitSlice p.2 (3 * h2StateWidth p.1 + p.1.2.2.1.1 + 1) p.1.2.2.2.2.1)) =
      true } ∈ PSPACE encPairIn :=
    setOf_savitch_mem_PSPACE computableInPolyTime_h2CycleEdge (by fun_prop) (by fun_prop)
      hcyc_src_pt hcyc_dst_pt
      (fun _ => by simp [padTo_length, singletonBits_length]; omega)
      (fun _ => by simp [padTo_length]; omega)
  have hraw := setOf_exists_mem_PSPACE
    (inter_mem_PSPACE hlocal_P (inter_mem_PSPACE hstem_PS hcyc_PS))
    (show ComputableInPolyTime h2WitnessWidth encRawTC encUnary by unfold h2WitnessWidth; fun_prop)
  convert hraw using 1
  ext raw
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hlen_w (raw, w) hw
  simp only [h2WitnessCheck, Bool.and_eq_true, padTo_eq h0, padTo_eq h1, padTo_eq h2,
    padTo_eq h3, padTo_eq h4, padTo_eq h5, and_assoc]

end

end Papers.arxiv_1910_09072
