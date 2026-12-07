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

public import Papers.arxiv_1910_09072.TypeCheckingHalf1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Bit-String Algebra and Polynomial-Time Certificates for `DMASum`

This module defines the fixed-width bit-string representation of repaired `DMASum` variable
summaries (`dmaSumWidth`, `encDMASum`, `dmaSumValid`, `rawDMASumNil`, `rawDMASumChar`,
`rawDMASumComp`, `rawEvalDMASum`), proves their exact algebraic correspondence with `DMASum`
operations, and certifies polynomial-time computability (`ComputableInPolyTime`) for every raw
summary operation.

## Main definitions
- `Papers.arxiv_1910_09072.dmaSumWidth`, `encDMASum`, `dmaSumGetEnd`, `dmaSumGetVis`,
  `dmaSumValid`, `rawDMASumNil`, `rawDMASumChar`, `rawDMASumComp`, `rawEvalDMASum`: fixed-width
  bit-string `DMASum` algebra.

## Main results
- `Papers.arxiv_1910_09072.dmaSumValid_iff`, `rawEvalDMASum_eq_enc`: exact bit-string encoding
  and evaluation equivalences for `DMASum`.
- `Papers.arxiv_1910_09072.computableInPolyTime_rawEvalDMASum`: polynomial-time computability of
  raw `DMASum` evaluation.
-/

namespace Papers.arxiv_1910_09072

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Fixed-Width Bit-String Representation of `DMASum` -/

/-- Bit width of one `DMASum s₂`: `s₂²` bits for `endSt` (thermometer) + `s₂²` bits for `vis`. -/
@[expose] def dmaSumWidth (s₂ : ℕ) : ℕ :=
  s₂ * s₂ + s₂ * s₂

/-- Canonical bit-string encoding of a `DMASum s₂`. -/
@[expose] def encDMASum {s₂ : ℕ} (g : DMASum s₂) : List Bool :=
  ((List.finRange s₂).flatMap fun r => encFin s₂ (g.1 r)) ++
    ((List.finRange s₂).flatMap fun r => (List.finRange s₂).map fun q => g.2 r q)

/-- Extract `endSt r` from a `DMASum s₂` bit string. -/
@[expose] def dmaSumGetEnd (s₂ : ℕ) (b : List Bool) (r : ℕ) : ℕ :=
  readNat (bitSlice b (r * s₂) s₂)

/-- Extract `vis r q` from a `DMASum s₂` bit string. -/
@[expose] def dmaSumGetVis (s₂ : ℕ) (b : List Bool) (r q : ℕ) : Bool :=
  b.getD (s₂ * s₂ + r * s₂ + q) false

/-- Validity predicate for a canonical `DMASum s₂` bit string. -/
@[expose] def dmaSumValid (s₂ : ℕ) (b : List Bool) : Bool :=
  (List.range s₂).all fun r => isValidFin s₂ (bitSlice b (r * s₂) s₂)

/-- Raw bit-string representation of `dmaSumNil s₂`. -/
@[expose] def rawDMASumNil (s₂ : ℕ) : List Bool :=
  ((List.range s₂).flatMap fun r => encTherm s₂ r) ++ List.replicate (s₂ * s₂) false

/-- Raw bit-string representation of `dmaSumChar M₂ c`. -/
@[expose] def rawDMASumChar (M₂ : RawDMA) (c : ℕ) : List Bool :=
  ((List.range M₂.1).flatMap fun r => encTherm M₂.1 (rawDMATrans M₂ r c)) ++
    ((List.range M₂.1).flatMap fun r => singletonBits M₂.1 r)

/-- Raw bit-string sequential composition of two `DMASum s₂` bit strings. -/
@[expose] def rawDMASumComp (s₂ : ℕ) (g₁ g₂ : List Bool) : List Bool :=
  ((List.range s₂).flatMap fun r =>
      encTherm s₂ (dmaSumGetEnd s₂ g₂ (dmaSumGetEnd s₂ g₁ r))) ++
    ((List.range s₂).flatMap fun r =>
      (List.range s₂).map fun q =>
        dmaSumGetVis s₂ g₁ r q || dmaSumGetVis s₂ g₂ (dmaSumGetEnd s₂ g₁ r) q)

/-- Evaluate an encoded SST right-hand side against an encoded `DMASum` variable table. -/
@[expose] def rawEvalDMASum (M₂ : RawDMA) (tbl : List Bool) (rhs : List (Bool × ℕ)) : List Bool :=
  rhs.foldl (fun acc sym =>
    rawDMASumComp M₂.1 acc
      (if sym.1 then rawDMASumChar M₂ sym.2
       else bitSlice tbl (sym.2 * dmaSumWidth M₂.1) (dmaSumWidth M₂.1)))
    (rawDMASumNil M₂.1)

/-! ### Bit-Slice & Algebra Lemmas for `DMASum` -/

/-- Length of `flatMap` when every mapped block has constant length `k`. -/
theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  rw [List.length_flatMap]
  have hmap : l.map (fun a => (f a).length) = List.replicate l.length k := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [hf _ (List.getElem_mem _)]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Extracting the `q`-th block of width `m` from a constant-width `finRange` `flatMap`. -/
theorem flatMap_slice_of_const_len {α : Type*} {d m : ℕ} (f : Fin d → List α)
    (hf : ∀ i, (f i).length = m) (q : Fin d) :
    (((List.finRange d).flatMap f).drop (q.val * m)).take m = f q := by
  have hpre : ∀ k ≤ d, (((List.finRange d).take k).flatMap f).length = k * m := fun k hk => by
    rw [flatMap_const_length _ _ m (fun i _ => hf i), List.length_take, List.length_finRange,
      Nat.min_eq_left hk]
  have hdrop : (List.finRange d).drop q.val = q :: (List.finRange d).drop (q.val + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [q.isLt])]; simp
  conv_lhs => rw [← List.take_append_drop q.val (List.finRange d), hdrop,
    List.flatMap_append, List.flatMap_cons]
  have hlen := hpre q.val (Nat.le_of_lt q.isLt)
  rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append, hlen,
    Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by rw [hf q]),
    List.take_of_length_le (by rw [hf q])]

/-- `dmaSumWidth s₂` is positive whenever `s₂ > 0`. -/
theorem dmaSumWidth_pos {s₂ : ℕ} (hs : 0 < s₂) : 0 < dmaSumWidth s₂ := by
  simp only [dmaSumWidth]
  have : 0 < s₂ * s₂ := Nat.mul_pos hs hs
  omega

/-- Bit length of `encDMASum g`. -/
theorem encDMASum_length {s₂ : ℕ} (g : DMASum s₂) : (encDMASum g).length = dmaSumWidth s₂ := by
  simp only [encDMASum, dmaSumWidth, List.length_append]
  rw [flatMap_const_length _ _ s₂ (fun r _ => encFin_length s₂ (g.1 r)),
    flatMap_const_length _ _ s₂ (fun r _ => by simp), List.length_finRange]

/-- Bit length of `rawDMASumNil s₂`. -/
theorem rawDMASumNil_length (s₂ : ℕ) : (rawDMASumNil s₂).length = dmaSumWidth s₂ := by
  simp only [rawDMASumNil, dmaSumWidth, List.length_append, List.length_replicate]
  rw [flatMap_const_length _ _ s₂ (fun r _ => encTherm_length s₂ r), List.length_range]

/-- Bit length of `rawDMASumComp s₂ g₁ g₂`. -/
theorem rawDMASumComp_length (s₂ : ℕ) (g₁ g₂ : List Bool) :
    (rawDMASumComp s₂ g₁ g₂).length = dmaSumWidth s₂ := by
  simp only [rawDMASumComp, dmaSumWidth, List.length_append]
  rw [flatMap_const_length _ _ s₂ (fun r _ => encTherm_length s₂ _),
    flatMap_const_length _ _ s₂ (fun r _ => by simp), List.length_range]

/-- Decoding `endSt r` from `encDMASum g`. -/
theorem dmaSumGetEnd_enc {s₂ : ℕ} (g : DMASum s₂) (r : Fin s₂) :
    dmaSumGetEnd s₂ (encDMASum g) r.val = (g.1 r).val := by
  simp only [dmaSumGetEnd, encDMASum]
  have hlen : ((List.finRange s₂).flatMap fun i => encFin s₂ (g.1 i)).length = s₂ * s₂ := by
    rw [flatMap_const_length _ _ s₂ (fun i _ => encFin_length s₂ _), List.length_finRange]
  have hle : r.val * s₂ + s₂ ≤ s₂ * s₂ := by
    have hmul : (r.val + 1) * s₂ ≤ s₂ * s₂ := Nat.mul_le_mul_right s₂ (Nat.succ_le_of_lt r.isLt)
    have hexp : (r.val + 1) * s₂ = r.val * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [bitSlice_append_left (by omega), flatMap_encFin_slice, readNat_encFin]

/-- Decoding `vis r q` from `encDMASum g`. -/
theorem dmaSumGetVis_enc {s₂ : ℕ} (g : DMASum s₂) (r q : Fin s₂) :
    dmaSumGetVis s₂ (encDMASum g) r.val q.val = g.2 r q := by
  simp only [dmaSumGetVis, encDMASum]
  have hlen1 : ((List.finRange s₂).flatMap fun i => encFin s₂ (g.1 i)).length = s₂ * s₂ := by
    rw [flatMap_const_length _ _ s₂ (fun i _ => encFin_length s₂ _), List.length_finRange]
  have hlen2 : ((List.finRange s₂).flatMap fun i =>
      (List.finRange s₂).map fun j => g.2 i j).length = s₂ * s₂ := by
    rw [flatMap_const_length _ _ s₂ (fun i _ => by simp), List.length_finRange]
  have hlt2 : r.val * s₂ + q.val < s₂ * s₂ := by
    have hmul : (r.val + 1) * s₂ ≤ s₂ * s₂ := Nat.mul_le_mul_right s₂ (Nat.succ_le_of_lt r.isLt)
    have hexp : (r.val + 1) * s₂ = r.val * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
    have hq := q.isLt
    omega
  rw [getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlen2]; omega),
    List.getElem_append_right (by omega)]
  have hsub : s₂ * s₂ + r.val * s₂ + q.val -
      ((List.finRange s₂).flatMap fun i => encFin s₂ (g.1 i)).length = r.val * s₂ + q.val := by
    omega
  have hslice := flatMap_slice_of_const_len (d := s₂) (m := s₂)
    (fun i => (List.finRange s₂).map fun j => g.2 i j) (fun _ => by simp) r
  have hidx : (((List.finRange s₂).flatMap fun i => (List.finRange s₂).map fun j => g.2 i j)[
      s₂ * s₂ + r.val * s₂ + q.val -
        ((List.finRange s₂).flatMap fun i => encFin s₂ (g.1 i)).length]'(by omega)) =
      (((List.finRange s₂).flatMap fun i => (List.finRange s₂).map fun j => g.2 i j).drop
        (r.val * s₂) |>.take s₂).getD q.val false := by
    rw [getD_eq_getElem _ _ (by rw [hslice]; simp [q.isLt])]
    simp only [List.getElem_take, List.getElem_drop, hsub]
  rw [hidx, hslice, getD_eq_getElem _ _ (by simp [q.isLt])]
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

/-- Slicing the `r`-th visited-state row out of `encDMASum g`. -/
theorem bitSlice_encDMASum_vis {s₂ : ℕ} (g : DMASum s₂) (r : Fin s₂) :
    bitSlice (encDMASum g) (s₂ * s₂ + r.val * s₂) s₂ = (List.finRange s₂).map (g.2 r) := by
  have hlen1 : ((List.finRange s₂).flatMap fun k => encFin s₂ (g.1 k)).length = s₂ * s₂ := by
    rw [flatMap_const_length _ _ s₂ (fun _ _ => encFin_length s₂ _), List.length_finRange]
  simp only [encDMASum]
  rw [bitSlice_append_right (by omega), hlen1, Nat.add_sub_cancel_left]
  exact flatMap_slice_of_const_len (fun k => (List.finRange s₂).map fun q => g.2 k q)
    (fun _ => by simp) r

/-- Injectivity of `encDMASum`. -/
theorem encDMASum_injective {s₂ : ℕ} : Function.Injective (encDMASum (s₂ := s₂)) := by
  intro g₁ g₂ h
  have h1 : g₁.1 = g₂.1 := funext fun r => Fin.ext (by
    rw [← dmaSumGetEnd_enc g₁ r, h, dmaSumGetEnd_enc g₂ r])
  have h2 : g₁.2 = g₂.2 := funext fun r => funext fun q => by
    rw [← dmaSumGetVis_enc g₁ r q, h, dmaSumGetVis_enc g₂ r q]
  exact Prod.ext h1 h2

/-- Characterization of valid `DMASum` bit strings of length `dmaSumWidth s₂`. -/
theorem dmaSumValid_iff {s₂ : ℕ} {b : List Bool} (hlen : b.length = dmaSumWidth s₂) :
    dmaSumValid s₂ b = true ↔ ∃ g : DMASum s₂, b = encDMASum g := by
  constructor
  · intro hv
    simp only [dmaSumValid, List.all_eq_true, List.mem_range] at hv
    have hend_ex : ∀ r : Fin s₂, ∃ e : Fin s₂, bitSlice b (r.val * s₂) s₂ = encFin s₂ e := by
      intro r
      have hlen_r : (bitSlice b (r.val * s₂) s₂).length = s₂ := by
        have hmul : (r.val + 1) * s₂ ≤ s₂ * s₂ := Nat.mul_le_mul_right s₂ r.isLt
        have hexp : (r.val + 1) * s₂ = r.val * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
        exact bitSlice_length_of_le (by rw [hlen, dmaSumWidth]; omega)
      exact (isValidFin_iff hlen_r).mp (hv r.val r.isLt)
    choose endSt hendSt using hend_ex
    let g : DMASum s₂ := (endSt, fun r q => dmaSumGetVis s₂ b r.val q.val)
    refine ⟨g, ?_⟩
    apply List.ext_getElem
    · rw [hlen, encDMASum_length]
    · intro i hi1 hi2
      have hpos : 0 < s₂ := by
        by_contra h0
        have hs0 : s₂ = 0 := by omega
        subst hs0; rw [hlen] at hi1; simp [dmaSumWidth] at hi1
      by_cases h1 : i < s₂ * s₂
      · have hrlt : i / s₂ < s₂ := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
        let r : Fin s₂ := ⟨i / s₂, hrlt⟩
        let j := i % s₂
        have hjlt : j < s₂ := Nat.mod_lt _ hpos
        have hi_eq : r.val * s₂ + j = i := by
          have := Nat.div_add_mod i s₂
          have hcomm : r.val * s₂ = s₂ * (i / s₂) := by simp only [r]; exact Nat.mul_comm _ _
          omega
        have hmul : (r.val + 1) * s₂ ≤ s₂ * s₂ := Nat.mul_le_mul_right s₂ r.isLt
        have hexp : (r.val + 1) * s₂ = r.val * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
        have hbi : b[i]'hi1 = (bitSlice b (r.val * s₂) s₂).getD j false := by
          have hlj : j < (bitSlice b (r.val * s₂) s₂).length := by
            rw [bitSlice_length_of_le (by rw [hlen, dmaSumWidth]; omega)]; exact hjlt
          rw [getD_eq_getElem _ _ hlj, bitSlice_getElem hlj]
          congr 1; exact hi_eq.symm
        have hlen1 : ((List.finRange s₂).flatMap fun k => encFin s₂ (g.1 k)).length = s₂ * s₂ := by
          rw [flatMap_const_length _ _ s₂ (fun k _ => encFin_length s₂ _), List.length_finRange]
        have hgi : (encDMASum g)[i]'hi2 = (encFin s₂ (endSt r)).getD j false := by
          have hsl := flatMap_encFin_slice endSt r
          have hidx : (encDMASum g)[i]'hi2 =
              ((List.finRange s₂).flatMap fun k => encFin s₂ (endSt k))[r.val * s₂ + j]'(by
                rw [hlen1]; omega) := by
            simp only [encDMASum, g]
            rw [List.getElem_append_left (by rw [hlen1]; exact h1)]
            congr 1; exact hi_eq.symm
          have hlj : j < (bitSlice ((List.finRange s₂).flatMap fun k => encFin s₂ (endSt k))
              (r.val * s₂) s₂).length := by
            rw [bitSlice_length_of_le (by rw [hlen1]; omega)]; exact hjlt
          rw [hidx, ← hsl, getD_eq_getElem _ _ hlj, bitSlice_getElem hlj]
        rw [hbi, hendSt r, hgi]
      · let off := i - s₂ * s₂
        have hoff : off < s₂ * s₂ := by rw [hlen, dmaSumWidth] at hi1; omega
        have hrlt : off / s₂ < s₂ := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
        let r : Fin s₂ := ⟨off / s₂, hrlt⟩
        let q : Fin s₂ := ⟨off % s₂, Nat.mod_lt _ hpos⟩
        have hi_eq : s₂ * s₂ + r.val * s₂ + q.val = i := by
          have := Nat.div_add_mod off s₂
          have hcomm : r.val * s₂ = s₂ * (off / s₂) := by simp only [r]; exact Nat.mul_comm _ _
          have hqv : q.val = off % s₂ := rfl
          omega
        have hgv := dmaSumGetVis_enc g r q
        simp only [dmaSumGetVis, hi_eq] at hgv
        rw [getD_eq_getElem _ _ hi2] at hgv
        rw [hgv]
        simp only [g, dmaSumGetVis, hi_eq, getD_eq_getElem _ _ hi1]
  · rintro ⟨g, rfl⟩
    simp only [dmaSumValid, List.all_eq_true, List.mem_range]
    intro r hr
    have hlen1 : ((List.finRange s₂).flatMap fun k => encFin s₂ (g.1 k)).length = s₂ * s₂ := by
      rw [flatMap_const_length _ _ s₂ (fun k _ => encFin_length s₂ _), List.length_finRange]
    have hle : r * s₂ + s₂ ≤ s₂ * s₂ := by
      have hmul : (r + 1) * s₂ ≤ s₂ * s₂ := Nat.mul_le_mul_right s₂ (Nat.succ_le_of_lt hr)
      have hexp : (r + 1) * s₂ = r * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    simp only [encDMASum]
    rw [bitSlice_append_left (by omega), flatMap_encFin_slice g.1 ⟨r, hr⟩]
    exact isValidFin_encFin s₂ _

/-- Exact encoding correspondence for `rawDMASumNil`. -/
theorem rawDMASumNil_eq_enc (s₂ : ℕ) :
    rawDMASumNil s₂ = encDMASum (dmaSumNil s₂) := by
  simp only [rawDMASumNil, encDMASum, dmaSumNil_fst, dmaSumNil_snd]
  congr 1
  · rw [← map_finRange_val, List.flatMap_map]
    congr 1; funext r; exact encTherm_eq_encFin s₂ r
  · apply List.ext_getElem
    · rw [List.length_replicate, flatMap_const_length _ _ s₂ (fun _ _ => by simp),
        List.length_finRange]
    · intro i hi1 hi2
      rw [List.getElem_replicate]
      symm
      have hmem := List.getElem_mem hi2
      rw [List.mem_flatMap] at hmem
      obtain ⟨r, _, hmem2⟩ := hmem
      rw [List.mem_map] at hmem2
      obtain ⟨q, _, hfalse⟩ := hmem2
      exact hfalse.symm

/-- Exact encoding correspondence for `rawDMASumChar`. -/
theorem rawDMASumChar_eq_enc {b : ℕ} (M₂ : FinDMA b) (c : Fin b) :
    rawDMASumChar (rawDMA M₂) c.val = encDMASum (dmaSumChar M₂ c) := by
  simp only [rawDMASumChar, encDMASum, rawDMA_numStates, dmaSumChar_fst, dmaSumChar_snd]
  congr 1
  · rw [← map_finRange_val, List.flatMap_map]
    congr 1; funext r
    simp only [rawDMATrans_rawDMA, encTherm_eq_encFin]
  · rw [← map_finRange_val, List.flatMap_map]
    congr 1; funext r
    apply List.ext_getElem (by simp [singletonBits_length])
    intro i hi1 hi2
    rw [singletonBits_getElem hi1, List.getElem_map, List.getElem_finRange]
    exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])

/-- Exact encoding correspondence for `rawDMASumComp`. -/
theorem rawDMASumComp_eq_enc {s₂ : ℕ} (g₁ g₂ : DMASum s₂) :
    rawDMASumComp s₂ (encDMASum g₁) (encDMASum g₂) = encDMASum (dmaSumComp g₁ g₂) := by
  conv_lhs => unfold rawDMASumComp
  conv_rhs => unfold encDMASum
  congr 1
  · rw [← map_finRange_val, List.flatMap_map]
    congr 1; funext r
    simp only [dmaSumGetEnd_enc, encTherm_eq_encFin, dmaSumComp_fst]
  · rw [← map_finRange_val, List.flatMap_map]
    congr 1; funext r
    rw [List.map_map]
    congr 1; funext q
    simp only [Function.comp_apply, dmaSumGetEnd_enc, dmaSumGetVis_enc, dmaSumComp_snd]

private theorem dmaSumComp_nil_left {s₂ : ℕ} (g : DMASum s₂) :
    dmaSumComp (dmaSumNil s₂) g = g :=
  Prod.ext (funext fun r => by rw [dmaSumComp_fst, dmaSumNil_fst])
    (funext fun r => funext fun q => by rw [dmaSumComp_snd, dmaSumNil_snd, dmaSumNil_fst]; rfl)

private theorem dmaSumComp_nil_right {s₂ : ℕ} (g : DMASum s₂) :
    dmaSumComp g (dmaSumNil s₂) = g :=
  Prod.ext (funext fun r => by rw [dmaSumComp_fst, dmaSumNil_fst])
    (funext fun r => funext fun q => by rw [dmaSumComp_snd, dmaSumNil_snd, Bool.or_false])

private theorem dmaSumComp_assoc {s₂ : ℕ} (g₁ g₂ g₃ : DMASum s₂) :
    dmaSumComp (dmaSumComp g₁ g₂) g₃ = dmaSumComp g₁ (dmaSumComp g₂ g₃) :=
  Prod.ext (funext fun r => by simp only [dmaSumComp_fst])
    (funext fun r => funext fun q => by simp only [dmaSumComp_snd, dmaSumComp_fst, Bool.or_assoc])

/-- Exact encoding correspondence for `rawEvalDMASum`. -/
theorem rawEvalDMASum_eq_enc {x b : ℕ} (M₂ : FinDMA b) (tbl : Fin x → DMASum M₂.numStates)
    (rhs : List (Fin x ⊕ Fin b)) :
    rawEvalDMASum (rawDMA M₂) ((List.finRange x).flatMap fun y => encDMASum (tbl y))
      (rhs.map rawSym) = encDMASum (evalDMASum M₂ tbl rhs) := by
  set tblB := (List.finRange x).flatMap fun y => encDMASum (tbl y)
  have hvar : ∀ y : Fin x,
      bitSlice tblB (y.val * dmaSumWidth M₂.numStates) (dmaSumWidth M₂.numStates) =
        encDMASum (tbl y) := fun y =>
    flatMap_slice_of_const_len (fun i => encDMASum (tbl i)) (fun i => encDMASum_length _) y
  have hgen : ∀ (acc : DMASum M₂.numStates) (w : List (Fin x ⊕ Fin b)),
      (w.map rawSym).foldl (fun accB sym =>
        rawDMASumComp M₂.numStates accB
          (if sym.1 then rawDMASumChar (rawDMA M₂) sym.2
           else bitSlice tblB (sym.2 * dmaSumWidth M₂.numStates) (dmaSumWidth M₂.numStates)))
        (encDMASum acc) = encDMASum (dmaSumComp acc (evalDMASum M₂ tbl w)) := by
    intro acc w
    induction w generalizing acc with
    | nil =>
      simp only [List.map_nil, List.foldl_nil, evalDMASum_nil, dmaSumComp_nil_right]
    | cons s rest ih =>
      cases s with
      | inl v =>
        simp only [List.map_cons, List.foldl_cons, rawSym_inl, Bool.false_eq_true, ↓reduceIte,
          hvar v, rawDMASumComp_eq_enc, evalDMASum_cons_inl]
        rw [ih (dmaSumComp acc (tbl v)), dmaSumComp_assoc]
      | inr c =>
        simp only [List.map_cons, List.foldl_cons, rawSym_inr, ↓reduceIte,
          rawDMASumChar_eq_enc, rawDMASumComp_eq_enc, evalDMASum_cons_inr]
        rw [ih (dmaSumComp acc (dmaSumChar M₂ c)), dmaSumComp_assoc]
  simpa only [rawEvalDMASum, rawDMA_numStates, rawDMASumNil_eq_enc, dmaSumComp_nil_left] using
    hgen (dmaSumNil M₂.numStates) rhs

/-! ### Polynomial-Time Certificates for `DMASum` Operations -/

/-- `dmaSumWidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dmaSumWidth {α : Type} {enc : α ↪ List Bool}
    {s₂ : α → ℕ} (hs : ComputableInPolyTime s₂ enc encUnary) :
    ComputableInPolyTime (fun x => dmaSumWidth (s₂ x)) enc encUnary := by
  unfold dmaSumWidth; fun_prop

/-- `dmaSumGetEnd` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dmaSumGetEnd {α : Type} {enc : α ↪ List Bool}
    {s₂ r : α → ℕ} {b : α → List Bool}
    (hs : ComputableInPolyTime s₂ enc encUnary)
    (hb : ComputableInPolyTime b enc encBits)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => dmaSumGetEnd (s₂ x) (b x) (r x)) enc encUnary := by
  unfold dmaSumGetEnd; fun_prop

/-- `dmaSumGetVis` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dmaSumGetVis {α : Type} {enc : α ↪ List Bool}
    {s₂ r q : α → ℕ} {b : α → List Bool}
    (hs : ComputableInPolyTime s₂ enc encUnary)
    (hb : ComputableInPolyTime b enc encBits)
    (hr : ComputableInPolyTime r enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => dmaSumGetVis (s₂ x) (b x) (r x) (q x)) enc encBool := by
  unfold dmaSumGetVis; fun_prop

/-- `dmaSumValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dmaSumValid {α : Type} {enc : α ↪ List Bool}
    {s₂ : α → ℕ} {b : α → List Bool}
    (hs : ComputableInPolyTime s₂ enc encUnary)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => dmaSumValid (s₂ x) (b x)) enc encBool := by
  unfold dmaSumValid
  exact ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)

/-- `rawDMASumNil` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawDMASumNil {α : Type} {enc : α ↪ List Bool}
    {s₂ : α → ℕ} (hs : ComputableInPolyTime s₂ enc encUnary) :
    ComputableInPolyTime (fun x => rawDMASumNil (s₂ x)) enc encBits := by
  unfold rawDMASumNil
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))
    ((ComputableInPolyTime.bitsReplicate false).comp (by fun_prop))

/-- `rawDMASumChar` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawDMASumChar {α : Type} {enc : α ↪ List Bool}
    {M₂ : α → RawDMA} {c : α → ℕ}
    (hM : ComputableInPolyTime M₂ enc encRawDMA)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rawDMASumChar (M₂ x) (c x)) enc encBits := by
  unfold rawDMASumChar
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))

/-- `rawDMASumComp` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawDMASumComp {α : Type} {enc : α ↪ List Bool}
    {s₂ : α → ℕ} {g₁ g₂ : α → List Bool}
    (hs : ComputableInPolyTime s₂ enc encUnary)
    (h1 : ComputableInPolyTime g₁ enc encBits)
    (h2 : ComputableInPolyTime g₂ enc encBits) :
    ComputableInPolyTime (fun x => rawDMASumComp (s₂ x) (g₁ x) (g₂ x)) enc encBits := by
  unfold rawDMASumComp
  refine ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) ?_)
  exact ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)

/-- `rawEvalDMASum` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawEvalDMASum {α : Type} {enc : α ↪ List Bool}
    {M₂ : α → RawDMA} {tbl : α → List Bool} {rhs : α → List (Bool × ℕ)}
    (hM : ComputableInPolyTime M₂ enc encRawDMA)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hrhs : ComputableInPolyTime rhs enc (encList encRawSym)) :
    ComputableInPolyTime (fun x => rawEvalDMASum (M₂ x) (tbl x) (rhs x)) enc encBits := by
  unfold rawEvalDMASum
  let step : (RawDMA × List Bool) → List Bool → (Bool × ℕ) → List Bool :=
    fun p acc sym => rawDMASumComp p.1.1 acc
      (if sym.1 then rawDMASumChar p.1 sym.2
       else bitSlice p.2 (sym.2 * dmaSumWidth p.1.1) (dmaSumWidth p.1.1))
  have hstep : ComputableInPolyTime
      (fun q : ((RawDMA × List Bool) × List Bool) × (Bool × ℕ) => step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encRawDMA encBits) encBits) encRawSym) encBits := by
    unfold step; fun_prop
  have hB : PolyBounded (fun x => (enc x).length) (fun x => dmaSumWidth (M₂ x).1) :=
    ComputableInPolyTime.polyBounded (by fun_prop)
  have hstates : ∀ x, ∀ i ≤ (rhs x).length,
      (encBits (((rhs x).take i).foldl (step (M₂ x, tbl x)) (rawDMASumNil (M₂ x).1))).length ≤
        dmaSumWidth (M₂ x).1 := by
    intro x i _
    have hlen : ∀ (l : List (Bool × ℕ)) (acc : List Bool), acc.length = dmaSumWidth (M₂ x).1 →
        (l.foldl (step (M₂ x, tbl x)) acc).length = dmaSumWidth (M₂ x).1 := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons hd tl ih =>
        intro acc _
        exact ih _ (rawDMASumComp_length _ _ _)
    simp only [encBits_apply, hlen _ _ (rawDMASumNil_length _), le_refl]
  exact ComputableInPolyTime.foldlWith (encA := encRawSym) (encB := encBits)
    (encL := encList encRawSym) (encP := encPair encRawDMA encBits)
    (hM.prod htbl) hrhs (by fun_prop) hstep hB hstates

end

end Papers.arxiv_1910_09072
