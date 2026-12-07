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

public import Papers.arxiv_1910_09072.TypeCheckingAuto
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Data.Set.Card

/-!
# Type-Checking Instance Encoding, Thermometer Bit-Slices, and Savitch Helpers

This module provides the concrete polynomial-size bit-string encoding `encTypeCheckingInstance` of
`TypeCheckingInstance`, canonical thermometer bit-slice primitives for `Fin N`, the universal
Savitch-to-`PSPACE` reachability bridge, and polynomial-time raw operations on `FinDMA` and
`domainNBA`.

## Main definitions
- `Papers.arxiv_1910_09072.RawDMA`, `RawTrans`, `RawNBT`, `RawTCInstance`, `toRawTC`, `encRawTC`,
  `encTypeCheckingInstance`: injective plain-tuple encoding of type-checking instances.
- `Papers.arxiv_1910_09072.encFin`, `encTherm`, `isValidFin`, `readNat`, `bitSlice`,
  `singletonBits`, `padTo`: fixed-width bit-slice primitives for `Fin N`.
- `Papers.arxiv_1910_09072.rawDMATrans`, `rawMatchesAccSet`, `rawDomainNumStates`,
  `rawDomainInit`, `rawDomainAccept`, `rawDomainStep`: polynomial-time raw operations matching
  `FinDMA` and `domainNBA`.

## Main results
- `Papers.arxiv_1910_09072.getD_eq_getElem`: shared in-bounds `List.getD` indexing helper.
- `Papers.arxiv_1910_09072.toRawTC_injective`: injectivity of `toRawTC`.
- `Papers.arxiv_1910_09072.isValidFin_iff`: thermometer bit-slice bijection with `Fin N`.
- `Papers.arxiv_1910_09072.savitch_iff_reflTransGen`, `setOf_savitch_mem_PSPACE`: Savitch
  reachability at depth `w` decides `ReflTransGen` in `PSPACE`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Cslib.Complexity Cslib.Reachability Turing.MultiTapeTM

public section

/-! ### Small List Helpers -/

theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

/-! ### Raw Plain-Tuple Representation and Injective Encoding -/

/-- Plain-tuple encoding carrier for a `FinDMA`: `(numStates, init, transTable, accSets)`. -/
abbrev RawDMA : Type :=
  ℕ × ℕ × List (List ℕ) × List (List ℕ)

/-- Plain-tuple encoding carrier for one `FinNBT` transition `(s, c, s', rhsList)`. -/
abbrev RawTrans : Type :=
  ℕ × ℕ × ℕ × List (List (Bool × ℕ))

/-- Plain-tuple encoding carrier for a `FinNBT`:
`(numStates, numVars, outVar, init, accept, trans)`. -/
abbrev RawNBT : Type :=
  ℕ × ℕ × ℕ × List ℕ × List ℕ × List RawTrans

/-- Plain-tuple encoding carrier for a `TypeCheckingInstance`. -/
abbrev RawTCInstance : Type :=
  ℕ × ℕ × RawDMA × RawNBT × RawDMA

/-- Convert a concrete `FinDMA` into its raw tuple representation. -/
@[expose] def rawDMA {a : ℕ} (M : FinDMA a) : RawDMA :=
  (M.numStates, M.init.val,
    (List.finRange M.numStates).map fun q =>
      (List.finRange a).map fun c => (M.trans q c).val,
    M.accSets.map fun F => F.map Fin.val)

theorem rawDMA_numStates {a : ℕ} (M : FinDMA a) : (rawDMA M).1 = M.numStates := rfl
theorem rawDMA_init {a : ℕ} (M : FinDMA a) : (rawDMA M).2.1 = M.init.val := rfl
theorem rawDMA_accSets {a : ℕ} (M : FinDMA a) :
    (rawDMA M).2.2.2 = M.accSets.map fun F => F.map Fin.val := rfl

/-- Convert one SST right-hand-side symbol into a tagged natural `(isLiteral, val)`. -/
@[expose] def rawSym {x b : ℕ} : Fin x ⊕ Fin b → Bool × ℕ
  | Sum.inl v => (false, v.val)
  | Sum.inr c => (true, c.val)

theorem rawSym_inl {x b : ℕ} (v : Fin x) : (rawSym (b := b) (Sum.inl v)) = (false, v.val) := rfl
theorem rawSym_inr {x b : ℕ} (c : Fin b) : (rawSym (x := x) (Sum.inr c)) = (true, c.val) := rfl

/-- Convert a concrete `FinNBT` into its raw tuple representation. -/
@[expose] def rawNBT {a b : ℕ} (T : FinNBT a b) : RawNBT :=
  (T.numStates, T.numVars, T.outVar.val,
    T.init.map Fin.val, T.accept.map Fin.val,
    T.trans.map fun tr =>
      (tr.1.val, tr.2.1.val, tr.2.2.2.val,
        (List.finRange T.numVars).map fun y => (tr.2.2.1 y).map rawSym))

theorem rawNBT_numStates {a b : ℕ} (T : FinNBT a b) : (rawNBT T).1 = T.numStates := rfl
theorem rawNBT_numVars {a b : ℕ} (T : FinNBT a b) : (rawNBT T).2.1 = T.numVars := rfl
theorem rawNBT_outVar {a b : ℕ} (T : FinNBT a b) : (rawNBT T).2.2.1 = T.outVar.val := rfl
theorem rawNBT_init {a b : ℕ} (T : FinNBT a b) : (rawNBT T).2.2.2.1 = T.init.map Fin.val := rfl
theorem rawNBT_accept {a b : ℕ} (T : FinNBT a b) :
    (rawNBT T).2.2.2.2.1 = T.accept.map Fin.val := rfl
theorem rawNBT_trans {a b : ℕ} (T : FinNBT a b) :
    (rawNBT T).2.2.2.2.2 = T.trans.map fun tr =>
      (tr.1.val, tr.2.1.val, tr.2.2.2.val,
        (List.finRange T.numVars).map fun y => (tr.2.2.1 y).map rawSym) := rfl

/-- Convert a `TypeCheckingInstance` into its raw tuple representation. -/
@[expose] def toRawTC (inst : TypeCheckingInstance) : RawTCInstance :=
  (inst.inAlpha, inst.outAlpha, rawDMA inst.M₁, rawNBT inst.T, rawDMA inst.M₂)

theorem toRawTC_inAlpha (inst : TypeCheckingInstance) : (toRawTC inst).1 = inst.inAlpha := rfl
theorem toRawTC_outAlpha (inst : TypeCheckingInstance) : (toRawTC inst).2.1 = inst.outAlpha := rfl
theorem toRawTC_M1 (inst : TypeCheckingInstance) : (toRawTC inst).2.2.1 = rawDMA inst.M₁ := rfl
theorem toRawTC_T (inst : TypeCheckingInstance) : (toRawTC inst).2.2.2.1 = rawNBT inst.T := rfl
theorem toRawTC_M2 (inst : TypeCheckingInstance) : (toRawTC inst).2.2.2.2 = rawDMA inst.M₂ := rfl

/-- Encoding of `RawDMA` with unary indices. -/
abbrev encRawDMA : RawDMA ↪ List Bool :=
  encPair encUnary (encPair encUnary
    (encPair (encList (encList encUnary)) (encList (encList encUnary))))

/-- Encoding of one tagged SST symbol `(isLiteral, idx)`. -/
abbrev encRawSym : (Bool × ℕ) ↪ List Bool :=
  encPair encBool encUnary

/-- Encoding of one `RawTrans`. -/
abbrev encRawTrans : RawTrans ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encRawSym))))

/-- Encoding of `RawNBT` with unary indices. -/
abbrev encRawNBT : RawNBT ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encUnary) (encPair (encList encUnary) (encList encRawTrans)))))

/-- Encoding of `RawTCInstance` as a self-delimiting bit string. -/
abbrev encRawTC : RawTCInstance ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encRawDMA (encPair encRawNBT encRawDMA)))

private theorem rawSym_injective {x b : ℕ} : Function.Injective (rawSym (x := x) (b := b)) := by
  intro s₁ s₂ h
  cases s₁ with
  | inl v₁ =>
    cases s₂ with
    | inl v₂ => exact congrArg Sum.inl (Fin.ext (by simpa [rawSym] using h))
    | inr c₂ => simp [rawSym] at h
  | inr c₁ =>
    cases s₂ with
    | inl v₂ => simp [rawSym] at h
    | inr c₂ => exact congrArg Sum.inr (Fin.ext (by simpa [rawSym] using h))

private theorem rawDMA_injective {a : ℕ} : Function.Injective (rawDMA (a := a)) := by
  intro M₁ M₂ h
  rcases M₁ with ⟨n₁, i₁, tr₁, acc₁⟩
  rcases M₂ with ⟨n₂, i₂, tr₂, acc₂⟩
  simp only [rawDMA, Prod.mk.injEq] at h
  rcases h with ⟨hn, hi, htr, hacc⟩
  subst hn
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  have htr' : tr₁ = tr₂ := by
    funext q c
    have hrow := congrArg (fun L => L[q.val]?) htr
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [q.isLt]), List.getElem_finRange] at hrow
    simp only [Option.map_some, Option.some.injEq] at hrow
    have hcol := congrArg (fun L => L[c.val]?) hrow
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [c.isLt]), List.getElem_finRange] at hcol
    simp only [Option.map_some, Option.some.injEq] at hcol
    exact Fin.ext hcol
  have hacc' : acc₁ = acc₂ :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective) hacc
  subst htr' hacc'
  rfl

private theorem rawNBT_injective {a b : ℕ} : Function.Injective (rawNBT (a := a) (b := b)) := by
  intro T₁ T₂ h
  rcases T₁ with ⟨ns₁, nv₁, ov₁, in₁, ac₁, tr₁, hc₁, ha₁⟩
  rcases T₂ with ⟨ns₂, nv₂, ov₂, in₂, ac₂, tr₂, hc₂, ha₂⟩
  simp only [rawNBT, Prod.mk.injEq] at h
  rcases h with ⟨hns, hnv, hov, hin, hac, htr⟩
  subst hns hnv
  have hov' : ov₁ = ov₂ := Fin.ext hov
  have hin' : in₁ = in₂ := List.map_injective_iff.mpr Fin.val_injective hin
  have hac' : ac₁ = ac₂ := List.map_injective_iff.mpr Fin.val_injective hac
  have htr' : tr₁ = tr₂ := by
    refine List.map_injective_iff.mpr ?_ htr
    rintro ⟨s₁, c₁, u₁, s₁'⟩ ⟨s₂, c₂, u₂, s₂'⟩ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hs, hc, hs', hu⟩
    have hu' : u₁ = u₂ := by
      funext y
      have hrow := congrArg (fun L => L[y.val]?) hu
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [y.isLt]), List.getElem_finRange] at hrow
      simp only [Option.map_some, Option.some.injEq] at hrow
      exact List.map_injective_iff.mpr rawSym_injective hrow
    exact Prod.ext (Fin.ext hs) (Prod.ext (Fin.ext hc) (Prod.ext hu' (Fin.ext hs')))
  subst hov' hin' hac' htr'
  rfl

/-- `toRawTC` is injective on `TypeCheckingInstance`. -/
theorem toRawTC_injective : Function.Injective toRawTC := by
  intro x₁ x₂ h
  rcases x₁ with ⟨a₁, b₁, M1₁, T₁, M2₁⟩
  rcases x₂ with ⟨a₂, b₂, M1₂, T₂, M2₂⟩
  simp only [toRawTC, Prod.mk.injEq] at h
  rcases h with ⟨ha, hb, hM1, hT, hM2⟩
  subst ha hb
  rw [rawDMA_injective hM1, rawNBT_injective hT, rawDMA_injective hM2]

/-- Injective polynomial-size bit-string encoding of `TypeCheckingInstance`. -/
@[expose] def encTypeCheckingInstance : TypeCheckingInstance ↪ List Bool :=
  ⟨fun inst => encRawTC (toRawTC inst), fun _ _ h => toRawTC_injective (encRawTC.injective h)⟩

/-! ### Thermometer Bit-Slice Primitives for `Fin N` -/

/-- Canonical `N`-bit thermometer encoding of `k : Fin N`: `k` `true`s then `N - k` `false`s. -/
@[expose] def encFin (N : ℕ) (k : Fin N) : List Bool :=
  List.replicate k.val true ++ List.replicate (N - k.val) false

/-- Canonical `N`-bit thermometer encoding of `v : ℕ` (clamped at `N`). -/
@[expose] def encTherm (N v : ℕ) : List Bool :=
  List.replicate (min v N) true ++ List.replicate (N - min v N) false

/-- Validity predicate for a canonical `N`-bit thermometer encoding of an element of `Fin N`. -/
@[expose] def isValidFin (N : ℕ) (s : List Bool) : Bool :=
  decide (0 < N) &&
    ((List.range (N - 1)).all fun i => s.getD i false || !s.getD (i + 1) false) &&
    !s.getD (N - 1) false

/-- Decode a thermometer bit slice via its count of `true` bits. -/
@[expose] def readNat (s : List Bool) : ℕ :=
  s.count true

/-- Extract a fixed-width bit slice `[off .. off + len)`. -/
@[expose] def bitSlice (b : List Bool) (off len : ℕ) : List Bool :=
  (b.drop off).take len

/-- Single-bit indicator word of length `N` with `true` only at position `idx`. -/
@[expose] def singletonBits (N idx : ℕ) : List Bool :=
  (List.range N).map fun r => r == idx

/-- Pad or truncate a bit string to exact length `n`. -/
@[expose] def padTo (n : ℕ) (b : List Bool) : List Bool :=
  b.take n ++ List.replicate (n - b.length) false

theorem encFin_length (N : ℕ) (k : Fin N) : (encFin N k).length = N := by
  simp only [encFin, List.length_append, List.length_replicate]; omega

theorem encTherm_length (N v : ℕ) : (encTherm N v).length = N := by
  simp only [encTherm, List.length_append, List.length_replicate]; omega

theorem encTherm_eq_encFin (N : ℕ) (k : Fin N) : encTherm N k.val = encFin N k := by
  simp [encTherm, encFin]

theorem readNat_encFin (N : ℕ) (k : Fin N) : readNat (encFin N k) = k.val := by
  simp [readNat, encFin, List.count_append, List.count_replicate]

theorem readNat_encTherm (N v : ℕ) (hv : v ≤ N) : readNat (encTherm N v) = v := by
  simp [readNat, encTherm, Nat.min_eq_left hv, List.count_append, List.count_replicate]

theorem bitSlice_append_left {a b : List Bool} {off len : ℕ} (h : off + len ≤ a.length) :
    bitSlice (a ++ b) off len = bitSlice a off len := by
  simp only [bitSlice, List.drop_append]
  rw [List.take_append_of_le_length (by simp; omega)]

theorem bitSlice_append_right {a b : List Bool} {off len : ℕ} (h : a.length ≤ off) :
    bitSlice (a ++ b) off len = bitSlice b (off - a.length) len := by
  simp only [bitSlice, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

theorem bitSlice_self {a : List Bool} : bitSlice a 0 a.length = a := by
  simp [bitSlice]

theorem bitSlice_length (b : List Bool) (off len : ℕ) :
    (bitSlice b off len).length = min len (b.length - off) := by
  simp [bitSlice]

theorem bitSlice_length_of_le {b : List Bool} {off len : ℕ} (h : off + len ≤ b.length) :
    (bitSlice b off len).length = len := by
  simp only [bitSlice, List.length_take, List.length_drop]; omega

theorem bitSlice_getElem {b : List Bool} {off len i : ℕ}
    (hi : i < (bitSlice b off len).length) :
    (bitSlice b off len)[i]'hi = b[off + i]'(by
      simp only [bitSlice, List.length_take, List.length_drop] at hi; omega) := by
  simp [bitSlice]

theorem bitSlice_getD {b : List Bool} {off len i : ℕ} (hi : i < len) :
    (bitSlice b off len).getD i false = b.getD (off + i) false := by
  simp only [bitSlice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi,
    ↓reduceIte]

theorem bitSlice_zero_len (b : List Bool) (off : ℕ) : bitSlice b off 0 = [] := by
  simp [bitSlice]

theorem bitSlice_append_split {b : List Bool} {n m : ℕ} (h : b.length = n + m) :
    b = bitSlice b 0 n ++ bitSlice b n m := by
  simp only [bitSlice, List.drop_zero]
  have htake : (b.drop n).take m = b.drop n := List.take_of_length_le (by simp [h])
  rw [htake, List.take_append_drop]

theorem singletonBits_length (N idx : ℕ) : (singletonBits N idx).length = N := by
  simp [singletonBits]

theorem singletonBits_getElem {N idx r : ℕ} (hr : r < (singletonBits N idx).length) :
    (singletonBits N idx)[r]'hr = (r == idx) := by
  simp [singletonBits]

theorem singletonBits_getD {N idx r : ℕ} (hr : r < N) :
    (singletonBits N idx).getD r false = (r == idx) := by
  rw [getD_eq_getElem _ _ (by simp [singletonBits, hr])]
  simp [singletonBits]

theorem padTo_length (n : ℕ) (b : List Bool) : (padTo n b).length = n := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]; omega

theorem padTo_eq {n : ℕ} {b : List Bool} (hb : b.length = n) : padTo n b = b := by
  simp [padTo, hb]

theorem flatMap_encFin_slice {d m : ℕ} (f : Fin d → Fin m) (q : Fin d) :
    bitSlice ((List.finRange d).flatMap fun i => encFin m (f i)) (q.val * m) m =
      encFin m (f q) := by
  have hlen_prefix : ∀ k ≤ d,
      (((List.finRange d).take k).flatMap fun i => encFin m (f i)).length = k * m := by
    intro k hk
    rw [List.length_flatMap]
    have hmap : List.map (fun i => (encFin m (f i)).length) ((List.finRange d).take k) =
        List.replicate k m := by
      refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun j hj1 hj2 => ?_
      simp [encFin_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hdrop : (List.finRange d).drop q.val = q :: (List.finRange d).drop (q.val + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [q.isLt])]; simp
  conv_lhs => rw [← List.take_append_drop q.val (List.finRange d), hdrop,
    List.flatMap_append, List.flatMap_cons]
  rw [bitSlice_append_right (by rw [hlen_prefix q.val (Nat.le_of_lt q.isLt)]),
    hlen_prefix q.val (Nat.le_of_lt q.isLt), Nat.sub_self,
    bitSlice_append_left (by simp [encFin_length])]
  simp [bitSlice, encFin_length]

theorem isValidFin_iff {N : ℕ} {s : List Bool} (hlen : s.length = N) :
    isValidFin N s = true ↔ ∃ k : Fin N, s = encFin N k := by
  constructor
  · intro h
    simp only [isValidFin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hpos, hmono⟩, hlast⟩
    have hstep : ∀ i (hi : i + 1 < N),
        s[i + 1]'(by omega) = true → s[i]'(by omega) = true := by
      intro i hi h1
      have hm := hmono i (by omega)
      rw [getD_eq_getElem _ _ (by omega : i < s.length),
        getD_eq_getElem _ _ (by omega : i + 1 < s.length)] at hm
      rcases hm with h0 | h0
      · exact h0
      · rw [h1] at h0; cases h0
    have hanti : ∀ i j (hij : i ≤ j) (hj : j < N),
        s[j]'(by omega) = true → s[i]'(by omega) = true := by
      intro i j hij hj hjt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => exact hjt
      | succ d ih =>
        exact ih (by omega) (by omega) (hstep (i + d) (by omega) hjt)
    have hlast_f : s[N - 1]'(by omega) = false := by
      rwa [getD_eq_getElem _ _ (by omega)] at hlast
    have hlt_count : s.count true < N := by
      have hne : ∃ b ∈ s, b ≠ true := ⟨s[N - 1]'(by omega), List.getElem_mem _, by simp [hlast_f]⟩
      have hnot : ¬ (∀ b ∈ s, b = true) := fun hall => by
        obtain ⟨b, hb, hbn⟩ := hne; exact hbn (hall b hb)
      have hle : s.count true ≤ s.length := List.count_le_length
      by_contra hge
      have heq : s.count true = s.length := by omega
      exact hnot fun b hb => (List.count_eq_length.mp heq b hb).symm
    refine ⟨⟨s.count true, hlt_count⟩, ?_⟩
    apply List.ext_getElem
    · rw [encFin_length]; exact hlen
    · intro i hi1 hi2
      have hiN : i < N := by omega
      have hget_enc : (encFin N ⟨s.count true, hlt_count⟩)[i]'hi2 =
          decide (i < s.count true) := by
        unfold encFin at hi2 ⊢
        by_cases hlt : i < s.count true
        · rw [List.getElem_append_left (by simp; omega)]; simp [hlt]
        · rw [List.getElem_append_right (by simp; omega)]; simp [hlt]
      rw [hget_enc]
      cases hsi : s[i]'hi1 with
      | true =>
        symm; rw [decide_eq_true_eq]
        have htake : (s.take (i + 1)).count true = (s.take (i + 1)).length :=
          List.count_eq_length.mpr fun b hb => by
            rw [List.mem_iff_getElem] at hb
            obtain ⟨j, hj, rfl⟩ := hb
            simp only [List.length_take, Nat.lt_min] at hj
            simp only [List.getElem_take]
            exact (hanti j i (by omega) hiN hsi).symm
        have hlen_t : (s.take (i + 1)).length = i + 1 := by simp; omega
        have hle : (s.take (i + 1)).count true ≤ s.count true := by
          conv_rhs => rw [← List.take_append_drop (i + 1) s]
          rw [List.count_append]; omega
        rw [htake, hlen_t] at hle; omega
      | false =>
        symm; rw [decide_eq_false_iff_not]
        have hdrop : (s.drop i).count true = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨j, hj, hjeq⟩ := hmem
          simp only [List.length_drop] at hj
          simp only [List.getElem_drop] at hjeq
          have := hanti i (i + j) (by omega) (by omega) hjeq
          rw [hsi] at this; cases this
        have htot : s.count true = (s.take i).count true + (s.drop i).count true := by
          conv_lhs => rw [← List.take_append_drop i s]
          rw [List.count_append]
        have hle : (s.take i).count true ≤ i :=
          List.count_le_length.trans (by simp)
        omega
  · rintro ⟨k, rfl⟩
    simp only [isValidFin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    have hklt := k.isLt
    have hget : ∀ i < N, (encFin N k).getD i false = decide (i < k.val) := by
      intro i hi
      have hlen_k : i < (encFin N k).length := by rw [encFin_length]; exact hi
      rw [getD_eq_getElem _ _ hlen_k]
      unfold encFin at hlen_k ⊢
      by_cases hlt : i < k.val
      · rw [List.getElem_append_left (by simp; omega)]; simp [hlt]
      · rw [List.getElem_append_right (by simp; omega)]; simp [hlt]
    refine ⟨⟨by omega, fun i hi => ?_⟩, ?_⟩
    · rw [hget i (by omega), hget (i + 1) (by omega)]
      by_cases hlt : i < k.val
      · left; simp [hlt]
      · right; simp [show ¬ i + 1 < k.val by omega]
    · rw [hget (N - 1) (by omega)]
      simp [show ¬ N - 1 < k.val by omega]

theorem isValidFin_encFin (N : ℕ) (k : Fin N) : isValidFin N (encFin N k) = true :=
  (isValidFin_iff (encFin_length N k)).mpr ⟨k, rfl⟩

/-! ### Polynomial-Time Certificates for Bit-Slice & Thermometer Helpers -/

@[fun_prop]
theorem computableInPolyTime_bitSlice {α : Type} {enc : α ↪ List Bool}
    {b : α → List Bool} {off len : α → ℕ}
    (hb : ComputableInPolyTime b enc encBits)
    (hoff : ComputableInPolyTime off enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => bitSlice (b x) (off x) (len x)) enc encBits := by
  unfold bitSlice; fun_prop

@[fun_prop]
theorem computableInPolyTime_readNat {α : Type} {enc : α ↪ List Bool}
    {s : α → List Bool} (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => readNat (s x)) enc encUnary := by
  unfold readNat; fun_prop

@[fun_prop]
theorem computableInPolyTime_isValidFin {α : Type} {enc : α ↪ List Bool}
    {N : α → ℕ} {s : α → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => isValidFin (N x) (s x)) enc encBool := by
  unfold isValidFin
  have h1 : ComputableInPolyTime (fun x => decide (0 < N x)) enc encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun x =>
      (List.range (N x - 1)).all fun i => (s x).getD i false || !(s x).getD (i + 1) false)
      enc encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime (fun x => !(s x).getD (N x - 1) false) enc encBool := by fun_prop
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

@[fun_prop]
theorem computableInPolyTime_encTherm {α : Type} {enc : α ↪ List Bool}
    {N v : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => encTherm (N x) (v x)) enc encBits := by
  unfold encTherm
  have hmin : ComputableInPolyTime (fun x => min (v x) (N x)) enc encUnary :=
    ComputableInPolyTime.unary_min.comp (hv.prod hN)
  have hsub : ComputableInPolyTime (fun x => N x - min (v x) (N x)) enc encUnary :=
    ComputableInPolyTime.unary_sub.comp (hN.prod hmin)
  exact ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.bitsReplicate true).comp hmin)
    ((ComputableInPolyTime.bitsReplicate false).comp hsub)

@[fun_prop]
theorem computableInPolyTime_singletonBits {α : Type} {enc : α ↪ List Bool}
    {N idx : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x => singletonBits (N x) (idx x)) enc encBits := by
  unfold singletonBits
  exact ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_padTo {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {b : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => padTo (n x) (b x)) enc encBits := by
  unfold padTo
  have hsub : ComputableInPolyTime (fun x => n x - (b x).length) enc encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (hn.prod (ComputableInPolyTime.length_bits.comp hb))
  exact ComputableInPolyTime.bitsAppend (by fun_prop)
    ((ComputableInPolyTime.bitsReplicate false).comp hsub)

/-! ### Universal Savitch-to-`ReflTransGen` and `PSPACE` Reachability Helpers -/

/-- At depth `w`, `savitch edge w w u v` decides arbitrary `ReflTransGen` reachability on words of
width `w`. -/
theorem savitch_iff_reflTransGen {edge : List Bool → List Bool → Bool} {w : ℕ}
    {u v : List Bool} (hu : u.length = w) (hv : v.length = w) :
    savitch edge w w u v = true ↔
      Relation.ReflTransGen (fun a b => a.length = w ∧ b.length = w ∧ edge a b = true) u v := by
  rw [savitch_iff hu hv]
  symm
  refine Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le ?_
  have hsub : {x : List Bool | Relation.ReflTransGen
      (fun a b => a.length = w ∧ b.length = w ∧ edge a b = true) u x} ⊆
      {x : List Bool | x ∈ Cslib.BitString.enumList w} := by
    intro x hx
    rw [Set.mem_ofPred_eq, Cslib.BitString.mem_enumList]
    induction hx with
    | refl => exact hu
    | tail _ hstep _ => exact hstep.2.1
  calc _ ≤ ({x : List Bool | x ∈ Cslib.BitString.enumList w}).encard := Set.encard_le_encard hsub
    _ ≤ ((Cslib.BitString.enumList w).toFinset : Set (List Bool)).encard := by
      refine Set.encard_le_encard fun x hx => ?_
      simpa using hx
    _ = ((Cslib.BitString.enumList w).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((Cslib.BitString.enumList w).length : ℕ∞) := by
      exact_mod_cast List.toFinset_card_le _
    _ = (2 ^ w : ℕ∞) := by simp [Cslib.BitString.length_enumList]
    _ ≤ (2 ^ w : ℕ∞) + 1 := le_self_add

/-- Any reachability predicate whose edge test, width, and endpoints are polynomial-time computable
belongs to `PSPACE`. -/
theorem setOf_savitch_mem_PSPACE {γ π : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}
    {edge : π → List Bool → List Bool → Bool}
    (hedge : ComputableInPolyTime (fun q : π × List Bool × List Bool => edge q.1 q.2.1 q.2.2)
      (encEdgeArgs encP) encBool)
    {par : γ → π} {width : γ → ℕ} {src dst : γ → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hwidth : ComputableInPolyTime width encIn encUnary)
    (hsrc_pt : ComputableInPolyTime src encIn encBits)
    (hdst_pt : ComputableInPolyTime dst encIn encBits)
    (hsrc : ∀ x, (src x).length = width x) (hdst : ∀ x, (dst x).length = width x) :
    { x | savitch (edge (par x)) (width x) (width x) (src x) (dst x) = true } ∈ PSPACE encIn := by
  have hin : ComputableInPolyTime
      (fun x => (par x, width x, width x, src x, dst x)) encIn (encArgs encP) :=
    hpar.prod (hwidth.prod (hwidth.prod (hsrc_pt.prod hdst_pt)))
  obtain ⟨t, s, hs, hc⟩ := exists_polyBounded_space_savitch hedge hin hsrc hdst
  exact mem_PSPACE_of_computableInTimeAndSpace hs hc fun _ => Iff.rfl

/-! ### Raw Operations on `RawDMA` and `domainNBA` -/

/-- Raw DMA transition lookup `δ(q, c)` from a `RawDMA` transition table. -/
@[expose] def rawDMATrans (M : RawDMA) (q c : ℕ) : ℕ :=
  (M.2.2.1.getD q []).getD c 0

/-- Raw Muller acceptance-set match check against a `List Bool` visited-state bitmask. -/
@[expose] def rawMatchesAccSet (M : RawDMA) (seen : List Bool) : Bool :=
  M.2.2.2.any fun F =>
    (List.range M.1).all fun r => seen.getD r false == F.any (· == r)

theorem rawDMATrans_rawDMA {a : ℕ} (M : FinDMA a) (q : Fin M.numStates) (c : Fin a) :
    rawDMATrans (rawDMA M) q.val c.val = (M.trans q c).val := by
  simp only [rawDMATrans, rawDMA]
  rw [getD_eq_getElem (List.map _ _) [] (by simp [q.isLt])]
  simp only [List.getElem_map, List.getElem_finRange]
  rw [getD_eq_getElem (List.map _ _) 0 (by simp [c.isLt])]
  simp

theorem rawMatchesAccSet_rawDMA {a : ℕ} (M : FinDMA a) (seen : List Bool) :
    rawMatchesAccSet (rawDMA M) seen =
      matchesAccSet M (fun r => seen.getD r.val false) := by
  simp only [rawMatchesAccSet, matchesAccSet_eq_any, rawDMA, List.any_map, Function.comp_def]
  congr 1; funext F
  rw [← map_finRange_val, List.all_map]
  congr 1; funext r
  simp only [Function.comp_def]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Fin.val_inj]

/-- Number of states of `domainNBA` computed directly from `RawNBT`. -/
@[expose] def rawDomainNumStates (T : RawNBT) : ℕ :=
  T.1 * (T.2.1 + 1) * 3

theorem rawDomainNumStates_rawNBT {a b : ℕ} (T : FinNBT a b) :
    rawDomainNumStates (rawNBT T) = domainNumStates T := rfl

/-- Raw initial-state predicate of `domainNBA`. -/
@[expose] def rawDomainInit (T : RawNBT) (q : ℕ) : Bool :=
  let pair := q / 3
  let x := T.2.1
  let st := pair / (x + 1)
  let opt := pair % (x + 1)
  let ph := q % 3
  T.2.2.2.1.any (· == st) && (opt == 0) && (ph == 0)

/-- Raw accepting-state predicate of `domainNBA`. -/
@[expose] def rawDomainAccept (_T : RawNBT) (q : ℕ) : Bool :=
  q % 3 == 2

theorem rawDomainAccept_eq (T : RawNBT) (q : ℕ) : rawDomainAccept T q = (q % 3 == 2) := rfl

/-- Raw transition predicate of `domainNBA`. -/
@[expose] def rawDomainStep (T : RawNBT) (q c q' : ℕ) : Bool :=
  let x := T.2.1
  let outV := T.2.2.1
  let acc := T.2.2.2.2.1
  let trs := T.2.2.2.2.2
  let st := (q / 3) / (x + 1)
  let opt := (q / 3) % (x + 1)
  let ph := q % 3
  let st' := (q' / 3) / (x + 1)
  let opt' := (q' / 3) % (x + 1)
  let ph' := q' % 3
  trs.any fun tr =>
    (tr.1 == st) && (tr.2.1 == c) && (tr.2.2.1 == st') &&
    let rhsList := tr.2.2.2
    let tail := (rhsList.getD outV []).tail
    if ph == 1 then
      if opt == 0 then
        ((tail.any fun sym => sym.1) && (opt' == 0) && (ph' == 2)) ||
        ((List.range x).any fun y =>
          (y != outV) && ((rhsList.getD y []).any fun sym => sym.1) &&
          (opt' == y + 1) && (ph' == 1)) ||
        ((opt' == 0) && (ph' == 1))
      else
        let v := opt - 1
        ((tail.any fun sym => !sym.1 && (sym.2 == v)) && (opt' == 0) && (ph' == 2)) ||
        ((List.range x).any fun y =>
          (y != outV) && ((rhsList.getD y []).any fun sym => !sym.1 && (sym.2 == v)) &&
          (opt' == y + 1) && (ph' == 1))
    else
      (opt == 0) && (opt' == 0) && (ph' == if acc.any (· == st) then 1 else 0)

private def optFinVal {x : ℕ} : Option (Fin x) → ℕ
  | none => 0
  | some v => v.val + 1

theorem rawDomainInit_rawNBT {a b : ℕ} (T : FinNBT a b) (q : Fin (domainNumStates T)) :
    rawDomainInit (rawNBT T) q.val = (domainNBA T).init q := by
  have ⟨hst, hopt, hph⟩ := domainStateEquiv_symm_vals (s := T.numStates) (x := T.numVars) q
  rw [domainNBA_init]
  simp only [rawDomainInit, rawNBT]
  generalize (domainStateEquiv T.numStates T.numVars).symm q = d at hst hopt hph ⊢
  rw [← hst, ← hopt, ← hph]
  have h1 : (List.map Fin.val T.init).any (· == d.1.val) = decide (d.1 ∈ T.init) :=
    Bool.eq_iff_iff.mpr (by simp [Fin.val_inj])
  have h3 : (d.2.2.val == 0) = decide (d.2.2.val = 0) := Bool.eq_iff_iff.mpr (by simp)
  rw [h1, h3]
  cases d.2.1 <;> rfl

theorem rawDomainAccept_rawNBT {a b : ℕ} (T : FinNBT a b) (q : Fin (domainNumStates T)) :
    rawDomainAccept (rawNBT T) q.val = (domainNBA T).accept q := by
  have ⟨_, _, hph⟩ := domainStateEquiv_symm_vals (s := T.numStates) (x := T.numVars) q
  rw [domainNBA_accept]
  simp only [rawDomainAccept, ← hph]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem rawSym_isRight {x b : ℕ} (s : Fin x ⊕ Fin b) : (rawSym s).1 = s.isRight := by
  cases s <;> rfl

private theorem rawSym_eq_inl {x b : ℕ} (s : Fin x ⊕ Fin b) (v : Fin x) :
    (!(rawSym s).1 && ((rawSym s).2 == v.val)) = decide (s = Sum.inl v) := by
  cases s with
  | inl w => exact Bool.eq_iff_iff.mpr (by simp [rawSym, Fin.ext_iff])
  | inr c => simp [rawSym]

theorem rawDomainStep_rawNBT {a b : ℕ} (T : FinNBT a b) (q : Fin (domainNumStates T))
    (c : Fin a) (q' : Fin (domainNumStates T)) :
    rawDomainStep (rawNBT T) q.val c.val q'.val = (domainNBA T).trans q c q' := by
  have ⟨hst, hopt, hph⟩ := domainStateEquiv_symm_vals (s := T.numStates) (x := T.numVars) q
  have ⟨hst', hopt', hph'⟩ := domainStateEquiv_symm_vals (s := T.numStates) (x := T.numVars) q'
  rw [domainNBA_trans]
  simp only [rawDomainStep, rawNBT]
  generalize (domainStateEquiv T.numStates T.numVars).symm q = d at hst hopt hph ⊢
  generalize (domainStateEquiv T.numStates T.numVars).symm q' = d' at hst' hopt' hph' ⊢
  change optFinVal d.2.1 = _ at hopt
  change optFinVal d'.2.1 = _ at hopt'
  rw [List.any_map]
  congr 1; funext tr
  simp only [Function.comp_def, ← hst, ← hopt, ← hph, ← hst', ← hopt', ← hph']
  have hget : ∀ y : Fin T.numVars,
      (List.map (fun y => List.map rawSym (tr.2.2.1 y)) (List.finRange T.numVars)).getD y.val [] =
        List.map rawSym (tr.2.2.1 y) := fun y => by
    rw [getD_eq_getElem _ _ (by simp [y.isLt])]; simp
  have htail : ((List.map (fun y => List.map rawSym (tr.2.2.1 y))
      (List.finRange T.numVars)).getD T.outVar.val []).tail =
      List.map rawSym (tr.2.2.1 T.outVar).tail := by
    rw [hget T.outVar, ← List.map_tail]
  have htr_hd : ((tr.1.val == d.1.val) && (tr.2.1.val == c.val) && (tr.2.2.2.val == d'.1.val)) =
      (decide (tr.1 = d.1) && decide (tr.2.1 = c) && decide (tr.2.2.2 = d'.1)) :=
    Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  have hopt'_none : (optFinVal d'.2.1 == 0) = decide (d'.2.1 = none) :=
    Bool.eq_iff_iff.mpr (by cases d'.2.1 <;> simp [optFinVal])
  have hph'_2 : (d'.2.2.val == 2) = decide (d'.2.2.val = 2) := Bool.eq_iff_iff.mpr (by simp)
  have hph'_1 : (d'.2.2.val == 1) = decide (d'.2.2.val = 1) := Bool.eq_iff_iff.mpr (by simp)
  rw [htr_hd, htail]
  congr 1
  by_cases hph1 : d.2.2.val = 1
  · simp only [hph1, beq_self_eq_true, ↓reduceIte]
    cases htok : d.2.1 with
    | none =>
      have h0v : optFinVal (none : Option (Fin T.numVars)) = 0 := rfl
      simp only [h0v, beq_self_eq_true, ↓reduceIte]
      have h1 : (List.map rawSym (tr.2.2.1 T.outVar).tail).any (fun sym => sym.1) =
          (tr.2.2.1 T.outVar).tail.any fun sym => sym.isRight := by
        rw [List.any_map]; congr 1; funext s; exact rawSym_isRight s
      have hrange : ((List.range T.numVars).any fun y =>
          (y != T.outVar.val) &&
            (((List.map (fun y => List.map rawSym (tr.2.2.1 y))
              (List.finRange T.numVars)).getD y []).any fun sym => sym.1) &&
            (optFinVal d'.2.1 == y + 1) &&
            (d'.2.2.val == 1)) =
          ((List.finRange T.numVars).any fun y =>
            decide (y ≠ T.outVar) && ((tr.2.2.1 y).any fun sym => sym.isRight) &&
            decide (d'.2.1 = some y) && decide (d'.2.2.val = 1)) := by
        rw [← map_finRange_val, List.any_map]
        congr 1; funext y
        simp only [Function.comp_def, hget y, List.any_map, hph'_1]
        have hr : (List.any (tr.2.2.1 y) (fun sym => (rawSym sym).1)) =
            (tr.2.2.1 y).any fun sym => sym.isRight := by
          congr 1; funext s; exact rawSym_isRight s
        have hne : (y.val != T.outVar.val) = decide (y ≠ T.outVar) :=
          Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
        have hsome : (optFinVal d'.2.1 == y.val + 1) = decide (d'.2.1 = some y) :=
          Bool.eq_iff_iff.mpr (by cases d'.2.1 <;> simp [optFinVal, Fin.ext_iff])
        rw [hr, hne, hsome]
      rw [hrange, h1, hopt'_none, hph'_2, hph'_1]
    | some v =>
      have hsv : optFinVal (some v) = v.val + 1 := rfl
      simp only [hsv, Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel]
      have h1 : (List.map rawSym (tr.2.2.1 T.outVar).tail).any
          (fun sym => !sym.1 && (sym.2 == v.val)) =
          (tr.2.2.1 T.outVar).tail.any fun sym => decide (sym = Sum.inl v) := by
        rw [List.any_map]; congr 1; funext s; exact rawSym_eq_inl s v
      have hrange : ((List.range T.numVars).any fun y =>
          (y != T.outVar.val) &&
            (((List.map (fun y => List.map rawSym (tr.2.2.1 y))
              (List.finRange T.numVars)).getD y []).any fun sym => !sym.1 && (sym.2 == v.val)) &&
            (optFinVal d'.2.1 == y + 1) &&
            (d'.2.2.val == 1)) =
          ((List.finRange T.numVars).any fun y =>
            decide (y ≠ T.outVar) && ((tr.2.2.1 y).any fun sym => decide (sym = Sum.inl v)) &&
            decide (d'.2.1 = some y) && decide (d'.2.2.val = 1)) := by
        rw [← map_finRange_val, List.any_map]
        congr 1; funext y
        simp only [Function.comp_def, hget y, List.any_map, hph'_1]
        have hr : (List.any (tr.2.2.1 y)
            (fun sym => !(rawSym sym).1 && ((rawSym sym).2 == v.val))) =
            (tr.2.2.1 y).any fun sym => decide (sym = Sum.inl v) := by
          congr 1; funext s; exact rawSym_eq_inl s v
        have hne : (y.val != T.outVar.val) = decide (y ≠ T.outVar) :=
          Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
        have hsome : (optFinVal d'.2.1 == y.val + 1) = decide (d'.2.1 = some y) :=
          Bool.eq_iff_iff.mpr (by cases d'.2.1 <;> simp [optFinVal, Fin.ext_iff])
        rw [hr, hne, hsome]
      rw [h1, hopt'_none, hph'_2, hrange]
  · simp only [hph1, beq_iff_eq, ↓reduceIte]
    have hopt_none : (optFinVal d.2.1 == 0) = decide (d.2.1 = none) :=
      Bool.eq_iff_iff.mpr (by cases d.2.1 <;> simp [optFinVal])
    have hacc : (List.map Fin.val T.accept).any (· == d.1.val) = decide (d.1 ∈ T.accept) :=
      Bool.eq_iff_iff.mpr (by simp [Fin.val_inj])
    rw [hopt_none, hopt'_none, hacc]
    by_cases hm : d.1 ∈ T.accept <;>
      (simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; congr 1)

/-! ### Polynomial-Time Certificates for Raw DMA and Domain NBA Operations -/

@[fun_prop]
theorem computableInPolyTime_rawDMATrans {α : Type} {enc : α ↪ List Bool}
    {M : α → RawDMA} {q c : α → ℕ}
    (hM : ComputableInPolyTime M enc encRawDMA)
    (hq : ComputableInPolyTime q enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rawDMATrans (M x) (q x) (c x)) enc encUnary := by
  unfold rawDMATrans; fun_prop

@[fun_prop]
theorem computableInPolyTime_rawMatchesAccSet {α : Type} {enc : α ↪ List Bool}
    {M : α → RawDMA} {seen : α → List Bool}
    (hM : ComputableInPolyTime M enc encRawDMA)
    (hseen : ComputableInPolyTime seen enc encBits) :
    ComputableInPolyTime (fun x => rawMatchesAccSet (M x) (seen x)) enc encBool := by
  unfold rawMatchesAccSet
  refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have h1 : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => (seen p.1.1).getD p.2 false)
      (encPair (encPair enc (encList encUnary)) encUnary) encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => p.1.2.any (· == p.2))
      (encPair (encPair enc (encList encUnary)) encUnary) encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.beq h1 h2

@[fun_prop]
theorem computableInPolyTime_rawDomainNumStates {α : Type} {enc : α ↪ List Bool}
    {T : α → RawNBT} (hT : ComputableInPolyTime T enc encRawNBT) :
    ComputableInPolyTime (fun x => rawDomainNumStates (T x)) enc encUnary := by
  unfold rawDomainNumStates; fun_prop

@[fun_prop]
theorem computableInPolyTime_rawDomainInit {α : Type} {enc : α ↪ List Bool}
    {T : α → RawNBT} {q : α → ℕ}
    (hT : ComputableInPolyTime T enc encRawNBT)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => rawDomainInit (T x) (q x)) enc encBool := by
  unfold rawDomainInit
  dsimp only
  have h1 : ComputableInPolyTime
      (fun x => (T x).2.2.2.1.any (· == (q x / 3) / ((T x).2.1 + 1))) enc encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun x => ((q x / 3) % ((T x).2.1 + 1) == 0) && (q x % 3 == 0)) enc encBool := by fun_prop
  convert ComputableInPolyTime.bool_and.comp (h1.prod h2) using 1
  funext x; simp [Bool.and_assoc]

@[fun_prop]
theorem computableInPolyTime_rawDomainStep {α : Type} {enc : α ↪ List Bool}
    {T : α → RawNBT} {q c q' : α → ℕ}
    (hT : ComputableInPolyTime T enc encRawNBT)
    (hq : ComputableInPolyTime q enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hq' : ComputableInPolyTime q' enc encUnary) :
    ComputableInPolyTime (fun x => rawDomainStep (T x) (q x) (c x) (q' x)) enc encBool := by
  unfold rawDomainStep
  dsimp only
  refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
  let encP := encPair enc encRawTrans
  have hhd : ComputableInPolyTime (fun p : α × RawTrans =>
      (p.2.1 == (q p.1 / 3) / ((T p.1).2.1 + 1)) && (p.2.2.1 == c p.1) &&
      (p.2.2.2.1 == (q' p.1 / 3) / ((T p.1).2.1 + 1))) encP encBool := by fun_prop
  have htail : ComputableInPolyTime (fun p : α × RawTrans =>
      (p.2.2.2.2.getD (T p.1).2.2.1 []).tail) encP (encList encRawSym) := by fun_prop
  have hcond_ph : ComputableInPolyTime (fun p : α × RawTrans => q p.1 % 3 == 1) encP encBool := by
    fun_prop
  have hcond_opt : ComputableInPolyTime
      (fun p : α × RawTrans => (q p.1 / 3) % ((T p.1).2.1 + 1) == 0) encP encBool := by fun_prop
  have hbr1a : ComputableInPolyTime (fun p : α × RawTrans =>
      ((p.2.2.2.2.getD (T p.1).2.2.1 []).tail.any fun sym => sym.1) &&
      ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) && (q' p.1 % 3 == 2)) encP encBool := by
    have ha : ComputableInPolyTime (fun p : α × RawTrans =>
        (p.2.2.2.2.getD (T p.1).2.2.1 []).tail.any fun sym => sym.1) encP encBool :=
      ComputableInPolyTime.anyWithInput htail (by fun_prop)
    have hb : ComputableInPolyTime (fun p : α × RawTrans =>
        ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) && (q' p.1 % 3 == 2)) encP encBool := by fun_prop
    convert ComputableInPolyTime.bool_and.comp (ha.prod hb) using 1
    funext _; simp [Bool.and_assoc]
  have hbr1b : ComputableInPolyTime (fun p : α × RawTrans =>
      (List.range (T p.1).2.1).any fun y =>
        (y != (T p.1).2.2.1) && ((p.2.2.2.2.getD y []).any fun sym => sym.1) &&
        ((q' p.1 / 3) % ((T p.1).2.1 + 1) == y + 1) && (q' p.1 % 3 == 1)) encP encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have ha : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        (r.1.2.2.2.2.getD r.2 []).any fun sym => sym.1) (encPair encP encUnary) encBool :=
      ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
    have h1 : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        r.2 != (T r.1.1).2.2.1) (encPair encP encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        ((q' r.1.1 / 3) % ((T r.1.1).2.1 + 1) == r.2 + 1) && (q' r.1.1 % 3 == 1))
        (encPair encP encUnary) encBool := by fun_prop
    convert ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod ha)).prod h2) using 1
    funext _; simp [Bool.and_assoc]
  have hbr1c : ComputableInPolyTime (fun p : α × RawTrans =>
      ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) && (q' p.1 % 3 == 1)) encP encBool := by fun_prop
  have hbr1 := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hbr1a hbr1b) hbr1c
  have hbr2a : ComputableInPolyTime (fun p : α × RawTrans =>
      ((p.2.2.2.2.getD (T p.1).2.2.1 []).tail.any fun sym =>
        !sym.1 && (sym.2 == (q p.1 / 3) % ((T p.1).2.1 + 1) - 1)) &&
      ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) && (q' p.1 % 3 == 2)) encP encBool := by
    have ha : ComputableInPolyTime (fun p : α × RawTrans =>
        (p.2.2.2.2.getD (T p.1).2.2.1 []).tail.any fun sym =>
          !sym.1 && (sym.2 == (q p.1 / 3) % ((T p.1).2.1 + 1) - 1)) encP encBool :=
      ComputableInPolyTime.anyWithInput htail (by fun_prop)
    have hb : ComputableInPolyTime (fun p : α × RawTrans =>
        ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) && (q' p.1 % 3 == 2)) encP encBool := by fun_prop
    convert ComputableInPolyTime.bool_and.comp (ha.prod hb) using 1
    funext _; simp [Bool.and_assoc]
  have hbr2b : ComputableInPolyTime (fun p : α × RawTrans =>
      (List.range (T p.1).2.1).any fun y =>
        (y != (T p.1).2.2.1) && ((p.2.2.2.2.getD y []).any fun sym =>
          !sym.1 && (sym.2 == (q p.1 / 3) % ((T p.1).2.1 + 1) - 1)) &&
        ((q' p.1 / 3) % ((T p.1).2.1 + 1) == y + 1) && (q' p.1 % 3 == 1)) encP encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    have ha : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        (r.1.2.2.2.2.getD r.2 []).any fun sym =>
          !sym.1 && (sym.2 == (q r.1.1 / 3) % ((T r.1.1).2.1 + 1) - 1))
        (encPair encP encUnary) encBool :=
      ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
    have h1 : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        r.2 != (T r.1.1).2.2.1) (encPair encP encUnary) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun r : (α × RawTrans) × ℕ =>
        ((q' r.1.1 / 3) % ((T r.1.1).2.1 + 1) == r.2 + 1) && (q' r.1.1 % 3 == 1))
        (encPair encP encUnary) encBool := by fun_prop
    convert ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod ha)).prod h2) using 1
    funext _; simp [Bool.and_assoc]
  have hbr2 := ComputableInPolyTime.bool_or' hbr2a hbr2b
  have helse : ComputableInPolyTime (fun p : α × RawTrans =>
      ((q p.1 / 3) % ((T p.1).2.1 + 1) == 0) && ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0) &&
      (q' p.1 % 3 == if (T p.1).2.2.2.2.1.any (· == (q p.1 / 3) / ((T p.1).2.1 + 1))
        then 1 else 0)) encP encBool := by
    have hacc : ComputableInPolyTime (fun p : α × RawTrans =>
        (T p.1).2.2.2.2.1.any (· == (q p.1 / 3) / ((T p.1).2.1 + 1))) encP encBool :=
      ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
    have htarget : ComputableInPolyTime (fun p : α × RawTrans =>
        if (T p.1).2.2.2.2.1.any (· == (q p.1 / 3) / ((T p.1).2.1 + 1)) then 1 else 0)
        encP encUnary :=
      ComputableInPolyTime.ite' hacc (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    have hph' : ComputableInPolyTime (fun p : α × RawTrans =>
        q' p.1 % 3 == if (T p.1).2.2.2.2.1.any (· == (q p.1 / 3) / ((T p.1).2.1 + 1))
          then 1 else 0) encP encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) htarget
    have hpre : ComputableInPolyTime (fun p : α × RawTrans =>
        ((q p.1 / 3) % ((T p.1).2.1 + 1) == 0) && ((q' p.1 / 3) % ((T p.1).2.1 + 1) == 0))
        encP encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp (hpre.prod hph')
  have hbody := ComputableInPolyTime.ite' hcond_ph
    (ComputableInPolyTime.ite' hcond_opt hbr1 hbr2) helse
  exact ComputableInPolyTime.bool_and.comp (hhd.prod hbody)

end

end Papers.arxiv_1910_09072
