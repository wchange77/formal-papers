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

public import Papers.arxiv_1910_09072.FinAutomata
public import Papers.arxiv_1910_09072.CounterMachine
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unbounded Regular Model Checking Instances and `Primcodable` Encodings

This module defines `UnboundedRMCInstance` and `UnboundedRMCUnsafe` over the binary alphabet
`Fin 2`, together with `Primcodable` instances for `FinNBA 2`, `FinNBT 2 2`, and
`UnboundedRMCInstance`, and small primitive-recursion combinators (`primrec_list_all`,
`primrec_list_getD`, `primrec_list_replicate`) used by the Appendix B undecidability reduction
in `Undecidability.lean`.

## Main definitions
- `Papers.arxiv_1910_09072.UnboundedRMCInstance`: concrete `(Init, Bad, T)` RMC instance.
- `Papers.arxiv_1910_09072.UnboundedRMCUnsafe`: reachability of `Bad` from `Init` under `T*`.
- `Papers.arxiv_1910_09072.RawNBA2`, `RawNBT2`, `finNBA2Equiv`, `finNBT2Equiv`: bijective raw
  encodings of `FinNBA 2` and `FinNBT 2 2` yielding `Primcodable` instances.

## Main results
- `Papers.arxiv_1910_09072.not_unboundedRMCUnsafe_iff`: equivalence with safety
  `⟦T*⟧(Init) ⊆ Badᶜ`.
- `Papers.arxiv_1910_09072.instPrimcodableUnboundedRMCInstance`: `Primcodable` structure on
  `UnboundedRMCInstance`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter Set

public section

/-- A concrete instance of unbounded regular model checking over alphabet `Fin 2`:
an initial ω-regular language `initNBA`, an unsafe ω-regular language `badNBA`, and an
`ω-NBT` transition relation `transNBT`. -/
@[ext]
structure UnboundedRMCInstance where
  /-- Initial states ω-automaton `Init`. -/
  initNBA : FinNBA 2
  /-- Unsafe states ω-automaton `Bad`. -/
  badNBA : FinNBA 2
  /-- Transition relation transducer `T`. -/
  transNBT : FinNBT 2 2

/-- Unbounded regular model checking unsafety predicate: `∃ w ∈ ⟦T*⟧(Init), w ∈ Bad`. -/
@[expose] def UnboundedRMCUnsafe (inst : UnboundedRMCInstance) : Prop :=
  ∃ w ∈ relImage (relStar inst.transNBT.rel) inst.initNBA.lang, w ∈ inst.badNBA.lang

theorem not_unboundedRMCUnsafe_iff (inst : UnboundedRMCInstance) :
    ¬ UnboundedRMCUnsafe inst ↔
      relImage (relStar inst.transNBT.rel) inst.initNBA.lang ⊆ inst.badNBA.langᶜ := by
  simp only [UnboundedRMCUnsafe]
  push Not
  rfl

/-- Encode `Fin 2` as `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def fin2ToBool (c : Fin 2) : Bool := decide (c.val = 1)

/-- Decode `Bool` to `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

theorem boolToFin2_fin2ToBool (c : Fin 2) : boolToFin2 (fin2ToBool c) = c := by
  fin_cases c <;> rfl

theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

theorem fin2ToBool_zero : fin2ToBool 0 = false := rfl
theorem fin2ToBool_one : fin2ToBool 1 = true := rfl
theorem fin2ToBool_eq_decide (c : Fin 2) : fin2ToBool c = decide (c.val = 1) := rfl

/-! ### Reusable `Primrec` List Combinators -/

theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have heq : (fun a => (f a).all (p a)) =
      fun a => (f a).foldr (fun b acc => p a b && acc) true := by
    funext a
    induction f a with
    | nil => rfl
    | cons b rest ih => simp [List.all_cons, ih]
  rw [heq]
  have hstep : Primrec₂ (fun (a : α) (q : β × Bool) => p a q.1 && q.2) :=
    Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hf (Primrec.const true) hstep

theorem primrec_list_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} {fd : α → β}
    (hfl : Primrec fl) (hfi : Primrec fi) (hfd : Primrec fd) :
    Primrec (fun a => (fl a).getD (fi a) (fd a)) := by
  have heq : (fun a => (fl a).getD (fi a) (fd a)) =
      fun a => ((fl a)[fi a]?).getD (fd a) := by
    funext a; exact List.getD_eq_getElem?_getD
  rw [heq]
  have hget : Primrec (fun a => (fl a)[fi a]?) := Primrec.list_getElem?.comp hfl hfi
  have hsome : Primrec₂ (fun (_ : α) (b : β) => b) := Primrec.snd
  exact (Primrec.option_casesOn hget hfd hsome).of_eq fun a => by
    cases (fl a)[fi a]? <;> rfl

theorem primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fx : α → β} (hfn : Primrec fn) (hfx : Primrec fx) :
    Primrec (fun a => List.replicate (fn a) (fx a)) := by
  have heq : (fun a => List.replicate (fn a) (fx a)) =
      fun a => (List.range (fn a)).map (fun _ => fx a) := by
    funext a
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [heq]
  exact Primrec.list_map (Primrec.list_range.comp hfn) (hfx.comp Primrec.fst)

/-! ### `Primcodable (FinNBA 2)` -/

/-- Raw tuple representation `(numStates, initBits, accBits, flatTransBits)` of `FinNBA 2`. -/
abbrev RawNBA2 := ℕ × List Bool × List Bool × List Bool

/-- Convert a `FinNBA 2` into its raw tuple representation. -/
@[expose] def toRawNBA2 (B : FinNBA 2) : RawNBA2 :=
  (B.numStates,
    (List.finRange B.numStates).map B.init,
    (List.finRange B.numStates).map B.accept,
    (List.finRange B.numStates).flatMap fun q =>
      (List.finRange 2).flatMap fun c =>
        (List.finRange B.numStates).map fun q' => B.trans q c q')

theorem toRawNBA2_eq_tuple (B : FinNBA 2) :
    toRawNBA2 B =
      (B.numStates,
        (List.finRange B.numStates).map B.init,
        (List.finRange B.numStates).map B.accept,
        (List.finRange B.numStates).flatMap fun q =>
          (List.finRange 2).flatMap fun c =>
            (List.finRange B.numStates).map fun q' => B.trans q c q') := rfl

/-- Validity predicate for `RawNBA2`. -/
@[expose] def isValidRawNBA2 (r : RawNBA2) : Prop :=
  r.2.1.length = r.1 ∧ r.2.2.1.length = r.1 ∧ r.2.2.2.length = 2 * r.1 * r.1

/-- Decode a `RawNBA2` into a `FinNBA 2`. -/
@[expose] def ofRawNBA2 (r : RawNBA2) : FinNBA 2 where
  numStates := r.1
  init q := r.2.1.getD q.val false
  accept q := r.2.2.1.getD q.val false
  trans q c q' := r.2.2.2.getD ((q.val * 2 + c.val) * r.1 + q'.val) false

theorem isValidRawNBA2_toRawNBA2 (B : FinNBA 2) : isValidRawNBA2 (toRawNBA2 B) := by
  refine ⟨by simp [toRawNBA2], by simp [toRawNBA2], ?_⟩
  simp only [toRawNBA2]
  rw [length_flatMap_const_len _ _ (2 * B.numStates) (fun q _ => by
      rw [length_flatMap_const_len _ _ B.numStates (fun c _ => by simp)]
      simp)]
  simp; ring

theorem ofRawNBA2_toRawNBA2 (B : FinNBA 2) : ofRawNBA2 (toRawNBA2 B) = B := by
  rcases B with ⟨n, init, tr, acc⟩
  simp only [ofRawNBA2, toRawNBA2, FinNBA.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · funext q
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [q.isLt])]
    simp
  · funext q c q'
    simp only [List.getD_eq_getElem?_getD]
    have hinner : ∀ x : Fin n,
        ((List.finRange 2).flatMap fun c' =>
          (List.finRange n).map fun r => tr x c' r).length = 2 * n := by
      intro x
      rw [length_flatMap_const_len _ _ n (fun _ _ => by simp)]
      simp
    have hidx : (q.val * 2 + c.val) * n + q'.val = q.val * (2 * n) + (c.val * n + q'.val) := by
      ring
    have hoff : c.val * n + q'.val < 2 * n := by
      have h1 := c.isLt; have h2 := q'.isLt; nlinarith
    rw [hidx, getElem?_flatMap_const_len _ _ (2 * n) (fun x _ => hinner x)
        q.val (c.val * n + q'.val) (by simp [q.isLt]) hoff,
      List.getElem_finRange,
      getElem?_flatMap_const_len _ _ n (fun _ _ => by simp)
        c.val q'.val (by simp [c.isLt]) q'.isLt,
      List.getElem_finRange, List.getElem?_eq_getElem (by simp [q'.isLt])]
    simp
  · funext q
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [q.isLt])]
    simp

theorem toRawNBA2_ofRawNBA2 (r : RawNBA2) (hv : isValidRawNBA2 r) :
    toRawNBA2 (ofRawNBA2 r) = r := by
  rcases r with ⟨n, initL, accL, trL⟩
  rcases hv with ⟨hi, ha, ht⟩
  simp only [toRawNBA2, ofRawNBA2, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hi])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · apply List.ext_getElem (by simp [ha])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · have hlen : ((List.finRange n).flatMap fun q =>
        (List.finRange 2).flatMap fun c =>
          (List.finRange n).map fun q' =>
            trL.getD ((q.val * 2 + c.val) * n + q'.val) false).length = 2 * n * n := by
      rw [length_flatMap_const_len _ _ (2 * n) (fun q _ => by
        rw [length_flatMap_const_len _ _ n (fun c _ => by simp)]; simp)]
      simp; ring
    apply List.ext_getElem (by rw [hlen, ht])
    intro i h1 h2
    have hn : 0 < n := by
      by_contra h0; have : n = 0 := by omega
      subst this; simp at ht; omega
    let q := i / (2 * n)
    let rem := i % (2 * n)
    let c := rem / n
    let q' := rem % n
    have hq_lt : q < n := by
      have : i < n * (2 * n) := by rw [ht] at h2; nlinarith
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hrem_lt : rem < 2 * n := Nat.mod_lt i (by omega)
    have hc_lt : c < 2 := Nat.div_lt_of_lt_mul (by linarith)
    have hq'_lt : q' < n := Nat.mod_lt rem hn
    have hi_eq : i = q * (2 * n) + (c * n + q') := by
      have h1' := (Nat.div_add_mod i (2 * n)).symm
      have h2' := (Nat.div_add_mod rem n).symm
      change i = 2 * n * q + rem at h1'
      change rem = n * c + q' at h2'
      linarith
    have hget : (((List.finRange n).flatMap fun q =>
        (List.finRange 2).flatMap fun c =>
          (List.finRange n).map fun q' =>
            trL.getD ((q.val * 2 + c.val) * n + q'.val) false))[i]? =
        some (trL[i]'h2) := by
      conv_lhs => rw [hi_eq]
      rw [getElem?_flatMap_const_len _ _ (2 * n) (fun _ _ => by
          rw [length_flatMap_const_len _ _ n (fun _ _ => by simp)]; simp)
          q (c * n + q') (by simp [hq_lt]) (by nlinarith),
        List.getElem_finRange,
        getElem?_flatMap_const_len _ _ n (fun _ _ => by simp)
          c q' (by simp [hc_lt]) hq'_lt,
        List.getElem_finRange, List.getElem?_eq_getElem (by simp [hq'_lt])]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD]
      have harg : (q * 2 + c) * n + q' = i := by linarith
      rw [harg, List.getElem?_eq_getElem h2, Option.getD_some]
    rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hget
    exact hget

/-- Equivalence between `FinNBA 2` and valid raw tuples. -/
@[expose] def finNBA2Equiv : FinNBA 2 ≃ { r : RawNBA2 // isValidRawNBA2 r } where
  toFun B := ⟨toRawNBA2 B, isValidRawNBA2_toRawNBA2 B⟩
  invFun r := ofRawNBA2 r.1
  left_inv B := ofRawNBA2_toRawNBA2 B
  right_inv r := Subtype.ext (toRawNBA2_ofRawNBA2 r.1 r.2)

theorem primrecPred_isValidRawNBA2 : PrimrecPred isValidRawNBA2 := by
  have h1 : PrimrecPred (fun r : RawNBA2 => r.2.1.length = r.1) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst
  have h2 : PrimrecPred (fun r : RawNBA2 => r.2.2.1.length = r.1) :=
    Primrec.eq.comp
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst
  have h3 : PrimrecPred (fun r : RawNBA2 => r.2.2.2.length = 2 * r.1 * r.1) :=
    Primrec.eq.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.fst)
  exact h1.and (h2.and h3)

instance instPrimcodableFinNBA2 : Primcodable (FinNBA 2) :=
  let _ : DecidablePred isValidRawNBA2 := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let _ : Primcodable { r : RawNBA2 // isValidRawNBA2 r } :=
    Primcodable.subtype primrecPred_isValidRawNBA2
  Primcodable.ofEquiv { r : RawNBA2 // isValidRawNBA2 r } finNBA2Equiv

/-! ### `Primcodable (FinNBT 2 2)` -/

/-- Raw SST right-hand-side token: variable index (`inl x`) or literal bit (`inr b`). -/
abbrev RawTok2 := ℕ ⊕ Bool

/-- Raw `FinNBT 2 2` transition `(src, inputBit, rhsList, dst)`. -/
abbrev RawTrans2 := ℕ × Bool × List (List RawTok2) × ℕ

/-- Raw `FinNBT 2 2` tuple `(numStates, numVars, outVar, init, accept, trans)`. -/
abbrev RawNBT2 := ℕ × ℕ × ℕ × List ℕ × List ℕ × List RawTrans2

/-- Convert one concrete `FinNBT 2 2` transition into a `RawTrans2`. -/
@[expose] def toRawTrans2 {n v : ℕ}
    (t : Fin n × Fin 2 × VarUpdate (Fin v) (Fin 2) × Fin n) : RawTrans2 :=
  (t.1.val, fin2ToBool t.2.1,
    (List.finRange v).map fun y => (t.2.2.1 y).map (Sum.map Fin.val fin2ToBool),
    t.2.2.2.val)

theorem toRawTrans2_mk {n v : ℕ} (s : Fin n) (a : Fin 2)
    (u : VarUpdate (Fin v) (Fin 2)) (s' : Fin n) :
    toRawTrans2 (s, a, u, s') =
      (s.val, fin2ToBool a,
        (List.finRange v).map fun y => (u y).map (Sum.map Fin.val fin2ToBool), s'.val) := rfl

/-- Convert a `FinNBT 2 2` into its raw tuple representation. -/
@[expose] def toRawNBT2 (T : FinNBT 2 2) : RawNBT2 :=
  (T.numStates, T.numVars, T.outVar.val,
    T.init.map Fin.val, T.accept.map Fin.val,
    T.trans.map toRawTrans2)

theorem toRawNBT2_eq_tuple (T : FinNBT 2 2) :
    toRawNBT2 T =
      (T.numStates, T.numVars, T.outVar.val,
        T.init.map Fin.val, T.accept.map Fin.val, T.trans.map toRawTrans2) := rfl

/-- Count occurrences of variable `x` across a list of raw right-hand sides. -/
@[expose] def rawCountVar (x : ℕ) (rhss : List (List RawTok2)) : ℕ :=
  (rhss.flatMap id).foldr (fun tok acc => if tok = Sum.inl x then acc + 1 else acc) 0

/-- Boolean validity check for one `RawTrans2`. -/
@[expose] def isValidRawTrans2Bool (n v outV : ℕ) (t : RawTrans2) : Bool :=
  decide (t.1 < n) && decide (t.2.2.2 < n) && decide (t.2.2.1.length = v) &&
  t.2.2.1.all (fun rhs => rhs.all fun tok =>
    match tok with | Sum.inl x => decide (x < v) | Sum.inr _ => true) &&
  (List.range v).all (fun x => decide (rawCountVar x t.2.2.1 ≤ 1)) &&
  (match t.2.2.1.getD outV [] with
   | Sum.inl x :: _ => decide (x = outV)
   | _ => false)

/-- Boolean validity check for a `RawNBT2`. -/
@[expose] def isValidRawNBT2Bool (r : RawNBT2) : Bool :=
  let (n, v, outV, initL, accL, trL) := r
  decide (outV < v) &&
  initL.all (fun s => decide (s < n)) &&
  accL.all (fun s => decide (s < n)) &&
  trL.all (isValidRawTrans2Bool n v outV)

/-- Validity predicate for `RawNBT2`. -/
@[expose] def isValidRawNBT2 (r : RawNBT2) : Prop :=
  isValidRawNBT2Bool r = true

private def countEq {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | b :: rest => (if b = a then 1 else 0) + countEq a rest

private theorem countEq_append {α : Type*} [DecidableEq α] (a : α) (l₁ l₂ : List α) :
    countEq a (l₁ ++ l₂) = countEq a l₁ + countEq a l₂ := by
  induction l₁ with
  | nil => simp [countEq]
  | cons b rest ih => simp [countEq, ih, Nat.add_assoc]

private theorem countEq_pos_iff {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    0 < countEq a l ↔ a ∈ l := by
  induction l with
  | nil => simp [countEq]
  | cons b rest ih =>
    simp only [countEq, List.mem_cons]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h, ih]

private theorem countEq_le_one_iff {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    countEq a l ≤ 1 ↔
      ∀ (i₁ i₂ : Fin l.length), l[i₁] = a → l[i₂] = a → i₁ = i₂ := by
  induction l with
  | nil => simp [countEq]
  | cons b rest ih =>
    simp only [countEq]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      constructor
      · intro hle i₁ i₂ h₁ h₂
        have hzero : countEq b rest = 0 := by omega
        have hnot : b ∉ rest := fun hm => by
          have := (countEq_pos_iff b rest).mpr hm; omega
        cases i₁ using Fin.cases with
        | zero =>
          cases i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ => exact absurd (h₂ ▸ List.getElem_mem j₂.isLt) hnot
        | succ j₁ => exact absurd (h₁ ▸ List.getElem_mem j₁.isLt) hnot
      · intro huniq
        have hzero : countEq b rest = 0 := by
          by_contra hnz
          have hmem := (countEq_pos_iff b rest).mp (Nat.pos_of_ne_zero hnz)
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
          have h := huniq ⟨0, by simp⟩ ⟨j + 1, by simp [hj]⟩ rfl (by simpa using hget)
          exact absurd (congrArg Fin.val h) (by simp)
        omega
    · simp only [hba, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · intro huniq i₁ i₂ h₁ h₂
        cases i₁ using Fin.cases with
        | zero => exact absurd h₁ hba
        | succ j₁ =>
          cases i₂ using Fin.cases with
          | zero => exact absurd h₂ hba
          | succ j₂ => exact congrArg Fin.succ (huniq j₁ j₂ h₁ h₂)
      · intro huniq j₁ j₂ h₁ h₂
        exact Fin.succ_injective _ (huniq j₁.succ j₂.succ h₁ h₂)

private theorem rawCountVar_eq_sum (x : ℕ) (rhss : List (List RawTok2)) :
    rawCountVar x rhss = (rhss.map (countEq (Sum.inl x))).sum := by
  have hfold : ∀ l : List RawTok2,
      l.foldr (fun tok acc => if tok = Sum.inl x then acc + 1 else acc) 0 =
        countEq (Sum.inl x) l := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldr_cons, ih, countEq]
      split_ifs <;> omega
  rw [rawCountVar, hfold]
  induction rhss with
  | nil => rfl
  | cons rhs rest ih =>
    simp only [List.flatMap_cons, id_eq, countEq_append, ih, List.map_cons, List.sum_cons]

private theorem sum_map_le_one_iff {α : Type*} (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum ≤ 1 ↔
      (∀ y ∈ l, f y ≤ 1) ∧ (∀ y₁ ∈ l, ∀ y₂ ∈ l, 0 < f y₁ → 0 < f y₂ → y₁ = y₂) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hnot, hnd⟩
    simp only [List.map_cons, List.sum_cons]
    constructor
    · intro hle
      have hrest : (rest.map f).sum ≤ 1 := by omega
      obtain ⟨hper, huniq⟩ := (ih hnd).mp hrest
      refine ⟨fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ h₁ h₂ => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hper y hy'
      · have hle_mem : ∀ z ∈ rest, f z ≤ (rest.map f).sum := fun z hz =>
          List.le_sum_of_mem (List.mem_map_of_mem hz)
        rcases List.mem_cons.mp hy₁ with rfl | hy₁' <;>
        rcases List.mem_cons.mp hy₂ with rfl | hy₂'
        · rfl
        · have := hle_mem y₂ hy₂'; omega
        · have := hle_mem y₁ hy₁'; omega
        · exact huniq y₁ hy₁' y₂ hy₂' h₁ h₂
    · rintro ⟨hper, huniq⟩
      by_cases ha : f a = 0
      · rw [ha, Nat.zero_add]
        exact (ih hnd).mpr ⟨fun y hy => hper y (List.mem_cons_of_mem _ hy),
          fun y₁ hy₁ y₂ hy₂ => huniq y₁ (List.mem_cons_of_mem _ hy₁)
            y₂ (List.mem_cons_of_mem _ hy₂)⟩
      · have hapos : 0 < f a := Nat.pos_of_ne_zero ha
        have hzero : ∀ z ∈ rest, f z = 0 := by
          intro z hz
          by_contra hnz
          have heq := huniq a List.mem_cons_self z (List.mem_cons_of_mem _ hz)
            hapos (Nat.pos_of_ne_zero hnz)
          exact hnot (heq ▸ hz)
        have hsum0 : (rest.map f).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro x hx
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
          exact hzero z hz
        have hale := hper a List.mem_cons_self
        omega

private theorem rawCountVar_le_one_iff {v : ℕ} (u : VarUpdate (Fin v) (Fin 2)) :
    (∀ x < v, rawCountVar x
        ((List.finRange v).map fun y => (u y).map (Sum.map Fin.val fin2ToBool)) ≤ 1) ↔
      u.IsCopyless := by
  have hcount_rhs : ∀ (y x : Fin v),
      countEq (Sum.inl x.val) ((u y).map (Sum.map Fin.val fin2ToBool)) =
        countEq (Sum.inl x) (u y) := by
    intro y x
    induction u y with
    | nil => rfl
    | cons tok rest ih =>
      simp only [List.map_cons, countEq, ih]
      cases tok with
      | inl z =>
        by_cases h : z = x
        · subst h; simp
        · have hne : z.val ≠ x.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      | inr c => simp
  have hsum_eq : ∀ x : Fin v,
      rawCountVar x.val ((List.finRange v).map fun y => (u y).map (Sum.map Fin.val fin2ToBool)) =
        ((List.finRange v).map fun y => countEq (Sum.inl x) (u y)).sum := by
    intro x
    rw [rawCountVar_eq_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    exact hcount_rhs y x
  constructor
  · intro hall y₁ y₂ i₁ i₂ x h₁ h₂
    have hle1 : ((List.finRange v).map fun y => countEq (Sum.inl x) (u y)).sum ≤ 1 := by
      rw [← hsum_eq x]; exact hall x.val x.isLt
    obtain ⟨hper, huniq⟩ := (sum_map_le_one_iff (List.finRange v) (List.nodup_finRange v) _).mp hle1
    have hpos1 : 0 < countEq (Sum.inl x) (u y₁) :=
      (countEq_pos_iff _ _).mpr (h₁ ▸ List.getElem_mem i₁.isLt)
    have hpos2 : 0 < countEq (Sum.inl x) (u y₂) :=
      (countEq_pos_iff _ _).mpr (h₂ ▸ List.getElem_mem i₂.isLt)
    have hy : y₁ = y₂ := huniq y₁ (List.mem_finRange _) y₂ (List.mem_finRange _) hpos1 hpos2
    subst hy
    have hi : i₁ = i₂ :=
      (countEq_le_one_iff (Sum.inl x) (u y₁)).mp (hper y₁ (List.mem_finRange _)) i₁ i₂ h₁ h₂
    exact ⟨rfl, congrArg Fin.val hi⟩
  · intro hcopy x hx
    let xf : Fin v := ⟨x, hx⟩
    rw [show x = xf.val from rfl, hsum_eq xf,
      sum_map_le_one_iff (List.finRange v) (List.nodup_finRange v)]
    refine ⟨fun y _ => (countEq_le_one_iff (Sum.inl xf) (u y)).mpr (fun i₁ i₂ h₁ h₂ =>
        Fin.ext (hcopy y y i₁ i₂ xf h₁ h₂).2),
      fun y₁ _ y₂ _ h₁ h₂ => ?_⟩
    obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp ((countEq_pos_iff _ _).mp h₁)
    obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp ((countEq_pos_iff _ _).mp h₂)
    exact (hcopy y₁ y₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ xf hget₁ hget₂).1

theorem isValidRawNBT2_toRawNBT2 (T : FinNBT 2 2) : isValidRawNBT2 (toRawNBT2 T) := by
  simp only [isValidRawNBT2, isValidRawNBT2Bool, toRawNBT2, Bool.and_eq_true, List.all_eq_true,
    List.mem_map]
  refine ⟨⟨⟨decide_eq_true T.outVar.isLt, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨s, _, rfl⟩; exact decide_eq_true s.isLt
  · rintro _ ⟨s, _, rfl⟩; exact decide_eq_true s.isLt
  · rintro _ ⟨t, ht, rfl⟩
    simp only [isValidRawTrans2Bool, toRawTrans2, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.length_map, List.length_finRange, true_and, t.1.isLt, t.2.2.2.isLt,
      List.mem_map, List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro rhs ⟨y, _, rfl⟩ tok htok
      obtain ⟨tk, _, rfl⟩ := List.mem_map.mp htok
      cases tk with
      | inl z => simp [z.isLt]
      | inr _ => rfl
    · intro x hx
      exact decide_eq_true ((rawCountVar_le_one_iff t.2.2.1).mpr (T.copyless t ht) x hx)
    · obtain ⟨rest, hrest⟩ := T.appendOnly t ht
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [T.outVar.isLt]), Option.getD_some]
      simp [hrest]

/-- Decode one raw SST token back into `Fin v ⊕ Fin 2`. -/
@[expose] def ofRawTok2 (v : ℕ) (hv : 0 < v) : RawTok2 → Fin v ⊕ Fin 2
  | Sum.inl x => Sum.inl (if h : x < v then ⟨x, h⟩ else ⟨0, hv⟩)
  | Sum.inr b => Sum.inr (boolToFin2 b)

/-- Decode one `RawTrans2` back into a `FinNBT 2 2` transition. -/
@[expose] def ofRawTrans2 (n v : ℕ) (hn : 0 < n) (hv : 0 < v) (t : RawTrans2) :
    Fin n × Fin 2 × VarUpdate (Fin v) (Fin 2) × Fin n :=
  (if h : t.1 < n then ⟨t.1, h⟩ else ⟨0, hn⟩,
    boolToFin2 t.2.1,
    fun y => (t.2.2.1.getD y.val []).map (ofRawTok2 v hv),
    if h : t.2.2.2 < n then ⟨t.2.2.2, h⟩ else ⟨0, hn⟩)

private theorem toRawTrans2_ofRawTrans2 {n v outV : ℕ} (hn : 0 < n) (hv : 0 < v)
    (t : RawTrans2) (ht : isValidRawTrans2Bool n v outV t = true) :
    toRawTrans2 (ofRawTrans2 n v hn hv t) = t := by
  rcases t with ⟨s, b, rhss, s'⟩
  simp only [isValidRawTrans2Bool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨⟨hs, hs'⟩, hlen⟩, htoks⟩, _⟩, _⟩
  simp only [toRawTrans2, ofRawTrans2, hs, hs', ↓reduceDIte, fin2ToBool_boolToFin2,
    Prod.mk.injEq, true_and, and_true]
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some, List.map_map]
  conv_rhs => rw [← List.map_id rhss[i]]
  apply List.map_congr_left
  intro tok htok
  have hok := htoks rhss[i] (List.getElem_mem h2) tok htok
  cases tok with
  | inl x =>
    simp only [decide_eq_true_eq] at hok
    simp [ofRawTok2, hok]
  | inr c => simp [ofRawTok2, fin2ToBool_boolToFin2]

theorem pos_of_isValidRawTrans2 {n v outV : ℕ} {t : RawTrans2}
    (ht : isValidRawTrans2Bool n v outV t = true) : 0 < n := by
  simp only [isValidRawTrans2Bool, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact Nat.zero_lt_of_lt ht.1.1.1.1.1

/-- Decode a valid `RawNBT2` back into a `FinNBT 2 2`. -/
@[expose] def ofRawNBT2 (r : RawNBT2) (hr : isValidRawNBT2 r) : FinNBT 2 2 :=
  let (n, v, outV, initL, accL, trL) := r
  have hr' : isValidRawNBT2Bool (n, v, outV, initL, accL, trL) = true := hr
  have hout : outV < v := by
    simp only [isValidRawNBT2Bool, Bool.and_eq_true, decide_eq_true_eq] at hr'; exact hr'.1.1.1
  have hv : 0 < v := Nat.zero_lt_of_lt hout
  have htr : ∀ t ∈ trL, isValidRawTrans2Bool n v outV t = true := by
    simp only [isValidRawNBT2Bool, Bool.and_eq_true, List.all_eq_true] at hr'; exact hr'.2
  { numStates := n
    numVars := v
    outVar := ⟨outV, hout⟩
    init := initL.pmap (fun s hs => ⟨s, hs⟩) (by
      simp only [isValidRawNBT2Bool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr'
      exact hr'.1.1.2)
    accept := accL.pmap (fun s hs => ⟨s, hs⟩) (by
      simp only [isValidRawNBT2Bool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr'
      exact hr'.1.2)
    trans := trL.pmap (fun t (ht : isValidRawTrans2Bool n v outV t = true) =>
      ofRawTrans2 n v (pos_of_isValidRawTrans2 ht) hv t) htr
    copyless := by
      intro tr hmem
      obtain ⟨t, ht, rfl⟩ := List.mem_pmap.mp hmem
      have hvt := htr t ht
      have hn := pos_of_isValidRawTrans2 hvt
      have hrt := toRawTrans2_ofRawTrans2 hn hv t hvt
      rw [← rawCountVar_le_one_iff]
      intro x hx
      have hrhs : ((List.finRange v).map fun y =>
          ((ofRawTrans2 n v hn hv t).2.2.1 y).map (Sum.map Fin.val fin2ToBool)) = t.2.2.1 :=
        congrArg (fun p : RawTrans2 => p.2.2.1) hrt
      rw [hrhs]
      simp only [isValidRawTrans2Bool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hvt
      exact hvt.1.2 x hx
    appendOnly := by
      intro tr hmem
      obtain ⟨t, ht, rfl⟩ := List.mem_pmap.mp hmem
      have hvt := htr t ht
      simp only [isValidRawTrans2Bool, Bool.and_eq_true, decide_eq_true_eq] at hvt
      have hhd := hvt.2
      change ∃ rest, ((t.2.2.1.getD outV []).map (ofRawTok2 v hv)) =
        Sum.inl ⟨outV, hout⟩ :: rest
      cases hgd : t.2.2.1.getD outV [] with
      | nil => rw [hgd] at hhd; simp at hhd
      | cons tok rest =>
        rw [hgd] at hhd
        cases tok with
        | inr _ => simp at hhd
        | inl x =>
          simp only [decide_eq_true_eq] at hhd
          subst hhd
          exact ⟨rest.map (ofRawTok2 v hv), by simp [ofRawTok2, hout]⟩ }

theorem ofRawNBT2_toRawNBT2 (T : FinNBT 2 2) :
    ofRawNBT2 (toRawNBT2 T) (isValidRawNBT2_toRawNBT2 T) = T := by
  rcases T with ⟨n, v, outV, initL, accL, trL, hcopy, happ⟩
  have h1 : ∀ (l : List (Fin n)) (hl : ∀ s ∈ l.map Fin.val, s < n),
      (l.map Fin.val).pmap (fun s (hs : s < n) => (⟨s, hs⟩ : Fin n)) hl = l := by
    intro l hl
    rw [List.pmap_map]
    simp
  have h2 : ∀ (L : List (Fin n × Fin 2 × VarUpdate (Fin v) (Fin 2) × Fin n))
      (hl : ∀ t ∈ L.map toRawTrans2, isValidRawTrans2Bool n v outV.val t = true) (hv : 0 < v),
      (L.map toRawTrans2).pmap (fun t (ht : isValidRawTrans2Bool n v outV.val t = true) =>
        ofRawTrans2 n v (pos_of_isValidRawTrans2 ht) hv t) hl = L := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons tr rest ih =>
      intro hl hv
      simp only [List.map_cons, List.pmap_cons, List.cons.injEq]
      refine ⟨?_, ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) hv⟩
      rcases tr with ⟨s, c, u, s'⟩
      simp only [ofRawTrans2, toRawTrans2, s.isLt, s'.isLt, ↓reduceDIte, Fin.eta,
        boolToFin2_fin2ToBool, Prod.mk.injEq, true_and, and_true]
      funext y
      have hlen : ((List.finRange v).map fun y' =>
          (u y').map (Sum.map Fin.val fin2ToBool)).length = v := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact y.isLt),
        Option.getD_some, List.getElem_map, List.getElem_finRange, List.map_map]
      have hcast : Fin.cast (List.length_finRange (n := v)) ⟨y.val, by simp⟩ = y :=
        Fin.ext rfl
      rw [hcast]
      conv_rhs => rw [← List.map_id (u y)]
      apply List.map_congr_left
      intro tok _
      cases tok with
      | inl z => simp [ofRawTok2, z.isLt]
      | inr b => simp [ofRawTok2, boolToFin2_fin2ToBool]
  simp only [ofRawNBT2, toRawNBT2, FinNBT.mk.injEq, heq_eq_eq, Fin.eta, true_and]
  exact ⟨h1 initL _, h1 accL _, h2 trL _ _⟩

theorem toRawNBT2_ofRawNBT2 (r : RawNBT2) (hr : isValidRawNBT2 r) :
    toRawNBT2 (ofRawNBT2 r hr) = r := by
  rcases r with ⟨n, v, outV, initL, accL, trL⟩
  have hpmap_val : ∀ (l : List ℕ) (hl : ∀ s ∈ l, s < n),
      (l.pmap (fun s (hs : s < n) => (⟨s, hs⟩ : Fin n)) hl).map Fin.val = l := by
    intro l hl
    rw [List.map_pmap]
    simp
  have htr_eq : ∀ (L : List RawTrans2)
      (hl : ∀ t ∈ L, isValidRawTrans2Bool n v outV t = true) (hv : 0 < v),
      (L.pmap (fun t (ht : isValidRawTrans2Bool n v outV t = true) =>
        ofRawTrans2 n v (pos_of_isValidRawTrans2 ht) hv t) hl).map toRawTrans2 = L := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons t rest ih =>
      intro hl hv
      simp only [List.pmap_cons, List.map_cons, List.cons.injEq]
      exact ⟨toRawTrans2_ofRawTrans2 _ _ t (hl t List.mem_cons_self),
        ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')) hv⟩
  simp only [toRawNBT2, ofRawNBT2, Prod.mk.injEq, true_and]
  exact ⟨hpmap_val initL _, hpmap_val accL _, htr_eq trL _ _⟩

/-- Equivalence between `FinNBT 2 2` and valid raw tuples. -/
@[expose] def finNBT2Equiv : FinNBT 2 2 ≃ { r : RawNBT2 // isValidRawNBT2 r } where
  toFun T := ⟨toRawNBT2 T, isValidRawNBT2_toRawNBT2 T⟩
  invFun r := ofRawNBT2 r.1 r.2
  left_inv T := ofRawNBT2_toRawNBT2 T
  right_inv r := Subtype.ext (toRawNBT2_ofRawNBT2 r.1 r.2)

private theorem primrec_rawCountVar : Primrec₂ rawCountVar := by
  have hflat : Primrec (fun p : ℕ × List (List RawTok2) => p.2.flatMap id) :=
    Primrec.list_flatMap Primrec.snd Primrec.snd
  have hcond : PrimrecPred (fun u : (ℕ × List (List RawTok2)) × (RawTok2 × ℕ) =>
      u.2.1 = Sum.inl u.1.1) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.sumInl.comp (Primrec.fst.comp Primrec.fst))
  have hstep : Primrec₂ (fun (p : ℕ × List (List RawTok2)) (q : RawTok2 × ℕ) =>
      if q.1 = Sum.inl p.1 then q.2 + 1 else q.2) :=
    Primrec.ite hcond
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr hflat (Primrec.const 0) hstep

private theorem primrec_tokValid :
    Primrec₂ (fun (v : ℕ) (tok : RawTok2) =>
      match tok with | Sum.inl x => decide (x < v) | Sum.inr _ => true) := by
  have hlt : Primrec₂ (fun (x y : ℕ) => decide (x < y)) := PrimrecRel.decide Primrec.nat_lt
  have h1 : Primrec₂ (fun (p : ℕ × RawTok2) (x : ℕ) => decide (x < p.1)) :=
    hlt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have h2 : Primrec₂ (fun (_ : ℕ × RawTok2) (_ : Bool) => true) := Primrec.const true
  exact (Primrec.sumCasesOn (f := fun p : ℕ × RawTok2 => p.2) Primrec.snd h1 h2).of_eq fun p => by
    cases p.2 <;> rfl

private theorem primrec_outChk :
    Primrec₂ (fun (outV : ℕ) (rhs : List RawTok2) =>
      match rhs with | Sum.inl x :: _ => decide (x = outV) | _ => false) := by
  have heqNat : Primrec₂ (fun (x y : ℕ) => decide (x = y)) := PrimrecRel.decide Primrec.eq
  have hhd : Primrec (fun p : ℕ × List RawTok2 => p.2.head?) :=
    Primrec.list_head?.comp Primrec.snd
  have hl : Primrec₂ (fun (q : (ℕ × List RawTok2) × RawTok2) (x : ℕ) => decide (x = q.1.1)) :=
    heqNat.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hr : Primrec₂ (fun (_ : (ℕ × List RawTok2) × RawTok2) (_ : Bool) => false) :=
    Primrec.const false
  have htok : Primrec₂ (fun (p : ℕ × List RawTok2) (tok : RawTok2) =>
      Sum.casesOn (motive := fun _ => Bool) tok (fun x => decide (x = p.1)) (fun _ => false)) :=
    Primrec.sumCasesOn (f := fun q : (ℕ × List RawTok2) × RawTok2 => q.2) Primrec.snd hl hr
  exact (Primrec.option_casesOn hhd (Primrec.const false) htok).of_eq fun p => by
    cases p.2 with
    | nil => rfl
    | cons tok _ => cases tok <;> rfl

private theorem primrec_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  Primrec.and.comp hf hg

private theorem primrec_allTokValid :
    Primrec₂ (fun (v : ℕ) (rhs : List RawTok2) =>
      rhs.all fun tok => match tok with | Sum.inl x => decide (x < v) | Sum.inr _ => true) :=
  primrec_list_all Primrec.snd (primrec_tokValid.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private theorem primrec_allRhsValid :
    Primrec₂ (fun (v : ℕ) (rhss : List (List RawTok2)) =>
      rhss.all fun rhs => rhs.all fun tok =>
        match tok with | Sum.inl x => decide (x < v) | Sum.inr _ => true) :=
  primrec_list_all Primrec.snd (primrec_allTokValid.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private theorem primrec_allCopyless :
    Primrec₂ (fun (v : ℕ) (rhss : List (List RawTok2)) =>
      (List.range v).all fun x => decide (rawCountVar x rhss ≤ 1)) := by
  have hle : Primrec₂ (fun (x y : ℕ) => decide (x ≤ y)) := PrimrecRel.decide Primrec.nat_le
  have hcnt : Primrec₂ (fun (p : ℕ × List (List RawTok2)) (x : ℕ) =>
      decide (rawCountVar x p.2 ≤ 1)) :=
    hle.comp (primrec_rawCountVar.comp Primrec.snd (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  exact primrec_list_all (Primrec.list_range.comp Primrec.fst) hcnt

private theorem primrec_isValidRawTrans2Bool :
    Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 =>
      isValidRawTrans2Bool p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hlt : Primrec₂ (fun (x y : ℕ) => decide (x < y)) := PrimrecRel.decide Primrec.nat_lt
  have heqNat : Primrec₂ (fun (x y : ℕ) => decide (x = y)) := PrimrecRel.decide Primrec.eq
  have pn : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.1.1) := Primrec.fst.comp Primrec.fst
  have pv : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have po : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ps : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.2.1) := Primrec.fst.comp Primrec.snd
  have prhss : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ps' : Primrec (fun p : (ℕ × ℕ × ℕ) × RawTrans2 => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc1 := hlt.comp ps pn
  have hc2 := hlt.comp ps' pn
  have hc3 := heqNat.comp (Primrec.list_length.comp prhss) pv
  have hc4 := primrec_allRhsValid.comp pv prhss
  have hc5 := primrec_allCopyless.comp pv prhss
  have hgetOut := primrec_list_getD prhss po (Primrec.const [])
  have hc6 := primrec_outChk.comp po hgetOut
  exact primrec_bool_and (primrec_bool_and (primrec_bool_and
    (primrec_bool_and (primrec_bool_and hc1 hc2) hc3) hc4) hc5) hc6

theorem primrecPred_isValidRawNBT2 : PrimrecPred isValidRawNBT2 := by
  have hlt : Primrec₂ (fun (x y : ℕ) => decide (x < y)) := PrimrecRel.decide Primrec.nat_lt
  have rn : Primrec (fun r : RawNBT2 => r.1) := Primrec.fst
  have rv : Primrec (fun r : RawNBT2 => r.2.1) := Primrec.fst.comp Primrec.snd
  have ro : Primrec (fun r : RawNBT2 => r.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have rinit : Primrec (fun r : RawNBT2 => r.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have racc : Primrec (fun r : RawNBT2 => r.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have rtr : Primrec (fun r : RawNBT2 => r.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hb1 : Primrec (fun r : RawNBT2 => decide (r.2.2.1 < r.2.1)) := hlt.comp ro rv
  have hb2 : Primrec (fun r : RawNBT2 => r.2.2.2.1.all (fun s => decide (s < r.1))) :=
    primrec_list_all rinit (hlt.comp Primrec.snd (rn.comp Primrec.fst))
  have hb3 : Primrec (fun r : RawNBT2 => r.2.2.2.2.1.all (fun s => decide (s < r.1))) :=
    primrec_list_all racc (hlt.comp Primrec.snd (rn.comp Primrec.fst))
  have htrStep : Primrec₂ (fun (r : RawNBT2) (t : RawTrans2) =>
      isValidRawTrans2Bool r.1 r.2.1 r.2.2.1 t) :=
    primrec_isValidRawTrans2Bool.comp
      (((rn.pair (rv.pair ro)).comp Primrec.fst).pair Primrec.snd)
  have hb4 : Primrec (fun r : RawNBT2 =>
      r.2.2.2.2.2.all (isValidRawTrans2Bool r.1 r.2.1 r.2.2.1)) :=
    primrec_list_all rtr htrStep
  have hbool : Primrec isValidRawNBT2Bool :=
    primrec_bool_and (primrec_bool_and (primrec_bool_and hb1 hb2) hb3) hb4
  exact Primrec.eq.comp hbool (Primrec.const true)

instance instPrimcodableFinNBT2 : Primcodable (FinNBT 2 2) :=
  let _ : DecidablePred isValidRawNBT2 := fun _ => inferInstanceAs (Decidable (_ = true))
  let _ : Primcodable { r : RawNBT2 // isValidRawNBT2 r } :=
    Primcodable.subtype primrecPred_isValidRawNBT2
  Primcodable.ofEquiv { r : RawNBT2 // isValidRawNBT2 r } finNBT2Equiv

/-- Equivalence between `UnboundedRMCInstance` and its component triple. -/
@[expose] def rmcInstanceEquiv : UnboundedRMCInstance ≃ FinNBA 2 × FinNBA 2 × FinNBT 2 2 where
  toFun inst := (inst.initNBA, inst.badNBA, inst.transNBT)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableUnboundedRMCInstance : Primcodable UnboundedRMCInstance :=
  Primcodable.ofEquiv (FinNBA 2 × FinNBA 2 × FinNBT 2 2) rmcInstanceEquiv

end

end Papers.arxiv_1910_09072
