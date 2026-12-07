module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
public import Papers.arxiv_2601_12361.FixpointEval
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Combined-Complexity PSPACE Upper Bound for Hyper²LTL on Trees (Section 7)

This module proves **Lemma `proofs1:trees:inpspace`** (`main.tex:849-863`) of `arXiv:2601.12361`:
model checking full Hyper²LTL on tree-shaped Kripke structures is in `PSPACE` in the combined size
of the structure and formula.

We establish membership in `PSPACE` via the alternating game characterization
`Cslib.Complexity.mem_PSPACE_iff_exists_isGameVerifier` (`AP = PSPACE`), providing reusable
single-bit even/odd block combinators (`evenBitsFrom`, `firstTrue`) and a polynomial-time
closedness checker (`formulaClosedBool`) also reused for Fixpoint Hyper²LTL_fp in
`CombinedFpUpper`.

## Main definitions

* `evenBitsFrom`: extract `L` bits at stride `2` from a game transcript starting at offset `off`.
* `firstTrue`: index of the first `true` bit in a bitstring (or its length if all bits are `false`).
* `qfTraceClosedBool`, `formulaClosedBool`: polynomial-time closedness checkers.
* `hyper2TreeGameEval`: polynomial-time alternating game verifier for `MCHyper2TreeCombined`.

## Main results

* `alternation_even_block`, `alternation_odd_block`: existential and universal multi-bit moves in
  single-bit alternating games.
* `length_encList_cons_eq`, `length_encElem_le_encList`, `length_encOption_le`: encoding-length
  bounds reused by `CombinedFpUpper`.
* `mcHyper2TreeCombined_mem_PSPACE`: **Lemma `proofs1:trees:inpspace`**
  (`MC[Hyper²LTL, Tree] ∈ PSPACE` in combined input `(K, φ)`).
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Reusable Stride-2 Game-Transcript Combinators -/

/-- Extract `L` bits at stride `2` starting from index `off` of a game transcript `w`.
Using `off = 0` reads the existential player's moves and `off = 1` reads the universal player's
moves in a `2 * L`-move single-bit alternating game. -/
@[expose]
def evenBitsFrom (w : List Bool) (off L : ℕ) : List Bool :=
  (List.range L).map fun i ↦ w.getD (off + 2 * i) false

theorem length_evenBitsFrom (w : List Bool) (off L : ℕ) :
    (evenBitsFrom w off L).length = L := by
  simp [evenBitsFrom]

theorem evenBitsFrom_take {w : List Bool} {off L n : ℕ} (h : off + 2 * L ≤ n + 1) :
    evenBitsFrom (w.take n) off L = evenBitsFrom w off L := by
  unfold evenBitsFrom
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega)]

theorem evenBitsFrom_drop (w : List Bool) (d off L : ℕ) :
    evenBitsFrom (w.drop d) off L = evenBitsFrom w (d + off) L := by
  unfold evenBitsFrom
  refine List.map_congr_left fun i _ ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

theorem evenBitsFrom_zero_cons_cons (x y : Bool) (w : List Bool) (L : ℕ) :
    evenBitsFrom (x :: y :: w) 0 (L + 1) = x :: evenBitsFrom w 0 L := by
  unfold evenBitsFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Nat.zero_add, Nat.mul_succ]
  rfl

theorem evenBitsFrom_one_cons_cons (x y : Bool) (w : List Bool) (L : ℕ) :
    evenBitsFrom (x :: y :: w) 1 (L + 1) = y :: evenBitsFrom w 1 L := by
  unfold evenBitsFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Nat.mul_succ]
  have h : 1 + (2 * i + 2) = (1 + 2 * i) + 2 := by omega
  rw [h]
  rfl

private theorem exists_len_one_iff (P : List Bool → Prop) :
    (∃ u : List Bool, u.length = 1 ∧ P u) ↔ ∃ b : Bool, P [b] := by
  constructor
  · rintro ⟨u, hu, hP⟩
    rcases List.length_eq_one_iff.mp hu with ⟨b, rfl⟩
    exact ⟨b, hP⟩
  · rintro ⟨b, hP⟩
    exact ⟨[b], rfl, hP⟩

private theorem forall_len_one_iff (P : List Bool → Prop) :
    (∀ u : List Bool, u.length = 1 → P u) ↔ ∀ b : Bool, P [b] := by
  constructor
  · intro h b
    exact h [b] rfl
  · intro h u hu
    rcases List.length_eq_one_iff.mp hu with ⟨b, rfl⟩
    exact h b

/-- Existential `L`-bit move block using the even positions of `2 * L` single-bit moves. -/
theorem alternation_even_block (L : ℕ) (ms : List ℕ) (P : List Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * L) 1 ++ ms)
        (fun w ↦ P (evenBitsFrom w 0 L) (w.drop (2 * L))) ↔
      ∃ u, u.length = L ∧ Alternation true ms (P u) := by
  induction L generalizing P with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, List.drop_zero, evenBitsFrom,
      List.range_zero, List.map_nil]
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨u, hu, h⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact h
  | succ L ih =>
    have hrep : List.replicate (2 * (L + 1)) 1 ++ ms =
        1 :: 1 :: (List.replicate (2 * L) 1 ++ ms) := by
      have : 2 * (L + 1) = 2 * L + 1 + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ]
      rfl
    rw [hrep, alternation_true_cons, exists_len_one_iff]
    simp only [alternation_false_cons, forall_len_one_iff]
    constructor
    · rintro ⟨x, hall⟩
      have h' := hall false
      have hstep : Alternation true (List.replicate (2 * L) 1 ++ ms)
          (fun z ↦ P (x :: evenBitsFrom z 0 L) (z.drop (2 * L))) := by
        refine (alternation_congr fun z ↦ ?_).mp h'
        have hdrop : (x :: false :: z).drop (2 * (L + 1)) = z.drop (2 * L) := by
          rw [show 2 * (L + 1) = 2 * L + 2 by omega]; rfl
        simp only [List.singleton_append, evenBitsFrom_zero_cons_cons, hdrop]
      obtain ⟨u', hu', hms⟩ := (ih (fun u z ↦ P (x :: u) z)).mp hstep
      exact ⟨x :: u', by simp [hu'], hms⟩
    · rintro ⟨u, hu, hms⟩
      cases u with
      | nil => simp at hu
      | cons x u' =>
        have hu' : u'.length = L := by simpa using hu
        refine ⟨x, fun y ↦ ?_⟩
        have hstep := (ih (fun u z ↦ P (x :: u) z)).mpr ⟨u', hu', hms⟩
        refine (alternation_congr fun z ↦ ?_).mp hstep
        have hdrop : (x :: y :: z).drop (2 * (L + 1)) = z.drop (2 * L) := by
          rw [show 2 * (L + 1) = 2 * L + 2 by omega]; rfl
        simp only [List.singleton_append, evenBitsFrom_zero_cons_cons, hdrop]

/-- Universal `L`-bit move block using the odd positions of `2 * L` single-bit moves. -/
theorem alternation_odd_block (L : ℕ) (ms : List ℕ) (P : List Bool → List Bool → Prop) :
    Alternation true (List.replicate (2 * L) 1 ++ ms)
        (fun w ↦ P (evenBitsFrom w 1 L) (w.drop (2 * L))) ↔
      ∀ u, u.length = L → Alternation true ms (P u) := by
  induction L generalizing P with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, List.drop_zero, evenBitsFrom,
      List.range_zero, List.map_nil]
    constructor
    · intro h u hu
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact h
    · intro h; exact h [] rfl
  | succ L ih =>
    have hrep : List.replicate (2 * (L + 1)) 1 ++ ms =
        1 :: 1 :: (List.replicate (2 * L) 1 ++ ms) := by
      have : 2 * (L + 1) = 2 * L + 1 + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ]
      rfl
    rw [hrep, alternation_true_cons, exists_len_one_iff]
    simp only [alternation_false_cons, forall_len_one_iff]
    constructor
    · rintro ⟨x, hall⟩ u hu
      cases u with
      | nil => simp at hu
      | cons y u' =>
        have hu' : u'.length = L := by simpa using hu
        have hstep : Alternation true (List.replicate (2 * L) 1 ++ ms)
            (fun z ↦ P (y :: evenBitsFrom z 1 L) (z.drop (2 * L))) := by
          refine (alternation_congr fun z ↦ ?_).mp (hall y)
          have hdrop : (x :: y :: z).drop (2 * (L + 1)) = z.drop (2 * L) := by
            rw [show 2 * (L + 1) = 2 * L + 2 by omega]; rfl
          simp only [List.singleton_append, evenBitsFrom_one_cons_cons, hdrop]
        exact (ih (fun u z ↦ P (y :: u) z)).mp hstep u' hu'
    · intro hall
      refine ⟨false, fun y ↦ ?_⟩
      have hstep : Alternation true (List.replicate (2 * L) 1 ++ ms)
          (fun z ↦ P (y :: evenBitsFrom z 1 L) (z.drop (2 * L))) :=
        (ih (fun u z ↦ P (y :: u) z)).mpr fun u' hu' ↦ hall (y :: u') (by simp [hu'])
      refine (alternation_congr fun z ↦ ?_).mp hstep
      have hdrop : (false :: y :: z).drop (2 * (L + 1)) = z.drop (2 * L) := by
        rw [show 2 * (L + 1) = 2 * L + 2 by omega]; rfl
      simp only [List.singleton_append, evenBitsFrom_one_cons_cons, hdrop]

/-- Polynomial-time computability of `evenBitsFrom`. -/
theorem computableInPolyTime_evenBitsFrom {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {off L : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hoff : ComputableInPolyTime off encIn encUnary)
    (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun x ↦ evenBitsFrom (w x) (off x) (L x)) encIn encBits := by
  have hRange := ComputableInPolyTime.unary_range' hL
  refine ComputableInPolyTime.mapToBitsWithInput hRange ?_
  have hX := ComputableInPolyTime.fst encIn encUnary
  have hI := ComputableInPolyTime.snd encIn encUnary
  have hIdx := ComputableInPolyTime.unary_add' (hoff.comp hX)
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hI))
  exact (ComputableInPolyTime.bitsGetDWithInput (hw.comp hX) hIdx false).of_enc_eq fun _ ↦ rfl

/-! ### Unary-Bitstring Index Decoding (`firstTrue`) -/

/-- Index of the first `true` bit in `u`, or `u.length` if all bits are `false`. -/
@[expose]
def firstTrue (u : List Bool) : ℕ :=
  ((List.range u.length).find? fun i ↦ u.getD i false).getD u.length

theorem firstTrue_le (u : List Bool) : firstTrue u ≤ u.length := by
  unfold firstTrue
  cases h : (List.range u.length).find? (fun i ↦ u.getD i false) with
  | none => exact le_rfl
  | some i =>
    have hmem := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    exact Nat.le_of_lt hmem

theorem exists_firstTrue_eq {L i : ℕ} (hi : i < L) :
    ∃ u : List Bool, u.length = L ∧ firstTrue u = i := by
  let u : List Bool := List.replicate i false ++ true :: List.replicate (L - i - 1) false
  have hlen : u.length = L := by
    simp only [u, List.length_append, List.length_cons, List.length_replicate]
    omega
  refine ⟨u, hlen, ?_⟩
  unfold firstTrue
  rw [hlen]
  have hfind : (List.range L).find? (fun j ↦ u.getD j false) = some i := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨?_, List.range i, (List.range (L - i - 1)).map (fun k ↦ i + 1 + k), ?_, ?_⟩
    · simp only [u, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp : (List.replicate i false).length ≤ i),
        List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · apply List.ext_getElem
      · simp only [List.length_range, List.length_append, List.length_cons, List.length_map]
        omega
      · intro k hk1 hk2
        rw [List.getElem_range]
        by_cases hki : k < i
        · rw [List.getElem_append_left (by simp [hki]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range]
          by_cases hkeq : k = i
          · subst hkeq; simp
          · simp only [List.getElem_cons, show k - i ≠ 0 by omega, ↓reduceDIte, List.getElem_map,
              List.getElem_range]
            omega
    · intro j hj
      rw [List.mem_range] at hj
      simp only [u, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hj] : j < (List.replicate i false).length),
        List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some, Bool.not_false]
  rw [hfind, Option.getD_some]

/-- Polynomial-time computability of `firstTrue`. -/
theorem computableInPolyTime_firstTrue :
    ComputableInPolyTime firstTrue encBits encUnary := by
  have hLen := ComputableInPolyTime.length_bits
  have hRange := ComputableInPolyTime.unary_range' hLen
  have hFind : ComputableInPolyTime
      (fun u : List Bool ↦ (List.range u.length).find? fun i ↦ u.getD i false)
      encBits (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput hRange ?_
    exact ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary) false
  exact (ComputableInPolyTime.optionGetDWithInput hFind hLen).of_enc_eq fun _ ↦ rfl

/-! ### Encoding Length Helpers for Bounded-Growth Folds -/

theorem length_encList_cons_eq {α : Type*} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    (encList enc (x :: xs)).length = 2 * (enc x).length + 1 + (encList enc xs).length := by
  rw [encList_cons, List.length_append, length_frame]

theorem length_encElem_le_encList {α : Type*} (enc : α ↪ List Bool) {x : α} {xs : List α}
    (hx : x ∈ xs) : (enc x).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [length_encList_cons_eq]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem length_encOption_le {α : Type*} (enc : α ↪ List Bool) (o : Option α) :
    (encOption enc o).length ≤ 1 + (o.map fun x ↦ (enc x).length).getD 0 := by
  cases o with
  | none => simp [encOption]
  | some x => simp [encOption]

/-! ### Polynomial-Time Closedness Checker for `Formula` -/

/-- Check whether every atom token `(0, a, π)` in `toks` has its trace variable `π` in `bt`. -/
@[expose]
def qfTraceClosedBool (bt : List ℕ) (toks : List (ℕ × ℕ × ℕ)) : Bool :=
  toks.all fun t ↦ decide (t.1 ≠ 0) || bt.any (fun v ↦ decide (v = t.2.2))

theorem qfTraceClosedBool_eq_true_iff (bt : List ℕ) (ψ : QFFormula) :
    qfTraceClosedBool bt ψ.tokens = true ↔ ∀ π ∈ ψ.freeTraceVars, π ∈ bt := by
  have hmem : ∀ π, π ∈ ψ.freeTraceVars ↔ ∃ t ∈ ψ.tokens, t.1 = 0 ∧ t.2.2 = π := by
    induction ψ with
    | atom a π' =>
      intro π
      simp only [QFFormula.freeTraceVars_atom, QFFormula.tokens_atom, List.mem_singleton]
      exact ⟨fun h ↦ ⟨(0, a, π'), rfl, rfl, h.symm⟩, by rintro ⟨_, rfl, _, rfl⟩; rfl⟩
    | neg ψ ih =>
      intro π
      simp only [QFFormula.freeTraceVars_neg, QFFormula.tokens_neg, List.mem_cons, ih]
      constructor
      · rintro ⟨t, ht, h0, h2⟩; exact ⟨t, Or.inr ht, h0, h2⟩
      · rintro ⟨t, rfl | ht, h0, h2⟩
        · cases h0
        · exact ⟨t, ht, h0, h2⟩
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro π
      simp only [QFFormula.freeTraceVars_or, QFFormula.tokens_or, List.cons_append, List.mem_cons,
        List.mem_append, ih₁, ih₂]
      constructor
      · rintro (⟨t, ht, h0, h2⟩ | ⟨t, ht, h0, h2⟩)
        · exact ⟨t, Or.inr (Or.inl ht), h0, h2⟩
        · exact ⟨t, Or.inr (Or.inr ht), h0, h2⟩
      · rintro ⟨t, rfl | ht | ht, h0, h2⟩
        · cases h0
        · exact Or.inl ⟨t, ht, h0, h2⟩
        · exact Or.inr ⟨t, ht, h0, h2⟩
    | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
      intro π
      simp only [QFFormula.freeTraceVars_untilOp, QFFormula.tokens_untilOp, List.cons_append,
        List.mem_cons, List.mem_append, ih₁, ih₂]
      constructor
      · rintro (⟨t, ht, h0, h2⟩ | ⟨t, ht, h0, h2⟩)
        · exact ⟨t, Or.inr (Or.inl ht), h0, h2⟩
        · exact ⟨t, Or.inr (Or.inr ht), h0, h2⟩
      · rintro ⟨t, rfl | ht | ht, h0, h2⟩
        · cases h0
        · exact Or.inl ⟨t, ht, h0, h2⟩
        · exact Or.inr ⟨t, ht, h0, h2⟩
    | next ψ ih =>
      intro π
      simp only [QFFormula.freeTraceVars_next, QFFormula.tokens_next, List.mem_cons, ih]
      constructor
      · rintro ⟨t, ht, h0, h2⟩; exact ⟨t, Or.inr ht, h0, h2⟩
      · rintro ⟨t, rfl | ht, h0, h2⟩
        · cases h0
        · exact ⟨t, ht, h0, h2⟩
  simp only [qfTraceClosedBool, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true]
  constructor
  · intro h π hπ
    obtain ⟨t, ht, h0, rfl⟩ := (hmem π).mp hπ
    rcases h t ht with hne | ⟨v, hv, rfl⟩
    · exact absurd h0 hne
    · exact hv
  · intro h t ht
    by_cases h0 : t.1 = 0
    · right
      exact ⟨t.2.2, h t.2.2 ((hmem t.2.2).mpr ⟨t, ht, h0, rfl⟩), rfl⟩
    · exact Or.inl h0

theorem computableInPolyTime_qfTraceClosedBool {γ : Type} {encIn : γ ↪ List Bool}
    {bt : γ → List ℕ} {toks : γ → List (ℕ × ℕ × ℕ)}
    (hbt : ComputableInPolyTime bt encIn (encList encNat))
    (htoks : ComputableInPolyTime toks encIn (encList (encPair encNat (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x ↦ qfTraceClosedBool (bt x) (toks x)) encIn encBool := by
  let encTok := encPair encNat (encPair encNat encNat)
  refine ComputableInPolyTime.allWithInput htoks ?_
  have hX := ComputableInPolyTime.fst encIn encTok
  have hT := ComputableInPolyTime.snd encIn encTok
  have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hT
  have hPi := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hT)
  have hNe := ComputableInPolyTime.decide_ne hTag (ComputableInPolyTime.const 0)
  have hAny : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ × ℕ) ↦ (bt p.1).any fun v ↦ decide (v = p.2.2.2))
      (encPair encIn encTok) encBool := by
    refine ComputableInPolyTime.anyWithInput (hbt.comp hX) ?_
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair encIn encTok) encNat)
      (hPi.comp (ComputableInPolyTime.fst (encPair encIn encTok) encNat))
  exact (ComputableInPolyTime.bool_or' hNe hAny).of_enc_eq fun _ ↦ rfl

/-- Single fold step for checking `Formula.Closed`. -/
@[expose]
def formulaClosedStep (st : (List ℕ × List ℕ) × Bool) (q : ℕ × ℕ × ℕ) :
    (List ℕ × List ℕ) × Bool :=
  if decide (q.1 = 0) || decide (q.1 = 1) then
    ((st.1.1, q.2.1 :: st.1.2), st.2)
  else
    ((q.2.1 :: st.1.1, st.1.2), st.2 && st.1.2.any (fun s ↦ decide (s = q.2.2)))

/-- Polynomial-time Boolean decision procedure for `Formula.Closed`. -/
@[expose]
def formulaClosedBool (φ : Formula) : Bool :=
  let res := φ.quantPrefix.foldl formulaClosedStep (([], [globalSetVar]), true)
  res.2 && qfTraceClosedBool res.1.1 φ.matrix.tokens

private theorem formulaClosedStep_foldl_eq (φ : Formula) (bt bs : List ℕ) (ok : Bool) :
    ((φ.quantPrefix.foldl formulaClosedStep ((bt, bs), ok)).2 &&
        qfTraceClosedBool (φ.quantPrefix.foldl formulaClosedStep ((bt, bs), ok)).1.1
          φ.matrix.tokens) = true ↔
      ok = true ∧
      (∀ π ∈ φ.freeTraceVars, π ∈ bt) ∧
      (∀ X ∈ φ.freeSetVars, X ∈ bs) := by
  induction φ generalizing bt bs ok with
  | qf ψ =>
    simp only [Formula.quantPrefix_qf, Formula.matrix_qf, List.foldl_nil, Bool.and_eq_true,
      qfTraceClosedBool_eq_true_iff, Formula.freeTraceVars_qf, Formula.freeSetVars_qf,
      List.not_mem_nil, false_implies, implies_true, and_true]
  | forallSet X φ ih =>
    simp only [Formula.quantPrefix_forallSet, Formula.matrix_forallSet, List.foldl_cons,
      formulaClosedStep, decide_true, Bool.true_or, ↓reduceIte, Formula.freeTraceVars_forallSet,
      Formula.freeSetVars_forallSet]
    rw [ih bt (X :: bs) ok]
    simp only [List.mem_filter, bne_iff_ne, List.mem_cons]
    constructor
    · rintro ⟨hok, htr, hset⟩
      refine ⟨hok, htr, fun Y ⟨hY, hne⟩ ↦ ?_⟩
      rcases hset Y hY with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · rintro ⟨hok, htr, hset⟩
      refine ⟨hok, htr, fun Y hY ↦ ?_⟩
      by_cases hYX : Y = X
      · exact Or.inl hYX
      · exact Or.inr (hset Y ⟨hY, hYX⟩)
  | existsSet X φ ih =>
    simp only [Formula.quantPrefix_existsSet, Formula.matrix_existsSet, List.foldl_cons,
      formulaClosedStep, show ¬ ((1 : ℕ) = 0) by decide, decide_false, decide_true, Bool.false_or,
      ↓reduceIte, Formula.freeTraceVars_existsSet, Formula.freeSetVars_existsSet]
    rw [ih bt (X :: bs) ok]
    simp only [List.mem_filter, bne_iff_ne, List.mem_cons]
    constructor
    · rintro ⟨hok, htr, hset⟩
      refine ⟨hok, htr, fun Y ⟨hY, hne⟩ ↦ ?_⟩
      rcases hset Y hY with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · rintro ⟨hok, htr, hset⟩
      refine ⟨hok, htr, fun Y hY ↦ ?_⟩
      by_cases hYX : Y = X
      · exact Or.inl hYX
      · exact Or.inr (hset Y ⟨hY, hYX⟩)
  | forallTrace π X φ ih =>
    simp only [Formula.quantPrefix_forallTrace, Formula.matrix_forallTrace, List.foldl_cons,
      formulaClosedStep, show ¬ ((2 : ℕ) = 0) by decide, show ¬ ((2 : ℕ) = 1) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Formula.freeTraceVars_forallTrace, Formula.freeSetVars_forallTrace]
    rw [ih (π :: bt) bs (ok && bs.any fun s ↦ decide (s = X))]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_filter, bne_iff_ne,
      List.mem_cons]
    constructor
    · rintro ⟨⟨hok, s, hs, rfl⟩, htr, hset⟩
      refine ⟨hok, fun v ⟨hv, hne⟩ ↦ ?_, fun Y hY ↦ ?_⟩
      · rcases htr v hv with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      · rcases hY with rfl | hY'
        · exact hs
        · exact hset Y hY'
    · rintro ⟨hok, htr, hset⟩
      refine ⟨⟨hok, X, hset X (Or.inl rfl), rfl⟩, fun v hv ↦ ?_, fun Y hY ↦ hset Y (Or.inr hY)⟩
      by_cases hvπ : v = π
      · exact Or.inl hvπ
      · exact Or.inr (htr v ⟨hv, hvπ⟩)
  | existsTrace π X φ ih =>
    simp only [Formula.quantPrefix_existsTrace, Formula.matrix_existsTrace, List.foldl_cons,
      formulaClosedStep, show ¬ ((3 : ℕ) = 0) by decide, show ¬ ((3 : ℕ) = 1) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Formula.freeTraceVars_existsTrace, Formula.freeSetVars_existsTrace]
    rw [ih (π :: bt) bs (ok && bs.any fun s ↦ decide (s = X))]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_filter, bne_iff_ne,
      List.mem_cons]
    constructor
    · rintro ⟨⟨hok, s, hs, rfl⟩, htr, hset⟩
      refine ⟨hok, fun v ⟨hv, hne⟩ ↦ ?_, fun Y hY ↦ ?_⟩
      · rcases htr v hv with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      · rcases hY with rfl | hY'
        · exact hs
        · exact hset Y hY'
    · rintro ⟨hok, htr, hset⟩
      refine ⟨⟨hok, X, hset X (Or.inl rfl), rfl⟩, fun v hv ↦ ?_, fun Y hY ↦ hset Y (Or.inr hY)⟩
      by_cases hvπ : v = π
      · exact Or.inl hvπ
      · exact Or.inr (htr v ⟨hv, hvπ⟩)

theorem formulaClosedBool_eq_true_iff (φ : Formula) :
    formulaClosedBool φ = true ↔ φ.Closed := by
  rw [formulaClosedBool, formulaClosedStep_foldl_eq]
  simp only [true_and, List.not_mem_nil, imp_false, List.mem_singleton, Formula.closed_iff,
    List.eq_nil_iff_forall_not_mem]

theorem computableInPolyTime_formulaClosedBool :
    ComputableInPolyTime formulaClosedBool encFormula encBool := by
  let encTok := encPair encNat (encPair encNat encNat)
  let encSt := encPair (encPair (encList encNat) (encList encNat)) encBool
  have hUnpack : ComputableInPolyTime (fun φ : Formula ↦ (φ.quantPrefix, φ.matrix))
      encFormula (encPair (encList encTok) encQFFormula) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hPref : ComputableInPolyTime Formula.quantPrefix encFormula (encList encTok) :=
    (ComputableInPolyTime.fst (encList encTok) encQFFormula).comp hUnpack
  have hMat : ComputableInPolyTime (fun φ : Formula ↦ φ.matrix.tokens)
      encFormula (encList encTok) :=
    (ComputableInPolyTime.of_eq (f := QFFormula.tokens) fun _ ↦ rfl).comp
      ((ComputableInPolyTime.snd (encList encTok) encQFFormula).comp hUnpack)
  have hStep : ComputableInPolyTime
      (fun p : ((Bool × ((List ℕ × List ℕ) × Bool)) × (ℕ × ℕ × ℕ)) ↦
        formulaClosedStep p.1.2 p.2)
      (encPair (encPair encBool encSt) encTok) encSt := by
    have hP1 := ComputableInPolyTime.fst (encPair encBool encSt) encTok
    have hSt := (ComputableInPolyTime.snd encBool encSt).comp hP1
    have hQ := ComputableInPolyTime.snd (encPair encBool encSt) encTok
    have hBtBs := (ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat))
      encBool).comp hSt
    have hOk := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat))
      encBool).comp hSt
    have hBt := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hBtBs
    have hBs := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hBtBs
    have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hQ
    have hV1 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hV2 := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hIsSet := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 1))
    have hInBs : ComputableInPolyTime
        (fun p : ((Bool × ((List ℕ × List ℕ) × Bool)) × (ℕ × ℕ × ℕ)) ↦
          p.1.2.1.2.any fun s ↦ decide (s = p.2.2.2))
        (encPair (encPair encBool encSt) encTok) encBool := by
      refine ComputableInPolyTime.anyWithInput hBs ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encPair (encPair encBool encSt) encTok) encNat)
        (hV2.comp (ComputableInPolyTime.fst (encPair (encPair encBool encSt) encTok) encNat))
    exact (ComputableInPolyTime.ite hIsSet
      ((hBt.prod (ComputableInPolyTime.cons' hV1 hBs)).prod hOk)
      (((ComputableInPolyTime.cons' hV1 hBt).prod hBs).prod
        (ComputableInPolyTime.bool_and' hOk hInBs))).of_enc_eq fun _ ↦ rfl
  have hFold : ComputableInPolyTime
      (fun φ : Formula ↦ φ.quantPrefix.foldl formulaClosedStep (([], [globalSetVar]), true))
      encFormula encSt := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encTok) (encL := encList encTok) (encP := encBool) (encB := encSt)
      (par := fun _ : Formula ↦ false) (list := Formula.quantPrefix)
      (init := fun _ : Formula ↦ (([], [globalSetVar]), true))
      (step := fun (_ : Bool) st q ↦ formulaClosedStep st q)
      (ComputableInPolyTime.const false) hPref
      (ComputableInPolyTime.const (([], [globalSetVar]), true)) hStep
      (growth := fun φ ↦ 8 * (encFormula φ).length + 16)
      (PolyBounded.of_forall_le 16 1 fun φ ↦ by simp only [pow_one]; omega)
      fun φ st q hq ↦ ?_
    have hq_le : (encNat q.2.1).length ≤ (encFormula φ).length := by
      have h1 := length_le_encPair_left encNat encNat (q.2.1, q.2.2)
      have h2 := length_le_encPair_right encNat (encPair encNat encNat) q
      have h3 := length_encElem_le_encList encTok hq
      have h4 := length_le_encPair_left (encList encTok) encQFFormula (φ.quantPrefix, φ.matrix)
      exact h1.trans (h2.trans (h3.trans h4))
    have hlen_bool : ∀ b : Bool, (encBool b).length = 1 := fun b ↦ by cases b <;> rfl
    rcases st with ⟨⟨bt, bs⟩, ok⟩
    dsimp only [formulaClosedStep]
    split_ifs <;>
      simp only [encSt, length_encPair, length_encList_cons_eq, hlen_bool] <;>
      omega
  have hResOk := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat))
    encBool).comp hFold
  have hResBt := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBool).comp hFold)
  exact (ComputableInPolyTime.bool_and' hResOk
    (computableInPolyTime_qfTraceClosedBool hResBt hMat)).of_enc_eq fun _ ↦ rfl

/-! ### Alternating Game Verifier for `MCHyper2TreeCombined` -/

/-- State carried across the quantifier prefix of `Formula` during the alternating game. -/
private abbrev H2GameState : Type :=
  (List (ℕ × FinTrace) × List (ℕ × List Bool)) × (ℕ × Option Bool)

private abbrev encH2GameState : H2GameState ↪ List Bool :=
  encPair
    (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    (encPair encUnary (encOption encBool))

/-- Process one quantifier `(tag, v1, v2)` of a `Formula` from game transcript `w`. -/
@[expose]
def hyper2GameStep (T : List FinTrace) (w : List Bool)
    (st : (List (ℕ × FinTrace) × List (ℕ × List Bool)) × (ℕ × Option Bool))
    (q : ℕ × ℕ × ℕ) :
    (List (ℕ × FinTrace) × List (ℕ × List Bool)) × (ℕ × Option Bool) :=
  let m := T.length
  let pos := st.2.1
  let pos' := pos + 2 * m
  st.2.2.elim
    (if decide (q.1 = 0) || decide (q.1 = 1) then
      let u := evenBitsFrom w (pos + if decide (q.1 = 0) then 1 else 0) m
      ((st.1.1, (q.2.1, u) :: st.1.2), (pos', none))
    else
      let u := evenBitsFrom w (pos + if decide (q.1 = 2) then 1 else 0) m
      let idx := firstTrue u
      if decide (idx < m) && (lookupMask st.1.2 q.2.2).getD idx false then
        (((q.2.1, T.getD idx []) :: st.1.1, st.1.2), (pos', none))
      else
        (st.1, (pos', some (decide (q.1 = 2)))))
    (fun b ↦ (st.1, (pos', some b)))

/-- Polynomial-time alternating game verifier for `MCHyper2TreeCombined`. -/
@[expose]
def hyper2TreeGameEval (p : (KripkeStructure × Formula) × List Bool) : Bool :=
  let K := p.1.1
  let φ := p.1.2
  let w := p.2
  if isTreeShapedBool K && formulaClosedBool φ then
    let T := extractTreeTraces K
    let init : (List (ℕ × FinTrace) × List (ℕ × List Bool)) × (ℕ × Option Bool) :=
      (([], [(globalSetVar, List.replicate T.length true)]), (0, none))
    let res := φ.quantPrefix.foldl (hyper2GameStep T w) init
    res.2.2.elim (evalQFAuto res.1.1 φ.matrix) id
  else
    false

private theorem hyper2GameStep_some (T : List FinTrace) (w : List Bool)
    (qs : List (ℕ × ℕ × ℕ)) (rd : List (ℕ × FinTrace) × List (ℕ × List Bool))
    (pos : ℕ) (b : Bool) :
    (qs.foldl (hyper2GameStep T w) (rd, (pos, some b))).2.2 = some b := by
  induction qs generalizing pos with
  | nil => rfl
  | cons q qs ih =>
    simpa [hyper2GameStep] using ih (pos + 2 * T.length)

private theorem hyper2GameStep_take (T : List FinTrace) (qs : List (ℕ × ℕ × ℕ))
    (w : List Bool) (st : H2GameState) (n : ℕ)
    (hn : st.2.1 + 2 * (qs.length * T.length) ≤ n) :
    qs.foldl (hyper2GameStep T (w.take n)) st = qs.foldl (hyper2GameStep T w) st := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, List.length_cons] at hn ⊢
    have hmul : (qs.length + 1) * T.length = qs.length * T.length + T.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle1 : st.2.1 + 1 + 2 * T.length ≤ n + 1 := by omega
    have hle0 : st.2.1 + 0 + 2 * T.length ≤ n + 1 := by omega
    have hstep : hyper2GameStep T (w.take n) st q = hyper2GameStep T w st q := by
      unfold hyper2GameStep
      cases st.2.2 with
      | some b => rfl
      | none =>
        simp only [Option.elim_none]
        by_cases h1 : (decide (q.1 = 0) || decide (q.1 = 1)) = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : decide (q.1 = 0) = true
          · simp only [h2, ↓reduceIte, evenBitsFrom_take hle1]
          · simp only [h2, ↓reduceIte, Bool.false_eq_true, evenBitsFrom_take hle0]
        · have h1F : (decide (q.1 = 0) || decide (q.1 = 1)) = false := Bool.eq_false_iff.mpr h1
          simp only [h1F, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : decide (q.1 = 2) = true
          · simp only [h2, ↓reduceIte, evenBitsFrom_take hle1]
          · simp only [h2, ↓reduceIte, Bool.false_eq_true, evenBitsFrom_take hle0]
    rw [hstep]
    have hpos : (hyper2GameStep T w st q).2.1 = st.2.1 + 2 * T.length := by
      unfold hyper2GameStep
      cases st.2.2 with
      | some b => rfl
      | none =>
        simp only [Option.elim_none]
        split_ifs <;> rfl
    exact ih _ (by rw [hpos]; omega)

private theorem hyper2GameStep_drop (T : List FinTrace) (qs : List (ℕ × ℕ × ℕ))
    (w : List Bool) (d : ℕ) (rd : List (ℕ × FinTrace) × List (ℕ × List Bool))
    (pos : ℕ) (early : Option Bool) :
    (qs.foldl (hyper2GameStep T (w.drop d)) (rd, (pos, early))).1 =
      (qs.foldl (hyper2GameStep T w) (rd, (d + pos, early))).1 ∧
    (qs.foldl (hyper2GameStep T (w.drop d)) (rd, (pos, early))).2.2 =
      (qs.foldl (hyper2GameStep T w) (rd, (d + pos, early))).2.2 := by
  induction qs generalizing rd pos early with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    simp only [List.foldl_cons, hyper2GameStep]
    cases early with
    | some b =>
      simpa only [Option.elim_some, Nat.add_assoc] using ih rd (pos + 2 * T.length) (some b)
    | none =>
      simp only [Option.elim_none, evenBitsFrom_drop, Nat.add_assoc]
      split_ifs <;> exact ih _ (pos + 2 * T.length) _

private theorem exists_mask_eq_setOfMask (T : List FinTrace) {A : Set Trace}
    (hA : A ⊆ setOfTraces T) :
    ∃ u : List Bool, u.length = T.length ∧ setOfMask T u = A := by
  classical
  let u : List Bool := (List.range T.length).map fun i ↦ decide ((T.getD i []).toTrace ∈ A)
  refine ⟨u, by simp [u], ?_⟩
  ext t
  simp only [mem_setOfMask_iff]
  constructor
  · rintro ⟨i, hi, hu, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [u, hi]),
      Option.getD_some] at hu
    simp only [u, List.getElem_map, List.getElem_range, decide_eq_true_eq] at hu
    exact hu
  · intro ht
    obtain ⟨w, hw, rfl⟩ := hA ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hget : T.getD i [] = T[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    refine ⟨i, hi, ?_, congrArg FinTrace.toTrace hget.symm⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [u, hi]), Option.getD_some]
    simp only [u, List.getElem_map, List.getElem_range, decide_eq_true_eq, hget]
    exact ht

private theorem hyper2GameEval_alternation_iff (T : List FinTrace) (φ : Formula)
    (ρ : List (ℕ × FinTrace)) (Δ : List (ℕ × List Bool)) :
    Alternation true (List.replicate (2 * (φ.quantPrefix.length * T.length)) 1)
        (fun w ↦
          (φ.quantPrefix.foldl (hyper2GameStep T w) ((ρ, Δ), (0, none))).2.2.elim
            (evalQFAuto (φ.quantPrefix.foldl (hyper2GameStep T w) ((ρ, Δ), (0, none))).1.1
              φ.matrix) id = true) ↔
      Formula.satisfies (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) φ := by
  induction φ generalizing ρ Δ with
  | qf ψ =>
    simp only [Formula.quantPrefix_qf, Formula.matrix_qf, List.length_nil, Nat.zero_mul,
      Nat.mul_zero, List.replicate_zero, List.foldl_nil, Option.elim_none, alternation_nil,
      Formula.satisfies_qf, evalQFAuto_eq_true_iff]
  | forallSet X φ ih =>
    have hsplit : List.replicate (2 * ((Formula.forallSet X φ).quantPrefix.length * T.length)) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * (φ.quantPrefix.length * T.length)) 1 := by
      simp only [Formula.quantPrefix_forallSet, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.mul_add]
      rw [Nat.add_comm, List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((Formula.forallSet X φ).quantPrefix.foldl (hyper2GameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((Formula.forallSet X φ).quantPrefix.foldl (hyper2GameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (Formula.forallSet X φ).matrix) id =
        (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
          ((ρ, (X, evenBitsFrom w 1 T.length) :: Δ), (0, none))).2.2.elim
          (evalQFAuto
            (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
              ((ρ, (X, evenBitsFrom w 1 T.length) :: Δ), (0, none))).1.1
            φ.matrix) id := by
      intro w
      simp only [Formula.quantPrefix_forallSet, Formula.matrix_forallSet, List.foldl_cons,
        hyper2GameStep, Option.elim_none, decide_true, Bool.true_or, ↓reduceIte, Nat.zero_add]
      have hd := hyper2GameStep_drop T φ.quantPrefix w (2 * T.length)
        (ρ, (X, evenBitsFrom w 1 T.length) :: Δ) 0 none
      simp only [Nat.add_zero] at hd
      rw [hd.1, hd.2]
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_odd_block T.length _ (fun u z ↦
        (φ.quantPrefix.foldl (hyper2GameStep T z) ((ρ, (X, u) :: Δ), (0, none))).2.2.elim
          (evalQFAuto
            (φ.quantPrefix.foldl (hyper2GameStep T z) ((ρ, (X, u) :: Δ), (0, none))).1.1
            φ.matrix) id = true)]
    simp only [ih, setEnvOfMask_cons, Formula.satisfies_forallSet]
    constructor
    · intro h A hA
      obtain ⟨u, hu, rfl⟩ := exists_mask_eq_setOfMask T hA
      exact h u hu
    · intro h u _
      exact h (setOfMask T u) (setOfMask_subset_setOfTraces T u)
  | existsSet X φ ih =>
    have hsplit : List.replicate (2 * ((Formula.existsSet X φ).quantPrefix.length * T.length)) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * (φ.quantPrefix.length * T.length)) 1 := by
      simp only [Formula.quantPrefix_existsSet, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.mul_add]
      rw [Nat.add_comm, List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((Formula.existsSet X φ).quantPrefix.foldl (hyper2GameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((Formula.existsSet X φ).quantPrefix.foldl (hyper2GameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (Formula.existsSet X φ).matrix) id =
        (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
          ((ρ, (X, evenBitsFrom w 0 T.length) :: Δ), (0, none))).2.2.elim
          (evalQFAuto
            (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
              ((ρ, (X, evenBitsFrom w 0 T.length) :: Δ), (0, none))).1.1
            φ.matrix) id := by
      intro w
      simp only [Formula.quantPrefix_existsSet, Formula.matrix_existsSet, List.foldl_cons,
        hyper2GameStep, Option.elim_none, show ¬ ((1 : ℕ) = 0) by decide, decide_false,
        decide_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hd := hyper2GameStep_drop T φ.quantPrefix w (2 * T.length)
        (ρ, (X, evenBitsFrom w 0 T.length) :: Δ) 0 none
      simp only [Nat.add_zero] at hd
      rw [hd.1, hd.2]
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_even_block T.length _ (fun u z ↦
        (φ.quantPrefix.foldl (hyper2GameStep T z) ((ρ, (X, u) :: Δ), (0, none))).2.2.elim
          (evalQFAuto
            (φ.quantPrefix.foldl (hyper2GameStep T z) ((ρ, (X, u) :: Δ), (0, none))).1.1
            φ.matrix) id = true)]
    simp only [ih, setEnvOfMask_cons, Formula.satisfies_existsSet]
    constructor
    · rintro ⟨u, _, h⟩
      exact ⟨setOfMask T u, setOfMask_subset_setOfTraces T u, h⟩
    · rintro ⟨A, hA, h⟩
      obtain ⟨u, hu, rfl⟩ := exists_mask_eq_setOfMask T hA
      exact ⟨u, hu, h⟩
  | forallTrace π X φ ih =>
    have hsplit :
        List.replicate (2 * ((Formula.forallTrace π X φ).quantPrefix.length * T.length)) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * (φ.quantPrefix.length * T.length)) 1 := by
      simp only [Formula.quantPrefix_forallTrace, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.mul_add]
      rw [Nat.add_comm, List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((Formula.forallTrace π X φ).quantPrefix.foldl (hyper2GameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((Formula.forallTrace π X φ).quantPrefix.foldl (hyper2GameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (Formula.forallTrace π X φ).matrix) id =
        (let u := evenBitsFrom w 1 T.length
         let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else true) := by
      intro w
      simp only [Formula.quantPrefix_forallTrace, Formula.matrix_forallTrace, List.foldl_cons,
        hyper2GameStep, Option.elim_none, show ¬ ((2 : ℕ) = 0) by decide,
        show ¬ ((2 : ℕ) = 1) by decide, decide_false, decide_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split_ifs with hvalid
      · have hd := hyper2GameStep_drop T φ.quantPrefix w (2 * T.length)
          ((π, T.getD (firstTrue (evenBitsFrom w 1 T.length)) []) :: ρ, Δ) 0 none
        simp only [Nat.add_zero] at hd
        rw [hd.1, hd.2]
      · rw [hyper2GameStep_some]
        rfl
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_odd_block T.length _ (fun u z ↦
        (let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (hyper2GameStep T z)
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (hyper2GameStep T z)
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else true) = true)]
    simp only [Formula.satisfies_forallTrace, setEnvOfMask_apply, mem_setOfMask_iff]
    constructor
    · rintro hall t ⟨i, hi, hmask, rfl⟩
      obtain ⟨u, hu, hft⟩ := exists_firstTrue_eq hi
      have h := hall u hu
      simp only [hft, hi, decide_true, hmask, Bool.and_self, ↓reduceIte] at h
      rw [ih, envOfFin_cons] at h
      exact h
    · intro hall u _
      by_cases hvalid : (decide (firstTrue u < T.length) &&
          (lookupMask Δ X).getD (firstTrue u) false) = true
      · simp only [hvalid, ↓reduceIte, ih, envOfFin_cons]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        exact hall _ ⟨firstTrue u, hvalid.1, hvalid.2, rfl⟩
      · have hf : (decide (firstTrue u < T.length) &&
            (lookupMask Δ X).getD (firstTrue u) false) = false := Bool.eq_false_iff.mpr hvalid
        simp only [hf, Bool.false_eq_true, ↓reduceIte, alternation_const]
  | existsTrace π X φ ih =>
    have hsplit :
        List.replicate (2 * ((Formula.existsTrace π X φ).quantPrefix.length * T.length)) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * (φ.quantPrefix.length * T.length)) 1 := by
      simp only [Formula.quantPrefix_existsTrace, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.mul_add]
      rw [Nat.add_comm, List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((Formula.existsTrace π X φ).quantPrefix.foldl (hyper2GameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((Formula.existsTrace π X φ).quantPrefix.foldl (hyper2GameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (Formula.existsTrace π X φ).matrix) id =
        (let u := evenBitsFrom w 0 T.length
         let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (hyper2GameStep T (w.drop (2 * T.length)))
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else false) := by
      intro w
      simp only [Formula.quantPrefix_existsTrace, Formula.matrix_existsTrace, List.foldl_cons,
        hyper2GameStep, Option.elim_none, show ¬ ((3 : ℕ) = 0) by decide,
        show ¬ ((3 : ℕ) = 1) by decide, show ¬ ((3 : ℕ) = 2) by decide, decide_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split_ifs with hvalid
      · have hd := hyper2GameStep_drop T φ.quantPrefix w (2 * T.length)
          ((π, T.getD (firstTrue (evenBitsFrom w 0 T.length)) []) :: ρ, Δ) 0 none
        simp only [Nat.add_zero] at hd
        rw [hd.1, hd.2]
      · rw [hyper2GameStep_some]
        rfl
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_even_block T.length _ (fun u z ↦
        (let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (hyper2GameStep T z)
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (hyper2GameStep T z)
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else false) = true)]
    simp only [Formula.satisfies_existsTrace, setEnvOfMask_apply, mem_setOfMask_iff]
    constructor
    · rintro ⟨u, _, h⟩
      by_cases hvalid : (decide (firstTrue u < T.length) &&
          (lookupMask Δ X).getD (firstTrue u) false) = true
      · simp only [hvalid, ↓reduceIte, ih, envOfFin_cons] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
        exact ⟨_, ⟨firstTrue u, hvalid.1, hvalid.2, rfl⟩, h⟩
      · have hf : (decide (firstTrue u < T.length) &&
            (lookupMask Δ X).getD (firstTrue u) false) = false := Bool.eq_false_iff.mpr hvalid
        simp only [hf, Bool.false_eq_true, ↓reduceIte, alternation_const] at h
    · rintro ⟨t, ⟨i, hi, hmask, rfl⟩, hsat⟩
      obtain ⟨u, hu, hft⟩ := exists_firstTrue_eq hi
      refine ⟨u, hu, ?_⟩
      simp only [hft, hi, decide_true, hmask, Bool.and_self, ↓reduceIte, ih, envOfFin_cons]
      exact hsat

private theorem computableInPolyTime_lookupMask_h2 :
    ComputableInPolyTime (fun p : List (ℕ × List Bool) × ℕ ↦ lookupMask p.1 p.2)
      (encPair (encList (encPair encNat encBits)) encNat) encBits := by
  have hD := ComputableInPolyTime.fst (encList (encPair encNat encBits)) encNat
  have hX := ComputableInPolyTime.snd (encList (encPair encNat encBits)) encNat
  have hFind : ComputableInPolyTime
      (fun p : List (ℕ × List Bool) × ℕ ↦ p.1.find? fun q ↦ decide (q.1 = p.2))
      (encPair (encList (encPair encNat encBits)) encNat)
      (encOption (encPair encNat encBits)) := by
    refine ComputableInPolyTime.findWithInput hD ?_
    have hDX := ComputableInPolyTime.fst
      (encPair (encList (encPair encNat encBits)) encNat) (encPair encNat encBits)
    have hQ := ComputableInPolyTime.snd
      (encPair (encList (encPair encNat encBits)) encNat) (encPair encNat encBits)
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encBits).comp hQ) (hX.comp hDX)
  have hMap : ComputableInPolyTime
      (fun p : List (ℕ × List Bool) × ℕ ↦
        (p.1.find? fun q ↦ decide (q.1 = p.2)).map Prod.snd)
      (encPair (encList (encPair encNat encBits)) encNat) (encOption encBits) :=
    ComputableInPolyTime.optionMapWithInput hFind
      (((ComputableInPolyTime.snd encNat encBits).comp
        (ComputableInPolyTime.snd (encPair (encList (encPair encNat encBits)) encNat)
          (encPair encNat encBits))).of_enc_eq fun _ ↦ rfl)
  exact ComputableInPolyTime.optionGetDWithInput hMap (ComputableInPolyTime.const [])

theorem computableInPolyTime_hyper2TreeGameEval :
    ComputableInPolyTime hyper2TreeGameEval
      (encPair (encPair encKripke encFormula) encBits) encBool := by
  let encKPhi := encPair encKripke encFormula
  let encIn := encPair encKPhi encBits
  let encTok := encPair encNat (encPair encNat encNat)
  let encTW := encPair (encList encFinTrace) encBits
  have hKPhi := ComputableInPolyTime.fst encKPhi encBits
  have hW := ComputableInPolyTime.snd encKPhi encBits
  have hK := (ComputableInPolyTime.fst encKripke encFormula).comp hKPhi
  have hPhi := (ComputableInPolyTime.snd encKripke encFormula).comp hKPhi
  have hCheck := ComputableInPolyTime.bool_and'
    (computableInPolyTime_isTreeShapedBool.comp hK)
    (computableInPolyTime_formulaClosedBool.comp hPhi)
  have hT : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦ extractTreeTraces p.1.1)
      encIn (encList encFinTrace) :=
    (computableInPolyTime_extractTreeTraces.comp hK).of_enc_eq fun _ ↦ rfl
  have hUnpack : ComputableInPolyTime (fun φ : Formula ↦ (φ.quantPrefix, φ.matrix))
      encFormula (encPair (encList encTok) encQFFormula) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hPref : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦ p.1.2.quantPrefix)
      encIn (encList encTok) :=
    (((ComputableInPolyTime.fst (encList encTok) encQFFormula).comp hUnpack).comp hPhi).of_enc_eq
      fun _ ↦ rfl
  have hMat : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦ p.1.2.matrix)
      encIn encQFFormula :=
    (((ComputableInPolyTime.snd (encList encTok) encQFFormula).comp hUnpack).comp hPhi).of_enc_eq
      fun _ ↦ rfl
  have hInit : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦
        ((([] : List (ℕ × FinTrace)),
          [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]),
         (0, (none : Option Bool))))
      encIn encH2GameState := by
    have hM := (ComputableInPolyTime.length_list encFinTrace).comp hT
    have hAllT : ComputableInPolyTime
        (fun p : (KripkeStructure × Formula) × List Bool ↦
          List.replicate (extractTreeTraces p.1.1).length true)
        encIn encBits :=
      (ComputableInPolyTime.mapToBitsWithInput
        (f := fun (_ : (KripkeStructure × Formula) × List Bool) (_ : ℕ) ↦ true)
        (ComputableInPolyTime.unary_range' hM)
        (ComputableInPolyTime.const true)).of_enc_eq fun p ↦
          congrArg encBits (by simp)
    have hDel : ComputableInPolyTime
        (fun p : (KripkeStructure × Formula) × List Bool ↦
          [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)])
        encIn (encList (encPair encNat encBits)) :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.const (encOut := encNat) globalSetVar).prod hAllT)
        (ComputableInPolyTime.const (encOut := encList (encPair encNat encBits)) [])
    exact ((ComputableInPolyTime.const (encOut := encList (encPair encNat encFinTrace)) []).prod
        hDel).prod
      ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encOption encBool) none))
  have hStep : ComputableInPolyTime
      (fun p : (((List FinTrace × List Bool) × H2GameState) × (ℕ × ℕ × ℕ)) ↦
        hyper2GameStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encTW encH2GameState) encTok) encH2GameState := by
    let encS := encPair (encPair encTW encH2GameState) encTok
    have hP1 := ComputableInPolyTime.fst (encPair encTW encH2GameState) encTok
    have hTW := (ComputableInPolyTime.fst encTW encH2GameState).comp hP1
    have hSt := (ComputableInPolyTime.snd encTW encH2GameState).comp hP1
    have hQ := ComputableInPolyTime.snd (encPair encTW encH2GameState) encTok
    have hTs := (ComputableInPolyTime.fst (encList encFinTrace) encBits).comp hTW
    have hWs := (ComputableInPolyTime.snd (encList encFinTrace) encBits).comp hTW
    have hM := (ComputableInPolyTime.length_list encFinTrace).comp hTs
    have hRD := (ComputableInPolyTime.fst _ (encPair encUnary (encOption encBool))).comp hSt
    have hPE := (ComputableInPolyTime.snd _ (encPair encUnary (encOption encBool))).comp hSt
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
      (encList (encPair encNat encBits))).comp hRD
    have hDel := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace))
      (encList (encPair encNat encBits))).comp hRD
    have hPos := (ComputableInPolyTime.fst encUnary (encOption encBool)).comp hPE
    have hEarly := (ComputableInPolyTime.snd encUnary (encOption encBool)).comp hPE
    have hPos' := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hM))
    have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hQ
    have hV1 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hV2 := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hEq0 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0)
    have hEq1 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 1)
    have hEq2 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 2)
    have hIsSet := ComputableInPolyTime.bool_or' hEq0 hEq1
    have hOffSet := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.ite hEq0 (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0))
    have hUSet := computableInPolyTime_evenBitsFrom hWs hOffSet hM
    have hSetBranch := (hRho.prod (ComputableInPolyTime.cons' (hV1.prod hUSet) hDel)).prod
      (hPos'.prod (ComputableInPolyTime.const (encOut := encOption encBool) none))
    have hOffTr := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.ite hEq2 (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0))
    have hUTr := computableInPolyTime_evenBitsFrom hWs hOffTr hM
    have hIdx := computableInPolyTime_firstTrue.comp hUTr
    have hMask := computableInPolyTime_lookupMask_h2.comp (hDel.prod hV2)
    have hValid := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hIdx hM)
      (ComputableInPolyTime.bitsGetDWithInput hMask hIdx false)
    have hTr := ComputableInPolyTime.listGetDWithInput hTs hIdx []
    have hTrOk := ((ComputableInPolyTime.cons' (hV1.prod hTr) hRho).prod hDel).prod
      (hPos'.prod (ComputableInPolyTime.const (encOut := encOption encBool) none))
    have hTrBad := hRD.prod (hPos'.prod ((ComputableInPolyTime.optionSome encBool).comp hEq2))
    have hNoneBranch : ComputableInPolyTime
        (fun p : ((List FinTrace × List Bool) × H2GameState) × (ℕ × ℕ × ℕ) ↦
          if decide (p.2.1 = 0) || decide (p.2.1 = 1) then
            ((p.1.2.1.1,
              (p.2.2.1, evenBitsFrom p.1.1.2
                (p.1.2.2.1 + if decide (p.2.1 = 0) then 1 else 0) p.1.1.1.length) :: p.1.2.1.2),
             (p.1.2.2.1 + 2 * p.1.1.1.length, none))
          else
            let idx := firstTrue (evenBitsFrom p.1.1.2
              (p.1.2.2.1 + if decide (p.2.1 = 2) then 1 else 0) p.1.1.1.length)
            if decide (idx < p.1.1.1.length) && (lookupMask p.1.2.1.2 p.2.2.2).getD idx false then
              (((p.2.2.1, p.1.1.1.getD idx []) :: p.1.2.1.1, p.1.2.1.2),
               (p.1.2.2.1 + 2 * p.1.1.1.length, none))
            else
              (p.1.2.1, (p.1.2.2.1 + 2 * p.1.1.1.length, some (decide (p.2.1 = 2)))))
        encS encH2GameState :=
      (ComputableInPolyTime.ite hIsSet hSetBranch
        (ComputableInPolyTime.ite hValid hTrOk hTrBad)).of_enc_eq fun _ ↦
          congrArg encH2GameState rfl
    have hSomeBranch : ComputableInPolyTime
        (fun p : (((List FinTrace × List Bool) × H2GameState) × (ℕ × ℕ × ℕ)) × Bool ↦
          (p.1.1.2.1, (p.1.1.2.2.1 + 2 * p.1.1.1.1.length, some p.2)))
        (encPair encS encBool) encH2GameState :=
      let hA := ComputableInPolyTime.fst encS encBool
      let hB := ComputableInPolyTime.snd encS encBool
      ((hRD.comp hA).prod
        ((hPos'.comp hA).prod ((ComputableInPolyTime.optionSome encBool).comp hB))).of_enc_eq
        fun _ ↦ congrArg encH2GameState rfl
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : ((List FinTrace × List Bool) × H2GameState) × (ℕ × ℕ × ℕ)) (b : Bool) ↦
        (p.1.2.1, (p.1.2.2.1 + 2 * p.1.1.1.length, some b)))
      hEarly hNoneBranch hSomeBranch).of_enc_eq fun p ↦ congrArg encH2GameState (by
        rcases p with ⟨⟨⟨T, w⟩, ⟨⟨ρ, Δ⟩, ⟨pos, early⟩⟩⟩, ⟨tag, v1, v2⟩⟩
        cases early <;> rfl)
  have hTWPar : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦ (extractTreeTraces p.1.1, p.2))
      encIn encTW := hT.prod hW
  have hFold : ComputableInPolyTime
      (fun p : (KripkeStructure × Formula) × List Bool ↦
        p.1.2.quantPrefix.foldl (hyper2GameStep (extractTreeTraces p.1.1) p.2)
          (([], [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]),
           (0, none)))
      encIn encH2GameState := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encTok) (encL := encList encTok) (encP := encTW) (encB := encH2GameState)
      (par := fun p : (KripkeStructure × Formula) × List Bool ↦ (extractTreeTraces p.1.1, p.2))
      (list := fun p : (KripkeStructure × Formula) × List Bool ↦ p.1.2.quantPrefix)
      (init := fun p : (KripkeStructure × Formula) × List Bool ↦
        (([], [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]), (0, none)))
      (step := fun tw st q ↦ hyper2GameStep tw.1 tw.2 st q)
      hTWPar hPref hInit hStep
      (growth := fun p ↦ 32 * (encIn p).length +
        32 * (encList encFinTrace (extractTreeTraces p.1.1)).length + 64)
      ((((PolyBounded.const 32).mul .self).add
        ((PolyBounded.const 32).mul hT.polyBounded_length)).add (.const 64))
      fun p st q hq ↦ ?_
    have hm_le : (extractTreeTraces p.1.1).length ≤ (encIn p).length := by
      have h1 := extractTreeTraces_length_le p.1.1
      have h2 := KripkeStructure.numStates_le_encKripke p.1.1
      have h3 := length_le_encPair_left encKripke encFormula p.1
      have h4 := length_le_encPair_left encKPhi encBits p
      exact h1.trans (h2.trans (h3.trans h4))
    have hq_le : (encNat q.2.1).length ≤ (encIn p).length := by
      have h1 := length_le_encPair_left encNat encNat (q.2.1, q.2.2)
      have h2 := length_le_encPair_right encNat (encPair encNat encNat) q
      have h3 := length_encElem_le_encList encTok hq
      have h4 := length_le_encPair_left (encList encTok) encQFFormula
        (p.1.2.quantPrefix, p.1.2.matrix)
      have h5 := length_le_encPair_right encKripke encFormula p.1
      have h6 := length_le_encPair_left encKPhi encBits p
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    have hTr_le : ∀ idx, (encFinTrace ((extractTreeTraces p.1.1).getD idx [])).length ≤
        (encList encFinTrace (extractTreeTraces p.1.1)).length := by
      intro idx
      by_cases hidx : idx < (extractTreeTraces p.1.1).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact length_encElem_le_encList encFinTrace (List.getElem_mem hidx)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have : (encFinTrace []).length = 0 := by simp [encFinTrace_apply, encList_nil]
        omega
    have hOpt_le : ∀ o : Option Bool, (encOption encBool o).length ≤ 2 := by
      intro o
      have h := length_encOption_le encBool o
      cases o with
      | none => exact h.trans (by decide)
      | some b => exact h.trans (by simp)
    have hBits_len : ∀ u : List Bool, (encBits u).length = u.length := fun _ ↦ rfl
    rcases st with ⟨⟨ρ, Δ⟩, ⟨pos, early⟩⟩
    unfold hyper2GameStep
    cases early with
    | some b =>
      simp only [Option.elim_some, encH2GameState, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    | none =>
      simp only [Option.elim_none]
      split_ifs
      · simp only [encH2GameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate, hBits_len, length_evenBitsFrom]
        have := hOpt_le none
        omega
      · simp only [encH2GameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate, hBits_len, length_evenBitsFrom]
        have := hOpt_le none
        omega
      · simp only [encH2GameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate]
        have := hTr_le (firstTrue (evenBitsFrom p.2 (pos + 1) (extractTreeTraces p.1.1).length))
        have := hOpt_le none
        omega
      · simp only [encH2GameState, length_encPair, encUnary_apply, List.length_replicate]
        have := hOpt_le (some (decide (q.1 = 2)))
        have := hOpt_le none
        omega
      · simp only [encH2GameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate]
        have := hTr_le (firstTrue (evenBitsFrom p.2 (pos + 0) (extractTreeTraces p.1.1).length))
        have := hOpt_le none
        omega
      · simp only [encH2GameState, length_encPair, encUnary_apply, List.length_replicate]
        have := hOpt_le (some (decide (q.1 = 2)))
        have := hOpt_le none
        omega
  have hResRD := (ComputableInPolyTime.fst _ (encPair encUnary (encOption encBool))).comp hFold
  have hResPE := (ComputableInPolyTime.snd _ (encPair encUnary (encOption encBool))).comp hFold
  have hResRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
    (encList (encPair encNat encBits))).comp hResRD
  have hResEarly := (ComputableInPolyTime.snd encUnary (encOption encBool)).comp hResPE
  have hEval := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (KripkeStructure × Formula) × List Bool) (b : Bool) ↦ b)
    hResEarly
    (computableInPolyTime_evalQFAuto.comp (hResRho.prod hMat))
    (ComputableInPolyTime.snd encIn encBool)
  exact (ComputableInPolyTime.ite hCheck hEval (ComputableInPolyTime.const false)).of_enc_eq
    fun _ ↦ rfl

private theorem length_quantPrefix_le_encFormula (φ : Formula) :
    φ.quantPrefix.length ≤ (encFormula φ).length := by
  have h1 : φ.quantPrefix.length ≤
      (encList (encPair encNat (encPair encNat encNat)) φ.quantPrefix).length := by
    generalize φ.quantPrefix = qs
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [length_encList_cons_eq, List.length_cons]
      omega
  have h2 := length_le_encPair_left (encList (encPair encNat (encPair encNat encNat)))
    encQFFormula (φ.quantPrefix, φ.matrix)
  exact h1.trans h2

/-- **Lemma `proofs1:trees:inpspace` (`main.tex:849-863`)**: model checking full Hyper²LTL on
tree-shaped Kripke structures is in `PSPACE` in the combined size of the structure and formula. -/
theorem mcHyper2TreeCombined_mem_PSPACE :
    MCHyper2TreeCombined ∈ PSPACE (encPair encKripke encFormula) := by
  rw [mem_PSPACE_iff_exists_isGameVerifier]
  refine ⟨Polynomial.X ^ 2, hyper2TreeGameEval, computableInPolyTime_hyper2TreeGameEval, ?_⟩
  rintro ⟨K, φ⟩
  simp only [mem_mcHyper2TreeCombined_iff]
  by_cases hvalid : K.IsTreeShaped ∧ φ.Closed
  · rcases hvalid with ⟨hK, hCl⟩
    have hchk : (isTreeShapedBool K && formulaClosedBool φ) = true := by
      simp [isTreeShapedBool_eq_true_iff, formulaClosedBool_eq_true_iff, hK, hCl]
    have hused_le : φ.quantPrefix.length * (extractTreeTraces K).length ≤
        (Polynomial.X ^ 2 : Polynomial ℕ).eval (encPair encKripke encFormula (K, φ)).length := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, sq]
      have h1 : φ.quantPrefix.length ≤ (encPair encKripke encFormula (K, φ)).length :=
        (length_quantPrefix_le_encFormula φ).trans
          (length_le_encPair_right encKripke encFormula (K, φ))
      have h2 : (extractTreeTraces K).length ≤ (encPair encKripke encFormula (K, φ)).length :=
        (extractTreeTraces_length_le K).trans
          ((KripkeStructure.numStates_le_encKripke K).trans
            (length_le_encPair_left encKripke encFormula (K, φ)))
      exact Nat.mul_le_mul h1 h2
    have h2le : 2 * (φ.quantPrefix.length * (extractTreeTraces K).length) ≤
        2 * (Polynomial.X ^ 2 : Polynomial ℕ).eval (encPair encKripke encFormula (K, φ)).length :=
      Nat.mul_le_mul_left 2 hused_le
    rw [← Nat.add_sub_cancel' h2le, List.replicate_add,
      alternation_append_iff fun w ↦ by
        simp only [List.sum_replicate, smul_eq_mul, mul_one, hyper2TreeGameEval, hchk, ↓reduceIte]
        rw [hyper2GameStep_take _ _ w _ _ (by simp)]]
    have htr : K.traces = setOfTraces (extractTreeTraces K) := tree_traces_eq_extract hK
    have hgame := hyper2GameEval_alternation_iff (extractTreeTraces K) φ []
      [(globalSetVar, List.replicate (extractTreeTraces K).length true)]
    rw [setEnvOfMask_init, ← htr] at hgame
    have henv : envOfFin ([] : List (ℕ × FinTrace)) = Formula.emptyTraceEnv := by
      funext π t; simp [envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
    rw [henv] at hgame
    simp only [hK, hCl, true_and, Formula.models_iff, hyper2TreeGameEval, hchk, ↓reduceIte]
    exact hgame.symm
  · have hchk : (isTreeShapedBool K && formulaClosedBool φ) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hK : K.IsTreeShaped
      · right
        exact Bool.eq_false_iff.mpr fun h ↦ hvalid ⟨hK, (formulaClosedBool_eq_true_iff φ).mp h⟩
      · left
        exact Bool.eq_false_iff.mpr fun h ↦ hK ((isTreeShapedBool_eq_true_iff K).mp h)
    simp only [hyper2TreeGameEval, hchk, Bool.false_eq_true, ↓reduceIte, alternation_const]
    exact ⟨fun h ↦ absurd ⟨h.1, h.2.1⟩ hvalid, False.elim⟩

end Papers.arxiv_2601_12361
