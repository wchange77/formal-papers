module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Maderbacher, Roderick Bloem,
   "Reactive Synthesis Modulo Theories Using Abstraction Refinement", arXiv:2108.00090,
   https://arxiv.org/abs/2108.00090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.Basic
public import Papers.arxiv_2108_00090.CounterMachine
import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Computability.StateTransition
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undecidability of Minsky Two-Counter Machine Halting

This module completes the unconditional proof of Minsky's theorem (`main.tex:748`) that halting for
two-counter machines is undecidable (`not_computablePred_twoCounter_halts`), under standard Lean
axioms.

Building on the three-counter to two-counter Gödel compilation in `CounterMachine.lean`, we
compile any single-tape Turing machine `TM0.Machine Γ Λ` and input `l : List Γ` into a bounded
three-counter program (`compileTM0ToThree`) by encoding the left and right tape halves in base
`max |Γ| 2`. Instantiating this compilation with the universal single-tape Turing machine
`Turing.TM0.Universal.M₀'` from `CslibFrontier` gives a primitive-recursive many-one reduction
`twoCounterReduction` from the halting problem `ComputablePred.halting_problem 0`.

## Main definitions

* `twoCounterReduction`: primitive-recursive reduction from `Nat.Partrec.Code` to `TwoCounterProg`.

## Main results

* `primrec_twoCounterReduction`: `twoCounterReduction` is primitive recursive.
* `twoCounterReduction_halts_iff`: `(twoCounterReduction c).Halts ↔ (c.eval 0).Dom`.
* `twoCounterReduction_isSafe`, `twoCounterReduction_allTargetsBounded`: safety and target
  boundedness of every compiled program.
* `not_computablePred_twoCounter_halts`: `¬ ComputablePred TwoCounterProg.Halts`.
-/

public section

namespace Papers.arxiv_2108_00090

open StateTransition Relation Turing

/-! ### Single-Tape `TM0` to Three-Counter Machine -/

private noncomputable def symEquiv (Γ : Type) [Fintype Γ] [Inhabited Γ] :
    Γ ≃ Fin (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let zeroFin : Fin (Fintype.card Γ) := ⟨0, Fintype.card_pos⟩
  exact e.trans (Equiv.swap (e default) zeroFin)

private def baseOf (Γ : Type) [Fintype Γ] : ℕ := max (Fintype.card Γ) 2

private noncomputable def stateEquiv (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    (Λ × Γ) ≃ Fin (Fintype.card (Λ × Γ)) := by
  classical
  exact Fintype.equivFin (Λ × Γ)

section TM0ToThree

variable {Γ Λ : Type} [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]

private noncomputable def symCode (a : Γ) : ℕ :=
  (symEquiv Γ a).val

private theorem symCode_default : symCode (default : Γ) = 0 := by
  simp [symCode, symEquiv]

private theorem symCode_lt_card (a : Γ) : symCode a < Fintype.card Γ :=
  (symEquiv Γ a).isLt

omit [Inhabited Γ] in
private theorem two_le_baseOf : 2 ≤ baseOf Γ := le_max_right _ _

private theorem symCode_lt_base (a : Γ) : symCode a < baseOf Γ :=
  lt_of_lt_of_le (symCode_lt_card a) (le_max_left _ _)

private noncomputable def encodeList (l : List Γ) : ℕ :=
  match l with
  | [] => 0
  | a :: rest => symCode a + baseOf Γ * encodeList rest

private theorem encodeList_append_replicate_default (l : List Γ) (n : ℕ) :
    encodeList (l ++ List.replicate n default) = encodeList l := by
  induction l with
  | nil =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.nil_append, List.replicate_succ, encodeList, symCode_default, Nat.zero_add]
      simp only [List.nil_append, encodeList] at ih
      rw [ih]
      exact Nat.mul_zero _
  | cons a rest ih =>
    simp [encodeList, ih]

private noncomputable def encodeListBlank (L : ListBlank Γ) : ℕ :=
  ListBlank.liftOn L encodeList fun a b hab ↦ by
    rcases hab with ⟨n, rfl⟩
    exact (encodeList_append_replicate_default a n).symm

private theorem encodeListBlank_mk (l : List Γ) :
    encodeListBlank (ListBlank.mk l) = encodeList l :=
  rfl

private theorem encodeListBlank_cons (a : Γ) (L : ListBlank Γ) :
    encodeListBlank (L.cons a) = symCode a + baseOf Γ * encodeListBlank L := by
  refine ListBlank.induction_on L fun l ↦ ?_
  rw [ListBlank.cons_mk, encodeListBlank_mk, encodeListBlank_mk]
  rfl

private theorem encodeListBlank_mod (L : ListBlank Γ) :
    encodeListBlank L % baseOf Γ = symCode L.head := by
  have hcons := L.cons_head_tail
  conv_lhs => rw [← hcons, encodeListBlank_cons]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (symCode_lt_base _)]

private theorem encodeListBlank_div (L : ListBlank Γ) :
    encodeListBlank L / baseOf Γ = encodeListBlank L.tail := by
  have hcons := L.cons_head_tail
  conv_lhs => rw [← hcons, encodeListBlank_cons]
  have hpos : 0 < baseOf Γ := lt_of_lt_of_le (by decide) (two_le_baseOf (Γ := Γ))
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (symCode_lt_base _), Nat.zero_add]

private def incChain3 (r : Fin 3) (base n exit : ℕ) : List ThreeCounterInstr :=
  (List.range n).map fun j ↦ .inc r (if j + 1 < n then base + j + 1 else exit)

private theorem incChain3_length (r : Fin 3) (base n exit : ℕ) :
    (incChain3 r base n exit).length = n := by
  simp [incChain3]

private def addConst3 (r : Fin 3) (base d exit : ℕ) : List ThreeCounterInstr :=
  (List.range d).map (fun j ↦ .inc r (base + j + 1)) ++ [.goto exit]

private theorem addConst3_length (r : Fin 3) (base d exit : ℕ) :
    (addConst3 r base d exit).length = d + 1 := by
  simp [addConst3]

private def mulAdd3 (reg : Fin 2) (B d base exit : ℕ) : List ThreeCounterInstr :=
  let r : Fin 3 := reg.castSucc
  let sAdd := base + 1 + B
  let sCopy := sAdd + d + 1
  [.decJz r sAdd (base + 1)] ++
    incChain3 2 (base + 1) B base ++
    addConst3 2 sAdd d sCopy ++
    [.decJz 2 exit (sCopy + 1), .inc r sCopy]

private theorem mulAdd3_length (reg : Fin 2) (B d base exit : ℕ) :
    (mulAdd3 reg B d base exit).length = B + d + 4 := by
  simp only [mulAdd3, List.length_append, List.length_cons, List.length_nil, incChain3_length,
    addConst3_length]
  omega

private def divMod3 (reg : Fin 2) (B base : ℕ) (branch : ℕ → ℕ) : List ThreeCounterInstr :=
  let r : Fin 3 := reg.castSucc
  let sCopyBase := base + B + 1
  (List.range B).map (fun k ↦ .decJz r (sCopyBase + 2 * k) (base + k + 1)) ++
    [.inc 2 base] ++
    (List.range B).flatMap (fun k ↦
      [.decJz 2 (branch k) (sCopyBase + 2 * k + 1), .inc r (sCopyBase + 2 * k)])

private theorem divMod3_length (reg : Fin 2) (B base : ℕ) (branch : ℕ → ℕ) :
    (divMod3 reg B base branch).length = 3 * B + 1 := by
  unfold divMod3
  rw [List.length_append, List.length_append, List.length_map, List.length_range,
    List.length_singleton, length_flatMap_fixed 2 _ _ (fun _ _ ↦ rfl), List.length_range]
  omega

private def pad3 (sz : ℕ) (b : List ThreeCounterInstr) : List ThreeCounterInstr :=
  b ++ List.replicate (sz - b.length) (.goto 0)

private def pushBlockSize (B : ℕ) : ℕ := 2 * B + 4

private def tmBlockSize (B : ℕ) : ℕ := 5 * B + 5

private theorem incChain3_2_reaches₁ (prog : ThreeCounterProg) (base n exit : ℕ)
    (hget : ∀ j < n, prog[base + j]? =
      some (.inc 2 (if j + 1 < n then base + j + 1 else exit))) :
    ∀ k, 1 ≤ k → k ≤ n → ∀ c0 c1 c2,
      Reaches₁ prog.step (base + (n - k), c0, c1, c2) (exit, c0, c1, c2 + k) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    intro c0 c1 c2
    have hlt : n - (k + 1) < n := by omega
    have hstep : prog.step (base + (n - (k + 1)), c0, c1, c2) =
        some (if n - (k + 1) + 1 < n then base + (n - (k + 1)) + 1 else exit, c0, c1, c2 + 1) :=
      ThreeCounterProg.step_inc_of_getElem? (hget _ hlt)
    cases k with
    | zero =>
      have hcond : ¬ (n - 1 + 1 < n) := by omega
      simp only [Nat.zero_add, hcond, ↓reduceIte] at hstep
      exact TransGen.single hstep
    | succ k' =>
      have hcond : n - (k' + 2) + 1 < n := by omega
      have hnext : base + (n - (k' + 2)) + 1 = base + (n - (k' + 1)) := by omega
      simp only [hcond, ↓reduceIte, hnext] at hstep
      have htail := ih (by omega) (by omega) c0 c1 (c2 + 1)
      rw [show c2 + 1 + (k' + 1) = c2 + (k' + 2) by omega] at htail
      exact TransGen.head hstep htail

private theorem addConst3_2_reaches₁ (prog : ThreeCounterProg) (base d exit : ℕ)
    (hinc : ∀ j < d, prog[base + j]? = some (.inc 2 (base + j + 1)))
    (hgo : prog[base + d]? = some (.goto exit)) :
    ∀ k ≤ d, ∀ c0 c1 c2,
      Reaches₁ prog.step (base + (d - k), c0, c1, c2) (exit, c0, c1, c2 + k) := by
  intro k hkd
  induction k with
  | zero =>
    intro c0 c1 c2
    simp only [Nat.sub_zero, Nat.add_zero]
    exact TransGen.single (ThreeCounterProg.step_goto_of_getElem? hgo)
  | succ k ih =>
    intro c0 c1 c2
    have hlt : d - (k + 1) < d := by omega
    have hnext : base + (d - (k + 1)) + 1 = base + (d - k) := by omega
    have hstep : prog.step (base + (d - (k + 1)), c0, c1, c2) =
        some (base + (d - k), c0, c1, c2 + 1) := by
      rw [ThreeCounterProg.step_inc_of_getElem? (hinc _ hlt)]
      dsimp only
      rw [hnext]
    have htail := ih (by omega) c0 c1 (c2 + 1)
    rw [show c2 + 1 + k = c2 + (k + 1) by omega] at htail
    exact TransGen.head hstep htail

private theorem copyLoop3_2_to_0 (prog : ThreeCounterProg) (s exit : ℕ)
    (h0 : prog[s]? = some (.decJz 2 exit (s + 1)))
    (h1 : prog[s + 1]? = some (.inc 0 s)) :
    ∀ c2 c0 c1, Reaches₁ prog.step (s, c0, c1, c2) (exit, c0 + c2, c1, 0) := by
  intro c2
  induction c2 with
  | zero =>
    intro c0 c1
    exact TransGen.single (by rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp)
  | succ c2 ih =>
    intro c0 c1
    have s0 : prog.step (s, c0, c1, c2 + 1) = some (s + 1, c0, c1, c2) := by
      rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp
    have s1 : prog.step (s + 1, c0, c1, c2) = some (s, c0 + 1, c1, c2) :=
      ThreeCounterProg.step_inc_of_getElem? h1
    have htail := ih (c0 + 1) c1
    rw [show c0 + 1 + c2 = c0 + (c2 + 1) by omega] at htail
    exact TransGen.head s0 (TransGen.head s1 htail)

private theorem copyLoop3_2_to_1 (prog : ThreeCounterProg) (s exit : ℕ)
    (h0 : prog[s]? = some (.decJz 2 exit (s + 1)))
    (h1 : prog[s + 1]? = some (.inc 1 s)) :
    ∀ c2 c0 c1, Reaches₁ prog.step (s, c0, c1, c2) (exit, c0, c1 + c2, 0) := by
  intro c2
  induction c2 with
  | zero =>
    intro c0 c1
    exact TransGen.single (by rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp)
  | succ c2 ih =>
    intro c0 c1
    have s0 : prog.step (s, c0, c1, c2 + 1) = some (s + 1, c0, c1, c2) := by
      rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp
    have s1 : prog.step (s + 1, c0, c1, c2) = some (s, c0, c1 + 1, c2) :=
      ThreeCounterProg.step_inc_of_getElem? h1
    have htail := ih c0 (c1 + 1)
    rw [show c1 + 1 + c2 = c1 + (c2 + 1) by omega] at htail
    exact TransGen.head s0 (TransGen.head s1 htail)

private theorem mulAdd3_reaches₁ (prog : ThreeCounterProg) (reg : Fin 2) (B d base exit : ℕ)
    (hB : 1 ≤ B)
    (hslice : ∀ i < B + d + 4, prog[base + i]? = (mulAdd3 reg B d base exit)[i]?) :
    ∀ c0 c1,
      Reaches₁ prog.step (base, c0, c1, 0)
        (match reg with
         | 0 => (exit, d + B * c0, c1, 0)
         | 1 => (exit, c0, d + B * c1, 0)) := by
  set sAdd := base + 1 + B
  set sCopy := sAdd + d + 1
  have h0 : prog[base]? = some (.decJz reg.castSucc sAdd (base + 1)) := by
    simpa [mulAdd3, sAdd] using hslice 0 (by omega)
  have hinc : ∀ j < B, prog[base + 1 + j]? =
      some (.inc 2 (if j + 1 < B then base + 1 + j + 1 else base)) := by
    intro j hj
    have hs := hslice (1 + j) (by omega)
    rw [show base + (1 + j) = base + 1 + j by omega] at hs
    rw [hs]
    unfold mulAdd3
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [incChain3_length]; exact hj)]
    simp [incChain3, hj]
  have haddInc : ∀ j < d, prog[sAdd + j]? = some (.inc 2 (sAdd + j + 1)) := by
    intro j hj
    have hs := hslice (1 + B + j) (by omega)
    rw [show base + (1 + B + j) = sAdd + j by omega] at hs
    rw [hs]
    unfold mulAdd3
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.length_singleton,
      show 1 + B + j - 1 = B + j by omega]
    rw [List.getElem?_append_right (by rw [incChain3_length]; omega),
      incChain3_length, show B + j - B = j by omega,
      List.getElem?_append_left (by rw [addConst3_length]; omega)]
    unfold addConst3
    rw [List.getElem?_append_left
      (by simp only [Fin.isValue, List.length_map, List.length_range]; exact hj)]
    simp [hj, sAdd]
  have haddGo : prog[sAdd + d]? = some (.goto sCopy) := by
    have hs := hslice (1 + B + d) (by omega)
    rw [show base + (1 + B + d) = sAdd + d by omega] at hs
    rw [hs]
    unfold mulAdd3
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.length_singleton,
      show 1 + B + d - 1 = B + d by omega]
    rw [List.getElem?_append_right (by rw [incChain3_length]; omega),
      incChain3_length, show B + d - B = d by omega,
      List.getElem?_append_left (by rw [addConst3_length]; omega)]
    unfold addConst3
    rw [List.getElem?_append_right (by simp)]
    simp [sAdd, sCopy]
  have hc0 : prog[sCopy]? = some (.decJz 2 exit (sCopy + 1)) := by
    have hs := hslice (B + d + 2) (by omega)
    rw [show base + (B + d + 2) = sCopy by omega] at hs
    rw [hs]
    unfold mulAdd3
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.length_singleton,
      show B + d + 2 - 1 = B + d + 1 by omega]
    rw [List.getElem?_append_right (by rw [incChain3_length]; omega),
      incChain3_length, show B + d + 1 - B = d + 1 by omega,
      List.getElem?_append_right (by rw [addConst3_length]), addConst3_length, Nat.sub_self]
    rfl
  have hc1 : prog[sCopy + 1]? = some (.inc reg.castSucc sCopy) := by
    have hs := hslice (B + d + 3) (by omega)
    rw [show base + (B + d + 3) = sCopy + 1 by omega] at hs
    rw [hs]
    unfold mulAdd3
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by simp), List.length_singleton,
      show B + d + 3 - 1 = B + d + 2 by omega]
    rw [List.getElem?_append_right (by rw [incChain3_length]; omega),
      incChain3_length, show B + d + 2 - B = d + 2 by omega,
      List.getElem?_append_right (by rw [addConst3_length]; omega), addConst3_length,
      show d + 2 - (d + 1) = 1 by omega]
    rfl
  fin_cases reg
  · intro c0 c1
    have hmul : ∀ a c2, Reaches₁ prog.step (base, a, c1, c2) (sAdd, 0, c1, c2 + B * a) := by
      intro a
      induction a with
      | zero =>
        intro c2
        exact TransGen.single (by rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp)
      | succ a ih =>
        intro c2
        have hs0 : prog.step (base, a + 1, c1, c2) = some (base + 1, a, c1, c2) := by
          rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp
        have hch := incChain3_2_reaches₁ prog (base + 1) B base hinc B hB (le_refl B) a c1 c2
        simp only [Nat.sub_self, Nat.add_zero] at hch
        have htl := ih (c2 + B)
        rw [show c2 + B + B * a = c2 + B * (a + 1) by ring] at htl
        exact TransGen.head hs0 (TransGen.trans hch htl)
    have h1 := hmul c0 0
    have h2 := addConst3_2_reaches₁ prog sAdd d sCopy haddInc haddGo d (le_refl d) 0 c1 (0 + B * c0)
    simp only [Nat.sub_self, Nat.add_zero, Nat.zero_add] at h1 h2
    have h3 := copyLoop3_2_to_0 prog sCopy exit hc0 hc1 (B * c0 + d) 0 c1
    rw [Nat.zero_add, Nat.add_comm (B * c0) d] at h3
    rw [Nat.add_comm (B * c0) d] at h2
    exact TransGen.trans (TransGen.trans h1 h2) h3
  · intro c0 c1
    have hmul : ∀ a c2, Reaches₁ prog.step (base, c0, a, c2) (sAdd, c0, 0, c2 + B * a) := by
      intro a
      induction a with
      | zero =>
        intro c2
        exact TransGen.single (by rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp)
      | succ a ih =>
        intro c2
        have hs0 : prog.step (base, c0, a + 1, c2) = some (base + 1, c0, a, c2) := by
          rw [ThreeCounterProg.step_decJz_of_getElem? h0]; simp
        have hch := incChain3_2_reaches₁ prog (base + 1) B base hinc B hB (le_refl B) c0 a c2
        simp only [Nat.sub_self, Nat.add_zero] at hch
        have htl := ih (c2 + B)
        rw [show c2 + B + B * a = c2 + B * (a + 1) by ring] at htl
        exact TransGen.head hs0 (TransGen.trans hch htl)
    have h1 := hmul c1 0
    have h2 := addConst3_2_reaches₁ prog sAdd d sCopy haddInc haddGo d (le_refl d) c0 0 (0 + B * c1)
    simp only [Nat.sub_self, Nat.add_zero, Nat.zero_add] at h1 h2
    have h3 := copyLoop3_2_to_1 prog sCopy exit hc0 hc1 (B * c1 + d) c0 0
    rw [Nat.zero_add, Nat.add_comm (B * c1) d] at h3
    rw [Nat.add_comm (B * c1) d] at h2
    exact TransGen.trans (TransGen.trans h1 h2) h3

private theorem divMod3_reaches₁ (prog : ThreeCounterProg) (reg : Fin 2) (B base : ℕ)
    (branch : ℕ → ℕ) (hB : 1 ≤ B)
    (hslice : ∀ i < 3 * B + 1, prog[base + i]? = (divMod3 reg B base branch)[i]?) :
    ∀ c0 c1,
      Reaches₁ prog.step (base, c0, c1, 0)
        (match reg with
         | 0 => (branch (c0 % B), c0 / B, c1, 0)
         | 1 => (branch (c1 % B), c0, c1 / B, 0)) := by
  set sCopyBase := base + B + 1
  have hdec : ∀ k < B, prog[base + k]? =
      some (.decJz reg.castSucc (sCopyBase + 2 * k) (base + k + 1)) := by
    intro k hk
    rw [hslice k (by omega)]
    unfold divMod3
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp only [List.length_map, List.length_range]; exact hk)]
    simp [hk, sCopyBase]
  have hinc : prog[base + B]? = some (.inc 2 base) := by
    rw [hslice B (by omega)]
    unfold divMod3
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  have hcp0 : ∀ k < B, prog[sCopyBase + 2 * k]? =
      some (.decJz 2 (branch k) (sCopyBase + 2 * k + 1)) := by
    intro k hk
    have hs := hslice (B + 1 + 2 * k) (by omega)
    rw [show base + (B + 1 + 2 * k) = sCopyBase + 2 * k by omega] at hs
    rw [hs]
    unfold divMod3
    rw [List.getElem?_append_right (by simp)]
    have hsub : B + 1 + 2 * k - (B + 1) = k * 2 + 0 := by omega
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton, hsub]
    have hfm := getElem?_flatMap_fixed 2 (List.range B)
      (fun k ↦ [ThreeCounterInstr.decJz 2 (branch k) (sCopyBase + 2 * k + 1),
        ThreeCounterInstr.inc reg.castSucc (sCopyBase + 2 * k)])
      (fun _ _ ↦ rfl) (by simpa using hk) (by decide : 0 < 2)
    rw [hfm]; simp [List.getElem_range]
  have hcp1 : ∀ k < B, prog[sCopyBase + 2 * k + 1]? =
      some (.inc reg.castSucc (sCopyBase + 2 * k)) := by
    intro k hk
    have hs := hslice (B + 1 + 2 * k + 1) (by omega)
    rw [show base + (B + 1 + 2 * k + 1) = sCopyBase + 2 * k + 1 by omega] at hs
    rw [hs]
    unfold divMod3
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : B + 1 + 2 * k + 1 - (B + 1) = k * 2 + 1 := by omega
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton, hsub]
    have hfm := getElem?_flatMap_fixed 2 (List.range B)
      (fun k ↦ [ThreeCounterInstr.decJz 2 (branch k) (sCopyBase + 2 * k + 1),
        ThreeCounterInstr.inc reg.castSucc (sCopyBase + 2 * k)])
      (fun _ _ ↦ rfl) (by simpa using hk) (by decide : 1 < 2)
    rw [hfm]; simp [List.getElem_range]
  fin_cases reg
  · intro c0 c1
    have hstep : ∀ rem ≤ B, ∀ a c2,
        (rem ≤ a → Reaches₁ prog.step (base + (B - rem), a, c1, c2) (base, a - rem, c1, c2 + 1)) ∧
        (a < rem → Reaches₁ prog.step (base + (B - rem), a, c1, c2)
          (sCopyBase + 2 * (B - rem + a), 0, c1, c2)) := by
      intro rem hrem
      induction rem with
      | zero =>
        intro a c2
        exact ⟨fun _ ↦ TransGen.single (ThreeCounterProg.step_inc_of_getElem? hinc),
          fun ha ↦ by omega⟩
      | succ rem ih =>
        intro a c2
        have hk : B - (rem + 1) < B := by omega
        have hnext : base + (B - (rem + 1)) + 1 = base + (B - rem) := by omega
        constructor
        · intro ha
          have hs : prog.step (base + (B - (rem + 1)), a, c1, c2) =
              some (base + (B - rem), a - 1, c1, c2) := by
            have ha_ne : a ≠ 0 := by omega
            rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp [ha_ne, hnext]
          have htl := (ih (by omega) (a - 1) c2).1 (by omega)
          rw [show a - 1 - rem = a - (rem + 1) by omega] at htl
          exact TransGen.head hs htl
        · intro ha
          cases a with
          | zero =>
            exact TransGen.single (by
              rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp)
          | succ a' =>
            have hs : prog.step (base + (B - (rem + 1)), a' + 1, c1, c2) =
                some (base + (B - rem), a', c1, c2) := by
              rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp [hnext]
            have htl := (ih (by omega) a' c2).2 (by omega)
            rw [show B - rem + a' = B - (rem + 1) + (a' + 1) by omega] at htl
            exact TransGen.head hs htl
    have hloop : ∀ a c2, Reaches₁ prog.step (base, a, c1, c2)
        (sCopyBase + 2 * (a % B), 0, c1, c2 + a / B) := by
      intro a
      induction a using Nat.strongRecOn with
      | ind a ih =>
        intro c2
        have hs := hstep B (le_refl B) a c2
        simp only [Nat.sub_self, Nat.add_zero, Nat.zero_add] at hs
        by_cases hBa : B ≤ a
        · have h1 := hs.1 hBa
          have h2 := ih (a - B) (by omega) (c2 + 1)
          have hmod : (a - B) % B = a % B := by
            rw [← Nat.add_mod_left B (a - B), Nat.add_sub_of_le hBa]
          have hdiv : c2 + 1 + (a - B) / B = c2 + a / B := by
            have := Nat.div_eq_sub_div (by omega : 0 < B) hBa; omega
          rw [hmod, hdiv] at h2
          exact TransGen.trans h1 h2
        · have hlt : a < B := by omega
          have hr := hs.2 hlt
          rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_zero]
          exact hr
    have h1 := hloop c0 0
    simp only [Nat.zero_add] at h1
    have hmod_lt : c0 % B < B := Nat.mod_lt c0 (by omega)
    have h2 := copyLoop3_2_to_0 prog (sCopyBase + 2 * (c0 % B)) (branch (c0 % B))
      (hcp0 _ hmod_lt) (hcp1 _ hmod_lt) (c0 / B) 0 c1
    have htr : Reaches₁ prog.step (base, c0, c1, 0) (branch (c0 % B), 0 + c0 / B, c1, 0) :=
      TransGen.trans h1 h2
    rw [Nat.zero_add] at htr
    exact htr
  · intro c0 c1
    have hstep : ∀ rem ≤ B, ∀ a c2,
        (rem ≤ a → Reaches₁ prog.step (base + (B - rem), c0, a, c2) (base, c0, a - rem, c2 + 1)) ∧
        (a < rem → Reaches₁ prog.step (base + (B - rem), c0, a, c2)
          (sCopyBase + 2 * (B - rem + a), c0, 0, c2)) := by
      intro rem hrem
      induction rem with
      | zero =>
        intro a c2
        exact ⟨fun _ ↦ TransGen.single (ThreeCounterProg.step_inc_of_getElem? hinc),
          fun ha ↦ by omega⟩
      | succ rem ih =>
        intro a c2
        have hk : B - (rem + 1) < B := by omega
        have hnext : base + (B - (rem + 1)) + 1 = base + (B - rem) := by omega
        constructor
        · intro ha
          have hs : prog.step (base + (B - (rem + 1)), c0, a, c2) =
              some (base + (B - rem), c0, a - 1, c2) := by
            have ha_ne : a ≠ 0 := by omega
            rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp [ha_ne, hnext]
          have htl := (ih (by omega) (a - 1) c2).1 (by omega)
          rw [show a - 1 - rem = a - (rem + 1) by omega] at htl
          exact TransGen.head hs htl
        · intro ha
          cases a with
          | zero =>
            exact TransGen.single (by
              rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp)
          | succ a' =>
            have hs : prog.step (base + (B - (rem + 1)), c0, a' + 1, c2) =
                some (base + (B - rem), c0, a', c2) := by
              rw [ThreeCounterProg.step_decJz_of_getElem? (hdec _ hk)]; simp [hnext]
            have htl := (ih (by omega) a' c2).2 (by omega)
            rw [show B - rem + a' = B - (rem + 1) + (a' + 1) by omega] at htl
            exact TransGen.head hs htl
    have hloop : ∀ a c2, Reaches₁ prog.step (base, c0, a, c2)
        (sCopyBase + 2 * (a % B), c0, 0, c2 + a / B) := by
      intro a
      induction a using Nat.strongRecOn with
      | ind a ih =>
        intro c2
        have hs := hstep B (le_refl B) a c2
        simp only [Nat.sub_self, Nat.add_zero, Nat.zero_add] at hs
        by_cases hBa : B ≤ a
        · have h1 := hs.1 hBa
          have h2 := ih (a - B) (by omega) (c2 + 1)
          have hmod : (a - B) % B = a % B := by
            rw [← Nat.add_mod_left B (a - B), Nat.add_sub_of_le hBa]
          have hdiv : c2 + 1 + (a - B) / B = c2 + a / B := by
            have := Nat.div_eq_sub_div (by omega : 0 < B) hBa; omega
          rw [hmod, hdiv] at h2
          exact TransGen.trans h1 h2
        · have hlt : a < B := by omega
          have hr := hs.2 hlt
          rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_zero]
          exact hr
    have h1 := hloop c1 0
    simp only [Nat.zero_add] at h1
    have hmod_lt : c1 % B < B := Nat.mod_lt c1 (by omega)
    have h2 := copyLoop3_2_to_1 prog (sCopyBase + 2 * (c1 % B)) (branch (c1 % B))
      (hcp0 _ hmod_lt) (hcp1 _ hmod_lt) (c1 / B) c0 0
    have htr : Reaches₁ prog.step (base, c0, c1, 0) (branch (c1 % B), c0, 0 + c1 / B, 0) :=
      TransGen.trans h1 h2
    rw [Nat.zero_add] at htr
    exact htr

private def shiftThreeInstr (off : ℕ) : ThreeCounterInstr → ThreeCounterInstr
  | .inc r n => .inc r (off + n)
  | .decJz r z nz => .decJz r (off + z) (off + nz)
  | .goto n => .goto (off + n)

private noncomputable def tmBodyAddr (M : TM0.Machine Γ Λ) (q : Λ) (a : Γ) : ℕ :=
  let N := Fintype.card (Λ × Γ)
  let B := baseOf Γ
  if (M q a).isNone then N * tmBlockSize B
  else (stateEquiv Γ Λ (q, a)).val * tmBlockSize B

private noncomputable def tmBodyBlock (M : TM0.Machine Γ Λ) (idx : Fin (Fintype.card (Λ × Γ))) :
    List ThreeCounterInstr :=
  let B := baseOf Γ
  let base := idx.val * tmBlockSize B
  let qa := (stateEquiv Γ Λ).symm idx
  pad3 (tmBlockSize B) <| match M qa.1 qa.2 with
  | none => [ThreeCounterInstr.goto (Fintype.card (Λ × Γ) * tmBlockSize B)]
  | some (q', .write b) => [ThreeCounterInstr.goto (tmBodyAddr M q' b)]
  | some (q', .move .left) =>
    let mid := base + pushBlockSize B
    pad3 (pushBlockSize B) (mulAdd3 1 B (symCode qa.2) base mid) ++
      divMod3 0 B mid (fun r ↦
        if hr : r < Fintype.card Γ then tmBodyAddr M q' ((symEquiv Γ).symm ⟨r, hr⟩)
        else Fintype.card (Λ × Γ) * tmBlockSize B)
  | some (q', .move .right) =>
    let mid := base + pushBlockSize B
    pad3 (pushBlockSize B) (mulAdd3 0 B (symCode qa.2) base mid) ++
      divMod3 1 B mid (fun r ↦
        if hr : r < Fintype.card Γ then tmBodyAddr M q' ((symEquiv Γ).symm ⟨r, hr⟩)
        else Fintype.card (Λ × Γ) * tmBlockSize B)

private theorem tmBodyBlock_length (M : TM0.Machine Γ Λ) (idx : Fin (Fintype.card (Λ × Γ))) :
    (tmBodyBlock M idx).length = tmBlockSize (baseOf Γ) := by
  unfold tmBodyBlock pad3
  rw [List.length_append, List.length_replicate]
  set qa := (stateEquiv Γ Λ).symm idx
  have hcode : symCode qa.2 < baseOf Γ := symCode_lt_base qa.2
  cases hM : M qa.1 qa.2 with
  | none => simp only [List.length_singleton, tmBlockSize]; omega
  | some p =>
    rcases p with ⟨q', stmt⟩
    cases stmt with
    | write b => simp only [List.length_singleton, tmBlockSize]; omega
    | move d =>
      cases d <;> (
        simp only [List.length_append, List.length_replicate, mulAdd3_length, divMod3_length]
        unfold pushBlockSize tmBlockSize
        omega)

private noncomputable def tmBody (M : TM0.Machine Γ Λ) : ThreeCounterProg :=
  (List.finRange (Fintype.card (Λ × Γ))).flatMap (tmBodyBlock M)

private theorem tmBody_length (M : TM0.Machine Γ Λ) :
    (tmBody M).length = Fintype.card (Λ × Γ) * tmBlockSize (baseOf Γ) := by
  unfold tmBody
  rw [length_flatMap_fixed (tmBlockSize (baseOf Γ)) _ _ (fun x _ ↦ tmBodyBlock_length M x)]
  simp

private noncomputable def compileTM0ToThree (M : TM0.Machine Γ Λ) (l : List Γ) :
    ThreeCounterProg :=
  let B := baseOf Γ
  let revTail := l.tail.reverse
  let L := pushBlockSize B
  let off := revTail.length * L + 1
  let head0 : Γ := l.headI
  let loader := (List.range revTail.length).flatMap fun idx ↦
    let a : Γ := revTail.getD idx default
    pad3 L (mulAdd3 1 B (symCode a) (idx * L) ((idx + 1) * L))
  loader ++ [ThreeCounterInstr.goto (off + tmBodyAddr M default head0)] ++
    (tmBody M).map (shiftThreeInstr off)

private theorem compileTM0ToThree_length (M : TM0.Machine Γ Λ) (l : List Γ) :
    (compileTM0ToThree M l).length =
      (l.tail.reverse.length * pushBlockSize (baseOf Γ) + 1) +
        Fintype.card (Λ × Γ) * tmBlockSize (baseOf Γ) := by
  unfold compileTM0ToThree
  rw [List.length_append, List.length_append, length_flatMap_fixed (pushBlockSize (baseOf Γ))]
  · simp [tmBody_length]
  · intro idx _
    unfold pad3
    rw [List.length_append, List.length_replicate, mulAdd3_length]
    have hlt := symCode_lt_base (l.tail.reverse.getD idx default)
    unfold pushBlockSize
    omega

private theorem compileTM0ToThree_loader_reaches (M : TM0.Machine Γ Λ) (l : List Γ) :
    let B := baseOf Γ
    let off := l.tail.reverse.length * pushBlockSize B + 1
    Reaches (compileTM0ToThree M l).step (0, 0, 0, 0)
      (off + tmBodyAddr M default l.headI, 0, encodeList l.tail, 0) := by
  set B := baseOf Γ
  set revTail := l.tail.reverse
  set L := pushBlockSize B
  set off := revTail.length * L + 1
  have hB : 1 ≤ B := le_trans (by decide) (two_le_baseOf (Γ := Γ))
  have hloader_len : ((List.range revTail.length).flatMap fun idx ↦
      pad3 L (mulAdd3 1 B (symCode (revTail.getD idx default)) (idx * L) ((idx + 1) * L))).length =
      revTail.length * L := by
    rw [length_flatMap_fixed L]
    · simp
    · intro idx _
      unfold pad3
      rw [List.length_append, List.length_replicate, mulAdd3_length]
      have hlt := symCode_lt_base (revTail.getD idx default)
      unfold L pushBlockSize
      omega
  have hstep_idx : ∀ idx < revTail.length, ∀ c1,
      Reaches₁ (compileTM0ToThree M l).step (idx * L, 0, c1, 0)
        ((idx + 1) * L, 0, symCode (revTail.getD idx default) + B * c1, 0) := by
    intro idx hidx c1
    refine mulAdd3_reaches₁ (compileTM0ToThree M l) 1 B
      (symCode (revTail.getD idx default)) (idx * L) ((idx + 1) * L) hB ?_ 0 c1
    intro i hi
    have hltL : i < L := by
      have := symCode_lt_base (revTail.getD idx default)
      unfold L pushBlockSize; omega
    unfold compileTM0ToThree
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by
      rw [hloader_len]
      have : idx * L + i < (idx + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hidx)))]
    have hfm := getElem?_flatMap_fixed L (List.range revTail.length)
      (fun k ↦ pad3 L (mulAdd3 1 B (symCode (revTail.getD k default)) (k * L) ((k + 1) * L)))
      (fun k _ ↦ by
        unfold pad3; rw [List.length_append, List.length_replicate, mulAdd3_length]
        have := symCode_lt_base (revTail.getD k default)
        unfold L pushBlockSize; omega)
      (by simpa using hidx) hltL
    rw [hfm]
    simp only [List.getElem_range]
    unfold pad3
    rw [List.getElem?_append_left (by rw [mulAdd3_length]; exact hi)]
  have hfold : ∀ k ≤ revTail.length,
      Reaches (compileTM0ToThree M l).step (0, 0, 0, 0)
        (k * L, 0, encodeList (revTail.take k).reverse, 0) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_mul, List.take_zero, List.reverse_nil, encodeList]
      exact ReflTransGen.refl
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (hstep_idx k (by omega) (encodeList (revTail.take k).reverse)).to_reflTransGen
      have htake : (revTail.take (k + 1)).reverse =
          revTail.getD k default :: (revTail.take k).reverse := by
        rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append,
          List.reverse_singleton, List.singleton_append]
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k < revTail.length)]
      rw [htake, encodeList]
      exact h1.trans h2
  have hfin := hfold revTail.length (le_refl _)
  have hrev_eq : (revTail.take revTail.length).reverse = l.tail := by
    rw [List.take_length]
    simp [revTail]
  rw [hrev_eq] at hfin
  have hgo : (compileTM0ToThree M l)[revTail.length * L]? =
      some (ThreeCounterInstr.goto (off + tmBodyAddr M default l.headI)) := by
    unfold compileTM0ToThree
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by rw [hloader_len]), hloader_len, Nat.sub_self]
    rfl
  exact hfin.tail (ThreeCounterProg.step_goto_of_getElem? hgo)

private theorem compileTM0ToThree_respects (M : TM0.Machine Γ Λ) (l : List Γ) :
    let off := l.tail.reverse.length * pushBlockSize (baseOf Γ) + 1
    Respects (TM0.step M) (compileTM0ToThree M l).step
      (fun (cfg : TM0.Cfg Γ Λ) (s : ThreeCounterCfg) ↦
        s = (off + tmBodyAddr M cfg.q cfg.Tape.head,
          encodeListBlank cfg.Tape.left, encodeListBlank cfg.Tape.right, 0)) := by
  set B := baseOf Γ
  set revTail := l.tail.reverse
  set L := pushBlockSize B
  set off := revTail.length * L + 1
  have hB : 1 ≤ B := le_trans (by decide) (two_le_baseOf (Γ := Γ))
  have hpref_len : (((List.range revTail.length).flatMap fun idx ↦
      pad3 L (mulAdd3 1 B (symCode (revTail.getD idx default)) (idx * L) ((idx + 1) * L))) ++
      [ThreeCounterInstr.goto (off + tmBodyAddr M default l.headI)]).length = off := by
    rw [List.length_append, length_flatMap_fixed L]
    · simp [off]
    · intro idx _
      unfold pad3
      rw [List.length_append, List.length_replicate, mulAdd3_length]
      have := symCode_lt_base (revTail.getD idx default)
      unfold L pushBlockSize; omega
  have hbody_get : ∀ (idx : Fin (Fintype.card (Λ × Γ))) (j : ℕ), j < tmBlockSize B →
      (compileTM0ToThree M l)[off + (idx.val * tmBlockSize B + j)]? =
        ((tmBodyBlock M idx)[j]?).map (shiftThreeInstr off) := by
    intro idx j hj
    unfold compileTM0ToThree
    rw [List.getElem?_append_right (by rw [hpref_len]; omega)]
    rw [hpref_len, Nat.add_sub_cancel_left, List.getElem?_map]
    unfold tmBody
    have hfm := getElem?_flatMap_fixed (tmBlockSize B)
      (List.finRange (Fintype.card (Λ × Γ))) (tmBodyBlock M)
      (fun x _ ↦ tmBodyBlock_length M x) (by simpa [List.length_finRange] using idx.isLt) hj
    rw [hfm]
    simp only [List.getElem_finRange]
    rfl
  dsimp only
  intro ⟨q, T⟩ s hs
  subst hs
  cases hM : M q T.head with
  | none =>
    simp only [TM0.step, hM]
    have haddr : tmBodyAddr M q T.head = Fintype.card (Λ × Γ) * tmBlockSize B := by
      simp [tmBodyAddr, hM, B]
    rw [haddr]
    have hge : (compileTM0ToThree M l).length ≤ off + Fintype.card (Λ × Γ) * tmBlockSize B := by
      rw [compileTM0ToThree_length]
    exact ThreeCounterProg.step_eq_none_of_getElem? (List.getElem?_eq_none hge)
  | some p =>
    rcases p with ⟨q', stmt⟩
    simp only [TM0.step, hM]
    set idx := stateEquiv Γ Λ (q, T.head)
    have haddr : tmBodyAddr M q T.head = idx.val * tmBlockSize B := by
      simp [tmBodyAddr, hM, idx, B]
    have hqa : (stateEquiv Γ Λ).symm idx = (q, T.head) := (stateEquiv Γ Λ).symm_apply_apply _
    rw [haddr]
    have hshift_mul : ∀ (reg : Fin 2) (d base exit : ℕ),
        (mulAdd3 reg B d base exit).map (shiftThreeInstr off) =
          mulAdd3 reg B d (off + base) (off + exit) := by
      intro reg d base exit
      unfold mulAdd3 incChain3 addConst3
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, shiftThreeInstr]
      congr 1
      · congr 1
        · congr 1
          · simp [Nat.add_assoc]
          · apply List.map_congr_left
            intro j _
            simp only [Function.comp_apply, shiftThreeInstr]
            split_ifs <;> simp [Nat.add_assoc]
        · congr 1
          · apply List.map_congr_left
            intro j _
            simp [Function.comp_apply, shiftThreeInstr, Nat.add_assoc]
          · simp [Nat.add_assoc]
      · simp [Nat.add_assoc]
    have hshift_div : ∀ (reg : Fin 2) (base : ℕ) (br : ℕ → ℕ),
        (divMod3 reg B base br).map (shiftThreeInstr off) =
          divMod3 reg B (off + base) (fun k ↦ off + br k) := by
      intro reg base br
      unfold divMod3
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_flatMap,
        shiftThreeInstr]
      congr 1
      · congr 1
        · apply List.map_congr_left
          intro k _
          simp [Function.comp_apply, shiftThreeInstr, Nat.add_assoc]
      · apply List.flatMap_congr
        intro k _
        simp [Nat.add_assoc]
    cases stmt with
    | write b =>
      refine ⟨_, rfl, TransGen.single ?_⟩
      have h0 : (compileTM0ToThree M l)[off + idx.val * tmBlockSize B]? =
          some (ThreeCounterInstr.goto (off + tmBodyAddr M q' b)) := by
        have hg := hbody_get idx 0 (by unfold tmBlockSize; omega)
        simp only [Nat.add_zero] at hg
        rw [hg]
        unfold tmBodyBlock pad3
        simp [hqa, hM, shiftThreeInstr]
      have hwrite : T.write b = Tape.mk b T.left T.right := by cases T; rfl
      dsimp only
      rw [hwrite]
      exact ThreeCounterProg.step_goto_of_getElem? h0
    | move dir =>
      set base := idx.val * tmBlockSize B
      set mid := base + pushBlockSize B
      cases dir with
      | left =>
        refine ⟨_, rfl, ?_⟩
        have hmul_slice : ∀ i < B + symCode T.head + 4,
            (compileTM0ToThree M l)[off + base + i]? =
              (mulAdd3 1 B (symCode T.head) (off + base) (off + mid))[i]? := by
          intro i hi
          have hlt_p : i < pushBlockSize B := by
            have := symCode_lt_base T.head
            unfold pushBlockSize; omega
          have hlt_b : i < tmBlockSize B := by unfold pushBlockSize tmBlockSize at *; omega
          rw [show off + base + i = off + (base + i) by omega, hbody_get idx i hlt_b]
          rw [← hshift_mul, List.getElem?_map]
          congr 1
          unfold tmBodyBlock pad3
          simp only [hqa, hM]
          rw [List.getElem?_append_left (by
            simp only [List.length_append, List.length_replicate, mulAdd3_length, divMod3_length]
            unfold pushBlockSize tmBlockSize at *; omega)]
          rw [List.getElem?_append_left (by
            rw [List.length_append, List.length_replicate, mulAdd3_length]
            unfold pushBlockSize at *; omega)]
          rw [List.getElem?_append_left (by rw [mulAdd3_length]; exact hi)]
        have hdiv_slice : ∀ i < 3 * B + 1,
            (compileTM0ToThree M l)[off + mid + i]? =
              (divMod3 0 B (off + mid) (fun r ↦
                off + if hr : r < Fintype.card Γ
                  then tmBodyAddr M q' ((symEquiv Γ).symm ⟨r, hr⟩)
                  else Fintype.card (Λ × Γ) * tmBlockSize B))[i]? := by
          intro i hi
          have hlt_b : pushBlockSize B + i < tmBlockSize B := by
            unfold pushBlockSize tmBlockSize; omega
          rw [show off + mid + i = off + (base + (pushBlockSize B + i)) by omega,
            hbody_get idx (pushBlockSize B + i) hlt_b]
          rw [← hshift_div, List.getElem?_map]
          congr 1
          unfold tmBodyBlock pad3
          simp only [hqa, hM]
          have hpad_len : (mulAdd3 1 B (symCode T.head) base mid ++
              List.replicate (pushBlockSize B - (mulAdd3 1 B (symCode T.head) base mid).length)
                (ThreeCounterInstr.goto 0)).length = pushBlockSize B := by
            rw [List.length_append, List.length_replicate, mulAdd3_length]
            have := symCode_lt_base T.head; unfold pushBlockSize; omega
          rw [List.getElem?_append_left (by
            rw [List.length_append, hpad_len, divMod3_length]; omega)]
          rw [List.getElem?_append_right (by rw [hpad_len]; omega)]
          rw [hpad_len, Nat.add_sub_cancel_left]
        have h1 := mulAdd3_reaches₁ (compileTM0ToThree M l) 1 B (symCode T.head)
          (off + base) (off + mid) hB hmul_slice
          (encodeListBlank T.left) (encodeListBlank T.right)
        have h2 := divMod3_reaches₁ (compileTM0ToThree M l) 0 B (off + mid) _ hB hdiv_slice
          (encodeListBlank T.left) (symCode T.head + B * encodeListBlank T.right)
        have hreach : Reaches₁ (compileTM0ToThree M l).step
            (off + base, encodeListBlank T.left, encodeListBlank T.right, 0)
            (off + (if hr : encodeListBlank T.left % B < Fintype.card Γ
                then tmBodyAddr M q' ((symEquiv Γ).symm ⟨encodeListBlank T.left % B, hr⟩)
                else Fintype.card (Λ × Γ) * tmBlockSize B),
              encodeListBlank T.left / B, symCode T.head + B * encodeListBlank T.right, 0) :=
          TransGen.trans h1 h2
        have hmod : encodeListBlank T.left % B = symCode T.left.head := encodeListBlank_mod T.left
        have hdiv : encodeListBlank T.left / B = encodeListBlank T.left.tail :=
          encodeListBlank_div T.left
        have hcons : symCode T.head + B * encodeListBlank T.right =
            encodeListBlank (T.right.cons T.head) := (encodeListBlank_cons T.head T.right).symm
        have hsym : (symEquiv Γ).symm ⟨symCode T.left.head, symCode_lt_card T.left.head⟩ =
            T.left.head := (symEquiv Γ).symm_apply_apply T.left.head
        simp only [hmod, hdiv, hcons, symCode_lt_card, ↓reduceDIte, hsym] at hreach
        have hmove : T.move Dir.left = Tape.mk T.left.head T.left.tail (T.right.cons T.head) := by
          cases T; rfl
        dsimp only
        rw [hmove]
        exact hreach
      | right =>
        refine ⟨_, rfl, ?_⟩
        have hmul_slice : ∀ i < B + symCode T.head + 4,
            (compileTM0ToThree M l)[off + base + i]? =
              (mulAdd3 0 B (symCode T.head) (off + base) (off + mid))[i]? := by
          intro i hi
          have hlt_p : i < pushBlockSize B := by
            have := symCode_lt_base T.head
            unfold pushBlockSize; omega
          have hlt_b : i < tmBlockSize B := by unfold pushBlockSize tmBlockSize at *; omega
          rw [show off + base + i = off + (base + i) by omega, hbody_get idx i hlt_b]
          rw [← hshift_mul, List.getElem?_map]
          congr 1
          unfold tmBodyBlock pad3
          simp only [hqa, hM]
          rw [List.getElem?_append_left (by
            simp only [List.length_append, List.length_replicate, mulAdd3_length, divMod3_length]
            unfold pushBlockSize tmBlockSize at *; omega)]
          rw [List.getElem?_append_left (by
            rw [List.length_append, List.length_replicate, mulAdd3_length]
            unfold pushBlockSize at *; omega)]
          rw [List.getElem?_append_left (by rw [mulAdd3_length]; exact hi)]
        have hdiv_slice : ∀ i < 3 * B + 1,
            (compileTM0ToThree M l)[off + mid + i]? =
              (divMod3 1 B (off + mid) (fun r ↦
                off + if hr : r < Fintype.card Γ
                  then tmBodyAddr M q' ((symEquiv Γ).symm ⟨r, hr⟩)
                  else Fintype.card (Λ × Γ) * tmBlockSize B))[i]? := by
          intro i hi
          have hlt_b : pushBlockSize B + i < tmBlockSize B := by
            unfold pushBlockSize tmBlockSize; omega
          rw [show off + mid + i = off + (base + (pushBlockSize B + i)) by omega,
            hbody_get idx (pushBlockSize B + i) hlt_b]
          rw [← hshift_div, List.getElem?_map]
          congr 1
          unfold tmBodyBlock pad3
          simp only [hqa, hM]
          have hpad_len : (mulAdd3 0 B (symCode T.head) base mid ++
              List.replicate (pushBlockSize B - (mulAdd3 0 B (symCode T.head) base mid).length)
                (ThreeCounterInstr.goto 0)).length = pushBlockSize B := by
            rw [List.length_append, List.length_replicate, mulAdd3_length]
            have := symCode_lt_base T.head; unfold pushBlockSize; omega
          rw [List.getElem?_append_left (by
            rw [List.length_append, hpad_len, divMod3_length]; omega)]
          rw [List.getElem?_append_right (by rw [hpad_len]; omega)]
          rw [hpad_len, Nat.add_sub_cancel_left]
        have h1 := mulAdd3_reaches₁ (compileTM0ToThree M l) 0 B (symCode T.head)
          (off + base) (off + mid) hB hmul_slice
          (encodeListBlank T.left) (encodeListBlank T.right)
        have h2 := divMod3_reaches₁ (compileTM0ToThree M l) 1 B (off + mid) _ hB hdiv_slice
          (symCode T.head + B * encodeListBlank T.left) (encodeListBlank T.right)
        have hreach : Reaches₁ (compileTM0ToThree M l).step
            (off + base, encodeListBlank T.left, encodeListBlank T.right, 0)
            (off + (if hr : encodeListBlank T.right % B < Fintype.card Γ
                then tmBodyAddr M q' ((symEquiv Γ).symm ⟨encodeListBlank T.right % B, hr⟩)
                else Fintype.card (Λ × Γ) * tmBlockSize B),
              symCode T.head + B * encodeListBlank T.left, encodeListBlank T.right / B, 0) :=
          TransGen.trans h1 h2
        have hmod : encodeListBlank T.right % B = symCode T.right.head :=
          encodeListBlank_mod T.right
        have hdiv : encodeListBlank T.right / B = encodeListBlank T.right.tail :=
          encodeListBlank_div T.right
        have hcons : symCode T.head + B * encodeListBlank T.left =
            encodeListBlank (T.left.cons T.head) := (encodeListBlank_cons T.head T.left).symm
        have hsym : (symEquiv Γ).symm ⟨symCode T.right.head, symCode_lt_card T.right.head⟩ =
            T.right.head := (symEquiv Γ).symm_apply_apply T.right.head
        simp only [hmod, hdiv, hcons, symCode_lt_card, ↓reduceDIte, hsym] at hreach
        have hmove : T.move Dir.right = Tape.mk T.right.head (T.left.cons T.head) T.right.tail := by
          cases T; rfl
        dsimp only
        rw [hmove]
        exact hreach

private theorem compileTM0ToThree_eval_dom_iff (M : TM0.Machine Γ Λ) (l : List Γ) :
    (StateTransition.eval (compileTM0ToThree M l).step (0, 0, 0, 0)).Dom ↔
      (TM0.eval M l).Dom := by
  have hload := compileTM0ToThree_loader_reaches M l
  rw [reaches_eval hload]
  have hinit_q : (TM0.init (Λ := Λ) l).q = default := rfl
  have hinit_head : (TM0.init (Λ := Λ) l).Tape.head = l.headI := by
    simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.head_mk]
  have hinit_left : encodeListBlank (TM0.init (Λ := Λ) l).Tape.left = 0 := by
    simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', encodeListBlank_mk, encodeList]
  have hinit_right : encodeListBlank (TM0.init (Λ := Λ) l).Tape.right = encodeList l.tail := by
    simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.tail_mk, encodeListBlank_mk]
  have htr : (l.tail.reverse.length * pushBlockSize (baseOf Γ) + 1 +
      tmBodyAddr M default l.headI, 0, encodeList l.tail, 0) =
      (l.tail.reverse.length * pushBlockSize (baseOf Γ) + 1 +
        tmBodyAddr M (TM0.init (Λ := Λ) l).q (TM0.init (Λ := Λ) l).Tape.head,
        encodeListBlank (TM0.init (Λ := Λ) l).Tape.left,
        encodeListBlank (TM0.init (Λ := Λ) l).Tape.right, 0) := by
    rw [hinit_q, hinit_head, hinit_left, hinit_right]
  have hdom := tr_eval_dom (compileTM0ToThree_respects M l) htr
  rw [hdom]
  simp [TM0.eval]

private theorem compileTM0ToThree_allTargetsBounded (M : TM0.Machine Γ Λ) (l : List Γ) :
    (compileTM0ToThree M l).AllTargetsBounded := by
  rw [ThreeCounterProg.allTargetsBounded_iff]
  set B := baseOf Γ
  set revTail := l.tail.reverse
  set L := pushBlockSize B
  set off := revTail.length * L + 1
  set totalLen := off + Fintype.card (Λ × Γ) * tmBlockSize B
  have hlen : (compileTM0ToThree M l).length = totalLen := compileTM0ToThree_length M l
  have haddr_le : ∀ q a, tmBodyAddr M q a ≤ Fintype.card (Λ × Γ) * tmBlockSize B := by
    intro q a
    unfold tmBodyAddr
    split_ifs
    · exact le_refl _
    · exact Nat.mul_le_mul_right _ (Nat.le_of_lt (stateEquiv Γ Λ (q, a)).isLt)
  have hmul_bnd : ∀ (reg : Fin 2) (d base exit cap : ℕ),
      d < B → base + pushBlockSize B ≤ cap → exit ≤ cap →
      ∀ instr ∈ mulAdd3 reg B d base exit,
        match instr with
        | .inc _ next => next ≤ cap
        | .decJz _ z nz => z ≤ cap ∧ nz ≤ cap
        | .goto next => next ≤ cap := by
    intro reg d base exit cap hd hbase hexit instr hin
    unfold mulAdd3 incChain3 addConst3 at hin
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hin
    unfold pushBlockSize at hbase
    rcases hin with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · exact ⟨by omega, by omega⟩
    · split_ifs <;> omega
    · omega
    · omega
    · exact ⟨hexit, by omega⟩
    · omega
  have hdiv_bnd : ∀ (reg : Fin 2) (base : ℕ) (br : ℕ → ℕ) (cap : ℕ),
      base + (3 * B + 1) ≤ cap → (∀ k < B, br k ≤ cap) →
      ∀ instr ∈ divMod3 reg B base br,
        match instr with
        | .inc _ next => next ≤ cap
        | .decJz _ z nz => z ≤ cap ∧ nz ≤ cap
        | .goto next => next ≤ cap := by
    intro reg base br cap hbase hbr instr hin
    unfold divMod3 at hin
    simp only [List.append_assoc, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap] at hin
    rcases hin with ⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl | rfl⟩
    · exact ⟨by omega, by omega⟩
    · omega
    · exact ⟨hbr k hk, by omega⟩
    · omega
  intro instr hinstr
  rw [hlen]
  unfold compileTM0ToThree at hinstr
  simp only [List.append_assoc, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hinstr
  rcases hinstr with ⟨idx, hidx, hin⟩ | rfl | ⟨raw, hraw, rfl⟩
  · unfold pad3 at hin
    rcases List.mem_append.mp hin with hmul | hpad
    · exact hmul_bnd 1 _ (idx * L) ((idx + 1) * L) totalLen (symCode_lt_base _)
        (by
          have : idx * L + L = (idx + 1) * L := by ring
          have h1 : (idx + 1) * L ≤ revTail.length * L :=
            Nat.mul_le_mul_right L (Nat.succ_le_of_lt hidx)
          omega)
        (by
          have h1 : (idx + 1) * L ≤ revTail.length * L :=
            Nat.mul_le_mul_right L (Nat.succ_le_of_lt hidx)
          omega)
        instr hmul
    · rcases List.mem_replicate.mp hpad with ⟨_, rfl⟩
      exact Nat.zero_le _
  · have h := haddr_le default l.headI
    change off + tmBodyAddr M default l.headI ≤ totalLen
    omega
  · unfold tmBody at hraw
    rcases List.mem_flatMap.mp hraw with ⟨idx, _, hblk⟩
    have hraw_le : match raw with
        | .inc _ next => next ≤ Fintype.card (Λ × Γ) * tmBlockSize B
        | .decJz _ z nz =>
          z ≤ Fintype.card (Λ × Γ) * tmBlockSize B ∧ nz ≤ Fintype.card (Λ × Γ) * tmBlockSize B
        | .goto next => next ≤ Fintype.card (Λ × Γ) * tmBlockSize B := by
      set cap := Fintype.card (Λ × Γ) * tmBlockSize B
      have hidx_end : idx.val * tmBlockSize B + tmBlockSize B ≤ cap := by
        have h1 : (idx.val + 1) * tmBlockSize B ≤ cap :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt idx.isLt)
        linarith
      unfold tmBodyBlock pad3 at hblk
      rcases List.mem_append.mp hblk with hcore | hpad
      · cases hM : M ((stateEquiv Γ Λ).symm idx).1 ((stateEquiv Γ Λ).symm idx).2 with
        | none =>
          rw [hM] at hcore; simp only [List.mem_singleton] at hcore; subst hcore; exact le_refl _
        | some p =>
          rcases p with ⟨q', stmt⟩
          rw [hM] at hcore
          cases stmt with
          | write b =>
            simp only [List.mem_singleton] at hcore; subst hcore; exact haddr_le q' b
          | move d =>
            cases d <;> (
              rcases List.mem_append.mp hcore with h1 | h2
              · rcases List.mem_append.mp h1 with hmul | hpad1
                · have hres := hmul_bnd _ _ _ _ cap (symCode_lt_base _)
                    (by
                      change idx.val * tmBlockSize B + pushBlockSize B ≤ cap
                      unfold tmBlockSize at hidx_end
                      unfold pushBlockSize tmBlockSize; omega)
                    (by
                      change idx.val * tmBlockSize B + pushBlockSize B ≤ cap
                      unfold tmBlockSize at hidx_end
                      unfold pushBlockSize tmBlockSize; omega) raw hmul
                  cases raw <;> exact hres
                · rcases List.mem_replicate.mp hpad1 with ⟨_, rfl⟩; exact Nat.zero_le _
              · have hres := hdiv_bnd _ _ _ cap
                  (by
                    change idx.val * tmBlockSize B + pushBlockSize B + (3 * B + 1) ≤ cap
                    unfold tmBlockSize at hidx_end
                    unfold pushBlockSize tmBlockSize; omega)
                  (fun k _ ↦ by
                    split_ifs
                    · exact haddr_le _ _
                    · exact le_refl cap)
                  raw h2
                cases raw <;> exact hres)
      · rcases List.mem_replicate.mp hpad with ⟨_, rfl⟩
        exact Nat.zero_le _
    cases raw <;> simp only [shiftThreeInstr] at hraw_le ⊢ <;>
      dsimp only [off, totalLen, revTail, L, B] at hraw_le ⊢ <;> omega

private theorem primrec_list_replicate' {α : Type*} [Primcodable α] :
    Primrec₂ (@List.replicate α) := by
  refine (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst).to₂).of_eq ?_
  rintro ⟨n, a⟩
  simp [List.map_const']

private theorem primrec_mkThreeInc :
    Primrec₂ fun (r : Fin 3) (n : ℕ) ↦ ThreeCounterInstr.inc r n := by
  refine Primrec.of_eq ((Primrec.of_equiv_symm (e := ThreeCounterInstr.equivSum)).comp
    Primrec.sumInl) ?_
  rintro ⟨r, n⟩
  exact ThreeCounterInstr.equivSum.symm_apply_eq.mpr (ThreeCounterInstr.equivSum_inc r n).symm

private theorem primrec_mkThreeDecJz :
    Primrec fun p : Fin 3 × ℕ × ℕ ↦ ThreeCounterInstr.decJz p.1 p.2.1 p.2.2 :=
  ((Primrec.of_equiv_symm (e := ThreeCounterInstr.equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun ⟨r, z, nz⟩ ↦
      ThreeCounterInstr.equivSum.symm_apply_eq.mpr (ThreeCounterInstr.equivSum_decJz r z nz).symm

private theorem primrec_mkThreeGoto : Primrec ThreeCounterInstr.goto :=
  ((Primrec.of_equiv_symm (e := ThreeCounterInstr.equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInr)).of_eq fun n ↦
      ThreeCounterInstr.equivSum.symm_apply_eq.mpr (ThreeCounterInstr.equivSum_goto n).symm

private theorem primrec_shiftThreeInstr : Primrec₂ shiftThreeInstr := by
  have hsum : Primrec fun p : ℕ × ThreeCounterInstr ↦ (p.1, ThreeCounterInstr.equivSum p.2) :=
    Primrec.pair Primrec.fst
      ((Primrec.of_equiv (e := ThreeCounterInstr.equivSum)).comp Primrec.snd)
  have hbr1 : Primrec₂ fun (off : ℕ) (x : Fin 3 × ℕ) ↦ ThreeCounterInstr.inc x.1 (off + x.2) :=
    primrec_mkThreeInc.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hbr2 : Primrec₂ fun (off : ℕ) (x : Fin 3 × ℕ × ℕ) ↦
      ThreeCounterInstr.decJz x.1 (off + x.2.1) (off + x.2.2) := by
    have h0 : Primrec fun p : ℕ × (Fin 3 × ℕ × ℕ) ↦ p.1 := Primrec.fst
    have h1 : Primrec fun p : ℕ × (Fin 3 × ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
    have h2 : Primrec fun p : ℕ × (Fin 3 × ℕ × ℕ) ↦ p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have h3 : Primrec fun p : ℕ × (Fin 3 × ℕ × ℕ) ↦ p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact primrec_mkThreeDecJz.comp (Primrec.pair h1
      (Primrec.pair (Primrec.nat_add.comp h0 h2) (Primrec.nat_add.comp h0 h3)))
  have hbr3 : Primrec₂ fun (off : ℕ) (n : ℕ) ↦ ThreeCounterInstr.goto (off + n) :=
    primrec_mkThreeGoto.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
  have hbr23 : Primrec₂ fun (off : ℕ) (y : (Fin 3 × ℕ × ℕ) ⊕ ℕ) ↦
      Sum.elim
        (fun x : Fin 3 × ℕ × ℕ ↦ ThreeCounterInstr.decJz x.1 (off + x.2.1) (off + x.2.2))
        (fun n : ℕ ↦ ThreeCounterInstr.goto (off + n)) y := by
    have hsc := Primrec.sumCasesOn (f := fun p : ℕ × ((Fin 3 × ℕ × ℕ) ⊕ ℕ) ↦ p.2) Primrec.snd
      (hbr2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hbr3.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact hsc.of_eq fun ⟨off, y⟩ ↦ by cases y <;> rfl
  have hcases : Primrec fun p : ℕ × ((Fin 3 × ℕ) ⊕ ((Fin 3 × ℕ × ℕ) ⊕ ℕ)) ↦
      Sum.elim
        (fun x : Fin 3 × ℕ ↦ ThreeCounterInstr.inc x.1 (p.1 + x.2))
        (fun y : (Fin 3 × ℕ × ℕ) ⊕ ℕ ↦ Sum.elim
          (fun x : Fin 3 × ℕ × ℕ ↦ ThreeCounterInstr.decJz x.1 (p.1 + x.2.1) (p.1 + x.2.2))
          (fun n : ℕ ↦ ThreeCounterInstr.goto (p.1 + n)) y)
        p.2 := by
    have hsc := Primrec.sumCasesOn
      (f := fun p : ℕ × ((Fin 3 × ℕ) ⊕ ((Fin 3 × ℕ × ℕ) ⊕ ℕ)) ↦ p.2) Primrec.snd
      (hbr1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hbr23.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact hsc.of_eq fun ⟨off, z⟩ ↦ by cases z <;> rfl
  exact (hcases.comp hsum).of_eq fun ⟨off, instr⟩ ↦ by cases instr <;> simp [shiftThreeInstr]

private theorem primrec_mulAdd3_1 (B : ℕ) :
    Primrec fun p : ℕ × ℕ × ℕ ↦ mulAdd3 1 B p.1 p.2.1 p.2.2 := by
  unfold mulAdd3 incChain3 addConst3
  have hd : Primrec fun p : ℕ × ℕ × ℕ ↦ p.1 := Primrec.fst
  have hbase : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hexit : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hsAdd : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.1 + 1 + B :=
    Primrec.nat_add.comp (Primrec.succ.comp hbase) (Primrec.const B)
  have hsCopy : Primrec fun p : ℕ × ℕ × ℕ ↦ p.2.1 + 1 + B + p.1 + 1 :=
    Primrec.succ.comp (Primrec.nat_add.comp hsAdd hd)
  have hp1 : Primrec fun p : ℕ × ℕ × ℕ ↦
      [ThreeCounterInstr.decJz 1 (p.2.1 + 1 + B) (p.2.1 + 1)] :=
    Primrec.list_cons.comp
      (primrec_mkThreeDecJz.comp (Primrec.pair (Primrec.const (1 : Fin 3))
        (Primrec.pair hsAdd (Primrec.succ.comp hbase))))
      (Primrec.const [])
  have hp2 : Primrec fun p : ℕ × ℕ × ℕ ↦
      (List.range B).map fun j ↦
        ThreeCounterInstr.inc 2 (if j + 1 < B then p.2.1 + 1 + j + 1 else p.2.1) := by
    refine Primrec.list_map (Primrec.const (List.range B)) ?_
    change Primrec fun x : (ℕ × ℕ × ℕ) × ℕ ↦
      ThreeCounterInstr.inc 2 (if x.2 + 1 < B then x.1.2.1 + 1 + x.2 + 1 else x.1.2.1)
    have hcond : PrimrecPred fun x : (ℕ × ℕ × ℕ) × ℕ ↦ x.2 + 1 < B :=
      PrimrecRel.comp Primrec.nat_lt (Primrec.succ.comp Primrec.snd) (Primrec.const B)
    exact primrec_mkThreeInc.comp (Primrec.const (2 : Fin 3)) (Primrec.ite hcond
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.succ.comp (hbase.comp Primrec.fst))
        Primrec.snd))
      (hbase.comp Primrec.fst))
  have hp3 : Primrec fun p : ℕ × ℕ × ℕ ↦
      (List.range p.1).map (fun j ↦ ThreeCounterInstr.inc 2 (p.2.1 + 1 + B + j + 1)) ++
        [ThreeCounterInstr.goto (p.2.1 + 1 + B + p.1 + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp hd)
        (primrec_mkThreeInc.comp (Primrec.const (2 : Fin 3))
          (Primrec.succ.comp (Primrec.nat_add.comp (hsAdd.comp Primrec.fst) Primrec.snd))).to₂)
      (Primrec.list_cons.comp (primrec_mkThreeGoto.comp hsCopy) (Primrec.const []))
  have hp4 : Primrec fun p : ℕ × ℕ × ℕ ↦
      [ThreeCounterInstr.decJz 2 p.2.2 (p.2.1 + 1 + B + p.1 + 1 + 1),
       ThreeCounterInstr.inc 1 (p.2.1 + 1 + B + p.1 + 1)] :=
    Primrec.list_cons.comp
      (primrec_mkThreeDecJz.comp (Primrec.pair (Primrec.const (2 : Fin 3))
        (Primrec.pair hexit (Primrec.succ.comp hsCopy))))
      (Primrec.list_cons.comp
        (primrec_mkThreeInc.comp (Primrec.const (1 : Fin 3)) hsCopy) (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp hp1 hp2) hp3)
    hp4

private theorem primrec_compileTM0ToThree [Primcodable Γ] (M : TM0.Machine Γ Λ) :
    Primrec (compileTM0ToThree M) := by
  set B := baseOf Γ
  set L := pushBlockSize B
  have hcode : Primrec (symCode (Γ := Γ)) := Primrec.dom_finite _
  have haddr : Primrec (tmBodyAddr M default) := Primrec.dom_finite _
  have hpadL : Primrec (pad3 L) :=
    Primrec.list_append.comp Primrec.id
      (primrec_list_replicate'.comp (Primrec.nat_sub.comp (Primrec.const L) Primrec.list_length)
        (Primrec.const (ThreeCounterInstr.goto 0)))
  unfold compileTM0ToThree
  have hrev : Primrec fun l : List Γ ↦ l.tail.reverse :=
    Primrec.list_reverse.comp Primrec.list_tail
  have hoff : Primrec fun l : List Γ ↦ l.tail.reverse.length * L + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.list_length.comp hrev) (Primrec.const L))
  have hloader : Primrec fun l : List Γ ↦
      (List.range l.tail.reverse.length).flatMap fun idx ↦
        pad3 L (mulAdd3 1 B (symCode (l.tail.reverse.getD idx default))
          (idx * L) ((idx + 1) * L)) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hrev)) ?_
    change Primrec fun p : List Γ × ℕ ↦
      pad3 L (mulAdd3 1 B (symCode (p.1.tail.reverse.getD p.2 default))
        (p.2 * L) ((p.2 + 1) * L))
    have hgetD : Primrec fun p : List Γ × ℕ ↦ p.1.tail.reverse.getD p.2 default := by
      have hopt : Primrec fun p : List Γ × ℕ ↦ p.1.tail.reverse[p.2]? :=
        Primrec.list_getElem?.comp (hrev.comp Primrec.fst) Primrec.snd
      exact (Primrec.option_casesOn hopt (Primrec.const default)
        Primrec.snd.to₂).of_eq fun ⟨l, idx⟩ ↦ by
          simp [List.getD_eq_getElem?_getD]
          cases l.tail.reverse[idx]? <;> rfl
    exact hpadL.comp ((primrec_mulAdd3_1 B).comp (Primrec.pair (hcode.comp hgetD)
      (Primrec.pair (Primrec.nat_mul.comp Primrec.snd (Primrec.const L))
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.const L)))))
  have hgoto : Primrec fun l : List Γ ↦
      [ThreeCounterInstr.goto (l.tail.reverse.length * L + 1 + tmBodyAddr M default l.headI)] :=
    Primrec.list_cons.comp
      (primrec_mkThreeGoto.comp (Primrec.nat_add.comp hoff (haddr.comp Primrec.list_headI)))
      (Primrec.const [])
  have hbody : Primrec fun l : List Γ ↦
      (tmBody M).map (shiftThreeInstr (l.tail.reverse.length * L + 1)) :=
    Primrec.list_map (Primrec.const (tmBody M))
      (primrec_shiftThreeInstr.comp (hoff.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp hloader hgoto) hbody

end TM0ToThree

/-! ### Undecidability of Two-Counter Machine Halting -/

/-- Primitive-recursive reduction mapping a partial recursive code `c` to a Minsky two-counter
program that halts from `(0, 0, 0)` iff `c` halts on input `0`. -/
noncomputable def twoCounterReduction (c : Nat.Partrec.Code) : TwoCounterProg :=
  compileThreeToTwo
    (compileTM0ToThree TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c)))

/-- The reduction `twoCounterReduction` is primitive recursive. -/
theorem primrec_twoCounterReduction : Primrec twoCounterReduction := by
  unfold twoCounterReduction
  exact primrec_compileThreeToTwo.comp
    ((primrec_compileTM0ToThree TM0.Universal.M₀').comp
      (TM0.Universal.primrec_input.comp Primrec.encode))

/-- `twoCounterReduction c` halts iff `c` halts on `0`. -/
theorem twoCounterReduction_halts_iff (c : Nat.Partrec.Code) :
    (twoCounterReduction c).Halts ↔ (c.eval 0).Dom := by
  unfold twoCounterReduction
  have hBnd := compileTM0ToThree_allTargetsBounded TM0.Universal.M₀'
    (TM0.Universal.input (Encodable.encode c))
  rw [(compileThreeToTwo_safe_and_halts _ hBnd).2, compileTM0ToThree_eval_dom_iff,
    TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]

/-- Every program produced by `twoCounterReduction` is safe (`ic ≤ length` and no zero decrements
along any run from `(0, 0, 0)`). -/
theorem twoCounterReduction_isSafe (c : Nat.Partrec.Code) :
    (twoCounterReduction c).IsSafe :=
  (compileThreeToTwo_safe_and_halts _
    (compileTM0ToThree_allTargetsBounded TM0.Universal.M₀'
      (TM0.Universal.input (Encodable.encode c)))).1

/-- Every jump target in `twoCounterReduction c` is bounded by its program length. -/
theorem twoCounterReduction_allTargetsBounded (c : Nat.Partrec.Code) :
    (twoCounterReduction c).AllTargetsBounded :=
  compileThreeToTwo_allTargetsBounded _
    (compileTM0ToThree_allTargetsBounded TM0.Universal.M₀'
      (TM0.Universal.input (Encodable.encode c)))

/-- **Undecidability of two-counter machine halting (Minsky 1967, `main.tex:748`)**:
there is no computable decision procedure determining whether a Minsky two-counter program halts
from `(0, 0, 0)`. -/
theorem not_computablePred_twoCounter_halts : ¬ ComputablePred TwoCounterProg.Halts := by
  intro h
  have hHalt : ComputablePred fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom :=
    ComputablePred.computable_of_manyOneReducible
      ⟨twoCounterReduction, primrec_twoCounterReduction.to_comp,
        fun c ↦ (twoCounterReduction_halts_iff c).symm⟩ h
  exact ComputablePred.halting_problem 0 hHalt

end Papers.arxiv_2108_00090
