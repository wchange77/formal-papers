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

public import Papers.arxiv_2601_12361.CombinedFpRules
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combined-Complexity PSPACE Upper Bound for Fixpoint Hyper²LTL_fp on Trees (Section 7)

This module proves that `MCFixpointTreeCombined` belongs to `PSPACE` in the combined size of the
tree-shaped Kripke structure `K` and Fixpoint Hyper²LTL_fp formula `φ` (the upper-bound half of
**Theorem `proofs:pspacecomplete:fpfp`**, `main.tex:865-867`).

## Main definitions

* `FpGameState`, `fpItemHalfMoves`, `fpPrefixHalfMoves`, `fpGameStep`, `fpTreeGameEval`:
  polynomial-time alternating game verifier for `MCFixpointTreeCombined`.

## Main results

* `fpGameEval_alternation_iff`: exact equivalence of `fpGameStep` with `FpFormula.satisfies`.
* `mcFixpointTreeCombined_mem_PSPACE`: `MCFixpointTreeCombined ∈ PSPACE` in combined input
  `(K, φ)`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Alternating Game Verifier for `MCFixpointTreeCombined` -/

/-- Game state carried across `FpFormula.quantPrefix`. -/
abbrev FpGameState : Type :=
  (List (ℕ × FinTrace) × List (ℕ × List Bool)) × (ℕ × Option Bool)

/-- Binary encoding of `FpGameState`. -/
abbrev encFpGameState : FpGameState ↪ List Bool :=
  encPair
    (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    (encPair encUnary (encOption encBool))

/-- Number of move pairs consumed by one item of `FpFormula.quantPrefix`. -/
@[expose]
def fpItemHalfMoves (m : ℕ) (item : (ℕ × ℕ × ℕ) × List FixpointRule) : ℕ :=
  if item.1.1 = 0 then m + 2 + m + item.2.length + maxBinders item.2 * m else m

/-- Total number of move pairs consumed by a list of `FpFormula.quantPrefix` items. -/
@[expose]
def fpPrefixHalfMoves (m : ℕ) (qs : List ((ℕ × ℕ × ℕ) × List FixpointRule)) : ℕ :=
  (qs.map (fpItemHalfMoves m)).sum

/-- Process one quantifier item of an `FpFormula` from game transcript `w`. -/
@[expose]
def fpGameStep (T : List FinTrace) (w : List Bool) (st : FpGameState)
    (item : (ℕ × ℕ × ℕ) × List FixpointRule) : FpGameState :=
  let m := T.length
  let q := item.1
  let rules := item.2
  let pos := st.2.1
  let half := fpItemHalfMoves m item
  let pos' := pos + 2 * half
  st.2.2.elim
    (if decide (q.1 = 0) then
      let A := evenBitsFrom w pos m
      let mode := evenBitsFrom w (pos + 2 * m + 1) 2
      let b1 := mode.getD 0 false
      let b2 := mode.getD 1 false
      let B := evenBitsFrom w (pos + 2 * (m + 2) + 1) m
      let chalOff := pos + 2 * (m + 2 + m)
      if b1 && b2 then
        ((st.1.1, (q.2.1, A) :: st.1.2), (pos', none))
      else if b1 then
        (st.1, (pos', some (fpClosureChallenge T st.1.1 st.1.2 q.2.1 rules A w chalOff)))
      else
        (st.1, (pos', some (fpMinChallenge T st.1.1 st.1.2 q.2.1 rules A B w chalOff)))
    else
      let u := evenBitsFrom w (pos + if decide (q.1 = 1) then 1 else 0) m
      let idx := firstTrue u
      if decide (idx < m) && (lookupMask st.1.2 q.2.2).getD idx false then
        (((q.2.1, T.getD idx []) :: st.1.1, st.1.2), (pos', none))
      else
        (st.1, (pos', some (decide (q.1 = 1)))))
    (fun b ↦ (st.1, (pos', some b)))

/-- Polynomial-time alternating game verifier for `MCFixpointTreeCombined`. -/
@[expose]
def fpTreeGameEval (p : (KripkeStructure × FpFormula) × List Bool) : Bool :=
  let K := p.1.1
  let φ := p.1.2
  let w := p.2
  if isTreeShapedBool K && fpFormulaClosedBool φ then
    let T := extractTreeTraces K
    let init : FpGameState :=
      (([], [(globalSetVar, List.replicate T.length true)]), (0, none))
    let res := φ.quantPrefix.foldl (fpGameStep T w) init
    res.2.2.elim (evalQFAuto res.1.1 φ.matrix) id
  else
    false

private theorem fpGameStep_some (T : List FinTrace) (w : List Bool)
    (qs : List ((ℕ × ℕ × ℕ) × List FixpointRule))
    (rd : List (ℕ × FinTrace) × List (ℕ × List Bool)) (pos : ℕ) (b : Bool) :
    (qs.foldl (fpGameStep T w) (rd, (pos, some b))).2.2 = some b := by
  induction qs generalizing pos with
  | nil => rfl
  | cons it qs ih =>
    simpa [fpGameStep] using ih (pos + 2 * fpItemHalfMoves T.length it)

theorem fpGameStep_take (T : List FinTrace)
    (qs : List ((ℕ × ℕ × ℕ) × List FixpointRule)) (w : List Bool) (st : FpGameState) (n : ℕ)
    (hn : st.2.1 + 2 * fpPrefixHalfMoves T.length qs ≤ n) :
    qs.foldl (fpGameStep T (w.take n)) st = qs.foldl (fpGameStep T w) st := by
  induction qs generalizing st with
  | nil => rfl
  | cons it qs ih =>
    simp only [List.foldl_cons, fpPrefixHalfMoves, List.map_cons, List.sum_cons] at hn ⊢
    have hstep : fpGameStep T (w.take n) st it = fpGameStep T w st it := by
      unfold fpGameStep
      cases st.2.2 with
      | some b => rfl
      | none =>
        simp only [Option.elim_none]
        by_cases h0 : it.1.1 = 0
        · have hhalf : fpItemHalfMoves T.length it =
              T.length + 2 + T.length + it.2.length + maxBinders it.2 * T.length := by
            simp [fpItemHalfMoves, h0]
          have hn' : st.2.1 + 2 * (T.length + 2 + T.length + it.2.length +
              maxBinders it.2 * T.length) ≤ n := by rw [← hhalf]; omega
          simp only [h0, decide_true, ↓reduceIte]
          rw [evenBitsFrom_take (by omega), evenBitsFrom_take (by omega),
            evenBitsFrom_take (by omega),
            fpClosureChallenge_take (hn := by omega),
            fpMinChallenge_take (hn := by omega)]
        · have hhalf : fpItemHalfMoves T.length it = T.length := by simp [fpItemHalfMoves, h0]
          have hn' : st.2.1 + 2 * T.length ≤ n := by rw [← hhalf]; omega
          by_cases h1 : it.1.1 = 1
          · simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, decide_false, decide_true,
              Bool.false_eq_true, ↓reduceIte,
              evenBitsFrom_take (by omega : st.2.1 + 1 + 2 * T.length ≤ n + 1)]
          · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte,
              evenBitsFrom_take (by omega : st.2.1 + 0 + 2 * T.length ≤ n + 1)]
    rw [hstep]
    have hpos : (fpGameStep T w st it).2.1 = st.2.1 + 2 * fpItemHalfMoves T.length it := by
      unfold fpGameStep
      cases st.2.2 with
      | some b => rfl
      | none =>
        simp only [Option.elim_none]
        split_ifs <;> rfl
    exact ih _ (by rw [hpos]; dsimp only [fpPrefixHalfMoves]; omega)

private theorem fpGameStep_drop (T : List FinTrace)
    (qs : List ((ℕ × ℕ × ℕ) × List FixpointRule)) (w : List Bool) (d : ℕ)
    (rd : List (ℕ × FinTrace) × List (ℕ × List Bool)) (pos : ℕ) (early : Option Bool) :
    (qs.foldl (fpGameStep T (w.drop d)) (rd, (pos, early))).1 =
      (qs.foldl (fpGameStep T w) (rd, (d + pos, early))).1 ∧
    (qs.foldl (fpGameStep T (w.drop d)) (rd, (pos, early))).2.2 =
      (qs.foldl (fpGameStep T w) (rd, (d + pos, early))).2.2 := by
  induction qs generalizing rd pos early with
  | nil => exact ⟨rfl, rfl⟩
  | cons it qs ih =>
    simp only [List.foldl_cons, fpGameStep]
    cases early with
    | some b =>
      simpa only [Option.elim_some, Nat.add_assoc] using
        ih rd (pos + 2 * fpItemHalfMoves T.length it) (some b)
    | none =>
      simp only [Option.elim_none, fpClosureChallenge_drop, fpMinChallenge_drop,
        evenBitsFrom_drop, Nat.add_assoc]
      split_ifs <;> exact ih _ (pos + 2 * fpItemHalfMoves T.length it) _

private theorem exists_mask_eq_setOfMask_fp (T : List FinTrace) {A : Set Trace}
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

private theorem alternation_ignore_prefix (L : ℕ) (ms : List ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * L) 1 ++ ms) (fun w ↦ P (w.drop (2 * L))) ↔
      Alternation true ms P := by
  rw [alternation_even_block L ms (fun _ z ↦ P z)]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨List.replicate L false, by simp, h⟩⟩

/-- Exact equivalence between the alternating game `fpGameStep` and `FpFormula.satisfies`. -/
theorem fpGameEval_alternation_iff (T : List FinTrace) (φ : FpFormula)
    (ρ : List (ℕ × FinTrace)) (Δ : List (ℕ × List Bool)) :
    Alternation true (List.replicate (2 * fpPrefixHalfMoves T.length φ.quantPrefix) 1)
        (fun w ↦
          (φ.quantPrefix.foldl (fpGameStep T w) ((ρ, Δ), (0, none))).2.2.elim
            (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w) ((ρ, Δ), (0, none))).1.1
              φ.matrix) id = true) ↔
      FpFormula.satisfies (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) φ := by
  induction φ generalizing ρ Δ with
  | qf ψ =>
    simp only [FpFormula.quantPrefix_qf, FpFormula.matrix_qf, fpPrefixHalfMoves, List.map_nil,
      List.sum_nil, Nat.mul_zero, List.replicate_zero, List.foldl_nil, Option.elim_none,
      alternation_nil, FpFormula.satisfies_qf, evalQFAuto_eq_true_iff]
  | forallTrace π X φ ih =>
    have hsplit : List.replicate (2 * fpPrefixHalfMoves T.length
          (FpFormula.forallTrace π X φ).quantPrefix) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * fpPrefixHalfMoves T.length φ.quantPrefix) 1 := by
      simp only [FpFormula.quantPrefix_forallTrace, fpPrefixHalfMoves, List.map_cons,
        List.sum_cons, fpItemHalfMoves, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, Nat.mul_add,
        List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((FpFormula.forallTrace π X φ).quantPrefix.foldl (fpGameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((FpFormula.forallTrace π X φ).quantPrefix.foldl (fpGameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (FpFormula.forallTrace π X φ).matrix) id =
        (let u := evenBitsFrom w 1 T.length
         let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (fpGameStep T (w.drop (2 * T.length)))
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T (w.drop (2 * T.length)))
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else true) := by
      intro w
      simp only [FpFormula.quantPrefix_forallTrace, FpFormula.matrix_forallTrace, List.foldl_cons,
        fpGameStep, fpItemHalfMoves, Option.elim_none, show ¬ ((1 : ℕ) = 0) by decide,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split_ifs with hvalid
      · have hd := fpGameStep_drop T φ.quantPrefix w (2 * T.length)
          ((π, T.getD (firstTrue (evenBitsFrom w 1 T.length)) []) :: ρ, Δ) 0 none
        simp only [Nat.add_zero] at hd
        rw [hd.1, hd.2]
      · rw [fpGameStep_some]; rfl
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_odd_block T.length _ (fun u z ↦
        (let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (fpGameStep T z)
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T z)
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else true) = true)]
    simp only [FpFormula.satisfies_forallTrace, setEnvOfMask_apply, mem_setOfMask_iff]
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
    have hsplit : List.replicate (2 * fpPrefixHalfMoves T.length
          (FpFormula.existsTrace π X φ).quantPrefix) 1 =
        List.replicate (2 * T.length) 1 ++
          List.replicate (2 * fpPrefixHalfMoves T.length φ.quantPrefix) 1 := by
      simp only [FpFormula.quantPrefix_existsTrace, fpPrefixHalfMoves, List.map_cons,
        List.sum_cons, fpItemHalfMoves, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, Nat.mul_add,
        List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((FpFormula.existsTrace π X φ).quantPrefix.foldl (fpGameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((FpFormula.existsTrace π X φ).quantPrefix.foldl (fpGameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (FpFormula.existsTrace π X φ).matrix) id =
        (let u := evenBitsFrom w 0 T.length
         let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (fpGameStep T (w.drop (2 * T.length)))
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T (w.drop (2 * T.length)))
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else false) := by
      intro w
      simp only [FpFormula.quantPrefix_existsTrace, FpFormula.matrix_existsTrace, List.foldl_cons,
        fpGameStep, fpItemHalfMoves, Option.elim_none, show ¬ ((2 : ℕ) = 0) by decide,
        show ¬ ((2 : ℕ) = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      split_ifs with hvalid
      · have hd := fpGameStep_drop T φ.quantPrefix w (2 * T.length)
          ((π, T.getD (firstTrue (evenBitsFrom w 0 T.length)) []) :: ρ, Δ) 0 none
        simp only [Nat.add_zero] at hd
        rw [hd.1, hd.2]
      · rw [fpGameStep_some]; rfl
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_even_block T.length _ (fun u z ↦
        (let idx := firstTrue u
         if decide (idx < T.length) && (lookupMask Δ X).getD idx false then
           (φ.quantPrefix.foldl (fpGameStep T z)
             (((π, T.getD idx []) :: ρ, Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T z)
               (((π, T.getD idx []) :: ρ, Δ), (0, none))).1.1 φ.matrix) id
         else false) = true)]
    simp only [FpFormula.satisfies_existsTrace, setEnvOfMask_apply, mem_setOfMask_iff]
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
  | fixpoint X rules φ ih =>
    set m := T.length
    set chalW := rules.length + maxBinders rules * m
    set restW := fpPrefixHalfMoves m φ.quantPrefix
    have hsplit : List.replicate (2 * fpPrefixHalfMoves m
          (FpFormula.fixpoint X rules φ).quantPrefix) 1 =
        List.replicate (2 * m) 1 ++
        (List.replicate (2 * 2) 1 ++
        (List.replicate (2 * m) 1 ++
        (List.replicate (2 * chalW) 1 ++ List.replicate (2 * restW) 1))) := by
      simp only [FpFormula.quantPrefix_fixpoint, fpPrefixHalfMoves, List.map_cons, List.sum_cons,
        fpItemHalfMoves, ↓reduceIte]
      have h : 2 * (m + 2 + m + rules.length + maxBinders rules * m +
            (List.map (fpItemHalfMoves m) φ.quantPrefix).sum) =
          2 * m + (2 * 2 + (2 * m + (2 * chalW + 2 * restW))) := by
        dsimp only [chalW, restW, fpPrefixHalfMoves]; ring
      rw [h, List.replicate_add, List.replicate_add, List.replicate_add, List.replicate_add]
    rw [hsplit]
    have hstep : ∀ w,
        ((FpFormula.fixpoint X rules φ).quantPrefix.foldl (fpGameStep T w)
            ((ρ, Δ), (0, none))).2.2.elim
          (evalQFAuto
            ((FpFormula.fixpoint X rules φ).quantPrefix.foldl (fpGameStep T w)
              ((ρ, Δ), (0, none))).1.1
            (FpFormula.fixpoint X rules φ).matrix) id =
        (let A := evenBitsFrom w 0 m
         let w1 := w.drop (2 * m)
         let mode := evenBitsFrom w1 1 2
         let w2 := w1.drop (2 * 2)
         let B := evenBitsFrom w2 1 m
         let w3 := w2.drop (2 * m)
         let w4 := w3.drop (2 * chalW)
         if mode.getD 0 false && mode.getD 1 false then
           (φ.quantPrefix.foldl (fpGameStep T w4) ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w4)
               ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id
         else if mode.getD 0 false then
           fpClosureChallenge T ρ Δ X rules A w3 0
         else
           fpMinChallenge T ρ Δ X rules A B w3 0) := by
      intro w
      simp only [FpFormula.quantPrefix_fixpoint, FpFormula.matrix_fixpoint, List.foldl_cons,
        fpGameStep, fpItemHalfMoves, Option.elim_none, decide_true, ↓reduceIte, Nat.zero_add,
        evenBitsFrom_drop, List.drop_drop]
      have h1 : 2 * m + 2 * 2 + 1 = 2 * (m + 2) + 1 := by ring
      have h2 : 2 * m + 2 * 2 + 2 * m = 2 * (m + 2 + m) := by ring
      have h3 : 2 * (m + 2 + m) + 2 * chalW =
          2 * (m + 2 + m + rules.length + maxBinders rules * m) := by dsimp only [chalW]; ring
      rw [h1, h2, h3]
      split_ifs with hb12 hb1
      · have hd := fpGameStep_drop T φ.quantPrefix w
          (2 * (m + 2 + m + rules.length + maxBinders rules * m))
          (ρ, (X, evenBitsFrom w 0 m) :: Δ) 0 none
        simp only [Nat.add_zero] at hd
        rw [hd.1, hd.2]
      · rw [fpGameStep_some]
        simp only [Option.elim_some, id, fpClosureChallenge_drop, Nat.add_zero]
        rfl
      · rw [fpGameStep_some]
        simp only [Option.elim_some, id, fpMinChallenge_drop, Nat.add_zero]
        rfl
    rw [alternation_congr fun w ↦ by rw [hstep w],
      alternation_even_block m _ (fun A w1 ↦
        (let mode := evenBitsFrom w1 1 2
         let w2 := w1.drop (2 * 2)
         let B := evenBitsFrom w2 1 m
         let w3 := w2.drop (2 * m)
         let w4 := w3.drop (2 * chalW)
         if mode.getD 0 false && mode.getD 1 false then
           (φ.quantPrefix.foldl (fpGameStep T w4) ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w4)
               ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id
         else if mode.getD 0 false then
           fpClosureChallenge T ρ Δ X rules A w3 0
         else
           fpMinChallenge T ρ Δ X rules A B w3 0) = true)]
    have hA_iff : ∀ A : List Bool,
        Alternation true (List.replicate (2 * 2) 1 ++
            (List.replicate (2 * m) 1 ++
            (List.replicate (2 * chalW) 1 ++ List.replicate (2 * restW) 1)))
          (fun w1 ↦
            (let mode := evenBitsFrom w1 1 2
             let w2 := w1.drop (2 * 2)
             let B := evenBitsFrom w2 1 m
             let w3 := w2.drop (2 * m)
             let w4 := w3.drop (2 * chalW)
             if mode.getD 0 false && mode.getD 1 false then
               (φ.quantPrefix.foldl (fpGameStep T w4) ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
                 (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w4)
                   ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id
             else if mode.getD 0 false then
               fpClosureChallenge T ρ Δ X rules A w3 0
             else
               fpMinChallenge T ρ Δ X rules A B w3 0) = true) ↔
        FpFormula.satisfies (setOfTraces T) (envOfFin ρ) (setEnvOfMask T ((X, A) :: Δ)) φ ∧
        rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T A) rules ∧
        ∀ B : List Bool, B.length = m →
          rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T B) rules →
          setOfMask T A ⊆ setOfMask T B := by
      intro A
      rw [alternation_odd_block 2 _ (fun mode w2 ↦
        (let B := evenBitsFrom w2 1 m
         let w3 := w2.drop (2 * m)
         let w4 := w3.drop (2 * chalW)
         if mode.getD 0 false && mode.getD 1 false then
           (φ.quantPrefix.foldl (fpGameStep T w4) ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
             (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w4)
               ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id
         else if mode.getD 0 false then
           fpClosureChallenge T ρ Δ X rules A w3 0
         else
           fpMinChallenge T ρ Δ X rules A B w3 0) = true)]
      have hTT : Alternation true
          (List.replicate (2 * m) 1 ++
            (List.replicate (2 * chalW) 1 ++ List.replicate (2 * restW) 1))
          (fun w2 ↦
            (φ.quantPrefix.foldl (fpGameStep T ((w2.drop (2 * m)).drop (2 * chalW)))
              ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
              (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T ((w2.drop (2 * m)).drop (2 * chalW)))
                ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id = true) ↔
          FpFormula.satisfies (setOfTraces T) (envOfFin ρ) (setEnvOfMask T ((X, A) :: Δ)) φ := by
        rw [alternation_ignore_prefix m (P := fun w3 ↦
            (φ.quantPrefix.foldl (fpGameStep T (w3.drop (2 * chalW)))
              ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
              (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T (w3.drop (2 * chalW)))
                ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id = true),
          alternation_ignore_prefix chalW (P := fun w4 ↦
            (φ.quantPrefix.foldl (fpGameStep T w4) ((ρ, (X, A) :: Δ), (0, none))).2.2.elim
              (evalQFAuto (φ.quantPrefix.foldl (fpGameStep T w4)
                ((ρ, (X, A) :: Δ), (0, none))).1.1 φ.matrix) id = true)]
        exact ih ρ ((X, A) :: Δ)
      have hTF : Alternation true
          (List.replicate (2 * m) 1 ++
            (List.replicate (2 * chalW) 1 ++ List.replicate (2 * restW) 1))
          (fun w2 ↦ fpClosureChallenge T ρ Δ X rules A (w2.drop (2 * m)) 0 = true) ↔
          rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T A) rules := by
        rw [alternation_ignore_prefix m
            (P := fun w3 ↦ fpClosureChallenge T ρ Δ X rules A w3 0 = true),
          alternation_append_iff fun w3 ↦ by
            simp only [List.sum_replicate, smul_eq_mul, mul_one]
            rw [fpClosureChallenge_take (hn := by
              simp only [Nat.zero_add]; dsimp only [chalW, m]; omega)]]
        exact alternation_fpClosureChallenge T ρ Δ X rules A
      have hF : Alternation true
          (List.replicate (2 * m) 1 ++
            (List.replicate (2 * chalW) 1 ++ List.replicate (2 * restW) 1))
          (fun w2 ↦
            fpMinChallenge T ρ Δ X rules A (evenBitsFrom w2 1 m) (w2.drop (2 * m)) 0 = true) ↔
          ∀ B : List Bool, B.length = m →
            rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T B) rules →
            setOfMask T A ⊆ setOfMask T B := by
        rw [alternation_odd_block m _ (fun B w3 ↦ fpMinChallenge T ρ Δ X rules A B w3 0 = true)]
        refine forall₂_congr fun B _ ↦ ?_
        rw [alternation_append_iff fun w3 ↦ by
          simp only [List.sum_replicate, smul_eq_mul, mul_one]
          rw [fpMinChallenge_take (hn := by
            simp only [Nat.zero_add]; dsimp only [chalW, m]; omega)]]
        exact alternation_fpMinChallenge T ρ Δ X rules A B
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hall [true, true] rfl
          simpa using hTT.mp h1
        · have h2 := hall [true, false] rfl
          simpa using hTF.mp h2
        · have h3 := hall [false, false] rfl
          simpa using hF.mp h3
      · rintro ⟨h1, h2, h3⟩ mode hlen
        rcases mode with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩
        · simp at hlen
        · simp at hlen
        · cases b1 <;> cases b2
          · simpa using hF.mpr h3
          · simpa using hF.mpr h3
          · simpa using hTF.mpr h2
          · simpa using hTT.mpr h1
        · simp at hlen
    simp only [hA_iff]
    have hΔ : ∀ Y, setEnvOfMask T Δ Y ⊆ setOfTraces T :=
      fun Y ↦ setOfMask_subset_setOfTraces T (lookupMask Δ Y)
    rw [FpFormula.satisfies_fixpoint_iff hΔ]
    set lfp := fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules
    have hlfp_sub : lfp ⊆ setOfTraces T :=
      fixpointLfp_subset (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules hΔ
    have hlfp_rules : rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X lfp rules :=
      rulesHold_fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules
    constructor
    · rintro ⟨A, _, hbody, hclosed, hmin⟩
      have hEq : setOfMask T A = lfp := by
        apply Set.Subset.antisymm
        · obtain ⟨uL, huL, hsetL⟩ := exists_mask_eq_setOfMask_fp T hlfp_sub
          rw [← hsetL]
          exact hmin uL huL (by rw [hsetL]; exact hlfp_rules)
        · exact Set.sInter_subset_of_mem ⟨setOfMask_subset_setOfTraces T A, hclosed⟩
      rwa [setEnvOfMask_cons, hEq] at hbody
    · intro hsat
      obtain ⟨uL, huL, hsetL⟩ := exists_mask_eq_setOfMask_fp T hlfp_sub
      refine ⟨uL, huL, ?_, ?_, ?_⟩
      · rwa [setEnvOfMask_cons, hsetL]
      · rw [hsetL]; exact hlfp_rules
      · intro B _ hB
        rw [hsetL]
        exact Set.sInter_subset_of_mem ⟨setOfMask_subset_setOfTraces T B, hB⟩

/-! ### Polynomial-Time Computability and `PSPACE` Membership -/

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [length_encList_cons_eq, List.length_cons]
    omega

private theorem maxBinders_le_encRules (rules : List FixpointRule) :
    maxBinders rules ≤ (encList encFixpointRule rules).length := by
  have hgen : ∀ (rs : List FixpointRule) (acc B : ℕ),
      acc ≤ B → (∀ r ∈ rs, r.binders.length ≤ B) →
      rs.foldl (fun a x ↦ max a x.binders.length) acc ≤ B := by
    intro rs
    induction rs with
    | nil => intro acc B hacc _; exact hacc
    | cons r0 rs ih =>
      intro acc B hacc hall
      simp only [List.foldl_cons]
      exact ih (max acc r0.binders.length) B
        (max_le hacc (hall r0 List.mem_cons_self))
        fun r hr ↦ hall r (List.mem_cons_of_mem r0 hr)
  refine hgen rules 0 _ (Nat.zero_le _) fun r hr ↦ ?_
  have h1 := length_le_encList (encPair encNat encNat) r.binders
  have h2 := length_le_encPair_left (encList (encPair encNat encNat))
    (encPair encQFFormula encNat) (r.binders, (r.step, r.targetIdx))
  have h3 := length_encElem_le_encList encFixpointRule hr
  exact h1.trans (h2.trans h3)

private theorem computableInPolyTime_lookupMask_fp :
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

private theorem computableInPolyTime_maxBinders :
    ComputableInPolyTime maxBinders (encList encFixpointRule) encUnary := by
  have hStep : ComputableInPolyTime
      (fun p : (Bool × ℕ) × FixpointRule ↦ max p.1.2 p.2.binders.length)
      (encPair (encPair encBool encUnary) encFixpointRule) encUnary := by
    have hAcc := (ComputableInPolyTime.snd encBool encUnary).comp
      (ComputableInPolyTime.fst (encPair encBool encUnary) encFixpointRule)
    have hR := ComputableInPolyTime.snd (encPair encBool encUnary) encFixpointRule
    have hRUnpack : ComputableInPolyTime
        (fun r : FixpointRule ↦ (r.binders, (r.step, r.targetIdx)))
        encFixpointRule
        (encPair (encList (encPair encNat encNat)) (encPair encQFFormula encNat)) :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hB := ((ComputableInPolyTime.fst (encList (encPair encNat encNat))
      (encPair encQFFormula encNat)).comp hRUnpack).comp hR
    exact ComputableInPolyTime.unary_max' hAcc
      ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hB)
  refine (ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encFixpointRule) (encL := encList encFixpointRule)
    (encP := encBool) (encB := encUnary)
    (par := fun _ : List FixpointRule ↦ false)
    (list := id)
    (init := fun _ : List FixpointRule ↦ (0 : ℕ))
    (step := fun (_ : Bool) (acc : ℕ) (r : FixpointRule) ↦ max acc r.binders.length)
    (ComputableInPolyTime.const false)
    (ComputableInPolyTime.of_eq fun _ ↦ rfl)
    (ComputableInPolyTime.const (encOut := encUnary) 0)
    hStep
    (growth := fun rs ↦ (encList encFixpointRule rs).length + 1)
    (PolyBounded.of_forall_le 1 1 fun rs ↦ by simp only [pow_one, one_mul]; omega)
    fun rs acc r hr ↦ ?_).of_enc_eq fun _ ↦ rfl
  have h1 := length_le_encList (encPair encNat encNat) r.binders
  have h2 := length_le_encPair_left (encList (encPair encNat encNat))
    (encPair encQFFormula encNat) (r.binders, (r.step, r.targetIdx))
  have h3 := length_encElem_le_encList encFixpointRule hr
  have hrb : r.binders.length ≤ (encList encFixpointRule rs).length := h1.trans (h2.trans h3)
  simp only [encUnary_apply, List.length_replicate]
  omega

private abbrev RuleEvalIn : Type :=
  ((List FinTrace × List (ℕ × FinTrace)) × (List (ℕ × List Bool) × List Bool)) ×
    ((ℕ × ℕ) × FixpointRule)

private abbrev encRuleEvalIn : RuleEvalIn ↪ List Bool :=
  encPair
    (encPair
      (encPair (encList encFinTrace) (encList (encPair encNat encFinTrace)))
      (encPair (encList (encPair encNat encBits)) encBits))
    (encPair (encPair encUnary encUnary) encFixpointRule)

private abbrev BinderSt : Type :=
  (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool)

private abbrev encBinderSt : BinderSt ↪ List Bool :=
  encPair
    (encPair (encList (encPair encNat encFinTrace)) encFinTrace)
    (encPair encUnary encBool)

private abbrev BinderPar : Type :=
  (List FinTrace × List (ℕ × List Bool)) × (List Bool × ((ℕ × ℕ) × ℕ))

private abbrev encBinderPar : BinderPar ↪ List Bool :=
  encPair
    (encPair (encList encFinTrace) (encList (encPair encNat encBits)))
    (encPair encBits (encPair (encPair encUnary encUnary) encNat))

private theorem computableInPolyTime_fpEvalRuleFrom :
    ComputableInPolyTime
      (fun p : RuleEvalIn ↦
        fpEvalRuleFrom p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      encRuleEvalIn (encPair encBool encFinTrace) := by
  let encTR := encPair (encList encFinTrace) (encList (encPair encNat encFinTrace))
  let encDW := encPair (encList (encPair encNat encBits)) encBits
  let encCtx := encPair encTR encDW
  let encOR := encPair (encPair encUnary encUnary) encFixpointRule
  have hCtx := ComputableInPolyTime.fst encCtx encOR
  have hOR := ComputableInPolyTime.snd encCtx encOR
  have hTR := (ComputableInPolyTime.fst encTR encDW).comp hCtx
  have hDW := (ComputableInPolyTime.snd encTR encDW).comp hCtx
  have hT := (ComputableInPolyTime.fst (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hRho := (ComputableInPolyTime.snd (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hDel := (ComputableInPolyTime.fst (encList (encPair encNat encBits)) encBits).comp hDW
  have hW := (ComputableInPolyTime.snd (encList (encPair encNat encBits)) encBits).comp hDW
  have hBP := (ComputableInPolyTime.fst (encPair encUnary encUnary) encFixpointRule).comp hOR
  have hR := (ComputableInPolyTime.snd (encPair encUnary encUnary) encFixpointRule).comp hOR
  have hRUnpack : ComputableInPolyTime
      (fun r : FixpointRule ↦ (r.binders, (r.step, r.targetIdx)))
      encFixpointRule
      (encPair (encList (encPair encNat encNat)) (encPair encQFFormula encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hBinders := ((ComputableInPolyTime.fst (encList (encPair encNat encNat))
    (encPair encQFFormula encNat)).comp hRUnpack).comp hR
  have hST := ((ComputableInPolyTime.snd (encList (encPair encNat encNat))
    (encPair encQFFormula encNat)).comp hRUnpack).comp hR
  have hStepF := (ComputableInPolyTime.fst encQFFormula encNat).comp hST
  have hTarget := (ComputableInPolyTime.snd encQFFormula encNat).comp hST
  have hPar : ComputableInPolyTime
      (fun p : RuleEvalIn ↦ ((p.1.1.1, p.1.2.1), (p.1.2.2, (p.2.1, p.2.2.targetIdx))))
      encRuleEvalIn encBinderPar :=
    (hT.prod hDel).prod (hW.prod (hBP.prod hTarget))
  have hInit : ComputableInPolyTime
      (fun p : RuleEvalIn ↦ ((p.1.1.2, ([] : FinTrace)), (0, true)))
      encRuleEvalIn encBinderSt :=
    (hRho.prod (ComputableInPolyTime.const (encOut := encFinTrace) [])).prod
      ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
  have hStep : ComputableInPolyTime
      (fun q : (BinderPar × BinderSt) × (ℕ × ℕ) ↦
        fpBinderStep q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2.1.1 q.1.1.2.2.1.2 q.1.1.2.2.2
          q.1.2 q.2)
      (encPair (encPair encBinderPar encBinderSt) (encPair encNat encNat)) encBinderSt := by
    have hP1 := ComputableInPolyTime.fst (encPair encBinderPar encBinderSt) (encPair encNat encNat)
    have hPar' := (ComputableInPolyTime.fst encBinderPar encBinderSt).comp hP1
    have hSt := (ComputableInPolyTime.snd encBinderPar encBinderSt).comp hP1
    have hB := ComputableInPolyTime.snd (encPair encBinderPar encBinderSt) (encPair encNat encNat)
    have hTD := (ComputableInPolyTime.fst (encPair (encList encFinTrace)
      (encList (encPair encNat encBits))) _).comp hPar'
    have hWO := (ComputableInPolyTime.snd (encPair (encList encFinTrace)
      (encList (encPair encNat encBits))) _).comp hPar'
    have hTs := (ComputableInPolyTime.fst (encList encFinTrace)
      (encList (encPair encNat encBits))).comp hTD
    have hDs := (ComputableInPolyTime.snd (encList encFinTrace)
      (encList (encPair encNat encBits))).comp hTD
    have hWs := (ComputableInPolyTime.fst encBits _).comp hWO
    have hOT := (ComputableInPolyTime.snd encBits
      (encPair (encPair encUnary encUnary) encNat)).comp hWO
    have hBPs := (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat).comp hOT
    have hTgtIdx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encNat).comp hOT
    have hBase := (ComputableInPolyTime.fst encUnary encUnary).comp hBPs
    have hParity := (ComputableInPolyTime.snd encUnary encUnary).comp hBPs
    have hRT := (ComputableInPolyTime.fst _ (encPair encUnary encBool)).comp hSt
    have hJV := (ComputableInPolyTime.snd _ (encPair encUnary encBool)).comp hSt
    have hRhos := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
      encFinTrace).comp hRT
    have hOldTgt := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace))
      encFinTrace).comp hRT
    have hJ := (ComputableInPolyTime.fst encUnary encBool).comp hJV
    have hValid := (ComputableInPolyTime.snd encUnary encBool).comp hJV
    have hPi := (ComputableInPolyTime.fst encNat encNat).comp hB
    have hY := (ComputableInPolyTime.snd encNat encNat).comp hB
    have hM := (ComputableInPolyTime.length_list encFinTrace).comp hTs
    have hOff := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hBase
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod
            (ComputableInPolyTime.unary_mul.comp (hJ.prod hM)))))
      hParity
    have hU := computableInPolyTime_evenBitsFrom hWs hOff hM
    have hIdx := computableInPolyTime_firstTrue.comp hU
    have hMask := computableInPolyTime_lookupMask_fp.comp (hDs.prod hY)
    have hOk := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hIdx hM)
      (ComputableInPolyTime.bitsGetDWithInput hMask hIdx false)
    have hTr := ComputableInPolyTime.listGetDWithInput hTs hIdx []
    have hEqJ := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hJ) hTgtIdx
    have hNewTgt := ComputableInPolyTime.ite hEqJ hTr hOldTgt
    have hNewRho := ComputableInPolyTime.cons' (hPi.prod hTr) hRhos
    have hNewJ := ComputableInPolyTime.unary_add' hJ (ComputableInPolyTime.const 1)
    have hNewV := ComputableInPolyTime.bool_and' hValid hOk
    exact ((hNewRho.prod hNewTgt).prod (hNewJ.prod hNewV)).of_enc_eq fun _ ↦
      congrArg encBinderSt rfl
  have hFold : ComputableInPolyTime
      (fun p : RuleEvalIn ↦
        p.2.2.binders.foldl
          (fpBinderStep p.1.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.targetIdx)
          ((p.1.1.2, []), (0, true)))
      encRuleEvalIn encBinderSt := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat))
      (encP := encBinderPar) (encB := encBinderSt)
      (par := fun p : RuleEvalIn ↦ ((p.1.1.1, p.1.2.1), (p.1.2.2, (p.2.1, p.2.2.targetIdx))))
      (list := fun p : RuleEvalIn ↦ p.2.2.binders)
      (init := fun p : RuleEvalIn ↦ ((p.1.1.2, ([] : FinTrace)), (0, true)))
      (step := fun par st b ↦
        fpBinderStep par.1.1 par.1.2 par.2.1 par.2.2.1.1 par.2.2.1.2 par.2.2.2 st b)
      hPar hBinders hInit hStep
      (growth := fun p ↦ 32 * (encRuleEvalIn p).length + 64)
      (PolyBounded.of_forall_le 64 1 fun p ↦ by simp only [pow_one]; omega)
      fun p st b hb ↦ ?_
    set L := (encRuleEvalIn p).length
    have hT_le : (encList encFinTrace p.1.1.1).length ≤ L := by
      have h1 := length_le_encPair_left (encList encFinTrace)
        (encList (encPair encNat encFinTrace)) p.1.1
      have h2 := length_le_encPair_left encTR encDW p.1
      have h3 := length_le_encPair_left encCtx encOR p
      exact h1.trans (h2.trans h3)
    have hTr_le : ∀ idx, (encFinTrace (p.1.1.1.getD idx [])).length ≤ L := by
      intro idx
      by_cases hidx : idx < p.1.1.1.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact (length_encElem_le_encList encFinTrace (List.getElem_mem hidx)).trans hT_le
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have : (encFinTrace []).length = 0 := by simp [encFinTrace_apply, encList_nil]
        omega
    have hb_le : (encNat b.1).length ≤ L := by
      have h1 := length_le_encPair_left encNat encNat b
      have h2 := length_encElem_le_encList (encPair encNat encNat) hb
      have h3 := length_le_encPair_left (encList (encPair encNat encNat))
        (encPair encQFFormula encNat) (p.2.2.binders, (p.2.2.step, p.2.2.targetIdx))
      have h4 := length_le_encPair_right (encPair encUnary encUnary) encFixpointRule p.2
      have h5 := length_le_encPair_right encCtx encOR p
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hbool_len : ∀ x : Bool, (encBool x).length = 1 := fun x ↦ by cases x <;> rfl
    rcases st with ⟨⟨ρ, tgt⟩, ⟨j, ok⟩⟩
    rw [fpBinderStep_eq]
    dsimp only
    split_ifs
    · simp only [encBinderSt, length_encPair, length_encList_cons_eq, encUnary_apply,
        List.length_replicate, hbool_len]
      have := hTr_le (firstTrue (evenBitsFrom p.1.2.2
        (p.2.1.1 + 2 * (j * p.1.1.1.length) + p.2.1.2) p.1.1.1.length))
      omega
    · simp only [encBinderSt, length_encPair, length_encList_cons_eq, encUnary_apply,
        List.length_replicate, hbool_len]
      have := hTr_le (firstTrue (evenBitsFrom p.1.2.2
        (p.2.1.1 + 2 * (j * p.1.1.1.length) + p.2.1.2) p.1.1.1.length))
      omega
  have hResRT := (ComputableInPolyTime.fst _ (encPair encUnary encBool)).comp hFold
  have hResJV := (ComputableInPolyTime.snd _ (encPair encUnary encBool)).comp hFold
  have hResRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
    encFinTrace).comp hResRT
  have hResTgt := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace))
    encFinTrace).comp hResRT
  have hResV := (ComputableInPolyTime.snd encUnary encBool).comp hResJV
  have hLenB := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hBinders)
  have hTrig := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hResV (ComputableInPolyTime.binary_lt' hTarget hLenB))
    (computableInPolyTime_evalQFAuto.comp (hResRho.prod hStepF))
  exact (hTrig.prod hResTgt).of_enc_eq fun _ ↦ congrArg (encPair encBool encFinTrace) rfl

private abbrev ClosureIn : Type :=
  ((List FinTrace × List (ℕ × FinTrace)) × (List (ℕ × List Bool) × ℕ)) ×
    ((List FixpointRule × List Bool) × (List Bool × ℕ))

private abbrev encClosureIn : ClosureIn ↪ List Bool :=
  encPair
    (encPair
      (encPair (encList encFinTrace) (encList (encPair encNat encFinTrace)))
      (encPair (encList (encPair encNat encBits)) encNat))
    (encPair
      (encPair (encList encFixpointRule) encBits)
      (encPair encBits encUnary))

private theorem computableInPolyTime_fpClosureChallenge :
    ComputableInPolyTime
      (fun p : ClosureIn ↦
        fpClosureChallenge p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      encClosureIn encBool := by
  let encTR := encPair (encList encFinTrace) (encList (encPair encNat encFinTrace))
  let encDX := encPair (encList (encPair encNat encBits)) encNat
  let encP1 := encPair encTR encDX
  let encRA := encPair (encList encFixpointRule) encBits
  let encWC := encPair encBits encUnary
  let encP2 := encPair encRA encWC
  have h1 := ComputableInPolyTime.fst encP1 encP2
  have h2 := ComputableInPolyTime.snd encP1 encP2
  have hTR := (ComputableInPolyTime.fst encTR encDX).comp h1
  have hDX := (ComputableInPolyTime.snd encTR encDX).comp h1
  have hT := (ComputableInPolyTime.fst (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hRho := (ComputableInPolyTime.snd (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hDel := (ComputableInPolyTime.fst (encList (encPair encNat encBits)) encNat).comp hDX
  have hX := (ComputableInPolyTime.snd (encList (encPair encNat encBits)) encNat).comp hDX
  have hRA := (ComputableInPolyTime.fst encRA encWC).comp h2
  have hWC := (ComputableInPolyTime.snd encRA encWC).comp h2
  have hRules := (ComputableInPolyTime.fst (encList encFixpointRule) encBits).comp hRA
  have hA := (ComputableInPolyTime.snd (encList encFixpointRule) encBits).comp hRA
  have hW := (ComputableInPolyTime.fst encBits encUnary).comp hWC
  have hOff := (ComputableInPolyTime.snd encBits encUnary).comp hWC
  have hNumR := (ComputableInPolyTime.length_list encFixpointRule).comp hRules
  have hRIdx := computableInPolyTime_firstTrue.comp
    (computableInPolyTime_evenBitsFrom hW
      (ComputableInPolyTime.unary_add' hOff (ComputableInPolyTime.const 1)) hNumR)
  have hLt := ComputableInPolyTime.unary_lt' hRIdx hNumR
  have hRule := ComputableInPolyTime.listGetDWithInput hRules hRIdx default
  have hDel' := ComputableInPolyTime.cons' (hX.prod hA) hDel
  have hRuleOff := ComputableInPolyTime.unary_add' hOff
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hNumR))
  have hRes := computableInPolyTime_fpEvalRuleFrom.comp
    (((hT.prod hRho).prod (hDel'.prod hW)).prod
      ((hRuleOff.prod (ComputableInPolyTime.const (encOut := encUnary) 1)).prod hRule))
  have hRes1 := (ComputableInPolyTime.fst encBool encFinTrace).comp hRes
  have hRes2 := (ComputableInPolyTime.snd encBool encFinTrace).comp hRes
  have hThen := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp hRes1)
    (computableInPolyTime_memMaskFin.comp ((hT.prod hA).prod hRes2))
  exact (ComputableInPolyTime.ite hLt hThen (ComputableInPolyTime.const true)).of_enc_eq
    fun _ ↦ rfl

private abbrev MinIn : Type :=
  ((List FinTrace × List (ℕ × FinTrace)) × (List (ℕ × List Bool) × ℕ)) ×
    ((List FixpointRule × (List Bool × List Bool)) × (List Bool × ℕ))

private abbrev encMinIn : MinIn ↪ List Bool :=
  encPair
    (encPair
      (encPair (encList encFinTrace) (encList (encPair encNat encFinTrace)))
      (encPair (encList (encPair encNat encBits)) encNat))
    (encPair
      (encPair (encList encFixpointRule) (encPair encBits encBits))
      (encPair encBits encUnary))

private theorem computableInPolyTime_fpMinChallenge :
    ComputableInPolyTime
      (fun p : MinIn ↦
        fpMinChallenge p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2
          p.2.2.1 p.2.2.2)
      encMinIn encBool := by
  let encTR := encPair (encList encFinTrace) (encList (encPair encNat encFinTrace))
  let encDX := encPair (encList (encPair encNat encBits)) encNat
  let encP1 := encPair encTR encDX
  let encRAB := encPair (encList encFixpointRule) (encPair encBits encBits)
  let encWC := encPair encBits encUnary
  let encP2 := encPair encRAB encWC
  have h1 := ComputableInPolyTime.fst encP1 encP2
  have h2 := ComputableInPolyTime.snd encP1 encP2
  have hTR := (ComputableInPolyTime.fst encTR encDX).comp h1
  have hDX := (ComputableInPolyTime.snd encTR encDX).comp h1
  have hT := (ComputableInPolyTime.fst (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hRho := (ComputableInPolyTime.snd (encList encFinTrace)
    (encList (encPair encNat encFinTrace))).comp hTR
  have hDel := (ComputableInPolyTime.fst (encList (encPair encNat encBits)) encNat).comp hDX
  have hX := (ComputableInPolyTime.snd (encList (encPair encNat encBits)) encNat).comp hDX
  have hRAB := (ComputableInPolyTime.fst encRAB encWC).comp h2
  have hWC := (ComputableInPolyTime.snd encRAB encWC).comp h2
  have hRules := (ComputableInPolyTime.fst (encList encFixpointRule)
    (encPair encBits encBits)).comp hRAB
  have hAB := (ComputableInPolyTime.snd (encList encFixpointRule)
    (encPair encBits encBits)).comp hRAB
  have hA := (ComputableInPolyTime.fst encBits encBits).comp hAB
  have hB := (ComputableInPolyTime.snd encBits encBits).comp hAB
  have hW := (ComputableInPolyTime.fst encBits encUnary).comp hWC
  have hOff := (ComputableInPolyTime.snd encBits encUnary).comp hWC
  have hSub := computableInPolyTime_subsetMask.comp ((hT.prod hA).prod hB)
  have hNumR := (ComputableInPolyTime.length_list encFixpointRule).comp hRules
  have hRIdx := computableInPolyTime_firstTrue.comp
    (computableInPolyTime_evenBitsFrom hW hOff hNumR)
  have hLt := ComputableInPolyTime.unary_lt' hRIdx hNumR
  have hRule := ComputableInPolyTime.listGetDWithInput hRules hRIdx default
  have hDel' := ComputableInPolyTime.cons' (hX.prod hB) hDel
  have hRuleOff := ComputableInPolyTime.unary_add' hOff
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hNumR))
  have hRes := computableInPolyTime_fpEvalRuleFrom.comp
    (((hT.prod hRho).prod (hDel'.prod hW)).prod
      ((hRuleOff.prod (ComputableInPolyTime.const (encOut := encUnary) 0)).prod hRule))
  have hRes1 := (ComputableInPolyTime.fst encBool encFinTrace).comp hRes
  have hRes2 := (ComputableInPolyTime.snd encBool encFinTrace).comp hRes
  have hThen := ComputableInPolyTime.bool_and' hRes1
    (ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_memMaskFin.comp ((hT.prod hB).prod hRes2)))
  exact (ComputableInPolyTime.ite hSub (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite hLt hThen (ComputableInPolyTime.const false))).of_enc_eq
    fun _ ↦ rfl

theorem computableInPolyTime_fpTreeGameEval :
    ComputableInPolyTime fpTreeGameEval
      (encPair (encPair encKripke encFpFormula) encBits) encBool := by
  let encKPhi := encPair encKripke encFpFormula
  let encIn := encPair encKPhi encBits
  let encTok := encPair encNat (encPair encNat encNat)
  let encItem := encPair encTok (encList encFixpointRule)
  let encTW := encPair (encList encFinTrace) encBits
  have hKPhi := ComputableInPolyTime.fst encKPhi encBits
  have hW := ComputableInPolyTime.snd encKPhi encBits
  have hK := (ComputableInPolyTime.fst encKripke encFpFormula).comp hKPhi
  have hPhi := (ComputableInPolyTime.snd encKripke encFpFormula).comp hKPhi
  have hCheck := ComputableInPolyTime.bool_and'
    (computableInPolyTime_isTreeShapedBool.comp hK)
    (computableInPolyTime_fpFormulaClosedBool.comp hPhi)
  have hT : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦ extractTreeTraces p.1.1)
      encIn (encList encFinTrace) :=
    (computableInPolyTime_extractTreeTraces.comp hK).of_enc_eq fun _ ↦ rfl
  have hUnpack : ComputableInPolyTime (fun φ : FpFormula ↦ (φ.quantPrefix, φ.matrix))
      encFpFormula (encPair (encList encItem) encQFFormula) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hPref : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦ p.1.2.quantPrefix)
      encIn (encList encItem) :=
    (((ComputableInPolyTime.fst (encList encItem) encQFFormula).comp hUnpack).comp hPhi).of_enc_eq
      fun _ ↦ rfl
  have hMat : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦ p.1.2.matrix)
      encIn encQFFormula :=
    (((ComputableInPolyTime.snd (encList encItem) encQFFormula).comp hUnpack).comp hPhi).of_enc_eq
      fun _ ↦ rfl
  have hInit : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦
        ((([] : List (ℕ × FinTrace)),
          [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]),
         (0, (none : Option Bool))))
      encIn encFpGameState := by
    have hM := (ComputableInPolyTime.length_list encFinTrace).comp hT
    have hAllT : ComputableInPolyTime
        (fun p : (KripkeStructure × FpFormula) × List Bool ↦
          List.replicate (extractTreeTraces p.1.1).length true)
        encIn encBits :=
      (ComputableInPolyTime.mapToBitsWithInput
        (f := fun (_ : (KripkeStructure × FpFormula) × List Bool) (_ : ℕ) ↦ true)
        (ComputableInPolyTime.unary_range' hM)
        (ComputableInPolyTime.const true)).of_enc_eq fun p ↦
          congrArg encBits (by simp)
    have hDel : ComputableInPolyTime
        (fun p : (KripkeStructure × FpFormula) × List Bool ↦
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
      (fun p : ((List FinTrace × List Bool) × FpGameState) ×
          ((ℕ × ℕ × ℕ) × List FixpointRule) ↦
        fpGameStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encTW encFpGameState) encItem) encFpGameState := by
    let encS := encPair (encPair encTW encFpGameState) encItem
    have hP1 := ComputableInPolyTime.fst (encPair encTW encFpGameState) encItem
    have hTW := (ComputableInPolyTime.fst encTW encFpGameState).comp hP1
    have hSt := (ComputableInPolyTime.snd encTW encFpGameState).comp hP1
    have hIt := ComputableInPolyTime.snd (encPair encTW encFpGameState) encItem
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
    have hQ := (ComputableInPolyTime.fst encTok (encList encFixpointRule)).comp hIt
    have hRules := (ComputableInPolyTime.snd encTok (encList encFixpointRule)).comp hIt
    have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hQ
    have hV1 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hV2 := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hEq0 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0)
    have hEq1 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 1)
    have hNumR := (ComputableInPolyTime.length_list encFixpointRule).comp hRules
    have hMaxB := computableInPolyTime_maxBinders.comp hRules
    have hHalfFp := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 2)) hM)
        hNumR)
      (ComputableInPolyTime.unary_mul.comp (hMaxB.prod hM))
    have hHalf : ComputableInPolyTime
        (fun p : ((List FinTrace × List Bool) × FpGameState) ×
            ((ℕ × ℕ × ℕ) × List FixpointRule) ↦
          fpItemHalfMoves p.1.1.1.length p.2)
        encS encUnary :=
      (ComputableInPolyTime.ite hEq0 hHalfFp hM).of_enc_eq fun p ↦ congrArg encUnary (by
        by_cases h : p.2.1.1 = 0 <;> simp [fpItemHalfMoves, h])
    have hPos' := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hHalf))
    have hA := computableInPolyTime_evenBitsFrom hWs hPos hM
    have hModeOff := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hPos
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hM)))
      (ComputableInPolyTime.const 1)
    have hMode := computableInPolyTime_evenBitsFrom hWs hModeOff (ComputableInPolyTime.const 2)
    have hB1 := ComputableInPolyTime.bitsGetDWithInput hMode (ComputableInPolyTime.const 0) false
    have hB2 := ComputableInPolyTime.bitsGetDWithInput hMode (ComputableInPolyTime.const 1) false
    have hBOff := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hPos
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod
            (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 2)))))
      (ComputableInPolyTime.const 1)
    have hB := computableInPolyTime_evenBitsFrom hWs hBOff hM
    have hChalOff := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 2)) hM)))
    have hFpCont := (hRho.prod (ComputableInPolyTime.cons' (hV1.prod hA) hDel)).prod
      (hPos'.prod (ComputableInPolyTime.const (encOut := encOption encBool) none))
    have hFpClos := hRD.prod (hPos'.prod ((ComputableInPolyTime.optionSome encBool).comp
      (computableInPolyTime_fpClosureChallenge.comp
        (((hTs.prod hRho).prod (hDel.prod hV1)).prod
          ((hRules.prod hA).prod (hWs.prod hChalOff))))))
    have hFpMin := hRD.prod (hPos'.prod ((ComputableInPolyTime.optionSome encBool).comp
      (computableInPolyTime_fpMinChallenge.comp
        (((hTs.prod hRho).prod (hDel.prod hV1)).prod
          ((hRules.prod (hA.prod hB)).prod (hWs.prod hChalOff))))))
    have hFpBranch := ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' hB1 hB2) hFpCont
      (ComputableInPolyTime.ite hB1 hFpClos hFpMin)
    have hOffTr := ComputableInPolyTime.unary_add' hPos
      (ComputableInPolyTime.ite hEq1 (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0))
    have hIdx := computableInPolyTime_firstTrue.comp
      (computableInPolyTime_evenBitsFrom hWs hOffTr hM)
    have hMask := computableInPolyTime_lookupMask_fp.comp (hDel.prod hV2)
    have hValid := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hIdx hM)
      (ComputableInPolyTime.bitsGetDWithInput hMask hIdx false)
    have hTr := ComputableInPolyTime.listGetDWithInput hTs hIdx []
    have hTrOk := ((ComputableInPolyTime.cons' (hV1.prod hTr) hRho).prod hDel).prod
      (hPos'.prod (ComputableInPolyTime.const (encOut := encOption encBool) none))
    have hTrBad := hRD.prod (hPos'.prod ((ComputableInPolyTime.optionSome encBool).comp hEq1))
    have hTrBranch := ComputableInPolyTime.ite hValid hTrOk hTrBad
    have hNoneBranch : ComputableInPolyTime
        (fun p : ((List FinTrace × List Bool) × FpGameState) ×
            ((ℕ × ℕ × ℕ) × List FixpointRule) ↦
          let m := p.1.1.1.length
          let pos' := p.1.2.2.1 + 2 * fpItemHalfMoves m p.2
          if decide (p.2.1.1 = 0) then
            let A := evenBitsFrom p.1.1.2 p.1.2.2.1 m
            let mode := evenBitsFrom p.1.1.2 (p.1.2.2.1 + 2 * m + 1) 2
            let B := evenBitsFrom p.1.1.2 (p.1.2.2.1 + 2 * (m + 2) + 1) m
            let chalOff := p.1.2.2.1 + 2 * (m + 2 + m)
            if mode.getD 0 false && mode.getD 1 false then
              ((p.1.2.1.1, (p.2.1.2.1, A) :: p.1.2.1.2), (pos', none))
            else if mode.getD 0 false then
              (p.1.2.1, (pos', some (fpClosureChallenge p.1.1.1 p.1.2.1.1 p.1.2.1.2
                p.2.1.2.1 p.2.2 A p.1.1.2 chalOff)))
            else
              (p.1.2.1, (pos', some (fpMinChallenge p.1.1.1 p.1.2.1.1 p.1.2.1.2
                p.2.1.2.1 p.2.2 A B p.1.1.2 chalOff)))
          else
            let idx := firstTrue (evenBitsFrom p.1.1.2
              (p.1.2.2.1 + if decide (p.2.1.1 = 1) then 1 else 0) m)
            if decide (idx < m) && (lookupMask p.1.2.1.2 p.2.1.2.2).getD idx false then
              (((p.2.1.2.1, p.1.1.1.getD idx []) :: p.1.2.1.1, p.1.2.1.2), (pos', none))
            else
              (p.1.2.1, (pos', some (decide (p.2.1.1 = 1)))))
        encS encFpGameState :=
      (ComputableInPolyTime.ite hEq0 hFpBranch hTrBranch).of_enc_eq fun _ ↦
        congrArg encFpGameState rfl
    have hSomeBranch : ComputableInPolyTime
        (fun p : (((List FinTrace × List Bool) × FpGameState) ×
            ((ℕ × ℕ × ℕ) × List FixpointRule)) × Bool ↦
          (p.1.1.2.1,
            (p.1.1.2.2.1 + 2 * fpItemHalfMoves p.1.1.1.1.length p.1.2, some p.2)))
        (encPair encS encBool) encFpGameState :=
      let hA := ComputableInPolyTime.fst encS encBool
      let hB := ComputableInPolyTime.snd encS encBool
      ((hRD.comp hA).prod
        ((hPos'.comp hA).prod ((ComputableInPolyTime.optionSome encBool).comp hB))).of_enc_eq
        fun _ ↦ congrArg encFpGameState rfl
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : ((List FinTrace × List Bool) × FpGameState) ×
          ((ℕ × ℕ × ℕ) × List FixpointRule)) (b : Bool) ↦
        (p.1.2.1, (p.1.2.2.1 + 2 * fpItemHalfMoves p.1.1.1.length p.2, some b)))
      hEarly hNoneBranch hSomeBranch).of_enc_eq fun p ↦ congrArg encFpGameState (by
        rcases p with ⟨⟨⟨T, w⟩, ⟨⟨ρ, Δ⟩, ⟨pos, early⟩⟩⟩, ⟨⟨tag, v1, v2⟩, rules⟩⟩
        cases early <;> rfl)
  have hTWPar : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦ (extractTreeTraces p.1.1, p.2))
      encIn encTW := hT.prod hW
  have hFold : ComputableInPolyTime
      (fun p : (KripkeStructure × FpFormula) × List Bool ↦
        p.1.2.quantPrefix.foldl (fpGameStep (extractTreeTraces p.1.1) p.2)
          (([], [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]),
           (0, none)))
      encIn encFpGameState := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encItem) (encL := encList encItem) (encP := encTW) (encB := encFpGameState)
      (par := fun p : (KripkeStructure × FpFormula) × List Bool ↦ (extractTreeTraces p.1.1, p.2))
      (list := fun p : (KripkeStructure × FpFormula) × List Bool ↦ p.1.2.quantPrefix)
      (init := fun p : (KripkeStructure × FpFormula) × List Bool ↦
        (([], [(globalSetVar, List.replicate (extractTreeTraces p.1.1).length true)]), (0, none)))
      (step := fun tw st it ↦ fpGameStep tw.1 tw.2 st it)
      hTWPar hPref hInit hStep
      (growth := fun p ↦ 16 * ((encIn p).length * (encIn p).length) +
        32 * (encIn p).length +
        32 * (encList encFinTrace (extractTreeTraces p.1.1)).length + 64)
      (((((PolyBounded.const 16).mul (PolyBounded.self.mul .self)).add
        ((PolyBounded.const 32).mul .self)).add
        ((PolyBounded.const 32).mul hT.polyBounded_length)).add (.const 64))
      fun p st it hit ↦ ?_
    have hm_le : (extractTreeTraces p.1.1).length ≤ (encIn p).length := by
      have h1 := extractTreeTraces_length_le p.1.1
      have h2 := KripkeStructure.numStates_le_encKripke p.1.1
      have h3 := length_le_encPair_left encKripke encFpFormula p.1
      have h4 := length_le_encPair_left encKPhi encBits p
      exact h1.trans (h2.trans (h3.trans h4))
    have hit_le : (encItem it).length ≤ (encIn p).length := by
      have h1 := length_encElem_le_encList encItem hit
      have h2 := length_le_encPair_left (encList encItem) encQFFormula
        (p.1.2.quantPrefix, p.1.2.matrix)
      have h3 := length_le_encPair_right encKripke encFpFormula p.1
      have h4 := length_le_encPair_left encKPhi encBits p
      exact h1.trans (h2.trans (h3.trans h4))
    have hq_le : (encNat it.1.2.1).length ≤ (encIn p).length := by
      have h1 := length_le_encPair_left encNat encNat (it.1.2.1, it.1.2.2)
      have h2 := length_le_encPair_right encNat (encPair encNat encNat) it.1
      have h3 := length_le_encPair_left encTok (encList encFixpointRule) it
      exact h1.trans (h2.trans (h3.trans hit_le))
    have hrules_le : (encList encFixpointRule it.2).length ≤ (encIn p).length :=
      (length_le_encPair_right encTok (encList encFixpointRule) it).trans hit_le
    have hnumR_le : it.2.length ≤ (encIn p).length :=
      (length_le_encList encFixpointRule it.2).trans hrules_le
    have hmaxB_le : maxBinders it.2 ≤ (encIn p).length :=
      (maxBinders_le_encRules it.2).trans hrules_le
    have hhalf_le : fpItemHalfMoves (extractTreeTraces p.1.1).length it ≤
        (encIn p).length * (encIn p).length + 3 * (encIn p).length + 2 := by
      unfold fpItemHalfMoves
      split_ifs
      · have hmul : maxBinders it.2 * (extractTreeTraces p.1.1).length ≤
            (encIn p).length * (encIn p).length :=
          Nat.mul_le_mul hmaxB_le hm_le
        omega
      · omega
    have hTr_le : ∀ idx, (encFinTrace ((extractTreeTraces p.1.1).getD idx [])).length ≤
        (encList encFinTrace (extractTreeTraces p.1.1)).length := by
      intro idx
      by_cases hidx : idx < (extractTreeTraces p.1.1).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact length_encElem_le_encList encFinTrace (List.getElem_mem hidx)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        have : (encFinTrace []).length = 0 := by simp [encFinTrace_apply, encList_nil]
        omega
    have hOpt_some : ∀ b : Bool, (encOption encBool (some b)).length = 2 := by
      intro b; cases b <;> rfl
    have hOpt_none : (encOption encBool none).length ≤ 2 :=
      (length_encOption_le encBool none).trans (by decide)
    have hBits_len : ∀ u : List Bool, (encBits u).length = u.length := fun _ ↦ rfl
    rcases st with ⟨⟨ρ, Δ⟩, ⟨pos, early⟩⟩
    unfold fpGameStep
    cases early with
    | some b =>
      simp only [Option.elim_some, encFpGameState, length_encPair, encUnary_apply,
        List.length_replicate, hOpt_some]
      omega
    | none =>
      simp only [Option.elim_none]
      split_ifs
      · simp only [encFpGameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate, hBits_len, length_evenBitsFrom]
        omega
      · simp only [encFpGameState, length_encPair, encUnary_apply, List.length_replicate,
          hOpt_some]
        omega
      · simp only [encFpGameState, length_encPair, encUnary_apply, List.length_replicate,
          hOpt_some]
        omega
      · simp only [encFpGameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate]
        have := hTr_le (firstTrue (evenBitsFrom p.2 (pos + 1) (extractTreeTraces p.1.1).length))
        omega
      · simp only [encFpGameState, length_encPair, encUnary_apply, List.length_replicate,
          hOpt_some]
        omega
      · simp only [encFpGameState, length_encPair, length_encList_cons_eq, encUnary_apply,
          List.length_replicate]
        have := hTr_le (firstTrue (evenBitsFrom p.2 (pos + 0) (extractTreeTraces p.1.1).length))
        omega
      · simp only [encFpGameState, length_encPair, encUnary_apply, List.length_replicate,
          hOpt_some]
        omega
  have hResRD := (ComputableInPolyTime.fst _ (encPair encUnary (encOption encBool))).comp hFold
  have hResPE := (ComputableInPolyTime.snd _ (encPair encUnary (encOption encBool))).comp hFold
  have hResRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
    (encList (encPair encNat encBits))).comp hResRD
  have hResEarly := (ComputableInPolyTime.snd encUnary (encOption encBool)).comp hResPE
  have hEval := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (KripkeStructure × FpFormula) × List Bool) (b : Bool) ↦ b)
    hResEarly
    (computableInPolyTime_evalQFAuto.comp (hResRho.prod hMat))
    (ComputableInPolyTime.snd encIn encBool)
  exact (ComputableInPolyTime.ite hCheck hEval (ComputableInPolyTime.const false)).of_enc_eq
    fun _ ↦ rfl

private theorem fpPrefixHalfMoves_le_cube (K : KripkeStructure) (φ : FpFormula) :
    fpPrefixHalfMoves (extractTreeTraces K).length φ.quantPrefix ≤
      ((encPair encKripke encFpFormula (K, φ)).length + 2) ^ 3 := by
  set L := (encPair encKripke encFpFormula (K, φ)).length
  let encTok := encPair encNat (encPair encNat encNat)
  let encItem := encPair encTok (encList encFixpointRule)
  have hm_le : (extractTreeTraces K).length ≤ L :=
    (extractTreeTraces_length_le K).trans
      ((KripkeStructure.numStates_le_encKripke K).trans
        (length_le_encPair_left encKripke encFpFormula (K, φ)))
  have hpref_enc_le : (encList encItem φ.quantPrefix).length ≤ L :=
    (length_le_encPair_left (encList encItem) encQFFormula (φ.quantPrefix, φ.matrix)).trans
      (length_le_encPair_right encKripke encFpFormula (K, φ))
  have hpref_len : φ.quantPrefix.length ≤ L :=
    (length_le_encList encItem φ.quantPrefix).trans hpref_enc_le
  have hitem_le : ∀ it ∈ φ.quantPrefix,
      fpItemHalfMoves (extractTreeTraces K).length it ≤ (L + 2) ^ 2 := by
    intro it hit
    have hrules_le : (encList encFixpointRule it.2).length ≤ L :=
      (length_le_encPair_right encTok (encList encFixpointRule) it).trans
        ((length_encElem_le_encList encItem hit).trans hpref_enc_le)
    have hnumR_le : it.2.length ≤ L := (length_le_encList encFixpointRule it.2).trans hrules_le
    have hmaxB_le : maxBinders it.2 ≤ L := (maxBinders_le_encRules it.2).trans hrules_le
    unfold fpItemHalfMoves
    split_ifs
    · have hmul : maxBinders it.2 * (extractTreeTraces K).length ≤ L * L :=
        Nat.mul_le_mul hmaxB_le hm_le
      nlinarith
    · nlinarith
  have hsum : ∀ (qs : List ((ℕ × ℕ × ℕ) × List FixpointRule)),
      (∀ it ∈ qs, fpItemHalfMoves (extractTreeTraces K).length it ≤ (L + 2) ^ 2) →
      fpPrefixHalfMoves (extractTreeTraces K).length qs ≤ qs.length * (L + 2) ^ 2 := by
    intro qs
    induction qs with
    | nil => intro _; simp [fpPrefixHalfMoves]
    | cons it qs ih =>
      intro hall
      simp only [fpPrefixHalfMoves, List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hall it List.mem_cons_self
      have h2 := ih fun x hx ↦ hall x (List.mem_cons_of_mem it hx)
      dsimp only [fpPrefixHalfMoves] at h2
      nlinarith
  have hbound := hsum φ.quantPrefix hitem_le
  have hmul : φ.quantPrefix.length * (L + 2) ^ 2 ≤ (L + 2) * (L + 2) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  calc fpPrefixHalfMoves (extractTreeTraces K).length φ.quantPrefix
      ≤ φ.quantPrefix.length * (L + 2) ^ 2 := hbound
    _ ≤ (L + 2) * (L + 2) ^ 2 := hmul
    _ = (L + 2) ^ 3 := by ring

/-- Upper-bound half of **Theorem `proofs:pspacecomplete:fpfp` (`main.tex:865-867`)**: model
checking Fixpoint Hyper²LTL_fp on tree-shaped Kripke structures is in `PSPACE` in the combined
size of the structure and formula. -/
theorem mcFixpointTreeCombined_mem_PSPACE :
    MCFixpointTreeCombined ∈ PSPACE (encPair encKripke encFpFormula) := by
  rw [mem_PSPACE_iff_exists_isGameVerifier]
  refine ⟨(Polynomial.X + Polynomial.C 2) ^ 3, fpTreeGameEval,
    computableInPolyTime_fpTreeGameEval, ?_⟩
  rintro ⟨K, φ⟩
  simp only [mem_mcFixpointTreeCombined_iff]
  by_cases hvalid : K.IsTreeShaped ∧ φ.Closed
  · rcases hvalid with ⟨hK, hCl⟩
    have hchk : (isTreeShapedBool K && fpFormulaClosedBool φ) = true := by
      simp [isTreeShapedBool_eq_true_iff, fpFormulaClosedBool_eq_true_iff, hK, hCl]
    have hused_le : fpPrefixHalfMoves (extractTreeTraces K).length φ.quantPrefix ≤
        ((Polynomial.X + Polynomial.C 2) ^ 3 : Polynomial ℕ).eval
          (encPair encKripke encFpFormula (K, φ)).length := by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact fpPrefixHalfMoves_le_cube K φ
    have h2le : 2 * fpPrefixHalfMoves (extractTreeTraces K).length φ.quantPrefix ≤
        2 * ((Polynomial.X + Polynomial.C 2) ^ 3 : Polynomial ℕ).eval
          (encPair encKripke encFpFormula (K, φ)).length :=
      Nat.mul_le_mul_left 2 hused_le
    rw [← Nat.add_sub_cancel' h2le, List.replicate_add,
      alternation_append_iff fun w ↦ by
        simp only [List.sum_replicate, smul_eq_mul, mul_one, fpTreeGameEval, hchk, ↓reduceIte]
        rw [fpGameStep_take _ _ w _ _ (by simp)]]
    have htr : K.traces = setOfTraces (extractTreeTraces K) := tree_traces_eq_extract hK
    have hgame := fpGameEval_alternation_iff (extractTreeTraces K) φ []
      [(globalSetVar, List.replicate (extractTreeTraces K).length true)]
    rw [setEnvOfMask_init, ← htr] at hgame
    have henv : envOfFin ([] : List (ℕ × FinTrace)) = Formula.emptyTraceEnv := by
      funext π t; simp [envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
    rw [henv] at hgame
    simp only [hK, hCl, true_and, FpFormula.models_iff, fpTreeGameEval, hchk, ↓reduceIte]
    exact hgame.symm
  · have hchk : (isTreeShapedBool K && fpFormulaClosedBool φ) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hK : K.IsTreeShaped
      · right
        exact Bool.eq_false_iff.mpr fun h ↦ hvalid ⟨hK, (fpFormulaClosedBool_eq_true_iff φ).mp h⟩
      · left
        exact Bool.eq_false_iff.mpr fun h ↦ hK ((isTreeShapedBool_eq_true_iff K).mp h)
    simp only [fpTreeGameEval, hchk, Bool.false_eq_true, ↓reduceIte, alternation_const]
    exact ⟨fun h ↦ absurd ⟨h.1, h.2.1⟩ hvalid, False.elim⟩

end Papers.arxiv_2601_12361

