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

public import Cslib.Computability.Circuit.Boolean.Basic
public import Papers.arxiv_2601_12361.LayeredDAG
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-!
# Succinct 3-CNF Decoder Acyclic Kripke Structure (Sections 4 & 6)

This module instantiates `assembleLayeredDAG` with the six succinct-decoder gadgets shared by
Section 4 (`FixpointAcyclic.lean`) and Section 6 (`ExpHierarchyAcyclic.lean`): variable-literal
traces (`varLayered`), wire-evaluation traces (`evalLayered`), gate descriptors (`gateLayered`),
output-wire mappings (`outMapLayered`), literal-matching traces (`matchLayered`), and witness-block
mask traces (`blockLayered`).

## Main definitions

* `wireWidth`, `evalIsInit`, `sdOpTag`: circuit wire width and tag helpers.
* `sdVarTrace`, `sdEvalTrace`, `sdGateTrace`, `sdOutMapTrace`, `sdMatchTrace`, `sdBlockTrace`:
  exact canonical traces of each substructure.
* `varLayered`, `evalLayered`, `gateLayered`, `outMapLayered`, `matchLayered`, `blockLayered`:
  layered DAG gadgets.
* `succinctDAGLayers`, `succinctDAG`: complete acyclic Kripke structure for a De Morgan succinct
  3-CNF decoder circuit.

## Main results

* `succinctDAG_isAcyclic`: `succinctDAG` is always acyclic.
* `mem_traces_succinctDAG_iff`: exact trace-set characterization of `succinctDAG`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Wire Width and Variable-Literal Gadget -/

/-- Bit width used for wire identifiers `w + 1` (`w < q + G`). -/
@[expose]
def wireWidth (q G : ℕ) : ℕ :=
  max 1 (Nat.size (q + G + 1))

theorem wireWidth_pos (q G : ℕ) : 1 ≤ wireWidth q G := le_max_left _ _

theorem lt_two_pow_wireWidth {q G w : ℕ} (hw : w < q + G) :
    w + 1 < 2 ^ wireWidth q G :=
  lt_of_lt_of_le (lt_of_le_of_lt (by omega) (Nat.size_le.mp le_rfl))
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- Canonical variable-literal trace `varTrace(v, s)` (`v < 2 ^ r`, `s ∈ Bool`). -/
@[expose]
def sdVarTrace (r v : ℕ) (s : Bool) : Trace :=
  fun n ↦
    if n = 1 then
      { a | a ∈ sdApVar :: (if s then [sdApSign] else []) }
    else if 2 ≤ n ∧ n < r + 2 then
      if v.testBit (n - 2) then {sdApBit} else ∅
    else ∅

/-- Pointwise evaluation of `sdVarTrace`. -/
theorem sdVarTrace_apply (r v : ℕ) (s : Bool) (n : ℕ) :
    sdVarTrace r v s n =
      if n = 1 then
        { a | a ∈ sdApVar :: (if s then [sdApSign] else []) }
      else if 2 ≤ n ∧ n < r + 2 then
        if v.testBit (n - 2) then {sdApBit} else ∅
      else ∅ := rfl

/-- Layered DAG generating `{ sdVarTrace r v s | v < 2 ^ r, s ∈ Bool }`. -/
@[expose]
def varLayered (r : ℕ) : LayeredDAG :=
  [[sdApVar], [sdApVar, sdApSign]] :: List.replicate r [[], [sdApBit]]

/-- Explicit formula for `varLayered`. -/
theorem varLayered_eq (r : ℕ) :
    varLayered r = [[sdApVar], [sdApVar, sdApSign]] :: List.replicate r [[], [sdApBit]] := rfl

theorem varLayered_wellFormed (r : ℕ) : (varLayered r).WellFormed := by
  refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
  simp only [varLayered, List.mem_cons, List.mem_replicate] at hL
  rcases hL with rfl | ⟨_, rfl⟩ <;> simp

theorem mem_varLayered_traces_iff (r : ℕ) (t : Trace) :
    t ∈ LayeredDAG.traces (varLayered r) ↔ ∃ v < 2 ^ r, ∃ s : Bool, t = sdVarTrace r v s := by
  constructor
  · rintro ⟨choice, hlen, hmem, rfl⟩
    simp only [varLayered, List.length_cons, List.length_replicate] at hlen
    have hget : ∀ i (hi : i < r + 1), choice.getD i [] = choice[i]'(by omega) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hc0 : choice[0]'(by omega) = [sdApVar] ∨ choice[0]'(by omega) = [sdApVar, sdApSign] := by
      have := hmem 0 (by simp [varLayered])
      rw [hget 0 (by omega)] at this
      simpa [varLayered] using this
    let s : Bool := decide (choice[0]'(by omega) = [sdApVar, sdApSign])
    have hs_eq : choice[0]'(by omega) = sdApVar :: (if s then [sdApSign] else []) := by
      rcases hc0 with h | h <;> simp [s, h]
    obtain ⟨v, hv, hvf⟩ := nat_ofBits_testBit r (fun m ↦
      if hm : m < r then decide (choice[m + 1]'(by omega) = [sdApBit]) else false)
    refine ⟨v, hv, s, ?_⟩
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdVarTrace]
    by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hn1 : n = 1
      · subst hn1; simp [hlen, hs_eq]
      · by_cases hnr : n < r + 2
        · have hm : n - 2 < r := by omega
          have hmem_m := hmem (n - 1) (by simp [varLayered]; omega)
          rw [hget (n - 1) (by omega)] at hmem_m
          have hrep : (varLayered r)[n - 1]'(by simp [varLayered]; omega) = [[], [sdApBit]] := by
            simp only [varLayered, show n - 1 = (n - 2) + 1 by omega, List.getElem_cons_succ,
              List.getElem_replicate]
          rw [hrep] at hmem_m
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_m
          have htb : v.testBit (n - 2) = decide (choice[n - 1]'(by omega) = [sdApBit]) := by
            simpa [hm, show (n - 2) + 1 = n - 1 by omega] using hvf (n - 2) hm
          simp only [hn0, hn1, ↓reduceIte, show n - 1 < choice.length by omega, ↓reduceDIte,
            show 2 ≤ n ∧ n < r + 2 by omega, and_self, htb]
          rcases hmem_m with h | h <;> simp [h]
        · simp [hn0, hn1, hnr, show ¬(n - 1 < choice.length) by omega]
  · rintro ⟨v, hv, s, rfl⟩
    let choice : List (List ℕ) :=
      (sdApVar :: (if s then [sdApSign] else [])) ::
        (List.range r).map fun m ↦ if v.testBit m then [sdApBit] else []
    refine ⟨choice, by simp [choice, varLayered], fun i hi ↦ ?_, ?_⟩
    · simp only [varLayered, List.length_cons, List.length_replicate] at hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [choice]; omega), Option.getD_some]
      cases i with
      | zero => cases s <;> simp [choice, varLayered]
      | succ m =>
        simp only [choice, varLayered, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range, List.getElem_replicate]
        cases v.testBit m <;> simp
    · funext n; ext a
      simp only [traceOfLayerChoice_apply, sdVarTrace]
      rcases n with _ | _ | m
      · simp
      · simp [choice]
      · by_cases hm : m < r
        · simp only [choice, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show m + 2 ≠ 1 by omega, Nat.add_sub_cancel, List.length_cons, List.length_map,
            List.length_range, show m + 1 < r + 1 by omega, ↓reduceDIte,
            List.getElem_cons_succ, List.getElem_map, List.getElem_range,
            show 2 ≤ m + 2 ∧ m + 2 < r + 2 by omega, and_self]
          cases htb : v.testBit m <;> simp [htb]
        · simp [choice, show ¬(m + 2 < r + 2) by omega,
            show ¬(m + 1 < r + 1) by omega]

/-! ### Circuit Wire-Evaluation Gadget -/

/-- Whether `(idx, w, val)` is a pre-initialized wire value (an input wire matching `idx.testBit w`
or a constant gate matching `val`). -/
@[expose]
def evalIsInit (q : ℕ) (gates : List (Op × List ℕ)) (idx w : ℕ) (val : Bool) : Bool :=
  if w < q then decide (val = idx.testBit w)
  else
    match gates[w - q]? with
    | some (.const b, _) => decide (val = b)
    | _ => false

/-- Evaluation of `evalIsInit`. -/
theorem evalIsInit_eq (q : ℕ) (gates : List (Op × List ℕ)) (idx w : ℕ) (val : Bool) :
    evalIsInit q gates idx w val =
      if w < q then decide (val = idx.testBit w)
      else match gates[w - q]? with
        | some (.const b, _) => decide (val = b)
        | _ => false := rfl

/-- Canonical wire-evaluation trace `evalTrace(idx, w, val, isInit)`. -/
@[expose]
def sdEvalTrace (q W idx w : ℕ) (val isInit : Bool) : Trace :=
  fun n ↦
    if n = 1 then
      { a | a ∈ sdApEval :: (if val then [sdApVal] else []) ++
          (if isInit then [sdApInit] else []) }
    else if 2 ≤ n ∧ n < max q W + 2 then
      let m := n - 2
      { a | a ∈ (if m < q ∧ idx.testBit m then [sdApIdx] else []) ++
          (if m < W ∧ (w + 1).testBit m then [sdApWire] else []) }
    else ∅

/-- Pointwise evaluation of `sdEvalTrace`. -/
theorem sdEvalTrace_apply (q W idx w : ℕ) (val isInit : Bool) (n : ℕ) :
    sdEvalTrace q W idx w val isInit n =
      if n = 1 then
        { a | a ∈ sdApEval :: (if val then [sdApVal] else []) ++
            (if isInit then [sdApInit] else []) }
      else if 2 ≤ n ∧ n < max q W + 2 then
        let m := n - 2
        { a | a ∈ (if m < q ∧ idx.testBit m then [sdApIdx] else []) ++
            (if m < W ∧ (w + 1).testBit m then [sdApWire] else []) }
      else ∅ := rfl

/-- Layered DAG for one input wire `w < q`, value `val`, and fixed `idx[w] = bitVal`. -/
@[expose]
def evalInputLayered (q W w : ℕ) (val isMatch : Bool) : LayeredDAG :=
  let head := sdApEval :: (if val then [sdApVal] else []) ++ (if isMatch then [sdApInit] else [])
  let fixedBit := if isMatch then val else !val
  [head] :: (List.range (max q W)).map fun m ↦
    let wb := if m < W ∧ (w + 1).testBit m then [sdApWire] else []
    if m = w then
      [(if fixedBit then [sdApIdx] else []) ++ wb]
    else if m < q then
      [wb, sdApIdx :: wb]
    else
      [wb]

/-- Layered DAG for one gate wire `w = q + g` and value `val`. -/
@[expose]
def evalGateLayered (q W g : ℕ) (op : Op) (val : Bool) : LayeredDAG :=
  let isInit := decide (op = .const val)
  let head := sdApEval :: (if val then [sdApVal] else []) ++ (if isInit then [sdApInit] else [])
  let w := q + g
  [head] :: (List.range (max q W)).map fun m ↦
    let wb := if m < W ∧ (w + 1).testBit m then [sdApWire] else []
    if m < q then [wb, sdApIdx :: wb] else [wb]

/-- All wire-evaluation layered DAGs for a circuit with `q` inputs and gate list `gates`. -/
@[expose]
def evalLayered (q W : ℕ) (gates : List (Op × List ℕ)) : List LayeredDAG :=
  ((List.range q).flatMap fun w ↦
    [evalInputLayered q W w false false, evalInputLayered q W w false true,
     evalInputLayered q W w true false, evalInputLayered q W w true true]) ++
  ((List.range gates.length).flatMap fun g ↦
    let op := (gates.getD g (.const false, [])).1
    [evalGateLayered q W g op false, evalGateLayered q W g op true])

theorem evalLayered_wellFormed (q W : ℕ) (gates : List (Op × List ℕ)) :
    ∀ D ∈ evalLayered q W gates, D.WellFormed := by
  intro D hD
  simp only [evalLayered, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hD
  rcases hD with ⟨w, _, hD⟩ | ⟨g, _, hD⟩
  · rcases hD with rfl | rfl | rfl | rfl <;>
    · refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
      simp only [evalInputLayered, List.mem_cons, List.mem_map, List.mem_range] at hL
      rcases hL with rfl | ⟨m, _, rfl⟩
      · simp
      · split_ifs <;> simp
  · rcases hD with rfl | rfl <;>
    · refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
      simp only [evalGateLayered, List.mem_cons, List.mem_map, List.mem_range] at hL
      rcases hL with rfl | ⟨m, _, rfl⟩
      · simp
      · split_ifs <;> simp

private theorem mem_evalInputLayered_traces_iff {q W w : ℕ} (hw : w < q) (val isMatch : Bool)
    (t : Trace) :
    t ∈ LayeredDAG.traces (evalInputLayered q W w val isMatch) ↔
      ∃ idx < 2 ^ q, idx.testBit w = (if isMatch then val else !val) ∧
        t = sdEvalTrace q W idx w val isMatch := by
  set fixedBit := if isMatch then val else !val
  constructor
  · rintro ⟨choice, hlen, hmem, rfl⟩
    simp only [evalInputLayered, List.length_cons, List.length_map, List.length_range] at hlen
    have hget : ∀ i (hi : i < max q W + 1), choice.getD i [] = choice[i]'(by omega) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hc0 : choice[0]'(by omega) =
        sdApEval :: (if val then [sdApVal] else []) ++ (if isMatch then [sdApInit] else []) := by
      have := hmem 0 (by simp [evalInputLayered])
      rw [hget 0 (by omega)] at this
      simpa [evalInputLayered] using this
    obtain ⟨idx, hidx, hidx_tb⟩ := nat_ofBits_testBit q fun m ↦
      if hm : m < q then decide (sdApIdx ∈ choice[m + 1]'(by omega)) else false
    have hidx_w : idx.testBit w = fixedBit := by
      rw [hidx_tb w hw]
      simp only [hw, ↓reduceDIte]
      have hmw := hmem (w + 1) (by simp [evalInputLayered]; omega)
      rw [hget (w + 1) (by omega)] at hmw
      simp only [evalInputLayered, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
        ↓reduceIte, List.mem_singleton] at hmw
      rw [hmw]
      have hne : sdApIdx ≠ sdApWire := by decide
      dsimp only [fixedBit]
      cases isMatch <;> cases val <;> simp [hne]
    refine ⟨idx, hidx, hidx_w, ?_⟩
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdEvalTrace]
    rcases n with _ | _ | m
    · simp
    · simp [hlen, hc0]
    · by_cases hm : m < max q W
      · have hmem_m := hmem (m + 1) (by simp [evalInputLayered]; omega)
        rw [hget (m + 1) (by omega)] at hmem_m
        simp only [evalInputLayered, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range] at hmem_m
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show m + 2 ≠ 1 by omega, Nat.add_sub_cancel, show m + 1 < choice.length by omega,
          ↓reduceDIte, show 2 ≤ m + 2 ∧ m + 2 < max q W + 2 by omega, and_self,
          show m + 1 + 1 - 2 = m by omega, Set.mem_ofPred_eq]
        by_cases hmw : m = w
        · subst hmw
          simp only [↓reduceIte, List.mem_singleton] at hmem_m
          rw [hmem_m, hidx_w]
          simp [hw, fixedBit]
        · by_cases hmq : m < q
          · simp only [hmw, hmq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_m
            have htb : idx.testBit m = decide (sdApIdx ∈ choice[m + 1]'(by omega)) := by
              simpa [hmq] using hidx_tb m hmq
            have hne : sdApIdx ≠ sdApWire := by decide
            rcases hmem_m with h0 | h1
            · rw [h0] at htb ⊢
              have hf : idx.testBit m = false := by rw [htb]; split_ifs <;> simp [hne]
              simp [hmq, hf]
            · rw [h1] at htb ⊢
              have ht : idx.testBit m = true := by rw [htb]; simp
              simp [hmq, ht]
          · simp only [hmw, hmq, ↓reduceIte, List.mem_singleton] at hmem_m
            rw [hmem_m]; simp [hmq]
      · simp [show ¬(m + 2 < max q W + 2) by omega, show ¬(m + 1 < choice.length) by omega]
  · rintro ⟨idx, hidx, hidx_w, rfl⟩
    let choice : List (List ℕ) :=
      (sdApEval :: (if val then [sdApVal] else []) ++ (if isMatch then [sdApInit] else [])) ::
        (List.range (max q W)).map fun m ↦
          (if m < q ∧ idx.testBit m then [sdApIdx] else []) ++
            (if m < W ∧ (w + 1).testBit m then [sdApWire] else [])
    refine ⟨choice, by simp [choice, evalInputLayered], fun i hi ↦ ?_, ?_⟩
    · simp only [evalInputLayered, List.length_cons, List.length_map, List.length_range] at hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [choice]; omega), Option.getD_some]
      cases i with
      | zero => simp [choice, evalInputLayered]
      | succ m =>
        simp only [choice, evalInputLayered, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        by_cases hmw : m = w
        · subst hmw; simp [hw, hidx_w, fixedBit]
        · by_cases hmq : m < q
          · simp only [hmw, hmq, ↓reduceIte, true_and]
            cases idx.testBit m <;> simp
          · simp [hmw, hmq]
    · funext n; ext a
      simp only [traceOfLayerChoice_apply, sdEvalTrace]
      rcases n with _ | _ | m
      · simp
      · simp [choice]
      · by_cases hm : m < max q W
        · simp [choice, show m + 1 < max q W + 1 by omega,
            show 2 ≤ m + 2 ∧ m + 2 < max q W + 2 by omega]
        · simp [choice, show ¬(m + 2 < max q W + 2) by omega,
            show ¬(m + 1 < max q W + 1) by omega]

private theorem mem_evalGateLayered_traces_iff (q W g : ℕ) (op : Op) (val : Bool) (t : Trace) :
    t ∈ LayeredDAG.traces (evalGateLayered q W g op val) ↔
      ∃ idx < 2 ^ q, t = sdEvalTrace q W idx (q + g) val (decide (op = .const val)) := by
  constructor
  · rintro ⟨choice, hlen, hmem, rfl⟩
    simp only [evalGateLayered, List.length_cons, List.length_map, List.length_range] at hlen
    have hget : ∀ i (hi : i < max q W + 1), choice.getD i [] = choice[i]'(by omega) := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hc0 : choice[0]'(by omega) =
        sdApEval :: (if val then [sdApVal] else []) ++
          (if decide (op = .const val) then [sdApInit] else []) := by
      have := hmem 0 (by simp [evalGateLayered])
      rw [hget 0 (by omega)] at this
      simpa [evalGateLayered] using this
    obtain ⟨idx, hidx, hidx_tb⟩ := nat_ofBits_testBit q fun m ↦
      if hm : m < q then decide (sdApIdx ∈ choice[m + 1]'(by omega)) else false
    refine ⟨idx, hidx, ?_⟩
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdEvalTrace]
    rcases n with _ | _ | m
    · simp
    · simp [hlen, hc0]
    · by_cases hm : m < max q W
      · have hmem_m := hmem (m + 1) (by simp [evalGateLayered]; omega)
        rw [hget (m + 1) (by omega)] at hmem_m
        simp only [evalGateLayered, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range] at hmem_m
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show m + 2 ≠ 1 by omega, Nat.add_sub_cancel, show m + 1 < choice.length by omega,
          ↓reduceDIte, show 2 ≤ m + 2 ∧ m + 2 < max q W + 2 by omega, and_self,
          Set.mem_ofPred_eq]
        by_cases hmq : m < q
        · simp only [hmq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_m
          have htb : idx.testBit m = decide (sdApIdx ∈ choice[m + 1]'(by omega)) := by
            simpa [hmq] using hidx_tb m hmq
          have hne : sdApIdx ≠ sdApWire := by decide
          rcases hmem_m with h0 | h1
          · rw [h0] at htb ⊢
            have hf : idx.testBit m = false := by rw [htb]; split_ifs <;> simp [hne]
            simp [hmq, hf]
          · rw [h1] at htb ⊢
            have ht : idx.testBit m = true := by rw [htb]; simp
            simp [hmq, ht]
        · simp only [hmq, ↓reduceIte, List.mem_singleton] at hmem_m
          rw [hmem_m]; simp [hmq]
      · simp [show ¬(m + 2 < max q W + 2) by omega, show ¬(m + 1 < choice.length) by omega]
  · rintro ⟨idx, hidx, rfl⟩
    let choice : List (List ℕ) :=
      (sdApEval :: (if val then [sdApVal] else []) ++
          (if decide (op = .const val) then [sdApInit] else [])) ::
        (List.range (max q W)).map fun m ↦
          (if m < q ∧ idx.testBit m then [sdApIdx] else []) ++
            (if m < W ∧ (q + g + 1).testBit m then [sdApWire] else [])
    refine ⟨choice, by simp [choice, evalGateLayered], fun i hi ↦ ?_, ?_⟩
    · simp only [evalGateLayered, List.length_cons, List.length_map, List.length_range] at hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [choice]; omega), Option.getD_some]
      cases i with
      | zero => simp [choice, evalGateLayered]
      | succ m =>
        simp only [choice, evalGateLayered, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        by_cases hmq : m < q
        · simp only [hmq, ↓reduceIte, true_and]
          cases idx.testBit m <;> simp
        · simp [hmq]
    · funext n; ext a
      simp only [traceOfLayerChoice_apply, sdEvalTrace]
      rcases n with _ | _ | m
      · simp
      · simp [choice]
      · by_cases hm : m < max q W
        · simp [choice, show m + 1 < max q W + 1 by omega,
            show 2 ≤ m + 2 ∧ m + 2 < max q W + 2 by omega]
        · simp [choice, show ¬(m + 2 < max q W + 2) by omega,
            show ¬(m + 1 < max q W + 1) by omega]

theorem mem_evalLayered_traces_iff (q W : ℕ) (gates : List (Op × List ℕ)) (t : Trace) :
    (∃ D ∈ evalLayered q W gates, t ∈ LayeredDAG.traces D) ↔
      ∃ idx < 2 ^ q, ∃ w < q + gates.length, ∃ val : Bool,
        t = sdEvalTrace q W idx w val (evalIsInit q gates idx w val) := by
  constructor
  · rintro ⟨D, hD, ht⟩
    simp only [evalLayered, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hD
    rcases hD with ⟨w, hw, hD⟩ | ⟨g, hg, hD⟩
    · rcases hD with rfl | rfl | rfl | rfl
      · obtain ⟨idx, hidx, hbit, rfl⟩ := (mem_evalInputLayered_traces_iff (w := w) hw _ _ t).mp ht
        exact ⟨idx, hidx, w, by omega, false, by simp [evalIsInit, hw, hbit]⟩
      · obtain ⟨idx, hidx, hbit, rfl⟩ := (mem_evalInputLayered_traces_iff (w := w) hw _ _ t).mp ht
        exact ⟨idx, hidx, w, by omega, false, by simp [evalIsInit, hw, hbit]⟩
      · obtain ⟨idx, hidx, hbit, rfl⟩ := (mem_evalInputLayered_traces_iff (w := w) hw _ _ t).mp ht
        exact ⟨idx, hidx, w, by omega, true, by simp [evalIsInit, hw, hbit]⟩
      · obtain ⟨idx, hidx, hbit, rfl⟩ := (mem_evalInputLayered_traces_iff (w := w) hw _ _ t).mp ht
        exact ⟨idx, hidx, w, by omega, true, by simp [evalIsInit, hw, hbit]⟩
    · rcases hD with rfl | rfl
      · obtain ⟨idx, hidx, rfl⟩ := (mem_evalGateLayered_traces_iff q W g _ _ t).mp ht
        refine ⟨idx, hidx, q + g, by omega, false, ?_⟩
        have hget : gates[q + g - q]? = some (gates[g]'hg) := by
          rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hg]
        have hgetD : gates.getD g (.const false, []) = gates[g]'hg := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
        simp only [evalIsInit, show ¬(q + g < q) by omega, ↓reduceIte, hget, hgetD]
        rcases gates[g]'hg with ⟨op, args⟩
        cases op <;> simp
      · obtain ⟨idx, hidx, rfl⟩ := (mem_evalGateLayered_traces_iff q W g _ _ t).mp ht
        refine ⟨idx, hidx, q + g, by omega, true, ?_⟩
        have hget : gates[q + g - q]? = some (gates[g]'hg) := by
          rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hg]
        have hgetD : gates.getD g (.const false, []) = gates[g]'hg := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
        simp only [evalIsInit, show ¬(q + g < q) by omega, ↓reduceIte, hget, hgetD]
        rcases gates[g]'hg with ⟨op, args⟩
        cases op <;> simp
  · rintro ⟨idx, hidx, w, hw, val, rfl⟩
    by_cases hwq : w < q
    · refine ⟨evalInputLayered q W w val (decide (val = idx.testBit w)), ?_, ?_⟩
      · simp only [evalLayered, List.mem_append, List.mem_flatMap, List.mem_range]
        left
        refine ⟨w, hwq, ?_⟩
        cases val <;> cases idx.testBit w <;> simp
      · rw [mem_evalInputLayered_traces_iff hwq]
        refine ⟨idx, hidx, ?_, by simp [evalIsInit, hwq]⟩
        cases val <;> cases idx.testBit w <;> decide
    · set g := w - q
      have hg : g < gates.length := by omega
      have hwg : w = q + g := by omega
      have hget : gates[g]? = some (gates[g]'hg) := List.getElem?_eq_getElem hg
      have hgetD : gates.getD g (.const false, []) = gates[g]'hg := by
        rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
      refine ⟨evalGateLayered q W g (gates.getD g (.const false, [])).1 val, ?_, ?_⟩
      · simp only [evalLayered, List.mem_append, List.mem_flatMap, List.mem_range]
        right
        refine ⟨g, hg, ?_⟩
        cases val <;> simp
      · rw [mem_evalGateLayered_traces_iff]
        refine ⟨idx, hidx, ?_⟩
        rw [hwg]
        simp only [evalIsInit, show ¬(q + g < q) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
          hget, hgetD]
        rcases gates[g]'hg with ⟨op, args⟩
        cases op with
        | const b => cases b <;> cases val <;> simp
        | not => simp
        | and => simp
        | or => simp

/-! ### Gate-Descriptor, Output-Map, Literal-Match, and Block-Mask Gadgets -/

/-- Atomic proposition list tagging a non-constant De Morgan gate operation. -/
@[expose]
def sdOpTag : Op → List ℕ
  | .const _ => []
  | .not => [sdApNot]
  | .and => [sdApAnd]
  | .or => [sdApOr]

/-- Canonical gate-descriptor trace `gateTrace(g)` for gate `g` (`output = q + g`). -/
@[expose]
def sdGateTrace (q W g : ℕ) (gate : Op × List ℕ) : Trace :=
  let outId := q + g + 1
  let in1Id := gate.2.getD 0 0 + 1
  let in2Id := gate.2.getD 1 0 + 1
  fun n ↦
    if n = 1 then
      { a | a ∈ sdApGate :: sdOpTag gate.1 }
    else if 2 ≤ n ∧ n < W + 2 then
      let m := n - 2
      { a | a ∈ (if outId.testBit m then [sdApOut] else []) ++
          (if in1Id.testBit m then [sdApIn1] else []) ++
          (if in2Id.testBit m then [sdApIn2] else []) }
    else ∅

/-- Pointwise evaluation of `sdGateTrace`. -/
theorem sdGateTrace_apply (q W g : ℕ) (gate : Op × List ℕ) (n : ℕ) :
    sdGateTrace q W g gate n =
      if n = 1 then
        { a | a ∈ sdApGate :: sdOpTag gate.1 }
      else if 2 ≤ n ∧ n < W + 2 then
        let m := n - 2
        { a | a ∈ (if (q + g + 1).testBit m then [sdApOut] else []) ++
            (if (gate.2.getD 0 0 + 1).testBit m then [sdApIn1] else []) ++
            (if (gate.2.getD 1 0 + 1).testBit m then [sdApIn2] else []) }
      else ∅ := rfl

/-- Linear layered DAGs for all gates `g < gates.length`. -/
@[expose]
def gateLayered (q W : ℕ) (gates : List (Op × List ℕ)) : List LayeredDAG :=
  (List.range gates.length).map fun g ↦
    let gate := gates.getD g (.const false, [])
    let outId := q + g + 1
    let in1Id := gate.2.getD 0 0 + 1
    let in2Id := gate.2.getD 1 0 + 1
    [sdApGate :: sdOpTag gate.1] ::
      (List.range W).map fun m ↦
        [(if outId.testBit m then [sdApOut] else []) ++
          (if in1Id.testBit m then [sdApIn1] else []) ++
          (if in2Id.testBit m then [sdApIn2] else [])]

theorem gateLayered_wellFormed (q W : ℕ) (gates : List (Op × List ℕ)) :
    ∀ D ∈ gateLayered q W gates, D.WellFormed := by
  intro D hD
  simp only [gateLayered, List.mem_map, List.mem_range] at hD
  rcases hD with ⟨g, _, rfl⟩
  refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hL
  rcases hL with rfl | ⟨_, _, rfl⟩ <;> simp

theorem mem_gateLayered_traces_iff (q W : ℕ) (gates : List (Op × List ℕ)) (t : Trace) :
    (∃ D ∈ gateLayered q W gates, t ∈ LayeredDAG.traces D) ↔
      ∃ (g : ℕ) (hg : g < gates.length), t = sdGateTrace q W g gates[g] := by
  constructor
  · rintro ⟨D, hD, ht⟩
    simp only [gateLayered, List.mem_map, List.mem_range] at hD
    rcases hD with ⟨g, hg, rfl⟩
    have hgetD : gates.getD g (.const false, []) = gates[g]'hg := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    set gate := gates[g]'hg
    let ls : List (List ℕ) :=
      (sdApGate :: sdOpTag gate.1) ::
        (List.range W).map fun m ↦
          (if (q + g + 1).testBit m then [sdApOut] else []) ++
          (if (gate.2.getD 0 0 + 1).testBit m then [sdApIn1] else []) ++
          (if (gate.2.getD 1 0 + 1).testBit m then [sdApIn2] else [])
    have hD_eq : [sdApGate :: sdOpTag (gates.getD g (.const false, [])).1] ::
        (List.range W).map (fun m ↦
          let gd := gates.getD g (.const false, [])
          [(if (q + g + 1).testBit m then [sdApOut] else []) ++
            (if (gd.2.getD 0 0 + 1).testBit m then [sdApIn1] else []) ++
            (if (gd.2.getD 1 0 + 1).testBit m then [sdApIn2] else [])]) =
        ls.map fun l ↦ [l] := by
      rw [hgetD]; simp [ls, gate]
    rw [hD_eq, mem_linear_layered_traces_iff] at ht
    refine ⟨g, hg, ?_⟩
    rw [ht]
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdGateTrace]
    rcases n with _ | _ | m
    · simp
    · simp [ls, gate]
    · by_cases hm : m < W
      · simp [ls, gate, show m + 1 < W + 1 by omega,
          show 2 ≤ m + 2 ∧ m + 2 < W + 2 by omega]
      · simp [ls, show ¬(m + 2 < W + 2) by omega,
          show ¬(m + 1 < W + 1) by omega]
  · rintro ⟨g, hg, rfl⟩
    have hgetD : gates.getD g (.const false, []) = gates[g]'hg := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
    set gate := gates[g]'hg
    let ls : List (List ℕ) :=
      (sdApGate :: sdOpTag gate.1) ::
        (List.range W).map fun m ↦
          (if (q + g + 1).testBit m then [sdApOut] else []) ++
          (if (gate.2.getD 0 0 + 1).testBit m then [sdApIn1] else []) ++
          (if (gate.2.getD 1 0 + 1).testBit m then [sdApIn2] else [])
    refine ⟨ls.map fun l ↦ [l], ?_, ?_⟩
    · simp only [gateLayered, List.mem_map, List.mem_range]
      exact ⟨g, hg, by rw [hgetD]; simp [ls, gate]⟩
    · rw [mem_linear_layered_traces_iff]
      funext n; ext a
      simp only [traceOfLayerChoice_apply, sdGateTrace]
      rcases n with _ | _ | m
      · simp
      · simp [ls, gate]
      · by_cases hm : m < W
        · simp [ls, gate, show m + 1 < W + 1 by omega,
            show 2 ≤ m + 2 ∧ m + 2 < W + 2 by omega]
        · simp [ls, show ¬(m + 2 < W + 2) by omega,
            show ¬(m + 1 < W + 1) by omega]

/-- Canonical output-wire mapping trace `outMapTrace(j, m)` for literal `j < 3`, position `m ≤ r`,
linked to decoder output wire `oWire`. -/
@[expose]
def sdOutMapTrace (r W j m oWire : ℕ) : Trace :=
  fun n ↦
    if n = 1 then
      { a | a ∈ [sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else []) }
    else if 2 ≤ n ∧ n < max W r + 2 then
      let t := n - 2
      { a | a ∈ (if t < W ∧ (oWire + 1).testBit t then [sdApWire] else []) ++
          (if m < r ∧ t = m then [sdApPos] else []) }
    else ∅

/-- Pointwise evaluation of `sdOutMapTrace`. -/
theorem sdOutMapTrace_apply (r W j m oWire : ℕ) (n : ℕ) :
    sdOutMapTrace r W j m oWire n =
      if n = 1 then
        { a | a ∈ [sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else []) }
      else if 2 ≤ n ∧ n < max W r + 2 then
        let t := n - 2
        { a | a ∈ (if t < W ∧ (oWire + 1).testBit t then [sdApWire] else []) ++
            (if m < r ∧ t = m then [sdApPos] else []) }
      else ∅ := rfl

/-- Linear layered DAGs for all `3 * (r + 1)` decoder output wires. -/
@[expose]
def outMapLayered (r W : ℕ) (outputs : List ℕ) : List LayeredDAG :=
  (List.range 3).flatMap fun j ↦
    (List.range (r + 1)).map fun m ↦
      let oWire := outputs.getD (j * (r + 1) + m) 0
      [[sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else [])] ::
        (List.range (max W r)).map fun t ↦
          [(if t < W ∧ (oWire + 1).testBit t then [sdApWire] else []) ++
            (if m < r ∧ t = m then [sdApPos] else [])]

theorem outMapLayered_wellFormed (r W : ℕ) (outputs : List ℕ) :
    ∀ D ∈ outMapLayered r W outputs, D.WellFormed := by
  intro D hD
  simp only [outMapLayered, List.mem_flatMap, List.mem_map, List.mem_range] at hD
  rcases hD with ⟨j, _, m, _, rfl⟩
  refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hL
  rcases hL with rfl | ⟨_, _, rfl⟩ <;> simp

theorem mem_outMapLayered_traces_iff (r W : ℕ) (outputs : List ℕ) (t : Trace) :
    (∃ D ∈ outMapLayered r W outputs, t ∈ LayeredDAG.traces D) ↔
      ∃ j < 3, ∃ m ≤ r, t = sdOutMapTrace r W j m (outputs.getD (j * (r + 1) + m) 0) := by
  constructor
  · rintro ⟨D, hD, ht⟩
    simp only [outMapLayered, List.mem_flatMap, List.mem_map, List.mem_range] at hD
    rcases hD with ⟨j, hj, m, hm, rfl⟩
    set oWire := outputs.getD (j * (r + 1) + m) 0
    let ls : List (List ℕ) :=
      ([sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else [])) ::
        (List.range (max W r)).map fun s ↦
          (if s < W ∧ (oWire + 1).testBit s then [sdApWire] else []) ++
          (if m < r ∧ s = m then [sdApPos] else [])
    have hD_eq : [[sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else [])] ::
        (List.range (max W r)).map (fun s ↦
          [(if s < W ∧ (oWire + 1).testBit s then [sdApWire] else []) ++
            (if m < r ∧ s = m then [sdApPos] else [])]) = ls.map fun l ↦ [l] := by
      simp [ls]
    rw [hD_eq, mem_linear_layered_traces_iff] at ht
    refine ⟨j, hj, m, by omega, ?_⟩
    rw [ht]
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdOutMapTrace]
    rcases n with _ | _ | t
    · simp
    · simp [ls]
    · by_cases ht' : t < max W r
      · simp [ls, oWire, show t + 1 < max W r + 1 by omega,
          show 2 ≤ t + 2 ∧ t + 2 < max W r + 2 by omega]
      · simp [ls, show ¬(t + 2 < max W r + 2) by omega,
          show ¬(t + 1 < max W r + 1) by omega]
  · rintro ⟨j, hj, m, hm, rfl⟩
    set oWire := outputs.getD (j * (r + 1) + m) 0
    let ls : List (List ℕ) :=
      ([sdApOutMap, sdLitAp j] ++ (if m = r then [sdApSignMap] else [])) ::
        (List.range (max W r)).map fun s ↦
          (if s < W ∧ (oWire + 1).testBit s then [sdApWire] else []) ++
          (if m < r ∧ s = m then [sdApPos] else [])
    refine ⟨ls.map fun l ↦ [l], ?_, ?_⟩
    · simp only [outMapLayered, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨j, hj, m, by omega, by simp [ls, oWire]⟩
    · rw [mem_linear_layered_traces_iff]
      funext n; ext a
      simp only [traceOfLayerChoice_apply, sdOutMapTrace]
      rcases n with _ | _ | t
      · simp
      · simp [ls]
      · by_cases ht' : t < max W r
        · simp [ls, oWire, show t + 1 < max W r + 1 by omega,
            show 2 ≤ t + 2 ∧ t + 2 < max W r + 2 by omega]
        · simp [ls, show ¬(t + 2 < max W r + 2) by omega,
            show ¬(t + 1 < max W r + 1) by omega]

/-- Canonical literal-matching trace `matchTrace(idx, j, v, s, k)` for Section 4 (`j < 3`,
`k ≤ r + 1`, `idx < 2 ^ q`, `v < 2 ^ r`, `s ∈ Bool`). -/
@[expose]
def sdMatchTrace (q r j k idx v : ℕ) (s : Bool) : Trace :=
  fun n ↦
    if n = 1 then
      { a | a ∈ [sdApMatch, sdLitAp j] ++ (if s then [sdApSign] else []) ++
          (if k = r then [sdApLast] else []) ++
          (if k = r + 1 then [sdApDone] else []) }
    else if 2 ≤ n ∧ n < max q (r + 1) + 2 then
      let t := n - 2
      { a | a ∈ (if t < q ∧ idx.testBit t then [sdApIdx] else []) ++
          (if t < r ∧ v.testBit t then [sdApBit] else []) ++
          (if k ≤ r ∧ t = k then [sdApStep] else []) }
    else ∅

/-- Pointwise evaluation of `sdMatchTrace`. -/
theorem sdMatchTrace_apply (q r j k idx v : ℕ) (s : Bool) (n : ℕ) :
    sdMatchTrace q r j k idx v s n =
      if n = 1 then
        { a | a ∈ [sdApMatch, sdLitAp j] ++ (if s then [sdApSign] else []) ++
            (if k = r then [sdApLast] else []) ++
            (if k = r + 1 then [sdApDone] else []) }
      else if 2 ≤ n ∧ n < max q (r + 1) + 2 then
        let t := n - 2
        { a | a ∈ (if t < q ∧ idx.testBit t then [sdApIdx] else []) ++
            (if t < r ∧ v.testBit t then [sdApBit] else []) ++
            (if k ≤ r ∧ t = k then [sdApStep] else []) }
      else ∅ := rfl

/-- Layered DAGs generating all `sdMatchTrace q r j k idx v s` (`j < 3`, `k ≤ r + 1`). -/
@[expose]
def matchLayered (q r : ℕ) : List LayeredDAG :=
  (List.range 3).flatMap fun j ↦
    (List.range (r + 2)).map fun k ↦
      let head (s : Bool) :=
        [sdApMatch, sdLitAp j] ++ (if s then [sdApSign] else []) ++
          (if k = r then [sdApLast] else []) ++
          (if k = r + 1 then [sdApDone] else [])
      [head false, head true] ::
        (List.range (max q (r + 1))).map fun t ↦
          let st := if k ≤ r ∧ t = k then [sdApStep] else []
          let idxOpts : List (List ℕ) := if t < q then [[], [sdApIdx]] else [[]]
          let bitOpts : List (List ℕ) := if t < r then [[], [sdApBit]] else [[]]
          idxOpts.flatMap fun ib ↦ bitOpts.map fun vb ↦ ib ++ vb ++ st

theorem matchLayered_wellFormed (q r : ℕ) :
    ∀ D ∈ matchLayered q r, D.WellFormed := by
  intro D hD
  simp only [matchLayered, List.mem_flatMap, List.mem_map, List.mem_range] at hD
  rcases hD with ⟨j, _, k, _, rfl⟩
  refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hL
  rcases hL with rfl | ⟨t, _, rfl⟩
  · simp
  · split_ifs <;> simp

theorem mem_matchLayered_traces_iff (q r : ℕ) (t : Trace) :
    (∃ D ∈ matchLayered q r, t ∈ LayeredDAG.traces D) ↔
      ∃ j < 3, ∃ k ≤ r + 1, ∃ idx < 2 ^ q, ∃ v < 2 ^ r, ∃ s : Bool,
        t = sdMatchTrace q r j k idx v s := by
  have hne_si : sdApIdx ≠ sdApBit := by decide
  have hne_is : sdApIdx ≠ sdApStep := by decide
  have hne_bs : sdApBit ≠ sdApStep := by decide
  have hne_ms : sdApSign ≠ sdApMatch := by decide
  have hne_sl0 : sdApSign ≠ sdApLit0 := by decide
  have hne_sl1 : sdApSign ≠ sdApLit1 := by decide
  have hne_sl2 : sdApSign ≠ sdApLit2 := by decide
  have hne_sla : sdApSign ≠ sdApLast := by decide
  have hne_sd : sdApSign ≠ sdApDone := by decide
  constructor
  · rintro ⟨D, hD, ht⟩
    simp only [matchLayered, List.mem_flatMap, List.mem_map, List.mem_range] at hD
    rcases hD with ⟨j, hj, k, hk, rfl⟩
    rcases ht with ⟨choice, hlen, hmem, rfl⟩
    simp only [List.length_cons, List.length_map, List.length_range] at hlen
    have hget : ∀ i (hi : i < max q (r + 1) + 1), choice.getD i [] = choice[i]'(by omega) :=
      fun i hi ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    let head (s : Bool) :=
      [sdApMatch, sdLitAp j] ++ (if s then [sdApSign] else []) ++
        (if k = r then [sdApLast] else []) ++ (if k = r + 1 then [sdApDone] else [])
    have hc0 : choice[0]'(by omega) = head false ∨ choice[0]'(by omega) = head true := by
      have := hmem 0 (by simp)
      rw [hget 0 (by omega)] at this
      simpa [head] using this
    let s : Bool := decide (sdApSign ∈ choice[0]'(by omega))
    have hs_eq : choice[0]'(by omega) = head s := by
      rcases hc0 with h | h
      · have hf : sdApSign ∉ head false := by
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj' with rfl | rfl | rfl <;>
          · simp only [head, sdLitAp_eq, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide
        simp [s, h, hf]
      · have ht' : sdApSign ∈ head true := by simp [head]
        simp [s, h, ht']
    obtain ⟨idx, hidx, hidx_tb⟩ := nat_ofBits_testBit q fun m ↦
      if hm : m < q then decide (sdApIdx ∈ choice[m + 1]'(by omega)) else false
    obtain ⟨v, hv, hv_tb⟩ := nat_ofBits_testBit r fun m ↦
      if hm : m < r then decide (sdApBit ∈ choice[m + 1]'(by omega)) else false
    refine ⟨j, hj, k, by omega, idx, hidx, v, hv, s, ?_⟩
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdMatchTrace]
    rcases n with _ | _ | m
    · simp
    · simp [hlen, hs_eq, head]
    · by_cases hm : m < max q (r + 1)
      · have hmem_m := hmem (m + 1) (by simp; omega)
        rw [hget (m + 1) (by omega)] at hmem_m
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.mem_flatMap, List.mem_map] at hmem_m
        rcases hmem_m with ⟨ib, hib, vb, hvb, hceq⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show m + 2 ≠ 1 by omega, Nat.add_sub_cancel, show m + 1 < choice.length by omega,
          ↓reduceDIte, show 2 ≤ m + 2 ∧ m + 2 < max q (r + 1) + 2 by omega, and_self,
          show m + 1 + 1 - 2 = m by omega, Set.mem_ofPred_eq]
        rw [← hceq]
        have hib_eq : ib = if m < q ∧ idx.testBit m then [sdApIdx] else [] := by
          by_cases hq : m < q
          · have htb : idx.testBit m = decide (sdApIdx ∈ choice[m + 1]'(by omega)) := by
              simpa [hq] using hidx_tb m hq
            rw [← hceq] at htb
            simp only [hq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hib
            rcases hib with rfl | rfl
            · have hvb_ni : sdApIdx ∉ vb := by
                split_ifs at hvb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
                · rcases hvb with rfl | rfl <;> simp [hne_si]
                · rw [hvb]; simp
              have hf : idx.testBit m = false := by
                rw [htb]; split_ifs <;> simp [hvb_ni, hne_is]
              simp [hq, hf]
            · have ht' : idx.testBit m = true := by rw [htb]; simp
              simp [hq, ht']
          · simp only [hq, ↓reduceIte, List.mem_singleton] at hib
            simp [hq, hib]
        have hvb_eq : vb = if m < r ∧ v.testBit m then [sdApBit] else [] := by
          by_cases hr : m < r
          · have htb : v.testBit m = decide (sdApBit ∈ choice[m + 1]'(by omega)) := by
              simpa [hr] using hv_tb m hr
            rw [← hceq] at htb
            simp only [hr, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvb
            rcases hvb with rfl | rfl
            · have hib_nb : sdApBit ∉ ib := by
                split_ifs at hib <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hib
                · rcases hib with rfl | rfl <;> simp [hne_si.symm]
                · rw [hib]; simp
              have hf : v.testBit m = false := by
                rw [htb]; split_ifs <;> simp [hib_nb, hne_bs]
              simp [hr, hf]
            · have ht' : v.testBit m = true := by rw [htb]; simp
              simp [hr, ht']
          · simp only [hr, ↓reduceIte, List.mem_singleton] at hvb
            simp [hr, hvb]
        rw [hib_eq, hvb_eq]
      · simp [show ¬(m + 2 < max q (r + 1) + 2) by omega,
          show ¬(m + 1 < choice.length) by omega]
  · rintro ⟨j, hj, k, hk, idx, hidx, v, hv, s, rfl⟩
    let head (b : Bool) :=
      [sdApMatch, sdLitAp j] ++ (if b then [sdApSign] else []) ++
        (if k = r then [sdApLast] else []) ++ (if k = r + 1 then [sdApDone] else [])
    let choice : List (List ℕ) :=
      head s ::
        (List.range (max q (r + 1))).map fun m ↦
          (if m < q ∧ idx.testBit m then [sdApIdx] else []) ++
          (if m < r ∧ v.testBit m then [sdApBit] else []) ++
          (if k ≤ r ∧ m = k then [sdApStep] else [])
    refine ⟨[head false, head true] ::
        (List.range (max q (r + 1))).map (fun m ↦
          let st := if k ≤ r ∧ m = k then [sdApStep] else []
          let idxOpts : List (List ℕ) := if m < q then [[], [sdApIdx]] else [[]]
          let bitOpts : List (List ℕ) := if m < r then [[], [sdApBit]] else [[]]
          idxOpts.flatMap fun ib ↦ bitOpts.map fun vb ↦ ib ++ vb ++ st),
      ?_, choice, by simp [choice], fun i hi ↦ ?_, ?_⟩
    · simp only [matchLayered, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨j, hj, k, by omega, rfl⟩
    · simp only [List.length_cons, List.length_map, List.length_range] at hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [choice]; omega), Option.getD_some]
      cases i with
      | zero => cases s <;> simp [choice]
      | succ m =>
        simp only [choice, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.mem_flatMap, List.mem_map]
        refine ⟨if m < q ∧ idx.testBit m then [sdApIdx] else [], ?_,
          if m < r ∧ v.testBit m then [sdApBit] else [], ?_, rfl⟩
        · by_cases hq : m < q
          · cases idx.testBit m <;> simp [hq]
          · simp [hq]
        · by_cases hr : m < r
          · cases v.testBit m <;> simp [hr]
          · simp [hr]
    · funext n; ext a
      simp only [traceOfLayerChoice_apply, sdMatchTrace]
      rcases n with _ | _ | t
      · simp
      · simp [choice, head]
      · by_cases ht' : t < max q (r + 1)
        · simp [choice, show t + 1 < max q (r + 1) + 1 by omega,
            show 2 ≤ t + 2 ∧ t + 2 < max q (r + 1) + 2 by omega]
        · simp [choice, show ¬(t + 2 < max q (r + 1) + 2) by omega,
            show ¬(t + 1 < max q (r + 1) + 1) by omega]

/-- Canonical witness-block mask trace `blockTrace(b)` for Section 6. -/
@[expose]
def sdBlockTrace (r b : ℕ) (spec : List (Bool × Bool)) : Trace :=
  fun n ↦
    if n = 1 then
      { a | a ∈ sdApBlock :: (if b = 0 then [sdApBlockIdx] else []) }
    else if 2 ≤ n ∧ n < max (b + 1) (r + 1) + 1 then
      let m := n - 2
      let p := spec.getD m (false, false)
      { a | a ∈ (if m + 1 = b then [sdApBlockIdx] else []) ++
          (if m < r ∧ p.1 then [sdApMask] else []) ++
          (if m < r ∧ p.2 then [sdApBit] else []) }
    else ∅

/-- Pointwise evaluation of `sdBlockTrace`. -/
theorem sdBlockTrace_apply (r b : ℕ) (spec : List (Bool × Bool)) (n : ℕ) :
    sdBlockTrace r b spec n =
      if n = 1 then
        { a | a ∈ sdApBlock :: (if b = 0 then [sdApBlockIdx] else []) }
      else if 2 ≤ n ∧ n < max (b + 1) (r + 1) + 1 then
        let m := n - 2
        let p := spec.getD m (false, false)
        { a | a ∈ (if m + 1 = b then [sdApBlockIdx] else []) ++
            (if m < r ∧ p.1 then [sdApMask] else []) ++
            (if m < r ∧ p.2 then [sdApBit] else []) }
      else ∅ := rfl

/-- Linear layered DAGs for witness-block mask specifications `specs`. -/
@[expose]
def blockLayered (r : ℕ) (specs : List (List (Bool × Bool))) : List LayeredDAG :=
  (List.range specs.length).map fun b ↦
    let spec := specs.getD b []
    [sdApBlock :: (if b = 0 then [sdApBlockIdx] else [])] ::
      (List.range (max (b + 1) (r + 1) - 1)).map fun m ↦
        let p := spec.getD m (false, false)
        [(if m + 1 = b then [sdApBlockIdx] else []) ++
          (if m < r ∧ p.1 then [sdApMask] else []) ++
          (if m < r ∧ p.2 then [sdApBit] else [])]

theorem blockLayered_wellFormed (r : ℕ) (specs : List (List (Bool × Bool))) :
    ∀ D ∈ blockLayered r specs, D.WellFormed := by
  intro D hD
  simp only [blockLayered, List.mem_map, List.mem_range] at hD
  rcases hD with ⟨b, _, rfl⟩
  refine ⟨List.cons_ne_nil _ _, fun L hL ↦ ?_⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hL
  rcases hL with rfl | ⟨_, _, rfl⟩ <;> simp

theorem mem_blockLayered_traces_iff (r : ℕ) (specs : List (List (Bool × Bool))) (t : Trace) :
    (∃ D ∈ blockLayered r specs, t ∈ LayeredDAG.traces D) ↔
      ∃ (b : ℕ) (hb : b < specs.length), t = sdBlockTrace r b specs[b] := by
  constructor
  · rintro ⟨D, hD, ht⟩
    simp only [blockLayered, List.mem_map, List.mem_range] at hD
    rcases hD with ⟨b, hb, rfl⟩
    have hgetD : specs.getD b [] = specs[b]'hb := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    set spec := specs[b]'hb
    let len := max (b + 1) (r + 1) - 1
    let ls : List (List ℕ) :=
      (sdApBlock :: (if b = 0 then [sdApBlockIdx] else [])) ::
        (List.range len).map fun m ↦
          let p := spec.getD m (false, false)
          (if m + 1 = b then [sdApBlockIdx] else []) ++
            (if m < r ∧ p.1 then [sdApMask] else []) ++
            (if m < r ∧ p.2 then [sdApBit] else [])
    have hD_eq : [sdApBlock :: (if b = 0 then [sdApBlockIdx] else [])] ::
        (List.range len).map (fun m ↦
          let p := (specs.getD b []).getD m (false, false)
          [(if m + 1 = b then [sdApBlockIdx] else []) ++
            (if m < r ∧ p.1 then [sdApMask] else []) ++
            (if m < r ∧ p.2 then [sdApBit] else [])]) = ls.map fun l ↦ [l] := by
      rw [hgetD]; simp [ls, len, spec]
    rw [hD_eq, mem_linear_layered_traces_iff] at ht
    refine ⟨b, hb, ?_⟩
    rw [ht]
    funext n; ext a
    simp only [traceOfLayerChoice_apply, sdBlockTrace]
    rcases n with _ | _ | t
    · simp
    · simp [ls]
    · have hlen_eq : len = max b r := by dsimp [len]; omega
      by_cases ht' : t < len
      · have hlt : t < b ∨ t < r := by omega
        simp [ls, spec, show t + 1 < len + 1 by omega, hlt]
      · have hge : ¬(t < b ∨ t < r) := by omega
        simp [ls, show ¬(t + 1 < len + 1) by omega, hge]
  · rintro ⟨b, hb, rfl⟩
    have hgetD : specs.getD b [] = specs[b]'hb := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    set spec := specs[b]'hb
    let len := max (b + 1) (r + 1) - 1
    let ls : List (List ℕ) :=
      (sdApBlock :: (if b = 0 then [sdApBlockIdx] else [])) ::
        (List.range len).map fun m ↦
          let p := spec.getD m (false, false)
          (if m + 1 = b then [sdApBlockIdx] else []) ++
            (if m < r ∧ p.1 then [sdApMask] else []) ++
            (if m < r ∧ p.2 then [sdApBit] else [])
    refine ⟨ls.map fun l ↦ [l], ?_, ?_⟩
    · simp only [blockLayered, List.mem_map, List.mem_range]
      exact ⟨b, hb, by rw [hgetD]; simp [ls, len, spec]⟩
    · rw [mem_linear_layered_traces_iff]
      funext n; ext a
      simp only [traceOfLayerChoice_apply, sdBlockTrace]
      rcases n with _ | _ | t
      · simp
      · simp [ls]
      · have hlen_eq : len = max b r := by dsimp [len]; omega
        by_cases ht' : t < len
        · have hlt : t < b ∨ t < r := by omega
          simp [ls, spec, show t + 1 < len + 1 by omega, hlt]
        · have hge : ¬(t < b ∨ t < r) := by omega
          simp [ls, show ¬(t + 1 < len + 1) by omega, hge]

/-! ### Complete Succinct-Decoder Acyclic Kripke Structure -/

/-- List of all layered DAG components of `succinctDAG`. -/
@[expose]
def succinctDAGLayers (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) (withMatch : Bool)
    (blocks : List (List (Bool × Bool))) : List LayeredDAG :=
  let W := wireWidth q code.1.length
  [varLayered r] ++
  evalLayered q W code.1 ++
  gateLayered q W code.1 ++
  outMapLayered r W code.2 ++
  (if withMatch then matchLayered q r else []) ++
  blockLayered r blocks

/-- Acyclic Kripke structure encoding a succinct 3-CNF decoder circuit `(gates, outputs)` with
`q` input bits, `r` variable bits, optional literal-matching gadget (`withMatch`), and optional
witness-block masks (`blocks`). -/
@[expose]
def succinctDAG (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) (withMatch : Bool)
    (blocks : List (List (Bool × Bool))) : KripkeStructure :=
  assembleLayeredDAG (succinctDAGLayers q r code withMatch blocks)

/-- `succinctDAG` is always acyclic. -/
theorem succinctDAG_isAcyclic (q r : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (withMatch : Bool) (blocks : List (List (Bool × Bool))) :
    (succinctDAG q r code withMatch blocks).IsAcyclic := by
  apply assembleLayeredDAG_isAcyclic
  · simp [succinctDAGLayers]
  · intro D hD
    simp only [succinctDAGLayers, List.mem_append, List.mem_singleton] at hD
    rcases hD with (((((rfl | h) | h) | h) | h) | h)
    · exact varLayered_wellFormed r
    · exact evalLayered_wellFormed _ _ _ _ h
    · exact gateLayered_wellFormed _ _ _ _ h
    · exact outMapLayered_wellFormed _ _ _ _ h
    · split_ifs at h
      · exact matchLayered_wellFormed _ _ _ h
      · cases h
    · exact blockLayered_wellFormed _ _ _ h

/-- Exact trace-set characterization of `succinctDAG`. -/
theorem mem_traces_succinctDAG_iff (q r : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (withMatch : Bool) (blocks : List (List (Bool × Bool))) (t : Trace) :
    t ∈ (succinctDAG q r code withMatch blocks).traces ↔
      (∃ v < 2 ^ r, ∃ s : Bool, t = sdVarTrace r v s) ∨
      (∃ idx < 2 ^ q, ∃ w < q + code.1.length, ∃ val : Bool,
        t = sdEvalTrace q (wireWidth q code.1.length) idx w val
          (evalIsInit q code.1 idx w val)) ∨
      (∃ (g : ℕ) (hg : g < code.1.length),
        t = sdGateTrace q (wireWidth q code.1.length) g code.1[g]) ∨
      (∃ j < 3, ∃ m ≤ r,
        t = sdOutMapTrace r (wireWidth q code.1.length) j m (code.2.getD (j * (r + 1) + m) 0)) ∨
      (withMatch = true ∧ ∃ j < 3, ∃ k ≤ r + 1, ∃ idx < 2 ^ q, ∃ v < 2 ^ r, ∃ s : Bool,
        t = sdMatchTrace q r j k idx v s) ∨
      (∃ (b : ℕ) (hb : b < blocks.length), t = sdBlockTrace r b blocks[b]) := by
  rw [succinctDAG, assembleLayeredDAG_traces]
  · simp only [Set.mem_iUnion, exists_prop, succinctDAGLayers, List.mem_append, List.mem_singleton]
    have hmatch : (∃ D ∈ (if withMatch = true then matchLayered q r else []),
        t ∈ LayeredDAG.traces D) ↔
        withMatch = true ∧ ∃ j < 3, ∃ k ≤ r + 1, ∃ idx < 2 ^ q, ∃ v < 2 ^ r, ∃ s : Bool,
          t = sdMatchTrace q r j k idx v s := by
      cases withMatch
      · simp
      · simp [mem_matchLayered_traces_iff]
    rw [← mem_varLayered_traces_iff r t, ← mem_evalLayered_traces_iff q _ code.1 t,
      ← mem_gateLayered_traces_iff q _ code.1 t, ← mem_outMapLayered_traces_iff r _ code.2 t,
      ← hmatch, ← mem_blockLayered_traces_iff r blocks t]
    constructor
    · rintro ⟨D, (((((rfl | h) | h) | h) | h) | h), ht⟩
      · exact Or.inl ht
      · exact Or.inr (Or.inl ⟨D, h, ht⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨D, h, ht⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨D, h, ht⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, h, ht⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨D, h, ht⟩))))
    · rintro (h | ⟨D, h, ht⟩ | ⟨D, h, ht⟩ | ⟨D, h, ht⟩ | ⟨D, h, ht⟩ | ⟨D, h, ht⟩)
      · exact ⟨varLayered r, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))), h⟩
      · exact ⟨D, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))), ht⟩
      · exact ⟨D, Or.inl (Or.inl (Or.inl (Or.inr h))), ht⟩
      · exact ⟨D, Or.inl (Or.inl (Or.inr h)), ht⟩
      · exact ⟨D, Or.inl (Or.inr h), ht⟩
      · exact ⟨D, Or.inr h, ht⟩
  · intro D hD
    simp only [succinctDAGLayers, List.mem_append, List.mem_singleton] at hD
    rcases hD with (((((rfl | h) | h) | h) | h) | h)
    · exact varLayered_wellFormed r
    · exact evalLayered_wellFormed _ _ _ _ h
    · exact gateLayered_wellFormed _ _ _ _ h
    · exact outMapLayered_wellFormed _ _ _ _ h
    · split_ifs at h
      · exact matchLayered_wellFormed _ _ _ h
      · cases h
    · exact blockLayered_wellFormed _ _ _ h

end Papers.arxiv_2601_12361
