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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2601_12361.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Generic Layered Acyclic Kripke Structure Assembly (Sections 4 & 6)

This module provides a reusable layered-DAG builder `assembleLayeredDAG` that glues a list of
`LayeredDAG = List (List (List ℕ))` components around a common root `0` (label `[]`) and a shared
empty sink `1` (label `[]`, self-loop `(1, 1)`), together with atomic proposition constants for the
succinct 3-CNF decoder gadgets in Sections 4 and 6.

## Main definitions

* `sdApVar` .. `sdApLast`, `sdLitAp`: atomic proposition constants for succinct-decoder DAGs.
* `LayeredDAG`, `encLayeredDAG`, `LayeredDAG.WellFormed`, `traceOfLayerChoice`,
  `LayeredDAG.traces`: layered DAG representation and trace-set semantics.
* `layerStart`, `layeredDAGEdges`, `dagStart`, `assembleLayeredDAG`: assembly into an acyclic
  `KripkeStructure`.

## Main results

* `assembleLayeredDAG_isAcyclic`: every nonempty assembly of well-formed layered DAGs is acyclic.
* `assembleLayeredDAG_traces`: the trace set of an assembly is the union of the component trace
  sets.
* `computableInPolyTime_assembleLayeredDAG`: polynomial-time computability of `assembleLayeredDAG`.
* `nat_ofBits_testBit`: constructive existence of `v < 2 ^ len` with prescribed low `len` bits.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Turing MultiTapeTM

/-! ### Atomic Proposition Vocabulary -/

/-- Atomic proposition identifying variable-literal traces `varTrace(v, s)`. -/
@[expose] def sdApVar : ℕ := 0
/-- Atomic proposition identifying wire-evaluation traces `evalTrace(idx, w, val)`. -/
@[expose] def sdApEval : ℕ := 1
/-- Atomic proposition identifying gate-descriptor traces `gateTrace(g)`. -/
@[expose] def sdApGate : ℕ := 2
/-- Atomic proposition identifying output-mapping traces `outMapTrace(j, m)`. -/
@[expose] def sdApOutMap : ℕ := 3
/-- Atomic proposition identifying literal-matching traces `matchTrace(idx, j, v, s, k)`. -/
@[expose] def sdApMatch : ℕ := 4
/-- Atomic proposition identifying witness-block mask traces `blockTrace(b)`. -/
@[expose] def sdApBlock : ℕ := 5
/-- Atomic proposition encoding bits of variable index `v` (at steps `2 .. r + 1`). -/
@[expose] def sdApBit : ℕ := 6
/-- Atomic proposition encoding literal sign `s` (at step `1`). -/
@[expose] def sdApSign : ℕ := 7
/-- Atomic proposition encoding bits of clause index `idx` (at steps `2 .. q + 1`). -/
@[expose] def sdApIdx : ℕ := 8
/-- Atomic proposition encoding bits of wire identifier `w + 1` (at steps `2 .. W + 1`). -/
@[expose] def sdApWire : ℕ := 9
/-- Atomic proposition encoding wire Boolean value `val` (at step `1`). -/
@[expose] def sdApVal : ℕ := 10
/-- Atomic proposition marking pre-initialized input/constant `evalTrace`s (at step `1`). -/
@[expose] def sdApInit : ℕ := 11
/-- Atomic proposition encoding gate output wire `q + g + 1` (at steps `2 .. W + 1`). -/
@[expose] def sdApOut : ℕ := 12
/-- Atomic proposition encoding gate first input wire `a + 1` (at steps `2 .. W + 1`). -/
@[expose] def sdApIn1 : ℕ := 13
/-- Atomic proposition encoding gate second input wire `b + 1` (at steps `2 .. W + 1`). -/
@[expose] def sdApIn2 : ℕ := 14
/-- Atomic proposition marking `Op.not` gates (at step `1`). -/
@[expose] def sdApNot : ℕ := 15
/-- Atomic proposition marking `Op.and` gates (at step `1`). -/
@[expose] def sdApAnd : ℕ := 16
/-- Atomic proposition marking `Op.or` gates (at step `1`). -/
@[expose] def sdApOr : ℕ := 17
/-- Atomic proposition marking literal slot `0` (at step `1`). -/
@[expose] def sdApLit0 : ℕ := 18
/-- Atomic proposition marking literal slot `1` (at step `1`). -/
@[expose] def sdApLit1 : ℕ := 19
/-- Atomic proposition marking literal slot `2` (at step `1`). -/
@[expose] def sdApLit2 : ℕ := 20
/-- Atomic proposition marking bit position `m < r` on `outMapTrace(j, m)` (at step `2 + m`). -/
@[expose] def sdApPos : ℕ := 21
/-- Atomic proposition marking the sign output on `outMapTrace(j, r)` (at step `1`). -/
@[expose] def sdApSignMap : ℕ := 22
/-- Atomic proposition marking progress `k ≤ r` on `matchTrace` (at step `2 + k`). -/
@[expose] def sdApStep : ℕ := 23
/-- Atomic proposition marking completed `matchTrace` (`k = r + 1`, at step `1`). -/
@[expose] def sdApDone : ℕ := 24
/-- Atomic proposition marking fixed bit positions on `blockTrace(b)` (at steps `2 .. r + 1`). -/
@[expose] def sdApMask : ℕ := 25
/-- Atomic proposition identifying block index `b` on `blockTrace(b)` (at step `1 + b`). -/
@[expose] def sdApBlockIdx : ℕ := 26
/-- Atomic proposition marking `k = r` on `matchTrace` (at step `1`). -/
@[expose] def sdApLast : ℕ := 27

/-- Atomic proposition selecting literal slot `j ∈ {0, 1, 2}`. -/
@[expose]
def sdLitAp (j : ℕ) : ℕ :=
  if j = 0 then sdApLit0 else if j = 1 then sdApLit1 else sdApLit2

/-- Value of `sdApVar`. -/
theorem sdApVar_eq : sdApVar = 0 := rfl
/-- Value of `sdApEval`. -/
theorem sdApEval_eq : sdApEval = 1 := rfl
/-- Value of `sdApOutMap`. -/
theorem sdApOutMap_eq : sdApOutMap = 3 := rfl
/-- Value of `sdApSign`. -/
theorem sdApSign_eq : sdApSign = 7 := rfl
/-- Value of `sdApLit0`. -/
theorem sdApLit0_eq : sdApLit0 = 18 := rfl
/-- Value of `sdApLit1`. -/
theorem sdApLit1_eq : sdApLit1 = 19 := rfl
/-- Value of `sdApLit2`. -/
theorem sdApLit2_eq : sdApLit2 = 20 := rfl
/-- Value of `sdApSignMap`. -/
theorem sdApSignMap_eq : sdApSignMap = 22 := rfl
/-- Evaluation of `sdLitAp`. -/
theorem sdLitAp_eq (j : ℕ) :
    sdLitAp j = if j = 0 then sdApLit0 else if j = 1 then sdApLit1 else sdApLit2 := rfl

/-! ### Bit-Reconstruction Helper -/

/-- Construct `v < 2 ^ len` matching a prescribed bit oracle `f` on positions `< len`. -/
theorem nat_ofBits_testBit (len : ℕ) (f : ℕ → Bool) :
    ∃ v < 2 ^ len, ∀ m < len, v.testBit m = f m := by
  induction len generalizing f with
  | zero => exact ⟨0, by simp, fun m hm ↦ by omega⟩
  | succ len ih =>
    obtain ⟨v, hv, hvf⟩ := ih (fun m ↦ f (m + 1))
    refine ⟨2 * v + (f 0).toNat, ?_, fun m hm ↦ ?_⟩
    · rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega
    · cases m with
      | zero =>
        rw [Nat.testBit_zero]
        cases f 0 <;> simp
      | succ m =>
        rw [Nat.testBit_succ]
        have hdiv : (2 * v + (f 0).toNat) / 2 = v := by
          cases f 0 <;> simp; omega
        rw [hdiv]
        exact hvf m (by omega)

/-! ### Generic Layered DAG Assembly -/

/-- A layered DAG is a list of layers, each layer being a list of state label lists. -/
abbrev LayeredDAG := List (List (List ℕ))

/-- Canonical binary encoding of `LayeredDAG`. -/
abbrev encLayeredDAG : LayeredDAG ↪ List Bool :=
  encList (encList (encList encNat))

/-- A layered DAG is well-formed when it has at least one layer and every layer is nonempty. -/
@[expose]
def LayeredDAG.WellFormed (D : LayeredDAG) : Prop :=
  D ≠ [] ∧ ∀ L ∈ D, L ≠ []

/-- Starting state index of layer `i` within a layered DAG `D` placed at offset `off`. -/
@[expose]
def layerStart (off : ℕ) (D : LayeredDAG) (i : ℕ) : ℕ :=
  off + (D.take i).flatten.length

/-- All transitions of a single layered DAG `D` placed at offset `off` (root `0`, sink `1`). -/
@[expose]
def layeredDAGEdges (off : ℕ) (D : LayeredDAG) : List (ℕ × ℕ) :=
  let rootEdges := (List.range (D.headD []).length).map fun j ↦ (0, off + j)
  let midEdges := (List.range (D.length - 1)).flatMap fun i ↦
    let s1 := layerStart off D i
    let s2 := layerStart off D (i + 1)
    (List.range (D.getD i []).length).flatMap fun u ↦
      (List.range (D.getD (i + 1) []).length).map fun v ↦ (s1 + u, s2 + v)
  let sinkEdges :=
    let sLast := layerStart off D (D.length - 1)
    (List.range (D.getD (D.length - 1) []).length).map fun u ↦ (sLast + u, 1)
  rootEdges ++ midEdges ++ sinkEdges

/-- Starting state offset of the `m`-th layered DAG in `dags` (after root `0` and sink `1`). -/
@[expose]
def dagStart (dags : List LayeredDAG) (m : ℕ) : ℕ :=
  2 + ((dags.take m).flatMap List.flatten).length

/-- Assemble a list of layered DAGs into a single acyclic `KripkeStructure` with root `0`
(label `[]`) and shared empty sink `1` (label `[]`, self-loop `(1, 1)`). -/
@[expose]
def assembleLayeredDAG (dags : List LayeredDAG) : KripkeStructure :=
  let edges := (1, 1) ::
    (List.range dags.length).flatMap fun m ↦
      layeredDAGEdges (dagStart dags m) (dags.getD m [])
  let labels := [[], []] ++ dags.flatMap List.flatten
  ⟨0, edges, labels⟩

/-- Canonical trace generated by a list of step labels (empty at step `0` and past the end). -/
@[expose]
def traceOfLayerChoice (choice : List (List ℕ)) : Trace :=
  fun n ↦
    if n = 0 then ∅
    else if h : n - 1 < choice.length then { a | a ∈ choice[n - 1] }
    else ∅

/-- Pointwise evaluation of `traceOfLayerChoice`. -/
theorem traceOfLayerChoice_apply (choice : List (List ℕ)) (n : ℕ) :
    traceOfLayerChoice choice n =
      if n = 0 then ∅
      else if h : n - 1 < choice.length then { a | a ∈ choice[n - 1] }
      else ∅ := rfl

/-- The set of traces generated by a single layered DAG `D`. -/
@[expose]
def LayeredDAG.traces (D : LayeredDAG) : Set Trace :=
  { t | ∃ choice : List (List ℕ), choice.length = D.length ∧
    (∀ i (hi : i < D.length), choice.getD i [] ∈ D[i]) ∧
    t = traceOfLayerChoice choice }

/-- A linear layered DAG (singleton at every layer) generates a single trace. -/
theorem mem_linear_layered_traces_iff (ls : List (List ℕ)) (t : Trace) :
    t ∈ LayeredDAG.traces (ls.map fun l ↦ [l]) ↔ t = traceOfLayerChoice ls := by
  constructor
  · rintro ⟨choice, hlen, hmem, rfl⟩
    have hce : choice = ls := by
      apply List.ext_getElem (by simpa using hlen)
      intro i hi₁ hi₂
      have hm := hmem i (by simpa using hi₂)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some,
        List.getElem_map, List.mem_singleton] at hm
      exact hm
    rw [hce]
  · rintro rfl
    refine ⟨ls, by simp, fun i hi ↦ ?_, rfl⟩
    simp only [List.length_map] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem list_getD_append_right {α : Type} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem layerStart_succ (off : ℕ) (D : LayeredDAG) {i : ℕ} (hi : i < D.length) :
    layerStart off D (i + 1) = layerStart off D i + D[i].length := by
  simp only [layerStart, List.take_succ_eq_append_getElem hi, List.flatten_append,
    List.flatten_singleton, List.length_append]
  omega

private theorem layerStart_mono {off : ℕ} {D : LayeredDAG} {i j : ℕ} (hij : i ≤ j) :
    layerStart off D i ≤ layerStart off D j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.le_of_lt_succ hlt)).trans ?_
      by_cases hj : j < D.length
      · rw [layerStart_succ off D hj]; omega
      · simp only [layerStart, List.take_of_length_le (by omega : D.length ≤ j),
          List.take_of_length_le (by omega : D.length ≤ j + 1)]
        exact le_rfl

private theorem layerStart_add_lt {off : ℕ} {D : LayeredDAG} {i u : ℕ}
    (hi : i < D.length) (hu : u < D[i].length) :
    layerStart off D i + u < off + D.flatten.length := by
  have h1 : layerStart off D i + u < layerStart off D (i + 1) := by
    rw [layerStart_succ off D hi]; omega
  have h2 : layerStart off D (i + 1) ≤ layerStart off D D.length :=
    layerStart_mono (by omega)
  have h3 : layerStart off D D.length = off + D.flatten.length := by
    simp [layerStart]
  omega

private theorem dagStart_succ (dags : List LayeredDAG) {m : ℕ} (hm : m < dags.length) :
    dagStart dags (m + 1) = dagStart dags m + dags[m].flatten.length := by
  simp only [dagStart, List.take_succ_eq_append_getElem hm, List.flatMap_append,
    List.flatMap_singleton, List.length_append]
  omega

private theorem dagStart_mono {dags : List LayeredDAG} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    dagStart dags m₁ ≤ dagStart dags m₂ := by
  induction m₂ with
  | zero =>
    obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.le_of_lt_succ hlt)).trans ?_
      by_cases hm : m₂ < dags.length
      · rw [dagStart_succ dags hm]; omega
      · simp only [dagStart, List.take_of_length_le (by omega : dags.length ≤ m₂),
          List.take_of_length_le (by omega : dags.length ≤ m₂ + 1)]
        exact le_rfl

private theorem dagStart_add_lt {dags : List LayeredDAG} {m k : ℕ}
    (hm : m < dags.length) (hk : k < dags[m].flatten.length) :
    dagStart dags m + k < (assembleLayeredDAG dags).numStates := by
  have h1 : dagStart dags m + k < dagStart dags (m + 1) := by
    rw [dagStart_succ dags hm]; omega
  have h2 : dagStart dags (m + 1) ≤ dagStart dags dags.length :=
    dagStart_mono (by omega)
  have h3 : dagStart dags dags.length = (assembleLayeredDAG dags).numStates := by
    simp [dagStart, assembleLayeredDAG, KripkeStructure.numStates_eq]; omega
  omega

private theorem list_getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

private theorem getD_flatten_eq {D : LayeredDAG} {i u : ℕ}
    (hi : i < D.length) (hu : u < D[i].length) :
    D.flatten.getD ((D.take i).flatten.length + u) [] = D[i][u] := by
  have hsplit : D = D.take i ++ D[i] :: D.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hfl : D.flatten = (D.take i).flatten ++ (D[i] ++ (D.drop (i + 1)).flatten) := by
    calc D.flatten
        = (D.take i ++ D[i] :: D.drop (i + 1)).flatten := congrArg List.flatten hsplit
      _ = (D.take i).flatten ++ (D[i] ++ (D.drop (i + 1)).flatten) := by
        rw [List.flatten_append, List.flatten_cons]
  rw [hfl, list_getD_append_right _ _ _ (by omega), Nat.add_sub_cancel_left,
    list_getD_append_left hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
    Option.getD_some]

private theorem getD_labels_assemble {dags : List LayeredDAG} {m i u : ℕ}
    (hm : m < dags.length) (hi : i < dags[m].length) (hu : u < dags[m][i].length) :
    (assembleLayeredDAG dags).labels.getD (layerStart (dagStart dags m) dags[m] i + u) [] =
      dags[m][i][u] := by
  have hsplit : dags = dags.take m ++ dags[m] :: dags.drop (m + 1) := by
    rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
  have hfl : dags.flatMap List.flatten =
      (dags.take m).flatMap List.flatten ++
        (dags[m].flatten ++ (dags.drop (m + 1)).flatMap List.flatten) := by
    calc dags.flatMap List.flatten
        = (dags.take m ++ dags[m] :: dags.drop (m + 1)).flatMap List.flatten :=
          congrArg (List.flatMap List.flatten) hsplit
      _ = (dags.take m).flatMap List.flatten ++
            (dags[m].flatten ++ (dags.drop (m + 1)).flatMap List.flatten) := by
        rw [List.flatMap_append, List.flatMap_cons]
  have hlt : (dags[m].take i).flatten.length + u < dags[m].flatten.length := by
    have := layerStart_add_lt (off := 0) hi hu
    simpa [layerStart] using this
  have hidx : layerStart (dagStart dags m) dags[m] i + u =
      2 + (((dags.take m).flatMap List.flatten).length +
        ((dags[m].take i).flatten.length + u)) := by
    simp only [layerStart, dagStart]; omega
  rw [assembleLayeredDAG, hidx, hfl,
    list_getD_append_right (l₁ := [[], []]) _ _ (by simp)]
  have hsub2 : 2 + (((dags.take m).flatMap List.flatten).length +
      ((dags[m].take i).flatten.length + u)) - ([[], []] : List (List ℕ)).length =
      ((dags.take m).flatMap List.flatten).length + ((dags[m].take i).flatten.length + u) := by
    simp
  rw [hsub2, list_getD_append_right _ _ _ (by omega), Nat.add_sub_cancel_left,
    list_getD_append_left hlt]
  exact getD_flatten_eq hi hu

private theorem exists_layer_index_of_lt {D : LayeredDAG} {k : ℕ} (hk : k < D.flatten.length) :
    ∃ i u, ∃ (hi : i < D.length), u < D[i].length ∧ k = (D.take i).flatten.length + u := by
  induction D generalizing k with
  | nil => simp at hk
  | cons L Ds ih =>
    simp only [List.flatten_cons, List.length_append] at hk
    by_cases hL : k < L.length
    · exact ⟨0, k, by simp, hL, by simp⟩
    · obtain ⟨i, u, hi, hu, heq⟩ := ih (k := k - L.length) (by omega)
      refine ⟨i + 1, u, by simp [hi], by simpa using hu, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega

private theorem exists_dag_index_of_lt {dags : List LayeredDAG} {k : ℕ}
    (hk : k < (dags.flatMap List.flatten).length) :
    ∃ m r, ∃ (hm : m < dags.length), r < dags[m].flatten.length ∧
      k = ((dags.take m).flatMap List.flatten).length + r := by
  induction dags generalizing k with
  | nil => simp at hk
  | cons D Ds ih =>
    simp only [List.flatMap_cons, List.length_append] at hk
    by_cases hD : k < D.flatten.length
    · exact ⟨0, k, by simp, hD, by simp⟩
    · obtain ⟨m, r, hm, hr, heq⟩ := ih (k := k - D.flatten.length) (by omega)
      refine ⟨m + 1, r, by simp [hm], by simpa using hr, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

private theorem mem_layeredDAGEdges_iff {off : ℕ} {D : LayeredDAG} (hD : D.WellFormed)
    (e : ℕ × ℕ) :
    e ∈ layeredDAGEdges off D ↔
      (∃ (h0 : 0 < D.length) (j : ℕ), j < D[0].length ∧ e = (0, off + j)) ∨
      (∃ i u v, ∃ (hi : i + 1 < D.length), u < D[i].length ∧ v < D[i + 1].length ∧
        e = (layerStart off D i + u, layerStart off D (i + 1) + v)) ∨
      (∃ u, u < (D[D.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hD.1) (by omega))).length ∧
        e = (layerStart off D (D.length - 1) + u, 1)) := by
  have hpos : 0 < D.length := List.length_pos_of_ne_nil hD.1
  have hhead : D.headD [] = D[0]'hpos := by
    cases D with
    | nil => exact absurd rfl hD.1
    | cons _ _ => rfl
  have hlast : D.getD (D.length - 1) [] = D[D.length - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [layeredDAGEdges, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    hhead, hlast]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | ⟨i, hi, u, hu, v, hv, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨hpos, j, hj, rfl⟩
    · have hi' : i + 1 < D.length := by omega
      have hgi : D.getD i [] = D[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hgi1 : D.getD (i + 1) [] = D[i + 1]'hi' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      rw [hgi] at hu; rw [hgi1] at hv
      exact Or.inr (Or.inl ⟨i, u, v, hi', hu, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
  · rintro (⟨_, j, hj, rfl⟩ | ⟨i, u, v, hi, hu, hv, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
    · refine Or.inl (Or.inr ⟨i, by omega, u, ?_, v, ?_, rfl⟩)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hu
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hv
    · exact Or.inr ⟨u, hu, rfl⟩

/-- Any nonempty list of well-formed layered DAGs assembles into an acyclic Kripke structure. -/
theorem assembleLayeredDAG_isAcyclic {dags : List LayeredDAG} (hne : dags ≠ [])
    (hwf : ∀ D ∈ dags, D.WellFormed) :
    (assembleLayeredDAG dags).IsAcyclic := by
  set K := assembleLayeredDAG dags
  have hN : K.numStates = 2 + (dags.flatMap List.flatten).length := by
    simp [K, assembleLayeredDAG, KripkeStructure.numStates_eq]; omega
  have hedge_class : ∀ e ∈ K.edges,
      e = (1, 1) ∨
      ∃ (m : ℕ) (hm : m < dags.length),
        (∃ (h0 : 0 < dags[m].length) (j : ℕ),
          j < dags[m][0].length ∧ e = (0, dagStart dags m + j)) ∨
        (∃ i u v, ∃ (hi : i + 1 < dags[m].length),
          u < dags[m][i].length ∧ v < dags[m][i + 1].length ∧
          e = (layerStart (dagStart dags m) dags[m] i + u,
            layerStart (dagStart dags m) dags[m] (i + 1) + v)) ∨
        (∃ u, u < (dags[m][dags[m].length - 1]'(Nat.sub_lt
            (List.length_pos_of_ne_nil (hwf _ (List.getElem_mem hm)).1) (by omega))).length ∧
          e = (layerStart (dagStart dags m) dags[m] (dags[m].length - 1) + u, 1)) := by
    intro e he
    simp only [K, assembleLayeredDAG, List.mem_cons, List.mem_flatMap, List.mem_range] at he
    rcases he with rfl | ⟨m, hm, hmE⟩
    · exact Or.inl rfl
    · have hget : dags.getD m [] = dags[m]'hm := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      rw [hget] at hmE
      exact Or.inr ⟨m, hm, (mem_layeredDAGEdges_iff (hwf _ (List.getElem_mem hm)) e).mp hmE⟩
  let rank : ℕ → ℕ := fun s ↦ if s = 1 then K.numStates else s
  have hwfK : K.WellFormed := by
    refine ⟨by simp [K, assembleLayeredDAG, KripkeStructure.numStates_eq],
      fun e he ↦ ?_, fun s hs ↦ ?_⟩
    · rcases hedge_class e he with rfl | ⟨m, hm, hcase⟩
      · omega
      · rcases hcase with ⟨h0, j, hj, rfl⟩ | ⟨i, u, v, hi, hu, hv, rfl⟩ | ⟨u, hu, rfl⟩
        · have hlt := layerStart_add_lt (off := 0) h0 hj
          simp only [layerStart, List.take_zero, List.flatten_nil, List.length_nil,
            Nat.zero_add] at hlt
          exact ⟨by omega, dagStart_add_lt hm hlt⟩
        · have hlt1 := layerStart_add_lt (off := 0) (by omega : i < dags[m].length) hu
          have hlt2 := layerStart_add_lt (off := 0) hi hv
          simp only [layerStart, Nat.zero_add] at hlt1 hlt2 ⊢
          have hs1 : dagStart dags m + ((dags[m].take i).flatten.length + u) < K.numStates :=
            dagStart_add_lt hm hlt1
          have hs2 : dagStart dags m + ((dags[m].take (i + 1)).flatten.length + v) < K.numStates :=
            dagStart_add_lt hm hlt2
          exact ⟨by omega, by omega⟩
        · have hpos := List.length_pos_of_ne_nil (hwf _ (List.getElem_mem hm)).1
          have hlt := layerStart_add_lt (off := 0)
            (by omega : dags[m].length - 1 < dags[m].length) hu
          simp only [layerStart, Nat.zero_add] at hlt ⊢
          have hs1 : dagStart dags m +
              ((dags[m].take (dags[m].length - 1)).flatten.length + u) < K.numStates :=
            dagStart_add_lt hm hlt
          exact ⟨by omega, by omega⟩
    · by_cases hs0 : s = 0
      · subst hs0
        have hm0 : 0 < dags.length := List.length_pos_of_ne_nil hne
        have hwf0 := hwf _ (List.getElem_mem hm0)
        have h0 : 0 < dags[0].length := List.length_pos_of_ne_nil hwf0.1
        have hL0 : 0 < dags[0][0].length :=
          List.length_pos_of_ne_nil (hwf0.2 _ (List.getElem_mem h0))
        refine ⟨dagStart dags 0 + 0, ?_⟩
        simp only [K, assembleLayeredDAG, List.mem_cons, List.mem_flatMap, List.mem_range]
        right
        refine ⟨0, hm0, ?_⟩
        have hget : dags.getD 0 [] = dags[0]'hm0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm0, Option.getD_some]
        rw [hget]
        exact (mem_layeredDAGEdges_iff hwf0 _).mpr (Or.inl ⟨h0, 0, hL0, rfl⟩)
      · by_cases hs1 : s = 1
        · subst hs1
          exact ⟨1, by simp [K, assembleLayeredDAG]⟩
        · have hk : s - 2 < (dags.flatMap List.flatten).length := by omega
          obtain ⟨m, r, hm, hr, hseq⟩ := exists_dag_index_of_lt hk
          obtain ⟨i, u, hi, hu, hreq⟩ := exists_layer_index_of_lt hr
          have hs_eq : s = layerStart (dagStart dags m) dags[m] i + u := by
            simp only [layerStart, dagStart]; omega
          have hwfM := hwf _ (List.getElem_mem hm)
          have hget : dags.getD m [] = dags[m]'hm := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
          by_cases hlast : i + 1 < dags[m].length
          · have hnext : 0 < dags[m][i + 1].length :=
              List.length_pos_of_ne_nil (hwfM.2 _ (List.getElem_mem hlast))
            refine ⟨layerStart (dagStart dags m) dags[m] (i + 1) + 0, ?_⟩
            simp only [K, assembleLayeredDAG, List.mem_cons, List.mem_flatMap, List.mem_range]
            right
            refine ⟨m, hm, ?_⟩
            rw [hget]
            exact (mem_layeredDAGEdges_iff hwfM _).mpr
              (Or.inr (Or.inl ⟨i, u, 0, hlast, hu, hnext, by rw [hs_eq]⟩))
          · have hieq : i = dags[m].length - 1 := by omega
            subst hieq
            refine ⟨1, ?_⟩
            simp only [K, assembleLayeredDAG, List.mem_cons, List.mem_flatMap, List.mem_range]
            right
            refine ⟨m, hm, ?_⟩
            rw [hget]
            exact (mem_layeredDAGEdges_iff hwfM _).mpr (Or.inr (Or.inr ⟨u, hu, by rw [hs_eq]⟩))
  have hrank : ∀ u v, K.StrictEdge u v → rank u < rank v := by
    intro u v ⟨huv, hne⟩
    rcases hedge_class (u, v) huv with heq | ⟨m, hm, hcase⟩
    · cases heq; exact absurd rfl hne
    · have hds : 2 ≤ dagStart dags m := by simp [dagStart]
      rcases hcase with ⟨h0, j, hj, heq⟩ | ⟨i, a, b, hi, ha, hb, heq⟩ | ⟨a, ha, heq⟩
      · cases heq
        simp only [rank, show (0 : ℕ) ≠ 1 by omega, show dagStart dags m + j ≠ 1 by omega,
          ↓reduceIte]
        omega
      · cases heq
        have h1 : layerStart (dagStart dags m) dags[m] i + a <
            layerStart (dagStart dags m) dags[m] (i + 1) := by
          rw [layerStart_succ _ _ (by omega : i < dags[m].length)]; omega
        have hge1 : 2 ≤ layerStart (dagStart dags m) dags[m] i + a := by
          simp only [layerStart]; omega
        simp only [rank, show layerStart (dagStart dags m) dags[m] i + a ≠ 1 by omega,
          show layerStart (dagStart dags m) dags[m] (i + 1) + b ≠ 1 by omega, ↓reduceIte]
        omega
      · cases heq
        have hge1 : 2 ≤ layerStart (dagStart dags m) dags[m] (dags[m].length - 1) + a := by
          simp only [layerStart]; omega
        have hlt : layerStart (dagStart dags m) dags[m] (dags[m].length - 1) + a < K.numStates :=
          (hwfK.2.1 _ huv).1
        simp only [rank,
          show layerStart (dagStart dags m) dags[m] (dags[m].length - 1) + a ≠ 1 by omega,
          ↓reduceIte]
        exact hlt
  refine ⟨hwfK, fun s hcyc ↦ ?_, fun s hloop s' hs' ↦ ?_⟩
  · have hlt : ∀ u v, Relation.TransGen K.StrictEdge u v → rank u < rank v := by
      intro u v h
      induction h with
      | single h1 => exact hrank _ _ h1
      | tail _ h2 ih => exact Nat.lt_trans ih (hrank _ _ h2)
    exact Nat.lt_irrefl _ (hlt s s hcyc)
  · have hs1 : s = 1 := by
      rcases hedge_class (s, s) hloop with heq | ⟨m, hm, hcase⟩
      · exact (Prod.mk.inj heq).1
      · have hds : 2 ≤ dagStart dags m := by simp [dagStart]
        rcases hcase with ⟨_, j, _, heq⟩ | ⟨i, a, b, hi, ha, _, heq⟩ | ⟨a, _, heq⟩
        · have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2; omega
        · have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
          have hlt : layerStart (dagStart dags m) dags[m] i + a <
              layerStart (dagStart dags m) dags[m] (i + 1) := by
            rw [layerStart_succ _ _ (by omega : i < dags[m].length)]; omega
          omega
        · have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
          simp only [layerStart] at h1; omega
    subst hs1
    rcases hedge_class (1, s') hs' with heq | ⟨m, hm, hcase⟩
    · exact (Prod.mk.inj heq).2
    · have hds : 2 ≤ dagStart dags m := by simp [dagStart]
      rcases hcase with ⟨_, _, _, heq⟩ | ⟨i, a, _, _, _, _, heq⟩ | ⟨a, _, heq⟩
      · have h1 := (Prod.mk.inj heq).1; omega
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart] at h1; omega
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart] at h1; omega

/-- Exact trace-set characterization of `assembleLayeredDAG`: the traces of an assembly of
well-formed layered DAGs are precisely the union of the trace sets of the component DAGs. -/
theorem assembleLayeredDAG_traces {dags : List LayeredDAG} (hwf : ∀ D ∈ dags, D.WellFormed) :
    (assembleLayeredDAG dags).traces = ⋃ D ∈ dags, LayeredDAG.traces D := by
  set K := assembleLayeredDAG dags
  ext t
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h01 := hp.2 0
    rw [hp.1] at h01
    simp only [K, KripkeStructure.hasEdge_iff, assembleLayeredDAG, List.mem_cons, List.mem_flatMap,
      List.mem_range] at h01
    rcases h01 with heq | ⟨m, hm, hmE⟩
    · cases heq
    have hwfM := hwf _ (List.getElem_mem hm)
    have hgetM : dags.getD m [] = dags[m]'hm := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    rw [hgetM] at hmE
    have h0_pos : 0 < dags[m].length := List.length_pos_of_ne_nil hwfM.1
    have hp1 : ∃ u₀, u₀ < dags[m][0].length ∧
        p 1 = layerStart (dagStart dags m) dags[m] 0 + u₀ := by
      rcases (mem_layeredDAGEdges_iff hwfM _).mp hmE with ⟨_, j, hj, heq⟩ |
        ⟨i, u, _, _, _, _, heq⟩ | ⟨u, _, heq⟩
      · exact ⟨j, hj, by simp [layerStart, (Prod.mk.inj heq).2]⟩
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart, dagStart] at h1; omega
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart, dagStart] at h1; omega
    have hblock_step : ∀ (i u v : ℕ) (hi : i < dags[m].length), u < dags[m][i].length →
        K.HasEdge (layerStart (dagStart dags m) dags[m] i + u) v →
        (∃ (hi1 : i + 1 < dags[m].length) (w : ℕ), w < dags[m][i + 1].length ∧
          v = layerStart (dagStart dags m) dags[m] (i + 1) + w) ∨
        (i = dags[m].length - 1 ∧ v = 1) := by
      intro i u v hi hu he
      simp only [K, KripkeStructure.hasEdge_iff, assembleLayeredDAG, List.mem_cons,
        List.mem_flatMap, List.mem_range] at he
      rcases he with heq | ⟨m', hm', hm'E⟩
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart, dagStart] at h1; omega
      have hwfM' := hwf _ (List.getElem_mem hm')
      have hgetM' : dags.getD m' [] = dags[m']'hm' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
      rw [hgetM'] at hm'E
      have hloc_lo : dagStart dags m ≤ layerStart (dagStart dags m) dags[m] i + u := by
        simp only [layerStart]; omega
      have hloc_hi : layerStart (dagStart dags m) dags[m] i + u < dagStart dags (m + 1) := by
        rw [dagStart_succ dags hm]
        exact layerStart_add_lt hi hu
      have hm_eq : ∀ {i' u' : ℕ} (hi' : i' < dags[m'].length) (hu' : u' < dags[m'][i'].length),
          layerStart (dagStart dags m) dags[m] i + u =
            layerStart (dagStart dags m') dags[m'] i' + u' → m' = m := by
        intro i' u' hi' hu' heq
        have hlo' : dagStart dags m' ≤ layerStart (dagStart dags m') dags[m'] i' + u' := by
          simp only [layerStart]; omega
        have hhi' : layerStart (dagStart dags m') dags[m'] i' + u' < dagStart dags (m' + 1) := by
          rw [dagStart_succ dags hm']
          exact layerStart_add_lt hi' hu'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := dagStart_mono (dags := dags) (show m' + 1 ≤ m by omega)
          omega
        · have hle := dagStart_mono (dags := dags) (show m + 1 ≤ m' by omega)
          omega
      have hlayer_eq : ∀ {i' u' : ℕ} (hi' : i' < dags[m].length) (hu' : u' < dags[m][i'].length),
          layerStart (dagStart dags m) dags[m] i + u =
            layerStart (dagStart dags m) dags[m] i' + u' → i' = i := by
        intro i' u' hi' hu' heq
        have h1 : layerStart (dagStart dags m) dags[m] i + u <
            layerStart (dagStart dags m) dags[m] (i + 1) := by
          rw [layerStart_succ _ _ hi]; omega
        have h2 : layerStart (dagStart dags m) dags[m] i' + u' <
            layerStart (dagStart dags m) dags[m] (i' + 1) := by
          rw [layerStart_succ _ _ hi']; omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := layerStart_mono (off := dagStart dags m) (D := dags[m])
            (show i' + 1 ≤ i by omega)
          omega
        · have hle := layerStart_mono (off := dagStart dags m) (D := dags[m])
            (show i + 1 ≤ i' by omega)
          omega
      rcases (mem_layeredDAGEdges_iff hwfM' _).mp hm'E with ⟨_, _, _, heq⟩ |
        ⟨i', a, b, hi', ha, hb, heq⟩ | ⟨a, ha, heq⟩
      · have h1 := (Prod.mk.inj heq).1; simp only [layerStart, dagStart] at h1; omega
      · have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hmm : m' = m := hm_eq (by omega) ha h1
        subst hmm
        have hii : i' = i := hlayer_eq (by omega) ha h1
        subst hii
        exact Or.inl ⟨hi', b, hb, h2⟩
      · have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        have hpos' : 0 < dags[m'].length := List.length_pos_of_ne_nil hwfM'.1
        obtain rfl : m' = m := hm_eq (by omega) ha h1
        have hii : dags[m'].length - 1 = i := hlayer_eq (by omega) ha h1
        exact Or.inr ⟨hii.symm, h2⟩
    have hlayer_pos : ∀ i (hi : i < dags[m].length),
        ∃ u, u < dags[m][i].length ∧ p (i + 1) = layerStart (dagStart dags m) dags[m] i + u := by
      intro i
      induction i with
      | zero => intro _; exact hp1
      | succ i ih =>
        intro hi
        obtain ⟨u, hu, hpi⟩ := ih (by omega)
        have hstep := hp.2 (i + 1)
        rw [hpi] at hstep
        rcases hblock_step i u (p (i + 2)) (by omega) hu hstep with
          ⟨_, w, hw, hpi2⟩ | ⟨heq, _⟩
        · exact ⟨w, hw, hpi2⟩
        · omega
    have hsink : ∀ n, dags[m].length < n → p n = 1 := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = dags[m].length + 1 + k := ⟨n - (dags[m].length + 1), by omega⟩
      induction k with
      | zero =>
        obtain ⟨u, hu, hlast⟩ := hlayer_pos (dags[m].length - 1) (by omega)
        have hstep : K.HasEdge (p ((dags[m].length - 1) + 1)) (p (dags[m].length + 1)) := by
          have h := hp.2 dags[m].length
          rwa [show (dags[m].length - 1) + 1 = dags[m].length by omega]
        rw [hlast] at hstep
        rcases hblock_step (dags[m].length - 1) u (p (dags[m].length + 1)) (by omega) hu hstep
          with ⟨hi1, _⟩ | ⟨_, hv⟩
        · omega
        · simpa [Nat.add_zero] using hv
      | succ k ih =>
        have h1 := ih (by omega)
        have hstep := hp.2 (dags[m].length + 1 + k)
        rw [h1] at hstep
        have hAcyc := assembleLayeredDAG_isAcyclic (List.ne_nil_of_length_pos (by omega)) hwf
        exact hAcyc.2.2 1 (by simp [assembleLayeredDAG]) _ hstep
    refine ⟨dags[m], List.getElem_mem hm,
      (List.range dags[m].length).map fun i ↦ K.labels.getD (p (i + 1)) [],
      by simp, fun i hi ↦ ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hi] : i < ((List.range dags[m].length).map _).length),
        Option.getD_some, List.getElem_map, List.getElem_range]
      obtain ⟨u, hu, hpi⟩ := hlayer_pos i hi
      rw [hpi, getD_labels_assemble hm hi hu]
      exact List.getElem_mem hu
    · funext n
      ext a
      simp only [KripkeStructure.mem_traceOfPath_iff, traceOfLayerChoice]
      cases n with
      | zero => simp [hp.1, K, assembleLayeredDAG]
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.length_map,
          List.length_range]
        split_ifs with hlt
        · simp
        · have h1 := hsink (n + 1) (by omega)
          simp [h1, K, assembleLayeredDAG]
  · rintro ⟨D, hD, choice, hlen, hmem, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hD
    have hwfM := hwf _ (List.getElem_mem hm)
    have hgetM : dags.getD m [] = dags[m]'hm := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    classical
    have hex : ∀ i (hi : i < dags[m].length), ∃ u, ∃ (hu : u < dags[m][i].length),
        dags[m][i][u] = choice.getD i [] := fun i hi ↦
      List.getElem_of_mem (hmem i hi)
    let pick (i : ℕ) : ℕ := if hi : i < dags[m].length then (hex i hi).choose else 0
    have hpick_lt : ∀ i (hi : i < dags[m].length), pick i < dags[m][i].length := fun i hi ↦ by
      simp only [pick, hi, ↓reduceDIte]
      exact (hex i hi).choose_spec.choose
    have hpick_eq : ∀ i (hi : i < dags[m].length),
        dags[m][i][pick i]'(hpick_lt i hi) = choice.getD i [] := fun i hi ↦ by
      simp only [pick, hi, ↓reduceDIte]
      exact (hex i hi).choose_spec.choose_spec
    let p : ℕ → ℕ := fun n ↦
      if n = 0 then 0
      else if n - 1 < dags[m].length then
        layerStart (dagStart dags m) dags[m] (n - 1) + pick (n - 1)
      else 1
    refine ⟨p, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · cases i with
      | zero =>
        have h0 : 0 < dags[m].length := List.length_pos_of_ne_nil hwfM.1
        simp only [p, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self, h0,
          K, KripkeStructure.hasEdge_iff, assembleLayeredDAG, List.mem_cons, List.mem_flatMap,
          List.mem_range]
        right
        refine ⟨m, hm, ?_⟩
        rw [hgetM]
        exact (mem_layeredDAGEdges_iff hwfM _).mpr
          (Or.inl ⟨h0, pick 0, hpick_lt 0 h0, by simp [layerStart]⟩)
      | succ i =>
        by_cases hi1 : i + 1 < dags[m].length
        · simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            show i < dags[m].length by omega, hi1, K, KripkeStructure.hasEdge_iff,
            assembleLayeredDAG, List.mem_cons, List.mem_flatMap, List.mem_range]
          right
          refine ⟨m, hm, ?_⟩
          rw [hgetM]
          exact (mem_layeredDAGEdges_iff hwfM _).mpr
            (Or.inr (Or.inl ⟨i, pick i, pick (i + 1), hi1, hpick_lt i (by omega),
              hpick_lt (i + 1) hi1, rfl⟩))
        · by_cases hi : i < dags[m].length
          · have hieq : i = dags[m].length - 1 := by omega
            simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hi, hi1,
              K, KripkeStructure.hasEdge_iff, assembleLayeredDAG, List.mem_cons, List.mem_flatMap,
              List.mem_range]
            right
            refine ⟨m, hm, ?_⟩
            rw [hgetM]
            exact (mem_layeredDAGEdges_iff hwfM _).mpr
              (Or.inr (Or.inr ⟨pick i, by simpa [hieq] using hpick_lt i hi, by rw [hieq]⟩))
          · simp [p, hi, hi1, K, KripkeStructure.hasEdge_iff, assembleLayeredDAG]
    · funext n
      ext a
      simp only [KripkeStructure.mem_traceOfPath_iff, traceOfLayerChoice]
      cases n with
      | zero => simp [p, K, assembleLayeredDAG]
      | succ n =>
        simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlen]
        split_ifs with hlt
        · rw [getD_labels_assemble hm hlt (hpick_lt n hlt), hpick_eq n hlt,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rfl
        · simp [K, assembleLayeredDAG]

private theorem computableInPolyTime_layerStart :
    ComputableInPolyTime (fun p : (ℕ × LayeredDAG) × ℕ ↦ layerStart p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encLayeredDAG) encUnary) encNat := by
  have hP := ComputableInPolyTime.fst (encPair encNat encLayeredDAG) encUnary
  have hI := ComputableInPolyTime.snd (encPair encNat encLayeredDAG) encUnary
  have hOff := (ComputableInPolyTime.fst encNat encLayeredDAG).comp hP
  have hD := (ComputableInPolyTime.snd encNat encLayeredDAG).comp hP
  have hTake := ComputableInPolyTime.listTakeWithInput hD hI
  have hFlat := (ComputableInPolyTime.flatten (encList encNat)).comp hTake
  have hLen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList encNat)).comp hFlat)
  exact (ComputableInPolyTime.binary_add' hOff hLen).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_layeredDAGEdges :
    ComputableInPolyTime (fun p : ℕ × LayeredDAG ↦ layeredDAGEdges p.1 p.2)
      (encPair encNat encLayeredDAG) (encList (encPair encNat encNat)) := by
  have hOff := ComputableInPolyTime.fst encNat encLayeredDAG
  have hD := ComputableInPolyTime.snd encNat encLayeredDAG
  have hDlen := (ComputableInPolyTime.length_list (encList (encList encNat))).comp hD
  have hRoot : ComputableInPolyTime
      (fun p : ℕ × LayeredDAG ↦ (List.range (p.2.headD []).length).map fun j ↦ (0, p.1 + j))
      (encPair encNat encLayeredDAG) (encList (encPair encNat encNat)) := by
    have hHead := (ComputableInPolyTime.headD (encA := encList (encList encNat)) []).comp hD
    have hR := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hHead)
    refine ComputableInPolyTime.mapWithInput hR ?_
    have hP := ComputableInPolyTime.fst (encPair encNat encLayeredDAG) encUnary
    have hJB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encNat encLayeredDAG) encUnary)
    exact (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.binary_add' (hOff.comp hP) hJB)
  have hMid : ComputableInPolyTime
      (fun p : ℕ × LayeredDAG ↦
        (List.range (p.2.length - 1)).flatMap fun i ↦
          let s1 := layerStart p.1 p.2 i
          let s2 := layerStart p.1 p.2 (i + 1)
          (List.range (p.2.getD i []).length).flatMap fun u ↦
            (List.range (p.2.getD (i + 1) []).length).map fun v ↦ (s1 + u, s2 + v))
      (encPair encNat encLayeredDAG) (encList (encPair encNat encNat)) := by
    have hR := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_sub' hDlen (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.flatMapWithInput hR ?_
    have hP := ComputableInPolyTime.fst (encPair encNat encLayeredDAG) encUnary
    have hI := ComputableInPolyTime.snd (encPair encNat encLayeredDAG) encUnary
    have hI1 := ComputableInPolyTime.unary_add' hI (ComputableInPolyTime.const 1)
    have hS1 := computableInPolyTime_layerStart.comp (hP.prod hI)
    have hS2 := computableInPolyTime_layerStart.comp (hP.prod hI1)
    have hLi := ComputableInPolyTime.listGetDWithInput (hD.comp hP) hI []
    have hLi1 := ComputableInPolyTime.listGetDWithInput (hD.comp hP) hI1 []
    have hRu := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hLi)
    refine ComputableInPolyTime.flatMapWithInput hRu ?_
    have hQ := ComputableInPolyTime.fst (encPair (encPair encNat encLayeredDAG) encUnary) encUnary
    have hU := ComputableInPolyTime.snd (encPair (encPair encNat encLayeredDAG) encUnary) encUnary
    have hUB := ComputableInPolyTime.unary_to_binary.comp hU
    have hRv := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp (hLi1.comp hQ))
    refine ComputableInPolyTime.mapWithInput hRv ?_
    have hQ2 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encNat encLayeredDAG) encUnary) encUnary) encUnary
    have hVB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd
        (encPair (encPair (encPair encNat encLayeredDAG) encUnary) encUnary) encUnary)
    exact (ComputableInPolyTime.binary_add' (hS1.comp (hQ.comp hQ2)) (hUB.comp hQ2)).prod
      (ComputableInPolyTime.binary_add' (hS2.comp (hQ.comp hQ2)) hVB)
  have hSink : ComputableInPolyTime
      (fun p : ℕ × LayeredDAG ↦
        let sLast := layerStart p.1 p.2 (p.2.length - 1)
        (List.range (p.2.getD (p.2.length - 1) []).length).map fun u ↦ (sLast + u, 1))
      (encPair encNat encLayeredDAG) (encList (encPair encNat encNat)) := by
    have hLastI := ComputableInPolyTime.unary_sub' hDlen (ComputableInPolyTime.const 1)
    have hSLast := computableInPolyTime_layerStart.comp (ComputableInPolyTime.id'.prod hLastI)
    have hLLast := ComputableInPolyTime.listGetDWithInput hD hLastI []
    have hRu := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hLLast)
    refine ComputableInPolyTime.mapWithInput hRu ?_
    have hP := ComputableInPolyTime.fst (encPair encNat encLayeredDAG) encUnary
    have hUB := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encPair encNat encLayeredDAG) encUnary)
    exact (ComputableInPolyTime.binary_add' (hSLast.comp hP) hUB).prod
      (ComputableInPolyTime.const 1)
  have h12 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hRoot.prod hMid)
  exact ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (h12.prod hSink)).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `assembleLayeredDAG`. -/
theorem computableInPolyTime_assembleLayeredDAG :
    ComputableInPolyTime assembleLayeredDAG (encList encLayeredDAG) encKripke := by
  have hLen := ComputableInPolyTime.length_list encLayeredDAG
  have hDagStart : ComputableInPolyTime
      (fun p : List LayeredDAG × ℕ ↦ dagStart p.1 p.2)
      (encPair (encList encLayeredDAG) encUnary) encNat := by
    have hDs := ComputableInPolyTime.fst (encList encLayeredDAG) encUnary
    have hM := ComputableInPolyTime.snd (encList encLayeredDAG) encUnary
    have hTake := ComputableInPolyTime.listTakeWithInput hDs hM
    have hFlat : ComputableInPolyTime
        (fun p : List LayeredDAG × ℕ ↦ (p.1.take p.2).flatMap List.flatten)
        (encPair (encList encLayeredDAG) encUnary) (encList (encList encNat)) :=
      ComputableInPolyTime.flatMapWithInput hTake
        ((ComputableInPolyTime.flatten (encList encNat)).comp
          (ComputableInPolyTime.snd (encPair (encList encLayeredDAG) encUnary) encLayeredDAG))
    have hL := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hFlat)
    exact (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 2) hL).of_enc_eq fun _ ↦ rfl
  have hEdges : ComputableInPolyTime
      (fun dags : List LayeredDAG ↦ (assembleLayeredDAG dags).edges)
      (encList encLayeredDAG) (encList (encPair encNat encNat)) := by
    have hRest : ComputableInPolyTime
        (fun dags : List LayeredDAG ↦
          (List.range dags.length).flatMap fun m ↦
            layeredDAGEdges (dagStart dags m) (dags.getD m []))
        (encList encLayeredDAG) (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hLen) ?_
      have hDs := ComputableInPolyTime.fst (encList encLayeredDAG) encUnary
      have hM := ComputableInPolyTime.snd (encList encLayeredDAG) encUnary
      exact computableInPolyTime_layeredDAGEdges.comp
        (hDagStart.prod (ComputableInPolyTime.listGetDWithInput hDs hM []))
    exact (ComputableInPolyTime.cons' (ComputableInPolyTime.const (1, 1)) hRest).of_enc_eq
      fun _ ↦ rfl
  have hLabels : ComputableInPolyTime
      (fun dags : List LayeredDAG ↦ (assembleLayeredDAG dags).labels)
      (encList encLayeredDAG) (encList (encList encNat)) := by
    have hRest : ComputableInPolyTime
        (fun dags : List LayeredDAG ↦ dags.flatMap List.flatten)
        (encList encLayeredDAG) (encList (encList encNat)) :=
      ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
        ((ComputableInPolyTime.flatten (encList encNat)).comp
          (ComputableInPolyTime.snd (encList encLayeredDAG) encLayeredDAG))
    exact ((ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.const [[], []]).prod hRest)).of_enc_eq fun _ ↦ rfl
  exact ((ComputableInPolyTime.const 0).prod (hEdges.prod hLabels)).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2601_12361
