module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Papers.arxiv_2207_09707.Automata.ParityGameBridge
public import Papers.arxiv_2207_09707.Automata.Piterman
public import Papers.arxiv_2207_09707.Complexity.ExecAutomata

/-!
# Executable Plain-Table Piterman DPA Builder and Semantic Equivalence

Provides a plain-list executable implementation `buildPitermanDPATable` of Piterman's compact
Safra tree determinization (`PitermanDefs`, `Piterman`), together with exact ω-language
equivalence (`tableToFinDPA_buildPitermanDPATable_accepts_iff`). The polynomial-time certificate
lives in `Complexity.ExecPitermanPoly`.

## Main definitions

* `Papers.arxiv_2207_09707.encPitNode`, `encPitTree`: canonical encodings of `PitTree`.
* `Papers.arxiv_2207_09707.TableDPA`, `encTableDPA`, `tableToFinDPA`: plain-list DPA
  representation and interpretation as `FinDPA`.
* `Papers.arxiv_2207_09707.pitStepTable`, `pitDiscover`, `buildPitermanDPATable`: reachable-tree
  BFS builder of Piterman's deterministic parity automaton.

## Main results

* `Papers.arxiv_2207_09707.buildPitermanDPATable_pos`: the built DPA has at least one state.
* `Papers.arxiv_2207_09707.tableToFinDPA_buildPitermanDPATable_accepts_iff`: whenever
  `pitTreeCardBound T.1 ≤ pad` and `0 < pad`, `buildPitermanDPATable T pad` recognizes the exact
  same ω-language as `tableToFinNBA T`.

## References

* N. Piterman, *From Nondeterministic Büchi and Streett Automata to Deterministic Parity
  Automata*, LMCS 3(3:5):1–21, 2007.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Plain-Table Piterman DPA Definitions -/

/-- Canonical encoding of a Piterman node `List Bool × Option ℕ`. -/
abbrev encPitNode : (List Bool × Option ℕ) ↪ List Bool :=
  encPair encBits (encOption encUnary)

theorem encPitNode_eq : encPitNode = encPair encBits (encOption encUnary) := by rfl

/-- Canonical encoding of `PitTree = List (List Bool × Option ℕ)`. -/
abbrev encPitTree : PitTree ↪ List Bool :=
  encList encPitNode

theorem encPitTree_eq : encPitTree = encList encPitNode := by rfl

/-- Plain-list representation of a finite DPA over finite alphabet `Fin numLabels`:
`(qCard, stepState, stepPrio, bound)`. -/
abbrev TableDPA : Type := ℕ × List (List ℕ) × List (List ℕ) × ℕ

/-- Canonical encoding of `TableDPA` with unary state indices and priorities. -/
abbrev encTableDPA : TableDPA ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary))
    (encPair (encList (encList encUnary)) encUnary))

/-- Plain-table initial Piterman tree for `T : TableNBA`. -/
@[expose] def pitInitTable (T : TableNBA) : PitTree :=
  if nonEmptyBoolSet T.2.1 then [(T.2.1, none)] else []

/-- Plain-table one-step NBA image `δ(bs, a)` for `T : TableNBA`. -/
@[expose] def nbaImgTable (T : TableNBA) (bs : List Bool) (a : ℕ) : List Bool :=
  (List.range T.1).map fun s' =>
    (List.range T.1).any fun s =>
      memBoolSet bs s && ((T.2.2.2.getD a []).getD s []).getD s' false

/-- Expanded-and-merged tree in a single Piterman table step. -/
@[expose] def pitMergedTable (T : TableNBA) (tr : PitTree) (a : ℕ) : PitTree :=
  let q := T.1
  let expanded := tr.map fun node => (nbaImgTable T node.1 a, node.2)
  let accSet := T.2.2.1
  let spawned := (List.range tr.length).map fun i =>
    (interBoolSet (expanded.getD i (emptyBoolSet q, none)).1 accSet, some i)
  pitMerge q (expanded ++ spawned)

/-- Plain-table Piterman one-step transition matching `pitStep (tableToFinNBA T numLabels)`. -/
@[expose] def pitStepTable (T : TableNBA) (tr : PitTree) (a : ℕ) : PitTree × ℕ :=
  let q := T.1
  let oldLen := tr.length
  let merged := pitMergedTable T tr a
  let greenAncs := pitGreenAncs q merged
  let surv := pitSurvives q merged greenAncs
  let minRem := findMinNat oldLen q fun j =>
    !nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1
  let minGrn := findMinNat oldLen q fun j =>
    surv j && pitIsGreen q merged j
  let prio := min (2 * minRem + 1) (2 * minGrn + 2)
  let survIndices := (List.range merged.length).filter surv
  let nextTree := survIndices.map fun j =>
    let node := merged.getD j (emptyBoolSet q, none)
    (node.1, node.2.map (pitNewIdx surv))
  (nextTree, prio)

/-- Well-sized tree guard ensuring unconditional polynomial-size bounds during BFS discovery. -/
@[expose] def pitTreeBoundedBool (q : ℕ) (tr : PitTree) : Bool :=
  decide (tr.length ≤ q) &&
    tr.all fun nd => decide (nd.1.length = q) && nd.2.elim true fun p => decide (p < q)

/-- One BFS discovery pass expanding `trees` by all transitions `a < T.2.2.2.length`, capped at
`pad` trees. -/
@[expose] def pitBFSStep (T : TableNBA) (pad : ℕ) (trees : List PitTree) : List PitTree :=
  let numLbl := T.2.2.2.length
  trees.foldl (fun acc tr =>
    (List.range numLbl).foldl (fun acc2 a =>
      let nxt := (pitStepTable T tr a).1
      if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
        acc2 ++ [nxt]
      else acc2) acc) trees

/-- Discover all reachable Piterman trees of `T` within `pad` passes. -/
@[expose] def pitDiscover (T : TableNBA) (pad : ℕ) : List PitTree :=
  (pitBFSStep T pad)^[pad] [pitInitTable T]

/-- Build the plain-table Piterman DPA for `T : TableNBA` with budget `pad`. -/
@[expose] def buildPitermanDPATable (T : TableNBA) (pad : ℕ) : TableDPA :=
  let trees := pitDiscover T pad
  let numLbl := T.2.2.2.length
  let stepState := trees.map fun tr =>
    (List.range numLbl).map fun a => trees.idxOf (pitStepTable T tr a).1
  let stepPrio := trees.map fun tr =>
    (List.range numLbl).map fun a => (pitStepTable T tr a).2
  (trees.length, stepState, stepPrio, 2 * T.1 + 1)

/-- Interpret a nonempty `TableDPA` as a `FinDPA (Fin numLabels) D.1`. -/
@[expose] def tableToFinDPA (D : TableDPA) (numLabels : ℕ) (hq : 0 < D.1) :
    FinDPA (Fin numLabels) D.1 where
  init := ⟨0, hq⟩
  step s a :=
    let nxt := (D.2.1.getD s.val []).getD a.val 0
    let pr := (D.2.2.1.getD s.val []).getD a.val 0
    (if h : nxt < D.1 then ⟨nxt, h⟩ else ⟨0, hq⟩, min pr D.2.2.2)
  bound := D.2.2.2 + 1
  prio_lt _ _ := by dsimp only; exact Nat.lt_succ_of_le (min_le_right _ _)

theorem pitInitTable_def_eq (T : TableNBA) :
    pitInitTable T = if nonEmptyBoolSet T.2.1 then [(T.2.1, none)] else [] := by rfl

theorem nbaImgTable_eq (T : TableNBA) (bs : List Bool) (a : ℕ) :
    nbaImgTable T bs a =
      (List.range T.1).map fun s' =>
        (List.range T.1).any fun s =>
          memBoolSet bs s && ((T.2.2.2.getD a []).getD s []).getD s' false := by rfl

theorem pitStepTable_apply (T : TableNBA) (tr : PitTree) (a : ℕ) :
    pitStepTable T tr a =
      let q := T.1; let merged := pitMergedTable T tr a
      let surv := pitSurvives q merged (pitGreenAncs q merged)
      (((List.range merged.length).filter surv).map fun j =>
          let node := merged.getD j (emptyBoolSet q, none)
          (node.1, node.2.map (pitNewIdx surv)),
        min (2 * findMinNat tr.length q (fun j =>
              !nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1) + 1)
            (2 * findMinNat tr.length q (fun j => surv j && pitIsGreen q merged j) + 2)) := by rfl

theorem pitTreeBoundedBool_eq (q : ℕ) (tr : PitTree) :
    pitTreeBoundedBool q tr =
      (decide (tr.length ≤ q) &&
        tr.all fun nd => decide (nd.1.length = q) && nd.2.elim true fun p => decide (p < q)) := by
  rfl

theorem pitBFSStep_eq (T : TableNBA) (pad : ℕ) (trees : List PitTree) :
    pitBFSStep T pad trees =
      trees.foldl (fun acc tr =>
        (List.range T.2.2.2.length).foldl (fun acc2 a =>
          let nxt := (pitStepTable T tr a).1
          if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
            acc2 ++ [nxt]
          else acc2) acc) trees := by rfl

theorem buildPitermanDPATable_eq (T : TableNBA) (pad : ℕ) :
    buildPitermanDPATable T pad =
      let trees := pitDiscover T pad
      let numLbl := T.2.2.2.length
      (trees.length,
        trees.map (fun tr => (List.range numLbl).map fun a => trees.idxOf (pitStepTable T tr a).1),
        trees.map (fun tr => (List.range numLbl).map fun a => (pitStepTable T tr a).2),
        2 * T.1 + 1) := by rfl

theorem tableToFinDPA_step_eq (D : TableDPA) (numLabels : ℕ) (hq : 0 < D.1)
    (s : Fin D.1) (a : Fin numLabels) :
    (tableToFinDPA D numLabels hq).step s a =
      let nxt := (D.2.1.getD s.val []).getD a.val 0
      let pr := (D.2.2.1.getD s.val []).getD a.val 0
      (if h : nxt < D.1 then ⟨nxt, h⟩ else ⟨0, hq⟩, min pr D.2.2.2) := by rfl

/-! ### Exact Semantic Correspondence to `pitRun` / `pitPrio` -/

theorem pitInitTable_eq (T : TableNBA) (numLabels : ℕ) (hinit : T.2.1.length = T.1) :
    pitInitTable T = pitInit (tableToFinNBA T numLabels) := by
  have heq : T.2.1 = nbaInitSet (tableToFinNBA T numLabels) := by
    apply List.ext_getElem
    · rw [nbaInitSet_length, tableToFinNBA_numStates, hinit]
    · intro i hi1 hi2
      have hi : i < T.1 := by omega
      have h1 : memBoolSet (nbaInitSet (tableToFinNBA T numLabels)) i =
          (nbaInitSet (tableToFinNBA T numLabels))[i]'hi2 := by
        rw [memBoolSet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          Option.getD_some]
      rw [← h1, Bool.eq_iff_iff, memBoolSet_nbaInitSet_iff]
      constructor
      · intro ht
        refine ⟨by rw [tableToFinNBA_numStates]; exact hi, ?_⟩
        rw [tableToFinNBA_init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          Option.getD_some]
        exact ht
      · rintro ⟨_, ht⟩
        rw [tableToFinNBA_init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          Option.getD_some] at ht
        exact ht
  rw [pitInit_eq, pitInitTable, heq]

private theorem nbaImgTable_eq_exact (T : TableNBA) (numLabels : ℕ) (bs : List Bool)
    (a : Fin numLabels) :
    nbaImgTable T bs a.val = nbaImgSet (tableToFinNBA T numLabels) bs a := by
  apply List.ext_getElem
  · rw [nbaImgSet_length, tableToFinNBA_numStates]; simp [nbaImgTable]
  · intro s' hs1 hs2
    have hs' : s' < T.1 := by
      simp only [nbaImgTable, List.length_map, List.length_range] at hs1; exact hs1
    have h1 : memBoolSet (nbaImgSet (tableToFinNBA T numLabels) bs a) s' =
        (nbaImgSet (tableToFinNBA T numLabels) bs a)[s']'hs2 := by
      rw [memBoolSet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some]
    rw [← h1, Bool.eq_iff_iff, memBoolSet_nbaImgSet_iff]
    simp only [nbaImgTable, List.getElem_map, List.getElem_range, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro ⟨s, hs, hmem, hst⟩
      refine ⟨by rw [tableToFinNBA_numStates]; exact hs',
        ⟨s, by rw [tableToFinNBA_numStates]; exact hs⟩, hmem, ?_⟩
      rw [tableToFinNBA_step]; exact hst
    · rintro ⟨_, ⟨s, hs⟩, hmem, hst⟩
      rw [tableToFinNBA_step] at hst
      exact ⟨s, by rw [tableToFinNBA_numStates] at hs; exact hs, hmem, hst⟩

theorem pitStepTable_eq (T : TableNBA) (numLabels : ℕ) (hacc : T.2.2.1.length = T.1)
    (tr : PitTree) (a : Fin numLabels) :
    pitStepTable T tr a.val = pitStep (tableToFinNBA T numLabels) tr a := by
  have hacc_eq : T.2.2.1 = nbaAcceptSet (tableToFinNBA T numLabels) := by
    apply List.ext_getElem
    · rw [nbaAcceptSet_length, tableToFinNBA_numStates, hacc]
    · intro i hi1 hi2
      have hi : i < T.1 := by omega
      have h1 : memBoolSet (nbaAcceptSet (tableToFinNBA T numLabels)) i =
          (nbaAcceptSet (tableToFinNBA T numLabels))[i]'hi2 := by
        rw [memBoolSet_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          Option.getD_some]
      rw [← h1, Bool.eq_iff_iff, memBoolSet_nbaAcceptSet_iff]
      constructor
      · intro ht
        refine ⟨by rw [tableToFinNBA_numStates]; exact hi, ?_⟩
        rw [tableToFinNBA_accept, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          Option.getD_some]
        exact ht
      · rintro ⟨_, ht⟩
        rw [tableToFinNBA_accept, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          Option.getD_some] at ht
        exact ht
  have hexp_eq : (tr.map fun node => (nbaImgTable T node.1 a.val, node.2)) =
      (tr.map fun node => (nbaImgSet (tableToFinNBA T numLabels) node.1 a, node.2)) := by
    congr 1; funext node; rw [nbaImgTable_eq_exact]
  have hmer_eq : pitMergedTable T tr a.val = pitMerged (tableToFinNBA T numLabels) tr a := by
    rw [pitMerged_eq]
    dsimp only [pitMergedTable]
    rw [hexp_eq, hacc_eq, tableToFinNBA_numStates]
  rw [pitStep_eq]
  dsimp only [pitStepTable]
  rw [hmer_eq, tableToFinNBA_numStates]

private theorem pitTreeBoundedBool_of_wf {q : ℕ} {tr : PitTree} (hwf : PitTreeWF q tr) :
    pitTreeBoundedBool q tr = true := by
  have hlen : tr.length ≤ q := pitTreeWF_length_le hwf
  rw [pitTreeBoundedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hlen, fun nd hnd => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnd
  have hwfj := (pitTreeWF_iff q tr).mp hwf j hj
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hwfj.1, ?_⟩
  cases hp : tr[j].2 with
  | none => rfl
  | some p =>
    dsimp only [Option.elim]
    rw [decide_eq_true_eq]
    have hlt := (hwfj.2.2.2.1 p hp).1
    omega

theorem buildPitermanDPATable_pos (T : TableNBA) (pad : ℕ) :
    0 < (buildPitermanDPATable T pad).1 := by
  have hsub : ∀ k, 1 ≤ ((pitBFSStep T pad)^[k] [pitInitTable T]).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmono : ∀ (l acc : List PitTree),
          acc.length ≤ (l.foldl (fun acc tr =>
            (List.range T.2.2.2.length).foldl (fun acc2 a =>
              let nxt := (pitStepTable T tr a).1
              if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
                acc2 ++ [nxt]
              else acc2) acc) acc).length := by
        intro l
        induction l with
        | nil => intro acc; exact le_rfl
        | cons x l ihl =>
          intro acc
          simp only [List.foldl_cons]
          refine le_trans ?_ (ihl _)
          have hinner : ∀ (as : List ℕ) (a0 : List PitTree),
              a0.length ≤ (as.foldl (fun acc2 a =>
                let nxt := (pitStepTable T x a).1
                if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
                  acc2 ++ [nxt]
                else acc2) a0).length := by
            intro as
            induction as with
            | nil => intro a0; exact le_rfl
            | cons a as iha =>
              intro a0
              simp only [List.foldl_cons]
              refine le_trans ?_ (iha _)
              split_ifs <;> simp
          exact hinner _ _
      exact le_trans ih (hmono _ _)
  exact hsub pad

/-- Exact language equivalence for `buildPitermanDPATable`: whenever `pitTreeCardBound T.1 ≤ pad`
and `0 < pad`, `tableToFinDPA (buildPitermanDPATable T pad)` recognizes the exact same ω-language
as `tableToFinNBA T`. -/
theorem tableToFinDPA_buildPitermanDPATable_accepts_iff (T : TableNBA) (pad : ℕ)
    (hinit : T.2.1.length = T.1) (hacc : T.2.2.1.length = T.1)
    (hpad : pitTreeCardBound T.1 ≤ pad)
    (w : ℕ → Fin T.2.2.2.length) :
    (tableToFinDPA (buildPitermanDPATable T pad) T.2.2.2.length
      (buildPitermanDPATable_pos T pad)).Accepts w ↔
      (tableToFinNBA T T.2.2.2.length).Accepts w := by
  let numLbl := T.2.2.2.length
  let A := tableToFinNBA T numLbl
  have hstep_inv : ∀ (trees : List PitTree),
      trees.Nodup → (∀ tr ∈ trees, PitTreeWF A.numStates tr) →
      (∃ rest, trees = pitInit A :: rest) →
      let trees' := pitBFSStep T pad trees
      trees <+: trees' ∧ trees'.Nodup ∧ (∀ tr ∈ trees', PitTreeWF A.numStates tr) ∧
      (trees'.length = trees.length →
        ∀ tr ∈ trees, ∀ a : Fin numLbl, (pitStep A tr a).1 ∈ trees) := by
    intro trees hnd hwf hhd
    have hinner : ∀ (tr : PitTree) (htr : PitTreeWF A.numStates tr) (as : List ℕ)
        (has : ∀ a ∈ as, a < numLbl) (acc : List PitTree),
        acc.Nodup → (∀ x ∈ acc, PitTreeWF A.numStates x) →
        let acc' := as.foldl (fun acc2 a =>
          let nxt := (pitStepTable T tr a).1
          if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
            acc2 ++ [nxt]
          else acc2) acc
        acc <+: acc' ∧ acc'.Nodup ∧ (∀ x ∈ acc', PitTreeWF A.numStates x) ∧
        (acc'.length = acc.length → acc.length < pad →
          ∀ a ∈ as, (pitStepTable T tr a).1 ∈ acc) := by
      intro tr htr as
      induction as with
      | nil =>
        intro _ acc hnd0 hwf0
        exact ⟨List.prefix_refl _, hnd0, hwf0, fun _ _ _ h => by simp at h⟩
      | cons a as iha =>
        intro has acc hnd0 hwf0
        simp only [List.foldl_cons]
        have ha : a < numLbl := has a (List.mem_cons_self ..)
        have hstep_eq : pitStepTable T tr a = pitStep A tr ⟨a, ha⟩ :=
          pitStepTable_eq T numLbl hacc tr ⟨a, ha⟩
        have hwf_nxt : PitTreeWF A.numStates (pitStepTable T tr a).1 := by
          rw [hstep_eq]; exact pitStep_wf A htr ⟨a, ha⟩
        have hbd_nxt : pitTreeBoundedBool T.1 (pitStepTable T tr a).1 = true :=
          pitTreeBoundedBool_of_wf hwf_nxt
        set acc1 := if acc.length < pad && !(acc.contains (pitStepTable T tr a).1) &&
            pitTreeBoundedBool T.1 (pitStepTable T tr a).1 then
          acc ++ [(pitStepTable T tr a).1] else acc
        have hacc1_pre : acc <+: acc1 := by
          dsimp only [acc1]; split_ifs
          · exact List.prefix_append _ _
          · exact List.prefix_refl _
        have hacc1_nd : acc1.Nodup := by
          dsimp only [acc1]; split_ifs with hc
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            have hnot_mem : (pitStepTable T tr a).1 ∉ acc := by
              intro hmem
              have hct : acc.contains (pitStepTable T tr a).1 = true :=
                List.contains_iff_mem.mpr hmem
              rw [hc.1.2] at hct
              cases hct
            rw [List.nodup_append]
            exact ⟨hnd0, List.nodup_singleton _, fun x hx y hy => by
              rw [List.mem_singleton.mp hy]; intro heq; subst heq; exact hnot_mem hx⟩
          · exact hnd0
        have hacc1_wf : ∀ x ∈ acc1, PitTreeWF A.numStates x := by
          dsimp only [acc1]; split_ifs
          · intro x hx; rcases List.mem_append.mp hx with hx | hx
            · exact hwf0 x hx
            · rw [List.mem_singleton.mp hx]; exact hwf_nxt
          · exact hwf0
        obtain ⟨hpre2, hnd2, hwf2, hclosed2⟩ :=
          iha (fun x hx => has x (List.mem_cons_of_mem _ hx)) acc1 hacc1_nd hacc1_wf
        refine ⟨hacc1_pre.trans hpre2, hnd2, hwf2, fun heq hlt x hx => ?_⟩
        have hle1 : acc.length ≤ acc1.length := hacc1_pre.length_le
        have hle2 : acc1.length ≤ (as.foldl (fun acc2 a =>
            let nxt := (pitStepTable T tr a).1
            if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
              acc2 ++ [nxt]
            else acc2) acc1).length := hpre2.length_le
        have heq_fold : (as.foldl (fun acc2 a =>
            let nxt := (pitStepTable T tr a).1
            if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
              acc2 ++ [nxt]
            else acc2) acc1).length = acc.length := heq
        have heq1 : acc1.length = acc.length := by omega
        have heq2 : (as.foldl (fun acc2 a =>
            let nxt := (pitStepTable T tr a).1
            if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
              acc2 ++ [nxt]
            else acc2) acc1).length = acc1.length := by omega
        have hmem_a : (pitStepTable T tr a).1 ∈ acc := by
          by_contra hnot
          have hcond : (acc.length < pad && !(acc.contains (pitStepTable T tr a).1) &&
              pitTreeBoundedBool T.1 (pitStepTable T tr a).1) = true := by
            simp [hlt, hbd_nxt, hnot]
          have hacc1_app : acc1 = acc ++ [(pitStepTable T tr a).1] := by
            dsimp only [acc1]; rw [hcond]; rfl
          rw [hacc1_app] at heq1; simp at heq1
        have hacc1_eq : acc1 = acc := by
          dsimp only [acc1]
          have hct : acc.contains (pitStepTable T tr a).1 = true :=
            List.contains_iff_mem.mpr hmem_a
          rw [hct]
          simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hmem_a
        · rw [hacc1_eq] at hclosed2 heq2
          exact hclosed2 heq2 hlt x hx
    have houter : ∀ (l acc : List PitTree),
        (∀ tr ∈ l, PitTreeWF A.numStates tr) → acc.Nodup → (∀ x ∈ acc, PitTreeWF A.numStates x) →
        let acc' := l.foldl (fun acc tr =>
          (List.range numLbl).foldl (fun acc2 a =>
            let nxt := (pitStepTable T tr a).1
            if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
              acc2 ++ [nxt]
            else acc2) acc) acc
        acc <+: acc' ∧ acc'.Nodup ∧ (∀ x ∈ acc', PitTreeWF A.numStates x) ∧
        (acc'.length = acc.length → acc.length < pad →
          ∀ tr ∈ l, ∀ a : Fin numLbl, (pitStep A tr a).1 ∈ acc) := by
      intro l
      induction l with
      | nil =>
        intro acc _ hnd0 hwf0
        exact ⟨List.prefix_refl _, hnd0, hwf0, fun _ _ _ h => by simp at h⟩
      | cons t0 l ihl =>
        intro acc hl hnd0 hwf0
        simp only [List.foldl_cons]
        obtain ⟨hpre1, hnd1, hwf1, hcl1⟩ :=
          hinner t0 (hl t0 (List.mem_cons_self ..)) (List.range numLbl)
            (fun a ha => List.mem_range.mp ha) acc hnd0 hwf0
        set acc1 := (List.range numLbl).foldl (fun acc2 a =>
          let nxt := (pitStepTable T t0 a).1
          if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
            acc2 ++ [nxt]
          else acc2) acc
        obtain ⟨hpre2, hnd2, hwf2, hcl2⟩ :=
          ihl acc1 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hnd1 hwf1
        refine ⟨hpre1.trans hpre2, hnd2, hwf2, fun heq hlt x hx a => ?_⟩
        have hle1 : acc.length ≤ acc1.length := hpre1.length_le
        have hle2 : acc1.length ≤ (l.foldl (fun acc tr =>
            (List.range numLbl).foldl (fun acc2 a =>
              let nxt := (pitStepTable T tr a).1
              if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
                acc2 ++ [nxt]
              else acc2) acc) acc1).length := hpre2.length_le
        have heq_fold : (l.foldl (fun acc tr =>
            (List.range numLbl).foldl (fun acc2 a =>
              let nxt := (pitStepTable T tr a).1
              if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
                acc2 ++ [nxt]
              else acc2) acc) acc1).length = acc.length := heq
        have heq1 : acc1.length = acc.length := by omega
        have heq2 : (l.foldl (fun acc tr =>
            (List.range numLbl).foldl (fun acc2 a =>
              let nxt := (pitStepTable T tr a).1
              if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
                acc2 ++ [nxt]
              else acc2) acc) acc1).length = acc1.length := by omega
        have hacc1_eq : acc1 = acc := by
          obtain ⟨suf, hsuf⟩ := hpre1
          have hsuf0 : suf.length = 0 := by rw [← hsuf, List.length_append] at heq1; omega
          rw [← hsuf, List.eq_nil_of_length_eq_zero hsuf0, List.append_nil]
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [← pitStepTable_eq T numLbl hacc x a]
          exact hcl1 heq1 hlt a.val (List.mem_range.mpr a.isLt)
        · rw [hacc1_eq] at hcl2 heq2
          exact hcl2 heq2 hlt x hx a
    obtain ⟨hpre, hnd', hwf', hcl⟩ := houter trees trees hwf hnd hwf
    refine ⟨hpre, hnd', hwf', fun heq tr htr a => ?_⟩
    by_cases hlt : trees.length < pad
    · exact hcl heq hlt tr htr a
    · have hle_bd : trees.length ≤ pitTreeCardBound T.1 :=
        nodup_length_le_pitTreeCardBound hnd hwf
      have hnxt_wf : PitTreeWF A.numStates (pitStep A tr a).1 := pitStep_wf A (hwf tr htr) a
      by_contra hnot
      have hnd_plus : ((pitStep A tr a).1 :: trees).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hwf_plus : ∀ x ∈ (pitStep A tr a).1 :: trees, PitTreeWF A.numStates x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnxt_wf
        · exact hwf x hx
      have hle_plus : ((pitStep A tr a).1 :: trees).length ≤ pitTreeCardBound T.1 :=
        nodup_length_le_pitTreeCardBound hnd_plus hwf_plus
      simp only [List.length_cons] at hle_plus
      omega
  let F : ℕ → List PitTree := fun k => (pitBFSStep T pad)^[k] [pitInitTable T]
  have hF_inv : ∀ k, (F k).Nodup ∧ (∀ tr ∈ F k, PitTreeWF A.numStates tr) ∧
      (∃ rest, F k = pitInit A :: rest) ∧ (F k).length ≤ pitTreeCardBound T.1 := by
    intro k
    induction k with
    | zero =>
      have hi : pitInitTable T = pitInit A := pitInitTable_eq T numLbl hinit
      have hnd0 : [pitInitTable T].Nodup := List.nodup_singleton _
      have hwf0 : ∀ tr ∈ [pitInitTable T], PitTreeWF A.numStates tr := fun tr htr => by
        rw [List.mem_singleton.mp htr, hi]; exact pitInit_wf A
      exact ⟨hnd0, hwf0, ⟨[], by simp [F, hi]⟩, nodup_length_le_pitTreeCardBound hnd0 hwf0⟩
    | succ k ih =>
      obtain ⟨hnd, hwf, ⟨rest, hhd⟩, _⟩ := ih
      have hFsucc : F (k + 1) = pitBFSStep T pad (F k) := Function.iterate_succ_apply' _ k _
      rw [hFsucc]
      obtain ⟨hpre, hnd', hwf', _⟩ := hstep_inv (F k) hnd hwf ⟨rest, hhd⟩
      obtain ⟨suf, hsuf⟩ := hpre
      refine ⟨hnd', hwf', ⟨rest ++ suf, by rw [← hsuf, hhd, List.cons_append]⟩,
        nodup_length_le_pitTreeCardBound hnd' hwf'⟩
  have hF_closed : ∀ tr ∈ F pad, ∀ a : Fin numLbl, (pitStep A tr a).1 ∈ F pad := by
    have hmono : ∀ k, F k <+: F (k + 1) := fun k => by
      obtain ⟨hnd, hwf, hhd, _⟩ := hF_inv k
      rw [show F (k + 1) = pitBFSStep T pad (F k) from Function.iterate_succ_apply' _ k _]
      exact (hstep_inv (F k) hnd hwf hhd).1
    have hfix_ex : ∃ k < pad, (F (k + 1)).length = (F k).length := by
      by_contra hnone
      push Not at hnone
      have hstrict : ∀ k < pad, (F k).length < (F (k + 1)).length := fun k hk =>
        lt_of_le_of_ne (hmono k).length_le (Ne.symm (hnone k hk))
      have hge : ∀ k ≤ pad, k + 1 ≤ (F k).length := by
        intro k
        induction k with
        | zero => intro _; simp [F]
        | succ k ihk =>
          intro hk
          have h1 := ihk (by omega)
          have h2 := hstrict k (by omega)
          omega
      have hbig := hge pad le_rfl
      have hle := (hF_inv pad).2.2.2
      omega
    obtain ⟨k, hk, heq⟩ := hfix_ex
    have hFk_eq : F (k + 1) = F k := by
      obtain ⟨suf, hsuf⟩ := hmono k
      have hsuf0 : suf.length = 0 := by rw [← hsuf, List.length_append] at heq; omega
      rw [← hsuf, List.eq_nil_of_length_eq_zero hsuf0, List.append_nil]
    have hFk_step : pitBFSStep T pad (F k) = F k := by
      rw [← show F (k + 1) = pitBFSStep T pad (F k) from Function.iterate_succ_apply' _ k _]
      exact hFk_eq
    have hconst : ∀ m ≥ k, F m = F k := by
      intro m hm
      induction m with
      | zero => rw [show k = 0 by omega]
      | succ m ihm =>
        by_cases hmk : m + 1 = k
        · rw [hmk]
        · have hsucc : F (m + 1) = pitBFSStep T pad (F m) := Function.iterate_succ_apply' _ m _
          rw [hsucc, ihm (by omega)]
          exact hFk_step
    rw [hconst pad (by omega)]
    obtain ⟨hnd, hwf, hhd, _⟩ := hF_inv k
    exact (hstep_inv (F k) hnd hwf hhd).2.2.2 (by rw [hFk_step])
  let D := tableToFinDPA (buildPitermanDPATable T pad) numLbl (buildPitermanDPATable_pos T pad)
  let trees := F pad
  have htr0 : trees[0]'(buildPitermanDPATable_pos T pad) = pitInit A := by
    obtain ⟨rest, hhd⟩ := (hF_inv pad).2.2.1
    simp [trees, hhd]
  have hrun_match : ∀ t, trees[(D.runWord w t).val]'(D.runWord w t).isLt = pitRun A w t := by
    intro t
    induction t with
    | zero => rw [FinDPA.runWord_zero, pitRun_zero]; exact htr0
    | succ t iht =>
      rw [FinDPA.runWord_succ, pitRun_succ]
      set q := D.runWord w t
      have hq_mem : trees[q.val]'q.isLt ∈ trees := List.getElem_mem q.isLt
      have hcl := hF_closed _ hq_mem (w t)
      rw [← iht]
      have hsteq : pitStepTable T (trees[q.val]'q.isLt) (w t).val =
          pitStep A (trees[q.val]'q.isLt) (w t) :=
        pitStepTable_eq T numLbl hacc _ (w t)
      have hidx_lt : trees.idxOf (pitStepTable T (trees[q.val]'q.isLt) (w t).val).1 <
          trees.length := List.idxOf_lt_length_iff.mpr (by rwa [hsteq])
      have hstep_val : (D.step q (w t)).1.val =
          trees.idxOf (pitStepTable T (trees[q.val]'q.isLt) (w t).val).1 := by
        have hqlt : q.val < trees.length := q.isLt
        have hwtlt : (w t).val < numLbl := (w t).isLt
        dsimp only [D, tableToFinDPA, buildPitermanDPATable]
        have h1 : ((pitDiscover T pad).map fun tr =>
            (List.range numLbl).map fun a =>
              (pitDiscover T pad).idxOf (pitStepTable T tr a).1)[q.val]? =
            some ((List.range numLbl).map fun a =>
              trees.idxOf (pitStepTable T (trees[q.val]'hqlt) a).1) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hqlt), List.getElem_map]
          rfl
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, Option.getD_some,
          List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hwtlt),
          Option.getD_some, List.getElem_map, List.getElem_range]
        split_ifs with hlt
        · rfl
        · exact (hlt hidx_lt).elim
      simp only [hstep_val, List.getElem_idxOf, hsteq]
  have hprio_match : ∀ t, D.prioWord w t = pitPrio A w t := by
    intro t
    rw [FinDPA.prioWord_eq, pitPrio_eq, ← hrun_match t]
    set q := D.runWord w t
    have hsteq : pitStepTable T (trees[q.val]'q.isLt) (w t).val =
        pitStep A (trees[q.val]'q.isLt) (w t) :=
      pitStepTable_eq T numLbl hacc _ (w t)
    have hwf_q : PitTreeWF A.numStates (trees[q.val]'q.isLt) :=
      (hF_inv pad).2.1 _ (List.getElem_mem q.isLt)
    have hle_pr : (pitStep A (trees[q.val]'q.isLt) (w t)).2 ≤ 2 * T.1 + 1 := by
      have hlen := pitTreeWF_length_le hwf_q
      have hlt := pitStep_prio_lt A (trees[q.val]'q.isLt) (w t) hlen
      have hAnum : A.numStates = T.1 := rfl
      omega
    have hqlt : q.val < trees.length := q.isLt
    have hwtlt : (w t).val < numLbl := (w t).isLt
    dsimp only [D, tableToFinDPA, buildPitermanDPATable]
    have h1 : ((pitDiscover T pad).map fun tr =>
        (List.range numLbl).map fun a => (pitStepTable T tr a).2)[q.val]? =
        some ((List.range numLbl).map fun a => (pitStepTable T (trees[q.val]'hqlt) a).2) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hqlt), List.getElem_map]
      rfl
    have hsteq2 : (pitStepTable T (trees[q.val]'hqlt) (w t).val).2 =
        (pitStep A (trees[q.val]'hqlt) (w t)).2 := congrArg Prod.snd hsteq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, Option.getD_some,
      List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hwtlt),
      Option.getD_some, List.getElem_map, List.getElem_range]
    change min (pitStepTable T (trees[q.val]'hqlt) (w t).val).2 (2 * T.1 + 1) =
      (pitStep A (trees[q.val]'hqlt) (w t)).2
    rw [hsteq2]
    exact min_eq_left hle_pr
  rw [D.accepts_iff, show D.prioWord w = pitPrio A w from funext hprio_match]
  exact piterman_accepts_iff A w

end Papers.arxiv_2207_09707
