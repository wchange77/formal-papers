module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.DagMaxDiCut
public import Papers.arxiv_2608_29418.UnboundedApprox
public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Tactic.Linarith

/-!
# Section 2: Knapsack Equivalence, NP-Hardness & No FPTAS (Theorem 1)

Formalizes Section 2 of `arXiv:2608.29418` (`main.tex:175–235`):
1. The disjoint-window equivalence with 0/1 Knapsack (`main.tex:175–186`).
2. Theorem 1 (NP-hardness): polynomial-time reduction from Cardinality `MaxDiCut` on DAGs to
   weighted-throughput active-time scheduling with unbounded parallelism (`m = ∞`), establishing
   NP-hardness under both unary and binary active-time budget encodings.
3. Theorem 1 (no FPTAS): casting the problem as a `Cslib.Complexity.NPOptimizationProblem` whose
   exact optimum equals `unboundedOptThroughput` (via Lemma 1) and proving that an FPTAS implies
   `P = NP`.

## Main definitions

* `knapsackToJobs`: embedding of 0/1 Knapsack items into pairwise-disjoint job windows.
* `dagVertexJobs`, `dagArcJobs`, `dagToUnboundedOpt`, `dagToUnboundedDecision`: the paper's
  reduction from Cardinality `MaxDiCut` on DAGs (`a_i = 2i + 1`, `b_i = 2i + 2`, `M = n^2 + 1`).
* `UnboundedActiveTimeDecision`, `ActiveTimeDecision`: decision languages.
* `canonicalSlotsList`, `UnboundedFeasible`, `unboundedActiveTimeOptProblem`: exact NPO
  formulation of unbounded active-time throughput maximization.

## Main results

* `knapsack_disjoint_equiv`, `unboundedOptThroughput_knapsackToJobs_eq`: 0/1 Knapsack recovery.
* `unboundedOptThroughput_dagToUnboundedOpt`: exact objective value `nM + maxDagCut`.
* `unboundedActiveTime_npHard_unaryK`, `unboundedActiveTime_npHard`,
  `activeTime_npHard_unaryK`, `activeTime_npHard` (Theorem 1, part 1).
* `unboundedActiveTimeOptProblem_opt_eq`, `unboundedActiveTime_no_fptas_unless_P_eq_NP`
  (Theorem 1, part 2).
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### Disjoint windows recover 0/1 Knapsack (`main.tex:175–186`) -/

/-- When job windows are pairwise disjoint and each window has length at least `p_j`, selecting
an active set of size `≤ K` achieving weight `≥ W` is equivalent to the 0/1 Knapsack problem with
profits `w_j` and costs `p_j`. -/
theorem knapsack_disjoint_equiv {jobs : List Job} {K W : ℕ}
    (hdisj : ∀ i j : Fin jobs.length, i ≠ j → Disjoint (jobs[i]).window (jobs[j]).window)
    (hlong : ∀ j ∈ jobs, j.processingTime ≤ j.window.card) :
    (∃ A : Finset ℤ, A.card ≤ K ∧ W ≤ unboundedThroughput jobs A) ↔
      ∃ S : Finset (Fin jobs.length),
        (∑ i ∈ S, (jobs[i]).processingTime) ≤ K ∧ W ≤ ∑ i ∈ S, (jobs[i]).weight := by
  classical
  constructor
  · rintro ⟨A, hAK, hW⟩
    refine ⟨unboundedCompleted jobs A, ?_, by rwa [← unboundedThroughput_eq_sum]⟩
    have hpw : (unboundedCompleted jobs A : Set (Fin jobs.length)).PairwiseDisjoint
        fun i ↦ A ∩ (jobs[i]).window := by
      intro i _ j _ hij
      exact (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    calc ∑ i ∈ unboundedCompleted jobs A, (jobs[i]).processingTime
        ≤ ∑ i ∈ unboundedCompleted jobs A, (A ∩ (jobs[i]).window).card :=
            Finset.sum_le_sum fun i hi ↦ mem_unboundedCompleted.mp hi
      _ = ((unboundedCompleted jobs A).biUnion fun i ↦ A ∩ (jobs[i]).window).card :=
            (Finset.card_biUnion hpw).symm
      _ ≤ A.card :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
      _ ≤ K := hAK
  · rintro ⟨S, hcost, hval⟩
    have hex : ∀ i : Fin jobs.length,
        ∃ B : Finset ℤ, B ⊆ (jobs[i]).window ∧ B.card = (jobs[i]).processingTime := fun i ↦
      Finset.exists_subset_card_eq (hlong (jobs[i]) (List.getElem_mem i.isLt))
    choose B hBsub hBcard using hex
    let A : Finset ℤ := S.biUnion B
    refine ⟨A, ?_, ?_⟩
    · calc A.card ≤ ∑ i ∈ S, (B i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ S, (jobs[i]).processingTime := Finset.sum_congr rfl fun i _ ↦ hBcard i
        _ ≤ K := hcost
    · have hsub : S ⊆ unboundedCompleted jobs A := by
        intro i hi
        rw [mem_unboundedCompleted]
        have hBi : B i ⊆ A ∩ (jobs[i]).window :=
          Finset.subset_inter (Finset.subset_biUnion_of_mem B hi) (hBsub i)
        calc (jobs[i]).processingTime = (B i).card := (hBcard i).symm
          _ ≤ (A ∩ (jobs[i]).window).card := Finset.card_le_card hBi
      rw [unboundedThroughput_eq_sum]
      exact hval.trans (Finset.sum_le_sum_of_subset hsub)

/-- Auxiliary constructor placing knapsack items `(profit, cost)` into pairwise-disjoint windows
starting at `offset`. -/
def knapsackToJobsAux (offset : ℤ) : List (ℕ × ℕ) → List Job
  | [] => []
  | (w, c) :: rest =>
      ⟨offset, offset + (c : ℤ), c, w⟩ :: knapsackToJobsAux (offset + (c : ℤ) + 1) rest

/-- Embeds 0/1 Knapsack items `(profit, cost)` into pairwise-disjoint job windows. -/
def knapsackToJobs (items : List (ℕ × ℕ)) : List Job :=
  knapsackToJobsAux 0 items

private lemma knapsackToJobsAux_length (offset : ℤ) (items : List (ℕ × ℕ)) :
    (knapsackToJobsAux offset items).length = items.length := by
  induction items generalizing offset with
  | nil => rfl
  | cons x rest ih => simp [knapsackToJobsAux, ih]

private lemma knapsackToJobsAux_bounds (offset : ℤ) (items : List (ℕ × ℕ)) :
    ∀ j ∈ knapsackToJobsAux offset items,
      offset ≤ j.release ∧ j.release ≤ j.deadline ∧ j.processingTime ≤ j.window.card := by
  induction items generalizing offset with
  | nil => simp [knapsackToJobsAux]
  | cons x rest ih =>
    rcases x with ⟨w, c⟩
    intro j hj
    simp only [knapsackToJobsAux, List.mem_cons] at hj
    rcases hj with rfl | hj'
    · refine ⟨le_rfl, by dsimp; omega, ?_⟩
      rw [Job.card_window_nat]
      dsimp; omega
    · have h := ih (offset + (c : ℤ) + 1) j hj'
      exact ⟨by omega, h.2.1, h.2.2⟩

private lemma knapsackToJobsAux_disjoint (offset : ℤ) (items : List (ℕ × ℕ)) :
    ∀ (i j : Fin (knapsackToJobsAux offset items).length),
      i ≠ j → Disjoint ((knapsackToJobsAux offset items)[i]).window
        ((knapsackToJobsAux offset items)[j]).window := by
  induction items generalizing offset with
  | nil => intro i; exact i.elim0
  | cons x rest ih =>
    rcases x with ⟨w, c⟩
    intro i j hij
    have hlt_disj : ∀ (a b : Fin (knapsackToJobsAux offset ((w, c) :: rest)).length),
        a.val < b.val → Disjoint ((knapsackToJobsAux offset ((w, c) :: rest))[a]).window
          ((knapsackToJobsAux offset ((w, c) :: rest))[b]).window := by
      intro a b hab
      rcases a with ⟨va, hva⟩
      rcases b with ⟨vb, hvb⟩
      cases va with
      | zero =>
        cases vb with
        | zero => dsimp at hab; omega
        | succ vb' =>
          have hmem : (knapsackToJobsAux (offset + (c : ℤ) + 1) rest)[vb']'(by
              simpa [knapsackToJobsAux] using hvb) ∈
              knapsackToJobsAux (offset + (c : ℤ) + 1) rest := List.getElem_mem _
          have hbnd := knapsackToJobsAux_bounds (offset + (c : ℤ) + 1) rest _ hmem
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [knapsackToJobsAux, Fin.getElem_fin, List.getElem_cons_zero,
            List.getElem_cons_succ, Job.mem_window] at ht1 ht2
          omega
      | succ va' =>
        cases vb with
        | zero => dsimp at hab; omega
        | succ vb' =>
          have := ih (offset + (c : ℤ) + 1) ⟨va', by simpa [knapsackToJobsAux] using hva⟩
            ⟨vb', by simpa [knapsackToJobsAux] using hvb⟩ (by intro h; cases h; dsimp at hab; omega)
          simpa [knapsackToJobsAux] using this
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj i j hlt
    · exact (hlt_disj j i hgt).symm

/-- `knapsackToJobs` achieves the exact 0/1 Knapsack optimum value. -/
theorem unboundedOptThroughput_knapsackToJobs_eq (items : List (ℕ × ℕ)) (K : ℕ) :
    unboundedOptThroughput (knapsackToJobs items) K =
      sSup { W : ℕ | ∃ S : Finset (Fin items.length),
        (∑ i ∈ S, (items[i]).2) ≤ K ∧ W = ∑ i ∈ S, (items[i]).1 } := by
  have hlen : (knapsackToJobs items).length = items.length := knapsackToJobsAux_length 0 items
  have hpw : ∀ (off : ℤ) (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length),
      ((knapsackToJobsAux off l)[i]'(by rw [knapsackToJobsAux_length]; exact hi)).processingTime =
        (l[i]).2 ∧
      ((knapsackToJobsAux off l)[i]'(by rw [knapsackToJobsAux_length]; exact hi)).weight =
        (l[i]).1 := by
    intro off l
    induction l generalizing off with
    | nil => intro i hi; simp at hi
    | cons x rest ih =>
      rcases x with ⟨w, c⟩
      intro i hi
      cases i with
      | zero => simp [knapsackToJobsAux]
      | succ k =>
        simpa [knapsackToJobsAux] using ih (off + (c : ℤ) + 1) k (by simpa using hi)
  have heq : ∀ W : ℕ,
      (W ≤ unboundedOptThroughput (knapsackToJobs items) K) ↔
      ∃ S : Finset (Fin items.length),
        (∑ i ∈ S, (items[i]).2) ≤ K ∧ W ≤ ∑ i ∈ S, (items[i]).1 := by
    intro W
    constructor
    · intro hW
      obtain ⟨A, hAK, hAopt⟩ := exists_unbounded_optimal (knapsackToJobs items) K
      have hWA : W ≤ unboundedThroughput (knapsackToJobsAux 0 items) A := hW.trans hAopt.symm.le
      have h1 := (knapsack_disjoint_equiv
        (knapsackToJobsAux_disjoint 0 items)
        (fun j hj ↦ (knapsackToJobsAux_bounds 0 items j hj).2.2)).mp ⟨A, hAK, hWA⟩
      obtain ⟨S, hcost, hval⟩ := h1
      let e : Fin (knapsackToJobsAux 0 items).length ≃ Fin items.length :=
        finCongr (knapsackToJobsAux_length 0 items)
      refine ⟨S.map e.toEmbedding, ?_, ?_⟩
      · rw [Finset.sum_map]
        refine le_trans (le_of_eq ?_) hcost
        refine Finset.sum_congr rfl fun i _ ↦
          (hpw 0 items i.val (by rw [← knapsackToJobsAux_length 0 items]; exact i.isLt)).1.symm
      · rw [Finset.sum_map]
        refine le_trans hval (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦
          (hpw 0 items i.val (by rw [← knapsackToJobsAux_length 0 items]; exact i.isLt)).2
    · rintro ⟨S, hcost, hval⟩
      let e : Fin items.length ≃ Fin (knapsackToJobs items).length := finCongr hlen.symm
      have h1 : ∃ S' : Finset (Fin (knapsackToJobs items).length),
          (∑ i ∈ S', ((knapsackToJobs items)[i]).processingTime) ≤ K ∧
          W ≤ ∑ i ∈ S', ((knapsackToJobs items)[i]).weight := by
        refine ⟨S.map e.toEmbedding, ?_, ?_⟩
        · rw [Finset.sum_map]
          refine le_trans (le_of_eq ?_) hcost
          refine Finset.sum_congr rfl fun i _ ↦ (hpw 0 items i.val i.isLt).1
        · rw [Finset.sum_map]
          refine le_trans hval (le_of_eq ?_)
          refine Finset.sum_congr rfl fun i _ ↦ (hpw 0 items i.val i.isLt).2.symm
      obtain ⟨A, hAK, hAW⟩ := (knapsack_disjoint_equiv
        (knapsackToJobsAux_disjoint 0 items)
        (fun j hj ↦ (knapsackToJobsAux_bounds 0 items j hj).2.2)).mpr h1
      exact hAW.trans (unboundedThroughput_le_opt hAK)
  let vals : Set ℕ := { W : ℕ | ∃ S : Finset (Fin items.length),
    (∑ i ∈ S, (items[i]).2) ≤ K ∧ W = ∑ i ∈ S, (items[i]).1 }
  have hne : vals.Nonempty := ⟨0, ∅, by simp, by simp⟩
  have hbdd : BddAbove vals := ⟨∑ i : Fin items.length, (items[i]).1, by
    rintro W ⟨S, _, rfl⟩
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _⟩
  apply le_antisymm
  · obtain ⟨S, hcost, hval⟩ := (heq _).mp le_rfl
    exact hval.trans (le_csSup hbdd ⟨S, hcost, rfl⟩)
  · obtain ⟨S, hcost, hS⟩ := Nat.sSup_mem hne hbdd
    exact (heq _).mpr ⟨S, hcost, hS.le⟩

/-! ### Decision languages and executable `Nodup` check -/

/-- Decision language for unbounded weighted-throughput active-time scheduling. -/
def UnboundedActiveTimeDecision : Set UnboundedDecisionInstance :=
  {x | x.target ≤ unboundedOptThroughput x.jobs x.budget}

/-- Membership characterization for `UnboundedActiveTimeDecision`. -/
theorem mem_unboundedActiveTimeDecision_iff {x : UnboundedDecisionInstance} :
    x ∈ UnboundedActiveTimeDecision ↔ x.target ≤ unboundedOptThroughput x.jobs x.budget :=
  Iff.rfl

/-- Decision language for bounded-capacity weighted-throughput active-time scheduling. -/
def ActiveTimeDecision : Set DecisionInstance :=
  {x | x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity}

/-- Membership characterization for `ActiveTimeDecision`. -/
theorem mem_activeTimeDecision_iff {x : DecisionInstance} :
    x ∈ ActiveTimeDecision ↔ x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity :=
  Iff.rfl

/-- Executable polynomial-time duplicate-freeness test for any `BEq` list. -/
def nodupBool {α : Type} [BEq α] (l : List α) : Bool :=
  l.zipIdx.all fun p ↦ !(l.drop (p.2 + 1)).contains p.1

/-- `nodupBool l = true ↔ l.Nodup`. -/
theorem nodupBool_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    nodupBool l = true ↔ l.Nodup := by
  simp only [nodupBool, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hall i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · have hmem : (l[i.val], i.val) ∈ l.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [i.isLt]
      have hnot := hall (l[i.val], i.val) hmem
      apply hnot
      dsimp only at heq ⊢
      rw [heq]
      have hj_drop : l[j.val] = (l.drop (i.val + 1))[j.val - (i.val + 1)]'(by simp; omega) := by
        simp only [List.getElem_drop]
        congr 1; omega
      rw [hj_drop]
      exact List.getElem_mem _
    · have hmem : (l[j.val], j.val) ∈ l.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [j.isLt]
      have hnot := hall (l[j.val], j.val) hmem
      apply hnot
      dsimp only at heq ⊢
      rw [← heq]
      have hi_drop : l[i.val] = (l.drop (j.val + 1))[i.val - (j.val + 1)]'(by simp; omega) := by
        simp only [List.getElem_drop]
        congr 1; omega
      rw [hi_drop]
      exact List.getElem_mem _
  · intro hinj ⟨x, k⟩ hk hmem_drop
    rw [List.mem_zipIdx_iff_getElem?] at hk
    have hklt : k < l.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
    have hkx : l[k] = x := by
      simpa [List.getElem?_eq_getElem hklt] using hk
    obtain ⟨r, hr, hrx⟩ := List.mem_iff_getElem.mp hmem_drop
    simp only [List.length_drop, List.getElem_drop] at hr hrx
    have heq : l[k] = l[k + 1 + r]'(by omega) := hkx.trans hrx.symm
    have hfin := hinj (a₁ := ⟨k, hklt⟩) (a₂ := ⟨k + 1 + r, by omega⟩) heq
    have : k = k + 1 + r := congrArg Fin.val hfin
    omega

/-- `nodupBool` is polynomial-time for any lawful `BEq` type. -/
theorem computableInPolyTime_nodupBool {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (nodupBool (α := α)) (encList enc) encBool := by
  let encZ := encPair enc encUnary
  have hzip : ComputableInPolyTime (fun l : List α ↦ l.zipIdx) (encList enc) (encList encZ) :=
    ComputableInPolyTime.zipIdx enc
  have hL := ComputableInPolyTime.fst (encList enc) encZ
  have hP := ComputableInPolyTime.snd (encList enc) encZ
  have hx : ComputableInPolyTime (fun q : List α × (α × ℕ) ↦ q.2.1) (encPair (encList enc) encZ)
      enc :=
    (ComputableInPolyTime.fst enc encUnary).comp' hP
  have hk1 : ComputableInPolyTime (fun q : List α × (α × ℕ) ↦ q.2.2 + 1)
      (encPair (encList enc) encZ) encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.snd enc encUnary).comp' hP) (ComputableInPolyTime.const 1)
  have hdrop : ComputableInPolyTime (fun q : List α × (α × ℕ) ↦ q.1.drop (q.2.2 + 1))
      (encPair (encList enc) encZ) (encList enc) :=
    ComputableInPolyTime.listDropWithInput hL hk1
  have htest : ComputableInPolyTime
      (fun q : List α × (α × ℕ) ↦ !(q.1.drop (q.2.2 + 1)).contains q.2.1)
      (encPair (encList enc) encZ) encBool :=
    (ComputableInPolyTime.bool_not.comp'
      ((computableInPolyTime_listContains enc).comp' (hdrop.prod hx))).of_enc_eq
      fun _ ↦ congrArg encBool rfl
  have hall := ComputableInPolyTime.allWith htest ComputableInPolyTime.id' hzip
  exact hall.of_enc_eq fun _ ↦ congrArg encBool (by unfold nodupBool; rfl)

/-! ### Reduction from `DagMaxDiCut` to unbounded active-time scheduling (Theorem 1) -/

/-- First adjacent time slot `a_i = 2i + 1` for vertex `i` (`i ∈ {0, ..., n - 1}`). -/
def vertexSlotA (i : ℕ) : ℤ := 2 * (i : ℤ) + 1

/-- Second adjacent time slot `b_i = 2i + 2` for vertex `i` (`i ∈ {0, ..., n - 1}`). -/
def vertexSlotB (i : ℕ) : ℤ := 2 * (i : ℤ) + 2

/-- Vertex jobs `[a_i, b_i]` with `p = 1` and weight `M = n^2 + 1` (`main.tex:209`). -/
def dagVertexJobs (n : ℕ) : List Job :=
  (List.range n).map fun i ↦ ⟨vertexSlotA i, vertexSlotB i, 1, n * n + 1⟩

/-- Arc jobs `[b_u, a_v]` with `p = v - u + 1` and weight `1` (`main.tex:210`). -/
def dagArcJobs (arcs : List (ℕ × ℕ)) : List Job :=
  arcs.map fun e ↦ ⟨vertexSlotB e.1, vertexSlotA e.2, e.2 - e.1 + 1, 1⟩

/-- Optimization scheduling instance produced from a `DagMaxDiCutInstance`. -/
def dagToUnboundedOpt (x : DagMaxDiCutInstance) : UnboundedOptInstance :=
  ⟨dagVertexJobs x.numVertices ++ dagArcJobs x.arcs, x.numVertices⟩

/-- Executable check for `IsSimpleTopoDAG`. -/
def isSimpleTopoDAGBool (n : ℕ) (arcs : List (ℕ × ℕ)) : Bool :=
  nodupBool arcs && arcs.all fun e ↦ decide (e.1 < e.2) && decide (e.2 < n)

/-- `isSimpleTopoDAGBool` decides `IsSimpleTopoDAG`. -/
theorem isSimpleTopoDAGBool_eq_true_iff (n : ℕ) (arcs : List (ℕ × ℕ)) :
    isSimpleTopoDAGBool n arcs = true ↔ IsSimpleTopoDAG n arcs := by
  rw [isSimpleTopoDAG_iff]
  simp [isSimpleTopoDAGBool, nodupBool_eq_true_iff]

/-- Decision reduction from `DagMaxDiCut` to `UnboundedActiveTimeDecision`. -/
def dagToUnboundedDecision (x : DagMaxDiCutInstance) : UnboundedDecisionInstance :=
  if isSimpleTopoDAGBool x.numVertices x.arcs then
    let M := x.numVertices * x.numVertices + 1
    ⟨(dagToUnboundedOpt x).jobs, x.numVertices, x.numVertices * M + x.target⟩
  else
    ⟨[], 0, 1⟩

private lemma unboundedThroughput_eq_filter_weight_sum (jobs : List Job) (A : Finset ℤ) :
    unboundedThroughput jobs A =
      ((jobs.filter fun j ↦ decide (j.processingTime ≤ (A ∩ j.window).card)).map
        Job.weight).sum := by
  rw [unboundedThroughput_eq_sum,
    ← sum_filter_eq_weight_sum jobs (fun j ↦ decide (j.processingTime ≤ (A ∩ j.window).card))]
  congr 1
  ext i
  simp [mem_unboundedCompleted]

private lemma unboundedThroughput_append (l₁ l₂ : List Job) (A : Finset ℤ) :
    unboundedThroughput (l₁ ++ l₂) A =
      unboundedThroughput l₁ A + unboundedThroughput l₂ A := by
  rw [unboundedThroughput_eq_filter_weight_sum, unboundedThroughput_eq_filter_weight_sum,
    unboundedThroughput_eq_filter_weight_sum]
  simp [List.filter_append, List.map_append, List.sum_append]

private lemma unboundedThroughput_dagVertexJobs (n : ℕ) (A : Finset ℤ) :
    unboundedThroughput (dagVertexJobs n) A =
      (n * n + 1) * ((Finset.range n).filter fun i ↦
        vertexSlotA i ∈ A ∨ vertexSlotB i ∈ A).card := by
  rw [unboundedThroughput_eq_filter_weight_sum]
  unfold dagVertexJobs
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def]
  have hconst :
      (((List.range n).filter (fun i ↦
          decide (1 ≤ (A ∩ (⟨vertexSlotA i, vertexSlotB i, 1, n * n + 1⟩ : Job).window).card))).map
        fun _ ↦ n * n + 1).sum =
      ((List.range n).filter fun i ↦
        decide (1 ≤
          (A ∩ (⟨vertexSlotA i, vertexSlotB i, 1, n * n + 1⟩ : Job).window).card)).length *
        (n * n + 1) := by
    have hmap : ∀ l : List ℕ, (l.map fun _ ↦ n * n + 1).sum = l.length * (n * n + 1) := by
      intro l; induction l with
      | nil => simp
      | cons _ xs ih => simp [Nat.succ_mul, add_comm]
    exact hmap _
  rw [hconst, mul_comm]
  congr 1
  have hnd : ((List.range n).filter fun i ↦
      decide (1 ≤ (A ∩ (⟨vertexSlotA i, vertexSlotB i, 1, n * n + 1⟩ : Job).window).card)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_range, Finset.one_le_card]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨t, ht⟩
    simp only [Finset.mem_inter, Job.mem_window, vertexSlotA, vertexSlotB] at ht
    rcases (by omega : t = 2 * (i : ℤ) + 1 ∨ t = 2 * (i : ℤ) + 2) with rfl | rfl
    · exact Or.inl ht.1
    · exact Or.inr ht.1
  · rintro (hA | hB)
    · exact ⟨vertexSlotA i,
        Finset.mem_inter.mpr ⟨hA, by simp [Job.mem_window, vertexSlotA, vertexSlotB]⟩⟩
    · exact ⟨vertexSlotB i,
        Finset.mem_inter.mpr ⟨hB, by simp [Job.mem_window, vertexSlotA, vertexSlotB]⟩⟩

private lemma unboundedThroughput_dagArcJobs (arcs : List (ℕ × ℕ)) (A : Finset ℤ) :
    unboundedThroughput (dagArcJobs arcs) A =
      (arcs.filter fun e ↦
        decide (e.2 - e.1 + 1 ≤
          (A ∩ Finset.Icc (vertexSlotB e.1) (vertexSlotA e.2)).card)).length := by
  rw [unboundedThroughput_eq_filter_weight_sum]
  unfold dagArcJobs
  rw [List.filter_map, List.map_map]
  have hones : ∀ l : List (ℕ × ℕ), (l.map fun _ ↦ (1 : ℕ)).sum = l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ xs ih => simp [add_comm]
  have hwin : ∀ e : ℕ × ℕ,
      (⟨vertexSlotB e.1, vertexSlotA e.2, e.2 - e.1 + 1, 1⟩ : Job).window =
        Finset.Icc (vertexSlotB e.1) (vertexSlotA e.2) := by
    intro e; ext t; simp [Job.mem_window]
  simp_rw [Function.comp_def, hwin]
  exact hones _

private lemma dagCut_card_window_of_vertexChoice {n : ℕ} {S : Finset ℕ} {A : Finset ℤ}
    (hA_eq : A = (Finset.range n).image fun i ↦ if i ∈ S then vertexSlotB i else vertexSlotA i)
    {u v : ℕ} (huv : u < v) (hvn : v < n) :
    (u ∈ S ∧ v ∉ S) ↔
      v - u + 1 ≤ (A ∩ Finset.Icc (vertexSlotB u) (vertexSlotA v)).card := by
  let f : ℕ → ℤ := fun i ↦ if i ∈ S then vertexSlotB i else vertexSlotA i
  have hfinj : Function.Injective f := by
    intro i j heq
    dsimp only [f, vertexSlotA, vertexSlotB] at heq
    split_ifs at heq <;> omega
  let T : Finset ℕ :=
    (Finset.range n).filter fun i ↦ f i ∈ Finset.Icc (vertexSlotB u) (vertexSlotA v)
  have hinter : A ∩ Finset.Icc (vertexSlotB u) (vertexSlotA v) = T.image f := by
    ext t
    simp only [hA_eq, T, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ht⟩; exact ⟨i, ⟨hi, ht⟩, rfl⟩
    · rintro ⟨i, ⟨hi, ht⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, ht⟩
  rw [hinter, Finset.card_image_of_injective T hfinj]
  have hT_sub : T ⊆ Finset.Icc u v := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_Icc, f, vertexSlotA, vertexSlotB] at hmem ⊢
    split_ifs at hmem <;> omega
  have hmid : Finset.Ioo u v ⊆ T := by
    intro i hi
    simp only [Finset.mem_Ioo] at hi
    simp only [T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, f, vertexSlotA, vertexSlotB]
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega
  have hu_mem : u ∈ T ↔ u ∈ S := by
    simp only [T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, f, vertexSlotA, vertexSlotB]
    have hun : u < n := by omega
    by_cases hu : u ∈ S <;> simp [hu, hun]; omega
  have hv_mem : v ∈ T ↔ v ∉ S := by
    simp only [T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, f, vertexSlotA, vertexSlotB]
    by_cases hv : v ∈ S <;> simp [hv, hvn]; omega
  have hcard_Icc : (Finset.Icc u v).card = v - u + 1 := by rw [Nat.card_Icc]; omega
  constructor
  · rintro ⟨hu, hv⟩
    have hEq : T = Finset.Icc u v := by
      apply Finset.Subset.antisymm hT_sub
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rcases (by omega : i = u ∨ i = v ∨ (u < i ∧ i < v)) with rfl | rfl | hmid'
      · exact hu_mem.mpr hu
      · exact hv_mem.mpr hv
      · exact hmid (Finset.mem_Ioo.mpr hmid')
    rw [hEq, hcard_Icc]
  · intro hge
    have hEq : T = Finset.Icc u v :=
      Finset.eq_of_subset_of_card_le hT_sub (by rw [hcard_Icc]; exact hge)
    have huT : u ∈ T := hEq ▸ Finset.left_mem_Icc.mpr huv.le
    have hvT : v ∈ T := hEq ▸ Finset.right_mem_Icc.mpr huv.le
    exact ⟨hu_mem.mp huT, hv_mem.mp hvT⟩

/-- **Exact objective equivalence (Theorem 1, `main.tex:227`)**: For every simple topological DAG
`x`, the optimum unbounded active-time throughput of `dagToUnboundedOpt x` equals
`n * (n^2 + 1) + maxDagCut n arcs`. -/
theorem unboundedOptThroughput_dagToUnboundedOpt {x : DagMaxDiCutInstance}
    (hvalid : IsSimpleTopoDAG x.numVertices x.arcs) :
    unboundedOptThroughput (dagToUnboundedOpt x).jobs (dagToUnboundedOpt x).budget =
      x.numVertices * (x.numVertices * x.numVertices + 1) +
        maxDagCut x.numVertices x.arcs := by
  classical
  set n := x.numVertices
  set M := n * n + 1
  have hA_val : ∀ S : Finset ℕ, S ⊆ Finset.range n →
      let A : Finset ℤ := (Finset.range n).image fun i ↦
        if i ∈ S then vertexSlotB i else vertexSlotA i
      A.card ≤ n ∧
      unboundedThroughput (dagToUnboundedOpt x).jobs A = n * M + dagCutSize x.arcs S := by
    intro S _
    set A : Finset ℤ := (Finset.range n).image fun i ↦
      if i ∈ S then vertexSlotB i else vertexSlotA i
    refine ⟨(Finset.card_image_le).trans (by simp), ?_⟩
    unfold dagToUnboundedOpt
    dsimp only
    rw [unboundedThroughput_append, unboundedThroughput_dagVertexJobs,
      unboundedThroughput_dagArcJobs]
    have hv_all : ((Finset.range n).filter fun i ↦ vertexSlotA i ∈ A ∨ vertexSlotB i ∈ A) =
        Finset.range n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi
      by_cases hiS : i ∈ S
      · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp [hiS]⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp [hiS]⟩)
    rw [hv_all, Finset.card_range, mul_comm M n]
    congr 1
    rw [dagCutSize_eq]
    congr 1
    refine List.filter_congr fun e he ↦ ?_
    have hb := ((isSimpleTopoDAG_iff _ _).mp hvalid).2 e he
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact (dagCut_card_window_of_vertexChoice rfl hb.1 hb.2).symm)
  apply le_antisymm
  · obtain ⟨A, hAn, hAopt⟩ := exists_unbounded_optimal (dagToUnboundedOpt x).jobs n
    change unboundedOptThroughput (dagToUnboundedOpt x).jobs n ≤ _
    rw [← hAopt]
    unfold dagToUnboundedOpt
    dsimp only
    rw [unboundedThroughput_append, unboundedThroughput_dagVertexJobs,
      unboundedThroughput_dagArcJobs]
    set Vhit := (Finset.range n).filter fun i ↦ vertexSlotA i ∈ A ∨ vertexSlotB i ∈ A
    by_cases hVfull : Vhit.card = n
    · -- Every vertex pair `{a_i, b_i}` has at least one slot in `A`; since `|A| ≤ n` and the
      -- pairs are disjoint, `A` has exactly one slot in each pair and no other slots.
      have hVeq : Vhit = Finset.range n :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_range, hVfull])
      let P : ℕ → Finset ℤ := fun i ↦ A ∩ {vertexSlotA i, vertexSlotB i}
      have hP_pos : ∀ i ∈ Finset.range n, 1 ≤ (P i).card := by
        intro i hi
        have hiV : i ∈ Vhit := hVeq ▸ hi
        rcases (Finset.mem_filter.mp hiV).2 with hA | hB
        · exact Finset.one_le_card.mpr ⟨vertexSlotA i, Finset.mem_inter.mpr ⟨hA, by simp⟩⟩
        · exact Finset.one_le_card.mpr ⟨vertexSlotB i, Finset.mem_inter.mpr ⟨hB, by simp⟩⟩
      have hP_disj : (Finset.range n : Set ℕ).PairwiseDisjoint P := by
        intro i _ j _ hij
        change Disjoint (P i) (P j)
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [P, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          vertexSlotA, vertexSlotB] at ht1 ht2
        omega
      have hU_sub : (Finset.range n).biUnion P ⊆ A :=
        Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
      have hsum_ge : n ≤ ∑ i ∈ Finset.range n, (P i).card := by
        simpa using Finset.sum_le_sum hP_pos
      have hU_card : ((Finset.range n).biUnion P).card = ∑ i ∈ Finset.range n, (P i).card :=
        Finset.card_biUnion hP_disj
      have hU_le : ((Finset.range n).biUnion P).card ≤ A.card := Finset.card_le_card hU_sub
      have hA_eq_U : (Finset.range n).biUnion P = A :=
        Finset.eq_of_subset_of_card_le hU_sub (by omega)
      have hP_one : ∀ i ∈ Finset.range n, (P i).card = 1 := by
        intro i hi
        have hsum_eq : ∑ j ∈ Finset.range n, (P j).card = n := by omega
        by_contra hne
        have hge2 : 2 ≤ (P i).card := by have := hP_pos i hi; omega
        have hrest : n - 1 ≤ ∑ j ∈ (Finset.range n).erase i, (P j).card := by
          have := Finset.sum_le_sum (s := (Finset.range n).erase i)
            fun j hj ↦ hP_pos j (Finset.mem_of_mem_erase hj)
          simpa [Finset.card_erase_of_mem hi] using this
        have hsplit := Finset.add_sum_erase (Finset.range n) (fun j ↦ (P j).card) hi
        omega
      let S : Finset ℕ := (Finset.range n).filter fun i ↦ vertexSlotB i ∈ A
      have hA_form : A = (Finset.range n).image fun i ↦
          if i ∈ S then vertexSlotB i else vertexSlotA i := by
        rw [← hA_eq_U]
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, htP⟩
          refine ⟨i, hi, ?_⟩
          have h1 := hP_one i (Finset.mem_range.mpr hi)
          simp only [P, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at htP
          by_cases hBi : vertexSlotB i ∈ A
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hBi⟩
            simp only [hiS, ↓reduceIte]
            have hBmem : vertexSlotB i ∈ P i := Finset.mem_inter.mpr ⟨hBi, by simp⟩
            have htmem : t ∈ P i :=
              Finset.mem_inter.mpr ⟨htP.1, by simp [htP.2]⟩
            exact Finset.card_le_one.mp h1.le (vertexSlotB i) hBmem t htmem
          · have hiS : i ∉ S := fun h ↦ hBi (Finset.mem_filter.mp h).2
            simp only [hiS, ↓reduceIte]
            rcases htP.2 with rfl | rfl
            · rfl
            · exact absurd htP.1 hBi
        · rintro ⟨i, hi, rfl⟩
          refine ⟨i, hi, ?_⟩
          by_cases hBi : vertexSlotB i ∈ A
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hBi⟩
            simp [hiS, P, hBi]
          · have hiS : i ∉ S := fun h ↦ hBi (Finset.mem_filter.mp h).2
            have hiV : i ∈ Vhit := hVeq ▸ Finset.mem_range.mpr hi
            have hAi : vertexSlotA i ∈ A :=
              (Finset.mem_filter.mp hiV).2.resolve_right hBi
            simp [hiS, P, hAi]
      have hcut_eq := (hA_val S (Finset.filter_subset _ _)).2
      rw [← hA_form] at hcut_eq
      unfold dagToUnboundedOpt at hcut_eq
      dsimp only at hcut_eq
      rw [unboundedThroughput_append, unboundedThroughput_dagVertexJobs,
        unboundedThroughput_dagArcJobs] at hcut_eq
      rw [hcut_eq]
      exact Nat.add_le_add_left (dagCutSize_le_maxDagCut (Finset.filter_subset _ _)) _
    · -- At least one vertex job is skipped: total weight `< n * M`.
      have hVlt : Vhit.card + 1 ≤ n := by
        have hle : Vhit.card ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
        omega
      have harc_le : (x.arcs.filter fun e ↦
          decide (e.2 - e.1 + 1 ≤
            (A ∩ Finset.Icc (vertexSlotB e.1) (vertexSlotA e.2)).card)).length ≤
          x.arcs.length := List.length_filter_le _ _
      have hE_le : x.arcs.length ≤ n * n := length_arcs_le_sq_of_isSimpleTopoDAG hvalid
      have hmul : M * Vhit.card + M ≤ M * n := by
        calc M * Vhit.card + M = M * (Vhit.card + 1) := by ring
          _ ≤ M * n := Nat.mul_le_mul_left M hVlt
      dsimp only [n, M] at hmul hE_le ⊢
      nlinarith
  · obtain ⟨S, hS, hSopt⟩ := exists_optimal_dagCut n x.arcs
    obtain ⟨hcard, hthr⟩ := hA_val S hS
    rw [← hSopt, ← hthr]
    exact unboundedThroughput_le_opt hcard

/-- Exact correctness of `dagToUnboundedDecision`. -/
theorem dagToUnboundedDecision_mem_iff (x : DagMaxDiCutInstance) :
    x ∈ DagMaxDiCut ↔ dagToUnboundedDecision x ∈ UnboundedActiveTimeDecision := by
  unfold dagToUnboundedDecision
  by_cases hvalid : IsSimpleTopoDAG x.numVertices x.arcs
  · have htrue : isSimpleTopoDAGBool x.numVertices x.arcs = true :=
      (isSimpleTopoDAGBool_eq_true_iff x.numVertices x.arcs).mpr hvalid
    simp only [htrue, ↓reduceIte, UnboundedActiveTimeDecision, Set.mem_ofPred_eq,
      mem_DagMaxDiCut_iff, hvalid, true_and]
    have hopt := unboundedOptThroughput_dagToUnboundedOpt hvalid
    change unboundedOptThroughput (dagToUnboundedOpt x).jobs x.numVertices = _ at hopt
    rw [hopt]
    omega
  · have hfalse : isSimpleTopoDAGBool x.numVertices x.arcs = false :=
      Bool.eq_false_iff.mpr fun h ↦ hvalid ((isSimpleTopoDAGBool_eq_true_iff _ _).mp h)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, UnboundedActiveTimeDecision,
      Set.mem_ofPred_eq, mem_DagMaxDiCut_iff, hvalid, false_and, false_iff, not_le]
    have h0 : unboundedOptThroughput [] 0 = 0 := by
      obtain ⟨A, _, hA⟩ := exists_unbounded_optimal [] 0
      rw [← hA, unboundedThroughput_eq_sum]
      simp
    omega

/-- `isSimpleTopoDAGBool` is polynomial-time. -/
theorem computableInPolyTime_isSimpleTopoDAGBool :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ isSimpleTopoDAGBool p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) encBool := by
  let encE := encPair encUnary encUnary
  let encP := encPair encUnary (encList encE)
  have hn := ComputableInPolyTime.fst encUnary (encList encE)
  have ha := ComputableInPolyTime.snd encUnary (encList encE)
  have hnd : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ nodupBool p.2) encP encBool :=
    ((computableInPolyTime_nodupBool encE).comp' ha).of_enc_eq fun _ ↦ congrArg encBool rfl
  have hPe := ComputableInPolyTime.fst encP encE
  have he := ComputableInPolyTime.snd encP encE
  have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
  have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
  have htest : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (q.2.1 < q.2.2) && decide (q.2.2 < q.1.1))
      (encPair encP encE) encBool :=
    (ComputableInPolyTime.unary_lt' he1 he2).bool_and'
      (ComputableInPolyTime.unary_lt' he2 (hn.comp' hPe))
  have hall := ComputableInPolyTime.allWith htest ComputableInPolyTime.id' ha
  exact (hnd.bool_and' hall).of_enc_eq fun _ ↦ congrArg encBool (by unfold isSimpleTopoDAGBool; rfl)

/-- `dagToUnboundedOpt` is polynomial-time under unary-budget `encUnboundedOptUnaryK`. -/
theorem computableInPolyTime_dagToUnboundedOpt :
    ComputableInPolyTime dagToUnboundedOpt encDagMaxDiCut encUnboundedOptUnaryK := by
  have hn := computableInPolyTime_dag_numVertices
  have ha := computableInPolyTime_dag_arcs
  have hM : ComputableInPolyTime (fun x : DagMaxDiCutInstance ↦ x.numVertices * x.numVertices + 1)
      encDagMaxDiCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hn hn) (ComputableInPolyTime.const 1))
  have hvJobs : ComputableInPolyTime (fun x : DagMaxDiCutInstance ↦ dagVertexJobs x.numVertices)
      encDagMaxDiCut (encList encJob) := by
    let encPI := encPair encNat encUnary
    have hMp := ComputableInPolyTime.fst encNat encUnary
    have hip := ComputableInPolyTime.snd encNat encUnary
    have hiZ := ComputableInPolyTime.intBin_natCast_unary.comp' hip
    have haSlot := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hiZ)
      (ComputableInPolyTime.const 1)
    have hbSlot := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hiZ)
      (ComputableInPolyTime.const 2)
    have hmk : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ (⟨vertexSlotA p.2, vertexSlotB p.2, 1, p.1⟩ : Job))
        encPI encJob :=
      (computableInPolyTime_job_mk haSlot hbSlot (ComputableInPolyTime.const 1) hMp).of_enc_eq
        fun _ ↦ congrArg encJob (by unfold vertexSlotA vertexSlotB; rfl)
    have hmap := ComputableInPolyTime.mapWith hmk hM (computableInPolyTime_listRange.comp' hn)
    exact hmap.of_enc_eq fun _ ↦ congrArg (encList encJob) (by unfold dagVertexJobs; rfl)
  have haJobs : ComputableInPolyTime (fun x : DagMaxDiCutInstance ↦ dagArcJobs x.arcs)
      encDagMaxDiCut (encList encJob) := by
    let encE := encPair encUnary encUnary
    have hu := ComputableInPolyTime.fst encUnary encUnary
    have hv := ComputableInPolyTime.snd encUnary encUnary
    have huZ := ComputableInPolyTime.intBin_natCast_unary.comp' hu
    have hvZ := ComputableInPolyTime.intBin_natCast_unary.comp' hv
    have hbSlot := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) huZ)
      (ComputableInPolyTime.const 2)
    have haSlot := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hvZ)
      (ComputableInPolyTime.const 1)
    have hp := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_sub' hv hu) (ComputableInPolyTime.const 1))
    have hmk : ComputableInPolyTime
        (fun e : ℕ × ℕ ↦ (⟨vertexSlotB e.1, vertexSlotA e.2, e.2 - e.1 + 1, 1⟩ : Job))
        encE encJob :=
      (computableInPolyTime_job_mk hbSlot haSlot hp (ComputableInPolyTime.const 1)).of_enc_eq
        fun _ ↦ congrArg encJob (by unfold vertexSlotA vertexSlotB; rfl)
    have hmap := ComputableInPolyTime.mapWith
      (hmk.comp' (ComputableInPolyTime.snd encBool encE)) (ComputableInPolyTime.const false) ha
    exact hmap.of_enc_eq fun _ ↦ congrArg (encList encJob) (by unfold dagArcJobs; rfl)
  have hjobs := (ComputableInPolyTime.listAppend encJob).comp' (hvJobs.prod haJobs)
  exact (computableInPolyTime_unboundedOpt_mk hjobs hn).of_enc_eq
    fun _ ↦ congrArg encUnboundedOptUnaryK (by unfold dagToUnboundedOpt; rfl)

/-- `dagToUnboundedDecision` is polynomial-time under unary-budget `encUnboundedDecisionUnaryK`. -/
theorem computableInPolyTime_dagToUnboundedDecision :
    ComputableInPolyTime dagToUnboundedDecision encDagMaxDiCut encUnboundedDecisionUnaryK := by
  have hn := computableInPolyTime_dag_numVertices
  have ha := computableInPolyTime_dag_arcs
  have ht := computableInPolyTime_dag_target
  have hcond : ComputableInPolyTime
      (fun x : DagMaxDiCutInstance ↦ isSimpleTopoDAGBool x.numVertices x.arcs)
      encDagMaxDiCut encBool :=
    (computableInPolyTime_isSimpleTopoDAGBool.comp' (hn.prod ha)).of_enc_eq
      fun _ ↦ congrArg encBool rfl
  have hjobs : ComputableInPolyTime
      (fun x : DagMaxDiCutInstance ↦ (dagToUnboundedOpt x).jobs)
      encDagMaxDiCut (encList encJob) :=
    (computableInPolyTime_unboundedOpt_jobs.comp' computableInPolyTime_dagToUnboundedOpt).of_enc_eq
      fun _ ↦ congrArg (encList encJob) rfl
  have hnM : ComputableInPolyTime
      (fun x : DagMaxDiCutInstance ↦ x.numVertices * (x.numVertices * x.numVertices + 1))
      encDagMaxDiCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_mul' hn
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hn hn) (ComputableInPolyTime.const 1)))
  have htarget : ComputableInPolyTime
      (fun x : DagMaxDiCutInstance ↦
        x.numVertices * (x.numVertices * x.numVertices + 1) + x.target)
      encDagMaxDiCut encNat :=
    ComputableInPolyTime.binary_add' hnM ht
  have hyes := computableInPolyTime_unboundedDecisionUnaryK_mk hjobs hn htarget
  have hno : ComputableInPolyTime
      (fun _ : DagMaxDiCutInstance ↦ (⟨[], 0, 1⟩ : UnboundedDecisionInstance))
      encDagMaxDiCut encUnboundedDecisionUnaryK :=
    ComputableInPolyTime.const _
  exact (hcond.ite hyes hno).of_enc_eq fun _ ↦
    congrArg encUnboundedDecisionUnaryK (by unfold dagToUnboundedDecision; rfl)

/-- **Theorem 1 (NP-hardness, unary `K`)**: Weighted-throughput active-time scheduling with
unbounded parallelism is NP-hard even when `K` is encoded in unary. -/
theorem unboundedActiveTime_npHard_unaryK :
    NPHard encUnboundedDecisionUnaryK UnboundedActiveTimeDecision :=
  dagMaxDiCut_npHard.trans
    ⟨dagToUnboundedDecision, computableInPolyTime_dagToUnboundedDecision,
      dagToUnboundedDecision_mem_iff⟩

/-- **Theorem 1 (NP-hardness, binary `K`)**: Weighted-throughput active-time scheduling with
unbounded parallelism is NP-hard under full binary encoding. -/
theorem unboundedActiveTime_npHard :
    NPHard encUnboundedDecision UnboundedActiveTimeDecision := by
  refine unboundedActiveTime_npHard_unaryK.trans ⟨id, ?_, fun _ ↦ Iff.rfl⟩
  exact computableInPolyTime_unboundedDecision_mk
    computableInPolyTime_unboundedDecisionUnaryK_jobs
    (ComputableInPolyTime.unary_to_binary.comp'
      computableInPolyTime_unboundedDecisionUnaryK_budget)
    computableInPolyTime_unboundedDecisionUnaryK_target

/-- **Theorem 1 (NP-hardness, general bounded-capacity model, unary `K`)**: Weighted-throughput
active-time scheduling with finite capacity `m` is NP-hard (taking `m = |J|`). -/
theorem activeTime_npHard_unaryK :
    NPHard encDecisionInstanceUnaryK ActiveTimeDecision := by
  let f : UnboundedDecisionInstance → DecisionInstance :=
    fun x ↦ ⟨⟨x.jobs, x.budget, x.jobs.length⟩, x.target⟩
  refine unboundedActiveTime_npHard_unaryK.trans ⟨f, ?_, fun x ↦ ?_⟩
  · have hjobs := computableInPolyTime_unboundedDecisionUnaryK_jobs
    have hK := computableInPolyTime_unboundedDecisionUnaryK_budget
    have ht := computableInPolyTime_unboundedDecisionUnaryK_target
    have hm : ComputableInPolyTime (fun x : UnboundedDecisionInstance ↦ x.jobs.length)
        encUnboundedDecisionUnaryK encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        ((ComputableInPolyTime.length_list encJob).comp' hjobs)
    have hinst := computableInPolyTime_activeTimeUnaryK_mk hjobs hK hm
    exact computableInPolyTime_decisionUnaryK_mk hinst ht
  · simp only [UnboundedActiveTimeDecision, ActiveTimeDecision, Set.mem_ofPred_eq, f]
    rw [unboundedOptThroughput_eq_optThroughput_of_le (jobs := x.jobs) (budget := x.budget)
      (capacity := x.jobs.length) le_rfl]

/-- **Theorem 1 (NP-hardness, general bounded-capacity model, binary `K`)**. -/
theorem activeTime_npHard : NPHard encDecisionInstance ActiveTimeDecision := by
  refine activeTime_npHard_unaryK.trans ⟨id, ?_, fun _ ↦ Iff.rfl⟩
  have hjobs := computableInPolyTime_activeTimeUnaryK_jobs.comp'
    computableInPolyTime_decisionUnaryK_inst
  have hK := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_activeTimeUnaryK_budget.comp'
      computableInPolyTime_decisionUnaryK_inst)
  have hm := computableInPolyTime_activeTimeUnaryK_capacity.comp'
    computableInPolyTime_decisionUnaryK_inst
  have hinst := computableInPolyTime_activeTime_mk hjobs hK hm
  exact computableInPolyTime_decision_mk hinst computableInPolyTime_decisionUnaryK_target

/-! ### Exact NPO formulation and no-FPTAS theorem (Theorem 1, part 2, `main.tex:231–235`) -/

/-- Computable list of canonical time slots `C` from Lemma 1 (`lem:canonical_time_slots`). -/
def canonicalSlotsList (jobs : List Job) (K : ℕ) : List ℤ :=
  dedupInt (jobs.flatMap fun j ↦
    ((List.range (2 * K + 1)).map fun i : ℕ ↦ j.release - (K : ℤ) + (i : ℤ)) ++
    ((List.range (2 * K + 1)).map fun i : ℕ ↦ j.deadline - (K : ℤ) + (i : ℤ)))

/-- `canonicalSlotsList jobs K` has the exact same elements as `canonicalSlots jobs K`. -/
theorem mem_canonicalSlotsList_iff (jobs : List Job) (K : ℕ) (t : ℤ) :
    t ∈ canonicalSlotsList jobs K ↔ t ∈ canonicalSlots jobs K := by
  simp only [canonicalSlotsList, mem_dedupInt, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_range, mem_canonicalSlots]
  constructor
  · rintro ⟨j, hj, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
    · exact ⟨j, hj, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨j, hj, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨j, hj, Or.inl ⟨(t - (j.release - (K : ℤ))).toNat, by omega, by omega⟩⟩
    · refine ⟨j, hj, Or.inr ⟨(t - (j.deadline - (K : ℤ))).toNat, by omega, by omega⟩⟩

/-- `canonicalSlotsList` is polynomial-time for binary jobs and unary `K`. -/
theorem computableInPolyTime_canonicalSlotsList :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ canonicalSlotsList p.1 p.2)
      (encPair (encList encJob) encUnary) (encList encIntBin) := by
  let encP := encPair (encList encJob) encUnary
  have hjobs := ComputableInPolyTime.fst (encList encJob) encUnary
  have hK := ComputableInPolyTime.snd (encList encJob) encUnary
  have hrange : ComputableInPolyTime (fun q : (List Job × ℕ) × Job ↦ List.range (2 * q.1.2 + 1))
      (encPair encP encJob) (encList encUnary) :=
    computableInPolyTime_listRange.comp'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (hK.comp' (ComputableInPolyTime.fst encP encJob)))
        (ComputableInPolyTime.const 1))
  have hshift : ∀ (proj : Job → ℤ),
      ComputableInPolyTime proj encJob encIntBin →
      ComputableInPolyTime
        (fun q : (List Job × ℕ) × Job ↦
          (List.range (2 * q.1.2 + 1)).map fun i : ℕ ↦ proj q.2 - (q.1.2 : ℤ) + (i : ℤ))
        (encPair encP encJob) (encList encIntBin) := by
    intro proj hproj
    let encQ := encPair encP encJob
    have hbase : ComputableInPolyTime
        (fun q : (List Job × ℕ) × Job ↦ proj q.2 - (q.1.2 : ℤ)) encQ encIntBin :=
      ComputableInPolyTime.intBin_sub'
        (hproj.comp' (ComputableInPolyTime.snd encP encJob))
        (ComputableInPolyTime.intBin_natCast_unary.comp'
          (hK.comp' (ComputableInPolyTime.fst encP encJob)))
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.fst encIntBin encUnary)
        (ComputableInPolyTime.intBin_natCast_unary.comp'
          (ComputableInPolyTime.snd encIntBin encUnary)))
      hbase hrange
  have hrel := hshift Job.release computableInPolyTime_job_release
  have hdead := hshift Job.deadline computableInPolyTime_job_deadline
  have hperJob : ComputableInPolyTime
      (fun q : (List Job × ℕ) × Job ↦
        ((List.range (2 * q.1.2 + 1)).map fun i : ℕ ↦ q.2.release - (q.1.2 : ℤ) + (i : ℤ)) ++
        ((List.range (2 * q.1.2 + 1)).map fun i : ℕ ↦ q.2.deadline - (q.1.2 : ℤ) + (i : ℤ)))
      (encPair (encPair (encList encJob) encUnary) encJob) (encList encIntBin) :=
    (ComputableInPolyTime.listAppend encIntBin).comp' (hrel.prod hdead)
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : List Job × ℕ) (j : Job) ↦
      ((List.range (2 * p.2 + 1)).map fun i : ℕ ↦ j.release - (p.2 : ℤ) + (i : ℤ)) ++
      ((List.range (2 * p.2 + 1)).map fun i : ℕ ↦ j.deadline - (p.2 : ℤ) + (i : ℤ)))
    hjobs hperJob
  exact (computableInPolyTime_dedupInt.comp' hflat).of_enc_eq
    fun _ ↦ congrArg (encList encIntBin) (by unfold canonicalSlotsList; rfl)

/-- Feasible candidate solution for the NPO problem of unbounded active-time scheduling: a
duplicate-free list of at most `K` canonical time slots. By Lemma 1
(`exists_activeSet_subset_canonicalSlots`), restricting to canonical slots preserves the exact
optimum value `unboundedOptThroughput` on every instance. -/
def UnboundedFeasible (x : UnboundedOptInstance) (A : List ℤ) : Prop :=
  A.Nodup ∧ A.length ≤ x.budget ∧ ∀ t ∈ A, t ∈ canonicalSlotsList x.jobs x.budget

/-- Executable polynomial-time feasibility predicate for `UnboundedFeasible`. -/
def unboundedFeasibleBool (x : UnboundedOptInstance) (A : List ℤ) : Bool :=
  let C := canonicalSlotsList x.jobs x.budget
  nodupBool A && decide (A.length ≤ x.budget) && A.all fun t ↦ C.contains t

/-- `unboundedFeasibleBool` decides `UnboundedFeasible`. -/
theorem unboundedFeasibleBool_eq_true_iff (x : UnboundedOptInstance) (A : List ℤ) :
    unboundedFeasibleBool x A = true ↔ UnboundedFeasible x A := by
  simp [unboundedFeasibleBool, UnboundedFeasible, nodupBool_eq_true_iff, and_assoc]

/-- The NP optimization problem for weighted-throughput active-time scheduling with unbounded
parallelism (under unary-budget encoding `encUnboundedOptUnaryK`). -/
def unboundedActiveTimeOptProblem :
    NPOptimizationProblem encUnboundedOptUnaryK (encList encIntBin) where
  Feasible := UnboundedFeasible
  exists_feasible := fun _ ↦ ⟨[], List.nodup_nil, Nat.zero_le _, by simp⟩
  feasible_mem_P := by
    rw [mem_P]
    refine ⟨fun p ↦ unboundedFeasibleBool p.1 p.2, ?_, fun p ↦
      (unboundedFeasibleBool_eq_true_iff p.1 p.2).symm⟩
    let encP := encPair encUnboundedOptUnaryK (encList encIntBin)
    have hx := ComputableInPolyTime.fst encUnboundedOptUnaryK (encList encIntBin)
    have hA := ComputableInPolyTime.snd encUnboundedOptUnaryK (encList encIntBin)
    have hjobs := computableInPolyTime_unboundedOpt_jobs.comp' hx
    have hK := computableInPolyTime_unboundedOpt_budget.comp' hx
    have hC : ComputableInPolyTime
        (fun p : UnboundedOptInstance × List ℤ ↦ canonicalSlotsList p.1.jobs p.1.budget)
        encP (encList encIntBin) :=
      (computableInPolyTime_canonicalSlotsList.comp' (hjobs.prod hK)).of_enc_eq
        fun _ ↦ congrArg (encList encIntBin) rfl
    have hnd : ComputableInPolyTime (fun p : UnboundedOptInstance × List ℤ ↦ nodupBool p.2)
        encP encBool :=
      ((computableInPolyTime_nodupBool encIntBin).comp' hA).of_enc_eq
        fun _ ↦ congrArg encBool rfl
    have hlen : ComputableInPolyTime
        (fun p : UnboundedOptInstance × List ℤ ↦ decide (p.2.length ≤ p.1.budget))
        encP encBool :=
      ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length_list encIntBin).comp' hA) hK
    have hall : ComputableInPolyTime
        (fun p : UnboundedOptInstance × List ℤ ↦
          p.2.all fun t ↦ (canonicalSlotsList p.1.jobs p.1.budget).contains t)
        encP encBool :=
      ComputableInPolyTime.allWith
        ((computableInPolyTime_listContains encIntBin).of_enc_eq fun _ ↦ congrArg encBool rfl)
        hC hA
    exact ((hnd.bool_and' hlen).bool_and' hall).of_enc_eq
      fun _ ↦ congrArg encBool (by unfold unboundedFeasibleBool; rfl)
  solution_length_bound := by
    have hC : ComputableInPolyTime
        (fun x : UnboundedOptInstance ↦ canonicalSlotsList x.jobs x.budget)
        encUnboundedOptUnaryK (encList encIntBin) :=
      (computableInPolyTime_canonicalSlotsList.comp'
        (computableInPolyTime_unboundedOpt_jobs.prod
          computableInPolyTime_unboundedOpt_budget)).of_enc_eq
        fun _ ↦ congrArg (encList encIntBin) rfl
    have hPB : PolyBounded (fun x : UnboundedOptInstance ↦ (encUnboundedOptUnaryK x).length)
        (fun x ↦ x.budget *
          (2 * (encList encIntBin (canonicalSlotsList x.jobs x.budget)).length + 1)) :=
      computableInPolyTime_unboundedOpt_budget.polyBounded.mul
        (((PolyBounded.const 2).mul hC.polyBounded_length).add (PolyBounded.const 1))
    obtain ⟨p, hp⟩ := hPB.exists_polynomial
    refine ⟨p, fun x A ⟨_, hAlen, hAsub⟩ ↦ ?_⟩
    have h1 := length_encList_le encIntBin A fun t ht ↦
      SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
        (canonicalSlotsList x.jobs x.budget) t (hAsub t ht)
    have h2 := Nat.mul_le_mul_right
      (2 * (encList encIntBin (canonicalSlotsList x.jobs x.budget)).length + 1) hAlen
    exact (h1.trans h2).trans (hp x)
  value := fun p ↦ unboundedThroughputList p.1.jobs p.2
  computableInPolyTime_value :=
    (computableInPolyTime_unboundedThroughputList.comp'
      ((computableInPolyTime_unboundedOpt_jobs.comp'
        (ComputableInPolyTime.fst encUnboundedOptUnaryK (encList encIntBin))).prod
        (ComputableInPolyTime.snd encUnboundedOptUnaryK (encList encIntBin)))).of_enc_eq
      fun _ ↦ congrArg encNat rfl
  goal := .maximize

/-- Exactness of `unboundedActiveTimeOptProblem`: every feasible solution has value at most
`unboundedOptThroughput`, and by Lemma 1 there is a feasible solution achieving
`unboundedOptThroughput`. -/
theorem unboundedActiveTimeOptProblem_opt_eq (x : UnboundedOptInstance) :
    (∀ A, unboundedActiveTimeOptProblem.Feasible x A →
      unboundedActiveTimeOptProblem.value (x, A) ≤ unboundedOptThroughput x.jobs x.budget) ∧
    ∃ A, unboundedActiveTimeOptProblem.Feasible x A ∧
      unboundedActiveTimeOptProblem.value (x, A) = unboundedOptThroughput x.jobs x.budget := by
  constructor
  · intro A ⟨hnd, hlen, _⟩
    change unboundedThroughputList x.jobs A ≤ unboundedOptThroughput x.jobs x.budget
    rw [unboundedThroughputList_eq]
    exact unboundedThroughput_le_opt ((List.toFinset_card_le A).trans hlen)
  · obtain ⟨Astar, hAstar, hOpt⟩ := exists_unbounded_optimal x.jobs x.budget
    obtain ⟨A', hA'sub, hA'card, _, _, hA'thr⟩ :=
      exists_activeSet_subset_canonicalSlots x.jobs x.budget hAstar
    refine ⟨A'.toList, ⟨A'.nodup_toList, ?_, ?_⟩, ?_⟩
    · rw [Finset.length_toList]
      exact hA'card.trans hAstar
    · intro t ht
      exact (mem_canonicalSlotsList_iff x.jobs x.budget t).mpr (hA'sub (Finset.mem_toList.mp ht))
    · change unboundedThroughputList x.jobs A'.toList = unboundedOptThroughput x.jobs x.budget
      rw [unboundedThroughputList_eq]
      have hfin : A'.toList.toFinset = A' := by ext t; simp
      rw [hfin, hA'thr, hOpt]

/-- **Theorem 1 (no FPTAS, `main.tex:231–235`)**: Weighted-throughput active-time scheduling with
unbounded parallelism admits no FPTAS unless `P = NP`. -/
theorem unboundedActiveTime_no_fptas_unless_P_eq_NP
    (hFPTAS : unboundedActiveTimeOptProblem.FPTAS) :
    ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  obtain ⟨solve, hsolve, happrox⟩ := hFPTAS
  -- Construct a polynomial-time decider for `IndependentSet` using `solve` at `k = U + 1`.
  let U : DagMaxDiCutInstance → ℕ := fun d ↦
    d.numVertices * (d.numVertices * d.numVertices + 1) + d.arcs.length
  let decider : IndependentSetInstance → Bool := fun x ↦
    let d := indepSetToDagMaxDiCut x
    let y := dagToUnboundedOpt d
    let A := solve (U d + 1, y)
    let targetVal := d.numVertices * (d.numVertices * d.numVertices + 1) + d.target
    decide (targetVal ≤ unboundedThroughputList y.jobs A)
  have hmemP : IndependentSet ∈ P encIndependentSetInstance := by
    rw [mem_P]
    refine ⟨decider, ?_, fun x ↦ ?_⟩
    · have hd := computableInPolyTime_indepSetToDagMaxDiCut
      have hn : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦ (indepSetToDagMaxDiCut x).numVertices)
          encIndependentSetInstance encUnary :=
        computableInPolyTime_dag_numVertices.comp' hd
      have ha : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦ (indepSetToDagMaxDiCut x).arcs)
          encIndependentSetInstance (encList (encPair encUnary encUnary)) :=
        computableInPolyTime_dag_arcs.comp' hd
      have ht : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦ (indepSetToDagMaxDiCut x).target)
          encIndependentSetInstance encNat :=
        computableInPolyTime_dag_target.comp' hd
      have hnM_u : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦
            (indepSetToDagMaxDiCut x).numVertices *
              ((indepSetToDagMaxDiCut x).numVertices * (indepSetToDagMaxDiCut x).numVertices + 1))
          encIndependentSetInstance encUnary :=
        ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' hn hn) (ComputableInPolyTime.const 1))
      have hU1 : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦ U (indepSetToDagMaxDiCut x) + 1)
          encIndependentSetInstance encUnary :=
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hnM_u
            ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' ha))
          (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ congrArg encUnary rfl
      have hy : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦ dagToUnboundedOpt (indepSetToDagMaxDiCut x))
          encIndependentSetInstance encUnboundedOptUnaryK :=
        (computableInPolyTime_dagToUnboundedOpt.comp' hd).of_enc_eq
          fun _ ↦ congrArg encUnboundedOptUnaryK rfl
      have hA : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦
            solve (U (indepSetToDagMaxDiCut x) + 1, dagToUnboundedOpt (indepSetToDagMaxDiCut x)))
          encIndependentSetInstance (encList encIntBin) :=
        (hsolve.comp' (hU1.prod hy)).of_enc_eq fun _ ↦ congrArg (encList encIntBin) rfl
      have hval : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦
            unboundedThroughputList (dagToUnboundedOpt (indepSetToDagMaxDiCut x)).jobs
              (solve (U (indepSetToDagMaxDiCut x) + 1,
                dagToUnboundedOpt (indepSetToDagMaxDiCut x))))
          encIndependentSetInstance encNat :=
        (computableInPolyTime_unboundedThroughputList.comp'
          ((computableInPolyTime_unboundedOpt_jobs.comp' hy).prod hA)).of_enc_eq
          fun _ ↦ congrArg encNat rfl
      have htarget : ComputableInPolyTime
          (fun x : IndependentSetInstance ↦
            (indepSetToDagMaxDiCut x).numVertices *
              ((indepSetToDagMaxDiCut x).numVertices * (indepSetToDagMaxDiCut x).numVertices + 1) +
            (indepSetToDagMaxDiCut x).target)
          encIndependentSetInstance encNat :=
        ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp' hnM_u) ht
      exact (computableInPolyTime_binary_le' htarget hval).of_enc_eq
        fun _ ↦ congrArg encBool rfl
    · set d := indepSetToDagMaxDiCut x
      set y := dagToUnboundedOpt d
      have hvalid : IsSimpleTopoDAG d.numVertices d.arcs := indepSetToDagMaxDiCut_valid x
      have hoptEq := unboundedOptThroughput_dagToUnboundedOpt hvalid
      obtain ⟨hfeas_le, Aopt, hAopt_feas, hAopt_val⟩ := unboundedActiveTimeOptProblem_opt_eq y
      obtain ⟨hA_feas, hA_approx⟩ := happrox (U d + 1) (Nat.succ_pos _) y
      have hALG_le_OPT :
          unboundedThroughputList y.jobs (solve (U d + 1, y)) ≤
            unboundedOptThroughput y.jobs y.budget :=
        hfeas_le _ hA_feas
      have happrox_opt := hA_approx Aopt hAopt_feas
      dsimp only [unboundedActiveTimeOptProblem] at happrox_opt hAopt_val
      rw [Nat.add_sub_cancel, hAopt_val] at happrox_opt
      have hOPT_le_U : unboundedOptThroughput y.jobs y.budget ≤ U d := by
        rw [hoptEq]
        exact Nat.add_le_add_left (maxDagCut_le_length d.numVertices d.arcs) _
      have hALG_eq_OPT :
          unboundedThroughputList y.jobs (solve (U d + 1, y)) =
            unboundedOptThroughput y.jobs y.budget := by
        nlinarith
      rw [indepSetToDagMaxDiCut_mem_iff, mem_DagMaxDiCut_iff]
      simp only [decider, decide_eq_true_eq, hvalid, true_and, d, y, hALG_eq_OPT, hoptEq]
      omega
  exact fun {_} enc ↦ IndependentSet_npComplete.P_eq_NP_of_mem_P hmemP enc

end Papers.arxiv_2608_29418
