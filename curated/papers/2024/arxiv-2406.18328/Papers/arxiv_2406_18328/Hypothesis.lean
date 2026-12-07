module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Baumgartner, Sicco Verwer, "PDFA
   Distillation via String Probability Queries", arXiv:2406.18328,
   https://arxiv.org/abs/2406.18328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18328.ObservationTree

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hypothesis Construction, Merge Layer, and Counterexample Processing

This module formalizes Section 3.2 (Equation (1), consistency, mergeability, complete basis, and
Algorithm 6 `Merge layer`, `main.tex:261-308`) and Section 3.3 (equivalence queries, counterexample
processing, and Algorithm 7 `Main routine`, `main.tex:309-347`) of
Robert Baumgartner and Sicco Verwer, *PDFA Distillation via String Probability Queries*
(`arXiv:2406.18328`).

## Main definitions

* `consistencyDist`: Equation (1) (`main.tex:267-269`),
  `d(q_r, q_b) = |(π(x_{q_b}^A) / π(q_b)) * π(q_r) - P(x_{q_b}^A)|`.
* `Consistent`, `Mergeable`: red-blue node consistency and subtree mergeability
  (`main.tex:265-271`).
* `blueFringe`, `IsCompleteBasis`, `IsCompleteBasis.toPDFA`: the red-blue fringe and complete basis
  construction (`main.tex:263, 273`).
* `MergeOp`, `chooseMergeOp`, `literalAlg6Admits`: Algorithm 6 (`Merge layer`, `main.tex:275-305`)
  in intended argmin-error form and literal `s_min ← 0` pseudocode form.
* `IsEquivalent`, `IsCounterexample`, `processCounterexample`, `MainOutcome`, `mainLoopStep`:
  Section 3.3 equivalence oracle, counterexample path insertion, and Algorithm 7
  (`main.tex:309-347`).

## Main results

* `consistencyDist_eq_pathProb`, `consistencyDist_self_eq_zero`: algebraic simplification of
  Equation (1) and zero self-merge error after DFS update (by Lemma 1).
* `Mergeable.refl`: reflexivity of mergeability for `0 ≤ μ`.
* `chooseMergeOp_spec`: exact optimality of Algorithm 6's per-node merge selection.
* `not_literalAlg6Admits`: under the literal pseudocode `s_min ← 0` and `score < s_min`
  (`main.tex:284, 287`), no red node is ever selected because `consistencyDist ≥ 0`.
* `all_blue_mergeable_complete_basis`: when every blue node is merged into a red node, the red set
  forms a complete basis (`main.tex:307`).
* `counterexample_hits_undefined`: formal proof of the Section 3.3 claim (`main.tex:315`) that
  parsing a counterexample `x_cex` on an observation tree agreeing with `P` within `μ` reaches a
  unique first undefined transition `τ(q_i, x_{cex, i})`.
* `processCounterexample_strict_ssubset`: counterexample processing strictly enlarges the
  observation tree to include `x_cex`.
* `mainLoop_trees_exhausting`: any infinite sequence of outer Algorithm 7 iterations (extending the
  fringe each round, with optional counterexample insertions) forms an exhausting sequence of
  observation trees, linking Algorithm 7 directly to Lemmas 2–3 and Theorem 1.
-/

public section

namespace Papers.arxiv_2406_18328

open Filter Finset

/-! ### Equation (1), Consistency, Mergeability, and Complete Basis (`main.tex:261-274`) -/

section ConsistencyAndMerging

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Equation (1) (`main.tex:267-269`): consistency distance between red node `xr` and blue node
`xb` on observation tree `T`,
`d(q_r, q_b) = |(π(x_{q_b}^A) / π(q_b)) * π(q_r) - P(x_{q_b}^A)|`. -/
noncomputable def consistencyDist (P : List α → ℝ) (T : PrefixTree α) (xr xb : List α) : ℝ :=
  |(dfsStringProb P T xb / dfsStopEst P T xb) * dfsStopEst P T xr - P xb|

theorem consistencyDist_nonneg (P : List α → ℝ) (T : PrefixTree α) (xr xb : List α) :
    0 ≤ consistencyDist P T xr xb :=
  abs_nonneg _

/-- Whenever `π(q_b) ≠ 0`, `π(x_{q_b}^A) / π(q_b)` simplifies to the prefix path probability
`dfsPathProb P T xb`, so `d(q_r, q_b) = |p(q_b) * π(q_r) - P(x_{q_b}^A)|`. -/
theorem consistencyDist_eq_pathProb (P : List α → ℝ) (T : PrefixTree α) (xr xb : List α)
    (hstop : dfsStopEst P T xb ≠ 0) :
    consistencyDist P T xr xb = |dfsPathProb P T xb * dfsStopEst P T xr - P xb| := by
  unfold consistencyDist
  rw [dfsStringProb_eq_pathProb_mul_stopEst, mul_div_cancel_right₀ _ hstop]

/-- After DFS update under a sub-probability `P`, every node `x ∈ T.nodes` has zero self-merge
distance `d(x, x) = 0`. -/
theorem consistencyDist_self_eq_zero {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {x : List α} (hx : x ∈ T.nodes) :
    consistencyDist P T x x = 0 := by
  by_cases hstop : dfsStopEst P T x = 0
  · have hPx : P x = 0 := by
      rw [dfsStopEst_eq_div] at hstop
      rcases div_eq_zero_iff.1 hstop with h0 | hp0
      · exact h0
      · have hbound := dfsPathProb_ge_self_add_sum_weight hnonneg hsum hx
        have hsum_nn : 0 ≤ ∑ a : α, repairedWeight P T x a :=
          Finset.sum_nonneg fun a _ ↦ repairedWeight_nonneg hnonneg T x a
        linarith [hnonneg x]
    unfold consistencyDist
    rw [hstop, div_zero, zero_mul, hPx, sub_self, abs_zero]
  · rw [consistencyDist_eq_pathProb P T x x hstop, ← dfsStringProb_eq_pathProb_mul_stopEst,
      lemma1_dfs_stringProb_eq hnonneg hsum hx, sub_self, abs_zero]

/-- Two nodes `xr` (red) and `xb` (blue) are consistent under threshold `μ` iff `d(xr, xb) ≤ μ`
(`main.tex:265-269`). -/
def Consistent (P : List α → ℝ) (T : PrefixTree α) (μ : ℝ) (xr xb : List α) : Prop :=
  consistencyDist P T xr xb ≤ μ

/-- Two nodes `xr` (red) and `xb` (blue) are mergeable under threshold `μ` iff for every suffix
`w` such that both `xb ++ w` and `xr ++ w` belong to the observation tree, the pair
`(xr ++ w, xb ++ w)` is consistent under `μ` (`main.tex:271`). -/
def Mergeable (P : List α → ℝ) (T : PrefixTree α) (μ : ℝ) (xr xb : List α) : Prop :=
  ∀ w : List α, xb ++ w ∈ T.nodes → xr ++ w ∈ T.nodes →
    Consistent P T μ (xr ++ w) (xb ++ w)

theorem Mergeable.refl {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    {T : PrefixTree α} (hsum : ∑ y ∈ T.nodes, P y ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) (x : List α) :
    Mergeable P T μ x x := by
  intro w hw _
  unfold Consistent
  rw [consistencyDist_self_eq_zero hnonneg hsum hw]
  exact hμ

theorem Mergeable.consistent_self {P : List α → ℝ} {T : PrefixTree α} {μ : ℝ}
    {xr xb : List α} (hm : Mergeable P T μ xr xb) (hb : xb ∈ T.nodes) (hr : xr ∈ T.nodes) :
    Consistent P T μ xr xb := by
  simpa using hm [] (by simpa using hb) (by simpa using hr)

theorem Mergeable.mono {P : List α → ℝ} {T : PrefixTree α} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    {xr xb : List α} (hm : Mergeable P T μ₁ xr xb) : Mergeable P T μ₂ xr xb :=
  fun w hbw hrw ↦ (hm w hbw hrw).trans hμ

/-- The blue fringe of a red core `R ⊆ T.nodes`: all non-red nodes in `T` whose immediate parent
lies in `R` (`main.tex:263`). -/
def blueFringe (T : PrefixTree α) (R : Finset (List α)) : Finset (List α) :=
  (R.biUnion fun r ↦ Finset.univ.image fun a : α ↦ r ++ [a]).filter
    (fun q ↦ q ∈ T.nodes ∧ q ∉ R)

theorem mem_blueFringe_iff (T : PrefixTree α) (R : Finset (List α)) (q : List α) :
    q ∈ blueFringe T R ↔ q ∈ T.nodes ∧ q ∉ R ∧ ∃ r ∈ R, ∃ a : α, r ++ [a] = q := by
  simp only [blueFringe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
    true_and]
  tauto

/-- A subset `B ⊆ Q` of states of a `PartialDA` is a complete basis iff `start ∈ B` and every
transition `τ(q, a)` from `q ∈ B` lands in `B` (`main.tex:273`). -/
def IsCompleteBasis {Q : Type*} (M : PartialDA Q α) (B : Set Q) : Prop :=
  M.start ∈ B ∧ ∀ q ∈ B, ∀ a : α, ∃ q' ∈ B, M.tr q a = some q'

/-- Any complete basis `B` equipped with valid transition and stopping probabilities on `B`
defines a total `PDFA B α`. -/
noncomputable def IsCompleteBasis.toPDFA {Q : Type*} {M : PartialDA Q α} {B : Set Q}
    (hB : IsCompleteBasis M B) (tp : B → α → ℝ) (sp : B → ℝ)
    (htp : ∀ q a, 0 ≤ tp q a) (hsp : ∀ q, 0 ≤ sp q)
    (hsum : ∀ q, ∑ a : α, tp q a + sp q = 1) : PDFA B α where
  tr q a := ⟨(hB.2 q.1 q.2 a).choose, (hB.2 q.1 q.2 a).choose_spec.1⟩
  start := ⟨M.start, hB.1⟩
  transProb := tp
  stopProb := sp
  transProb_nonneg := htp
  stopProb_nonneg := hsp
  sum_prob := hsum

/-! ### Algorithm 6: Merge Layer (`main.tex:275-307`) -/

/-- Operation chosen for a blue node during Algorithm 6 (`Merge layer`, `main.tex:283-297`). -/
inductive MergeOp (α : Type*) where
  /-- Merge the blue node with the given red node. -/
  | merge (target : List α)
  /-- Promote the blue node to a new red node. -/
  | turnRed
  deriving DecidableEq

/-- Intended Algorithm 6 selection (`main.tex:273, 283-297`): for a blue node `qb`, select a
mergeable red node `qr ∈ R` minimizing `consistencyDist P T qr qb`, or `turnRed` if no red node
in `R` is mergeable with `qb`. -/
noncomputable def chooseMergeOp (P : List α → ℝ) (T : PrefixTree α) (R : Finset (List α))
    (μ : ℝ) (qb : List α) : MergeOp α := by
  classical
  let candidates : Finset (List α) := R.filter fun qr ↦ Mergeable P T μ qr qb
  exact if hne : candidates.Nonempty then
    MergeOp.merge (candidates.exists_min_image (fun qr ↦ consistencyDist P T qr qb) hne).choose
  else
    MergeOp.turnRed

/-- Exact optimality specification of `chooseMergeOp` (Algorithm 6, `main.tex:273, 283-297`). -/
theorem chooseMergeOp_spec (P : List α → ℝ) (T : PrefixTree α) (R : Finset (List α))
    (μ : ℝ) (qb : List α) :
    match chooseMergeOp P T R μ qb with
    | MergeOp.merge qr =>
        qr ∈ R ∧ Mergeable P T μ qr qb ∧
          ∀ qr' ∈ R, Mergeable P T μ qr' qb →
            consistencyDist P T qr qb ≤ consistencyDist P T qr' qb
    | MergeOp.turnRed =>
        ∀ qr ∈ R, ¬ Mergeable P T μ qr qb := by
  classical
  unfold chooseMergeOp
  dsimp only
  split_ifs with hne
  · dsimp only
    have hspec :=
      (Finset.exists_min_image _ (fun qr ↦ consistencyDist P T qr qb) hne).choose_spec
    have hmem := Finset.mem_filter.1 hspec.1
    refine ⟨hmem.1, hmem.2, fun qr' hqr' hm' ↦ hspec.2 qr' (Finset.mem_filter.2 ⟨hqr', hm'⟩)⟩
  · dsimp only
    intro qr hqr hm
    exact hne ⟨qr, Finset.mem_filter.2 ⟨hqr, hm⟩⟩

/-- Literal condition from Algorithm 6 (`main.tex:284, 287`): initialized with `s_min = 0` and
guard `Mergeable P T μ qr qb ∧ consistencyDist P T qr qb < 0`. -/
def literalAlg6Admits (P : List α → ℝ) (T : PrefixTree α) (μ : ℝ) (qr qb : List α) : Prop :=
  Mergeable P T μ qr qb ∧ consistencyDist P T qr qb < 0

/-- Under the literal pseudocode `s_min ← 0` and `score < s_min` (`main.tex:284, 287`), no red
node ever satisfies the merge guard because `consistencyDist ≥ 0`. -/
theorem not_literalAlg6Admits (P : List α → ℝ) (T : PrefixTree α) (μ : ℝ) (qr qb : List α) :
    ¬ literalAlg6Admits P T μ qr qb := by
  rintro ⟨-, hlt⟩
  linarith [consistencyDist_nonneg P T qr qb]

omit [Fintype α] in
/-- Complete-basis closure (`main.tex:307`): if `R` contains the root `[]` and every outgoing edge
`(r, a)` from `r ∈ R` that leaves `R` is merged into a chosen red node `mergeTarget r a ∈ R`, then
the merged partial automaton has `R` as a complete basis. -/
theorem all_blue_mergeable_complete_basis (R : Finset (List α)) (hroot : [] ∈ R)
    (mergeTarget : List α → α → List α)
    (htarget : ∀ r ∈ R, ∀ a : α, r ++ [a] ∉ R → mergeTarget r a ∈ R) :
    let M : PartialDA (List α) α :=
      { start := []
        tr := fun q a ↦
          if q ∈ R then
            if q ++ [a] ∈ R then some (q ++ [a]) else some (mergeTarget q a)
          else none }
    IsCompleteBasis M (R : Set (List α)) := by
  refine ⟨hroot, fun q hq a ↦ ?_⟩
  have hqR : q ∈ R := hq
  by_cases hstep : q ++ [a] ∈ R
  · exact ⟨q ++ [a], hstep, by simp [hqR, hstep]⟩
  · exact ⟨mergeTarget q a, htarget q hqR a hstep, by simp [hqR, hstep]⟩

end ConsistencyAndMerging

/-! ### Section 3.3: Equivalence Queries, Counterexample Processing, and Algorithm 7 -/

/-- Outcome of one outer iteration of Algorithm 7 (`Main routine`, `main.tex:317-347`). -/
inductive MainOutcome (Q α : Type*) [Fintype α] where
  /-- An equivalent hypothesis `H` was found and returned. -/
  | terminated (H : PDFA Q α)
  /-- Continue with the updated observation tree (extended fringe, plus optional counterexample). -/
  | continueWith (T : PrefixTree α)

section EquivalenceAndCounterexamples

variable {Q α : Type*} [Fintype α]

/-- Equivalence between target `P` and hypothesis `H` under error bound `μ` (`main.tex:311`):
`∀ x ∈ Σ*, |P(x) - π_H(x)| ≤ μ`. -/
def IsEquivalent (P : List α → ℝ) (H : PDFA Q α) (μ : ℝ) : Prop :=
  ∀ x : List α, |P x - H.stringProb x| ≤ μ

/-- A counterexample `x_cex` returned by the equivalence teacher (`main.tex:313`):
`|P(x_cex) - π_H(x_cex)| > μ`. -/
def IsCounterexample (P : List α → ℝ) (H : PDFA Q α) (μ : ℝ) (x : List α) : Prop :=
  μ < |P x - H.stringProb x|

theorem not_isEquivalent_iff_exists_counterexample (P : List α → ℝ) (H : PDFA Q α) (μ : ℝ) :
    ¬ IsEquivalent P H μ ↔ ∃ x : List α, IsCounterexample P H μ x := by
  simp only [IsEquivalent, IsCounterexample, not_forall, not_le]

/-- **Section 3.3 Counterexample Parsing Theorem** (`main.tex:315`): if hypothesis `H` respects
error bound `μ` on all strings currently in the observation tree `T`, then any counterexample
`x_cex` lies outside `T` and parsing `x_cex` from the root of `T` reaches a unique first index
`i < x_cex.length` where `x_cex.take i ∈ T.nodes` and transition `τ(q_i, x_cex[i])` is undefined
(`x_cex.take (i + 1) ∉ T.nodes`). -/
theorem counterexample_hits_undefined {P : List α → ℝ} {H : PDFA Q α} {μ : ℝ}
    {T : PrefixTree α} (hagree : ∀ y ∈ T.nodes, |P y - H.stringProb y| ≤ μ)
    {x : List α} (hcex : IsCounterexample P H μ x) :
    x ∉ T.nodes ∧
      ∃! i : ℕ, i < x.length ∧ x.take i ∈ T.nodes ∧ x.take (i + 1) ∉ T.nodes := by
  have hx_notmem : x ∉ T.nodes := by
    intro hx
    exact not_lt_of_ge (hagree x hx) hcex
  refine ⟨hx_notmem, ?_⟩
  classical
  have hex : ∃ k : ℕ, x.take k ∉ T.nodes := ⟨x.length, by simpa using hx_notmem⟩
  let m : ℕ := Nat.find hex
  have hm_notmem : x.take m ∉ T.nodes := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, List.take_zero] at hm_notmem
    exact hm_notmem T.nil_mem
  have hm_le : m ≤ x.length := Nat.find_min' hex (by simpa using hx_notmem)
  let i : ℕ := m - 1
  have hi_lt : i < x.length := by omega
  have hi_mem : x.take i ∈ T.nodes := by
    by_contra hnot
    exact Nat.find_min hex (show i < m by omega) hnot
  have hi_succ_notmem : x.take (i + 1) ∉ T.nodes := by
    have : i + 1 = m := Nat.sub_add_cancel hm_pos
    rwa [this]
  refine ⟨i, ⟨hi_lt, hi_mem, hi_succ_notmem⟩, ?_⟩
  intro j ⟨hj_lt, hj_mem, hj_succ⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j + 1 ≤ i := by omega
    have htake_eq : (x.take i).take (j + 1) = x.take (j + 1) := by
      rw [List.take_take, Nat.min_eq_left hle]
    have hmem' : x.take (j + 1) ∈ T.nodes := by
      rw [← htake_eq]
      exact T.take_mem hi_mem (j + 1)
    exact hj_succ hmem'
  · have hle : i + 1 ≤ j := by omega
    have htake_eq : (x.take j).take (i + 1) = x.take (i + 1) := by
      rw [List.take_take, Nat.min_eq_left hle]
    have hmem' : x.take (i + 1) ∈ T.nodes := by
      rw [← htake_eq]
      exact T.take_mem hj_mem (i + 1)
    exact hi_succ_notmem hmem'

omit [Fintype α] in
/-- Counterexample processing (`main.tex:315`): add all missing nodes along the counterexample
path `x_cex` to the observation tree. -/
def processCounterexample [DecidableEq α] (T : PrefixTree α) (x : List α) : PrefixTree α :=
  T.addPath x

omit [Fintype α] in
theorem processCounterexample_strict_ssubset [DecidableEq α] {T : PrefixTree α} {x : List α}
    (hx : x ∉ T.nodes) :
    T.nodes ⊂ (processCounterexample T x).nodes ∧ x ∈ (processCounterexample T x).nodes := by
  have hmem : x ∈ (processCounterexample T x).nodes := T.mem_addPath_self x
  have hsub : T.nodes ⊆ (processCounterexample T x).nodes := T.subset_addPath x
  refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hx (heq ▸ hmem)⟩, hmem⟩

/-- One outer iteration of Algorithm 7 (`main.tex:325-344`): extend the fringe of `T`, and if a
hypothesis fails equivalence with counterexample `x_cex`, insert `x_cex` into the observation tree.
-/
def mainLoopStep [DecidableEq α] (T : PrefixTree α) (cex : Option (List α)) : PrefixTree α :=
  let T₁ := T.extendFringe
  match cex with
  | none => T₁
  | some x => processCounterexample T₁ x

theorem fullTree_subset_mainLoop_iterate [DecidableEq α] (cexs : ℕ → Option (List α)) :
    let trees : ℕ → PrefixTree α := fun d ↦
      Nat.rec PrefixTree.root (fun k T ↦ mainLoopStep T (cexs k)) d
    ∀ d : ℕ, (PrefixTree.fullTree d).nodes ⊆ (trees d).nodes := by
  intro trees d
  induction d with
  | zero =>
    rw [PrefixTree.fullTree_zero]
    exact Subset.rfl
  | succ d ih =>
    intro y hy
    have hstep : y ∈ (trees d).extendFringe.nodes := by
      rw [PrefixTree.fullTree_succ, PrefixTree.mem_extendFringe_iff] at hy
      rw [PrefixTree.mem_extendFringe_iff]
      rcases hy with h | ⟨q, hq, a, rfl⟩
      · exact Or.inl (ih h)
      · exact Or.inr ⟨q, ih hq, a, rfl⟩
    change y ∈ (mainLoopStep (trees d) (cexs d)).nodes
    unfold mainLoopStep
    cases cexs d with
    | none => exact hstep
    | some x => exact (trees d).extendFringe.subset_addPath x hstep

/-- **Algorithm 7 Exhaustion Theorem**: an unbounded sequence of outer iterations of Algorithm 7
(each calling `ExtendFringe` and optionally processing a counterexample) produces an exhausting
sequence of observation trees, so Lemmas 2–3 and Theorem 1 apply directly to Algorithm 7. -/
theorem mainLoop_trees_exhausting [DecidableEq α] (cexs : ℕ → Option (List α)) :
    PrefixTree.IsExhausting
      (fun d ↦ Nat.rec PrefixTree.root (fun k T ↦ mainLoopStep T (cexs k)) d) :=
  PrefixTree.isExhausting_of_fullTree_subset (fullTree_subset_mainLoop_iterate cexs)

end EquivalenceAndCounterexamples

end Papers.arxiv_2406_18328
