module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.Confidence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Memory-Saving Monitor and Proposition 2

This module formalizes Section 5 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`):

- The sorted SCC sequence `sccSeq π` and size-bounded suffix `sccSeqBound π k` (`Definition 11`,
  `main.tex:932-934`).
- The memory-saving monitor state machine `MemSavingState`, transition function `memSavingStep`,
  and both the `r₀`-initialized run `memSavingRun` and literal empty-initialized run
  `memSavingRunEmpty` (`main.tex:941-955`).
- **Proposition 2, Part (1) (`prop_memSaving_limit`, `main.tex:961`)**: Almost-sure convergence
  `Pr_M(liminf_{i → ∞} γ'(ρ^{≤ i}) = ∞) = 1` for every finite-state Markov chain `M` and every
  `pmin ∈ (0, 1]`.
- **Proposition 2, Part (2) Refutation (`prop_memSaving_size_refutation`,
  `prop_memSaving_size_refutation_emptyInit`, `prop_memSaving_size_unbounded`, `main.tex:962`)**:
  Under all standing hypotheses of the paper (genuine LTL formula `F P`, recognizing DRA `A`,
  finite-state product chain `A ⊗ M_base` with `HasMinProb pmin` for every `pmin ∈ (0, 1]`,
  positive-probability trace), the claimed bound `size(scc) ≤ maxSccSize(M)` is false under both
  initializations; in fact `size(scc)` can exceed any bound `K` while `maxSccSize(M) = 1`.
- True upper bound `memSaving_size_le_card_states`: `size(scc) ≤ M.states.card` at all times.

## Main definitions

- `Papers.arxiv_2508_07963.longestSuffixBySize`, `sccSeq`, `sccSeqBound`
- `Papers.arxiv_2508_07963.MemSavingState`, `memSavingInit`, `memSavingEmptyInit`,
  `memSavingStep`, `memSavingRun`, `memSavingRunEmpty`, `memSavingConfidence`

## Main results

- `Papers.arxiv_2508_07963.prop_memSaving_limit` (Proposition 2, Part 1)
- `Papers.arxiv_2508_07963.prop_memSaving_size_refutation` (Refutation of Proposition 2, Part 2)
- `Papers.arxiv_2508_07963.prop_memSaving_size_refutation_emptyInit`
- `Papers.arxiv_2508_07963.prop_memSaving_size_unbounded`
- `Papers.arxiv_2508_07963.memSaving_size_le_card_states`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 5, Proposition 2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2508_07963

/-! ### Sorted SCC Sequences `sccseq_π` and Size-Bounded Suffixes `sccseq_π[k]` (Definition 11) -/

section SccSeq

variable {S : Type*}

/-- Total number of states stored across a list of finite state sets. -/
@[expose] def listFinsetSize (L : List (Finset S)) : ℕ :=
  (L.map Finset.card).sum

/-- Longest suffix of `L` whose total cardinality `listFinsetSize` is at most `k`
(`Definition 11`, `main.tex:933`). -/
@[expose] def longestSuffixBySize : List (Finset S) → ℕ → List (Finset S)
  | [], _ => []
  | C :: rest, k =>
    if listFinsetSize (C :: rest) ≤ k then C :: rest else longestSuffixBySize rest k

/-- `longestSuffixBySize L k` is always a suffix of `L`. -/
theorem longestSuffixBySize_isSuffix (L : List (Finset S)) (k : ℕ) :
    longestSuffixBySize L k <:+ L := by
  induction L with
  | nil => exact List.suffix_refl []
  | cons C rest ih =>
    unfold longestSuffixBySize
    split_ifs
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons C rest)

/-- `longestSuffixBySize L k` has total size at most `k`. -/
theorem listFinsetSize_longestSuffixBySize_le (L : List (Finset S)) (k : ℕ) :
    listFinsetSize (longestSuffixBySize L k) ≤ k := by
  induction L with
  | nil => simp [longestSuffixBySize, listFinsetSize]
  | cons C rest ih =>
    unfold longestSuffixBySize
    split_ifs with h
    · exact h
    · exact ih

/-- `longestSuffixBySize L k` is the largest suffix of `L` with total size at most `k`. -/
theorem suffix_longestSuffixBySize_of_le {L L' : List (Finset S)} {k : ℕ}
    (hsuf : L' <:+ L) (hsize : listFinsetSize L' ≤ k) :
    L' <:+ longestSuffixBySize L k := by
  induction L with
  | nil =>
    have hnil : L' = [] := List.suffix_nil.mp hsuf
    subst hnil
    exact List.suffix_refl []
  | cons C rest ih =>
    unfold longestSuffixBySize
    split_ifs with h
    · exact hsuf
    · rcases List.suffix_cons_iff.mp hsuf with rfl | hsuf'
      · exact absurd hsize h
      · exact ih hsuf'

/-- The sequence `sccseq_π` of SCCs of `G_π` sorted in increasing order of `≼`
(`Definition 11`, `main.tex:932-934`). -/
noncomputable def sccSeq (π : FinTrace S) : List (Finset S) := by
  classical
  let sccs : Finset (Finset S) :=
    π.states.image (fun r => digraphSccFinsetOf π.traceDigraph π.states r)
  let r : Finset S → Finset S → Prop := fun C₁ C₂ =>
    DigraphSccLE π.traceDigraph (C₁ : Set S) (C₂ : Set S)
  exact sccs.toList.mergeSort (fun C₁ C₂ => decide (r C₁ C₂))

/-- The size-bounded suffix `sccseq_π[k]` (`Definition 11`, `main.tex:933`). -/
noncomputable def sccSeqBound (π : FinTrace S) (k : ℕ) : List (Finset S) :=
  longestSuffixBySize (sccSeq π) k

end SccSeq

/-! ### The Memory-Saving Monitor State Machine (`main.tex:941-955`) -/

/-- Internal state `(bd, scc, vi)` of the memory-saving monitor (`main.tex:941-950`). -/
structure MemSavingState (S : Type*) where
  /-- Current capacity bound `bd`. -/
  bd : ℕ
  /-- Sequence `scc = S₁ ⋯ S_ℓ` of currently retained SCC approximations. -/
  scc : List (Finset S)
  /-- Visit (leave) count table `vi : S → ℕ`. -/
  vi : S → ℕ

namespace MemSavingState

variable {S : Type*}

/-- Total number of states stored in `st.scc` (`∑_{i=1}^ℓ |S_i|`). -/
@[expose] def size (st : MemSavingState S) : ℕ :=
  listFinsetSize st.scc

/-- Minimum leave count in the last SCC of `st.scc` (`0` if `st.scc` is empty or last SCC empty). -/
noncomputable def minLastLeaves (st : MemSavingState S) : ℕ := by
  classical
  exact match st.scc.getLast? with
    | none => 0
    | some B =>
      if hne : B.Nonempty then (B.image st.vi).min' (hne.image st.vi) else 0

end MemSavingState

section MemSavingAlgo

variable {S : Type*}

/-- Merge the suffix of `L` starting at the first block containing `r'` into a single block
(`S₁ ⋯ S_{ℓ'-1} (⋃_{i=ℓ'}^ℓ S_i)`, `main.tex:947`). -/
@[expose] def mergeFrom [DecidableEq S] (r' : S) : List (Finset S) → List (Finset S)
  | [] => []
  | C :: rest =>
    if r' ∈ C then [rest.foldl (· ∪ ·) C]
    else C :: mergeFrom r' rest

/-- `r₀`-initialized state of the memory-saving monitor before any transition is observed:
`bd = 1`, `scc = [{r₀}]`, `vi = 0`. -/
@[expose] def memSavingInit (r₀ : S) : MemSavingState S :=
  ⟨1, [{r₀}], fun _ => 0⟩

/-- Literal empty initialization from `main.tex:942`: `bd = 0`, `scc = []`, `vi = 0`. -/
@[expose] def memSavingEmptyInit : MemSavingState S :=
  ⟨0, [], fun _ => 0⟩

/-- One transition step `(r, r')` of the memory-saving monitor (`main.tex:943-950`). -/
def memSavingStep [DecidableEq S] (st : MemSavingState S) (r r' : S) : MemSavingState S :=
  let vi₁ : S → ℕ := Function.update st.vi r (st.vi r + 1)
  if 0 < vi₁ r' then
    ⟨st.bd, mergeFrom r' st.scc, vi₁⟩
  else if st.size < st.bd then
    ⟨st.bd, st.scc ++ [{r'}], vi₁⟩
  else
    match st.scc with
    | [] => ⟨st.bd + 1, [{r'}], vi₁⟩
    | S₁ :: rest =>
      ⟨st.bd + 1, rest ++ [{r'}], fun s => if s ∈ S₁ then 0 else vi₁ s⟩

/-- Run the memory-saving monitor along a finite trace `π` starting from `init`. -/
def memSavingRunFrom [DecidableEq S] (init : MemSavingState S) (π : FinTrace S) :
    MemSavingState S :=
  let rec go (k : ℕ) (hk : k ≤ π.len) (st : MemSavingState S) : MemSavingState S :=
    match k with
    | 0 => st
    | m + 1 =>
      let prev := go m (Nat.le_of_lt hk) st
      memSavingStep prev (π.seq (⟨m, hk⟩ : Fin π.len).castSucc) (π.seq (⟨m, hk⟩ : Fin π.len).succ)
  go π.len (le_refl π.len) init

/-- Memory-saving monitor state after observing `π` (with `r₀`-initialization `memSavingInit`). -/
def memSavingRun [DecidableEq S] (π : FinTrace S) : MemSavingState S :=
  memSavingRunFrom (memSavingInit π.first) π

/-- Memory-saving monitor state after observing `π` (with literal empty initialization). -/
def memSavingRunEmpty [DecidableEq S] (π : FinTrace S) : MemSavingState S :=
  memSavingRunFrom memSavingEmptyInit π

/-- Confidence `γ'(π) = (1 / (1 - pmin))^{m'_π}` returned by the memory-saving monitor
(`main.tex:953`). -/
noncomputable def memSavingConfidence [DecidableEq S] (pmin : ℝ) (π : FinTrace S) : ℝ≥0∞ :=
  (confidenceFactor pmin) ^ (memSavingRun π).minLastLeaves

/-- Stepping along prefixes of an infinite run `ρ`: base case `n = 0`. -/
theorem memSavingRunFrom_prefixOf_zero [DecidableEq S] (init : MemSavingState S) (ρ : ℕ → S) :
    memSavingRunFrom init (FinTrace.prefixOf ρ 0) = init := by rfl

private lemma memSavingRunFrom_go_eq [DecidableEq S] (init : MemSavingState S) (ρ : ℕ → S)
    (k : ℕ) : ∀ (n : ℕ) (hk : k ≤ n),
    memSavingRunFrom.go (FinTrace.prefixOf ρ n) k hk init =
      memSavingRunFrom init (FinTrace.prefixOf ρ k) := by
  induction k with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro n hk
    change memSavingStep (memSavingRunFrom.go (FinTrace.prefixOf ρ n) m (Nat.le_of_lt hk) init)
        (ρ m) (ρ (m + 1)) =
      memSavingStep (memSavingRunFrom.go (FinTrace.prefixOf ρ (m + 1)) m (Nat.le_succ m) init)
        (ρ m) (ρ (m + 1))
    rw [ih n (Nat.le_of_lt hk), ih (m + 1) (Nat.le_succ m)]

/-- Stepping along prefixes of an infinite run `ρ`: recursive step `n + 1`. -/
theorem memSavingRunFrom_prefixOf_succ [DecidableEq S] (init : MemSavingState S)
    (ρ : ℕ → S) (n : ℕ) :
    memSavingRunFrom init (FinTrace.prefixOf ρ (n + 1)) =
      memSavingStep (memSavingRunFrom init (FinTrace.prefixOf ρ n)) (ρ n) (ρ (n + 1)) := by
  change memSavingStep (memSavingRunFrom.go (FinTrace.prefixOf ρ (n + 1)) n (Nat.le_succ n) init)
    (ρ n) (ρ (n + 1)) = _
  rw [memSavingRunFrom_go_eq init ρ n (n + 1) (Nat.le_succ n)]

/-- `memSavingRun (prefixOf ρ 0) = memSavingInit (ρ 0)`. -/
theorem memSavingRun_prefixOf_zero [DecidableEq S] (ρ : ℕ → S) :
    memSavingRun (FinTrace.prefixOf ρ 0) = memSavingInit (ρ 0) := by rfl

/-- Recursive step for `memSavingRun` along prefixes of `ρ`. -/
theorem memSavingRun_prefixOf_succ [DecidableEq S] (ρ : ℕ → S) (n : ℕ) :
    memSavingRun (FinTrace.prefixOf ρ (n + 1)) =
      memSavingStep (memSavingRun (FinTrace.prefixOf ρ n)) (ρ n) (ρ (n + 1)) :=
  memSavingRunFrom_prefixOf_succ (memSavingInit (ρ 0)) ρ n

/-! ### Invariants of `mergeFrom` and `memSavingStep` -/

private lemma mem_foldl_union_iff [DecidableEq S] (L : List (Finset S)) (acc : Finset S) (x : S) :
    x ∈ L.foldl (· ∪ ·) acc ↔ x ∈ acc ∨ ∃ C ∈ L, x ∈ C := by
  induction L generalizing acc with
  | nil => simp
  | cons C rest ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

private lemma card_foldl_union_of_pairwise [DecidableEq S] (L : List (Finset S)) (acc : Finset S)
    (hacc : ∀ C ∈ L, Disjoint acc C) (hpw : L.Pairwise Disjoint) :
    (L.foldl (· ∪ ·) acc).card = acc.card + listFinsetSize L := by
  induction L generalizing acc with
  | nil => simp [listFinsetSize]
  | cons C rest ih =>
    have hdisj_C : Disjoint acc C := hacc C List.mem_cons_self
    have hpw_C : ∀ D ∈ rest, Disjoint C D := (List.pairwise_cons.mp hpw).1
    have hpw_rest : rest.Pairwise Disjoint := (List.pairwise_cons.mp hpw).2
    have hdisj_accC : ∀ D ∈ rest, Disjoint (acc ∪ C) D := fun D hD =>
      Finset.disjoint_union_left.mpr ⟨hacc D (List.mem_cons_of_mem C hD), hpw_C D hD⟩
    simp only [List.foldl_cons, listFinsetSize, List.map_cons, List.sum_cons]
    rw [ih (acc ∪ C) hdisj_accC hpw_rest, Finset.card_union_of_disjoint hdisj_C]
    dsimp [listFinsetSize]
    omega

private lemma mergeFrom_ne_nil [DecidableEq S] (r' : S) {L : List (Finset S)} (hne : L ≠ []) :
    mergeFrom r' L ≠ [] := by
  cases L with
  | nil => exact absurd rfl hne
  | cons C rest =>
    unfold mergeFrom
    split_ifs <;> simp

private lemma mem_mergeFrom_union_iff [DecidableEq S] (r' : S) (L : List (Finset S)) (x : S) :
    (∃ C ∈ mergeFrom r' L, x ∈ C) ↔ (∃ C ∈ L, x ∈ C) := by
  induction L with
  | nil => simp [mergeFrom]
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · simp [mem_foldl_union_iff]
    · simp only [List.mem_cons, exists_eq_or_imp, ih]

private lemma mergeFrom_pairwise_disjoint [DecidableEq S] (r' : S) {L : List (Finset S)}
    (hpw : L.Pairwise Disjoint) : (mergeFrom r' L).Pairwise Disjoint := by
  induction L with
  | nil => simp [mergeFrom]
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · simp
    · rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun D hD => ?_, ih hpw.2⟩
      rw [Finset.disjoint_left]
      intro x hxC hxD
      obtain ⟨E, hE, hxE⟩ := (mem_mergeFrom_union_iff r' rest x).mp ⟨D, hD, hxD⟩
      exact Finset.disjoint_left.mp (hpw.1 E hE) hxC hxE

private lemma mergeFrom_nonempty_blocks [DecidableEq S] (r' : S) {L : List (Finset S)}
    (hne : ∀ C ∈ L, C.Nonempty) : ∀ C ∈ mergeFrom r' L, C.Nonempty := by
  induction L with
  | nil => simp [mergeFrom]
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · intro D hD
      rw [List.mem_singleton.mp hD]
      exact ⟨r', (mem_foldl_union_iff rest C r').mpr (Or.inl h)⟩
    · intro D hD
      rcases List.mem_cons.mp hD with hDC | hD'
      · rw [hDC]; exact hne C List.mem_cons_self
      · exact ih (fun E hE => hne E (List.mem_cons_of_mem C hE)) D hD'

private lemma mergeFrom_size [DecidableEq S] (r' : S) {L : List (Finset S)}
    (hpw : L.Pairwise Disjoint) : listFinsetSize (mergeFrom r' L) = listFinsetSize L := by
  induction L with
  | nil => simp [mergeFrom, listFinsetSize]
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · rw [List.pairwise_cons] at hpw
      simp only [listFinsetSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      exact card_foldl_union_of_pairwise rest C hpw.1 hpw.2
    · rw [List.pairwise_cons] at hpw
      change C.card + listFinsetSize (mergeFrom r' rest) = C.card + listFinsetSize rest
      rw [ih hpw.2]

private lemma mem_getLast_mergeFrom [DecidableEq S] {r' : S} {L : List (Finset S)}
    (hne : L ≠ []) (hr' : ∃ C ∈ L, r' ∈ C) :
    r' ∈ (mergeFrom r' L).getLast (mergeFrom_ne_nil r' hne) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · simp only [List.getLast_singleton]
      exact (mem_foldl_union_iff rest C r').mpr (Or.inl h)
    · have hrest_ex : ∃ D ∈ rest, r' ∈ D := by
        rcases hr' with ⟨D, hD, hrD⟩
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact absurd hrD h
        · exact ⟨D, hD', hrD⟩
      have hrest_ne : rest ≠ [] := by
        rintro rfl; rcases hrest_ex with ⟨_, hmem, _⟩; exact List.not_mem_nil hmem
      have hm_ne : mergeFrom r' rest ≠ [] := mergeFrom_ne_nil r' hrest_ne
      rw [List.getLast_cons hm_ne]
      exact ih hrest_ne hrest_ex

/-- Structural invariant maintained by `memSavingRun` along any positive-transition path of `M`. -/
private structure MemSavingInv (M : FinMarkovChain S) (st : MemSavingState S) (curr : S) :
    Prop where
  scc_ne : st.scc ≠ []
  blocks_ne : ∀ C ∈ st.scc, C.Nonempty
  pw_disj : st.scc.Pairwise Disjoint
  blocks_sub : ∀ C ∈ st.scc, C ⊆ M.states
  curr_mem_last : curr ∈ st.scc.getLast scc_ne
  size_le_bd : st.size ≤ st.bd
  vi_pos_imp_mem : ∀ s, 0 < st.vi s → ∃ C ∈ st.scc, s ∈ C
  mem_imp_vi_pos_or_curr : ∀ C ∈ st.scc, ∀ s ∈ C, s ≠ curr → 0 < st.vi s
  scc_ordered : ∀ (i j : ℕ) (hi : i < st.scc.length) (hj : j < st.scc.length),
    i ≤ j → ∀ u ∈ st.scc[i], ∀ v ∈ st.scc[j], DigraphReaches M.supportDigraph u v

private lemma memSavingInv_size_le_card {M : FinMarkovChain S} {st : MemSavingState S} {curr : S}
    (hinv : MemSavingInv M st curr) : st.size ≤ M.states.card := by
  classical
  have hfold : ∀ (L : List (Finset S)), L.Pairwise Disjoint → (∀ C ∈ L, C ⊆ M.states) →
      listFinsetSize L ≤ M.states.card := by
    intro L hpw hsub
    have hcard := card_foldl_union_of_pairwise L ∅ (fun _ _ => Finset.disjoint_empty_left _) hpw
    rw [Finset.card_empty, zero_add] at hcard
    rw [← hcard]
    refine Finset.card_le_card fun x hx => ?_
    rcases (mem_foldl_union_iff L ∅ x).mp hx with h0 | ⟨C, hC, hxC⟩
    · exact absurd h0 (Finset.notMem_empty x)
    · exact hsub C hC hxC
  exact hfold st.scc hinv.pw_disj hinv.blocks_sub

private lemma memSavingInv_init {M : FinMarkovChain S} {r₀ : S} (hr₀ : r₀ ∈ M.states) :
    MemSavingInv M (memSavingInit r₀) r₀ where
  scc_ne := by simp [memSavingInit]
  blocks_ne := by simp [memSavingInit]
  pw_disj := by simp [memSavingInit]
  blocks_sub := by
    intro C hC
    simp only [memSavingInit, List.mem_singleton] at hC
    subst hC
    exact Finset.singleton_subset_iff.mpr hr₀
  curr_mem_last := by simp [memSavingInit]
  size_le_bd := by simp [memSavingInit, MemSavingState.size, listFinsetSize]
  vi_pos_imp_mem := by intro s h; simp [memSavingInit] at h
  mem_imp_vi_pos_or_curr := by
    intro C hC s hs hne
    simp only [memSavingInit, List.mem_singleton] at hC
    subst hC
    exact absurd (Finset.mem_singleton.mp hs) hne
  scc_ordered := by
    intro i j hi hj _ u hu v hv
    simp only [memSavingInit, List.length_singleton] at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp only [memSavingInit, List.getElem_singleton, Finset.mem_singleton] at hu hv
    rw [hu, hv]
    exact digraphReaches_refl _ _

private lemma mergeFrom_ordered [DecidableEq S] {M : FinMarkovChain S} {r r' : S}
    {L : List (Finset S)} (hne : L ≠ []) (hcurr : r ∈ L.getLast hne)
    (hadj : M.supportDigraph.Adj r r')
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i ≤ j → ∀ u ∈ L[i], ∀ v ∈ L[j], DigraphReaches M.supportDigraph u v) :
    ∀ (i j : ℕ) (hi : i < (mergeFrom r' L).length) (hj : j < (mergeFrom r' L).length),
      i ≤ j → ∀ u ∈ (mergeFrom r' L)[i], ∀ v ∈ (mergeFrom r' L)[j],
        DigraphReaches M.supportDigraph u v := by
  induction L with
  | nil => exact absurd rfl hne
  | cons C rest ih =>
    unfold mergeFrom
    split_ifs with h
    · intro i j hi hj _ u hu v hv
      simp only [List.length_singleton] at hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp only [List.getElem_singleton, mem_foldl_union_iff] at hu hv
      have hu_reach_r : DigraphReaches M.supportDigraph u r := by
        have hr_last : r ∈ (C :: rest)[(C :: rest).length - 1]'(by simp) := by
          simpa [List.getLast_eq_getElem] using hcurr
        rcases hu with huC | ⟨D, hD, huD⟩
        · exact hord 0 ((C :: rest).length - 1) (by simp) (by simp) (Nat.zero_le _) u huC r hr_last
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
          exact hord (k + 1) ((C :: rest).length - 1) (by simp; omega) (by simp)
            (by simp; omega) u huD r hr_last
      have hr'_reach_v : DigraphReaches M.supportDigraph r' v := by
        rcases hv with hvC | ⟨D, hD, hvD⟩
        · exact hord 0 0 (by simp) (by simp) (le_refl 0) r' h v hvC
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hD
          exact hord 0 (k + 1) (by simp) (by simp; omega) (Nat.zero_le _) r' h v hvD
      exact digraphReaches_trans hu_reach_r
        (digraphReaches_trans (digraphReaches_single hadj) hr'_reach_v)
    · cases rest with
      | nil =>
        intro i j hi hj hij u hu v hv
        simp only [mergeFrom, List.length_singleton] at hi hj
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        exact hord 0 0 (by simp) (by simp) (le_refl 0) u hu v hv
      | cons D rest' =>
        have hrest_ne : D :: rest' ≠ [] := List.cons_ne_nil _ _
        have hcurr' : r ∈ (D :: rest').getLast hrest_ne := by
          simpa [List.getLast_cons hrest_ne] using hcurr
        have hord' : ∀ (i j : ℕ) (hi : i < (D :: rest').length) (hj : j < (D :: rest').length),
            i ≤ j → ∀ u ∈ (D :: rest')[i], ∀ v ∈ (D :: rest')[j],
              DigraphReaches M.supportDigraph u v := fun i j hi hj hij =>
          hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        have hih := ih hrest_ne hcurr' hord'
        intro i j hi hj hij u hu v hv
        cases i with
        | zero =>
          cases j with
          | zero =>
            exact hord 0 0 (by simp) (by simp) (le_refl 0) u hu v hv
          | succ j' =>
            simp only [List.getElem_cons_zero] at hu
            simp only [List.getElem_cons_succ] at hv
            have hv_ex : ∃ E ∈ mergeFrom r' (D :: rest'), v ∈ E :=
              ⟨(mergeFrom r' (D :: rest'))[j']'(by simp at hj; omega),
                List.getElem_mem _, hv⟩
            obtain ⟨F, hF, hvF⟩ := (mem_mergeFrom_union_iff r' (D :: rest') v).mp hv_ex
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
            exact hord 0 (k + 1) (by simp) (Nat.succ_lt_succ hk) (Nat.zero_le _) u hu v hvF
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ] at hu hv
            exact hih i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega) u hu v hv

private lemma memSavingInv_step [DecidableEq S] {M : FinMarkovChain S} {st : MemSavingState S}
    {r r' : S} (hinv : MemSavingInv M st r) (hadj : 0 < M.trans r r') :
    MemSavingInv M (memSavingStep st r r') r' := by
  have hr'_mem : r' ∈ M.states := by
    by_contra hnot
    rw [M.trans_eq_zero_of_not_mem r r' (Or.inr hnot)] at hadj
    exact lt_irrefl 0 hadj
  let vi₁ : S → ℕ := Function.update st.vi r (st.vi r + 1)
  have hvi₁_iff : ∀ s, 0 < vi₁ s ↔ ∃ C ∈ st.scc, s ∈ C := by
    intro s
    by_cases hsr : s = r
    · subst hsr
      simp only [vi₁, Function.update_self, Nat.succ_pos, true_iff]
      exact ⟨st.scc.getLast hinv.scc_ne, List.getLast_mem hinv.scc_ne, hinv.curr_mem_last⟩
    · simp only [vi₁, Function.update_of_ne hsr]
      exact ⟨hinv.vi_pos_imp_mem s, fun ⟨C, hC, hsC⟩ => hinv.mem_imp_vi_pos_or_curr C hC s hsC hsr⟩
  unfold memSavingStep
  dsimp only
  split_ifs with h1 h2
  · -- Branch 1: `0 < vi₁ r'`
    have hr'_in : ∃ C ∈ st.scc, r' ∈ C := (hvi₁_iff r').mp h1
    refine
      { scc_ne := mergeFrom_ne_nil r' hinv.scc_ne
        blocks_ne := mergeFrom_nonempty_blocks r' hinv.blocks_ne
        pw_disj := mergeFrom_pairwise_disjoint r' hinv.pw_disj
        blocks_sub := fun C hC x hx => by
          obtain ⟨D, hD, hxD⟩ := (mem_mergeFrom_union_iff r' st.scc x).mp ⟨C, hC, hx⟩
          exact hinv.blocks_sub D hD hxD
        curr_mem_last := mem_getLast_mergeFrom hinv.scc_ne hr'_in
        size_le_bd := by
          change listFinsetSize (mergeFrom r' st.scc) ≤ st.bd
          rw [mergeFrom_size r' hinv.pw_disj]
          exact hinv.size_le_bd
        vi_pos_imp_mem := fun s hs =>
          (mem_mergeFrom_union_iff r' st.scc s).mpr ((hvi₁_iff s).mp hs)
        mem_imp_vi_pos_or_curr := fun C hC s hs _ =>
          (hvi₁_iff s).mpr ((mem_mergeFrom_union_iff r' st.scc s).mp ⟨C, hC, hs⟩)
        scc_ordered := mergeFrom_ordered hinv.scc_ne hinv.curr_mem_last
          (FinMarkovChain.supportDigraph_adj_iff.mpr hadj) hinv.scc_ordered }
  · -- Branch 2: `vi₁ r' = 0` and `st.size < st.bd`
    have hr'_not : ∀ C ∈ st.scc, r' ∉ C := fun C hC hr'C => h1 ((hvi₁_iff r').mpr ⟨C, hC, hr'C⟩)
    refine
      { scc_ne := by simp
        blocks_ne := fun C hC => by
          rcases List.mem_append.mp hC with hC1 | hC2
          · exact hinv.blocks_ne C hC1
          · rw [List.mem_singleton.mp hC2]; exact Finset.singleton_nonempty r'
        pw_disj := by
          rw [List.pairwise_append]
          refine ⟨hinv.pw_disj, by simp, fun C hC D hD => ?_⟩
          rw [List.mem_singleton.mp hD, Finset.disjoint_singleton_right]
          exact hr'_not C hC
        blocks_sub := fun C hC => by
          rcases List.mem_append.mp hC with hC1 | hC2
          · exact hinv.blocks_sub C hC1
          · rw [List.mem_singleton.mp hC2]; exact Finset.singleton_subset_iff.mpr hr'_mem
        curr_mem_last := by simp
        size_le_bd := by
          change listFinsetSize (st.scc ++ [{r'}]) ≤ st.bd
          simp only [listFinsetSize, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Finset.card_singleton]
          exact Nat.succ_le_of_lt h2
        vi_pos_imp_mem := fun s hs => by
          obtain ⟨C, hC, hsC⟩ := (hvi₁_iff s).mp hs
          exact ⟨C, List.mem_append_left _ hC, hsC⟩
        mem_imp_vi_pos_or_curr := fun C hC s hs hne => by
          rcases List.mem_append.mp hC with hC1 | hC2
          · exact (hvi₁_iff s).mpr ⟨C, hC1, hs⟩
          · rw [List.mem_singleton.mp hC2] at hs
            exact absurd (Finset.mem_singleton.mp hs) hne
        scc_ordered := fun i j hi hj hij u hu v hv => by
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hj_last : j = st.scc.length
          · subst hj_last
            have hv' : v = r' := by
              rw [List.getElem_append_right (le_refl _)] at hv
              simpa using hv
            subst v
            by_cases hi_last : i = st.scc.length
            · subst hi_last
              have hu' : u = r' := by
                rw [List.getElem_append_right (le_refl _)] at hu
                simpa using hu
              subst u
              exact digraphReaches_refl _ _
            · have hi' : i < st.scc.length := by omega
              rw [List.getElem_append_left hi'] at hu
              have hr_last : r ∈ st.scc[st.scc.length - 1]'(Nat.sub_lt
                  (List.length_pos_of_ne_nil hinv.scc_ne) Nat.zero_lt_one) := by
                simpa [List.getLast_eq_getElem] using hinv.curr_mem_last
              exact digraphReaches_trans
                (hinv.scc_ordered i (st.scc.length - 1) hi' _ (by omega) u hu r hr_last)
                (digraphReaches_single (FinMarkovChain.supportDigraph_adj_iff.mpr hadj))
          · have hj' : j < st.scc.length := by omega
            have hi' : i < st.scc.length := by omega
            rw [List.getElem_append_left hi'] at hu
            rw [List.getElem_append_left hj'] at hv
            exact hinv.scc_ordered i j hi' hj' hij u hu v hv }
  · -- Branch 3: `vi₁ r' = 0` and `st.size = st.bd`
    have hr'_not : ∀ C ∈ st.scc, r' ∉ C := fun C hC hr'C => h1 ((hvi₁_iff r').mpr ⟨C, hC, hr'C⟩)
    cases hscc : st.scc with
    | nil => exact absurd hscc hinv.scc_ne
    | cons S₁ rest =>
      have hS₁_ne : S₁.Nonempty := hinv.blocks_ne S₁ (hscc ▸ List.mem_cons_self)
      have hpw_cons := List.pairwise_cons.mp (hscc ▸ hinv.pw_disj)
      refine
        { scc_ne := by simp
          blocks_ne := fun C hC => by
            rcases List.mem_append.mp hC with hC1 | hC2
            · exact hinv.blocks_ne C (hscc ▸ List.mem_cons_of_mem S₁ hC1)
            · rw [List.mem_singleton.mp hC2]; exact Finset.singleton_nonempty r'
          pw_disj := by
            rw [List.pairwise_append]
            refine ⟨hpw_cons.2, by simp, fun C hC D hD => ?_⟩
            rw [List.mem_singleton.mp hD, Finset.disjoint_singleton_right]
            exact hr'_not C (hscc ▸ List.mem_cons_of_mem S₁ hC)
          blocks_sub := fun C hC => by
            rcases List.mem_append.mp hC with hC1 | hC2
            · exact hinv.blocks_sub C (hscc ▸ List.mem_cons_of_mem S₁ hC1)
            · rw [List.mem_singleton.mp hC2]; exact Finset.singleton_subset_iff.mpr hr'_mem
          curr_mem_last := by simp
          size_le_bd := by
            change listFinsetSize (rest ++ [{r'}]) ≤ st.bd + 1
            have hsize_eq : st.size = S₁.card + listFinsetSize rest := by
              simp [MemSavingState.size, listFinsetSize, hscc]
            have hS₁_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁_ne
            have hsz := hinv.size_le_bd
            simp only [listFinsetSize, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, Finset.card_singleton] at hsize_eq ⊢
            omega
          vi_pos_imp_mem := fun s hs => by
            dsimp only at hs
            split_ifs at hs with hs1
            · omega
            · obtain ⟨C, hC, hsC⟩ := (hvi₁_iff s).mp hs
              rw [hscc] at hC
              rcases List.mem_cons.mp hC with rfl | hC'
              · exact absurd hsC hs1
              · exact ⟨C, List.mem_append_left _ hC', hsC⟩
          mem_imp_vi_pos_or_curr := fun C hC s hs hne => by
            rcases List.mem_append.mp hC with hC1 | hC2
            · have hs_not_S₁ : s ∉ S₁ :=
                Finset.disjoint_right.mp (hpw_cons.1 C hC1) hs
              dsimp only
              simp only [hs_not_S₁, ↓reduceIte]
              exact (hvi₁_iff s).mpr ⟨C, hscc ▸ List.mem_cons_of_mem S₁ hC1, hs⟩
            · rw [List.mem_singleton.mp hC2] at hs
              exact absurd (Finset.mem_singleton.mp hs) hne
          scc_ordered := fun i j hi hj hij u hu v hv => by
            simp only [List.length_append, List.length_singleton] at hi hj
            by_cases hj_last : j = rest.length
            · subst hj_last
              have hv' : v = r' := by
                rw [List.getElem_append_right (le_refl _)] at hv
                simpa using hv
              subst v
              by_cases hi_last : i = rest.length
              · subst hi_last
                have hu' : u = r' := by
                  rw [List.getElem_append_right (le_refl _)] at hu
                  simpa using hu
                subst u
                exact digraphReaches_refl _ _
              · have hi' : i < rest.length := by omega
                rw [List.getElem_append_left hi'] at hu
                have hlen_pos : 0 < st.scc.length := by rw [hscc]; simp
                have hr_last : r ∈ st.scc[st.scc.length - 1]'(Nat.sub_lt hlen_pos
                    Nat.zero_lt_one) := by
                  simpa [List.getLast_eq_getElem] using hinv.curr_mem_last
                have hu_in : u ∈ st.scc[i + 1]'(by rw [hscc]; simp; omega) := by
                  simp [hscc, hu]
                exact digraphReaches_trans
                  (hinv.scc_ordered (i + 1) (st.scc.length - 1) (by rw [hscc]; simp; omega) _
                    (by rw [hscc]; simp; omega) u hu_in r hr_last)
                  (digraphReaches_single (FinMarkovChain.supportDigraph_adj_iff.mpr hadj))
            · have hj' : j < rest.length := by omega
              have hi' : i < rest.length := by omega
              rw [List.getElem_append_left hi'] at hu
              rw [List.getElem_append_left hj'] at hv
              have hu_in : u ∈ st.scc[i + 1]'(by rw [hscc]; simp; omega) := by simp [hscc, hu]
              have hv_in : v ∈ st.scc[j + 1]'(by rw [hscc]; simp; omega) := by simp [hscc, hv]
              exact hinv.scc_ordered (i + 1) (j + 1) (by rw [hscc]; simp; omega)
                (by rw [hscc]; simp; omega) (by omega) u hu_in v hv_in }

private lemma memSavingInv_run [DecidableEq S] {M : FinMarkovChain S} {ρ : ℕ → S}
    (h0 : ρ 0 ∈ M.states) (hpos : ∀ k, 0 < M.trans (ρ k) (ρ (k + 1))) (t : ℕ) :
    MemSavingInv M (memSavingRun (FinTrace.prefixOf ρ t)) (ρ t) := by
  induction t with
  | zero => exact memSavingInv_init h0
  | succ t ih =>
    rw [memSavingRun_prefixOf_succ]
    exact memSavingInv_step ih (hpos t)

/-- **True upper bound on `size(scc)`**: for every finite-state Markov chain `M` and every
positive-likelihood trace `π`, the total number of states stored in `(memSavingRun π).scc` is at
most `M.states.card`. -/
theorem memSaving_size_le_card_states [DecidableEq S] {M : FinMarkovChain S} {π : FinTrace S}
    (hpos : 0 < M.likelihood π) :
    (memSavingRun π).size ≤ M.states.card := by
  have hsub := M.states_subset_of_likelihood_pos hpos
  have htr := (FinMarkovChain.likelihood_pos_iff.mp hpos).2
  have hgo : ∀ (k : ℕ) (hk : k ≤ π.len),
      MemSavingInv M (memSavingRunFrom.go π k hk (memSavingInit π.first))
        (π.seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk
    induction k with
    | zero => exact memSavingInv_init (hsub.1 π.first_mem_states)
    | succ m ih =>
      exact memSavingInv_step (ih (Nat.le_of_lt hk)) (htr ⟨m, hk⟩)
  exact memSavingInv_size_le_card (hgo π.len (le_refl π.len))

/-! ### Proposition 2, Part (1) (`main.tex:961`) -/

private lemma bd_mono_step [DecidableEq S] (st : MemSavingState S) (r r' : S) :
    st.bd ≤ (memSavingStep st r r').bd := by
  unfold memSavingStep
  dsimp only
  split_ifs
  · exact le_refl _
  · exact le_refl _
  · cases st.scc <;> simp

private lemma vi_step_eq_of_bd_eq [DecidableEq S] {st : MemSavingState S} {r r' : S}
    (hbd : (memSavingStep st r r').bd = st.bd) (s : S) :
    (memSavingStep st r r').vi s = if s = r then st.vi r + 1 else st.vi s := by
  unfold memSavingStep at hbd ⊢
  dsimp only at hbd ⊢
  by_cases h1 : 0 < Function.update st.vi r (st.vi r + 1) r'
  · simp only [h1, ↓reduceIte]
    by_cases hsr : s = r <;> simp [Function.update, hsr]
  · by_cases h2 : st.size < st.bd
    · simp only [h1, h2, ↓reduceIte]
      by_cases hsr : s = r <;> simp [Function.update, hsr]
    · simp only [h1, h2, ↓reduceIte] at hbd
      cases hscc : st.scc <;> rw [hscc] at hbd <;> simp at hbd

/-- Pathwise convergence for Proposition 2 Part (1): along any run `ρ` of `M` that eventually
enters a BSCC `B` of `M` and visits every state of `B` infinitely often,
`(memSavingRun (prefixOf ρ t)).minLastLeaves` tends to `∞`. -/
theorem tendsto_memSavingMinLeaves_of_bscc_inf_visits [DecidableEq S]
    {M : FinMarkovChain S} {ρ : ℕ → S} {B : Set S}
    (h0 : ρ 0 ∈ M.states) (hpos : ∀ k, 0 < M.trans (ρ k) (ρ (k + 1)))
    (hB : M.IsBSCC B) (hstay : ∃ N, ∀ k ≥ N, ρ k ∈ B)
    (hinf : ∀ r ∈ B, {k | ρ k = r}.Infinite) :
    Tendsto (fun t => (memSavingRun (FinTrace.prefixOf ρ t)).minLastLeaves) atTop atTop := by
  classical
  let st : ℕ → MemSavingState S := fun t => memSavingRun (FinTrace.prefixOf ρ t)
  have hinv : ∀ t, MemSavingInv M (st t) (ρ t) := fun t => memSavingInv_run h0 hpos t
  -- Step 1: `bd` is monotone and bounded above by `M.states.card + 1`, hence eventually constant.
  have hbd_le : ∀ t, (st t).bd ≤ M.states.card + 1 := by
    intro t
    induction t with
    | zero =>
      have hcard : 1 ≤ M.states.card := Finset.one_le_card.mpr M.states_nonempty
      change 1 ≤ M.states.card + 1; omega
    | succ t ih =>
      have hstep : st (t + 1) = memSavingStep (st t) (ρ t) (ρ (t + 1)) :=
        memSavingRun_prefixOf_succ ρ t
      rw [hstep]
      unfold memSavingStep
      dsimp only
      split_ifs with h1 h2
      · exact ih
      · exact ih
      · have hsz : (st t).size ≤ M.states.card := memSavingInv_size_le_card (hinv t)
        have hge : (st t).bd ≤ (st t).size := Nat.le_of_not_lt h2
        cases hscc : (st t).scc <;> simp <;> omega
  have hbd_mono : Monotone (fun t => (st t).bd) :=
    monotone_nat_of_le_succ fun t => by
      rw [show st (t + 1) = memSavingStep (st t) (ρ t) (ρ (t + 1)) from
        memSavingRun_prefixOf_succ ρ t]
      exact bd_mono_step (st t) (ρ t) (ρ (t + 1))
  have hex_const : ∃ T₀ : ℕ, ∀ t ≥ T₀, (st t).bd = (st T₀).bd := by
    let Sbd : Set ℕ := Set.range (fun t => (st t).bd)
    have hne : Sbd.Nonempty := ⟨(st 0).bd, 0, rfl⟩
    have hbdd : BddAbove Sbd := ⟨M.states.card + 1, by rintro _ ⟨t, rfl⟩; exact hbd_le t⟩
    let bmax := sSup Sbd
    have hbmax_mem : bmax ∈ Sbd := Nat.sSup_mem hne hbdd
    obtain ⟨T₀, hT₀⟩ := hbmax_mem
    have hT₀' : (st T₀).bd = bmax := hT₀
    refine ⟨T₀, fun t ht => le_antisymm ?_ (hbd_mono ht)⟩
    rw [hT₀']
    exact le_csSup hbdd ⟨t, rfl⟩
  obtain ⟨T₀, hT₀⟩ := hex_const
  obtain ⟨N, hN⟩ := hstay
  let T₁ : ℕ := max T₀ N
  -- Step 2: For `t ≥ T₁`, `vi` never resets and increments on every visit to `r`.
  have hvi_step : ∀ t ≥ T₁, ∀ s,
      (st (t + 1)).vi s = if s = ρ t then (st t).vi (ρ t) + 1 else (st t).vi s := by
    intro t ht s
    have hbd_eq : (memSavingStep (st t) (ρ t) (ρ (t + 1))).bd = (st t).bd := by
      have h1 : (st (t + 1)).bd = (st T₀).bd := hT₀ (t + 1) (by omega)
      have h2 : (st t).bd = (st T₀).bd := hT₀ t (by omega)
      rw [← memSavingRun_prefixOf_succ ρ t]
      exact h1.trans h2.symm
    rw [show st (t + 1) = memSavingStep (st t) (ρ t) (ρ (t + 1)) from
      memSavingRun_prefixOf_succ ρ t]
    exact vi_step_eq_of_bd_eq hbd_eq s
  have hvi_mono : ∀ s, ∀ {t₁ t₂}, T₁ ≤ t₁ → t₁ ≤ t₂ → (st t₁).vi s ≤ (st t₂).vi s := by
    intro s t₁ t₂ h1 h12
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have hk := ih (by omega)
      have hst := hvi_step (t₁ + k) (by omega) s
      rw [show t₁ + (k + 1) = (t₁ + k) + 1 by omega, hst]
      split_ifs with hsr
      · rw [← hsr]; omega
      · omega
  -- Step 3: For every `r ∈ B`, `(st t).vi r → ∞`.
  have hvi_tendsto : ∀ r ∈ B, Tendsto (fun t => (st t).vi r) atTop atTop := by
    intro r hrB
    rw [Filter.tendsto_atTop_atTop]
    intro K
    have hex : ∀ m : ℕ, ∃ T ≥ T₁, m ≤ (st T).vi r := by
      intro m
      induction m with
      | zero => exact ⟨T₁, le_refl _, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨T, hTT₁, hTm⟩ := ih
        obtain ⟨t, ht_eq, ht_gt⟩ := (hinf r hrB).exists_gt T
        have ht_eq' : ρ t = r := ht_eq
        refine ⟨t + 1, by omega, ?_⟩
        have hstep := hvi_step t (by omega) r
        simp [ht_eq'] at hstep
        have hle := hvi_mono r hTT₁ (Nat.le_of_lt ht_gt)
        omega
    obtain ⟨T, hTT₁, hTK⟩ := hex K
    exact ⟨T, fun t ht => le_trans hTK (hvi_mono r hTT₁ ht)⟩
  -- Step 4: For every `t ≥ N`, the last SCC of `st t` is nonempty and contained in `B`.
  let Bfin : Finset S := M.states.filter fun r => r ∈ B
  have hBfin : ∀ r, r ∈ Bfin ↔ r ∈ B := fun r => by
    simp only [Bfin, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hr => ((FinMarkovChain.isBSCC_iff M B).mp hB).2 hr
  rw [Filter.tendsto_atTop_atTop]
  intro K
  have hK_each : ∀ r ∈ Bfin, ∃ T : ℕ, ∀ t ≥ T, K ≤ (st t).vi r :=
    fun r hr => (Filter.tendsto_atTop_atTop.mp (hvi_tendsto r ((hBfin r).mp hr))) K
  choose T_fn hT_fn using hK_each
  let T_max : ℕ := max N (Bfin.sup fun r => if hr : r ∈ Bfin then T_fn r hr else 0)
  refine ⟨T_max, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have hlast_eq : (st t).scc.getLast? = some ((st t).scc.getLast (hinv t).scc_ne) :=
    List.getLast?_eq_some_getLast (hinv t).scc_ne
  set lastB : Finset S := (st t).scc.getLast (hinv t).scc_ne
  have hlastB_ne : lastB.Nonempty := (hinv t).blocks_ne lastB (List.getLast_mem (hinv t).scc_ne)
  change K ≤ (st t).minLastLeaves
  unfold MemSavingState.minLastLeaves
  rw [hlast_eq]
  simp only [hlastB_ne, ↓reduceDIte]
  rw [Finset.le_min'_iff]
  intro y hy
  obtain ⟨r, hr_last, rfl⟩ := Finset.mem_image.mp hy
  -- Show `r ∈ B`: since `ρ t ∈ lastB` and `r ∈ lastB`, `ρ t` reaches `r` in `M`, and `B` is a BSCC.
  have hlen_pos : 0 < (st t).scc.length := List.length_pos_of_ne_nil (hinv t).scc_ne
  have hlast_idx : (st t).scc[(st t).scc.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one) =
      lastB :=
    (List.getLast_eq_getElem (hinv t).scc_ne).symm
  have hreach_r : DigraphReaches M.supportDigraph (ρ t) r := by
    have h1 := (hinv t).scc_ordered ((st t).scc.length - 1) ((st t).scc.length - 1)
      (Nat.sub_lt hlen_pos Nat.zero_lt_one) (Nat.sub_lt hlen_pos Nat.zero_lt_one) (le_refl _)
    rw [hlast_idx] at h1
    exact h1 (ρ t) (hinv t).curr_mem_last r hr_last
  have hrB : r ∈ B :=
    mem_of_digraphIsBSCC_reaches ((FinMarkovChain.isBSCC_iff M B).mp hB).1 (hN t htN) hreach_r
  have hr_fin : r ∈ Bfin := (hBfin r).mpr hrB
  have hle_T : T_fn r hr_fin ≤ T_max := by
    have h1 := Finset.le_sup (f := fun s => if hs : s ∈ Bfin then T_fn s hs else 0) hr_fin
    simp only [hr_fin, ↓reduceDIte] at h1
    exact le_trans h1 (le_max_right _ _)
  exact hT_fn r hr_fin t (le_trans hle_T ht)

/-- **Proposition 2, Part (1) (`main.tex:961`)**: For every finite-state Markov chain `M` and
every `pmin ∈ (0, 1]`, the memory-saving monitor's confidence `γ'(ρ^{≤ i})` converges to `∞`
(`liminf_{i → ∞} γ'(ρ^{≤ i}) = ∞`) with probability `1`. -/
theorem prop_memSaving_limit [DecidableEq S] (M : FinMarkovChain S)
    {pmin : ℝ} (hpmin_pos : 0 < pmin) (hpmin_le : pmin ≤ 1) :
    M.pathMeasure
      { ρ | Filter.liminf (fun i => memSavingConfidence pmin (FinTrace.prefixOf ρ i)) atTop = ⊤ }
      = 1 := by
  set E : Set (ℕ → S) :=
    { ρ | Filter.liminf (fun i => memSavingConfidence pmin (FinTrace.prefixOf ρ i)) atTop = ⊤ }
  have hae : ∀ᵐ ρ ∂M.pathMeasure, ρ ∈ E := by
    filter_upwards [M.ae_exists_bscc_inf_visits] with ρ ⟨_, hmem, hpos, B, hB, hstay, hinf⟩
    have hm := tendsto_memSavingMinLeaves_of_bscc_inf_visits (hmem 0) hpos hB hstay hinf
    have htend : Tendsto (fun i => memSavingConfidence pmin (FinTrace.prefixOf ρ i))
        atTop (nhds ⊤) :=
      tendsto_confidenceFactor_pow_top hpmin_pos hpmin_le hm
    exact htend.liminf_eq
  have hcompl : M.pathMeasure Eᶜ = 0 := ae_iff.mp hae
  have hle : M.pathMeasure E ≤ 1 := by
    calc M.pathMeasure E ≤ M.pathMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := M.pathMeasure_univ
  have hge : 1 ≤ M.pathMeasure E := by
    calc (1 : ℝ≥0∞) = M.pathMeasure Set.univ := M.pathMeasure_univ.symm
      _ = M.pathMeasure (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ M.pathMeasure E + M.pathMeasure Eᶜ := measure_union_le E Eᶜ
      _ = M.pathMeasure E := by rw [hcompl, add_zero]
  exact le_antisymm hle hge

end MemSavingAlgo

/-! ### Refutation of Proposition 2, Part (2) (`main.tex:962`) -/

section Prop2Part2Refutation

/-- Two-state DRA recognizing the genuine LTL property `F P` (`eventually () (atom ())`) over a
single atomic proposition `Unit`. -/
noncomputable def eventuallyDRA : DRA Bool (Set Unit) where
  start := false
  tr q l := q || @decide (() ∈ l) (Classical.propDecidable _)
  accept := {({true}, ∅)}

private lemma eventuallyDRA_run_true_iff {S : Type*} (interp : Unit → Set S) (ρ : ℕ → S) (n : ℕ) :
    eventuallyDRA.run (LTLFormula.traceWord interp ρ) n = true ↔ ∃ k < n, ρ k ∈ interp () := by
  classical
  induction n with
  | zero =>
    rw [eventuallyDRA.run_zero]
    simp [eventuallyDRA]
  | succ n ih =>
    rw [eventuallyDRA.run_succ, LTLFormula.traceWord_apply]
    change (eventuallyDRA.run (LTLFormula.traceWord interp ρ) n ||
      decide (() ∈ LTLFormula.labelOf interp (ρ n))) = true ↔ _
    rw [Bool.or_eq_true, ih, decide_eq_true_iff, LTLFormula.mem_labelOf]
    constructor
    · rintro (⟨k, hkn, hk⟩ | hn)
      · exact ⟨k, Nat.lt_succ_of_lt hkn, hk⟩
      · exact ⟨n, Nat.lt_succ_self n, hn⟩
    · rintro ⟨k, hk, hmem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hmem⟩
      · exact Or.inr hmem

private lemma eventuallyDRA_language_eq {S : Type*} (interp : Unit → Set S) :
    eventuallyDRA.traceLanguage interp =
      (LTLFormula.eventually () (LTLFormula.atom ())).language interp := by
  ext ρ
  simp only [DRA.mem_traceLanguage, LTLFormula.mem_language]
  rw [DRA.acceptsTrace_iff, DRA.accepts_iff, LTLFormula.sat_eventually]
  simp only [eventuallyDRA, Set.mem_singleton_iff, exists_eq_left, Set.mem_empty_iff_false,
    not_false_eq_true, Filter.eventually_const, and_true, Filter.frequently_atTop,
    LTLFormula.sat_atom, zero_add]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := h 0
    obtain ⟨k, _, hk⟩ := (eventuallyDRA_run_true_iff interp ρ n).mp hn
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩ N
    refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
    exact (eventuallyDRA_run_true_iff interp ρ _).mpr ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right _ _), hk⟩

/-- Deterministic path chain `0 → 1 → ⋯ → n → n` on `Fin (n + 1)`: all positive transitions have
probability `1` (hence `HasMinProb pmin` for every `pmin ≤ 1`), and every SCC is a singleton. -/
def pathChain (n : ℕ) : FinMarkovChain (Fin (n + 1)) where
  states := Finset.univ
  trans i j := if j = ⟨min (i.1 + 1) n, by omega⟩ then 1 else 0
  init i := if i = 0 then 1 else 0
  trans_nonneg i j := by split_ifs <;> norm_num
  trans_eq_zero_of_not_mem i j h := by simp at h
  trans_sum_eq_one i _ := by simp
  init_nonneg i := by split_ifs <;> norm_num
  init_eq_zero_of_not_mem i h := by simp at h
  init_sum_eq_one := by simp

private lemma pathChain_hasMinProb (n : ℕ) {pmin : ℝ} (hle : pmin ≤ 1) :
    (pathChain n).HasMinProb pmin := by
  rw [FinMarkovChain.hasMinProb_iff]
  intro i j hpos
  change 0 < (if j = ⟨min (i.1 + 1) n, by omega⟩ then (1 : ℝ) else 0) at hpos
  change pmin ≤ (if j = ⟨min (i.1 + 1) n, by omega⟩ then (1 : ℝ) else 0)
  split_ifs at hpos ⊢
  · exact hle
  · exact absurd hpos (lt_irrefl 0)

private lemma pathChain_product_maxSccSize (n : ℕ) :
    let interp : Unit → Set (Fin (n + 1)) := fun _ => {Fin.last n}
    ((pathChain n).product eventuallyDRA interp).maxSccSize = 1 := by
  classical
  intro interp
  set M := (pathChain n).product eventuallyDRA interp
  have hstep_mono : ∀ u v : Bool × Fin (n + 1), M.supportDigraph.Adj u v →
      u.2.1 ≤ v.2.1 ∧ (u.2.1 = v.2.1 → u.2.1 = n ∧ (u.1 = true → v.1 = true)) := by
    intro u v hadj
    rw [FinMarkovChain.supportDigraph_adj_iff] at hadj
    rw [FinMarkovChain.product_trans] at hadj
    split_ifs at hadj with hq
    · change 0 < (if v.2 = ⟨min (u.2.1 + 1) n, by omega⟩ then (1 : ℝ) else 0) at hadj
      split_ifs at hadj with hv
      · have hv_val : v.2.1 = min (u.2.1 + 1) n := congrArg Fin.val hv
        refine ⟨by omega, fun heq => ⟨by omega, fun hu1 => ?_⟩⟩
        rw [hq]
        simp [eventuallyDRA, hu1]
      · exact absurd hadj (lt_irrefl 0)
    · exact absurd hadj (lt_irrefl 0)
  have hreach_mono : ∀ u v : Bool × Fin (n + 1), DigraphReaches M.supportDigraph u v →
      u.2.1 ≤ v.2.1 ∧ (u.2.1 = v.2.1 → u = v ∨ (u.2.1 = n ∧ u.1 = false ∧ v.1 = true)) := by
    intro u v hr
    refine digraphReaches_induction
      (motive := fun w =>
        u.2.1 ≤ w.2.1 ∧ (u.2.1 = w.2.1 → u = w ∨ (u.2.1 = n ∧ u.1 = false ∧ w.1 = true)))
      ⟨le_refl _, fun _ => Or.inl rfl⟩ (fun {b c} _ hbc ih => ?_) hr
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hstep_mono b c hbc
    refine ⟨le_trans h1 h3, fun heq => ?_⟩
    have hub : u.2.1 = b.2.1 := by omega
    have hbc_eq : b.2.1 = c.2.1 := by omega
    obtain ⟨hbn, hb_true⟩ := h4 hbc_eq
    rcases h2 hub with rfl | ⟨_, hu0, hb1⟩
    · cases hu : u.1
      · cases hc : c.1
        · exact Or.inl (Prod.ext (hu.trans hc.symm) (Fin.ext heq))
        · exact Or.inr ⟨by omega, rfl, rfl⟩
      · have hc1 : c.1 = true := hb_true hu
        exact Or.inl (Prod.ext (hu.trans hc1.symm) (Fin.ext heq))
    · exact Or.inr ⟨by omega, hu0, hb_true hb1⟩
  have hscc_singleton : ∀ u : Bool × Fin (n + 1),
      digraphSccFinsetOf M.supportDigraph M.states u = {u} := by
    intro u
    ext v
    rw [mem_digraphSccFinsetOf_iff, digraphMutuallyReaches_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, huv, hvu⟩
      obtain ⟨h1, h2⟩ := hreach_mono u v huv
      obtain ⟨h3, h4⟩ := hreach_mono v u hvu
      have heq : u.2.1 = v.2.1 := le_antisymm h1 h3
      rcases h2 heq with rfl | ⟨_, hu0, hv1⟩
      · rfl
      · rcases h4 heq.symm with hvu_eq | ⟨_, hv0, _⟩
        · exact hvu_eq
        · rw [hv1] at hv0; cases hv0
    · rintro rfl
      refine ⟨?_, digraphReaches_refl _ _, digraphReaches_refl _ _⟩
      rw [FinMarkovChain.product_states]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [FinMarkovChain.maxSccSize_eq, digraphMaxSccSize_eq_sup]
  have h1 : ∀ u ∈ M.states, (digraphSccFinsetOf M.supportDigraph M.states u).card = 1 :=
    fun u _ => by rw [hscc_singleton u, Finset.card_singleton]
  have hsup : M.states.sup (fun u => (digraphSccFinsetOf M.supportDigraph M.states u).card) =
      M.states.sup (fun _ => 1) :=
    Finset.sup_congr rfl h1
  rw [hsup]
  exact le_antisymm (Finset.sup_le fun _ _ => le_refl 1)
    (by
      obtain ⟨u, hu⟩ := M.states_nonempty
      exact Finset.le_sup (f := fun _ : Bool × Fin (n + 1) => 1) hu)

private lemma path_memSavingRun_fresh {S : Type*} [DecidableEq S] (seq : ℕ → S)
    (hinj : Function.Injective seq) (k : ℕ) :
    (memSavingRun (FinTrace.prefixOf seq (2 * k))).bd = k + 1 ∧
    (memSavingRun (FinTrace.prefixOf seq (2 * k))).scc =
      (List.range (k + 1)).map (fun j => ({seq (k + j)} : Finset S)) ∧
    (∀ s, (memSavingRun (FinTrace.prefixOf seq (2 * k))).vi s =
      if ∃ j < k, s = seq (k + j) then 1 else 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, fun s => ?_⟩
    rw [show 2 * 0 = 0 by rfl, memSavingRun_prefixOf_zero]
    simp [memSavingInit]
  | succ k ih =>
    obtain ⟨hbd, hscc, hvi⟩ := ih
    have hstep1 : memSavingRun (FinTrace.prefixOf seq (2 * k + 1)) =
        memSavingStep (memSavingRun (FinTrace.prefixOf seq (2 * k)))
          (seq (2 * k)) (seq (2 * k + 1)) :=
      memSavingRun_prefixOf_succ seq (2 * k)
    have hstep2 : memSavingRun (FinTrace.prefixOf seq (2 * (k + 1))) =
        memSavingStep (memSavingRun (FinTrace.prefixOf seq (2 * k + 1)))
          (seq (2 * k + 1)) (seq (2 * k + 2)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact memSavingRun_prefixOf_succ seq (2 * k + 1)
    have hne1 : seq (2 * k + 1) ≠ seq (2 * k) := fun h => by have := hinj h; omega
    have hvi1_zero : Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k))).vi
        (seq (2 * k)) ((memSavingRun (FinTrace.prefixOf seq (2 * k))).vi (seq (2 * k)) + 1)
        (seq (2 * k + 1)) = 0 := by
      rw [Function.update_of_ne hne1, hvi]
      have hno : ¬ ∃ j < k, seq (2 * k + 1) = seq (k + j) := by
        rintro ⟨j, hj, heq⟩; have := hinj heq; omega
      simp [hno]
    have hsize1 : (memSavingRun (FinTrace.prefixOf seq (2 * k))).size = k + 1 := by
      simp [MemSavingState.size, listFinsetSize, hscc, Function.comp_def]
    have hscc_cons : (memSavingRun (FinTrace.prefixOf seq (2 * k))).scc =
        {seq k} :: (List.range k).map (fun j => ({seq (k + 1 + j)} : Finset S)) := by
      rw [hscc, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [add_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun j _ => ?_
      change ({seq (k + (j + 1))} : Finset S) = {seq (k + 1 + j)}
      congr 1; congr 1; omega
    have hcond1a : ¬ (0 < Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k))).vi
        (seq (2 * k)) ((memSavingRun (FinTrace.prefixOf seq (2 * k))).vi (seq (2 * k)) + 1)
        (seq (2 * k + 1))) := by omega
    have hcond1b : ¬ ((memSavingRun (FinTrace.prefixOf seq (2 * k))).size <
        (memSavingRun (FinTrace.prefixOf seq (2 * k))).bd) := by omega
    have hstep1_eq : memSavingRun (FinTrace.prefixOf seq (2 * k + 1)) =
        ⟨(memSavingRun (FinTrace.prefixOf seq (2 * k))).bd + 1,
          (List.range k).map (fun j => ({seq (k + 1 + j)} : Finset S)) ++ [{seq (2 * k + 1)}],
          fun s => if s ∈ ({seq k} : Finset S) then 0
            else Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k))).vi (seq (2 * k))
              ((memSavingRun (FinTrace.prefixOf seq (2 * k))).vi (seq (2 * k)) + 1) s⟩ := by
      rw [hstep1]; unfold memSavingStep; dsimp only
      simp only [hcond1a, hcond1b, ↓reduceIte, hscc_cons]
    have hst1_bd : (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).bd = k + 2 := by
      rw [hstep1_eq]; dsimp only; omega
    have hst1_scc : (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).scc =
        (List.range (k + 1)).map (fun j => ({seq (k + 1 + j)} : Finset S)) := by
      rw [hstep1_eq, List.range_succ, List.map_append, List.map_singleton]
      dsimp only
      rw [show 2 * k + 1 = k + 1 + k by omega]
    have hst1_vi : ∀ s, (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi s =
        if ∃ j < k, s = seq (k + 1 + j) then 1 else 0 := by
      intro s
      rw [hstep1_eq]; dsimp only
      by_cases hsk : s = seq k
      · have hno : ¬ ∃ j < k, s = seq (k + 1 + j) := by
          rintro ⟨j, _, heq⟩; have := hinj (hsk.symm.trans heq); omega
        simp only [hsk, Finset.mem_singleton, ↓reduceIte]
        exact (ite_eq_right_iff.mpr fun h => absurd (hsk ▸ h) hno).symm
      · have hns : s ∉ ({seq k} : Finset S) := by simpa using hsk
        simp only [hns, ↓reduceIte]
        by_cases hs2k : s = seq (2 * k)
        · subst hs2k
          have hkpos : 0 < k := by
            by_contra hk0; have hk : k = 0 := by omega
            rw [hk] at hsk; exact hsk rfl
          have hno : ¬ ∃ j < k, seq (2 * k) = seq (k + j) := by
            rintro ⟨j, hj, heq⟩; have := hinj heq; omega
          have hyes : ∃ j < k, seq (2 * k) = seq (k + 1 + j) :=
            ⟨k - 1, by omega, by congr 1; omega⟩
          simp [Function.update_self, hvi, hno, hyes]
        · rw [Function.update_of_ne hs2k, hvi]
          have hiff : (∃ j < k, s = seq (k + j)) ↔ (∃ j < k, s = seq (k + 1 + j)) := by
            constructor
            · rintro ⟨j, hj, rfl⟩
              cases j with
              | zero => exact absurd (by simp) hsk
              | succ j' => exact ⟨j', by omega, by congr 1; omega⟩
            · rintro ⟨j, hj, rfl⟩
              have hjlt : j + 1 < k := by
                by_contra hge
                exact hs2k (by congr 1; omega)
              exact ⟨j + 1, hjlt, by congr 1; omega⟩
          simp only [hiff]
    have hne2 : seq (2 * k + 2) ≠ seq (2 * k + 1) := fun h => by have := hinj h; omega
    have hvi2_zero : Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi
        (seq (2 * k + 1))
        ((memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi (seq (2 * k + 1)) + 1)
        (seq (2 * k + 2)) = 0 := by
      rw [Function.update_of_ne hne2, hst1_vi]
      have hno : ¬ ∃ j < k, seq (2 * k + 2) = seq (k + 1 + j) := by
        rintro ⟨j, hj, heq⟩; have := hinj heq; omega
      simp [hno]
    have hsize2 : (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).size = k + 1 := by
      simp [MemSavingState.size, listFinsetSize, hst1_scc, Function.comp_def]
    have hcond2a : ¬ (0 < Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi
        (seq (2 * k + 1))
        ((memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi (seq (2 * k + 1)) + 1)
        (seq (2 * k + 2))) := by omega
    have hcond2b : (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).size <
        (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).bd := by omega
    have hstep2_eq : memSavingRun (FinTrace.prefixOf seq (2 * (k + 1))) =
        ⟨(memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).bd,
          (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).scc ++ [{seq (2 * k + 2)}],
          Function.update (memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi (seq (2 * k + 1))
            ((memSavingRun (FinTrace.prefixOf seq (2 * k + 1))).vi (seq (2 * k + 1)) + 1)⟩ := by
      rw [hstep2]; unfold memSavingStep; dsimp only
      simp only [hcond2a, hcond2b, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep2_eq]; exact hst1_bd
    · rw [hstep2_eq]; dsimp only
      rw [hst1_scc, show 2 * k + 2 = k + 1 + (k + 1) by omega]
      rw [← List.map_singleton (f := fun j => ({seq (k + 1 + j)} : Finset S)), ← List.map_append,
        ← List.range_succ]
    · intro s
      rw [hstep2_eq]; dsimp only
      by_cases hs2k1 : s = seq (2 * k + 1)
      · subst hs2k1
        have hno : ¬ ∃ j < k, seq (2 * k + 1) = seq (k + 1 + j) := by
          rintro ⟨j, hj, heq⟩; have := hinj heq; omega
        have hyes : ∃ j < k + 1, seq (2 * k + 1) = seq (k + 1 + j) :=
          ⟨k, Nat.lt_succ_self k, by congr 1; omega⟩
        simp only [Function.update_self, hst1_vi, hno, ↓reduceIte, zero_add, hyes]
      · rw [Function.update_of_ne hs2k1, hst1_vi]
        have hiff : (∃ j < k, s = seq (k + 1 + j)) ↔ (∃ j < k + 1, s = seq (k + 1 + j)) := by
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact ⟨j, hlt, rfl⟩
            · exact absurd (by congr 1; omega) hs2k1
        simp only [hiff]

private lemma pathChain_product_hasMinProb (n : ℕ) (pmin : ℝ) (hle : pmin ≤ 1) :
    let interp : Unit → Set (Fin (n + 1)) := fun _ => {Fin.last n}
    (pathChain n).HasMinProb pmin ∧ ((pathChain n).product eventuallyDRA interp).HasMinProb pmin :=
  have hb := pathChain_hasMinProb n hle
  ⟨hb, ((pathChain n).product_hasMinProb_iff eventuallyDRA _ pmin).mpr hb⟩

/-- **Refutation of Proposition 2, Part (2) (`main.tex:962`)** under all standing hypotheses of the
paper (`r₀`-initialization): there exists an LTL formula `φ = F P`, a recognizing DRA `A`, a
finite-state Markov chain `M_base` with `HasMinProb pmin` for EVERY `pmin ∈ (0, 1]`, and a
positive-probability trace `π` of `M := M_base.product A interp` (`M.likelihood π = 1`) such that
`(memSavingRun π).size = 2 > 1 = M.maxSccSize`. -/
theorem prop_memSaving_size_refutation :
    let φ : LTLFormula Unit := LTLFormula.eventually () (LTLFormula.atom ())
    let interp : Unit → Set (Fin 4) := fun _ => {Fin.last 3}
    let M_base : FinMarkovChain (Fin 4) := pathChain 3
    let M : FinMarkovChain (Bool × Fin 4) := M_base.product eventuallyDRA interp
    ∃ π : FinTrace (Bool × Fin 4),
      eventuallyDRA.traceLanguage interp = φ.language interp ∧
      (∀ pmin : ℝ, pmin ≤ 1 → M_base.HasMinProb pmin ∧ M.HasMinProb pmin) ∧
      eventuallyDRA.IsProductTrace interp π ∧ M.likelihood π = 1 ∧ M.maxSccSize = 1 ∧
      (memSavingRun π).size = 2 ∧ M.maxSccSize < (memSavingRun π).size := by
  intro φ interp M_base M
  let seq : Fin 3 → Bool × Fin 4 := ![(false, 0), (false, 1), (false, 2)]
  let π : FinTrace (Bool × Fin 4) := ⟨2, seq⟩
  have hrun : (memSavingRun π).size = 2 := by
    simp [memSavingRun, memSavingRunFrom, memSavingRunFrom.go, memSavingInit,
      memSavingStep, MemSavingState.size, listFinsetSize, FinTrace.first_mk, π, seq]
  refine ⟨π, eventuallyDRA_language_eq interp, pathChain_product_hasMinProb 3, ?_, ?_,
    pathChain_product_maxSccSize 3, hrun, by rw [pathChain_product_maxSccSize 3, hrun]; omega⟩
  · rw [DRA.isProductTrace_iff]
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i <;> simp [π, seq, eventuallyDRA, interp, LTLFormula.mem_labelOf]
  · rw [FinMarkovChain.likelihood_eq, FinMarkovChain.product_init]
    simp only [Fin.prod_univ_two, FinMarkovChain.product_trans, FinTrace.first_mk, π, seq, M,
      M_base, pathChain, eventuallyDRA, interp, LTLFormula.mem_labelOf]
    norm_num

/-- **Refutation of Proposition 2, Part (2) (`main.tex:962`)** under the literal empty
initialization (`bd = 0, scc = [], vi = 0`, `main.tex:942`) on the exact same 4-state product
chain (`M.maxSccSize = 1`): along the length-3 trace `0 → 1 → 2 → 3`,
`(memSavingRunEmpty π).size = 2 > 1 = M.maxSccSize`. -/
theorem prop_memSaving_size_refutation_emptyInit :
    let φ : LTLFormula Unit := LTLFormula.eventually () (LTLFormula.atom ())
    let interp : Unit → Set (Fin 4) := fun _ => {Fin.last 3}
    let M_base : FinMarkovChain (Fin 4) := pathChain 3
    let M : FinMarkovChain (Bool × Fin 4) := M_base.product eventuallyDRA interp
    ∃ π : FinTrace (Bool × Fin 4),
      eventuallyDRA.traceLanguage interp = φ.language interp ∧
      (∀ pmin : ℝ, pmin ≤ 1 → M_base.HasMinProb pmin ∧ M.HasMinProb pmin) ∧
      eventuallyDRA.IsProductTrace interp π ∧ M.likelihood π = 1 ∧ M.maxSccSize = 1 ∧
      (memSavingRunEmpty π).size = 2 ∧ M.maxSccSize < (memSavingRunEmpty π).size := by
  intro φ interp M_base M
  let seq : Fin 4 → Bool × Fin 4 := ![(false, 0), (false, 1), (false, 2), (false, 3)]
  let π : FinTrace (Bool × Fin 4) := ⟨3, seq⟩
  have hsz : (memSavingRunEmpty π).size = 2 := by
    simp [memSavingRunEmpty, memSavingRunFrom, memSavingRunFrom.go, memSavingEmptyInit,
      memSavingStep, MemSavingState.size, listFinsetSize, π, seq]
  refine ⟨π, eventuallyDRA_language_eq interp, pathChain_product_hasMinProb 3, ?_, ?_,
    pathChain_product_maxSccSize 3, hsz, by rw [pathChain_product_maxSccSize 3, hsz]; omega⟩
  · rw [DRA.isProductTrace_iff]
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i <;> simp [π, seq, eventuallyDRA, interp, LTLFormula.mem_labelOf]
  · rw [FinMarkovChain.likelihood_eq, FinMarkovChain.product_init]
    simp only [Fin.prod_univ_three, FinMarkovChain.product_trans, FinTrace.first_mk, π, seq, M,
      M_base, pathChain, eventuallyDRA, interp, LTLFormula.mem_labelOf]
    norm_num

/-- **Unbounded gap refutation of Proposition 2, Part (2)**: for every `K : ℕ`, there exists a
finite-state product chain `M = (pathChain (2 * K + 1)).product eventuallyDRA interp` for `F P`
with `M.maxSccSize = 1` and `HasMinProb pmin` for all `pmin ≤ 1`, together with a
probability-`1` product trace `π` satisfying `(memSavingRun π).size = K + 1 > K`. -/
theorem prop_memSaving_size_unbounded (K : ℕ) :
    let n := 2 * K + 1
    let φ : LTLFormula Unit := LTLFormula.eventually () (LTLFormula.atom ())
    let interp : Unit → Set (Fin (n + 1)) := fun _ => {Fin.last n}
    let M_base : FinMarkovChain (Fin (n + 1)) := pathChain n
    let M : FinMarkovChain (Bool × Fin (n + 1)) := M_base.product eventuallyDRA interp
    ∃ π : FinTrace (Bool × Fin (n + 1)),
      eventuallyDRA.traceLanguage interp = φ.language interp ∧
      (∀ pmin : ℝ, pmin ≤ 1 → M_base.HasMinProb pmin ∧ M.HasMinProb pmin) ∧
      eventuallyDRA.IsProductTrace interp π ∧ M.likelihood π = 1 ∧ M.maxSccSize = 1 ∧
      (memSavingRun π).size = K + 1 ∧ K < (memSavingRun π).size := by
  intro n φ interp M_base M
  let rawSeq : ℕ → Bool × Fin (n + 1) := fun t =>
    if ht : t ≤ 2 * K then (false, ⟨t, by omega⟩) else (true, Fin.last n)
  let π : FinTrace (Bool × Fin (n + 1)) := FinTrace.prefixOf rawSeq (2 * K)
  have hrun_eq : (memSavingRun π).scc =
      (List.range (K + 1)).map (fun j => ({rawSeq (K + j)} : Finset (Bool × Fin (n + 1)))) := by
    let liftSeq : ℕ → Option (Bool × Fin (n + 1)) ⊕ ℕ := fun t =>
      if t ≤ 2 * K then Sum.inl (some (rawSeq t)) else Sum.inr t
    have hinj : Function.Injective liftSeq := by
      intro a b hab
      dsimp only [liftSeq] at hab
      by_cases ha : a ≤ 2 * K <;> by_cases hb : b ≤ 2 * K <;> simp only [ha, hb, ↓reduceIte] at hab
      · have hraw : rawSeq a = rawSeq b := Option.some.inj (Sum.inl.inj hab)
        simp only [rawSeq, ha, hb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hraw
        exact hraw.2
      · cases hab
      · cases hab
      · exact Sum.inr.inj hab
    have hfresh := path_memSavingRun_fresh liftSeq hinj K
    let f : Bool × Fin (n + 1) ↪ Option (Bool × Fin (n + 1)) ⊕ ℕ :=
      ⟨fun x => Sum.inl (some x), fun a b h => Option.some.inj (Sum.inl.inj h)⟩
    have hf_apply : ∀ x, f x = Sum.inl (some x) := fun _ => rfl
    have hstep_map : ∀ (st : MemSavingState (Bool × Fin (n + 1))) (r r' : Bool × Fin (n + 1)),
        let liftSt : MemSavingState (Option (Bool × Fin (n + 1)) ⊕ ℕ) :=
          ⟨st.bd, st.scc.map (Finset.map f), fun z => match z with
            | Sum.inl (some x) => st.vi x
            | _ => 0⟩
        (memSavingStep liftSt (f r) (f r')).bd = (memSavingStep st r r').bd ∧
        (memSavingStep liftSt (f r) (f r')).scc =
          (memSavingStep st r r').scc.map (Finset.map f) ∧
        (∀ x, (memSavingStep liftSt (f r) (f r')).vi (f x) = (memSavingStep st r r').vi x) ∧
        (∀ z, (∀ x, z ≠ f x) → (memSavingStep liftSt (f r) (f r')).vi z = 0) := by
      intro st r r' liftSt
      have hvi_f : ∀ x, Function.update liftSt.vi (f r) (liftSt.vi (f r) + 1) (f x) =
          Function.update st.vi r (st.vi r + 1) x := fun x => by
        by_cases hxr : x = r
        · subst hxr; simp [liftSt, hf_apply]
        · have hne : f x ≠ f r := fun h => hxr (f.injective h)
          rw [Function.update_of_ne hne, Function.update_of_ne hxr]
          rfl
      have hsz_eq : liftSt.size = st.size := by
        simp [liftSt, MemSavingState.size, listFinsetSize, List.map_map, Function.comp_def]
      have hmerge : ∀ L : List (Finset (Bool × Fin (n + 1))),
          mergeFrom (f r') (L.map (Finset.map f)) = (mergeFrom r' L).map (Finset.map f) := by
        intro L
        induction L with
        | nil => rfl
        | cons C rest ihL =>
          simp only [List.map_cons, mergeFrom, Finset.mem_map]
          have hmem : (∃ a ∈ C, f a = f r') ↔ r' ∈ C := by
            constructor
            · rintro ⟨a, ha, hfa⟩; rwa [← f.injective hfa]
            · intro hr'; exact ⟨r', hr', rfl⟩
          by_cases h2 : r' ∈ C
          · have h1 : ∃ a ∈ C, f a = f r' := hmem.mpr h2
            simp only [h1, h2, ↓reduceIte, List.map_singleton, List.cons.injEq, and_true]
            clear h1 h2 hmem ihL
            induction rest generalizing C with
            | nil => rfl
            | cons D rest' ihR =>
              simp only [List.map_cons, List.foldl_cons]
              rw [← Finset.map_union]
              exact ihR (C ∪ D)
          · have h1 : ¬ ∃ a ∈ C, f a = f r' := fun h => h2 (hmem.mp h)
            simp only [h1, h2, ↓reduceIte, List.map_cons, ihL]
      unfold memSavingStep
      dsimp only
      rw [hvi_f r', hsz_eq]
      split_ifs with h1 h2
      · refine ⟨rfl, hmerge st.scc, hvi_f, fun z hz => ?_⟩
        dsimp only
        rw [Function.update_of_ne (hz r)]
        cases z with
        | inl o => cases o with | none => rfl | some x => exact absurd rfl (hz x)
        | inr _ => rfl
      · refine ⟨rfl, ?_, hvi_f, fun z hz => ?_⟩
        · simp [liftSt, List.map_append]
        · dsimp only
          rw [Function.update_of_ne (hz r)]
          cases z with
          | inl o => cases o with | none => rfl | some x => exact absurd rfl (hz x)
          | inr _ => rfl
      · cases hscc : st.scc with
        | nil =>
          simp only [liftSt, hscc, List.map_nil]
          refine ⟨trivial, by simp, hvi_f, fun z hz => ?_⟩
          rw [Function.update_of_ne (hz r)]
          cases z with
          | inl o => cases o with | none => rfl | some x => exact absurd rfl (hz x)
          | inr _ => rfl
        | cons S₁ rest =>
          simp only [liftSt, hscc, List.map_cons]
          refine ⟨trivial, by simp [List.map_append], fun x => ?_, fun z hz => ?_⟩
          · by_cases hx : x ∈ S₁
            · have hx' : f x ∈ Finset.map f S₁ := Finset.mem_map.mpr ⟨x, hx, rfl⟩
              simp only [hx, hx', ↓reduceIte]
            · have hx' : f x ∉ Finset.map f S₁ := by
                intro h; obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp h
                exact hx (f.injective hfa ▸ ha)
              simp only [hx, hx', ↓reduceIte]
              exact hvi_f x
          · split_ifs with hz1
            · rfl
            · rw [Function.update_of_ne (hz r)]
              cases z with
              | inl o => cases o with | none => rfl | some x => exact absurd rfl (hz x)
              | inr _ => rfl
    have hsim : ∀ m ≤ 2 * K,
        (memSavingRun (FinTrace.prefixOf liftSeq m)).bd =
          (memSavingRun (FinTrace.prefixOf rawSeq m)).bd ∧
        (memSavingRun (FinTrace.prefixOf liftSeq m)).scc =
          (memSavingRun (FinTrace.prefixOf rawSeq m)).scc.map (Finset.map f) ∧
        (∀ x, (memSavingRun (FinTrace.prefixOf liftSeq m)).vi (f x) =
          (memSavingRun (FinTrace.prefixOf rawSeq m)).vi x) ∧
        (∀ z, (∀ x, z ≠ f x) → (memSavingRun (FinTrace.prefixOf liftSeq m)).vi z = 0) := by
      intro m hm
      induction m with
      | zero =>
        simp only [memSavingRun_prefixOf_zero, memSavingInit, liftSeq, Nat.zero_le, ↓reduceIte]
        exact ⟨trivial, by simp [hf_apply], fun _ => trivial, fun _ _ => trivial⟩
      | succ m ih =>
        obtain ⟨hbd, hscc, hvi1, hvi2⟩ := ih (Nat.le_of_lt hm)
        rw [memSavingRun_prefixOf_succ, memSavingRun_prefixOf_succ]
        have hlm : liftSeq m = f (rawSeq m) := by
          simp [liftSeq, hf_apply, show m ≤ 2 * K by omega]
        have hlm1 : liftSeq (m + 1) = f (rawSeq (m + 1)) := by simp [liftSeq, hf_apply, hm]
        rw [hlm, hlm1]
        have hst_eq : memSavingRun (FinTrace.prefixOf liftSeq m) =
            ⟨(memSavingRun (FinTrace.prefixOf rawSeq m)).bd,
              (memSavingRun (FinTrace.prefixOf rawSeq m)).scc.map (Finset.map f),
              fun z => match z with
                | Sum.inl (some x) => (memSavingRun (FinTrace.prefixOf rawSeq m)).vi x
                | _ => 0⟩ := by
          cases hst : memSavingRun (FinTrace.prefixOf liftSeq m) with
          | mk b s v =>
            rw [hst] at hbd hscc hvi1 hvi2
            simp only at hbd hscc hvi1 hvi2
            subst hbd; subst hscc
            congr 1
            funext z
            cases z with
            | inl o =>
              cases o with
              | none => exact hvi2 _ (fun x h => by cases h)
              | some x => exact hvi1 x
            | inr y => exact hvi2 _ (fun x h => by cases h)
        rw [hst_eq]
        exact hstep_map (memSavingRun (FinTrace.prefixOf rawSeq m)) (rawSeq m) (rawSeq (m + 1))
    have hsimK := (hsim (2 * K) (le_refl _)).2.1
    rw [hfresh.2.1] at hsimK
    have hmap_inj : Function.Injective (Finset.map f) := fun A B hAB => by
      ext x
      have := Finset.ext_iff.mp hAB (f x)
      simpa [Finset.mem_map] using this
    have hlhs : ((List.range (K + 1)).map fun j => ({liftSeq (K + j)} : Finset _)) =
        ((List.range (K + 1)).map fun j => ({rawSeq (K + j)} : Finset _)).map (Finset.map f) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hjlt : j < K + 1 := List.mem_range.mp hj
      have hkj : K + j ≤ 2 * K := by omega
      simp [liftSeq, hkj, hf_apply]
    rw [hlhs] at hsimK
    exact (List.map_injective_iff.mpr hmap_inj hsimK).symm
  have hsz : (memSavingRun π).size = K + 1 := by
    simp [MemSavingState.size, listFinsetSize, hrun_eq, Function.comp_def]
  refine ⟨π, eventuallyDRA_language_eq interp, pathChain_product_hasMinProb n, ?_, ?_,
    pathChain_product_maxSccSize n, hsz, by omega⟩
  · rw [DRA.isProductTrace_iff]
    refine ⟨?_, fun i => ?_⟩
    · simp [π, FinTrace.first_prefixOf, rawSeq, eventuallyDRA]
    · have hi_lt : i.1 < 2 * K := i.2
      have hi1 : i.1 ≤ 2 * K := by omega
      have hi2 : i.1 + 1 ≤ 2 * K := by omega
      have hne_last : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp [n] at this; omega
      change (rawSeq (i.1 + 1)).1 =
        eventuallyDRA.tr (rawSeq i.1).1 (LTLFormula.labelOf interp (rawSeq i.1).2)
      simp [rawSeq, hi1, hi2, eventuallyDRA, interp, LTLFormula.mem_labelOf, hne_last]
  · rw [FinMarkovChain.likelihood_eq, FinMarkovChain.product_init]
    have hinit1 : M_base.init (π.first).2 = 1 := by
      simp [π, FinTrace.first_prefixOf, rawSeq, M_base, pathChain]
    have hq0 : (π.first).1 = eventuallyDRA.start := by
      simp [π, FinTrace.first_prefixOf, rawSeq, eventuallyDRA]
    simp only [hq0, ↓reduceIte, hinit1, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [FinMarkovChain.product_trans]
    have hi_lt : i.1 < 2 * K := i.2
    have hi1 : i.1 ≤ 2 * K := by omega
    have hi2 : i.1 + 1 ≤ 2 * K := by omega
    have hne_last : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp [n] at this; omega
    have hmin : min (i.1 + 1) n = i.1 + 1 := by omega
    change (if (rawSeq (i.1 + 1)).1 =
        eventuallyDRA.tr (rawSeq i.1).1 (LTLFormula.labelOf interp (rawSeq i.1).2)
      then M_base.trans (rawSeq i.1).2 (rawSeq (i.1 + 1)).2 else 0) = 1
    simp [rawSeq, hi1, hi2, eventuallyDRA, interp, LTLFormula.mem_labelOf, hne_last,
      M_base, pathChain, hmin]

end Prop2Part2Refutation

end Papers.arxiv_2508_07963
