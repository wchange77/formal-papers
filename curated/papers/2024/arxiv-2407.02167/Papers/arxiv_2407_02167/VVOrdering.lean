module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02167.Defs

import Mathlib.Data.Finset.Card

/-!
# Virtual Voting (VV) Ordering Specification

Formalization of the reusable Virtual Voting (VV) ordering building block from Sections 2.2 and 3.2
(Listing 6 `FameConsistency`) of Bertrand, Ghorpade, Rubin, Scholz, and Subotić,
*Reusable Formal Verification of DAG-based Consensus Protocols* (`arXiv:2407.02167`).

The VV ordering specification operates uniformly over any structured/witness DAG (`VVNodeView`)
satisfying **Reference Consistency** (`ReferenceConsistency` for reliable structured DAGs in Aleph,
or `StronglyseenConsistency` for witness DAGs in Hashgraph) and quorum reference degree `≥ n - f`
under `3 * f < n`. It simulates a round-based Binary Agreement Protocol (BAP) with normal
supermajority/majority rounds and coin rounds (`vvVote`, `vvDecides`) to decide famous witnesses
per frame (`decidedFrames`, `famousWitnesses`), proving `FameConsistency` (Listing 6) and
Property 2 (`AnchorAgreement`).

## Main definitions

* `Papers.arxiv_2407_02167.VVNodeView`: uniform interface (`frame`, `source`, `refs`) shared by
  structured DAG vertices (Aleph) and witness-DAG nodes (Hashgraph).
* `Papers.arxiv_2407_02167.VVRefConsistent`, `Papers.arxiv_2407_02167.VVPrevClosed`,
  `Papers.arxiv_2407_02167.VVQuorumDegree`: structural properties pushed into DAG construction.
* `Papers.arxiv_2407_02167.vvVote`, `Papers.arxiv_2407_02167.vvDecides`: recursive Virtual
  Voting Binary Agreement Protocol with supermajority threshold `n - f`, majority fallback, and
  configurable coin rounds.
* `Papers.arxiv_2407_02167.VVState`, `Papers.arxiv_2407_02167.VVAction`,
  `Papers.arxiv_2407_02167.vvLTS`: VV ordering transition system tracking `nodeDAG`,
  `decidedFrames`, and `famousWitnesses`.
* `Papers.arxiv_2407_02167.FameConsistency`, `Papers.arxiv_2407_02167.vvAnchor`: Listing 6
  safety invariant and induced frame anchor map.

## Main results

* `Papers.arxiv_2407_02167.vv_same_round_lock`: supermajority decision in a normal round locks
  every node in the same round across all correct processes to vote the decided bit.
* `Papers.arxiv_2407_02167.vv_unanimous_future`: once all nodes in a round vote `b`, all nodes
  in all later rounds (normal or coin) vote `b` and never decide `!b`.
* `Papers.arxiv_2407_02167.vv_decision_agreement`: binary agreement across arbitrary deciding
  nodes and rounds under `3 * f < Fintype.card P`.
* `Papers.arxiv_2407_02167.vv_fameConsistency`: every reachable state of `vvLTS` satisfies
  `FameConsistency` (Listing 6).
* `Papers.arxiv_2407_02167.anchorAgreement_of_fameConsistency`: `FameConsistency` yields
  Property 2 (`AnchorAgreement`).
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib

/-! ### Uniform Frame-DAG Interface for Virtual Voting -/

/-- Uniform view of a structured DAG or witness DAG (`main.tex:412-428`): each node has a `frame`
number, a `source` process ID, and a finite set `refs` of referenced/strongly-seen nodes. -/
@[ext]
structure VVNodeView (P V : Type*) where
  /-- Frame (or zero-based round) index of a node. -/
  frame : V → ℕ
  /-- Creator/source process of a node. -/
  source : V → P
  /-- Referenced nodes (direct references in Aleph, strongly-seen witnesses in Hashgraph). -/
  refs : V → Finset V

/-- Abstract **Reference Consistency** over a `VVNodeView` (unifying Listing 6
`ReferenceConsistency` and `StronglyseenConsistency`): any two nodes in correct processes' local
DAGs referencing nodes with the same `(frame, source)` reference the exact same node. -/
def VVRefConsistent {P V : Type*} (view : VVNodeView P V) (F : Finset P)
    (dag : P → Set V) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ s ∈ dag q, ∀ l ∈ dag p,
    ∀ a ∈ view.refs s, ∀ e ∈ view.refs l,
      view.frame a = view.frame e → view.source a = view.source e → a = e

/-- Elimination lemma for `VVRefConsistent`. -/
theorem VVRefConsistent.eq_of_refs {P V : Type*} {view : VVNodeView P V} {F : Finset P}
    {dag : P → Set V} (hRC : VVRefConsistent view F dag)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {s l a e : V}
    (hs : s ∈ dag q) (hl : l ∈ dag p)
    (ha : a ∈ view.refs s) (he : e ∈ view.refs l)
    (hf : view.frame a = view.frame e) (hsrc : view.source a = view.source e) : a = e :=
  hRC p q hp hq s hs l hl a ha e he hf hsrc

/-- Previous-frame downward closure: for every node `v` in a correct process's local DAG, every
referenced node in frame `view.frame v - 1` also belongs to that process's local DAG. -/
def VVPrevClosed {P V : Type*} (view : VVNodeView P V) (F : Finset P)
    (dag : P → Set V) : Prop :=
  ∀ p, p ∉ F → ∀ v ∈ dag p, ∀ u ∈ view.refs v, view.frame u + 1 = view.frame v → u ∈ dag p

/-- Previous-frame quorum degree: every node `v` in a correct process's local DAG at frame `k + 1`
references frame-`k` nodes from at least `n - f` distinct sources. -/
def VVQuorumDegree {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (F : Finset P) (f : ℕ) (dag : P → Set V) : Prop :=
  ∀ p, p ∉ F → ∀ v ∈ dag p, ∀ k, view.frame v = k + 1 →
    Fintype.card P - f ≤
      (Finset.univ.filter fun w : P ↦
        ∃ u ∈ view.refs v, view.frame u = k ∧ view.source u = w).card

/-! ### Recursive Virtual Voting Binary Agreement Protocol -/

/-- Recursive virtual voting function `vvVoteAux` computing the binary vote of node `v` on target
slot `(r, o)` at voting round offset `d = view.frame v - r`:
- `d = 0`: default `false` (voting starts at `d = 1`);
- `d = 1`: `true` iff `v` references a frame-`r` node of source `o`;
- `d = m + 2`: counts distinct sources in frame `r + m + 1` referenced by `v` voting `true` vs
  `false`; picks `b` on supermajority `≥ n - f`, else `coin (r + m + 2)` on a coin round, else
  majority vote. -/
def vvVoteAux {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (r : ℕ) (o : P) : ℕ → V → Bool
  | 0, _ => false
  | 1, v => decide (∃ x ∈ view.refs v, view.frame x = r ∧ view.source x = o)
  | m + 2, v =>
    let trueSources := Finset.univ.filter fun w : P ↦
      ∃ u ∈ view.refs v, view.frame u = r + m + 1 ∧ view.source u = w ∧
        vvVoteAux view f isCoinRound coin r o (m + 1) u = true
    let falseSources := Finset.univ.filter fun w : P ↦
      ∃ u ∈ view.refs v, view.frame u = r + m + 1 ∧ view.source u = w ∧
        vvVoteAux view f isCoinRound coin r o (m + 1) u = false
    if Fintype.card P - f ≤ trueSources.card then
      true
    else if Fintype.card P - f ≤ falseSources.card then
      false
    else if isCoinRound (m + 2) then
      coin (r + m + 2)
    else
      decide (falseSources.card ≤ trueSources.card)

/-- Virtual vote of node `v` on target slot `(r, o)`. -/
def vvVote {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (r : ℕ) (o : P) (v : V) : Bool :=
  vvVoteAux view f isCoinRound coin r o (view.frame v - r) v

/-- Sources of frame-`(r + m + 1)` nodes referenced by `v` that cast virtual vote `b` on `(r, o)`.
-/
def vvSourcesVoting {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (r : ℕ) (o : P) (m : ℕ) (b : Bool) (v : V) : Finset P :=
  Finset.univ.filter fun w : P ↦
    ∃ u ∈ view.refs v, view.frame u = r + m + 1 ∧ view.source u = w ∧
      vvVoteAux view f isCoinRound coin r o (m + 1) u = b

/-- Virtual voting decision of node `v` on target slot `(r, o)` at voting round `view.frame v`:
in a non-coin round at frame `r + m + 2`, `v` decides `some true` if `≥ n - f` distinct sources
in frame `r + m + 1` voted `true`, `some false` if `≥ n - f` voted `false`, and `none` otherwise.
-/
def vvDecides {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (r : ℕ) (o : P) (v : V) : Option Bool :=
  if r + 2 ≤ view.frame v then
    let m := view.frame v - (r + 2)
    if isCoinRound (m + 2) then
      none
    else if Fintype.card P - f ≤
        (vvSourcesVoting view f isCoinRound coin r o m true v).card then
      some true
    else if Fintype.card P - f ≤
        (vvSourcesVoting view f isCoinRound coin r o m false v).card then
      some false
    else
      none
  else
    none

/-- Base-round positive decision criterion (`view.frame v = r + 2`, non-coin round):
if `v` references frame-`(r + 1)` nodes from `≥ n - f` distinct sources that each reference a
frame-`r` node of source `o`, then `vvDecides view f isCoinRound coin r o v = some true`. -/
theorem vvDecides_eq_some_true_base {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {r : ℕ} {o : P} {v : V}
    (hvf : view.frame v = r + 2) (hnc : isCoinRound 2 = false)
    (hcard : Fintype.card P - f ≤
      (Finset.univ.filter fun w : P ↦
        ∃ u ∈ view.refs v, view.frame u = r + 1 ∧ view.source u = w ∧
          ∃ x ∈ view.refs u, view.frame x = r ∧ view.source x = o).card) :
    vvDecides view f isCoinRound coin r o v = some true := by
  unfold vvDecides
  have hge : r + 2 ≤ view.frame v := by omega
  have hm : view.frame v - (r + 2) = 0 := by omega
  simp only [hge, ↓reduceIte, hm, zero_add, hnc, Bool.false_eq_true]
  have hcard' : Fintype.card P - f ≤
      (vvSourcesVoting view f isCoinRound coin r o 0 true v).card := by
    refine le_trans hcard (Finset.card_le_card fun w hw ↦ ?_)
    simp only [vvSourcesVoting, Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hw ⊢
    rcases hw with ⟨u, hu, huf, hus, hx⟩
    exact ⟨u, hu, huf, hus, by simp [vvVoteAux, hx]⟩
  simp only [hcard', ↓reduceIte]

/-- Base-round negative decision criterion (`view.frame v = r + 2`, non-coin round):
if no frame-`(r + 1)` node referenced by `v` references a frame-`r` node of source `o`, and `v`
references frame-`(r + 1)` nodes from `≥ n - f` distinct sources (with `f < n`), then
`vvDecides view f isCoinRound coin r o v = some false`. -/
theorem vvDecides_eq_some_false_base {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {r : ℕ} {o : P} {v : V}
    (hf : f < Fintype.card P)
    (hvf : view.frame v = r + 2) (hnc : isCoinRound 2 = false)
    (hno : ∀ u ∈ view.refs v, view.frame u = r + 1 →
      ¬ ∃ x ∈ view.refs u, view.frame x = r ∧ view.source x = o)
    (hcard : Fintype.card P - f ≤
      (Finset.univ.filter fun w : P ↦
        ∃ u ∈ view.refs v, view.frame u = r + 1 ∧ view.source u = w).card) :
    vvDecides view f isCoinRound coin r o v = some false := by
  unfold vvDecides
  have hge : r + 2 ≤ view.frame v := by omega
  have hm : view.frame v - (r + 2) = 0 := by omega
  simp only [hge, ↓reduceIte, hm, zero_add, hnc, Bool.false_eq_true]
  have htrue_empty : vvSourcesVoting view f isCoinRound coin r o 0 true v = ∅ := by
    ext w
    simp only [vvSourcesVoting, Finset.mem_filter, Finset.mem_univ, true_and, add_zero,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    intro u hu huf _ hvote
    simp only [vvVoteAux, decide_eq_true_eq] at hvote
    exact hno u hu huf hvote
  have hnot_true : ¬ Fintype.card P - f ≤
      (vvSourcesVoting view f isCoinRound coin r o 0 true v).card := by
    rw [htrue_empty, Finset.card_empty]
    omega
  have hfalse_card : Fintype.card P - f ≤
      (vvSourcesVoting view f isCoinRound coin r o 0 false v).card := by
    refine le_trans hcard (Finset.card_le_card fun w hw ↦ ?_)
    simp only [vvSourcesVoting, Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hw ⊢
    rcases hw with ⟨u, hu, huf, hus⟩
    exact ⟨u, hu, huf, hus, by simp [vvVoteAux, hno u hu huf]⟩
  simp only [hnot_true, hfalse_card, ↓reduceIte]

private theorem vvVoteAux_succ_succ_eq {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (r : ℕ) (o : P) (m : ℕ) (v : V) :
    vvVoteAux view f isCoinRound coin r o (m + 2) v =
      if Fintype.card P - f ≤ (vvSourcesVoting view f isCoinRound coin r o m true v).card then
        true
      else if Fintype.card P - f ≤
          (vvSourcesVoting view f isCoinRound coin r o m false v).card then
        false
      else if isCoinRound (m + 2) then
        coin (r + m + 2)
      else
        decide ((vvSourcesVoting view f isCoinRound coin r o m false v).card ≤
          (vvSourcesVoting view f isCoinRound coin r o m true v).card) :=
  rfl

private theorem vvDecides_eq_some_iff {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound : ℕ → Bool} {coin : ℕ → Bool}
    {r : ℕ} {o : P} {v : V} {m : ℕ} (hfrm : view.frame v = r + m + 2) {b : Bool} :
    vvDecides view f isCoinRound coin r o v = some b →
      isCoinRound (m + 2) = false ∧
        Fintype.card P - f ≤ (vvSourcesVoting view f isCoinRound coin r o m b v).card := by
  intro hdec
  unfold vvDecides at hdec
  have hge : r + 2 ≤ view.frame v := by omega
  have hm : view.frame v - (r + 2) = m := by omega
  simp only [hge, ↓reduceIte, hm] at hdec
  cases hcoin : isCoinRound (m + 2) with
  | true => simp [hcoin] at hdec
  | false =>
    simp only [hcoin, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases ht : Fintype.card P - f ≤
        (vvSourcesVoting view f isCoinRound coin r o m true v).card
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hdec
      subst hdec
      exact ⟨rfl, ht⟩
    · simp only [ht, ↓reduceIte] at hdec
      by_cases hf : Fintype.card P - f ≤
          (vvSourcesVoting view f isCoinRound coin r o m false v).card
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        exact ⟨rfl, hf⟩
      · simp only [hf, ↓reduceIte] at hdec
        cases hdec

/-- **Same-Round Unanimous Lock Lemma**:
under `3 * f < n`, Reference Consistency, and quorum reference degree `≥ n - f`, if any node `v`
at frame `r + m + 2` in a correct process's DAG decides `some b`, then EVERY node `w` at frame
`r + m + 2` in any correct process's DAG votes `b` and does NOT decide `some (!b)`. -/
theorem vv_same_round_lock {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {F : Finset P} {f : ℕ}
    {isCoinRound : ℕ → Bool} {coin : ℕ → Bool} {dag : P → Set V}
    (hthresh : 3 * f < Fintype.card P)
    (href : VVRefConsistent view F dag)
    (hdeg : VVQuorumDegree view F f dag)
    {p : P} (hp : p ∉ F) {r m : ℕ} {o : P} {v : V} {b : Bool}
    (hv_dag : v ∈ dag p) (hvf : view.frame v = r + m + 2)
    (hdec : vvDecides view f isCoinRound coin r o v = some b) :
    ∀ q, q ∉ F → ∀ w ∈ dag q, view.frame w = r + m + 2 →
      vvVoteAux view f isCoinRound coin r o (m + 2) w = b ∧
        vvDecides view f isCoinRound coin r o w ≠ some (!b) := by
  obtain ⟨hncoin, hSv_card⟩ := vvDecides_eq_some_iff hvf hdec
  set Sv := vvSourcesVoting view f isCoinRound coin r o m b v
  intro q hq w hw_dag hwf
  set Rw := Finset.univ.filter fun s : P ↦
    ∃ u ∈ view.refs w, view.frame u = r + m + 1 ∧ view.source u = s
  have hRw_card : Fintype.card P - f ≤ Rw.card := hdeg q hq w hw_dag (r + m + 1) hwf
  set Wb := vvSourcesVoting view f isCoinRound coin r o m b w
  set Wnb := vvSourcesVoting view f isCoinRound coin r o m (!b) w
  have hsub_b : Rw ∩ Sv ⊆ Wb := by
    intro s hs
    rw [Finset.mem_inter] at hs
    obtain ⟨u, hu_ref, huf, hus⟩ := (Finset.mem_filter.1 hs.1).2
    obtain ⟨u', hu'_ref, hu'f, hu's, hu'v⟩ := (Finset.mem_filter.1 hs.2).2
    have hueq : u = u' := href p q hp hq w hw_dag v hv_dag u hu_ref u' hu'_ref
      (huf.trans hu'f.symm) (hus.trans hu's.symm)
    subst hueq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ s, u, hu_ref, huf, hus, hu'v⟩
  have hsub_nb : Wnb ⊆ Finset.univ \ Sv := by
    intro s hs
    obtain ⟨u, hu_ref, huf, hus, huv⟩ := (Finset.mem_filter.1 hs).2
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ s, fun hsSv ↦ ?_⟩
    obtain ⟨u', hu'_ref, hu'f, hu's, hu'v⟩ := (Finset.mem_filter.1 hsSv).2
    have hueq : u = u' := href p q hp hq w hw_dag v hv_dag u hu_ref u' hu'_ref
      (huf.trans hu'f.symm) (hus.trans hu's.symm)
    subst hueq
    rw [hu'v] at huv
    cases b <;> cases huv
  have hcard_inter : Fintype.card P - 2 * f ≤ (Rw ∩ Sv).card := by
    have hiu := Finset.card_union_add_card_inter Rw Sv
    have hu : (Rw ∪ Sv).card ≤ Fintype.card P := Finset.card_le_univ _
    omega
  have hWb_ge : Fintype.card P - 2 * f ≤ Wb.card :=
    le_trans hcard_inter (Finset.card_le_card hsub_b)
  have hWnb_le : Wnb.card ≤ f := by
    have h1 := Finset.card_le_card hsub_nb
    have h2 : (Finset.univ \ Sv).card = Fintype.card P - Sv.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  have hnb_lt_quorum : Wnb.card < Fintype.card P - f := by omega
  have hnb_lt_b : Wnb.card < Wb.card := by omega
  have hnot_dec : vvDecides view f isCoinRound coin r o w ≠ some (!b) := by
    intro hbad
    have hcontra := (vvDecides_eq_some_iff hwf hbad).2
    exact absurd hcontra (not_le_of_gt hnb_lt_quorum)
  refine ⟨?_, hnot_dec⟩
  rw [vvVoteAux_succ_succ_eq]
  cases b with
  | true =>
    change (if Fintype.card P - f ≤ Wb.card then true
      else if Fintype.card P - f ≤ Wnb.card then false
      else if isCoinRound (m + 2) then coin (r + m + 2)
      else decide (Wnb.card ≤ Wb.card)) = true
    by_cases ht : Fintype.card P - f ≤ Wb.card
    · simp only [ht, ↓reduceIte]
    · have hnf : ¬ Fintype.card P - f ≤ Wnb.card := not_le_of_gt hnb_lt_quorum
      have hle : Wnb.card ≤ Wb.card := le_of_lt hnb_lt_b
      simp only [ht, hnf, hncoin, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact hle
  | false =>
    change (if Fintype.card P - f ≤ Wnb.card then true
      else if Fintype.card P - f ≤ Wb.card then false
      else if isCoinRound (m + 2) then coin (r + m + 2)
      else decide (Wb.card ≤ Wnb.card)) = false
    have hnt : ¬ Fintype.card P - f ≤ Wnb.card := not_le_of_gt hnb_lt_quorum
    by_cases hf : Fintype.card P - f ≤ Wb.card
    · simp only [hnt, hf, ↓reduceIte]
    · have hnle : ¬ Wb.card ≤ Wnb.card := not_le_of_gt hnb_lt_b
      simp only [hnt, hf, hncoin, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      exact hnle

/-- **One-Round Unanimous Propagation Lemma**:
if every node at frame `r + k + 1` in all correct processes' DAGs votes `b`, then every node at
frame `r + k + 2` in all correct processes' DAGs votes `b` (whether normal or coin round) and
never decides `some (!b)`. -/
theorem vv_unanimous_step {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {F : Finset P} {f : ℕ}
    {isCoinRound : ℕ → Bool} {coin : ℕ → Bool} {dag : P → Set V}
    (hthresh : 3 * f < Fintype.card P)
    (hclosed : VVPrevClosed view F dag)
    (hdeg : VVQuorumDegree view F f dag)
    {r k : ℕ} {o : P} {b : Bool}
    (huniv : ∀ p, p ∉ F → ∀ u ∈ dag p, view.frame u = r + k + 1 →
      vvVoteAux view f isCoinRound coin r o (k + 1) u = b) :
    ∀ q, q ∉ F → ∀ w ∈ dag q, view.frame w = r + k + 2 →
      vvVoteAux view f isCoinRound coin r o (k + 2) w = b ∧
        vvDecides view f isCoinRound coin r o w ≠ some (!b) := by
  intro q hq w hw_dag hwf
  set Rw := Finset.univ.filter fun s : P ↦
    ∃ u ∈ view.refs w, view.frame u = r + k + 1 ∧ view.source u = s
  have hRw_card : Fintype.card P - f ≤ Rw.card := hdeg q hq w hw_dag (r + k + 1) hwf
  set Wb := vvSourcesVoting view f isCoinRound coin r o k b w
  set Wnb := vvSourcesVoting view f isCoinRound coin r o k (!b) w
  have hsub : Rw ⊆ Wb := by
    intro s hs
    obtain ⟨u, hu_ref, huf, hus⟩ := (Finset.mem_filter.1 hs).2
    have hu_dag : u ∈ dag q := hclosed q hq w hw_dag u hu_ref (by omega)
    have huv : vvVoteAux view f isCoinRound coin r o (k + 1) u = b := huniv q hq u hu_dag huf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ s, u, hu_ref, huf, hus, huv⟩
  have hWb_ge : Fintype.card P - f ≤ Wb.card := le_trans hRw_card (Finset.card_le_card hsub)
  have hWnb_empty : Wnb = ∅ := by
    ext s
    simp only [Wnb, vvSourcesVoting, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_exists, not_and]
    intro u hu_ref huf _ huv
    have hu_dag : u ∈ dag q := hclosed q hq w hw_dag u hu_ref (by omega)
    have hb_eq := huniv q hq u hu_dag huf
    rw [hb_eq] at huv
    cases b <;> cases huv
  have hWnb_card : Wnb.card = 0 := by rw [hWnb_empty, Finset.card_empty]
  have hnb_lt : Wnb.card < Fintype.card P - f := by omega
  have hnot_dec : vvDecides view f isCoinRound coin r o w ≠ some (!b) := by
    intro hbad
    have hcontra := (vvDecides_eq_some_iff hwf hbad).2
    exact absurd hcontra (not_le_of_gt hnb_lt)
  refine ⟨?_, hnot_dec⟩
  rw [vvVoteAux_succ_succ_eq]
  cases b with
  | true =>
    change (if Fintype.card P - f ≤ Wb.card then true else _) = true
    simp only [hWb_ge, ↓reduceIte]
  | false =>
    change (if Fintype.card P - f ≤ Wnb.card then true
      else if Fintype.card P - f ≤ Wb.card then false else _) = false
    have hnt : ¬ Fintype.card P - f ≤ Wnb.card := not_le_of_gt hnb_lt
    simp only [hnt, hWb_ge, ↓reduceIte]

/-- **Future-Round Unanimous Lock**: once every node at frame `r + k + 1` in all correct processes'
DAGs votes `b`, every node at every frame `r + k + 1 + t` (`t ≥ 0`) votes `b`, and for `t ≥ 1`
never decides `some (!b)`. -/
theorem vv_unanimous_future {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {F : Finset P} {f : ℕ}
    {isCoinRound : ℕ → Bool} {coin : ℕ → Bool} {dag : P → Set V}
    (hthresh : 3 * f < Fintype.card P)
    (hclosed : VVPrevClosed view F dag)
    (hdeg : VVQuorumDegree view F f dag)
    {r k : ℕ} {o : P} {b : Bool}
    (huniv : ∀ p, p ∉ F → ∀ u ∈ dag p, view.frame u = r + k + 1 →
      vvVoteAux view f isCoinRound coin r o (k + 1) u = b) :
    ∀ t, (∀ q, q ∉ F → ∀ w ∈ dag q, view.frame w = r + (k + t) + 1 →
      vvVoteAux view f isCoinRound coin r o (k + t + 1) w = b) ∧
      (1 ≤ t → ∀ q, q ∉ F → ∀ w ∈ dag q, view.frame w = r + (k + t) + 1 →
        vvDecides view f isCoinRound coin r o w ≠ some (!b)) := by
  intro t
  induction t with
  | zero =>
    exact ⟨fun q hq w hw hwf ↦ huniv q hq w hw (by simpa using hwf), fun h ↦ by omega⟩
  | succ t ih =>
    have hstep := vv_unanimous_step hthresh hclosed hdeg ih.1
    refine ⟨fun q hq w hw hwf ↦ ?_, fun _ q hq w hw hwf ↦ ?_⟩
    · have hwf' : view.frame w = r + (k + t) + 2 := by omega
      have h1 := (hstep q hq w hw hwf').1
      have hidx : k + t + 2 = k + (t + 1) + 1 := by omega
      rwa [hidx] at h1
    · have hwf' : view.frame w = r + (k + t) + 2 := by omega
      exact (hstep q hq w hw hwf').2

/-- **Virtual Voting Binary Agreement**:
under `3 * f < n`, Reference Consistency, previous-frame closure, and quorum degree `≥ n - f`,
any two deciding nodes `v ∈ dag p`, `w ∈ dag q` (`p, q ∉ F`) on the same target slot `(r, o)`
agree on their binary decision `b₁ = b₂`. -/
theorem vv_decision_agreement {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {F : Finset P} {f : ℕ}
    {isCoinRound : ℕ → Bool} {coin : ℕ → Bool} {dag : P → Set V}
    (hthresh : 3 * f < Fintype.card P)
    (href : VVRefConsistent view F dag)
    (hclosed : VVPrevClosed view F dag)
    (hdeg : VVQuorumDegree view F f dag)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {r : ℕ} {o : P} {v w : V} {b₁ b₂ : Bool}
    (hv_dag : v ∈ dag p) (hw_dag : w ∈ dag q)
    (hdec₁ : vvDecides view f isCoinRound coin r o v = some b₁)
    (hdec₂ : vvDecides view f isCoinRound coin r o w = some b₂) :
    b₁ = b₂ := by
  have hge₁ : r + 2 ≤ view.frame v := by
    by_contra hlt
    unfold vvDecides at hdec₁
    simp only [hlt, ↓reduceIte] at hdec₁
    cases hdec₁
  have hge₂ : r + 2 ≤ view.frame w := by
    by_contra hlt
    unfold vvDecides at hdec₂
    simp only [hlt, ↓reduceIte] at hdec₂
    cases hdec₂
  suffices hle : ∀ {p₁ p₂ : P} {v₁ v₂ : V} {b₁' b₂' : Bool},
      p₁ ∉ F → p₂ ∉ F → v₁ ∈ dag p₁ → v₂ ∈ dag p₂ →
      r + 2 ≤ view.frame v₁ → view.frame v₁ ≤ view.frame v₂ →
      vvDecides view f isCoinRound coin r o v₁ = some b₁' →
      vvDecides view f isCoinRound coin r o v₂ = some b₂' →
      b₁' = b₂' by
    rcases le_total (view.frame v) (view.frame w) with hvw | hwv
    · exact hle hp hq hv_dag hw_dag hge₁ hvw hdec₁ hdec₂
    · exact (hle hq hp hw_dag hv_dag hge₂ hwv hdec₂ hdec₁).symm
  intro p₁ p₂ v₁ v₂ b₁' b₂' hp₁ hp₂ hv₁ hv₂ hge₁' hvw hdec₁' hdec₂'
  set m := view.frame v₁ - (r + 2)
  have hv₁f : view.frame v₁ = r + m + 2 := by omega
  have hlock := vv_same_round_lock hthresh href hdeg hp₁ hv₁ hv₁f hdec₁'
  rcases eq_or_lt_of_le hvw with hEq | hLt
  · have hneq := (hlock p₂ hp₂ v₂ hv₂ (hEq.symm.trans hv₁f)).2
    by_contra hne
    have hb : b₂' = !b₁' := by cases b₁' <;> cases b₂' <;> simp_all
    exact hneq (hb ▸ hdec₂')
  · set t := view.frame v₂ - view.frame v₁
    have ht1 : 1 ≤ t := by omega
    have hv₂f : view.frame v₂ = r + ((m + 1) + t) + 1 := by omega
    have hfut := vv_unanimous_future hthresh hclosed hdeg
      (k := m + 1) (fun q' hq' u hu huf ↦ (hlock q' hq' u hu (by omega)).1) t
    have hneq := hfut.2 ht1 p₂ hp₂ v₂ hv₂ hv₂f
    by_contra hne
    have hb : b₂' = !b₁' := by cases b₁' <;> cases b₂' <;> simp_all
    exact hneq (hb ▸ hdec₂')

/-- **Witness Existence for Famous Decisions**:
if a node `v ∈ dag p` (`p ∉ F`) decides `some true` for target slot `(r, o)`, then `dag p`
contains a frame-`(r + 1)` node referencing a frame-`r` node of source `o`. -/
theorem vv_true_implies_exists_ref {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {F : Finset P} {f : ℕ}
    {isCoinRound : ℕ → Bool} {coin : ℕ → Bool} {dag : P → Set V}
    (hthresh : 3 * f < Fintype.card P)
    (hclosed : VVPrevClosed view F dag)
    (hdeg : VVQuorumDegree view F f dag)
    {p : P} (hp : p ∉ F) {r : ℕ} {o : P} {v : V}
    (hv_dag : v ∈ dag p) (hdec : vvDecides view f isCoinRound coin r o v = some true) :
    ∃ u ∈ dag p, view.frame u = r + 1 ∧
      ∃ x ∈ view.refs u, view.frame x = r ∧ view.source x = o := by
  by_contra hno
  push Not at hno
  have hge : r + 2 ≤ view.frame v := by
    by_contra hlt
    unfold vvDecides at hdec
    simp only [hlt, ↓reduceIte] at hdec
    cases hdec
  let singleDag : P → Set V := fun _ ↦ dag p
  have hcl_single : VVPrevClosed view ∅ singleDag :=
    fun _ _ w hw u hu huf ↦ hclosed p hp w hw u hu huf
  have hdeg_single : VVQuorumDegree view ∅ f singleDag :=
    fun _ _ w hw k hwf ↦ hdeg p hp w hw k hwf
  have huniv0 : ∀ q, q ∉ (∅ : Finset P) → ∀ u ∈ singleDag q, view.frame u = r + 0 + 1 →
      vvVoteAux view f isCoinRound coin r o (0 + 1) u = false := by
    intro _ _ u hu huf
    simp only [vvVoteAux, decide_eq_false_iff_not, not_exists, not_and]
    intro x hx hxf hxs
    exact hno u hu (by omega) x hx hxf hxs
  set t := view.frame v - (r + 1)
  have ht1 : 1 ≤ t := by omega
  have hvf : view.frame v = r + (0 + t) + 1 := by omega
  have hfut := vv_unanimous_future (r := r) (k := 0) (o := o) (b := false)
    hthresh hcl_single hdeg_single huniv0 t
  exact hfut.2 ht1 p (Finset.notMem_empty p) v hv_dag hvf hdec

/-! ### Virtual Voting Ordering LTS and `FameConsistency` (Listing 6) -/

/-- State of the Virtual Voting (VV) ordering specification (Listing 6 `DecidedFrames`,
`FamousWitnesses`, `main.tex:455-461`, paired with the evolving reference-consistent node DAG). -/
@[ext]
structure VVState (P V : Type*) where
  /-- Local structured/witness DAG of each process `p`. -/
  nodeDAG : P → Set V
  /-- Whether process `p` has decided all candidate slots in frame `r` (`DecidedFrames`). -/
  decidedFrames : P → ℕ → Bool
  /-- Set of famous witnesses decided by process `p` for frame `r` (`FamousWitnesses`). -/
  famousWitnesses : P → ℕ → Finset V
  /-- Set of Byzantine-faulty processes (`faulty`). -/
  faulty : Finset P

/-- Initial state of the VV ordering specification with faulty set `F`. -/
def vvInit {P V : Type*} (F : Finset P) : VVState P V where
  nodeDAG := fun _ ↦ ∅
  decidedFrames := fun _ _ ↦ false
  famousWitnesses := fun _ _ ↦ ∅
  faulty := F

@[simp] theorem vvInit_nodeDAG {P V : Type*} (F : Finset P) (p : P) :
    (vvInit (V := V) F).nodeDAG p = ∅ := by rfl

@[simp] theorem vvInit_decidedFrames {P V : Type*} (F : Finset P) (p : P) (r : ℕ) :
    (vvInit (V := V) F).decidedFrames p r = false := by rfl

@[simp] theorem vvInit_famousWitnesses {P V : Type*} (F : Finset P) (p : P) (r : ℕ) :
    (vvInit (V := V) F).famousWitnesses p r = ∅ := by rfl

@[simp] theorem vvInit_faulty {P V : Type*} (F : Finset P) :
    (vvInit (V := V) F).faulty = F := by rfl

/-- Actions of the VV ordering specification. -/
inductive VVAction (P V : Type*) : Type _
  /-- Process `p` adds a node `v` to its structured/witness DAG (preserving Reference Consistency,
  previous-frame closure, and quorum degree). -/
  | addNode (p : P) (v : V)
  /-- Process `p` completes Virtual Voting for frame `r`, recording `famous` as
  `famousWitnesses p r` and setting `decidedFrames p r := true`. -/
  | decideFrame (p : P) (r : ℕ) (famous : Finset V)

/-- Single-step transition relation for Virtual Voting ordering. -/
def vvStep {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (s : VVState P V) (a : VVAction P V) (s' : VVState P V) : Prop :=
  match a with
  | .addNode p v =>
      let newDAG : P → Set V := fun q ↦ if q = p then insert v (s.nodeDAG q) else s.nodeDAG q
      (p ∉ s.faulty →
        (∀ u ∈ view.refs v, view.frame u + 1 = view.frame v → u ∈ s.nodeDAG p) ∧
        (∀ k, view.frame v = k + 1 →
          Fintype.card P - f ≤
            (Finset.univ.filter fun w : P ↦
              ∃ u ∈ view.refs v, view.frame u = k ∧ view.source u = w).card) ∧
        (∀ q, q ∉ s.faulty → ∀ w ∈ newDAG q,
          ∀ a ∈ view.refs v, ∀ e ∈ view.refs w,
            view.frame a = view.frame e → view.source a = view.source e → a = e)) ∧
      s' = {
        nodeDAG := newDAG
        decidedFrames := s.decidedFrames
        famousWitnesses := s.famousWitnesses
        faulty := s.faulty
      }
  | .decideFrame p r famous =>
      s.decidedFrames p r = false ∧
      (p ∉ s.faulty →
        (∀ o : P, ∃ v ∈ s.nodeDAG p, (vvDecides view f isCoinRound coin r o v).isSome) ∧
        (∀ x : V, x ∈ famous ↔
          ∃ u ∈ s.nodeDAG p, view.frame u = r + 1 ∧ x ∈ view.refs u ∧ view.frame x = r ∧
            ∃ v ∈ s.nodeDAG p, vvDecides view f isCoinRound coin r (view.source x) v = some true)) ∧
      s' = {
        nodeDAG := s.nodeDAG
        decidedFrames := fun q r' ↦ if q = p ∧ r' = r then true else s.decidedFrames q r'
        famousWitnesses := fun q r' ↦ if q = p ∧ r' = r then famous else s.famousWitnesses q r'
        faulty := s.faulty
      }

/-- Labeled transition system (`Cslib.LTS`) for Virtual Voting ordering. -/
def vvLTS {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) :
    LTS (VVState P V) (VVAction P V) where
  Tr := vvStep view f isCoinRound coin

/-- Transition introduction for `VVAction.addNode`. -/
theorem vvLTS_tr_addNode {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : VVState P V} {p : P} {v : V}
    (hhon : p ∉ s.faulty →
      (∀ u ∈ view.refs v, view.frame u + 1 = view.frame v → u ∈ s.nodeDAG p) ∧
      (∀ k, view.frame v = k + 1 →
        Fintype.card P - f ≤
          (Finset.univ.filter fun w : P ↦
            ∃ u ∈ view.refs v, view.frame u = k ∧ view.source u = w).card) ∧
      (∀ q, q ∉ s.faulty → ∀ w ∈ (if q = p then insert v (s.nodeDAG q) else s.nodeDAG q),
        ∀ a ∈ view.refs v, ∀ e ∈ view.refs w,
          view.frame a = view.frame e → view.source a = view.source e → a = e))
    (hs' : s' = {
      nodeDAG := fun q ↦ if q = p then insert v (s.nodeDAG q) else s.nodeDAG q
      decidedFrames := s.decidedFrames
      famousWitnesses := s.famousWitnesses
      faulty := s.faulty
    }) :
    (vvLTS view f isCoinRound coin).Tr s (VVAction.addNode p v) s' :=
  ⟨hhon, hs'⟩

/-- Transition characterization for `VVAction.decideFrame`. -/
theorem vvLTS_tr_decideFrame_iff {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : VVState P V} {p : P} {r : ℕ} {famous : Finset V} :
    (vvLTS view f isCoinRound coin).Tr s (VVAction.decideFrame p r famous) s' ↔
      s.decidedFrames p r = false ∧
      (p ∉ s.faulty →
        (∀ o : P, ∃ v ∈ s.nodeDAG p, (vvDecides view f isCoinRound coin r o v).isSome) ∧
        (∀ x : V, x ∈ famous ↔
          ∃ u ∈ s.nodeDAG p, view.frame u = r + 1 ∧ x ∈ view.refs u ∧ view.frame x = r ∧
            ∃ v ∈ s.nodeDAG p, vvDecides view f isCoinRound coin r (view.source x) v = some true)) ∧
      s' = {
        nodeDAG := s.nodeDAG
        decidedFrames := fun q r' ↦ if q = p ∧ r' = r then true else s.decidedFrames q r'
        famousWitnesses := fun q r' ↦ if q = p ∧ r' = r then famous else s.famousWitnesses q r'
        faulty := s.faulty
      } := Iff.rfl

/-- Transition introduction for `VVAction.decideFrame`. -/
theorem vvLTS_tr_decideFrame {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound coin : ℕ → Bool}
    {s s' : VVState P V} {p : P} {r : ℕ} {famous : Finset V}
    (hnot : s.decidedFrames p r = false)
    (hhon : p ∉ s.faulty →
      (∀ o : P, ∃ v ∈ s.nodeDAG p, (vvDecides view f isCoinRound coin r o v).isSome) ∧
      (∀ x : V, x ∈ famous ↔
        ∃ u ∈ s.nodeDAG p, view.frame u = r + 1 ∧ x ∈ view.refs u ∧ view.frame x = r ∧
          ∃ v ∈ s.nodeDAG p, vvDecides view f isCoinRound coin r (view.source x) v = some true))
    (hs' : s' = {
      nodeDAG := s.nodeDAG
      decidedFrames := fun q r' ↦ if q = p ∧ r' = r then true else s.decidedFrames q r'
      famousWitnesses := fun q r' ↦ if q = p ∧ r' = r then famous else s.famousWitnesses q r'
      faulty := s.faulty
    }) :
    (vvLTS view f isCoinRound coin).Tr s (VVAction.decideFrame p r famous) s' :=
  ⟨hnot, hhon, hs'⟩

/-- **Listing 6 `FameConsistency`** (`main.tex:457-460`):
for any two correct processes `p, q ∉ s.faulty` and any frame `r`, if both have decided frame `r`,
then they agree on `famousWitnesses`: `s.famousWitnesses p r = s.famousWitnesses q r`. -/
def FameConsistency {P V : Type*} (s : VVState P V) : Prop :=
  ∀ p q, p ∉ s.faulty → q ∉ s.faulty → ∀ r,
    s.decidedFrames p r = true → s.decidedFrames q r = true →
      s.famousWitnesses p r = s.famousWitnesses q r

/-- Inductive safety invariant for Virtual Voting ordering. -/
structure VVInv {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (s : VVState P V) : Prop where
  /-- Reference Consistency holds across all correct processes' local node DAGs. -/
  ref_consistent : VVRefConsistent view s.faulty s.nodeDAG
  /-- Previous-frame downward closure holds for all correct processes' local node DAGs. -/
  prev_closed : VVPrevClosed view s.faulty s.nodeDAG
  /-- Quorum degree `≥ n - f` holds for every positive-frame node in correct processes' DAGs. -/
  quorum_degree : VVQuorumDegree view s.faulty f s.nodeDAG
  /-- Every decided frame at a correct process has a deciding node for every source `o : P`, and
  `famousWitnesses` contains exactly the frame-`r` witnesses whose source was decided `true`. -/
  decided_spec : ∀ p, p ∉ s.faulty → ∀ r, s.decidedFrames p r = true →
    (∀ o : P, ∃ v ∈ s.nodeDAG p, (vvDecides view f isCoinRound coin r o v).isSome) ∧
      (∀ x : V, x ∈ s.famousWitnesses p r ↔
        ∃ u ∈ s.nodeDAG p, view.frame u = r + 1 ∧ x ∈ view.refs u ∧ view.frame x = r ∧
          ∃ v ∈ s.nodeDAG p, vvDecides view f isCoinRound coin r (view.source x) v = some true)

/-- The initial VV state satisfies `VVInv`. -/
theorem vvInv_init {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool) (F : Finset P) :
    VVInv view f isCoinRound coin (vvInit F) where
  ref_consistent _ _ _ _ _ hs := False.elim hs
  prev_closed _ _ _ hv := False.elim hv
  quorum_degree _ _ _ hv := False.elim hv
  decided_spec _ _ _ h := by simp [vvInit] at h

/-- `VVInv` is a single-step transition invariant of `vvLTS` under `3 * f < Fintype.card P`. -/
theorem vvInv_trInv {P V : Type*} [Fintype P] [DecidableEq P]
    (view : VVNodeView P V) (f : ℕ) (isCoinRound : ℕ → Bool) (coin : ℕ → Bool)
    (hthresh : 3 * f < Fintype.card P) :
    (vvLTS view f isCoinRound coin).TrInv (VVInv view f isCoinRound coin) := by
  intro s a s' htr hinv
  cases a with
  | addNode p v =>
    rcases htr with ⟨hhon, rfl⟩
    let newDAG : P → Set V := fun q ↦ if q = p then insert v (s.nodeDAG q) else s.nodeDAG q
    have hsub_dag : ∀ q, s.nodeDAG q ⊆ newDAG q := by
      intro q x hx
      by_cases hqp : q = p
      · subst hqp
        simp only [newDAG, ↓reduceIte, Set.mem_insert_iff]; exact Or.inr hx
      · simp only [newDAG, hqp, ↓reduceIte]; exact hx
    have href' : VVRefConsistent view s.faulty newDAG := by
      intro q₁ q₂ hq₁ hq₂ s_n hs l_n hl a_r ha e_r he hfeq hseq
      have hmem : ∀ q x, x ∈ newDAG q → (q = p ∧ x = v) ∨ x ∈ s.nodeDAG q := by
        intro q x hx
        by_cases hqp : q = p
        · subst hqp
          simp only [newDAG, ↓reduceIte, Set.mem_insert_iff] at hx
          rcases hx with rfl | hx_old
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr hx_old
        · simp only [newDAG, hqp, ↓reduceIte] at hx
          exact Or.inr hx
      rcases hmem q₂ s_n hs with ⟨rfl, rfl⟩ | hs_old
      · exact (hhon hq₂).2.2 q₁ hq₁ l_n hl a_r ha e_r he hfeq hseq
      · rcases hmem q₁ l_n hl with ⟨rfl, rfl⟩ | hl_old
        · exact ((hhon hq₁).2.2 q₂ hq₂ s_n hs e_r he a_r ha hfeq.symm hseq.symm).symm
        · exact hinv.ref_consistent q₁ q₂ hq₁ hq₂ s_n hs_old l_n hl_old a_r ha e_r he hfeq hseq
    have hcl' : VVPrevClosed view s.faulty newDAG := by
      intro q hq w hw u hu huf
      by_cases hqp : q = p
      · subst hqp
        simp only [newDAG, ↓reduceIte, Set.mem_insert_iff] at hw ⊢
        rcases hw with rfl | hw_old
        · exact Or.inr ((hhon hq).1 u hu huf)
        · exact Or.inr (hinv.prev_closed q hq w hw_old u hu huf)
      · simp only [newDAG, hqp, ↓reduceIte] at hw ⊢
        exact hinv.prev_closed q hq w hw u hu huf
    have hdeg' : VVQuorumDegree view s.faulty f newDAG := by
      intro q hq w hw k hwf
      by_cases hqp : q = p
      · subst hqp
        simp only [newDAG, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact (hhon hq).2.1 k hwf
        · exact hinv.quorum_degree q hq w hw_old k hwf
      · simp only [newDAG, hqp, ↓reduceIte] at hw
        exact hinv.quorum_degree q hq w hw k hwf
    refine ⟨href', hcl', hdeg', ?_⟩
    intro q hq r hdec
    obtain ⟨hall, hfam⟩ := hinv.decided_spec q hq r hdec
    refine ⟨fun o ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨v_o, hv_o, hsome⟩ := hall o
      exact ⟨v_o, hsub_dag q hv_o, hsome⟩
    · constructor
      · intro hx
        obtain ⟨u, hu, huf, hxu, hxf, vd, hvd, hvdec⟩ := (hfam x).1 hx
        exact ⟨u, hsub_dag q hu, huf, hxu, hxf, vd, hsub_dag q hvd, hvdec⟩
      · rintro ⟨u, hu, huf, hxu, hxf, vd, hvd, hvdec⟩
        obtain ⟨vd₀, hvd₀, hsome⟩ := hall (view.source x)
        obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.1 hsome
        have hb_eq : b₀ = true :=
          vv_decision_agreement hthresh href' hcl' hdeg' hq hq
            (hsub_dag q hvd₀) hvd hb₀ hvdec
        subst hb_eq
        obtain ⟨u₀, hu₀, hu₀f, x₀, hx₀, hx₀f, hx₀s⟩ :=
          vv_true_implies_exists_ref hthresh hinv.prev_closed hinv.quorum_degree hq hvd₀ hb₀
        have hxeq : x = x₀ :=
          href' q q hq hq u hu u₀ (hsub_dag q hu₀) x hxu x₀ hx₀
            (hxf.trans hx₀f.symm) hx₀s.symm
        subst hxeq
        exact (hfam x).2 ⟨u₀, hu₀, hu₀f, hx₀, hx₀f, vd₀, hvd₀, hb₀⟩
  | decideFrame p r famous =>
    rcases htr with ⟨_, hhon, rfl⟩
    refine ⟨hinv.ref_consistent, hinv.prev_closed, hinv.quorum_degree, ?_⟩
    intro q hq r' hdec
    by_cases heq : q = p ∧ r' = r
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact hhon hq
    · simp only [heq, ↓reduceIte] at hdec ⊢
      exact hinv.decided_spec q hq r' hdec

/-- Every reachable state of `vvLTS` satisfies `VVInv`. -/
theorem vv_reachable_inv {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound : ℕ → Bool} {coin : ℕ → Bool}
    (hthresh : 3 * f < Fintype.card P) (F : Finset P) {s : VVState P V}
    (hr : ReachableFrom (vvLTS view f isCoinRound coin) (· = vvInit F) s) :
    VVInv view f isCoinRound coin s :=
  hr.invariant (fun _ h ↦ h ▸ vvInv_init view f isCoinRound coin F)
    (vvInv_trInv view f isCoinRound coin hthresh)

/-- **Safety of Virtual Voting Ordering: `FameConsistency`** (Listing 6, `main.tex:457-460`):
under `3 * f < Fintype.card P`, in every reachable state of `vvLTS`, any two correct processes
that have decided frame `r` agree on `famousWitnesses` for frame `r`. -/
theorem vv_fameConsistency {P V : Type*} [Fintype P] [DecidableEq P]
    {view : VVNodeView P V} {f : ℕ} {isCoinRound : ℕ → Bool} {coin : ℕ → Bool}
    (hthresh : 3 * f < Fintype.card P) (F : Finset P) {s : VVState P V}
    (hr : ReachableFrom (vvLTS view f isCoinRound coin) (· = vvInit F) s) :
    FameConsistency s := by
  have hinv := vv_reachable_inv hthresh F hr
  intro p q hp hq r hp_dec hq_dec
  obtain ⟨hp_all, hp_fam⟩ := hinv.decided_spec p hp r hp_dec
  obtain ⟨hq_all, hq_fam⟩ := hinv.decided_spec q hq r hq_dec
  ext x
  rw [hp_fam x, hq_fam x]
  constructor
  · rintro ⟨u, hu, huf, hxu, hxf, vp, hvp, hvdec⟩
    obtain ⟨vq, hvq, hsome⟩ := hq_all (view.source x)
    obtain ⟨bq, hbq⟩ := Option.isSome_iff_exists.1 hsome
    have hbeq : true = bq :=
      vv_decision_agreement hthresh hinv.ref_consistent hinv.prev_closed hinv.quorum_degree
        hp hq hvp hvq hvdec hbq
    subst hbeq
    obtain ⟨uq, huq, huqf, xq, hxq, hxqf, hxqs⟩ :=
      vv_true_implies_exists_ref hthresh hinv.prev_closed hinv.quorum_degree hq hvq hbq
    have hxeq : x = xq :=
      hinv.ref_consistent q p hq hp u hu uq huq x hxu xq hxq
        (hxf.trans hxqf.symm) hxqs.symm
    subst hxeq
    exact ⟨uq, huq, huqf, hxq, hxqf, vq, hvq, hbq⟩
  · rintro ⟨u, hu, huf, hxu, hxf, vq, hvq, hvdec⟩
    obtain ⟨vp, hvp, hsome⟩ := hp_all (view.source x)
    obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.1 hsome
    have hbeq : true = bp :=
      vv_decision_agreement hthresh hinv.ref_consistent hinv.prev_closed hinv.quorum_degree
        hq hp hvq hvp hvdec hbp
    subst hbeq
    obtain ⟨up, hup, hupf, xp, hxp, hxpf, hxps⟩ :=
      vv_true_implies_exists_ref hthresh hinv.prev_closed hinv.quorum_degree hp hvp hbp
    have hxeq : x = xp :=
      hinv.ref_consistent p q hp hq u hu up hup x hxu xp hxp
        (hxf.trans hxpf.symm) hxps.symm
    subst hxeq
    exact ⟨up, hup, hupf, hxp, hxpf, vp, hvp, hbp⟩

/-- Anchor map induced by a VV ordering state (`none` when `decidedFrames p r = false`,
`some (famousWitnesses p r)` when `decidedFrames p r = true`). -/
def vvAnchor {P V : Type*} (s : VVState P V) (p : P) (r : ℕ) : Option (Finset V) :=
  if s.decidedFrames p r then some (s.famousWitnesses p r) else none

/-- Characterization of `vvAnchor s p r = some S`. -/
theorem vvAnchor_eq_some_iff {P V : Type*} {s : VVState P V} {p : P} {r : ℕ} {S : Finset V} :
    vvAnchor s p r = some S ↔ s.decidedFrames p r = true ∧ s.famousWitnesses p r = S := by
  unfold vvAnchor
  cases h : s.decidedFrames p r <;> simp

/-- Readiness characterization for `vvAnchor`. -/
theorem isSome_vvAnchor_iff {P V : Type*} {s : VVState P V} {p : P} {r : ℕ} :
    (vvAnchor s p r).isSome = true ↔ s.decidedFrames p r = true := by
  unfold vvAnchor
  cases h : s.decidedFrames p r <;> simp

/-- **Separation of Concerns for Uniform VV Ordering** (`main.tex:412-415`):
`FameConsistency` directly implies **Property 2 (`AnchorAgreement`)** for `vvAnchor`. -/
theorem anchorAgreement_of_fameConsistency {P V : Type*} {s : VVState P V}
    (hFC : FameConsistency s) :
    AnchorAgreement s.faulty (vvAnchor s) := by
  refine AnchorAgreement.mk fun p q hp hq r S₁ S₂ hS₁ hS₂ ↦ ?_
  unfold vvAnchor at hS₁ hS₂
  cases hp_dec : s.decidedFrames p r with
  | false => simp [hp_dec] at hS₁
  | true =>
    cases hq_dec : s.decidedFrames q r with
    | false => simp [hq_dec] at hS₂
    | true =>
      simp only [hp_dec, ↓reduceIte, Option.some.injEq] at hS₁
      simp only [hq_dec, ↓reduceIte, Option.some.injEq] at hS₂
      rw [← hS₁, ← hS₂]
      exact hFC p q hp hq r hp_dec hq_dec

end Papers.arxiv_2407_02167
