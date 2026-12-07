module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Minh Hang Nguyen, Ami
   Paz, "A Simple Lower Bound for Set Agreement in Dynamic Networks", arXiv:2501.07036,
   https://arxiv.org/abs/2501.07036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# The `KNOW-ALL` Dynamic Network Model and `k`-Set Agreement

This module formalizes Section 1 and the large-input warm-up of Section 2 of Fraigniaud, Nguyen,
and Paz, *A Simple Lower Bound for Set Agreement in Dynamic Networks* (`arXiv:2501.07036`).

## Main definitions

* `Papers.arxiv_2501_07036.DynamicNetwork`: a sequence `(G_t)_{t ≥ 1}` of directed graphs on a
  fixed process set `V` (0-indexed so `S t` is the round-`(t + 1)` communication graph `G_{t+1}`).
* `Papers.arxiv_2501_07036.reachDigraph`: the `r`-round information-flow digraph `H_r`
  (`main.tex:142`).
* `Papers.arxiv_2501_07036.IsDigraphDominatingSet` and
  `Papers.arxiv_2501_07036.dominatingNumber`: out-dominating sets and dominating number `γ(H)`
  of a digraph (`main.tex:144`).
* `Papers.arxiv_2501_07036.SyncAlgorithm`, `SyncAlgorithm.runState`, `SyncAlgorithm.output`,
  and `fullInfoView`: synchronous message-passing protocols and full-information views in the
  `KNOW-ALL` model (`main.tex:115, 135`).
* `Papers.arxiv_2501_07036.SyncAlgorithm.SolvesSetAgreementOn` and
  `SyncAlgorithm.SolvesSetAgreement`: the `k`-set agreement task (Definition 1,
  `main.tex:117-123`).
* `Papers.arxiv_2501_07036.floodingAlgorithm`: the flooding protocol solving `k`-set agreement
  in `r` rounds whenever `γ(H_r) ≤ k` (`main.tex:144-146`).

## Main results

* `Papers.arxiv_2501_07036.reachDigraph_adj_iff_exists_seq`: equivalence between recursive
  definition and the `(r + 1)`-node path characterization (`main.tex:142`).
* `Papers.arxiv_2501_07036.SyncAlgorithm.runState_eq_of_eq_on_inReachable` and
  `SyncAlgorithm.output_eq_of_fullInfoView_eq`: causal-cone indistinguishability for synchronous
  message-passing protocols.
* `Papers.arxiv_2501_07036.exists_solvesSetAgreement_of_dominatingNumber_le`: upper bound via
  flooding (`main.tex:144-146`).
* `Papers.arxiv_2501_07036.consensus_dominatingNumber_le`: direct 1-dimensional consensus lower
  bound (`main.tex:155-158`).
* `Papers.arxiv_2501_07036.dominatingNumber_le_of_solvesSetAgreementOn_of_card_le`: warm-up
  lower bound when the input alphabet has cardinality at least `n` (`main.tex:226-227`).
-/

public section

namespace Papers.arxiv_2501_07036

universe u v w s m

/-- A dynamic network on vertex set `V`: a sequence of directed communication graphs
`S 0, S 1, ...`, where `S t` is the graph used in synchronous round `t + 1`. -/
abbrev DynamicNetwork (V : Type u) := ℕ → Digraph V

/-- The `r`-round information-flow digraph `H_r` of a dynamic network `S` (`main.tex:142`).
There is an arc `(u, v)` in `H_r` iff information originating at `u` can reach `v` within `r`
rounds by staying at a node or traversing an arc of `S t` at round `t + 1`. -/
def reachDigraph {V : Type u} (S : DynamicNetwork V) : ℕ → Digraph V
  | 0 => ⟨fun u v ↦ u = v⟩
  | r + 1 => ⟨fun u v ↦ ∃ w, (reachDigraph S r).Adj u w ∧ (w = v ∨ (S r).Adj w v)⟩

/-- At round `0`, `H_0` has an arc from `u` to `v` iff `u = v`. -/
@[simp]
theorem reachDigraph_zero_adj {V : Type u} (S : DynamicNetwork V) (u v : V) :
    (reachDigraph S 0).Adj u v ↔ u = v :=
  Iff.rfl

/-- Unfolding one round of `reachDigraph`. -/
theorem reachDigraph_succ_adj {V : Type u} (S : DynamicNetwork V) (r : ℕ) (u v : V) :
    (reachDigraph S (r + 1)).Adj u v ↔
      ∃ w, (reachDigraph S r).Adj u w ∧ (w = v ∨ (S r).Adj w v) :=
  Iff.rfl

/-- Sequence characterization of `H_r` (`main.tex:142`): `(u, v)` is an arc of `H_r` iff there is
a sequence `w₀, ..., w_r` from `u` to `v` stepping along equalities or arcs of `S t`. -/
theorem reachDigraph_adj_iff_exists_seq {V : Type u} (S : DynamicNetwork V) (r : ℕ) (u v : V) :
    (reachDigraph S r).Adj u v ↔
      ∃ seq : Fin (r + 1) → V, seq 0 = u ∧ seq (Fin.last r) = v ∧
        ∀ t : Fin r, seq t.castSucc = seq t.succ ∨ (S t.val).Adj (seq t.castSucc) (seq t.succ) := by
  induction r generalizing v with
  | zero =>
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ u, rfl, rfl, fun t ↦ Fin.elim0 t⟩
    · rintro ⟨seq, h0, hlast, -⟩
      exact h0.symm.trans hlast
  | succ r ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      obtain ⟨seq, h0, hlast, hstep⟩ := (ih w).mp huw
      refine ⟨Fin.snoc seq v, ?_, ?_, ?_⟩
      · simp [Fin.snoc, h0]
      · simp
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp [Fin.snoc, hlast, hwv]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          simpa using hstep i
    · rintro ⟨seq, h0, hlast, hstep⟩
      refine ⟨seq (Fin.last r).castSucc, (ih _).mpr ⟨Fin.init seq, ?_, rfl, ?_⟩, ?_⟩
      · simpa [Fin.init] using h0
      · intro t
        simpa [Fin.init] using hstep t.castSucc
      · simpa [hlast] using hstep (Fin.last r)

/-- Every node reaches itself in `H_r`. -/
theorem reachDigraph_adj_refl {V : Type u} (S : DynamicNetwork V) (r : ℕ) (v : V) :
    (reachDigraph S r).Adj v v := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨v, ih, Or.inl rfl⟩

/-- `H_r` is a subgraph of `H_{r + 1}`. -/
theorem reachDigraph_le_succ {V : Type u} (S : DynamicNetwork V) (r : ℕ) :
    reachDigraph S r ≤ reachDigraph S (r + 1) :=
  fun _ v huv ↦ ⟨v, huv, Or.inl rfl⟩

/-- The information-flow digraph `H_r` grows monotonically with `r`. -/
theorem reachDigraph_mono {V : Type u} (S : DynamicNetwork V) : Monotone (reachDigraph S) :=
  monotone_nat_of_le_succ (reachDigraph_le_succ S)

/-- Transporting a dynamic network along an equivalence preserves `reachDigraph`. -/
theorem reachDigraph_map_adj {V : Type u} {W : Type v} (e : V ≃ W)
    (S : DynamicNetwork V) (r : ℕ) (x y : W) :
    (reachDigraph (fun t ↦ ⟨fun a b ↦ (S t).Adj (e.symm a) (e.symm b)⟩) r).Adj x y ↔
      (reachDigraph S r).Adj (e.symm x) (e.symm y) := by
  induction r generalizing y with
  | zero =>
    simp [reachDigraph_zero_adj]
  | succ r ih =>
    constructor
    · rintro ⟨w, hxw, hwy⟩
      refine ⟨e.symm w, (ih w).mp hxw, ?_⟩
      rcases hwy with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj
    · rintro ⟨w, hxw, hwy⟩
      refine ⟨e w, (ih (e w)).mpr (by simpa using hxw), ?_⟩
      rcases hwy with heq | hadj
      · exact Or.inl (e.symm.injective (by simpa using heq))
      · exact Or.inr (by simpa using hadj)

/-- An out-dominating set in a digraph `H` (`main.tex:144`): every node `v` is either in `D` or
has an in-neighbor in `D`. -/
def IsDigraphDominatingSet {V : Type u} (H : Digraph V) (D : Set V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ u ∈ D, H.Adj u v

/-- Characterization of digraph out-dominating sets. -/
theorem isDigraphDominatingSet_iff {V : Type u} {H : Digraph V} {D : Set V} :
    IsDigraphDominatingSet H D ↔ ∀ v : V, v ∈ D ∨ ∃ u ∈ D, H.Adj u v :=
  Iff.rfl

/-- For the reflexive digraph `H_r`, `D` dominates `H_r` iff every node is reachable from `D`. -/
theorem isDigraphDominatingSet_reachDigraph_iff {V : Type u} {S : DynamicNetwork V} {r : ℕ}
    {D : Set V} :
    IsDigraphDominatingSet (reachDigraph S r) D ↔ ∀ v : V, ∃ u ∈ D, (reachDigraph S r).Adj u v := by
  constructor
  · intro hD v
    rcases hD v with hv | hu
    · exact ⟨v, hv, reachDigraph_adj_refl S r v⟩
    · exact hu
  · intro h v
    exact Or.inr (h v)

/-- The set of all vertices is always a dominating set. -/
theorem isDigraphDominatingSet_univ {V : Type u} (H : Digraph V) :
    IsDigraphDominatingSet H Set.univ :=
  fun v ↦ Or.inl (Set.mem_univ v)

/-- A superset of a dominating set is a dominating set. -/
theorem IsDigraphDominatingSet.mono {V : Type u} {H : Digraph V} {D E : Set V}
    (hD : IsDigraphDominatingSet H D) (hDE : D ⊆ E) :
    IsDigraphDominatingSet H E := by
  intro v
  rcases hD v with hv | ⟨u, hu, huv⟩
  · exact Or.inl (hDE hv)
  · exact Or.inr ⟨u, hDE hu, huv⟩

/-- A dominating set remains dominating in any super-digraph. -/
theorem IsDigraphDominatingSet.of_le {V : Type u} {H₁ H₂ : Digraph V} {D : Set V}
    (hD : IsDigraphDominatingSet H₁ D) (hle : H₁ ≤ H₂) :
    IsDigraphDominatingSet H₂ D := by
  intro v
  rcases hD v with hv | ⟨u, hu, huv⟩
  · exact Or.inl hv
  · exact Or.inr ⟨u, hu, hle huv⟩

/-- The dominating number `γ(H)` of a finite digraph `H` (`main.tex:144`): the minimum cardinality
of an out-dominating set in `H`. -/
noncomputable def dominatingNumber {V : Type u} [Fintype V] (H : Digraph V) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card V, Finset.univ, Finset.card_univ, by
    simpa using isDigraphDominatingSet_univ H⟩ :
    ∃ m : ℕ, ∃ D : Finset V, D.card = m ∧ IsDigraphDominatingSet H (D : Set V))

/-- There exists a dominating set of cardinality `dominatingNumber H`. -/
theorem exists_isDigraphDominatingSet_card_eq {V : Type u} [Fintype V] (H : Digraph V) :
    ∃ D : Finset V, D.card = dominatingNumber H ∧ IsDigraphDominatingSet H (D : Set V) := by
  classical
  exact Nat.find_spec (⟨Fintype.card V, Finset.univ, Finset.card_univ, by
    simpa using isDigraphDominatingSet_univ H⟩ :
    ∃ m : ℕ, ∃ D : Finset V, D.card = m ∧ IsDigraphDominatingSet H (D : Set V))

/-- The dominating number is at most the size of any dominating set. -/
theorem dominatingNumber_le_card {V : Type u} [Fintype V] {H : Digraph V} {D : Finset V}
    (hD : IsDigraphDominatingSet H (D : Set V)) :
    dominatingNumber H ≤ D.card := by
  classical
  exact Nat.find_min' _ ⟨D, rfl, hD⟩

/-- `γ(H) ≤ k` iff `H` has a dominating set of size at most `k`. -/
theorem dominatingNumber_le_iff {V : Type u} [Fintype V] {H : Digraph V} {k : ℕ} :
    dominatingNumber H ≤ k ↔ ∃ D : Finset V, D.card ≤ k ∧ IsDigraphDominatingSet H (D : Set V) := by
  constructor
  · intro h
    obtain ⟨D, hcard, hD⟩ := exists_isDigraphDominatingSet_card_eq H
    exact ⟨D, hcard ▸ h, hD⟩
  · rintro ⟨D, hcard, hD⟩
    exact (dominatingNumber_le_card hD).trans hcard

/-- The dominating number is at most `Fintype.card V`. -/
theorem dominatingNumber_le_fintype_card {V : Type u} [Fintype V] (H : Digraph V) :
    dominatingNumber H ≤ Fintype.card V := by
  simpa using dominatingNumber_le_card (D := (Finset.univ : Finset V)) (by
    simpa using isDigraphDominatingSet_univ H)

/-- No set of cardinality strictly smaller than `γ(H)` dominates `H`. -/
theorem not_isDigraphDominatingSet_of_card_lt {V : Type u} [Fintype V] {H : Digraph V}
    {D : Finset V} (h : D.card < dominatingNumber H) :
    ¬ IsDigraphDominatingSet H (D : Set V) :=
  fun hD ↦ (Nat.not_le_of_gt h) (dominatingNumber_le_card hD)

/-- If `|D| < γ(H_r)`, then some vertex `v` is not reachable in `H_r` from any vertex in `D`. -/
theorem exists_not_reachDigraph_of_card_lt {V : Type u} [Fintype V] {S : DynamicNetwork V} {r : ℕ}
    {D : Finset V} (h : D.card < dominatingNumber (reachDigraph S r)) :
    ∃ v : V, ∀ u ∈ D, ¬ (reachDigraph S r).Adj u v := by
  have hnot := not_isDigraphDominatingSet_of_card_lt h
  rw [isDigraphDominatingSet_reachDigraph_iff] at hnot
  push Not at hnot
  exact hnot

/-- Adding edges cannot increase the dominating number. -/
theorem dominatingNumber_antitone {V : Type u} [Fintype V] :
    Antitone (dominatingNumber (V := V)) := by
  intro H₁ H₂ hle
  obtain ⟨D, hcard, hD⟩ := exists_isDigraphDominatingSet_card_eq H₁
  exact hcard ▸ dominatingNumber_le_card (hD.of_le hle)

/-- `γ(H_r)` is antitone in the number of rounds `r`. -/
theorem dominatingNumber_reachDigraph_antitone {V : Type u} [Fintype V] (S : DynamicNetwork V) :
    Antitone (fun r ↦ dominatingNumber (reachDigraph S r)) :=
  fun _ _ h ↦ dominatingNumber_antitone (reachDigraph_mono S h)

/-- At round `0`, every vertex must dominate itself, so `γ(H_0) = |V|`. -/
theorem dominatingNumber_reachDigraph_zero {V : Type u} [Fintype V] (S : DynamicNetwork V) :
    dominatingNumber (reachDigraph S 0) = Fintype.card V := by
  apply le_antisymm (dominatingNumber_le_fintype_card _)
  obtain ⟨D, hcard, hD⟩ := exists_isDigraphDominatingSet_card_eq (reachDigraph S 0)
  have hsub : (Finset.univ : Finset V) ⊆ D := by
    intro v _
    rcases hD v with hv | ⟨u, hu, huv⟩
    · exact hv
    · simp only [reachDigraph_zero_adj] at huv
      exact huv ▸ hu
  have := Finset.card_le_card hsub
  simpa [hcard] using this

/-- Graph isomorphism preserves `dominatingNumber`. -/
theorem dominatingNumber_comap_equiv {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (e : V ≃ W) (H : Digraph V) :
    dominatingNumber (⟨fun x y ↦ H.Adj (e.symm x) (e.symm y)⟩ : Digraph W) =
      dominatingNumber H := by
  classical
  let H' : Digraph W := ⟨fun x y ↦ H.Adj (e.symm x) (e.symm y)⟩
  apply le_antisymm
  · obtain ⟨D, hcard, hD⟩ := exists_isDigraphDominatingSet_card_eq H
    have hD' : IsDigraphDominatingSet H' (D.map e.toEmbedding : Set W) := by
      intro w
      rcases hD (e.symm w) with hv | ⟨u, hu, huv⟩
      · exact Or.inl (by simp [hv])
      · refine Or.inr ⟨e u, by simp [hu], ?_⟩
        simpa [H'] using huv
    calc dominatingNumber H' ≤ (D.map e.toEmbedding).card := dominatingNumber_le_card hD'
      _ = D.card := Finset.card_map _
      _ = dominatingNumber H := hcard
  · obtain ⟨D, hcard, hD⟩ := exists_isDigraphDominatingSet_card_eq H'
    have hD' : IsDigraphDominatingSet H (D.map e.symm.toEmbedding : Set V) := by
      intro v
      rcases hD (e v) with hv | ⟨u, hu, huv⟩
      · exact Or.inl (by simp [hv])
      · refine Or.inr ⟨e.symm u, by simp [hu], ?_⟩
        simpa [H'] using huv
    calc dominatingNumber H ≤ (D.map e.symm.toEmbedding).card := dominatingNumber_le_card hD'
      _ = D.card := Finset.card_map _
      _ = dominatingNumber H' := hcard

/-- A deterministic synchronous message-passing algorithm in the `KNOW-ALL` model
(`main.tex:115, 135`). Processes hold arbitrary local states `State` and exchange arbitrary
messages `Msg` along arcs of the dynamic communication graph. -/
structure SyncAlgorithm (V : Type u) (Input : Type v) (Output : Type w)
    (State : Type s) (Msg : Type m) where
  /-- Initial local state of process `v` from its private input. -/
  init : V → Input → State
  /-- Message sent by process `u` to out-neighbor `v` in round `t + 1` from `u`'s state. -/
  send : ℕ → V → V → State → Msg
  /-- Local state transition of process `v` in round `t + 1` from its previous state and
  the messages received from its in-neighbors. -/
  update : ℕ → V → State → (V → Option Msg) → State
  /-- Output value decided by process `v` from its final local state. -/
  decide : V → State → Output

namespace SyncAlgorithm

/-- Local state of every process after `r` synchronous rounds in dynamic network `S` on input
configuration `I`. -/
noncomputable def runState {V : Type u} {Input : Type v} {Output : Type w}
    {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Input Output State Msg) (S : DynamicNetwork V) (I : V → Input) :
    ℕ → V → State
  | 0, v => alg.init v (I v)
  | r + 1, v =>
    let prev := alg.runState S I r
    alg.update r v (prev v) (fun u ↦ by
      classical
      exact if (S r).Adj u v then some (alg.send r u v (prev u)) else none)

/-- Output decided by process `v` after `r` synchronous rounds of `alg` on `S` and `I`. -/
noncomputable def output {V : Type u} {Input : Type v} {Output : Type w}
    {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Input Output State Msg) (S : DynamicNetwork V) (I : V → Input)
    (r : ℕ) (v : V) : Output :=
  alg.decide v (alg.runState S I r v)

/-- Causal-cone indistinguishability: if two input configurations agree on all processes that can
reach `v` in `H_r`, then every synchronous algorithm puts `v` in the exact same local state after
`r` rounds. -/
theorem runState_eq_of_eq_on_inReachable {V : Type u} {Input : Type v} {Output : Type w}
    {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Input Output State Msg) (S : DynamicNetwork V)
    {I₁ I₂ : V → Input} {r : ℕ} {v : V}
    (heq : ∀ u : V, (reachDigraph S r).Adj u v → I₁ u = I₂ u) :
    alg.runState S I₁ r v = alg.runState S I₂ r v := by
  induction r generalizing v with
  | zero =>
    simp only [runState]
    rw [heq v rfl]
  | succ r ih =>
    simp only [runState]
    have hv : alg.runState S I₁ r v = alg.runState S I₂ r v :=
      ih (fun u huv ↦ heq u ⟨v, huv, Or.inl rfl⟩)
    rw [hv]
    congr 1
    funext u
    classical
    split_ifs with hadj
    · have hu : alg.runState S I₁ r u = alg.runState S I₂ r u :=
        ih (fun w hwu ↦ heq w ⟨u, hwu, Or.inr hadj⟩)
      rw [hu]
    · rfl

/-- If two input configurations agree on all processes reaching `v` in `H_r`, then `v` decides
the same output after `r` rounds. -/
theorem output_eq_of_eq_on_inReachable {V : Type u} {Input : Type v} {Output : Type w}
    {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Input Output State Msg) (S : DynamicNetwork V)
    {I₁ I₂ : V → Input} {r : ℕ} {v : V}
    (heq : ∀ u : V, (reachDigraph S r).Adj u v → I₁ u = I₂ u) :
    alg.output S I₁ r v = alg.output S I₂ r v := by
  unfold output
  rw [alg.runState_eq_of_eq_on_inReachable S heq]

/-- Transport a synchronous algorithm across a bijection of process identifiers. -/
def comapEquiv {V : Type u} {W : Type v} {Input : Type w} {Output : Type s}
    {State : Type m} {Msg : Type*}
    (e : V ≃ W) (alg : SyncAlgorithm W Input Output State Msg) :
    SyncAlgorithm V Input Output State Msg where
  init v x := alg.init (e v) x
  send t u v st := alg.send t (e u) (e v) st
  update t v st recv := alg.update t (e v) st (fun w ↦ recv (e.symm w))
  decide v st := alg.decide (e v) st

/-- Running `comapEquiv e alg` on the pulled-back network agrees with running `alg`. -/
theorem runState_comapEquiv {V : Type u} {W : Type v} {Input : Type w} {Output : Type s}
    {State : Type m} {Msg : Type*}
    (e : V ≃ W) (alg : SyncAlgorithm W Input Output State Msg)
    (S : DynamicNetwork W) (I : V → Input) (r : ℕ) (v : V) :
    (alg.comapEquiv e).runState (fun t ↦ ⟨fun a b ↦ (S t).Adj (e a) (e b)⟩) I r v =
      alg.runState S (I ∘ e.symm) r (e v) := by
  induction r generalizing v with
  | zero =>
    simp [runState, comapEquiv]
  | succ r ih =>
    simp only [runState]
    rw [ih v]
    change alg.update r (e v) (alg.runState S (I ∘ e.symm) r (e v)) _ = _
    congr 1
    funext w
    dsimp only
    classical
    rw [ih (e.symm w)]
    simp only [comapEquiv, Equiv.apply_symm_apply]

/-- Output of `comapEquiv e alg` on the pulled-back network agrees with `alg`. -/
theorem output_comapEquiv {V : Type u} {W : Type v} {Input : Type w} {Output : Type s}
    {State : Type m} {Msg : Type*}
    (e : V ≃ W) (alg : SyncAlgorithm W Input Output State Msg)
    (S : DynamicNetwork W) (I : V → Input) (r : ℕ) (v : V) :
    (alg.comapEquiv e).output (fun t ↦ ⟨fun a b ↦ (S t).Adj (e a) (e b)⟩) I r v =
      alg.output S (I ∘ e.symm) r (e v) := by
  simp only [output, runState_comapEquiv]
  rfl

/-- General `k`-set agreement over an arbitrary value alphabet `Val` (`main.tex:117-123`,
`main.tex:226`):
* Validity: every process outputs the input of some process;
* Agreement: at most `k` distinct values are output in total. -/
def SolvesSetAgreementOn {V : Type u} {Val : Type v} {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Val Val State Msg) (S : DynamicNetwork V) (r k : ℕ) : Prop :=
  ∀ I : V → Val,
    (∀ v : V, ∃ u : V, alg.output S I r v = I u) ∧
      (Set.range (alg.output S I r)).ncard ≤ k

/-- The `k`-set agreement task (Definition 1, `main.tex:117-123`) with input/output set
`{0, ..., k}` represented by `Fin (k + 1)`. -/
def SolvesSetAgreement {V : Type u} {State : Type s} {Msg : Type m} {k : ℕ}
    (alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (S : DynamicNetwork V) (r : ℕ) : Prop :=
  alg.SolvesSetAgreementOn S r k

/-- Equivalent formulation of `SolvesSetAgreement` using `Finset.card` on `Finset.univ.image`. -/
theorem solvesSetAgreement_iff_finset {V : Type u} [Fintype V] {State : Type s} {Msg : Type m}
    {k : ℕ} (alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1)) State Msg)
    (S : DynamicNetwork V) (r : ℕ) :
    alg.SolvesSetAgreement S r ↔
      ∀ I : V → Fin (k + 1),
        (∀ v : V, ∃ u : V, alg.output S I r v = I u) ∧
          (Finset.univ.image (alg.output S I r)).card ≤ k := by
  classical
  refine forall_congr' fun I ↦ and_congr_right fun _ ↦ ?_
  have hrange : Set.range (alg.output S I r) = ↑(Finset.univ.image (alg.output S I r)) := by
    ext y
    simp
  rw [hrange, Set.ncard_coe_finset]

/-- Transporting `SolvesSetAgreement` along an equivalence of process sets. -/
theorem SolvesSetAgreement.comapEquiv {V : Type u} {W : Type v} {State : Type s} {Msg : Type m}
    {k : ℕ} {alg : SyncAlgorithm W (Fin (k + 1)) (Fin (k + 1)) State Msg}
    {S : DynamicNetwork W} {r : ℕ} (e : V ≃ W)
    (hsol : alg.SolvesSetAgreement S r) :
    (alg.comapEquiv e).SolvesSetAgreement
      (fun t ↦ ⟨fun a b ↦ (S t).Adj (e a) (e b)⟩) r := by
  intro I
  obtain ⟨hval, hagr⟩ := hsol (I ∘ e.symm)
  refine ⟨fun v ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hval (e v)
    exact ⟨e.symm w, by simpa [output_comapEquiv] using hw⟩
  · have hrange :
        Set.range ((alg.comapEquiv e).output (fun t ↦ ⟨fun a b ↦ (S t).Adj (e a) (e b)⟩) I r) =
          Set.range (alg.output S (I ∘ e.symm) r) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨e v, (output_comapEquiv e alg S I r v).symm⟩
      · rintro ⟨w, rfl⟩
        exact ⟨e.symm w, by simpa using output_comapEquiv e alg S I r (e.symm w)⟩
    rw [hrange]
    exact hagr

end SyncAlgorithm

/-- The full-information view of process `v` after `r` rounds in `S` on input `I`: the partial
map recording `(u, I u)` for every process `u` reaching `v` in `H_r`. -/
noncomputable def fullInfoView {V : Type u} {Input : Type v} (S : DynamicNetwork V)
    (I : V → Input) (r : ℕ) (v : V) : V → Option Input :=
  fun u ↦ by
    classical
    exact if (reachDigraph S r).Adj u v then some (I u) else none

/-- The full-information view at `v` holds `some (I u)` when `u` reaches `v` in `H_r`. -/
theorem fullInfoView_of_adj {V : Type u} {Input : Type v} {S : DynamicNetwork V}
    {I : V → Input} {r : ℕ} {u v : V} (h : (reachDigraph S r).Adj u v) :
    fullInfoView S I r v u = some (I u) := by
  classical
  simp [fullInfoView, h]

/-- The full-information view at `v` holds `none` when `u` does not reach `v` in `H_r`. -/
theorem fullInfoView_of_not_adj {V : Type u} {Input : Type v} {S : DynamicNetwork V}
    {I : V → Input} {r : ℕ} {u v : V} (h : ¬ (reachDigraph S r).Adj u v) :
    fullInfoView S I r v u = none := by
  classical
  simp [fullInfoView, h]

/-- `fullInfoView S I r v u` is `some` iff `(u, v)` is an arc of `H_r`. -/
theorem isSome_fullInfoView_iff {V : Type u} {Input : Type v} {S : DynamicNetwork V}
    {I : V → Input} {r : ℕ} {u v : V} :
    (fullInfoView S I r v u).isSome = true ↔ (reachDigraph S r).Adj u v := by
  by_cases h : (reachDigraph S r).Adj u v
  · simp [fullInfoView_of_adj h, h]
  · simp [fullInfoView_of_not_adj h, h]

/-- Two configurations yield the same `r`-round full-information view at `v` iff they agree on
all nodes reaching `v` in `H_r`. -/
theorem fullInfoView_eq_iff {V : Type u} {Input : Type v} (S : DynamicNetwork V)
    {I₁ I₂ : V → Input} {r : ℕ} {v : V} :
    fullInfoView S I₁ r v = fullInfoView S I₂ r v ↔
      ∀ u : V, (reachDigraph S r).Adj u v → I₁ u = I₂ u := by
  classical
  constructor
  · intro h u huv
    have hu := congrFun h u
    simp only [fullInfoView, huv, ↓reduceIte, Option.some.injEq] at hu
    exact hu
  · intro h
    funext u
    simp only [fullInfoView]
    split_ifs with huv
    · exact congrArg some (h u huv)
    · rfl

/-- If process `v` has the same `r`-round full-information view in `I₁` and `I₂`, then every
synchronous algorithm produces the same output at `v` after `r` rounds. -/
theorem SyncAlgorithm.output_eq_of_fullInfoView_eq {V : Type u} {Input : Type v} {Output : Type w}
    {State : Type s} {Msg : Type m}
    (alg : SyncAlgorithm V Input Output State Msg) (S : DynamicNetwork V)
    {I₁ I₂ : V → Input} {r : ℕ} {v : V}
    (hview : fullInfoView S I₁ r v = fullInfoView S I₂ r v) :
    alg.output S I₁ r v = alg.output S I₂ r v :=
  alg.output_eq_of_eq_on_inReachable S ((fullInfoView_eq_iff S).mp hview)

/-- The canonical flooding algorithm (`main.tex:144-146`) parameterized by a candidate dominating
set `D`: every node repeatedly floods all `(u, x_u)` pairs it knows and finally outputs `x_u` for
an arbitrary `u ∈ D` from which it received a value (falling back to `default`). -/
noncomputable def floodingAlgorithm (V : Type u) (Val : Type v) [Inhabited Val]
    (D : Finset V) :
    SyncAlgorithm V Val Val (V → Option Val) (V → Option Val) where
  init v x := fun u ↦ by
    classical
    exact if u = v then some x else none
  send _ _ _ st := st
  update _ _ st recv := fun u ↦ by
    classical
    exact match st u with
    | some x => some x
    | none =>
      if h : ∃ w, ∃ m, recv w = some m ∧ (m u).isSome then
        let w := Classical.choose h
        let m := Classical.choose (Classical.choose_spec h)
        m u
      else
        none
  decide _ st := by
    classical
    exact if h : ∃ u ∈ D, (st u).isSome then
      (st (Classical.choose h)).get (Classical.choose_spec h).2
    else
      default

/-- After `r` rounds, the state of `floodingAlgorithm` at `v` equals `fullInfoView S I r v`. -/
theorem floodingAlgorithm_runState_eq_fullInfoView {V : Type u} {Val : Type v} [Inhabited Val]
    (D : Finset V) (S : DynamicNetwork V) (I : V → Val) (r : ℕ) (v : V) :
    (floodingAlgorithm V Val D).runState S I r v = fullInfoView S I r v := by
  induction r generalizing v with
  | zero =>
    funext u
    by_cases h : u = v
    · subst h
      rw [fullInfoView_of_adj (S := S) (r := 0) rfl]
      simp [SyncAlgorithm.runState, floodingAlgorithm]
    · rw [fullInfoView_of_not_adj (S := S) (r := 0) h]
      simp [SyncAlgorithm.runState, floodingAlgorithm, h]
  | succ r ih =>
    funext u
    simp only [SyncAlgorithm.runState]
    simp only [ih]
    simp only [floodingAlgorithm]
    by_cases huv_prev : (reachDigraph S r).Adj u v
    · have huv_next : (reachDigraph S (r + 1)).Adj u v := reachDigraph_le_succ S r huv_prev
      rw [fullInfoView_of_adj huv_prev, fullInfoView_of_adj huv_next]
    · rw [fullInfoView_of_not_adj huv_prev]
      dsimp only
      by_cases h : ∃ w, ∃ m : V → Option Val,
          (by classical exact if (S r).Adj w v then some (fullInfoView S I r w) else none) =
            some m ∧ (m u).isSome = true
      · simp only [h, ↓reduceDIte]
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        set w₀ := Classical.choose h
        set m₀ := Classical.choose (Classical.choose_spec h)
        have hS' : (S r).Adj w₀ v := by
          by_contra hnot
          have h1 := hspec.1
          rw [ite_eq_right hnot] at h1
          cases h1
        have hm_eq : m₀ = fullInfoView S I r w₀ := by
          have h1 := hspec.1
          rw [ite_eq_left hS'] at h1
          exact (Option.some.inj h1).symm
        have hreach : (reachDigraph S r).Adj u w₀ := by
          rw [← isSome_fullInfoView_iff (I := I), ← hm_eq]
          exact hspec.2
        have huv_next : (reachDigraph S (r + 1)).Adj u v := ⟨w₀, hreach, Or.inr hS'⟩
        rw [hm_eq, fullInfoView_of_adj hreach, fullInfoView_of_adj huv_next]
      · simp only [h, ↓reduceDIte]
        have huv_next : ¬ (reachDigraph S (r + 1)).Adj u v := by
          rintro ⟨w, huw, hwv⟩
          have hSwv : (S r).Adj w v := by
            rcases hwv with rfl | hSwv
            · exact False.elim (huv_prev huw)
            · exact hSwv
          refine h ⟨w, fullInfoView S I r w, ?_, isSome_fullInfoView_iff.mpr huw⟩
          simp [hSwv]
        rw [fullInfoView_of_not_adj huv_next]

/-- The flooding algorithm solves `k`-set agreement in `r` rounds whenever `D` is a dominating
set of `H_r` of size at most `k` (`main.tex:144-146`). -/
theorem floodingAlgorithm_solvesSetAgreementOn {V : Type u} {Val : Type v} [Inhabited Val]
    {S : DynamicNetwork V} {r k : ℕ} {D : Finset V}
    (hD : IsDigraphDominatingSet (reachDigraph S r) (D : Set V)) (hcard : D.card ≤ k) :
    (floodingAlgorithm V Val D).SolvesSetAgreementOn S r k := by
  classical
  intro I
  have hout : ∀ v : V, ∃ u ∈ D, (floodingAlgorithm V Val D).output S I r v = I u := by
    intro v
    obtain ⟨u₀, hu₀, hreach⟩ := (isDigraphDominatingSet_reachDigraph_iff.mp hD) v
    have hex : ∃ u ∈ D, (fullInfoView S I r v u).isSome = true :=
      ⟨u₀, hu₀, isSome_fullInfoView_iff.mpr hreach⟩
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_⟩
    simp only [SyncAlgorithm.output]
    rw [floodingAlgorithm_runState_eq_fullInfoView]
    simp only [floodingAlgorithm, hex, ↓reduceDIte]
    have hreach' : (reachDigraph S r).Adj (Classical.choose hex) v :=
      isSome_fullInfoView_iff.mp (Classical.choose_spec hex).2
    simp [fullInfoView_of_adj hreach']
  refine ⟨fun v ↦ ?_, ?_⟩
  · obtain ⟨u, -, hu⟩ := hout v
    exact ⟨u, hu⟩
  · have hsub : Set.range ((floodingAlgorithm V Val D).output S I r) ⊆ (D.image I : Set Val) := by
      rintro y ⟨v, rfl⟩
      obtain ⟨u, hu, heq⟩ := hout v
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, heq.symm⟩)
    calc (Set.range ((floodingAlgorithm V Val D).output S I r)).ncard
        ≤ ((D.image I : Finset Val) : Set Val).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (D.image I).card := Set.ncard_coe_finset _
      _ ≤ D.card := Finset.card_image_le
      _ ≤ k := hcard

/-- Upper bound (`main.tex:144-146`): whenever `γ(H_r) ≤ k`, there exists an `r`-round
algorithm solving `k`-set agreement in `S`. -/
theorem exists_solvesSetAgreement_of_dominatingNumber_le {V : Type u} [Fintype V]
    {S : DynamicNetwork V} {r k : ℕ}
    (hdom : dominatingNumber (reachDigraph S r) ≤ k) :
    ∃ alg : SyncAlgorithm V (Fin (k + 1)) (Fin (k + 1))
        (V → Option (Fin (k + 1))) (V → Option (Fin (k + 1))),
      alg.SolvesSetAgreement S r := by
  obtain ⟨D, hcard, hD⟩ := dominatingNumber_le_iff.mp hdom
  exact ⟨floodingAlgorithm V (Fin (k + 1)) D, floodingAlgorithm_solvesSetAgreementOn hD hcard⟩

/-- Section 2 warm-up (`main.tex:226-227`): when the value alphabet `Val` has cardinality at least
`|V|` (in particular `Val = V`, or any `Val` with an injection `V ↪ Val` and `|Val| ≥ 2`), every
`r`-round algorithm solving `k`-set agreement on `Val` satisfies `γ(H_r) ≤ k`. -/
theorem dominatingNumber_le_of_solvesSetAgreementOn_of_embedding {V : Type u} [Fintype V]
    {Val : Type v} {State : Type s} {Msg : Type m}
    (ι : V ↪ Val) (hVal : Nontrivial Val)
    {S : DynamicNetwork V} {r k : ℕ}
    (alg : SyncAlgorithm V Val Val State Msg)
    (hsol : alg.SolvesSetAgreementOn S r k) :
    dominatingNumber (reachDigraph S r) ≤ k := by
  classical
  by_contra hlt
  push Not at hlt
  let I : V → Val := fun v ↦ ι v
  obtain ⟨hvalI, hagrI⟩ := hsol I
  let outFinset : Finset Val := Finset.univ.image (alg.output S I r)
  have hrange_eq : Set.range (alg.output S I r) = (outFinset : Set Val) := by
    ext y
    simp [outFinset]
  have hout_card : outFinset.card ≤ k := by
    simpa [hrange_eq, Set.ncard_coe_finset] using hagrI
  let D : Finset V := Finset.univ.filter fun u ↦ ι u ∈ outFinset
  have hD_card : D.card ≤ outFinset.card := by
    have hsub : D.image ι ⊆ outFinset := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hu).2
    calc D.card = (D.image ι).card := (Finset.card_image_of_injective D ι.injective).symm
      _ ≤ outFinset.card := Finset.card_le_card hsub
  obtain ⟨a, ha⟩ :=
    exists_not_reachDigraph_of_card_lt (lt_of_le_of_lt (hD_card.trans hout_card) hlt)
  obtain ⟨b, hb⟩ := hvalI a
  have hbD : b ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hb⟩
  have hnot_reach : ¬ (reachDigraph S r).Adj b a := ha b hbD
  obtain ⟨c, hc⟩ := exists_ne (ι b)
  let I' : V → Val := Function.update I b c
  have heq_cone : ∀ u : V, (reachDigraph S r).Adj u a → I u = I' u := by
    intro u hua
    have hub : u ≠ b := fun h ↦ hnot_reach (h ▸ hua)
    simp [I', Function.update_of_ne hub]
  have hsame : alg.output S I' r a = ι b := by
    rw [← alg.output_eq_of_eq_on_inReachable S heq_cone]
    exact hb
  obtain ⟨u, hu⟩ := (hsol I').1 a
  rw [hsame] at hu
  by_cases hub : u = b
  · subst hub
    simp only [I', Function.update_self] at hu
    exact hc hu.symm
  · simp only [I', Function.update_of_ne hub, I] at hu
    exact hub (ι.injective hu.symm)

/-- Section 1 consensus lower bound (`main.tex:155-158`): direct 1-dimensional indistinguishability
proof for `k = 1` (binary consensus). -/
theorem consensus_dominatingNumber_le {V : Type u} [Fintype V]
    {State : Type s} {Msg : Type m}
    {S : DynamicNetwork V} {r : ℕ}
    (alg : SyncAlgorithm V (Fin 2) (Fin 2) State Msg)
    (hsol : alg.SolvesSetAgreement S r) :
    dominatingNumber (reachDigraph S r) ≤ 1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Fintype.card V := by
    have hle := dominatingNumber_le_fintype_card (reachDigraph S r)
    omega
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let n := Fintype.card V
  let cfg : Fin (n + 1) → V → Fin 2 := fun i v ↦ if (e.symm v).val < i.val then 1 else 0
  have hagree : ∀ (i : Fin (n + 1)) (u v : V),
      alg.output S (cfg i) r u = alg.output S (cfg i) r v := by
    intro i u v
    have hcard := ((SyncAlgorithm.solvesSetAgreement_iff_finset alg S r).mp hsol (cfg i)).2
    have hsub : ({alg.output S (cfg i) r u, alg.output S (cfg i) r v} : Finset (Fin 2)) ⊆
        Finset.univ.image (alg.output S (cfg i) r) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    by_contra hne
    have h2 : ({alg.output S (cfg i) r u, alg.output S (cfg i) r v} : Finset (Fin 2)).card = 2 :=
      Finset.card_pair hne
    have := (Finset.card_le_card hsub).trans hcard
    omega
  have hstep : ∀ (i : Fin n),
      alg.output S (cfg i.castSucc) r (e ⟨0, hpos⟩) =
        alg.output S (cfg i.succ) r (e ⟨0, hpos⟩) := by
    intro i
    obtain ⟨w, hw⟩ := exists_not_reachDigraph_of_card_lt (D := {e i}) (by simpa using hlt)
    have hnot : ¬ (reachDigraph S r).Adj (e i) w := hw (e i) (Finset.mem_singleton_self _)
    have heq_cone : ∀ u : V, (reachDigraph S r).Adj u w → cfg i.castSucc u = cfg i.succ u := by
      intro u huw
      have hne : u ≠ e i := fun h ↦ hnot (h ▸ huw)
      have hval : (e.symm u).val ≠ i.val := fun h ↦
        hne (e.symm.injective (Fin.ext (by simpa using h)))
      simp only [cfg, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    calc alg.output S (cfg i.castSucc) r (e ⟨0, hpos⟩)
        = alg.output S (cfg i.castSucc) r w := hagree i.castSucc _ _
      _ = alg.output S (cfg i.succ) r w := alg.output_eq_of_eq_on_inReachable S heq_cone
      _ = alg.output S (cfg i.succ) r (e ⟨0, hpos⟩) := hagree i.succ _ _
  have hall : ∀ (i : Fin (n + 1)),
      alg.output S (cfg 0) r (e ⟨0, hpos⟩) = alg.output S (cfg i) r (e ⟨0, hpos⟩) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (hstep i)
  have h0 : alg.output S (cfg 0) r (e ⟨0, hpos⟩) = 0 := by
    obtain ⟨u, hu⟩ := (hsol (cfg 0)).1 (e ⟨0, hpos⟩)
    simpa [cfg] using hu
  have h1 : alg.output S (cfg (Fin.last n)) r (e ⟨0, hpos⟩) = 1 := by
    obtain ⟨u, hu⟩ := (hsol (cfg (Fin.last n))).1 (e ⟨0, hpos⟩)
    have hlt' : (e.symm u).val < n := (e.symm u).isLt
    simpa [cfg, hlt'] using hu
  have hcontra := (h0.symm.trans (hall (Fin.last n))).trans h1
  exact zero_ne_one hcontra

end Papers.arxiv_2501_07036
