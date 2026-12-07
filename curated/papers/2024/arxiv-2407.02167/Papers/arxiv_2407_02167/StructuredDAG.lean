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


/-!
# Structured DAG Construction Specifications (Reliable & Unreliable)

Formalization of the two round-based structured DAG construction building blocks from Sections 2.1,
3.1, and 3.2 of Bertrand, Ghorpade, Rubin, Scholz, and Subotić, *Reusable Formal Verification of
DAG-based Consensus Protocols* (`arXiv:2407.02167`):

1. **Reliable Structured DAG Construction** (`RelStruct`): weakened reliable broadcast (integrity
   only via `broadcastNetwork` and `broadcastRecord`, Listing 1) with layered round structure,
   satisfying `DagConsistency` (Listing 3), `ReferenceConsistency` (Listing 6), and Property 1
   (`ConsistentCausalHistory`).
2. **Unreliable Structured DAG Construction** (`UnrelStruct`): unreliable copy-based `Receive`
   (Listing 2) with Byzantine equivocation and Cordial Miners causal ratification, satisfying
   `RatificationConsistency` (Listing 3) and Property 1.

## Main definitions

* `Papers.arxiv_2407_02167.ValidRoundRefs`: layered round-reference validity (`≥ n - f` distinct
  creators from round `r - 1` for `r ≥ 2`).
* `Papers.arxiv_2407_02167.RelStructState`, `Papers.arxiv_2407_02167.relStructLTS`,
  `Papers.arxiv_2407_02167.DagConsistency`, `Papers.arxiv_2407_02167.ReferenceConsistency`.
* `Papers.arxiv_2407_02167.UnrelStructState`, `Papers.arxiv_2407_02167.unrelStructLTS`,
  `Papers.arxiv_2407_02167.Supports`, `Papers.arxiv_2407_02167.RatifiesIn`,
  `Papers.arxiv_2407_02167.IsRatified`, `Papers.arxiv_2407_02167.ratifiedVertex`,
  `Papers.arxiv_2407_02167.RatificationConsistency`.

## Main results

* `Papers.arxiv_2407_02167.relStruct_dagConsistency`: Listing 3 safety invariant.
* `Papers.arxiv_2407_02167.relStruct_referenceConsistency`: Listing 6 safety invariant.
* `Papers.arxiv_2407_02167.unrelStruct_ratificationConsistency`: Listing 3 safety invariant
  under `3 * f < Fintype.card P`.
-/


public section

namespace Papers.arxiv_2407_02167

open Cslib

/-! ### Layered Round Reference Validity -/

/-- Round-based structured DAG reference validity (`main.tex:178-181`):
a round-`1` vertex carries no references, while a vertex in round `r ≥ 2` references vertices in
round `r - 1` created by at least `n - f` distinct processes. -/
def ValidRoundRefs {P B : Type*} [Fintype P] [DecidableEq P]
    (f r : ℕ) (refs : List (Vertex P B)) : Prop :=
  1 ≤ r ∧
    (∀ u ∈ refs, u.round = r - 1) ∧
    (2 ≤ r → Fintype.card P - f ≤ (refs.map Vertex.creator).toFinset.card)

/-- Constructor for `ValidRoundRefs`. -/
theorem ValidRoundRefs.mk {P B : Type*} [Fintype P] [DecidableEq P]
    {f r : ℕ} {refs : List (Vertex P B)}
    (hr : 1 ≤ r) (hmem : ∀ u ∈ refs, u.round = r - 1)
    (hcard : 2 ≤ r → Fintype.card P - f ≤ (refs.map Vertex.creator).toFinset.card) :
    ValidRoundRefs f r refs := ⟨hr, hmem, hcard⟩

/-- Round positivity from `ValidRoundRefs`. -/
theorem ValidRoundRefs.one_le_round {P B : Type*} [Fintype P] [DecidableEq P]
    {f r : ℕ} {refs : List (Vertex P B)} (h : ValidRoundRefs f r refs) : 1 ≤ r := h.1

/-- Reference round equality from `ValidRoundRefs`. -/
theorem ValidRoundRefs.round_of_mem {P B : Type*} [Fintype P] [DecidableEq P]
    {f r : ℕ} {refs : List (Vertex P B)} (h : ValidRoundRefs f r refs)
    {u : Vertex P B} (hu : u ∈ refs) : u.round = r - 1 := h.2.1 u hu

/-- Distinct-creator quorum bound from `ValidRoundRefs` for `r ≥ 2`. -/
theorem ValidRoundRefs.card_creators {P B : Type*} [Fintype P] [DecidableEq P]
    {f r : ℕ} {refs : List (Vertex P B)} (h : ValidRoundRefs f r refs) (hr : 2 ≤ r) :
    Fintype.card P - f ≤ (refs.map Vertex.creator).toFinset.card := h.2.2 hr

/-! ### Building Block 1: Reliable Structured DAG Construction -/

/-- State of the reliable structured DAG construction specification (Listing 1 `dag`,
`broadcastNetwork`, `broadcastRecord`, plus Listing 3 single-vertex-per-position `Option`). -/
@[ext]
structure RelStructState (P B : Type*) where
  /-- Local structured DAG of each process `p`, indexed by `(round, creator)`. -/
  dag : P → ℕ → P → Option (Vertex P B)
  /-- Pending vertices to be delivered asynchronously to each process. -/
  broadcastNetwork : P → Set (Vertex P B)
  /-- Global set of all vertices ever accepted into the reliable broadcast network (`"History"`). -/
  history : Set (Vertex P B)
  /-- Log recording whether process `p` has already broadcast a vertex in round `r`. -/
  broadcastRecord : P → ℕ → Bool

/-- Initial state of the reliable structured DAG construction specification. -/
def relStructInit {P B : Type*} : RelStructState P B where
  dag := fun _ _ _ ↦ none
  broadcastNetwork := fun _ ↦ ∅
  history := ∅
  broadcastRecord := fun _ _ ↦ false

/-- Actions of the reliable structured DAG construction LTS (`main.tex:309-336`). -/
inductive RelStructAction (P B : Type*) : Type _
  /-- Correct process `p` broadcasts a new round-`r` vertex with block `b` and `refs`. -/
  | honestBroadcast (p : P) (r : ℕ) (b : B) (refs : List (Vertex P B))
  /-- Faulty process `p ∈ F` broadcasts an arbitrary vertex `v` (`FaultyBcast`, `main.tex:333`). -/
  | faultyBroadcast (p : P) (r : ℕ) (v : Vertex P B)
  /-- Process `p` asynchronously delivers vertex `v` from `broadcastNetwork p` into `dag p`. -/
  | deliver (p : P) (v : Vertex P B)
  /-- Faulty process `p ∈ F` arbitrarily modifies its own local DAG entry. -/
  | faultyLocalSet (p : P) (r : ℕ) (o : P) (v : Option (Vertex P B))

/-- Transition relation for reliable structured DAG construction (`main.tex:309-336`). -/
def relStructStep {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ)
    (s : RelStructState P B) (a : RelStructAction P B) (s' : RelStructState P B) : Prop :=
  match a with
  | .honestBroadcast p r b refs =>
      p ∉ F ∧ 1 ≤ r ∧ s.broadcastRecord p r = false ∧
      ValidRoundRefs f r refs ∧
      (∀ u ∈ refs, s.dag p u.round u.creator = some u) ∧
      let v : Vertex P B := Vertex.mk r p b refs
      s' = {
        dag := s.dag
        broadcastNetwork := fun q ↦ insert v (s.broadcastNetwork q)
        history := insert v s.history
        broadcastRecord := fun q r' ↦ if q = p ∧ r' = r then true else s.broadcastRecord q r'
      }
  | .faultyBroadcast p r v =>
      p ∈ F ∧ 1 ≤ r ∧ s.broadcastRecord p r = false ∧
      v.creator = p ∧ v.round = r ∧
      s' = {
        dag := s.dag
        broadcastNetwork := fun q ↦ insert v (s.broadcastNetwork q)
        history := insert v s.history
        broadcastRecord := fun q r' ↦ if q = p ∧ r' = r then true else s.broadcastRecord q r'
      }
  | .deliver p v =>
      v ∈ s.broadcastNetwork p ∧ 1 ≤ v.round ∧
      s.dag p v.round v.creator = none ∧
      (p ∉ F → ValidRoundRefs f v.round v.references ∧
        ∀ u ∈ v.references, s.dag p u.round u.creator = some u) ∧
      s' = {
        dag := fun q r o ↦
          if q = p ∧ r = v.round ∧ o = v.creator then some v else s.dag q r o
        broadcastNetwork := s.broadcastNetwork
        history := s.history
        broadcastRecord := s.broadcastRecord
      }
  | .faultyLocalSet p r o v =>
      p ∈ F ∧
      s' = {
        dag := fun q r' o' ↦ if q = p ∧ r' = r ∧ o' = o then v else s.dag q r' o'
        broadcastNetwork := s.broadcastNetwork
        history := s.history
        broadcastRecord := s.broadcastRecord
      }

/-- Labeled transition system (`Cslib.LTS`) for reliable structured DAG construction. -/
def relStructLTS {P B : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (f : ℕ) :
    LTS (RelStructState P B) (RelStructAction P B) where
  Tr := relStructStep F f

/-- Transition characterization for `relStructLTS`. -/
theorem relStructLTS_tr_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B} {a : RelStructAction P B} :
    (relStructLTS F f).Tr s a s' ↔ relStructStep F f s a s' := Iff.rfl

/-- Characterization of `relStructStep` on `RelStructAction.honestBroadcast`. -/
theorem relStructStep_honestBroadcast_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B}
    {p : P} {r : ℕ} {b : B} {refs : List (Vertex P B)} :
    relStructStep F f s (.honestBroadcast p r b refs) s' ↔
      p ∉ F ∧ 1 ≤ r ∧ s.broadcastRecord p r = false ∧
      ValidRoundRefs f r refs ∧
      (∀ u ∈ refs, s.dag p u.round u.creator = some u) ∧
      s' = {
        dag := s.dag
        broadcastNetwork := fun q ↦ insert (Vertex.mk r p b refs) (s.broadcastNetwork q)
        history := insert (Vertex.mk r p b refs) s.history
        broadcastRecord := fun q r' ↦ if q = p ∧ r' = r then true else s.broadcastRecord q r'
      } := Iff.rfl

/-- Characterization of `relStructStep` on `RelStructAction.faultyBroadcast`. -/
theorem relStructStep_faultyBroadcast_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B}
    {p : P} {r : ℕ} {v : Vertex P B} :
    relStructStep F f s (.faultyBroadcast p r v) s' ↔
      p ∈ F ∧ 1 ≤ r ∧ s.broadcastRecord p r = false ∧
      v.creator = p ∧ v.round = r ∧
      s' = {
        dag := s.dag
        broadcastNetwork := fun q ↦ insert v (s.broadcastNetwork q)
        history := insert v s.history
        broadcastRecord := fun q r' ↦ if q = p ∧ r' = r then true else s.broadcastRecord q r'
      } := Iff.rfl

/-- Characterization of `relStructStep` on `RelStructAction.deliver`. -/
theorem relStructStep_deliver_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B}
    {p : P} {v : Vertex P B} :
    relStructStep F f s (.deliver p v) s' ↔
      v ∈ s.broadcastNetwork p ∧ 1 ≤ v.round ∧
      s.dag p v.round v.creator = none ∧
      (p ∉ F → ValidRoundRefs f v.round v.references ∧
        ∀ u ∈ v.references, s.dag p u.round u.creator = some u) ∧
      s' = {
        dag := fun q r o ↦
          if q = p ∧ r = v.round ∧ o = v.creator then some v else s.dag q r o
        broadcastNetwork := s.broadcastNetwork
        history := s.history
        broadcastRecord := s.broadcastRecord
      } := Iff.rfl

/-- Characterization of `relStructStep` on `RelStructAction.faultyLocalSet`. -/
theorem relStructStep_faultyLocalSet_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B}
    {p : P} {r : ℕ} {o : P} {v : Option (Vertex P B)} :
    relStructStep F f s (.faultyLocalSet p r o v) s' ↔
      p ∈ F ∧
      s' = {
        dag := fun q r' o' ↦ if q = p ∧ r' = r ∧ o' = o then v else s.dag q r' o'
        broadcastNetwork := s.broadcastNetwork
        history := s.history
        broadcastRecord := s.broadcastRecord
      } := Iff.rfl

/-- Correct processes' local DAG entries are monotone along `relStructStep`. -/
theorem relStructStep_dag_mono {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : RelStructState P B} {a : RelStructAction P B}
    (htr : relStructStep F f s a s') {p : P} (hp : p ∉ F) {r : ℕ} {o : P} {v : Vertex P B}
    (hv : s.dag p r o = some v) : s'.dag p r o = some v := by
  cases a with
  | honestBroadcast _ _ _ _ => rcases htr with ⟨_, _, _, _, _, rfl⟩; exact hv
  | faultyBroadcast _ _ _ => rcases htr with ⟨_, _, _, _, _, rfl⟩; exact hv
  | deliver p' v' =>
    rcases htr with ⟨_, _, hnone, _, rfl⟩
    by_cases heq : p = p' ∧ r = v'.round ∧ o = v'.creator
    · rcases heq with ⟨rfl, rfl, rfl⟩
      rw [hnone] at hv; cases hv
    · simp only [heq, ↓reduceIte]; exact hv
  | faultyLocalSet p' _ _ _ =>
    rcases htr with ⟨hp'F, rfl⟩
    have hne : p ≠ p' := fun h ↦ hp (h ▸ hp'F)
    simp only [hne, false_and, ↓reduceIte]; exact hv

/-- **Listing 3 `DagConsistency`** (`main.tex:356-360`):
any two correct processes storing a vertex at position `(r, o)` (`r ≠ 0`) store the exact same
vertex. -/
def DagConsistency {P B : Type*} (F : Finset P)
    (dag : P → ℕ → P → Option (Vertex P B)) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ r o v₁ v₂, r ≠ 0 →
    dag p r o = some v₁ → dag q r o = some v₂ → v₁ = v₂

/-- Elimination lemma for `DagConsistency`. -/
theorem DagConsistency.eq_of_some {P B : Type*} {F : Finset P}
    {dag : P → ℕ → P → Option (Vertex P B)} (hDC : DagConsistency F dag)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {r : ℕ} {o : P} {v₁ v₂ : Vertex P B}
    (hr : r ≠ 0) (h1 : dag p r o = some v₁) (h2 : dag q r o = some v₂) : v₁ = v₂ :=
  hDC p q hp hq r o v₁ v₂ hr h1 h2

/-- **Listing 6 `ReferenceConsistency`** (`main.tex:435-441`):
for any two correct processes `p, q ∉ F` and vertices `s_v, l_v` in their local DAGs, any two
direct references `a ∈ s_v.references` and `e ∈ l_v.references` at the same `(round, creator)`
position are equal. -/
def ReferenceConsistency {P B : Type*} (F : Finset P)
    (dag : P → ℕ → P → Option (Vertex P B)) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ s_v l_v,
    dag q s_v.round s_v.creator = some s_v →
    dag p l_v.round l_v.creator = some l_v →
    ∀ a ∈ s_v.references, ∀ e ∈ l_v.references,
      a.round = e.round → a.creator = e.creator → a = e

/-- Elimination lemma for `ReferenceConsistency`. -/
theorem ReferenceConsistency.eq_of_refs {P B : Type*} {F : Finset P}
    {dag : P → ℕ → P → Option (Vertex P B)} (hRC : ReferenceConsistency F dag)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {s_v l_v a e : Vertex P B}
    (hs : dag q s_v.round s_v.creator = some s_v)
    (hl : dag p l_v.round l_v.creator = some l_v)
    (ha : a ∈ s_v.references) (he : e ∈ l_v.references)
    (hr : a.round = e.round) (hc : a.creator = e.creator) : a = e :=
  hRC p q hp hq s_v l_v hs hl a ha e he hr hc

/-- Inductive safety invariant for reliable structured DAG construction. -/
structure RelStructInv {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) (s : RelStructState P B) : Prop where
  /-- Every vertex in `history` has its `(creator, round)` logged in `broadcastRecord`. -/
  history_recorded : ∀ v ∈ s.history, s.broadcastRecord v.creator v.round = true
  /-- Every vertex in `history` has positive round (`r ≥ 1`). -/
  history_round_pos : ∀ v ∈ s.history, 1 ≤ v.round
  /-- Weakened reliable broadcast integrity: at most one vertex per `(round, creator)` in `history`.
  -/
  history_unique : ∀ v₁ ∈ s.history, ∀ v₂ ∈ s.history,
    v₁.round = v₂.round → v₁.creator = v₂.creator → v₁ = v₂
  /-- Every pending network vertex belongs to `history`. -/
  net_subset_history : ∀ p v, v ∈ s.broadcastNetwork p → v ∈ s.history
  /-- Every vertex in a correct process's local DAG belongs to `history`, sits at its own
  `(round, creator)` position, has valid round references, and is closed under references. -/
  honest_dag_valid : ∀ p, p ∉ F → ∀ r o v, s.dag p r o = some v →
    v ∈ s.history ∧ v.round = r ∧ v.creator = o ∧
      ValidRoundRefs f r v.references ∧
      ∀ u ∈ v.references, s.dag p u.round u.creator = some u

/-- The initial reliable structured DAG state satisfies `RelStructInv`. -/
theorem relStructInv_init {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) : RelStructInv F f (relStructInit (P := P) (B := B)) where
  history_recorded _ hv := False.elim hv
  history_round_pos _ hv := False.elim hv
  history_unique _ hv := False.elim hv
  net_subset_history _ _ hv := False.elim hv
  honest_dag_valid _ _ _ _ _ h := by simp [relStructInit] at h

/-- `RelStructInv` is a single-step transition invariant of `relStructLTS`. -/
theorem relStructInv_trInv {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) : (relStructLTS (B := B) F f).TrInv (RelStructInv F f) := by
  intro s a s' htr hinv
  cases a with
  | honestBroadcast p r b refs =>
    rcases htr with ⟨_, hr, hrec, _, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Set.mem_insert_iff.1 hv with rfl | hv_old
      · simp
      · by_cases hpr : v.creator = p ∧ v.round = r
        · exfalso
          have h1 := hinv.history_recorded v hv_old
          rw [hpr.1, hpr.2, hrec] at h1
          cases h1
        · simp only [hpr, ↓reduceIte]
          exact hinv.history_recorded v hv_old
    · intro v hv
      rcases Set.mem_insert_iff.1 hv with rfl | hv_old
      · exact hr
      · exact hinv.history_round_pos v hv_old
    · intro v₁ hv₁ v₂ hv₂ hreq hceq
      rcases Set.mem_insert_iff.1 hv₁ with rfl | hv₁_old <;>
        rcases Set.mem_insert_iff.1 hv₂ with rfl | hv₂_old
      · rfl
      · exfalso
        have h1 := hinv.history_recorded v₂ hv₂_old
        rw [← hceq, ← hreq] at h1
        simp [hrec] at h1
      · exfalso
        have h1 := hinv.history_recorded v₁ hv₁_old
        rw [hceq, hreq] at h1
        simp [hrec] at h1
      · exact hinv.history_unique v₁ hv₁_old v₂ hv₂_old hreq hceq
    · intro q v hv
      rcases Set.mem_insert_iff.1 hv with rfl | hv_old
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hinv.net_subset_history q v hv_old)
    · intro q hq r' o' v hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.honest_dag_valid q hq r' o' v hv
      exact ⟨Set.mem_insert_of_mem _ h1, h2, h3, h4, h5⟩
  | faultyBroadcast p r v =>
    rcases htr with ⟨_, hr, hrec, hvc, hvr, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases Set.mem_insert_iff.1 hw with rfl | hw_old
      · simp [hvc, hvr]
      · by_cases hpr : w.creator = p ∧ w.round = r
        · exfalso
          have h1 := hinv.history_recorded w hw_old
          rw [hpr.1, hpr.2, hrec] at h1
          cases h1
        · simp only [hpr, ↓reduceIte]
          exact hinv.history_recorded w hw_old
    · intro w hw
      rcases Set.mem_insert_iff.1 hw with rfl | hw_old
      · exact hvr ▸ hr
      · exact hinv.history_round_pos w hw_old
    · intro v₁ hv₁ v₂ hv₂ hreq hceq
      rcases Set.mem_insert_iff.1 hv₁ with rfl | hv₁_old <;>
        rcases Set.mem_insert_iff.1 hv₂ with rfl | hv₂_old
      · rfl
      · exfalso
        have h1 := hinv.history_recorded v₂ hv₂_old
        rw [← hceq, ← hreq, hvc, hvr, hrec] at h1
        cases h1
      · exfalso
        have h1 := hinv.history_recorded v₁ hv₁_old
        rw [hceq, hreq, hvc, hvr, hrec] at h1
        cases h1
      · exact hinv.history_unique v₁ hv₁_old v₂ hv₂_old hreq hceq
    · intro q w hw
      rcases Set.mem_insert_iff.1 hw with rfl | hw_old
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hinv.net_subset_history q w hw_old)
    · intro q hq r' o' w hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.honest_dag_valid q hq r' o' w hw
      exact ⟨Set.mem_insert_of_mem _ h1, h2, h3, h4, h5⟩
  | deliver p v =>
    rcases htr with ⟨hnet, _, hnone, hhon, rfl⟩
    refine ⟨hinv.history_recorded, hinv.history_round_pos, hinv.history_unique,
      hinv.net_subset_history, ?_⟩
    intro q hq r' o' w hw
    by_cases heq : q = p ∧ r' = v.round ∧ o' = v.creator
    · simp only [heq, and_self, ↓reduceIte, Option.some.injEq] at hw
      subst hw
      obtain ⟨hvalid, hrefs⟩ := hhon (heq.1 ▸ hq)
      refine ⟨hinv.net_subset_history p v hnet, heq.2.1.symm, heq.2.2.symm,
        heq.2.1 ▸ hvalid, ?_⟩
      intro u hu
      have hne : ¬ (q = p ∧ u.round = v.round ∧ u.creator = v.creator) := by
        intro hbad
        have hu_some := hrefs u hu
        rw [hbad.2.1, hbad.2.2, hnone] at hu_some
        cases hu_some
      simp only [hne, ↓reduceIte]
      exact heq.1.symm ▸ hrefs u hu
    · simp only [heq, ↓reduceIte] at hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.honest_dag_valid q hq r' o' w hw
      refine ⟨h1, h2, h3, h4, fun u hu ↦ ?_⟩
      have hu_some := h5 u hu
      by_cases hbad : q = p ∧ u.round = v.round ∧ u.creator = v.creator
      · exfalso
        rw [hbad.1, hbad.2.1, hbad.2.2, hnone] at hu_some
        cases hu_some
      · simp only [hbad, ↓reduceIte]
        exact hu_some
  | faultyLocalSet p r o v =>
    rcases htr with ⟨hpF, rfl⟩
    refine ⟨hinv.history_recorded, hinv.history_round_pos, hinv.history_unique,
      hinv.net_subset_history, ?_⟩
    intro q hq r' o' w hw
    have hqp : q ≠ p := fun h ↦ hq (h ▸ hpF)
    simp only [hqp, false_and, ↓reduceIte] at hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.honest_dag_valid q hq r' o' w hw
    refine ⟨h1, h2, h3, h4, fun u hu ↦ ?_⟩
    simp only [hqp, false_and, ↓reduceIte]
    exact h5 u hu

/-- Every reachable state of `relStructLTS` satisfies `RelStructInv`. -/
theorem relStruct_reachable_inv {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) {s : RelStructState P B}
    (hr : ReachableFrom (relStructLTS (B := B) F f) (· = relStructInit) s) :
    RelStructInv F f s :=
  hr.invariant (fun _ h ↦ h ▸ relStructInv_init F f) (relStructInv_trInv F f)

/-- **Safety of Reliable Structured DAG Construction: `DagConsistency`** (Listing 3,
`main.tex:356-360`). -/
theorem relStruct_dagConsistency {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) {s : RelStructState P B}
    (hr : ReachableFrom (relStructLTS (B := B) F f) (· = relStructInit) s) :
    DagConsistency F s.dag := by
  have hinv := relStruct_reachable_inv F f hr
  intro p q hp hq r o v₁ v₂ _ hv₁ hv₂
  obtain ⟨h1, hr1, hc1, _, _⟩ := hinv.honest_dag_valid p hp r o v₁ hv₁
  obtain ⟨h2, hr2, hc2, _, _⟩ := hinv.honest_dag_valid q hq r o v₂ hv₂
  exact hinv.history_unique v₁ h1 v₂ h2 (hr1.trans hr2.symm) (hc1.trans hc2.symm)

/-- **Derivation of `ReferenceConsistency` from `DagConsistency` and causal closure**
(Listing 6 comment, `main.tex:433`: "it is not hard to see that this follows from earlier defined
safety in Listing [3]"). -/
theorem referenceConsistency_of_dagConsistency_and_closed {P B : Type*}
    {F : Finset P} {dag : P → ℕ → P → Option (Vertex P B)}
    (hDC : DagConsistency F dag)
    (hclosed : ∀ p, p ∉ F → ∀ r o v, dag p r o = some v →
      ∀ u ∈ v.references, dag p u.round u.creator = some u)
    (hpos : ∀ p, p ∉ F → ∀ r o v, dag p r o = some v → r ≠ 0) :
    ReferenceConsistency F dag := by
  intro p q hp hq s_v l_v hs hl a ha e he hreq hceq
  have ha_dag := hclosed q hq s_v.round s_v.creator s_v hs a ha
  have he_dag := hclosed p hp l_v.round l_v.creator l_v hl e he
  have hne : a.round ≠ 0 := hpos q hq a.round a.creator a ha_dag
  rw [← hreq, ← hceq] at he_dag
  exact hDC q p hq hp a.round a.creator a e hne ha_dag he_dag

/-- **Safety of Reliable Structured DAG Construction: `ReferenceConsistency`** (Listing 6,
`main.tex:435-441`). -/
theorem relStruct_referenceConsistency {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) {s : RelStructState P B}
    (hr : ReachableFrom (relStructLTS (B := B) F f) (· = relStructInit) s) :
    ReferenceConsistency F s.dag := by
  have hinv := relStruct_reachable_inv F f hr
  refine referenceConsistency_of_dagConsistency_and_closed
    (relStruct_dagConsistency F f hr)
    (fun p hp r o v hv ↦ (hinv.honest_dag_valid p hp r o v hv).2.2.2.2)
    (fun p hp r o v hv ↦ ?_)
  obtain ⟨hh, hvr, _, _, _⟩ := hinv.honest_dag_valid p hp r o v hv
  have := hinv.history_round_pos v hh
  omega

/-- Set of vertices present in process `p`'s local reliable structured DAG. -/
def relStructVertexSet {P B : Type*} (dag : P → ℕ → P → Option (Vertex P B))
    (p : P) : Set (Vertex P B) :=
  {v | dag p v.round v.creator = some v}

/-- Membership characterization for `relStructVertexSet`. -/
theorem mem_relStructVertexSet_iff {P B : Type*} {dag : P → ℕ → P → Option (Vertex P B)}
    {p : P} {v : Vertex P B} :
    v ∈ relStructVertexSet dag p ↔ dag p v.round v.creator = some v := Iff.rfl

/-- `relStructInit` has empty local DAGs. -/
@[simp] theorem relStructInit_dag {P B : Type*} (p : P) (r : ℕ) (o : P) :
    (relStructInit (P := P) (B := B)).dag p r o = none := by rfl

/-- `relStructInit` has all broadcast records initially `false`. -/
@[simp] theorem relStructInit_broadcastRecord {P B : Type*} (p : P) (r : ℕ) :
    (relStructInit (P := P) (B := B)).broadcastRecord p r = false := by rfl

/-- `RelStructInv` directly implies `DagConsistency`. -/
theorem RelStructInv.dagConsistency {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s : RelStructState P B} (hinv : RelStructInv F f s) :
    DagConsistency F s.dag := by
  intro p q hp hq r o v₁ v₂ _ hv₁ hv₂
  obtain ⟨h1, hr1, hc1, _, _⟩ := hinv.honest_dag_valid p hp r o v₁ hv₁
  obtain ⟨h2, hr2, hc2, _, _⟩ := hinv.honest_dag_valid q hq r o v₂ hv₂
  exact hinv.history_unique v₁ h1 v₂ h2 (hr1.trans hr2.symm) (hc1.trans hc2.symm)

/-- `RelStructInv` directly implies `ReferenceConsistency`. -/
theorem RelStructInv.referenceConsistency {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s : RelStructState P B} (hinv : RelStructInv F f s) :
    ReferenceConsistency F s.dag := by
  refine referenceConsistency_of_dagConsistency_and_closed hinv.dagConsistency
    (fun p hp r o v hv ↦ (hinv.honest_dag_valid p hp r o v hv).2.2.2.2)
    (fun p hp r o v hv ↦ ?_)
  obtain ⟨hh, hvr, _, _, _⟩ := hinv.honest_dag_valid p hp r o v hv
  have := hinv.history_round_pos v hh
  omega

/-- Every reachable state of `relStructLTS` has downward-closed honest local DAGs, hence satisfies
Property 1 (`ConsistentCausalHistory`). -/
theorem relStruct_consistentCausalHistory {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) {s : RelStructState P B}
    (hr : ReachableFrom (relStructLTS (B := B) F f) (· = relStructInit) s) :
    ConsistentCausalHistory F (fun p ↦ Vertex.toLocalDAG (relStructVertexSet s.dag p)) := by
  have hinv := relStruct_reachable_inv F f hr
  refine Vertex.consistentCausalHistory_of_downwardClosed fun p hp ↦
    Vertex.DownwardClosed.mk fun v hv u hu ↦ ?_
  exact (hinv.honest_dag_valid p hp v.round v.creator v hv).2.2.2.2 u hu

/-! ### Building Block 2: Unreliable Structured DAG Construction -/

/-- State of the unreliable structured DAG construction specification (Listing 1 `dag` with
`SUBSET(VertexSet)` per position allowing Byzantine equivocation, plus `honestCreated` tracking
honest single-vertex-per-round creation). -/
@[ext]
structure UnrelStructState (P B : Type*) where
  /-- Local structured DAG of each process `p`, storing a set of vertices per `(round, creator)`. -/
  dag : P → ℕ → P → Set (Vertex P B)
  /-- Unique vertex created by each correct process `p` in round `r` (if any). -/
  honestCreated : P → ℕ → Option (Vertex P B)

/-- Initial state of the unreliable structured DAG construction specification. -/
def unrelStructInit {P B : Type*} : UnrelStructState P B where
  dag := fun _ _ _ ↦ ∅
  honestCreated := fun _ _ ↦ none

/-- Actions of the unreliable structured DAG construction LTS (Listing 2 `Receive`,
`main.tex:318-336`). -/
inductive UnrelStructAction (P B : Type*) : Type _
  /-- Correct process `p` creates its unique round-`r` vertex and adds it to `dag p`. -/
  | honestCreate (p : P) (r : ℕ) (b : B) (refs : List (Vertex P B))
  /-- Process `p` copies vertex `v` from `dag q` (`Receive(p, r, v, q)`, Listing 2). -/
  | receive (p : P) (r : ℕ) (v : Vertex P B) (q : P)
  /-- Faulty process `p ∈ F` adds a faulty-signed vertex `v` (`v.creator ∈ F`) to `dag p`. -/
  | faultyAdd (p : P) (v : Vertex P B)

/-- Single-step transition relation for unreliable structured DAG construction. -/
def unrelStructStep {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ)
    (s : UnrelStructState P B) (a : UnrelStructAction P B)
    (s' : UnrelStructState P B) : Prop :=
  match a with
  | .honestCreate p r b refs =>
      p ∉ F ∧ 1 ≤ r ∧ s.honestCreated p r = none ∧
      ValidRoundRefs f r refs ∧
      (∀ u ∈ refs, u ∈ s.dag p u.round u.creator) ∧
      let v : Vertex P B := Vertex.mk r p b refs
      s' = {
        dag := fun q r' o' ↦
          if q = p ∧ r' = r ∧ o' = p then insert v (s.dag q r' o') else s.dag q r' o'
        honestCreated := fun q r' ↦
          if q = p ∧ r' = r then some v else s.honestCreated q r'
      }
  | .receive p r v q =>
      v ∉ s.dag p r v.creator ∧ v ∈ s.dag q r v.creator ∧
      v.round = r ∧ 1 ≤ r ∧
      (p ∉ F → ValidRoundRefs f r v.references ∧
        ∀ u ∈ v.references, u ∈ s.dag p u.round u.creator) ∧
      s' = {
        dag := fun p' r' o' ↦
          if p' = p ∧ r' = r ∧ o' = v.creator then insert v (s.dag p' r' o')
          else s.dag p' r' o'
        honestCreated := s.honestCreated
      }
  | .faultyAdd p v =>
      p ∈ F ∧ v.creator ∈ F ∧ 1 ≤ v.round ∧
      (∀ u ∈ v.references, u ∈ s.dag p u.round u.creator) ∧
      s' = {
        dag := fun p' r' o' ↦
          if p' = p ∧ r' = v.round ∧ o' = v.creator then insert v (s.dag p' r' o')
          else s.dag p' r' o'
        honestCreated := s.honestCreated
      }

/-- Labeled transition system (`Cslib.LTS`) for unreliable structured DAG construction. -/
def unrelStructLTS {P B : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (f : ℕ) :
    LTS (UnrelStructState P B) (UnrelStructAction P B) where
  Tr := unrelStructStep F f

/-- Transition characterization for `unrelStructLTS`. -/
theorem unrelStructLTS_tr_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : UnrelStructState P B} {a : UnrelStructAction P B} :
    (unrelStructLTS F f).Tr s a s' ↔ unrelStructStep F f s a s' := Iff.rfl

/-- `unrelStructInit` has empty local DAGs. -/
@[simp] theorem unrelStructInit_dag {P B : Type*} (p : P) (r : ℕ) (o : P) :
    (unrelStructInit (P := P) (B := B)).dag p r o = ∅ := by rfl

/-- `unrelStructInit` has no honest creations recorded. -/
@[simp] theorem unrelStructInit_honestCreated {P B : Type*} (p : P) (r : ℕ) :
    (unrelStructInit (P := P) (B := B)).honestCreated p r = none := by rfl

/-- Characterization of `unrelStructStep` on `UnrelStructAction.honestCreate`. -/
theorem unrelStructStep_honestCreate_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : UnrelStructState P B}
    {p : P} {r : ℕ} {b : B} {refs : List (Vertex P B)} :
    unrelStructStep F f s (.honestCreate p r b refs) s' ↔
      p ∉ F ∧ 1 ≤ r ∧ s.honestCreated p r = none ∧
      ValidRoundRefs f r refs ∧
      (∀ u ∈ refs, u ∈ s.dag p u.round u.creator) ∧
      s' = {
        dag := fun q r' o' ↦
          if q = p ∧ r' = r ∧ o' = p then insert (Vertex.mk r p b refs) (s.dag q r' o')
          else s.dag q r' o'
        honestCreated := fun q r' ↦
          if q = p ∧ r' = r then some (Vertex.mk r p b refs) else s.honestCreated q r'
      } := Iff.rfl

/-- Characterization of `unrelStructStep` on `UnrelStructAction.receive`. -/
theorem unrelStructStep_receive_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : UnrelStructState P B}
    {p : P} {r : ℕ} {v : Vertex P B} {q : P} :
    unrelStructStep F f s (.receive p r v q) s' ↔
      v ∉ s.dag p r v.creator ∧ v ∈ s.dag q r v.creator ∧
      v.round = r ∧ 1 ≤ r ∧
      (p ∉ F → ValidRoundRefs f r v.references ∧
        ∀ u ∈ v.references, u ∈ s.dag p u.round u.creator) ∧
      s' = {
        dag := fun p' r' o' ↦
          if p' = p ∧ r' = r ∧ o' = v.creator then insert v (s.dag p' r' o') else s.dag p' r' o'
        honestCreated := s.honestCreated
      } := Iff.rfl

/-- Characterization of `unrelStructStep` on `UnrelStructAction.faultyAdd`. -/
theorem unrelStructStep_faultyAdd_iff {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : UnrelStructState P B}
    {p : P} {v : Vertex P B} :
    unrelStructStep F f s (.faultyAdd p v) s' ↔
      p ∈ F ∧ v.creator ∈ F ∧ 1 ≤ v.round ∧
      (∀ u ∈ v.references, u ∈ s.dag p u.round u.creator) ∧
      s' = {
        dag := fun p' r' o' ↦
          if p' = p ∧ r' = v.round ∧ o' = v.creator then insert v (s.dag p' r' o')
          else s.dag p' r' o'
        honestCreated := s.honestCreated
      } := Iff.rfl

/-- Local DAG membership is monotone along `unrelStructStep`. -/
theorem unrelStructStep_dag_mono {P B : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {s s' : UnrelStructState P B} {a : UnrelStructAction P B}
    (htr : unrelStructStep F f s a s') {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (hv : v ∈ s.dag p r o) : v ∈ s'.dag p r o := by
  cases a with
  | honestCreate _ _ _ _ =>
    rcases htr with ⟨_, _, _, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv
  | receive _ _ _ _ =>
    rcases htr with ⟨_, _, _, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv
  | faultyAdd _ _ =>
    rcases htr with ⟨_, _, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv

/-- Cordial Miners causal observation/endorsement predicate: vertex `u` uniquely supports `v` when
`v` lies in `u`'s causal history and `u`'s causal history contains no equivocating vertex at
position `(v.round, v.creator)`. -/
def Supports {P B : Type*} [DecidableEq P] [DecidableEq B] (u v : Vertex P B) : Prop :=
  v ∈ u.causalHistory ∧
    ∀ v' ∈ u.causalHistory, v'.round = v.round → v'.creator = v.creator → v' = v

/-- Constructor for `Supports`. -/
theorem Supports.mk {P B : Type*} [DecidableEq P] [DecidableEq B] {u v : Vertex P B}
    (hmem : v ∈ u.causalHistory)
    (huniq : ∀ v' ∈ u.causalHistory, v'.round = v.round → v'.creator = v.creator → v' = v) :
    Supports u v := ⟨hmem, huniq⟩

/-- Intrinsic ratification predicate (Cordial Miners): vertex `u` ratifies `v` when `u`'s causal
history contains round-`(v.round + 1)` vertices from at least `n - f` distinct creators that each
uniquely support `v`. -/
def RatifiesIn {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (u v : Vertex P B) : Prop :=
  ∃ Q : Finset P, Fintype.card P - f ≤ Q.card ∧
    ∀ w ∈ Q, ∃ z ∈ u.causalHistory, z.round = v.round + 1 ∧ z.creator = w ∧ Supports z v

/-- Constructor for `RatifiesIn`. -/
theorem RatifiesIn.mk {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} {u v : Vertex P B} {Q : Finset P} (hQc : Fintype.card P - f ≤ Q.card)
    (hQ : ∀ w ∈ Q, ∃ z ∈ u.causalHistory, z.round = v.round + 1 ∧ z.creator = w ∧ Supports z v) :
    RatifiesIn f u v := ⟨Q, hQc, hQ⟩

/-- Upward monotonicity of `RatifiesIn` along causal ancestry. -/
theorem RatifiesIn.mono {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} {u₁ u₂ v : Vertex P B}
    (hreach : u₁ ∈ u₂.causalHistory) (hrat : RatifiesIn f u₁ v) :
    RatifiesIn f u₂ v := by
  rcases hrat with ⟨Q, hQ, hsup⟩
  refine ⟨Q, hQ, fun w hw ↦ ?_⟩
  rcases hsup w hw with ⟨z, hz, hzr, hzc, hzs⟩
  exact ⟨z, Vertex.mem_causalHistory_trans hreach hz, hzr, hzc, hzs⟩

/-- Transitivity of `RatifiesIn` (when `Fintype.card P - f ≥ 1`, i.e., a quorum is nonempty). -/
theorem RatifiesIn.trans {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} (hne : 0 < Fintype.card P - f) {v₃ v₂ v₁ : Vertex P B}
    (h₃₂ : RatifiesIn f v₃ v₂) (h₂₁ : RatifiesIn f v₂ v₁) :
    RatifiesIn f v₃ v₁ := by
  rcases h₃₂ with ⟨Q, hQ, hsup⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (lt_of_lt_of_le hne hQ)
  rcases hsup w hw with ⟨z, hz, _, _, hzs⟩
  exact h₂₁.mono (Vertex.mem_causalHistory_trans hz hzs.1)

/-- If `u` intrinsically ratifies `v` with a nonempty quorum (`0 < n - f`), then `v` lies in
`u.causalHistory`. -/
theorem RatifiesIn.mem_causalHistory {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} (hne : 0 < Fintype.card P - f) {u v : Vertex P B} (hrat : RatifiesIn f u v) :
    v ∈ u.causalHistory := by
  rcases hrat with ⟨Q, hQ, hsup⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (lt_of_lt_of_le hne hQ)
  rcases hsup w hw with ⟨z, hz, _, _, hzs⟩
  exact Vertex.mem_causalHistory_trans hz hzs.1

/-- Local ratification of `v` at position `(r, o)` in process `p`'s unreliable structured DAG:
`v ∈ dag p r o` and there is a quorum `Q` of at least `n - f` distinct creators `w` having a
round-`(r + 1)` vertex in `dag p (r + 1) w` that uniquely supports `v`. -/
def IsRatified {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (dag : P → ℕ → P → Set (Vertex P B)) (f : ℕ) (p : P) (r : ℕ) (o : P)
    (v : Vertex P B) : Prop :=
  v.round = r ∧ v.creator = o ∧ v ∈ dag p r o ∧
    ∃ Q : Finset P, Fintype.card P - f ≤ Q.card ∧
      ∀ w ∈ Q, ∃ u ∈ dag p (r + 1) w, Supports u v

/-- Constructor for `IsRatified`. -/
theorem IsRatified.mk {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (hr : v.round = r) (hc : v.creator = o) (hmem : v ∈ dag p r o)
    {Q : Finset P} (hQc : Fintype.card P - f ≤ Q.card)
    (hQ : ∀ w ∈ Q, ∃ u ∈ dag p (r + 1) w, Supports u v) :
    IsRatified dag f p r o v := ⟨hr, hc, hmem, Q, hQc, hQ⟩

/-- Round equality from `IsRatified`. -/
theorem IsRatified.round_eq {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (h : IsRatified dag f p r o v) : v.round = r := h.1

/-- Creator equality from `IsRatified`. -/
theorem IsRatified.creator_eq {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (h : IsRatified dag f p r o v) : v.creator = o := h.2.1

/-- Local DAG membership from `IsRatified`. -/
theorem IsRatified.mem_dag {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (h : IsRatified dag f p r o v) : v ∈ dag p r o := h.2.2.1

/-- Monotonicity of `IsRatified` under pointwise inclusion of local DAGs. -/
theorem IsRatified.mono {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag₁ dag₂ : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (hsub : ∀ r' o', dag₁ p r' o' ⊆ dag₂ p r' o')
    (h : IsRatified dag₁ f p r o v) : IsRatified dag₂ f p r o v := by
  rcases h with ⟨hr, hc, hmem, Q, hQc, hQ⟩
  exact ⟨hr, hc, hsub r o hmem, Q, hQc, fun w hw ↦ by
    rcases hQ w hw with ⟨u, hu, hsup⟩
    exact ⟨u, hsub (r + 1) w hu, hsup⟩⟩

/-- Noncomputable extraction of a ratified vertex at position `(r, o)` in `p`'s local DAG
(modeling `dag[p][r][o].ratifiedVertex` in Listing 3, `main.tex:365-370`). -/
noncomputable def ratifiedVertex {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (dag : P → ℕ → P → Set (Vertex P B)) (f : ℕ) (p : P) (r : ℕ) (o : P) :
    Option (Vertex P B) := by
  classical
  exact if h : ∃ v, IsRatified dag f p r o v then some (Classical.choose h) else none

/-- Characterization of `ratifiedVertex dag f p r o = some v` when ratification is unique. -/
theorem ratifiedVertex_eq_some_of_unique {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (hv : IsRatified dag f p r o v)
    (huniq : ∀ v', IsRatified dag f p r o v' → v' = v) :
    ratifiedVertex dag f p r o = some v := by
  classical
  unfold ratifiedVertex
  have hex : ∃ w, IsRatified dag f p r o w := ⟨v, hv⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg some (huniq _ (Classical.choose_spec hex))

/-- Any vertex returned by `ratifiedVertex` satisfies `IsRatified`. -/
theorem isRatified_of_ratifiedVertex_eq_some {P B : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq B] {dag : P → ℕ → P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P}
    {v : Vertex P B} (h : ratifiedVertex dag f p r o = some v) :
    IsRatified dag f p r o v := by
  classical
  unfold ratifiedVertex at h
  by_cases hex : ∃ w, IsRatified dag f p r o w
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    exact h ▸ Classical.choose_spec hex
  · simp only [hex, ↓reduceDIte] at h
    cases h

/-- **Listing 3 `RatificationConsistency`** (`main.tex:365-370`):
any two correct processes `p, q ∉ F` that ratify a vertex at `(r, o)` (`r ≠ 0`) ratify the exact
same vertex. -/
def RatificationConsistency {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (dag : P → ℕ → P → Set (Vertex P B)) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ r o v₁ v₂, r ≠ 0 →
    ratifiedVertex dag f p r o = some v₁ →
    ratifiedVertex dag f q r o = some v₂ →
    v₁ = v₂

/-- Elimination lemma for `RatificationConsistency`. -/
theorem RatificationConsistency.eq_of_some {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {dag : P → ℕ → P → Set (Vertex P B)}
    (hRC : RatificationConsistency F f dag) {p q : P} (hp : p ∉ F) (hq : q ∉ F)
    {r : ℕ} {o : P} {v₁ v₂ : Vertex P B} (hr : r ≠ 0)
    (h1 : ratifiedVertex dag f p r o = some v₁) (h2 : ratifiedVertex dag f q r o = some v₂) :
    v₁ = v₂ :=
  hRC p q hp hq r o v₁ v₂ hr h1 h2

/-- Inductive invariant for unreliable structured DAG construction: unforgeability of honest
creators across all causal histories, single vertex per round for honest creators, valid positions,
and downward closure + layered round references for correct processes. -/
structure UnrelStructInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (s : UnrelStructState P B) : Prop where
  /-- Every vertex in any local DAG sits at its own `(round, creator)` with positive round, and
  every vertex in its causal history with an honest creator equals `honestCreated`. -/
  dag_valid : ∀ p r o v, v ∈ s.dag p r o →
    v.round = r ∧ v.creator = o ∧ 1 ≤ r ∧
      ∀ u ∈ v.causalHistory, u.creator ∉ F → s.honestCreated u.creator u.round = some u
  /-- Every vertex in a correct process's local DAG has valid layered round references and is
  downward-closed in `s.dag p`. -/
  honest_closed : ∀ p, p ∉ F → ∀ r o v, v ∈ s.dag p r o →
    ValidRoundRefs f r v.references ∧ ∀ u ∈ v.references, u ∈ s.dag p u.round u.creator

/-- The initial unreliable structured DAG state satisfies `UnrelStructInv`. -/
theorem unrelStructInv_init {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) : UnrelStructInv F f (unrelStructInit (P := P) (B := B)) where
  dag_valid _ _ _ _ hv := False.elim hv
  honest_closed _ _ _ _ _ hv := False.elim hv

private theorem honest_causalHistory_of_refs {P B : Type*} [DecidableEq P] [DecidableEq B]
    {F : Finset P} {hc : P → ℕ → Option (Vertex P B)} {v : Vertex P B}
    (hself : v.creator ∉ F → hc v.creator v.round = some v)
    (hrefs : ∀ w ∈ v.references, ∀ u ∈ w.causalHistory, u.creator ∉ F →
      hc u.creator u.round = some u) :
    ∀ u ∈ v.causalHistory, u.creator ∉ F → hc u.creator u.round = some u := by
  intro u hu huf
  rcases Vertex.mem_causalHistory_cases hu with rfl | ⟨w, hw, huw⟩
  · exact hself huf
  · exact hrefs w hw u huw huf

private theorem mem_insert_if_of_mem {P B : Type*} [DecidableEq P]
    {dag : P → ℕ → P → Set (Vertex P B)} {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    {q : P} {r' : ℕ} {o' : P} {u : Vertex P B} (hu : u ∈ dag q r' o') :
    u ∈ (if q = p ∧ r' = r ∧ o' = o then insert v (dag q r' o') else dag q r' o') := by
  split_ifs
  · exact Set.mem_insert_of_mem _ hu
  · exact hu

/-- `UnrelStructInv` is a single-step transition invariant of `unrelStructLTS`. -/
theorem unrelStructInv_trInv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) : (unrelStructLTS (B := B) F f).TrInv (UnrelStructInv F f) := by
  intro s a s' htr hinv
  cases a with
  | honestCreate p r b refs =>
    rcases htr with ⟨hpF, hr, hnone, hvalid, hrefs, rfl⟩
    let v : Vertex P B := Vertex.mk r p b refs
    have hpreserve : ∀ u, (u.creator ∉ F → s.honestCreated u.creator u.round = some u) →
        u.creator ∉ F →
        (if u.creator = p ∧ u.round = r then some v else s.honestCreated u.creator u.round) =
          some u := by
      intro u hu huf
      have h1 := hu huf
      have hne : ¬ (u.creator = p ∧ u.round = r) := by
        intro hbad
        rw [hbad.1, hbad.2, hnone] at h1
        cases h1
      simp only [hne, ↓reduceIte]
      exact h1
    refine ⟨?_, ?_⟩
    · intro q r' o' w hw
      by_cases heq : q = p ∧ r' = r ∧ o' = p
      · rcases heq with ⟨hq_p, hr'_r, ho'_p⟩
        subst hq_p hr'_r ho'_p
        simp only [and_self, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · refine ⟨rfl, rfl, hr, ?_⟩
          refine honest_causalHistory_of_refs (fun _ ↦ by simp) ?_
          intro x hx u hu huf
          have hx_valid := (hinv.dag_valid _ x.round x.creator x (hrefs x hx)).2.2.2 u hu
          exact hpreserve u hx_valid huf
        · obtain ⟨h1, h2, h3, h4⟩ := hinv.dag_valid _ _ _ w hw_old
          exact ⟨h1, h2, h3, fun u hu huf ↦ hpreserve u (h4 u hu) huf⟩
      · simp only [heq, ↓reduceIte] at hw
        obtain ⟨h1, h2, h3, h4⟩ := hinv.dag_valid q r' o' w hw
        exact ⟨h1, h2, h3, fun u hu huf ↦ hpreserve u (h4 u hu) huf⟩
    · intro q hq r' o' w hw
      by_cases heq : q = p ∧ r' = r ∧ o' = p
      · rcases heq with ⟨hq_p, hr'_r, ho'_p⟩
        subst hq_p hr'_r ho'_p
        simp only [and_self, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact ⟨hvalid, fun u hu ↦ mem_insert_if_of_mem (hrefs u hu)⟩
        · obtain ⟨hv_ref, hv_cl⟩ := hinv.honest_closed _ hq _ _ w hw_old
          exact ⟨hv_ref, fun u hu ↦ mem_insert_if_of_mem (hv_cl u hu)⟩
      · simp only [heq, ↓reduceIte] at hw
        obtain ⟨hv_ref, hv_cl⟩ := hinv.honest_closed q hq r' o' w hw
        exact ⟨hv_ref, fun u hu ↦ mem_insert_if_of_mem (hv_cl u hu)⟩
  | receive p r v q =>
    rcases htr with ⟨_, hvq, hvr, hr, hhon, rfl⟩
    obtain ⟨_, _, _, hq_ch⟩ := hinv.dag_valid q r v.creator v hvq
    refine ⟨?_, ?_⟩
    · intro p' r' o' w hw
      by_cases heq : p' = p ∧ r' = r ∧ o' = v.creator
      · rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact ⟨hvr, rfl, hr, hq_ch⟩
        · exact hinv.dag_valid p' r' v.creator w hw_old
      · simp only [heq, ↓reduceIte] at hw
        exact hinv.dag_valid p' r' o' w hw
    · intro p' hp' r' o' w hw
      by_cases heq : p' = p ∧ r' = r ∧ o' = v.creator
      · rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · obtain ⟨hvr', hrefs'⟩ := hhon hp'
          exact ⟨hvr', fun u hu ↦ mem_insert_if_of_mem (hrefs' u hu)⟩
        · obtain ⟨hv_ref, hv_cl⟩ := hinv.honest_closed p' hp' r' v.creator w hw_old
          exact ⟨hv_ref, fun u hu ↦ mem_insert_if_of_mem (hv_cl u hu)⟩
      · simp only [heq, ↓reduceIte] at hw
        obtain ⟨hv_ref, hv_cl⟩ := hinv.honest_closed p' hp' r' o' w hw
        exact ⟨hv_ref, fun u hu ↦ mem_insert_if_of_mem (hv_cl u hu)⟩
  | faultyAdd p v =>
    rcases htr with ⟨hpF, hvcF, hr, hrefs, rfl⟩
    refine ⟨?_, ?_⟩
    · intro p' r' o' w hw
      by_cases heq : p' = p ∧ r' = v.round ∧ o' = v.creator
      · rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · refine ⟨rfl, rfl, hr, ?_⟩
          refine honest_causalHistory_of_refs (fun hnot ↦ absurd hvcF hnot) ?_
          intro x hx u hu huf
          exact (hinv.dag_valid p' x.round x.creator x (hrefs x hx)).2.2.2 u hu huf
        · exact hinv.dag_valid p' v.round v.creator w hw_old
      · simp only [heq, ↓reduceIte] at hw
        exact hinv.dag_valid p' r' o' w hw
    · intro p' hp' r' o' w hw
      have hqp : p' ≠ p := fun h ↦ hp' (h ▸ hpF)
      simp only [hqp, false_and, ↓reduceIte] at hw
      obtain ⟨hv_ref, hv_cl⟩ := hinv.honest_closed p' hp' r' o' w hw
      exact ⟨hv_ref, fun u hu ↦ mem_insert_if_of_mem (hv_cl u hu)⟩

/-- Every reachable state of `unrelStructLTS` satisfies `UnrelStructInv`. -/
theorem unrelStruct_reachable_inv {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) {s : UnrelStructState P B}
    (hr : ReachableFrom (unrelStructLTS (B := B) F f) (· = unrelStructInit) s) :
    UnrelStructInv F f s :=
  hr.invariant (fun _ h ↦ h ▸ unrelStructInv_init F f) (unrelStructInv_trInv F f)

/-- Core ratification agreement lemma: under `3 * f < n` and `F.card ≤ f`, any two ratified
vertices at `(r, o)` in local DAGs of `s` (satisfying `UnrelStructInv`) must be equal. -/
theorem unrelStruct_isRatified_unique {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelStructState P B} (hinv : UnrelStructInv F f s)
    {p q : P} {r : ℕ} {o : P} {v₁ v₂ : Vertex P B}
    (hv₁ : IsRatified s.dag f p r o v₁) (hv₂ : IsRatified s.dag f q r o v₂) :
    v₁ = v₂ := by
  rcases hv₁ with ⟨hr₁, hc₁, _, Q₁, hQ₁, hsup₁⟩
  rcases hv₂ with ⟨hr₂, hc₂, _, Q₂, hQ₂, hsup₂⟩
  obtain ⟨w, hw_inter, hwF⟩ := quorum_inter_honest hthresh hF hQ₁ hQ₂
  rw [Finset.mem_inter] at hw_inter
  rcases hsup₁ w hw_inter.1 with ⟨u₁, hu₁_dag, hu₁_sup⟩
  rcases hsup₂ w hw_inter.2 with ⟨u₂, hu₂_dag, hu₂_sup⟩
  obtain ⟨hu₁r, hu₁c, _, hu₁_ch⟩ := hinv.dag_valid p (r + 1) w u₁ hu₁_dag
  obtain ⟨hu₂r, hu₂c, _, hu₂_ch⟩ := hinv.dag_valid q (r + 1) w u₂ hu₂_dag
  have h1 := hu₁_ch u₁ (Vertex.self_mem_causalHistory u₁) (hu₁c.symm ▸ hwF)
  have h2 := hu₂_ch u₂ (Vertex.self_mem_causalHistory u₂) (hu₂c.symm ▸ hwF)
  rw [hu₁c, hu₁r] at h1
  rw [hu₂c, hu₂r] at h2
  have hu_eq : u₁ = u₂ := Option.some.inj (h1.symm.trans h2)
  subst hu_eq
  exact hu₁_sup.2 v₂ hu₂_sup.1 (hr₂.trans hr₁.symm) (hc₂.trans hc₁.symm) |>.symm

/-- **Safety of Unreliable Structured DAG Construction: `RatificationConsistency`** (Listing 3,
`main.tex:365-370`) under the Byzantine threshold `3 * f < Fintype.card P` and `F.card ≤ f`. -/
theorem unrelStruct_ratificationConsistency {P B : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq B] {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelStructState P B}
    (hr : ReachableFrom (unrelStructLTS (B := B) F f) (· = unrelStructInit) s) :
    RatificationConsistency F f s.dag := by
  have hinv := unrelStruct_reachable_inv F f hr
  intro p q _ _ r o v₁ v₂ _ hv₁ hv₂
  exact unrelStruct_isRatified_unique hthresh hF hinv
    (isRatified_of_ratifiedVertex_eq_some hv₁)
    (isRatified_of_ratifiedVertex_eq_some hv₂)

/-- Intrinsic ratification uniqueness: if two vertices `u₁, u₂` in local DAGs of a reachable
`UnrelStructState` ratify `v₁, v₂` at the same position `(r, o)`, then `v₁ = v₂`. -/
theorem unrelStruct_ratifiesIn_unique {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelStructState P B} (hinv : UnrelStructInv F f s)
    {p q : P} {r₁ r₂ : ℕ} {o₁ o₂ : P} {u₁ u₂ v₁ v₂ : Vertex P B}
    (hu₁ : u₁ ∈ s.dag p r₁ o₁) (hu₂ : u₂ ∈ s.dag q r₂ o₂)
    (hreq : v₁.round = v₂.round) (hceq : v₁.creator = v₂.creator)
    (hrat₁ : RatifiesIn f u₁ v₁) (hrat₂ : RatifiesIn f u₂ v₂) :
    v₁ = v₂ := by
  rcases hrat₁ with ⟨Q₁, hQ₁, hsup₁⟩
  rcases hrat₂ with ⟨Q₂, hQ₂, hsup₂⟩
  obtain ⟨w, hw_inter, hwF⟩ := quorum_inter_honest hthresh hF hQ₁ hQ₂
  rw [Finset.mem_inter] at hw_inter
  rcases hsup₁ w hw_inter.1 with ⟨z₁, hz₁_ch, hz₁r, hz₁c, hz₁_sup⟩
  rcases hsup₂ w hw_inter.2 with ⟨z₂, hz₂_ch, hz₂r, hz₂c, hz₂_sup⟩
  have h1 := (hinv.dag_valid p r₁ o₁ u₁ hu₁).2.2.2 z₁ hz₁_ch (hz₁c.symm ▸ hwF)
  have h2 := (hinv.dag_valid q r₂ o₂ u₂ hu₂).2.2.2 z₂ hz₂_ch (hz₂c.symm ▸ hwF)
  rw [hz₁c, hz₁r] at h1
  rw [hz₂c, hz₂r, ← hreq] at h2
  have hz_eq : z₁ = z₂ := Option.some.inj (h1.symm.trans h2)
  subst hz_eq
  exact (hz₁_sup.2 v₂ hz₂_sup.1 hreq.symm hceq.symm).symm

/-- Set of vertices present in process `p`'s local unreliable structured DAG. -/
def unrelStructVertexSet {P B : Type*} (dag : P → ℕ → P → Set (Vertex P B))
    (p : P) : Set (Vertex P B) :=
  {v | v ∈ dag p v.round v.creator}

/-- Membership characterization for `unrelStructVertexSet`. -/
theorem mem_unrelStructVertexSet_iff {P B : Type*} {dag : P → ℕ → P → Set (Vertex P B)}
    {p : P} {v : Vertex P B} :
    v ∈ unrelStructVertexSet dag p ↔ v ∈ dag p v.round v.creator := Iff.rfl

/-- `ratifiedVertex` is preserved along `unrelStructStep` under `3 * f < n` and `F.card ≤ f`. -/
theorem unrelStructStep_ratifiedVertex_mono
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s s' : UnrelStructState P B} {a : UnrelStructAction P B}
    (htr : unrelStructStep F f s a s') (hinv' : UnrelStructInv F f s')
    {p : P} {r : ℕ} {o : P} {v : Vertex P B}
    (hv : ratifiedVertex s.dag f p r o = some v) :
    ratifiedVertex s'.dag f p r o = some v := by
  have hrat' := (isRatified_of_ratifiedVertex_eq_some hv).mono
    (fun r' o' u hu ↦ unrelStructStep_dag_mono htr hu)
  exact ratifiedVertex_eq_some_of_unique hrat' fun v' hv' ↦
    unrelStruct_isRatified_unique hthresh hF hinv' hv' hrat'

/-- Every reachable state of `unrelStructLTS` has downward-closed honest local DAGs, hence
satisfies Property 1 (`ConsistentCausalHistory`). -/
theorem unrelStruct_consistentCausalHistory {P B : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (f : ℕ) {s : UnrelStructState P B}
    (hr : ReachableFrom (unrelStructLTS (B := B) F f) (· = unrelStructInit) s) :
    ConsistentCausalHistory F (fun p ↦ Vertex.toLocalDAG (unrelStructVertexSet s.dag p)) := by
  classical
  have hinv := unrelStruct_reachable_inv F f hr
  refine Vertex.consistentCausalHistory_of_downwardClosed fun p hp ↦
    Vertex.DownwardClosed.mk fun v hv u hu ↦ ?_
  exact (hinv.honest_closed p hp v.round v.creator v hv).2 u hu


end Papers.arxiv_2407_02167
