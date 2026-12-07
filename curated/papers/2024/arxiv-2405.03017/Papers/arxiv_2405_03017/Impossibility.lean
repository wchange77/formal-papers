module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Lewis Tseng, "Fault-tolerant
   Consensus in Anonymous Dynamic Network", arXiv:2405.03017, https://arxiv.org/abs/2405.03017.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03017.Model
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Impossibility Results (Section 6)

This module formalizes all sound impossibility results in Section 6 (`s:impossible`,
`main.tex:883-1015`) of Qinzi Zhang and Lewis Tseng, *Fault-tolerant Consensus in Anonymous
Dynamic Network* (`arXiv:2405.03017`), proved unconditionally under standard Lean axioms for
arbitrary deterministic synchronous protocols (strictly stronger than anonymous protocols):

## Main definitions

* `Papers.arxiv_2405_03017.AtMostOneDrop`: synchronous message-adversary model in which each
  node fails to receive at most one incoming message per round (`main.tex:890-892`).

## Main results

* `Papers.arxiv_2405_03017.atMostOneDrop_iff_dynaDegree`: equivalence between `AtMostOneDrop`
  and fault-free `(1, n - 2)`-dynaDegree for `n ≥ 2`.
* `Papers.arxiv_2405_03017.gafni_losa_exact_consensus_impossibility`: **Theorem 8**
  (`main.tex:890-892`, originally Gafni–Losa 2023), proved unconditionally via bivalence.
* `Papers.arxiv_2405_03017.exact_consensus_impossibility_dynaDegree`: **Corollary 1**
  (`main.tex:896-898`), impossibility of binary exact consensus under `(1, n - 2)`-dynaDegree.
* `Papers.arxiv_2405_03017.crash_approx_impossibility_degree`,
  `Papers.arxiv_2405_03017.crash_approx_impossibility_nodes`, and
  `Papers.arxiv_2405_03017.crash_approx_impossibility_nodes_ff`: **Theorem 9**
  (`main.tex:905-936`), necessity of `(T, ⌊n/2⌋)`-dynaDegree and `n ≥ 2f + 1` for crash-tolerant
  approximate consensus.
* `Papers.arxiv_2405_03017.byz_approx_impossibility_degree`: **Theorem 10, Part 1**
  (`main.tex:951-1011`), necessity of `(1, ⌊(n + 3f)/2⌋)`-dynaDegree for Byzantine approximate
  consensus when `n ≥ 3f + 1`.
* `Papers.arxiv_2405_03017.byz_approx_impossibility_three_f`: classic necessity of `n ≥ 3f + 1`
  even under `(T, n - 1)`-dynaDegree (footnote `main.tex:951`).

(Theorem 10 Part 2, claiming impossibility for `n ≤ 5f` under `(T', n - 1)`-dynaDegree at
`main.tex:947, 1013`, is refuted in `Papers.arxiv_2405_03017.ByzantineRefutation`.)
-/

public section

namespace Papers.arxiv_2405_03017

/-! ### Local Inbox Congruence Helpers -/

private lemma crashInbox_eq_of_pointwise {n : ℕ} {V State Msg : Type*}
    (π : SyncProtocol n V State Msg) {B₁ B₂ : Finset (Fin n)}
    (C₁ : CrashPattern n B₁) (C₂ : CrashPattern n B₂)
    (G₁ G₂ : DynamicGraph n) (P : PortNumbering n) (t : ℕ)
    (σ₁ σ₂ : Fin n → State) (i : Fin n)
    (hself : σ₁ i = σ₂ i)
    (hdeliv : ∀ j ≠ i, (G₁.adj t j i ∧ C₁.transmits t j i) ↔ (G₂.adj t j i ∧ C₂.transmits t j i))
    (hmsg : ∀ j ≠ i, G₁.adj t j i → C₁.transmits t j i → σ₁ j = σ₂ j) :
    π.crashInbox B₁ C₁ G₁ P t σ₁ i = π.crashInbox B₂ C₂ G₂ P t σ₂ i := by
  funext port
  set j := (P i).symm port
  have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
  rw [hport]
  by_cases hji : j = i
  · rw [hji, π.crashInbox_self, π.crashInbox_self, hself]
  · by_cases hd1 : G₁.adj t j i ∧ C₁.transmits t j i
    · have hd2 : G₂.adj t j i ∧ C₂.transmits t j i := (hdeliv j hji).mp hd1
      rw [π.crashInbox_of_adj B₁ C₁ G₁ P t σ₁ hd1.1 hd1.2,
        π.crashInbox_of_adj B₂ C₂ G₂ P t σ₂ hd2.1 hd2.2, hmsg j hji hd1.1 hd1.2]
    · have hd2 : ¬ (G₂.adj t j i ∧ C₂.transmits t j i) := fun h => hd1 ((hdeliv j hji).mpr h)
      have hne : (P i).symm (P i j) ≠ i := by simpa using hji
      rw [π.crashInbox_of_not_deliver B₁ C₁ G₁ P t σ₁ hne (by simpa using hd1),
        π.crashInbox_of_not_deliver B₂ C₂ G₂ P t σ₂ hne (by simpa using hd2)]

/-! ### Theorem 8 (`main.tex:890-892`, Gafni–Losa) and Corollary 1 (`main.tex:896-898`) -/

/-- Synchronous message-adversary model where in every round `t`, every node `v` fails to receive
at most one incoming message from the other `n - 1` nodes (`main.tex:890-892`). -/
def AtMostOneDrop {n : ℕ} (G : DynamicGraph n) : Prop :=
  ∀ (t : ℕ) (v u₁ u₂ : Fin n), u₁ ≠ v → u₂ ≠ v → ¬ G.adj t u₁ v → ¬ G.adj t u₂ v → u₁ = u₂

/-- Equivalence between `AtMostOneDrop G` and fault-free `(1, n - 2)`-dynaDegree for `n ≥ 2`
(`main.tex:894`). -/
theorem atMostOneDrop_iff_dynaDegree {n : ℕ} (hn : 2 ≤ n) (G : DynamicGraph n) :
    AtMostOneDrop G ↔ SatisfiesDynaDegree G ∅ 1 (n - 2) := by
  classical
  constructor
  · intro hdrop
    refine ⟨le_rfl, by omega, fun t v _ => ?_⟩
    set dropped := (Finset.univ.erase v).filter fun u => ¬ G.adj t u v
    have hcard_drop : dropped.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
      simp only [dropped, Finset.mem_filter, Finset.mem_erase] at hu₁ hu₂
      exact hdrop t v u₁ u₂ hu₁.1.1 hu₂.1.1 hu₁.2 hu₂.2
    have hsub : (Finset.univ.erase v) \ dropped ⊆ G.aggInNeighbors 1 t v := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_erase, dropped, Finset.mem_filter, not_and,
        not_not] at hu
      exact (G.mem_aggInNeighbors 1 t v u).mpr ⟨t, le_rfl, by omega, hu.2 hu.1⟩
    have hdrop_sub : dropped ⊆ Finset.univ.erase v := Finset.filter_subset _ _
    have hcard_sdiff := Finset.card_sdiff_of_subset hdrop_sub
    have hcard_er : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    omega
  · intro hdeg t v u₁ u₂ hu₁ hu₂ hna₁ hna₂
    by_contra hne
    have hsub : G.aggInNeighbors 1 t v ⊆ ((Finset.univ.erase v).erase u₁).erase u₂ := by
      intro w hw
      obtain ⟨r, hr1, hr2, hadj⟩ := (G.mem_aggInNeighbors 1 t v w).mp hw
      have hr : r = t := by omega
      rw [hr] at hadj
      refine Finset.mem_erase.mpr ⟨fun h => hna₂ (h ▸ hadj),
        Finset.mem_erase.mpr ⟨fun h => hna₁ (h ▸ hadj),
          Finset.mem_erase.mpr ⟨fun h => G.irrefl t v (h ▸ hadj), Finset.mem_univ w⟩⟩⟩
    have hu₁_mem : u₁ ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u₁⟩
    have hu₂_mem : u₂ ∈ (Finset.univ.erase v).erase u₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_erase.mpr ⟨hu₂, Finset.mem_univ u₂⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu₂_mem, Finset.card_erase_of_mem hu₁_mem,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    have hge := hdeg.deg_ge t v (by simp)
    omega

/-- A single-round communication graph where every node drops at most one incoming edge.
Stored as `Set (Fin n × Fin n)` to satisfy `linter.structurePropField`. -/
@[ext]
private structure OneRoundGraph (n : ℕ) where
  edgeSet : Set (Fin n × Fin n)
  irrefl' : ∀ u, (u, u) ∉ edgeSet
  atMostOne' : ∀ v u₁ u₂, u₁ ≠ v → u₂ ≠ v → (u₁, v) ∉ edgeSet → (u₂, v) ∉ edgeSet → u₁ = u₂

private def OneRoundGraph.adj {n : ℕ} (R : OneRoundGraph n) (u v : Fin n) : Prop :=
  (u, v) ∈ R.edgeSet

private lemma OneRoundGraph.irrefl {n : ℕ} (R : OneRoundGraph n) (u : Fin n) : ¬ R.adj u u :=
  R.irrefl' u

private lemma OneRoundGraph.atMostOne {n : ℕ} (R : OneRoundGraph n) (v u₁ u₂ : Fin n)
    (h₁ : u₁ ≠ v) (h₂ : u₂ ≠ v) (hna₁ : ¬ R.adj u₁ v) (hna₂ : ¬ R.adj u₂ v) : u₁ = u₂ :=
  R.atMostOne' v u₁ u₂ h₁ h₂ hna₁ hna₂

private def OneRoundGraph.ofAdj {n : ℕ} (rel : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ rel u u)
    (hdrop : ∀ v u₁ u₂, u₁ ≠ v → u₂ ≠ v → ¬ rel u₁ v → ¬ rel u₂ v → u₁ = u₂) :
    OneRoundGraph n where
  edgeSet := {p : Fin n × Fin n | rel p.1 p.2}
  irrefl' := hirr
  atMostOne' := hdrop

@[simp]
private lemma OneRoundGraph.adj_ofAdj {n : ℕ} (rel : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ rel u u)
    (hdrop : ∀ v u₁ u₂, u₁ ≠ v → u₂ ≠ v → ¬ rel u₁ v → ¬ rel u₂ v → u₁ = u₂)
    (u v : Fin n) : (OneRoundGraph.ofAdj rel hirr hdrop).adj u v ↔ rel u v :=
  Iff.rfl

/-- Single-round graph in which only node `u₀` fails to deliver its outgoing messages. -/
private def silentOneRound {n : ℕ} (u₀ : Fin n) : OneRoundGraph n :=
  OneRoundGraph.ofAdj (fun u v => u ≠ v ∧ u ≠ u₀) (fun _ h => h.1 rfl)
    (fun v u₁ u₂ h₁ h₂ hna₁ hna₂ => by
      have h1 : u₁ = u₀ := by by_contra h; exact hna₁ ⟨h₁, h⟩
      have h2 : u₂ = u₀ := by by_contra h; exact hna₂ ⟨h₂, h⟩
      exact h1.trans h2.symm)

@[simp]
private lemma silentOneRound_adj {n : ℕ} (u₀ u v : Fin n) :
    (silentOneRound u₀).adj u v ↔ u ≠ v ∧ u ≠ u₀ :=
  Iff.rfl

/-- Complete single-round graph delivering all non-self links. -/
private def completeOneRound (n : ℕ) : OneRoundGraph n :=
  OneRoundGraph.ofAdj (fun u v => u ≠ v) (fun _ h => h rfl)
    (fun _ _ _ h₁ _ hna₁ _ => (hna₁ h₁).elim)

/-- Dynamic graph agreeing with `pref` on rounds `0 .. pref.length - 1` and `tail` thereafter. -/
private def extendPrefix {n : ℕ} (pref : List (OneRoundGraph n))
    (tail : ℕ → OneRoundGraph n) : DynamicGraph n :=
  DynamicGraph.ofAdj
    (fun t u v =>
      if h : t < pref.length then (pref[t]'h).adj u v else (tail (t - pref.length)).adj u v)
    (fun t u => by
      split_ifs with h
      · exact (pref[t]'h).irrefl u
      · exact (tail (t - pref.length)).irrefl u)

private lemma extendPrefix_adj_eq {n : ℕ} (pref : List (OneRoundGraph n))
    (tail : ℕ → OneRoundGraph n) (t : ℕ) :
    (extendPrefix pref tail).adj t =
      if h : t < pref.length then (pref[t]'h).adj else (tail (t - pref.length)).adj := by
  funext u v
  simp only [extendPrefix, DynamicGraph.adj_ofAdj]
  split_ifs <;> rfl

private lemma extendPrefix_atMostOneDrop {n : ℕ} (pref : List (OneRoundGraph n))
    (tail : ℕ → OneRoundGraph n) : AtMostOneDrop (extendPrefix pref tail) := by
  intro t v u₁ u₂ h₁ h₂ hna₁ hna₂
  simp only [extendPrefix, DynamicGraph.adj_ofAdj] at hna₁ hna₂
  split_ifs at hna₁ hna₂ with h
  · exact (pref[t]'h).atMostOne v u₁ u₂ h₁ h₂ hna₁ hna₂
  · exact (tail (t - pref.length)).atMostOne v u₁ u₂ h₁ h₂ hna₁ hna₂

private def MatchesPrefix {n : ℕ} (G : DynamicGraph n) (pref : List (OneRoundGraph n)) : Prop :=
  ∀ r (hr : r < pref.length), G.adj r = (pref[r]'hr).adj

private lemma matchesPrefix_extendPrefix {n : ℕ} (pref : List (OneRoundGraph n))
    (tail : ℕ → OneRoundGraph n) : MatchesPrefix (extendPrefix pref tail) pref := by
  intro r hr
  simp [extendPrefix_adj_eq, hr]

private lemma faultFreeState_eq_of_adj_eq {n : ℕ} {V State Msg : Type*}
    (π : SyncProtocol n V State Msg) (P : PortNumbering n) (x : Fin n → V)
    {G₁ G₂ : DynamicGraph n} {t : ℕ} (h : ∀ r < t, G₁.adj r = G₂.adj r) :
    π.faultFreeState G₁ P x t = π.faultFreeState G₂ P x t := by
  induction t with
  | zero =>
    funext i
    simp [SyncProtocol.faultFreeState_eq_crashState]
  | succ t ih =>
    have hprev := ih fun r hr => h r (Nat.lt_succ_of_lt hr)
    have ht := h t (Nat.lt_succ_self t)
    funext i
    rw [SyncProtocol.faultFreeState_eq_crashState, SyncProtocol.faultFreeState_eq_crashState]
    rw [π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i),
      π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i)]
    rw [SyncProtocol.faultFreeState_eq_crashState,
      SyncProtocol.faultFreeState_eq_crashState] at hprev
    have hin : π.crashInbox ∅ (CrashPattern.none n ∅) G₁ P t
        (π.crashState ∅ (CrashPattern.none n ∅) G₁ P x t) i =
        π.crashInbox ∅ (CrashPattern.none n ∅) G₂ P t
          (π.crashState ∅ (CrashPattern.none n ∅) G₂ P x t) i := by
      refine crashInbox_eq_of_pointwise π _ _ G₁ G₂ P t _ _ i (congrFun hprev i)
        (fun j _ => by simp [ht]) (fun j _ _ _ => congrFun hprev j)
    rw [hin, hprev]

/-- Two executions whose states at round `t₀` agree on all nodes except `u₀` continue to agree on
all nodes except `u₀` under `silentOneRound u₀`. -/
private lemma faultFreeState_eq_off_silent {n : ℕ} {V State Msg : Type*}
    (π : SyncProtocol n V State Msg) (P : PortNumbering n) (x₁ x₂ : Fin n → V)
    (G₁ G₂ : DynamicGraph n) (t₀ : ℕ) (u₀ : Fin n)
    (hinit : ∀ v ≠ u₀, π.faultFreeState G₁ P x₁ t₀ v = π.faultFreeState G₂ P x₂ t₀ v)
    (hsil₁ : ∀ r ≥ t₀, G₁.adj r = (silentOneRound u₀).adj)
    (hsil₂ : ∀ r ≥ t₀, G₂.adj r = (silentOneRound u₀).adj) :
    ∀ m : ℕ, ∀ v ≠ u₀,
      π.faultFreeState G₁ P x₁ (t₀ + m) v = π.faultFreeState G₂ P x₂ (t₀ + m) v := by
  intro m
  induction m with
  | zero => simpa using hinit
  | succ m ih =>
    intro v hv
    rw [← Nat.add_assoc]
    simp only [SyncProtocol.faultFreeState_eq_crashState]
    rw [π.crashState_succ_of_alive _ _ _ _ _ (t₀ + m) (CrashPattern.none_aliveAt n ∅ (t₀ + m) v),
      π.crashState_succ_of_alive _ _ _ _ _ (t₀ + m) (CrashPattern.none_aliveAt n ∅ (t₀ + m) v)]
    rw [← SyncProtocol.faultFreeState_eq_crashState, ← SyncProtocol.faultFreeState_eq_crashState]
    have hv_eq := ih v hv
    have hin : π.crashInbox ∅ (CrashPattern.none n ∅) G₁ P (t₀ + m)
        (π.faultFreeState G₁ P x₁ (t₀ + m)) v =
        π.crashInbox ∅ (CrashPattern.none n ∅) G₂ P (t₀ + m)
          (π.faultFreeState G₂ P x₂ (t₀ + m)) v := by
      refine crashInbox_eq_of_pointwise π _ _ G₁ G₂ P (t₀ + m) _ _ v hv_eq
        (fun j _ => by simp [hsil₁ (t₀ + m) (Nat.le_add_right _ _),
          hsil₂ (t₀ + m) (Nat.le_add_right _ _)])
        (fun j _ hadj _ => ?_)
      rw [hsil₁ (t₀ + m) (Nat.le_add_right _ _), silentOneRound_adj] at hadj
      exact ih j hadj.2
    rw [hv_eq, hin]

/-- **Theorem 8 (`main.tex:890-892`, originally Gafni–Losa 2023)**: in a synchronous network of
`n ≥ 2` fault-free nodes where in each round every node may fail to receive at most one incoming
message (`AtMostOneDrop`), deterministic binary exact consensus is impossible (even for
non-anonymous protocols). -/
theorem gafni_losa_exact_consensus_impossibility {n : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (π : SyncProtocol n Bool State Msg) (P : PortNumbering n) :
    ¬ ((∀ G : DynamicGraph n, AtMostOneDrop G → ∀ x : Fin n → Bool, ∀ i : Fin n,
          ∃ t v, π.output (π.faultFreeState G P x t i) = some v) ∧
       (∀ G : DynamicGraph n, AtMostOneDrop G → ∀ x : Fin n → Bool, ∀ i t v,
          π.output (π.faultFreeState G P x t i) = some v → ∃ j, x j = v) ∧
       (∀ G : DynamicGraph n, AtMostOneDrop G → ∀ x : Fin n → Bool, ∀ i j t₁ t₂ v₁ v₂,
          π.output (π.faultFreeState G P x t₁ i) = some v₁ →
          π.output (π.faultFreeState G P x t₂ j) = some v₂ → v₁ = v₂)) := by
  rintro ⟨hterm, hval, hagr⟩
  let Reachable (x : Fin n → Bool) (pref : List (OneRoundGraph n)) (b : Bool) : Prop :=
    ∃ G : DynamicGraph n, AtMostOneDrop G ∧ MatchesPrefix G pref ∧
      ∃ i t, π.output (π.faultFreeState G P x t i) = some b
  let Bivalent (x : Fin n → Bool) (pref : List (OneRoundGraph n)) : Prop :=
    Reachable x pref false ∧ Reachable x pref true
  have hreach_some : ∀ x pref, Reachable x pref false ∨ Reachable x pref true := by
    intro x pref
    let G := extendPrefix pref (fun _ => completeOneRound n)
    have hG : AtMostOneDrop G := extendPrefix_atMostOneDrop pref _
    obtain ⟨t, b, hb⟩ := hterm G hG x ⟨0, by omega⟩
    cases b
    · exact Or.inl ⟨G, hG, matchesPrefix_extendPrefix pref _, ⟨0, by omega⟩, t, hb⟩
    · exact Or.inr ⟨G, hG, matchesPrefix_extendPrefix pref _, ⟨0, by omega⟩, t, hb⟩
  -- Step 1: Existence of a bivalent initial input vector `x₀` (via 1-node-difference chain).
  have hinit_biv : ∃ x : Fin n → Bool, Bivalent x [] := by
    let xChain : ℕ → Fin n → Bool := fun k i => decide (i.1 < k)
    have h0_no_true : ¬ Reachable (xChain 0) [] true := by
      rintro ⟨G, hG, _, i, t, ht⟩
      obtain ⟨j, hj⟩ := hval G hG (xChain 0) i t true ht
      simp [xChain] at hj
    have hn_true : Reachable (xChain n) [] true := by
      let G := extendPrefix [] (fun _ => completeOneRound n)
      have hG : AtMostOneDrop G := extendPrefix_atMostOneDrop [] _
      obtain ⟨t, b, hb⟩ := hterm G hG (xChain n) ⟨0, by omega⟩
      obtain ⟨j, hj⟩ := hval G hG (xChain n) ⟨0, by omega⟩ t b hb
      have hjb : b = true := by simpa [xChain, j.2] using hj.symm
      exact ⟨G, hG, fun _ hr => by simp at hr, ⟨0, by omega⟩, t, hjb ▸ hb⟩
    by_contra hno_biv
    push Not at hno_biv
    have hall_unival : ∀ k, ¬ Reachable (xChain k) [] true := by
      intro k
      induction k with
      | zero => exact h0_no_true
      | succ k ih =>
        by_cases hk : k < n
        · intro htr
          have hno_false : ¬ Reachable (xChain (k + 1)) [] false := fun hf =>
            hno_biv (xChain (k + 1)) ⟨hf, htr⟩
          let u₀ : Fin n := ⟨k, hk⟩
          let G := extendPrefix [] (fun _ => silentOneRound u₀)
          have hG : AtMostOneDrop G := extendPrefix_atMostOneDrop [] _
          have hdiff : ∀ v ≠ u₀, π.faultFreeState G P (xChain k) 0 v =
              π.faultFreeState G P (xChain (k + 1)) 0 v := by
            intro v hv
            have hne : v.1 ≠ k := fun h => hv (Fin.ext h)
            have hxeq : xChain k v = xChain (k + 1) v := by
              simp only [xChain]
              by_cases hlt : v.1 < k
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hgt : ¬ v.1 < k + 1 := by omega
                simp [hlt, hgt]
            simp [SyncProtocol.faultFreeState_eq_crashState, hxeq]
          have hv₀_ex : ∃ v₀ : Fin n, v₀ ≠ u₀ := by
            by_cases h0 : (⟨0, by omega⟩ : Fin n) = u₀
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
            · exact ⟨⟨0, by omega⟩, h0⟩
          obtain ⟨v₀, hv₀⟩ := hv₀_ex
          obtain ⟨t, b, hb⟩ := hterm G hG (xChain k) v₀
          have hst_eq := faultFreeState_eq_off_silent π P (xChain k) (xChain (k + 1)) G G 0 u₀
            hdiff (fun r _ => by simp [G, extendPrefix_adj_eq])
            (fun r _ => by simp [G, extendPrefix_adj_eq]) t v₀ hv₀
          simp only [zero_add] at hst_eq
          cases b
          · exact hno_false ⟨G, hG, fun _ hr => by simp at hr, v₀, t, hst_eq ▸ hb⟩
          · exact ih ⟨G, hG, fun _ hr => by simp at hr, v₀, t, hb⟩
        · have heq : xChain (k + 1) = xChain k := by
            funext i; simp [xChain, show i.1 < k by omega, show i.1 < k + 1 by omega]
          rwa [heq]
    exact hall_unival n hn_true
  -- Step 2: Bivalence preservation lemma: every bivalent prefix extends by one round.
  have hstep_biv : ∀ x pref, Bivalent x pref → ∃ R : OneRoundGraph n, Bivalent x (pref ++ [R]) := by
    intro x pref ⟨⟨G₀, hG₀, hm₀, i₀, t₀, hb₀⟩, ⟨G₁, hG₁, hm₁, i₁, t₁, hb₁⟩⟩
    by_contra hno
    push Not at hno
    let R₀ : OneRoundGraph n :=
      OneRoundGraph.ofAdj (G₀.adj pref.length) (G₀.irrefl pref.length) (hG₀ pref.length)
    let R₁ : OneRoundGraph n :=
      OneRoundGraph.ofAdj (G₁.adj pref.length) (G₁.irrefl pref.length) (hG₁ pref.length)
    have hR₀_false : Reachable x (pref ++ [R₀]) false := by
      refine ⟨G₀, hG₀, fun r hr => ?_, i₀, t₀, hb₀⟩
      rw [List.length_append, List.length_singleton] at hr
      by_cases hlt : r < pref.length
      · rw [List.getElem_append_left hlt]; exact hm₀ r hlt
      · have heq : r = pref.length := by omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        funext u v
        simp [R₀]
    have hR₀_no_true : ¬ Reachable x (pref ++ [R₀]) true := fun ht => hno R₀ ⟨hR₀_false, ht⟩
    have hR₁_true : Reachable x (pref ++ [R₁]) true := by
      refine ⟨G₁, hG₁, fun r hr => ?_, i₁, t₁, hb₁⟩
      rw [List.length_append, List.length_singleton] at hr
      by_cases hlt : r < pref.length
      · rw [List.getElem_append_left hlt]; exact hm₁ r hlt
      · have heq : r = pref.length := by omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        funext u v
        simp [R₁]
    let H : ℕ → OneRoundGraph n := fun k =>
      OneRoundGraph.ofAdj
        (fun u v => if v.1 < k then R₁.adj u v else R₀.adj u v)
        (fun u => by split_ifs <;> [exact R₁.irrefl u; exact R₀.irrefl u])
        (fun v u₁ u₂ h₁ h₂ hna₁ hna₂ => by
          split_ifs at hna₁ hna₂
          · exact R₁.atMostOne v u₁ u₂ h₁ h₂ hna₁ hna₂
          · exact R₀.atMostOne v u₁ u₂ h₁ h₂ hna₁ hna₂)
    have hH0 : H 0 = R₀ := by
      ext ⟨u, v⟩; simp [H, OneRoundGraph.ofAdj, OneRoundGraph.adj]
    have hHn : H n = R₁ := by
      ext ⟨u, v⟩; simp [H, OneRoundGraph.ofAdj, OneRoundGraph.adj]
    have hall : ∀ k, ¬ Reachable x (pref ++ [H k]) true := by
      intro k
      induction k with
      | zero => rwa [hH0]
      | succ k ih =>
        by_cases hk : k < n
        · intro htr
          have hno_false : ¬ Reachable x (pref ++ [H (k + 1)]) false := fun hf =>
            hno (H (k + 1)) ⟨hf, htr⟩
          let u₀ : Fin n := ⟨k, hk⟩
          let Ga := extendPrefix (pref ++ [H k]) (fun _ => silentOneRound u₀)
          let Gb := extendPrefix (pref ++ [H (k + 1)]) (fun _ => silentOneRound u₀)
          have hGa : AtMostOneDrop Ga := extendPrefix_atMostOneDrop _ _
          have hGb : AtMostOneDrop Gb := extendPrefix_atMostOneDrop _ _
          have hpref_eq : π.faultFreeState Ga P x pref.length =
              π.faultFreeState Gb P x pref.length := by
            refine faultFreeState_eq_of_adj_eq π P x fun r hr => ?_
            have h1 := matchesPrefix_extendPrefix (pref ++ [H k])
              (fun _ => silentOneRound u₀) r (by simp; omega)
            have h2 := matchesPrefix_extendPrefix (pref ++ [H (k + 1)])
              (fun _ => silentOneRound u₀) r (by simp; omega)
            rw [h1, h2, List.getElem_append_left hr, List.getElem_append_left hr]
          have hstep_off : ∀ v ≠ u₀, π.faultFreeState Ga P x (pref.length + 1) v =
              π.faultFreeState Gb P x (pref.length + 1) v := by
            intro v hv
            simp only [SyncProtocol.faultFreeState_eq_crashState]
            rw [π.crashState_succ_of_alive _ _ _ _ _ pref.length
                (CrashPattern.none_aliveAt n ∅ pref.length v),
              π.crashState_succ_of_alive _ _ _ _ _ pref.length
                (CrashPattern.none_aliveAt n ∅ pref.length v)]
            rw [← SyncProtocol.faultFreeState_eq_crashState,
              ← SyncProtocol.faultFreeState_eq_crashState, hpref_eq]
            have hne : v.1 ≠ k := fun h => hv (Fin.ext h)
            have hadj_a : Ga.adj pref.length = (H k).adj := by
              have := matchesPrefix_extendPrefix (pref ++ [H k])
                (fun _ => silentOneRound u₀) pref.length (by simp)
              simpa using this
            have hadj_b : Gb.adj pref.length = (H (k + 1)).adj := by
              have := matchesPrefix_extendPrefix (pref ++ [H (k + 1)])
                (fun _ => silentOneRound u₀) pref.length (by simp)
              simpa using this
            have hin : π.crashInbox ∅ (CrashPattern.none n ∅) Ga P pref.length
                (π.faultFreeState Gb P x pref.length) v =
                π.crashInbox ∅ (CrashPattern.none n ∅) Gb P pref.length
                  (π.faultFreeState Gb P x pref.length) v := by
              refine crashInbox_eq_of_pointwise π _ _ Ga Gb P pref.length _ _ v rfl
                (fun j _ => ?_) (fun _ _ _ _ => rfl)
              rw [hadj_a, hadj_b]
              dsimp only [H]
              by_cases hlt : v.1 < k
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hgt : ¬ v.1 < k + 1 := by omega
                simp [hlt, hgt]
            rw [hin]
          have hsil_a : ∀ r ≥ pref.length + 1, Ga.adj r = (silentOneRound u₀).adj := by
            intro r hr
            dsimp only [Ga]
            rw [extendPrefix_adj_eq]
            split_ifs with h
            · simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
            · rfl
          have hsil_b : ∀ r ≥ pref.length + 1, Gb.adj r = (silentOneRound u₀).adj := by
            intro r hr
            dsimp only [Gb]
            rw [extendPrefix_adj_eq]
            split_ifs with h
            · simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
            · rfl
          have hv₀_ex : ∃ v₀ : Fin n, v₀ ≠ u₀ := by
            by_cases h0 : (⟨0, by omega⟩ : Fin n) = u₀
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
            · exact ⟨⟨0, by omega⟩, h0⟩
          obtain ⟨v₀, hv₀⟩ := hv₀_ex
          obtain ⟨t, b, hb⟩ := hterm Ga hGa x v₀
          let m := t
          have hmono : π.output (π.faultFreeState Ga P x (pref.length + 1 + m) v₀) = some b := by
            rw [SyncProtocol.faultFreeState_eq_crashState] at hb ⊢
            exact π.crashState_output_mono ∅ (CrashPattern.none n ∅) Ga P x
              (show t ≤ pref.length + 1 + m by omega) v₀ b hb
          have hst_eq := faultFreeState_eq_off_silent π P x x Ga Gb (pref.length + 1) u₀
            hstep_off hsil_a hsil_b m v₀ hv₀
          cases b
          · exact hno_false ⟨Gb, hGb, matchesPrefix_extendPrefix _ _, v₀, pref.length + 1 + m,
              hst_eq ▸ hmono⟩
          · exact ih ⟨Ga, hGa, matchesPrefix_extendPrefix _ _, v₀, pref.length + 1 + m, hmono⟩
        · have heq : H (k + 1) = H k := by
            ext ⟨u, v⟩
            simp [H, OneRoundGraph.ofAdj, show v.1 < k by omega, show v.1 < k + 1 by omega]
          rwa [heq]
    exact hall n (hHn ▸ hR₁_true)
  -- Step 3: Build an infinite bivalent execution and contradict Termination + Agreement.
  obtain ⟨x, hx_biv⟩ := hinit_biv
  let seq : ∀ t : ℕ, { pref : List (OneRoundGraph n) // pref.length = t ∧ Bivalent x pref } :=
    Nat.rec ⟨[], rfl, hx_biv⟩ fun t cur =>
      let R := Classical.choose (hstep_biv x cur.1 cur.2.2)
      ⟨cur.1 ++ [R], by simp [cur.2.1], Classical.choose_spec (hstep_biv x cur.1 cur.2.2)⟩
  have hseq_ext : ∀ t r (hr : r < t),
      ((seq t).1[r]'(by rw [(seq t).2.1]; exact hr)) =
        ((seq (t + 1)).1[r]'(by rw [(seq (t + 1)).2.1]; omega)) := by
    intro t r hr
    have hr' : r < (seq t).1.length := by rw [(seq t).2.1]; exact hr
    change (seq t).1[r]'hr' = ((seq t).1 ++ [_])[r]'_
    rw [List.getElem_append_left hr']
  have hseq_prefix : ∀ r t (hr : r < t),
      ((seq (r + 1)).1[r]'(by rw [(seq (r + 1)).2.1]; omega)) =
        ((seq t).1[r]'(by rw [(seq t).2.1]; exact hr)) := by
    intro r t
    induction t with
    | zero => intro hr; omega
    | succ t ih =>
      intro hr
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · exact (ih hlt).trans (hseq_ext t r hlt)
      · rfl
  let Ginf : DynamicGraph n :=
    DynamicGraph.ofAdj
      (fun r => ((seq (r + 1)).1[r]'(by rw [(seq (r + 1)).2.1]; omega)).adj)
      (fun r => ((seq (r + 1)).1[r]'(by rw [(seq (r + 1)).2.1]; omega)).irrefl)
  have hGinf : AtMostOneDrop Ginf := fun r v u₁ u₂ h₁ h₂ hna₁ hna₂ => by
    rw [DynamicGraph.adj_ofAdj] at hna₁ hna₂
    exact ((seq (r + 1)).1[r]'(by rw [(seq (r + 1)).2.1]; omega)).atMostOne
      v u₁ u₂ h₁ h₂ hna₁ hna₂
  obtain ⟨t₀, b, hb⟩ := hterm Ginf hGinf x ⟨0, by omega⟩
  have hmatch_inf : ∀ r (hr : r < t₀), Ginf.adj r =
      ((seq t₀).1[r]'(by rw [(seq t₀).2.1]; exact hr)).adj := fun r hr => by
    funext u v
    simp only [Ginf, DynamicGraph.adj_ofAdj, hseq_prefix r t₀ hr]
  have hopp : Reachable x (seq t₀).1 (!b) := by
    cases b
    · exact (seq t₀).2.2.2
    · exact (seq t₀).2.2.1
  obtain ⟨Gopp, hGopp, hmopp, j, t₁, hj⟩ := hopp
  have hstate_eq : π.faultFreeState Ginf P x t₀ = π.faultFreeState Gopp P x t₀ := by
    refine faultFreeState_eq_of_adj_eq π P x fun r hr => ?_
    rw [hmatch_inf r hr, hmopp r (by rw [(seq t₀).2.1]; exact hr)]
  have hb_opp : π.output (π.faultFreeState Gopp P x t₀ ⟨0, by omega⟩) = some b := by
    rw [← hstate_eq]; exact hb
  have hcontra := hagr Gopp hGopp x ⟨0, by omega⟩ j t₀ t₁ b (!b) hb_opp hj
  cases b <;> simp at hcontra

/-- **Corollary 1 (`main.tex:896-898`)**: deterministic binary exact consensus is impossible in
an anonymous (or even non-anonymous) dynamic network with `(1, n - 2)`-dynaDegree for `n ≥ 2`,
even when all nodes are fault-free. -/
theorem exact_consensus_impossibility_dynaDegree {n : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (π : SyncProtocol n Bool State Msg) (P : PortNumbering n) :
    ¬ π.SolvesBinaryExactConsensus P 1 (n - 2) := by
  intro hsol
  apply gafni_losa_exact_consensus_impossibility hn π P
  refine ⟨fun G hG => hsol.termination G ((atMostOneDrop_iff_dynaDegree hn G).mp hG),
    fun G hG => hsol.validity G ((atMostOneDrop_iff_dynaDegree hn G).mp hG),
    fun G hG => hsol.agreement G ((atMostOneDrop_iff_dynaDegree hn G).mp hG)⟩

/-! ### Theorem 9 (`main.tex:905-936`): Crash-Tolerant Approximate Consensus Impossibility -/

private lemma card_fin_interval {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < b).card = b - a := by
  let emb : Fin (b - a) ↪ Fin n :=
    ⟨fun k => ⟨a + k.1, by omega⟩, fun x y h => Fin.ext (by
      have hv : a + x.1 = a + y.1 := congrArg Fin.val h
      omega)⟩
  have hbij : (Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < b) =
      (Finset.univ : Finset (Fin (b - a))).map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ⟨ha, hlt⟩
      exact ⟨⟨i.1 - a, by omega⟩, Fin.ext (by change a + (i.1 - a) = i.1; omega)⟩
    · rintro ⟨k, hk⟩
      have hv : a + k.1 = i.1 := congrArg Fin.val hk
      omega
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 9, Part 1 (`main.tex:915-916`)**: deterministic approximate consensus is impossible
under `(1, ⌊n / 2⌋ - 1)`-dynaDegree for `n ≥ 2` and `ε < 1`, even with zero faults (`f = 0`). -/
theorem crash_approx_impossibility_degree {n : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    {ε : ℝ} (hε : ε < 1) (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n) :
    ¬ π.SolvesCrashApproxConsensus P 0 1 (n / 2 - 1) ε := by
  intro hsol
  let G : DynamicGraph n :=
    DynamicGraph.ofAdj (fun _ u v => u ≠ v ∧ (u.1 < n / 2 ↔ v.1 < n / 2))
      (fun _ _ h => h.1 rfl)
  have hlt_card : (Finset.univ.filter fun u : Fin n => u.1 < n / 2).card = n / 2 := by
    have h := card_fin_interval (n := n) (a := 0) (b := n / 2) (Nat.zero_le _) (by omega)
    simpa using h
  have hG : SatisfiesDynaDegree G ∅ 1 (n / 2 - 1) := by
    refine ⟨le_rfl, by omega, fun t v _ => ?_⟩
    by_cases hv : v.1 < n / 2
    · have hsub : (Finset.univ.filter fun u : Fin n => u.1 < n / 2).erase v ⊆
          G.aggInNeighbors 1 t v := by
        intro u hu
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact (G.mem_aggInNeighbors 1 t v u).mpr
          ⟨t, le_rfl, by omega, by simp [G, hu.1, hv, hu.2]⟩
      have hv_mem : v ∈ Finset.univ.filter fun u : Fin n => u.1 < n / 2 := by simp [hv]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv_mem, hlt_card] at hle
      exact hle
    · have hsub : (Finset.univ.filter fun u : Fin n => ¬ u.1 < n / 2).erase v ⊆
          G.aggInNeighbors 1 t v := by
        intro u hu
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact (G.mem_aggInNeighbors 1 t v u).mpr
          ⟨t, le_rfl, by omega, by simp [G, hu.1, hv, hu.2]⟩
      have hcard_f : (Finset.univ.filter fun u : Fin n => ¬ u.1 < n / 2).card = n - n / 2 := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun u : Fin n => u.1 < n / 2)
        rw [Finset.card_univ, Fintype.card_fin, hlt_card] at hsum
        omega
      have hv_mem : v ∈ Finset.univ.filter fun u : Fin n => ¬ u.1 < n / 2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hv
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv_mem, hcard_f] at hle
      omega
  let x₀ : Fin n → ℝ := fun _ => 0
  let x₁ : Fin n → ℝ := fun _ => 1
  let xM : Fin n → ℝ := fun i => if i.1 < n / 2 then 0 else 1
  have hst_A : ∀ t, ∀ i : Fin n, i.1 < n / 2 →
      π.crashState ∅ (CrashPattern.none n ∅) G P xM t i =
      π.crashState ∅ (CrashPattern.none n ∅) G P x₀ t i := by
    intro t
    induction t with
    | zero => intro i hi; simp [xM, x₀, hi]
    | succ t ih =>
      intro i hi
      rw [π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i),
        π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i)]
      rw [ih i hi]
      congr 1
      refine crashInbox_eq_of_pointwise π _ _ G G P t _ _ i (ih i hi)
        (fun _ _ => Iff.rfl) fun j _ hadj _ => by
          simp only [G, DynamicGraph.adj_ofAdj] at hadj
          exact ih j (hadj.2.mpr hi)
  have hst_B : ∀ t, ∀ i : Fin n, ¬ i.1 < n / 2 →
      π.crashState ∅ (CrashPattern.none n ∅) G P xM t i =
      π.crashState ∅ (CrashPattern.none n ∅) G P x₁ t i := by
    intro t
    induction t with
    | zero => intro i hi; simp [xM, x₁, hi]
    | succ t ih =>
      intro i hi
      rw [π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i),
        π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i)]
      rw [ih i hi]
      congr 1
      refine crashInbox_eq_of_pointwise π _ _ G G P t _ _ i (ih i hi)
        (fun _ _ => Iff.rfl) fun j _ hadj _ => by
          simp only [G, DynamicGraph.adj_ofAdj] at hadj
          exact ih j (fun hj => hi (hadj.2.mp hj))
  have hxM : ∀ k, xM k ∈ Set.Icc (0 : ℝ) 1 := fun k => by
    simp only [xM]; split_ifs <;> norm_num
  have hx0 : ∀ k, x₀ k ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hx1 : ∀ k, x₁ k ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n / 2, by omega⟩
  obtain ⟨t₀, v₀, hv₀⟩ := hsol.termination ∅ (by simp) (CrashPattern.none n ∅) G hG xM hxM u₀
    (by simp)
  obtain ⟨t₁, v₁, hv₁⟩ := hsol.termination ∅ (by simp) (CrashPattern.none n ∅) G hG xM hxM u₁
    (by simp)
  have hv₀_eq : v₀ = 0 := by
    have h0 := hsol.validity ∅ (by simp) (CrashPattern.none n ∅) G hG x₀ 0 0 hx0
      (fun _ => ⟨le_rfl, le_rfl⟩) u₀ (by simp) t₀ v₀ (hst_A t₀ u₀ (by simp [u₀]; omega) ▸ hv₀)
    linarith [h0.1, h0.2]
  have hv₁_eq : v₁ = 1 := by
    have h1 := hsol.validity ∅ (by simp) (CrashPattern.none n ∅) G hG x₁ 1 1 hx1
      (fun _ => ⟨le_rfl, le_rfl⟩) u₁ (by simp) t₁ v₁ (hst_B t₁ u₁ (by simp [u₁]) ▸ hv₁)
    linarith [h1.1, h1.2]
  have hagr := hsol.agreement ∅ (by simp) (CrashPattern.none n ∅) G hG xM hxM
    u₀ (by simp) u₁ (by simp) t₀ t₁ v₀ v₁ hv₀ hv₁
  rw [hv₀_eq, hv₁_eq] at hagr
  norm_num at hagr
  linarith

/-- Helper constructing the delayed-partition counterexample for `n ≤ 2f` crash impossibility
(shared between literal `(T', n - 1)`-dynaDegree and fault-free `(T', n - f - 1)`-dynaDegree). -/
private lemma crash_impossibility_nodes_core {n f : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (hnf : n ≤ 2 * f) {ε : ℝ} (hε : ε < 1) (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n)
    (Gcomp : DynamicGraph n) (hGcomp : ∀ t u v, Gcomp.adj t u v ↔ u ≠ v)
    (h1_term : ∀ (B : Finset (Fin n)), B.card ≤ f →
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i ∉ B, ∃ t v, π.output (π.crashState B (CrashPattern.immediate B) Gcomp P x t i) = some v)
    (h1_val : ∀ (B : Finset (Fin n)), B.card ≤ f →
      ∀ (x : Fin n → ℝ) (lo hi : ℝ), (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ k, x k ∈ Set.Icc lo hi) →
      ∀ i ∉ B, ∀ t v, π.output (π.crashState B (CrashPattern.immediate B) Gcomp P x t i) = some v →
      v ∈ Set.Icc lo hi) :
    ∃ T' : ℕ, 1 ≤ T' ∧ ∃ G : DynamicGraph n,
      SatisfiesFaultFreeDynaDegree G ∅ T' (n - 1) ∧
      ∃ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ u₀ u₁ : Fin n, ∃ t₀ t₁ : ℕ, ∃ v₀ v₁ : ℝ,
        π.output (π.crashState ∅ (CrashPattern.none n ∅) G P x t₀ u₀) = some v₀ ∧
        π.output (π.crashState ∅ (CrashPattern.none n ∅) G P x t₁ u₁) = some v₁ ∧
        ε < |v₀ - v₁| := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < n / 2
  have hA_card : A.card = n / 2 := by
    have h := card_fin_interval (n := n) (a := 0) (b := n / 2) (Nat.zero_le _) (by omega)
    simpa [A] using h
  have hAc_card : Aᶜ.card = n - n / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n / 2, by omega⟩
  have hu₀A : u₀ ∈ A := by simp [A, u₀]; omega
  have hu₁Ac : u₁ ∈ Aᶜ := by simp [A, u₁]
  let x₀ : Fin n → ℝ := fun _ => 0
  let x₁ : Fin n → ℝ := fun _ => 1
  let xM : Fin n → ℝ := fun i => if i ∈ A then 0 else 1
  obtain ⟨R₀, v₀, hv₀⟩ := h1_term Aᶜ (by omega) x₀ (fun _ => ⟨le_rfl, zero_le_one⟩) u₀
    (by simpa using hu₀A)
  obtain ⟨R₁, v₁, hv₁⟩ := h1_term A (by omega) x₁ (fun _ => ⟨zero_le_one, le_rfl⟩) u₁
    (by simpa [Finset.mem_compl] using hu₁Ac)
  have hv₀_eq : v₀ = 0 := by
    have h := h1_val Aᶜ (by omega) x₀ 0 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
      (fun _ => ⟨le_rfl, le_rfl⟩) u₀ (by simpa using hu₀A) R₀ v₀ hv₀
    linarith [h.1, h.2]
  have hv₁_eq : v₁ = 1 := by
    have h := h1_val A (by omega) x₁ 1 1 (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun _ => ⟨le_rfl, le_rfl⟩) u₁ (by simpa [Finset.mem_compl] using hu₁Ac) R₁ v₁ hv₁
    linarith [h.1, h.2]
  let R := max R₀ R₁
  let G : DynamicGraph n :=
    DynamicGraph.ofAdj (fun t u v => u ≠ v ∧ (t < R → (u ∈ A ↔ v ∈ A)))
      (fun _ _ h => h.1 rfl)
  have hG : SatisfiesFaultFreeDynaDegree G ∅ (R + 1) (n - 1) := by
    refine ⟨by omega, le_rfl, fun t v _ => ?_⟩
    have hsub : Finset.univ.erase v ⊆ G.aggHonestInNeighbors ∅ (R + 1) t v := by
      intro u hu
      rw [Finset.mem_erase] at hu
      simp only [DynamicGraph.mem_aggHonestInNeighbors, G, DynamicGraph.adj_ofAdj]
      refine ⟨by simp, max t R, le_max_left _ _, by omega, hu.1, fun h => by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hst_A : ∀ t ≤ R, ∀ i ∈ A,
      π.crashState ∅ (CrashPattern.none n ∅) G P xM t i =
      π.crashState Aᶜ (CrashPattern.immediate Aᶜ) Gcomp P x₀ t i := by
    intro t
    induction t with
    | zero => intro _ i hi; simp [xM, x₀, hi]
    | succ t ih =>
      intro ht i hi
      rw [π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i),
        π.crashState_succ_of_alive _ _ _ _ _ t
          ((CrashPattern.immediate Aᶜ).honest_aliveAt t (by simpa using hi))]
      have ht_le : t ≤ R := Nat.le_of_succ_le ht
      rw [ih ht_le i hi]
      congr 1
      refine crashInbox_eq_of_pointwise π _ _ G Gcomp P t _ _ i (ih ht_le i hi)
        (fun j hji => ?_) (fun j _ hadj _ => by
          simp only [G, DynamicGraph.adj_ofAdj] at hadj
          exact ih ht_le j (hadj.2 (by omega) |>.mpr hi))
      constructor
      · rintro ⟨hadj, _⟩
        simp only [G, DynamicGraph.adj_ofAdj] at hadj
        have hjA : j ∈ A := hadj.2 (by omega) |>.mpr hi
        exact ⟨(hGcomp t j i).mpr hji,
          (CrashPattern.immediate Aᶜ).honest_transmits t (by simpa using hjA) i⟩
      · rintro ⟨_, htr⟩
        have hjA : j ∈ A := by
          by_contra hjnot
          exact CrashPattern.immediate_not_transmits t (Finset.mem_compl.mpr hjnot) i htr
        refine ⟨?_, CrashPattern.none_transmits n ∅ t j i⟩
        simp only [G, DynamicGraph.adj_ofAdj]
        exact ⟨hji, fun _ => by simp [hi, hjA]⟩
  have hst_B : ∀ t ≤ R, ∀ i ∉ A,
      π.crashState ∅ (CrashPattern.none n ∅) G P xM t i =
      π.crashState A (CrashPattern.immediate A) Gcomp P x₁ t i := by
    intro t
    induction t with
    | zero => intro _ i hi; simp [xM, x₁, hi]
    | succ t ih =>
      intro ht i hi
      rw [π.crashState_succ_of_alive _ _ _ _ _ t (CrashPattern.none_aliveAt n ∅ t i),
        π.crashState_succ_of_alive _ _ _ _ _ t ((CrashPattern.immediate A).honest_aliveAt t hi)]
      have ht_le : t ≤ R := Nat.le_of_succ_le ht
      rw [ih ht_le i hi]
      congr 1
      refine crashInbox_eq_of_pointwise π _ _ G Gcomp P t _ _ i (ih ht_le i hi)
        (fun j hji => ?_) (fun j _ hadj _ => by
          simp only [G, DynamicGraph.adj_ofAdj] at hadj
          exact ih ht_le j (fun hj => hi (hadj.2 (by omega) |>.mp hj)))
      constructor
      · rintro ⟨hadj, _⟩
        simp only [G, DynamicGraph.adj_ofAdj] at hadj
        have hjnot : j ∉ A := fun hj => hi (hadj.2 (by omega) |>.mp hj)
        exact ⟨(hGcomp t j i).mpr hji, (CrashPattern.immediate A).honest_transmits t hjnot i⟩
      · rintro ⟨_, htr⟩
        have hjnot : j ∉ A := fun hj => CrashPattern.immediate_not_transmits t hj i htr
        refine ⟨?_, CrashPattern.none_transmits n ∅ t j i⟩
        simp only [G, DynamicGraph.adj_ofAdj]
        exact ⟨hji, fun _ => by simp [hi, hjnot]⟩
  refine ⟨R + 1, by omega, G, hG, xM, fun k => by simp only [xM]; split_ifs <;> norm_num,
    u₀, u₁, R₀, R₁, v₀, v₁, ?_, ?_, ?_⟩
  · rw [hst_A R₀ (le_max_left _ _) u₀ hu₀A]; exact hv₀
  · rw [hst_B R₁ (le_max_right _ _) u₁ (Finset.mem_compl.mp hu₁Ac)]; exact hv₁
  · rw [hv₀_eq, hv₁_eq]; norm_num; exact hε

/-- **Theorem 9, Part 2 (`main.tex:918-936`)**: when `n ≥ 2`, `n ≤ 2f`, and `ε < 1`, no
deterministic protocol solves crash-tolerant `ε`-approximate consensus for all unknown finite `T`
even with `(T, n - 1)`-dynaDegree: there exists a finite `T' ≥ 1` on which it fails. -/
theorem crash_approx_impossibility_nodes {n f : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (hnf : n ≤ 2 * f) {ε : ℝ} (hε : ε < 1) (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n) :
    ∃ T' : ℕ, 1 ≤ T' ∧ ¬ π.SolvesCrashApproxConsensus P f T' (n - 1) ε := by
  by_contra hall
  push Not at hall
  have h1 := hall 1 le_rfl
  let Gcomp : DynamicGraph n := DynamicGraph.complete n
  have hGcomp_deg : ∀ B : Finset (Fin n), SatisfiesDynaDegree Gcomp B 1 (n - 1) := fun B => by
    refine ⟨le_rfl, le_rfl, fun t v _ => ?_⟩
    have hsub : Finset.univ.erase v ⊆ Gcomp.aggInNeighbors 1 t v := fun u hu => by
      simp only [Gcomp.mem_aggInNeighbors, Gcomp, DynamicGraph.complete_adj]
      exact ⟨t, le_rfl, by omega, (Finset.mem_erase.mp hu).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  obtain ⟨T', hT', G, hG, x, hx, u₀, u₁, t₀, t₁, v₀, v₁, hv₀, hv₁, hlt⟩ :=
    crash_impossibility_nodes_core hn hnf hε π P Gcomp
      (fun t u v => DynamicGraph.complete_adj t u v)
      (fun B hB x hx i hiB => h1.termination B hB (CrashPattern.immediate B)
        Gcomp (hGcomp_deg B) x hx i hiB)
      (fun B hB x lo hi hx hIcc i hiB t v hv => h1.validity B hB (CrashPattern.immediate B)
        Gcomp (hGcomp_deg B) x lo hi hx hIcc i hiB t v hv)
  have hTsol := hall T' hT'
  have hagr := hTsol.agreement ∅ (by simp) (CrashPattern.none n ∅) G
    (satisfiesDynaDegree_of_faultFree hG) x hx u₀ (by simp) u₁ (by simp) t₀ t₁ v₀ v₁ hv₀ hv₁
  linarith

/-- Fault-free dynaDegree analogue of **Theorem 9, Part 2**: when `n ≥ 2`, `n ≤ 2f`, and `ε < 1`,
no deterministic protocol solves crash-tolerant `ε`-approximate consensus for all unknown finite `T`
even at the maximal fault-free dynamic degree `D = n - f - 1`. -/
theorem crash_approx_impossibility_nodes_ff {n f : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (hnf : n ≤ 2 * f) {ε : ℝ} (hε : ε < 1) (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n) :
    ∃ T' : ℕ, 1 ≤ T' ∧ ¬ π.SolvesCrashApproxConsensusFF P f T' (n - f - 1) ε := by
  by_contra hall
  push Not at hall
  have h1 := hall 1 le_rfl
  let Gcomp : DynamicGraph n := DynamicGraph.complete n
  have hGcomp_ff : ∀ B : Finset (Fin n), B.card ≤ f →
      SatisfiesFaultFreeDynaDegree Gcomp B 1 (n - f - 1) := fun B hB => by
    refine ⟨le_rfl, by omega, fun t v hv => ?_⟩
    have hsub : (Finset.univ.erase v) \ B ⊆ Gcomp.aggHonestInNeighbors B 1 t v := fun u hu => by
      rw [Finset.mem_sdiff, Finset.mem_erase] at hu
      simp only [Gcomp.mem_aggHonestInNeighbors, Gcomp, DynamicGraph.complete_adj]
      exact ⟨hu.2, t, le_rfl, by omega, hu.1.1⟩
    have hBsub : B ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hw), Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨T', hT', G, hG, x, hx, u₀, u₁, t₀, t₁, v₀, v₁, hv₀, hv₁, hlt⟩ :=
    crash_impossibility_nodes_core hn hnf hε π P Gcomp
      (fun t u v => DynamicGraph.complete_adj t u v)
      (fun B hB x hx i hiB => h1.termination B hB (CrashPattern.immediate B)
        Gcomp (hGcomp_ff B hB) x hx i hiB)
      (fun B hB x lo hi hx hIcc i hiB t v hv => h1.validity B hB (CrashPattern.immediate B)
        Gcomp (hGcomp_ff B hB) x lo hi hx hIcc i hiB t v hv)
  have hG' : SatisfiesFaultFreeDynaDegree G ∅ T' (n - f - 1) :=
    ⟨hG.T_pos, by omega, fun t v hv => (by omega : n - f - 1 ≤ n - 1).trans (hG.deg_ge t v hv)⟩
  have hTsol := hall T' hT'
  have hagr := hTsol.agreement ∅ (by simp) (CrashPattern.none n ∅) G hG' x hx
    u₀ (by simp) u₁ (by simp) t₀ t₁ v₀ v₁ hv₀ hv₁
  linarith

/-! ### Theorem 10, Part 1 (`main.tex:951-1011`) and Classic `n ≤ 3f` Impossibility -/

/-- General 5-zone Byzantine equivocation impossibility lemma: given a partition of `Fin n` into
five pairwise-disjoint zones `L, X₀, M, X₁, R` with `|X₀|, |M|, |X₁| ≤ f`, overlapping views
`A = L ∪ X₀ ∪ M ∪ X₁` and `Bgrp = X₀ ∪ M ∪ X₁ ∪ R` each of size `≥ D + 1`, and witnesses
`u₀ ∈ L ∪ X₀` and `u₁ ∈ X₁ ∪ R`, no deterministic synchronous protocol solves Byzantine
`ε`-approximate consensus for `ε < 1` under literal `(T, D)`-dynaDegree. -/
private lemma byz_equivocation_impossibility {n f T D : ℕ} {State Msg : Type*} (hT : 1 ≤ T)
    {ε : ℝ} (hε : ε < 1) (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n)
    (L X₀ M X₁ R : Finset (Fin n))
    (hX₀ : X₀.card ≤ f) (hM : M.card ≤ f) (hX₁ : X₁.card ≤ f)
    (hdisj_LX₀ : Disjoint L X₀) (hdisj_LM : Disjoint L M) (hdisj_LX₁ : Disjoint L X₁)
    (hdisj_LR : Disjoint L R) (hdisj_X₀M : Disjoint X₀ M) (hdisj_X₀X₁ : Disjoint X₀ X₁)
    (hdisj_X₀R : Disjoint X₀ R) (hdisj_MX₁ : Disjoint M X₁) (hdisj_MR : Disjoint M R)
    (hdisj_X₁R : Disjoint X₁ R)
    (hcover : ∀ i : Fin n, i ∈ L ∨ i ∈ X₀ ∨ i ∈ M ∨ i ∈ X₁ ∨ i ∈ R)
    (hDA : D + 1 ≤ (L ∪ X₀ ∪ M ∪ X₁).card)
    (hDB : D + 1 ≤ (X₀ ∪ M ∪ X₁ ∪ R).card)
    (u₀ u₁ : Fin n) (hu₀ : u₀ ∈ L ∪ X₀) (hu₁ : u₁ ∈ X₁ ∪ R) :
    ¬ π.SolvesByzApproxConsensus P f T D ε := by
  intro hsol
  let A : Finset (Fin n) := L ∪ X₀ ∪ M ∪ X₁
  let Bgrp : Finset (Fin n) := X₀ ∪ M ∪ X₁ ∪ R
  have hDA' : D + 1 ≤ A.card := hDA
  have hDB' : D + 1 ≤ Bgrp.card := hDB
  have hD_le : D ≤ n - 1 := by
    have : A.card ≤ n := (Finset.card_le_univ A).trans (by simp)
    omega
  -- Helper: mutually defined coupled states `(σA, σB)` representing the A-view and B-view.
  let inboxA (t : ℕ) (σA σB : Fin n → State) (i : Fin n) : Fin n → Option Msg := fun port =>
    let j := (P i).symm port
    if j = i then some (π.send t i (σA i))
    else if j ∈ A then
      if j ∈ X₁ then some (π.send t j (σB j)) else some (π.send t j (σA j))
    else none
  let inboxB (t : ℕ) (σA σB : Fin n → State) (i : Fin n) : Fin n → Option Msg := fun port =>
    let j := (P i).symm port
    if j = i then some (π.send t i (σB i))
    else if j ∈ Bgrp then
      if j ∈ X₀ then some (π.send t j (σA j)) else some (π.send t j (σB j))
    else none
  let coupled : ℕ → (Fin n → State) × (Fin n → State) :=
    Nat.rec
      (fun i => π.init i (if i ∈ L ∪ X₀ ∪ M then 0 else 1),
       fun i => π.init i (if i ∈ M ∪ X₁ ∪ R then 1 else 0))
      fun t cur =>
        (fun i => π.update t i (cur.1 i) (inboxA t cur.1 cur.2 i),
         fun i => π.update t i (cur.2 i) (inboxB t cur.1 cur.2 i))
  let σA : ℕ → Fin n → State := fun t => (coupled t).1
  let σB : ℕ → Fin n → State := fun t => (coupled t).2
  -- Disjointness membership helpers.
  have hnot_R_of_A : ∀ j ∈ A, j ∉ R := fun j hj hjR => by
    simp only [A, Finset.mem_union] at hj
    rcases hj with ((h | h) | h) | h
    · exact Finset.disjoint_left.mp hdisj_LR h hjR
    · exact Finset.disjoint_left.mp hdisj_X₀R h hjR
    · exact Finset.disjoint_left.mp hdisj_MR h hjR
    · exact Finset.disjoint_left.mp hdisj_X₁R h hjR
  have hnot_L_of_B : ∀ j ∈ Bgrp, j ∉ L := fun j hj hjL => by
    simp only [Bgrp, Finset.mem_union] at hj
    rcases hj with ((h | h) | h) | h
    · exact Finset.disjoint_left.mp hdisj_LX₀ hjL h
    · exact Finset.disjoint_left.mp hdisj_LM hjL h
    · exact Finset.disjoint_left.mp hdisj_LX₁ hjL h
    · exact Finset.disjoint_left.mp hdisj_LR hjL h
  have hLX₀M_not_X₁ : ∀ j ∈ L ∪ X₀ ∪ M, j ∉ X₁ := fun j hj hj1 => by
    simp only [Finset.mem_union] at hj
    rcases hj with (h | h) | h
    · exact Finset.disjoint_left.mp hdisj_LX₁ h hj1
    · exact Finset.disjoint_left.mp hdisj_X₀X₁ h hj1
    · exact Finset.disjoint_left.mp hdisj_MX₁ h hj1
  have hMX₁R_not_X₀ : ∀ j ∈ M ∪ X₁ ∪ R, j ∉ X₀ := fun j hj hj0 => by
    simp only [Finset.mem_union] at hj
    rcases hj with (h | h) | h
    · exact Finset.disjoint_left.mp hdisj_X₀M hj0 h
    · exact Finset.disjoint_left.mp hdisj_X₀X₁ hj0 h
    · exact Finset.disjoint_left.mp hdisj_X₀R hj0 h
  have hLX₀_not_M : ∀ j ∈ L ∪ X₀, j ∉ M := fun j hj hjM => by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.disjoint_left.mp hdisj_LM h hjM
    · exact Finset.disjoint_left.mp hdisj_X₀M h hjM
  have hX₁R_not_M : ∀ j ∈ X₁ ∪ R, j ∉ M := fun j hj hjM => by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.disjoint_left.mp hdisj_MX₁ hjM h
    · exact Finset.disjoint_left.mp hdisj_MR hjM h
  have hLX₀_not_X₁R : ∀ j ∈ L ∪ X₀, j ∉ X₁ ∪ R := fun j hj1 hj2 => by
    rcases Finset.mem_union.mp hj1 with h1 | h1 <;> rcases Finset.mem_union.mp hj2 with h2 | h2
    · exact Finset.disjoint_left.mp hdisj_LX₁ h1 h2
    · exact Finset.disjoint_left.mp hdisj_LR h1 h2
    · exact Finset.disjoint_left.mp hdisj_X₀X₁ h1 h2
    · exact Finset.disjoint_left.mp hdisj_X₀R h1 h2
  -- Scenario 1: faulty `X₁`, all honest inputs `0`, `G₁` connects `A` internally and `R` to `Bgrp`.
  let G₁ : DynamicGraph n :=
    DynamicGraph.ofAdj (fun _ u v => u ≠ v ∧ if v ∈ A then u ∈ A else u ∈ Bgrp)
      (fun _ _ h => h.1 rfl)
  have hG₁ : SatisfiesDynaDegree G₁ X₁ T D := by
    refine ⟨hT, hD_le, fun t v _ => ?_⟩
    by_cases hv : v ∈ A
    · have hsub : A.erase v ⊆ G₁.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₁.mem_aggInNeighbors, G₁, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp [hv, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv] at hle; omega
    · have hvB : v ∈ Bgrp := by
        rcases hcover v with h | h | h | h | h
        · exact (hv (by simp [A, h])).elim
        · exact (hv (by simp [A, h])).elim
        · exact (hv (by simp [A, h])).elim
        · exact (hv (by simp [A, h])).elim
        · simp [Bgrp, h]
      have hsub : Bgrp.erase v ⊆ G₁.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₁.mem_aggInNeighbors, G₁, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp [hv, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvB] at hle; omega
  let byz₁ : ByzantineStrategy n Msg := fun t j _ => some (π.send t j (σB t j))
  have hsc1 : ∀ t, ∀ i ∈ L ∪ X₀ ∪ M,
      π.byzState X₁ byz₁ G₁ P (fun _ => 0) t i = σA t i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      rw [SyncProtocol.byzState_zero]
      change π.init i 0 = π.init i (if i ∈ L ∪ X₀ ∪ M then 0 else 1)
      simp only [hi, ↓reduceIte]
    | succ t ih =>
      intro i hi
      simp only [SyncProtocol.byzState_succ]
      change π.update t i (π.byzState X₁ byz₁ G₁ P (fun _ => 0) t i) _ =
        π.update t i (σA t i) (inboxA t (σA t) (σB t) i)
      rw [ih i hi]
      congr 1
      have hiA : i ∈ A := Finset.mem_union_left X₁ hi
      funext port
      set j := (P i).symm port
      have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
      rw [hport]
      by_cases hji : j = i
      · rw [hji, π.byzInbox_self, ih i hi]
        simp only [inboxA, Equiv.symm_apply_apply, ↓reduceIte]
      · by_cases hjA : j ∈ A
        · have hadj : G₁.adj t j i := by
            simp only [G₁, DynamicGraph.adj_ofAdj]
            exact ⟨hji, by simp only [hiA, ↓reduceIte, hjA]⟩
          by_cases hj1 : j ∈ X₁
          · rw [π.byzInbox_of_byz_adj X₁ byz₁ G₁ P t _ hj1 hadj]
            simp only [byz₁, inboxA, Equiv.symm_apply_apply, hji, hjA, hj1, ↓reduceIte]
          · have hjL : j ∈ L ∪ X₀ ∪ M := (Finset.mem_union.mp hjA).resolve_right hj1
            rw [π.byzInbox_of_honest_adj X₁ byz₁ G₁ P t _ hj1 hadj, ih j hjL]
            simp only [inboxA, Equiv.symm_apply_apply, hji, hjA, hj1, ↓reduceIte]
        · have hne : (P i).symm (P i j) ≠ i := by simpa using hji
          have hnadj : ¬ G₁.adj t ((P i).symm (P i j)) i := by
            simp only [G₁, DynamicGraph.adj_ofAdj, Equiv.symm_apply_apply, hiA, ↓reduceIte]
            intro h; exact hjA h.2
          rw [π.byzInbox_of_not_adj X₁ byz₁ G₁ P t _ hne hnadj]
          simp only [inboxA, Equiv.symm_apply_apply, hji, hjA, ↓reduceIte]
  -- Scenario 2: faulty `X₀`, all honest inputs `1`, `G₂` connects `Bgrp` internally and `L` to `A`.
  let G₂ : DynamicGraph n :=
    DynamicGraph.ofAdj (fun _ u v => u ≠ v ∧ if v ∈ Bgrp then u ∈ Bgrp else u ∈ A)
      (fun _ _ h => h.1 rfl)
  have hG₂ : SatisfiesDynaDegree G₂ X₀ T D := by
    refine ⟨hT, hD_le, fun t v _ => ?_⟩
    by_cases hv : v ∈ Bgrp
    · have hsub : Bgrp.erase v ⊆ G₂.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₂.mem_aggInNeighbors, G₂, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp [hv, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv] at hle; omega
    · have hvA : v ∈ A := by
        rcases hcover v with h | h | h | h | h
        · simp [A, h]
        · exact (hv (by simp [Bgrp, h])).elim
        · exact (hv (by simp [Bgrp, h])).elim
        · exact (hv (by simp [Bgrp, h])).elim
        · exact (hv (by simp [Bgrp, h])).elim
      have hsub : A.erase v ⊆ G₂.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₂.mem_aggInNeighbors, G₂, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp [hv, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvA] at hle; omega
  let byz₂ : ByzantineStrategy n Msg := fun t j _ => some (π.send t j (σA t j))
  have hsc2 : ∀ t, ∀ i ∈ M ∪ X₁ ∪ R,
      π.byzState X₀ byz₂ G₂ P (fun _ => 1) t i = σB t i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      rw [SyncProtocol.byzState_zero]
      change π.init i 1 = π.init i (if i ∈ M ∪ X₁ ∪ R then 1 else 0)
      simp only [hi, ↓reduceIte]
    | succ t ih =>
      intro i hi
      simp only [SyncProtocol.byzState_succ]
      change π.update t i (π.byzState X₀ byz₂ G₂ P (fun _ => 1) t i) _ =
        π.update t i (σB t i) (inboxB t (σA t) (σB t) i)
      rw [ih i hi]
      congr 1
      have hiB : i ∈ Bgrp := by
        simp only [Finset.mem_union] at hi
        rcases hi with (h | h) | h <;> simp [Bgrp, h]
      funext port
      set j := (P i).symm port
      have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
      rw [hport]
      by_cases hji : j = i
      · rw [hji, π.byzInbox_self, ih i hi]
        simp only [inboxB, Equiv.symm_apply_apply, ↓reduceIte]
      · by_cases hjB : j ∈ Bgrp
        · have hadj : G₂.adj t j i := by
            simp only [G₂, DynamicGraph.adj_ofAdj]
            exact ⟨hji, by simp only [hiB, ↓reduceIte, hjB]⟩
          by_cases hj0 : j ∈ X₀
          · rw [π.byzInbox_of_byz_adj X₀ byz₂ G₂ P t _ hj0 hadj]
            simp only [byz₂, inboxB, Equiv.symm_apply_apply, hji, hjB, hj0, ↓reduceIte]
          · have hjM : j ∈ M ∪ X₁ ∪ R := by
              simp only [Bgrp, Finset.mem_union] at hjB ⊢
              rcases hjB with ((h | h) | h) | h
              · exact (hj0 h).elim
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            rw [π.byzInbox_of_honest_adj X₀ byz₂ G₂ P t _ hj0 hadj, ih j hjM]
            simp only [inboxB, Equiv.symm_apply_apply, hji, hjB, hj0, ↓reduceIte]
        · have hne : (P i).symm (P i j) ≠ i := by simpa using hji
          have hnadj : ¬ G₂.adj t ((P i).symm (P i j)) i := by
            simp only [G₂, DynamicGraph.adj_ofAdj, Equiv.symm_apply_apply, hiB, ↓reduceIte]
            intro h; exact hjB h.2
          rw [π.byzInbox_of_not_adj X₀ byz₂ G₂ P t _ hne hnadj]
          simp only [inboxB, Equiv.symm_apply_apply, hji, hjB, ↓reduceIte]
  -- Scenario 3: faulty `M`, inputs `0` on `L ∪ X₀`, `1` on `X₁ ∪ R`, `M` equivocates!
  let G₃ : DynamicGraph n :=
    DynamicGraph.ofAdj (fun _ u v => u ≠ v ∧ if v ∈ L ∪ X₀ then u ∈ A else u ∈ Bgrp)
      (fun _ _ h => h.1 rfl)
  have hG₃ : SatisfiesDynaDegree G₃ M T D := by
    refine ⟨hT, hD_le, fun t v hvM => ?_⟩
    by_cases hv : v ∈ L ∪ X₀
    · have hvA : v ∈ A := by
        rcases Finset.mem_union.mp hv with h | h <;> simp [A, h]
      have hsub : A.erase v ⊆ G₃.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₃.mem_aggInNeighbors, G₃, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp only [hv, ↓reduceIte, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvA] at hle; omega
    · have hvB : v ∈ Bgrp := by
        rcases hcover v with h | h | h | h | h
        · exact (hv (Finset.mem_union_left _ h)).elim
        · exact (hv (Finset.mem_union_right _ h)).elim
        · exact (hvM h).elim
        · simp [Bgrp, h]
        · simp [Bgrp, h]
      have hsub : Bgrp.erase v ⊆ G₃.aggInNeighbors T t v := by
        intro u hu; rw [Finset.mem_erase] at hu
        simp only [G₃.mem_aggInNeighbors, G₃, DynamicGraph.adj_ofAdj]
        exact ⟨t, le_rfl, by omega, hu.1, by simp only [hv, ↓reduceIte, hu.2]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvB] at hle; omega
  let x₃ : Fin n → ℝ := fun i => if i ∈ L ∪ X₀ then 0 else 1
  let byz₃ : ByzantineStrategy n Msg := fun t j i =>
    if i ∈ L ∪ X₀ then some (π.send t j (σA t j)) else some (π.send t j (σB t j))
  have hsc3 : ∀ t,
      (∀ i ∈ L ∪ X₀, π.byzState M byz₃ G₃ P x₃ t i = σA t i) ∧
      (∀ i ∈ X₁ ∪ R, π.byzState M byz₃ G₃ P x₃ t i = σB t i) := by
    intro t
    induction t with
    | zero =>
      constructor
      · intro i hi
        have hi' : i ∈ L ∪ X₀ ∪ M := Finset.mem_union_left _ hi
        rw [SyncProtocol.byzState_zero]
        change π.init i (x₃ i) = π.init i (if i ∈ L ∪ X₀ ∪ M then 0 else 1)
        simp only [x₃, hi, hi', ↓reduceIte]
      · intro i hi
        have hnot : i ∉ L ∪ X₀ := fun h => hLX₀_not_X₁R i h hi
        have hi' : i ∈ M ∪ X₁ ∪ R := by
          rcases Finset.mem_union.mp hi with h | h <;> simp [h]
        rw [SyncProtocol.byzState_zero]
        change π.init i (x₃ i) = π.init i (if i ∈ M ∪ X₁ ∪ R then 1 else 0)
        simp only [x₃, hnot, hi', ↓reduceIte]
    | succ t ih =>
      obtain ⟨ihA, ihB⟩ := ih
      constructor
      · intro i hi
        simp only [SyncProtocol.byzState_succ]
        change π.update t i (π.byzState M byz₃ G₃ P x₃ t i) _ =
          π.update t i (σA t i) (inboxA t (σA t) (σB t) i)
        rw [ihA i hi]
        congr 1
        funext port
        set j := (P i).symm port
        have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
        rw [hport]
        by_cases hji : j = i
        · rw [hji, π.byzInbox_self, ihA i hi]
          simp only [inboxA, Equiv.symm_apply_apply, ↓reduceIte]
        · by_cases hjA : j ∈ A
          · have hadj : G₃.adj t j i := by
              simp only [G₃, DynamicGraph.adj_ofAdj]
              exact ⟨hji, by simp only [hi, ↓reduceIte, hjA]⟩
            by_cases hjM : j ∈ M
            · have hj1 : j ∉ X₁ := Finset.disjoint_left.mp hdisj_MX₁ hjM
              rw [π.byzInbox_of_byz_adj M byz₃ G₃ P t _ hjM hadj]
              simp only [byz₃, inboxA, Equiv.symm_apply_apply, hi, hji, hjA, hj1, ↓reduceIte]
            · rw [π.byzInbox_of_honest_adj M byz₃ G₃ P t _ hjM hadj]
              by_cases hj1 : j ∈ X₁
              · rw [ihB j (Finset.mem_union_left _ hj1)]
                simp only [inboxA, Equiv.symm_apply_apply, hji, hjA, hj1, ↓reduceIte]
              · have hjL : j ∈ L ∪ X₀ := by
                  simp only [A, Finset.mem_union] at hjA
                  rcases hjA with ((h | h) | h) | h
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ h
                  · exact (hjM h).elim
                  · exact (hj1 h).elim
                rw [ihA j hjL]
                simp only [inboxA, Equiv.symm_apply_apply, hji, hjA, hj1, ↓reduceIte]
          · have hne : (P i).symm (P i j) ≠ i := by simpa using hji
            have hnadj : ¬ G₃.adj t ((P i).symm (P i j)) i := by
              simp only [G₃, DynamicGraph.adj_ofAdj, Equiv.symm_apply_apply, hi, ↓reduceIte]
              intro h; exact hjA h.2
            rw [π.byzInbox_of_not_adj M byz₃ G₃ P t _ hne hnadj]
            simp only [inboxA, Equiv.symm_apply_apply, hji, hjA, ↓reduceIte]
      · intro i hi
        have hnot : i ∉ L ∪ X₀ := fun h => hLX₀_not_X₁R i h hi
        simp only [SyncProtocol.byzState_succ]
        change π.update t i (π.byzState M byz₃ G₃ P x₃ t i) _ =
          π.update t i (σB t i) (inboxB t (σA t) (σB t) i)
        rw [ihB i hi]
        congr 1
        funext port
        set j := (P i).symm port
        have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
        rw [hport]
        by_cases hji : j = i
        · rw [hji, π.byzInbox_self, ihB i hi]
          simp only [inboxB, Equiv.symm_apply_apply, ↓reduceIte]
        · by_cases hjB : j ∈ Bgrp
          · have hadj : G₃.adj t j i := by
              simp only [G₃, DynamicGraph.adj_ofAdj]
              exact ⟨hji, by simp only [hnot, ↓reduceIte, hjB]⟩
            by_cases hjM : j ∈ M
            · have hj0 : j ∉ X₀ := Finset.disjoint_right.mp hdisj_X₀M hjM
              rw [π.byzInbox_of_byz_adj M byz₃ G₃ P t _ hjM hadj]
              simp only [byz₃, inboxB, Equiv.symm_apply_apply, hnot, hji, hjB, hj0, ↓reduceIte]
            · rw [π.byzInbox_of_honest_adj M byz₃ G₃ P t _ hjM hadj]
              by_cases hj0 : j ∈ X₀
              · rw [ihA j (Finset.mem_union_right _ hj0)]
                simp only [inboxB, Equiv.symm_apply_apply, hji, hjB, hj0, ↓reduceIte]
              · have hjR : j ∈ X₁ ∪ R := by
                  simp only [Bgrp, Finset.mem_union] at hjB
                  rcases hjB with ((h | h) | h) | h
                  · exact (hj0 h).elim
                  · exact (hjM h).elim
                  · exact Finset.mem_union_left _ h
                  · exact Finset.mem_union_right _ h
                rw [ihB j hjR]
                simp only [inboxB, Equiv.symm_apply_apply, hji, hjB, hj0, ↓reduceIte]
          · have hne : (P i).symm (P i j) ≠ i := by simpa using hji
            have hnadj : ¬ G₃.adj t ((P i).symm (P i j)) i := by
              simp only [G₃, DynamicGraph.adj_ofAdj, Equiv.symm_apply_apply, hnot, ↓reduceIte]
              intro h; exact hjB h.2
            rw [π.byzInbox_of_not_adj M byz₃ G₃ P t _ hne hnadj]
            simp only [inboxB, Equiv.symm_apply_apply, hji, hjB, ↓reduceIte]
  -- Derive contradiction between Validity in Scenarios 1 & 2 and `ε`-Agreement in Scenario 3.
  have hx₃ : ∀ k ∉ M, x₃ k ∈ Set.Icc (0 : ℝ) 1 := fun k _ => by
    simp only [x₃]; split_ifs <;> norm_num
  obtain ⟨t₀, v₀, hv₀⟩ := hsol.termination M hM byz₃ G₃ hG₃ x₃ hx₃ u₀ (hLX₀_not_M u₀ hu₀)
  obtain ⟨t₁, v₁, hv₁⟩ := hsol.termination M hM byz₃ G₃ hG₃ x₃ hx₃ u₁ (hX₁R_not_M u₁ hu₁)
  have hu₀_sc1 : π.output (π.byzState X₁ byz₁ G₁ P (fun _ => 0) t₀ u₀) = some v₀ := by
    rw [hsc1 t₀ u₀ (Finset.mem_union_left _ hu₀), ← (hsc3 t₀).1 u₀ hu₀]; exact hv₀
  have hu₁_sc2 : π.output (π.byzState X₀ byz₂ G₂ P (fun _ => 1) t₁ u₁) = some v₁ := by
    have hu₁M : u₁ ∈ M ∪ X₁ ∪ R := by rcases Finset.mem_union.mp hu₁ with h | h <;> simp [h]
    rw [hsc2 t₁ u₁ hu₁M, ← (hsc3 t₁).2 u₁ hu₁]; exact hv₁
  have hv₀_eq : v₀ = 0 := by
    have h := hsol.validity X₁ hX₁ byz₁ G₁ hG₁ (fun _ => 0) 0 0
      (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      u₀ (hLX₀M_not_X₁ u₀ (Finset.mem_union_left _ hu₀)) t₀ v₀ hu₀_sc1
    linarith [h.1, h.2]
  have hv₁_eq : v₁ = 1 := by
    have hu₁M : u₁ ∈ M ∪ X₁ ∪ R := by rcases Finset.mem_union.mp hu₁ with h | h <;> simp [h]
    have h := hsol.validity X₀ hX₀ byz₂ G₂ hG₂ (fun _ => 1) 1 1
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => ⟨le_rfl, le_rfl⟩)
      u₁ (hMX₁R_not_X₀ u₁ hu₁M) t₁ v₁ hu₁_sc2
    linarith [h.1, h.2]
  have hagr := hsol.agreement M hM byz₃ G₃ hG₃ x₃ hx₃ u₀ (hLX₀_not_M u₀ hu₀)
    u₁ (hX₁R_not_M u₁ hu₁) t₀ t₁ v₀ v₁ hv₀ hv₁
  rw [hv₀_eq, hv₁_eq] at hagr
  norm_num at hagr
  linarith

/-- **Theorem 10, Part 1 (`main.tex:951-1011`)**: deterministic Byzantine `ε`-approximate
consensus is impossible under `(1, ⌊(n + 3f) / 2⌋ - 1)`-dynaDegree for all `n ≥ 2`, `n ≥ 3f + 1`,
and `ε < 1`. -/
theorem byz_approx_impossibility_degree {n f : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (hnf : 3 * f + 1 ≤ n) {ε : ℝ} (hε : ε < 1)
    (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n) :
    ¬ π.SolvesByzApproxConsensus P f 1 ((n + 3 * f) / 2 - 1) ε := by
  by_cases hf0 : f = 0
  · subst hf0
    intro hsol
    apply crash_approx_impossibility_degree hn hε π P
    have hsub : ∀ (C : CrashPattern n ∅) (G : DynamicGraph n) (x : Fin n → ℝ) t,
        π.crashState ∅ C G P x t = π.byzState ∅ (fun _ _ _ => none) G P x t := by
      intro C G x t
      induction t with
      | zero => funext i; simp
      | succ t ih =>
        funext i
        rw [π.crashState_succ_of_alive _ _ _ _ _ t (C.honest_aliveAt t (by simp)),
          SyncProtocol.byzState_succ, ih]
        congr 1
        funext port
        set j := (P i).symm port
        have hport : port = P i j := (Equiv.apply_symm_apply (P i) port).symm
        rw [hport]
        by_cases hji : j = i
        · rw [hji, π.crashInbox_self, π.byzInbox_self]
        · by_cases hadj : G.adj t j i
          · rw [π.crashInbox_of_adj ∅ C G P t _ hadj (C.honest_transmits t (by simp) i),
              π.byzInbox_of_honest_adj ∅ _ G P t _ (by simp) hadj]
          · have hne : (P i).symm (P i j) ≠ i := by simpa using hji
            rw [π.crashInbox_of_not_deliver ∅ C G P t _ hne (by simp [hadj]),
              π.byzInbox_of_not_adj ∅ _ G P t _ hne (by simpa using hadj)]
    refine ⟨?_, ?_, ?_⟩
    · intro B hB C G hG x hx i hi
      have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
      subst hBe; simp only [hsub C G x]
      exact hsol.termination ∅ (by simp) (fun _ _ _ => none) G (by simpa using hG) x
        (fun k _ => hx k) i hi
    · intro B hB C G hG x lo hi hx hIcc i hiB t v hv
      have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
      subst hBe; rw [hsub C G x] at hv
      exact hsol.validity ∅ (by simp) (fun _ _ _ => none) G (by simpa using hG) x lo hi
        (fun k _ => hx k) (fun k _ => hIcc k) i hiB t v hv
    · intro B hB C G hG x hx i hi j hj t₁ t₂ v₁ v₂ hv₁ hv₂
      have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
      subst hBe; rw [hsub C G x] at hv₁ hv₂
      exact hsol.agreement ∅ (by simp) (fun _ _ _ => none) G (by simpa using hG) x
        (fun k _ => hx k) i hi j hj t₁ t₂ v₁ v₂ hv₁ hv₂
  · have hf : 1 ≤ f := by omega
    let s := (n + 3 * f) / 2
    let a := n - s
    let b := min (a + f) s
    let c := min (a + 2 * f) s
    have hlt_sn : s < n := by omega
    have ha_lt_s : a < s := by omega
    let L : Finset (Fin n) := Finset.univ.filter fun i => 0 ≤ i.1 ∧ i.1 < a
    let X₀ : Finset (Fin n) := Finset.univ.filter fun i => a ≤ i.1 ∧ i.1 < b
    let M : Finset (Fin n) := Finset.univ.filter fun i => b ≤ i.1 ∧ i.1 < c
    let X₁ : Finset (Fin n) := Finset.univ.filter fun i => c ≤ i.1 ∧ i.1 < s
    let R : Finset (Fin n) := Finset.univ.filter fun i => s ≤ i.1 ∧ i.1 < n
    have hA_eq : L ∪ X₀ ∪ M ∪ X₁ = Finset.univ.filter fun i : Fin n => 0 ≤ i.1 ∧ i.1 < s := by
      ext i; simp only [L, X₀, M, X₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    have hB_eq : X₀ ∪ M ∪ X₁ ∪ R = Finset.univ.filter fun i : Fin n => a ≤ i.1 ∧ i.1 < n := by
      ext i; simp only [X₀, M, X₁, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    refine byz_equivocation_impossibility le_rfl hε π P L X₀ M X₁ R
      (by rw [card_fin_interval (by omega) (by omega)]; omega)
      (by rw [card_fin_interval (by omega) (by omega)]; omega)
      (by rw [card_fin_interval (by omega) (by omega)]; omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
      (fun i => by
        simp only [L, X₀, M, X₁, R, Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.2; omega)
      (by rw [hA_eq, card_fin_interval (Nat.zero_le s) (by omega)]; omega)
      (by rw [hB_eq, card_fin_interval (by omega) le_rfl]; omega)
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      (Finset.mem_union_left _
        (by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega))
      (Finset.mem_union_right _
        (by simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega))

/-- **Classic Byzantine `n ≤ 3f` impossibility (footnote `main.tex:951`)**: when `2 ≤ n ≤ 3f` and
`ε < 1`, deterministic Byzantine `ε`-approximate consensus is impossible for EVERY `T ≥ 1` even on
the complete graph `(T, n - 1)`-dynaDegree. -/
theorem byz_approx_impossibility_three_f {n f T : ℕ} {State Msg : Type*} (hn : 2 ≤ n)
    (hnf : n ≤ 3 * f) (hT : 1 ≤ T) {ε : ℝ} (hε : ε < 1)
    (π : SyncProtocol n ℝ State Msg) (P : PortNumbering n) :
    ¬ π.SolvesByzApproxConsensus P f T (n - 1) ε := by
  have hf : 1 ≤ f := by omega
  let c₁ := min f (n - 1)
  let c₂ := min (2 * f) (n - 1)
  let X₀ : Finset (Fin n) := Finset.univ.filter fun i => 0 ≤ i.1 ∧ i.1 < c₁
  let M : Finset (Fin n) := Finset.univ.filter fun i => c₁ ≤ i.1 ∧ i.1 < c₂
  let X₁ : Finset (Fin n) := Finset.univ.filter fun i => c₂ ≤ i.1 ∧ i.1 < n
  have hU₁ : (∅ : Finset (Fin n)) ∪ X₀ ∪ M ∪ X₁ = Finset.univ := by
    ext i; simp only [X₀, M, X₁, Finset.empty_union, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; have := i.2; omega
  have hU₂ : X₀ ∪ M ∪ X₁ ∪ ∅ = Finset.univ := by
    ext i; simp only [X₀, M, X₁, Finset.union_empty, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; have := i.2; omega
  refine byz_equivocation_impossibility hT hε π P ∅ X₀ M X₁ ∅
    (by rw [card_fin_interval (Nat.zero_le c₁) (by omega)]; omega)
    (by rw [card_fin_interval (by omega) (by omega)]; omega)
    (by rw [card_fin_interval (by omega) le_rfl]; omega)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (Finset.disjoint_empty_right _)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (fun i => by
      simp only [X₀, M, X₁, Finset.notMem_empty, false_or, or_false, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have := i.2; omega)
    (by rw [hU₁, Finset.card_univ, Fintype.card_fin]; omega)
    (by rw [hU₂, Finset.card_univ, Fintype.card_fin]; omega)
    ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    (Finset.mem_union_right _
      (by simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega))
    (Finset.mem_union_left _
      (by simp only [X₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega))

end Papers.arxiv_2405_03017
