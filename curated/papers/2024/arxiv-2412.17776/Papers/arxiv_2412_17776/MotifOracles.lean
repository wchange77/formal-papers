module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2412_17776.MotifTree

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity Oracles for `k`-Path and `k`-Clique (`arXiv:2412.17776`, Theorems 4 & 5)

This module instantiates the general motif sampling tree framework from `MotifTree.lean` to
directed/undirected simple `k`-paths and undirected `k`-cliques, proving the space, query-time,
and preprocessing-time asymptotics under `f = o(log k)` (`main.tex:907-968`), Theorem 4
(`thm:k-path`), and Theorem 5 (`thm:k-clique`) from Bilò, Choudhary, Cohen, Friedrich, and
Schirneck (`arXiv:2412.17776`).

## Main definitions

* `Papers.arxiv_2412_17776.IsSimpleDirectedKPath`, `directedKPathMotifs`: directed simple
  `k`-edge paths and their edge-set motif family.
* `Papers.arxiv_2412_17776.IsSimpleUndirectedKPath`, `undirectedKPathMotifs`: undirected
  simple `k`-edge paths and their edge-set motif family.
* `Papers.arxiv_2412_17776.cliqueEdges`, `undirectedKCliqueMotifs`: edge sets of `k`-cliques
  (`SimpleGraph.IsNClique`) in an undirected graph.
* `Papers.arxiv_2412_17776.motifPreprocCalls`, `motifSpaceBound`, `motifQueryTimeBound`:
  concrete preprocessing call count, space bound, and query-time bound of the motif oracle.

## Main results

* `Papers.arxiv_2412_17776.thm_k_path`: Theorem 4 (`thm:k-path`, directed and undirected).
* `Papers.arxiv_2412_17776.thm_k_clique`: Theorem 5 (`thm:k-clique`).
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval Asymptotics
open Cslib.Probability.PMF Filter

/-! ### Concrete motif families: directed `k`-paths, undirected `k`-paths, `k`-cliques -/

/-- A simple directed `k`-path in a digraph `G` is an injective sequence of `k + 1` vertices
whose consecutive pairs form directed edges of `G`. -/
@[expose] def IsSimpleDirectedKPath {V : Type*} (G : Digraph V) (k : ℕ)
    (v : Fin (k + 1) → V) : Prop :=
  Function.Injective v ∧ ∀ i : Fin k, G.Adj (v i.castSucc) (v i.succ)

/-- Directed edge set of a sequence `v : Fin (k + 1) → V`. -/
@[expose] def pathDirectedEdges {V : Type*} [DecidableEq V] {k : ℕ}
    (v : Fin (k + 1) → V) : Finset (V × V) :=
  Finset.univ.image fun i : Fin k ↦ (v i.castSucc, v i.succ)

/-- Every simple directed `k`-path has exactly `k` distinct directed edges. -/
theorem pathDirectedEdges_card {V : Type*} [DecidableEq V] {k : ℕ}
    {v : Fin (k + 1) → V} (hinj : Function.Injective v) :
    (pathDirectedEdges v).card = k := by
  unfold pathDirectedEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j heq
    have h1 : v i.castSucc = v j.castSucc := congrArg Prod.fst heq
    exact Fin.castSucc_injective k (hinj h1)

/-- Finite directed edge set of a `Digraph V`. -/
noncomputable def digraphEdgeFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e ↦ G.Adj e.1 e.2

/-- Motif family of edge sets of all simple directed `k`-paths in `G`. -/
noncomputable def directedKPathMotifs {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (k : ℕ) : Finset (Finset (V × V)) := by
  classical
  exact (Finset.univ.filter fun v : Fin (k + 1) → V ↦ IsSimpleDirectedKPath G k v).image
    pathDirectedEdges

theorem directedKPathMotifs_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (k : ℕ) :
    (∀ P ∈ directedKPathMotifs G k, P ⊆ digraphEdgeFinset G ∧ P.card = k) ∧
    (∀ F : Finset (V × V),
      (∃ P ∈ directedKPathMotifs G k, P ⊆ digraphEdgeFinset G \ F) ↔
        ∃ v : Fin (k + 1) → V, IsSimpleDirectedKPath G k v ∧
          ∀ i : Fin k, (v i.castSucc, v i.succ) ∉ F) := by
  classical
  constructor
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨v, hv, rfl⟩
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨?_, pathDirectedEdges_card hv'.1⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp [digraphEdgeFinset, hv'.2 i]
  · intro F
    constructor
    · rintro ⟨P, hPM, hPsub⟩
      rcases Finset.mem_image.mp hPM with ⟨v, hv, rfl⟩
      refine ⟨v, (Finset.mem_filter.mp hv).2, fun i ↦ ?_⟩
      have hmem : (v i.castSucc, v i.succ) ∈ pathDirectedEdges v :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.mem_sdiff.mp (hPsub hmem)).2
    · rintro ⟨v, hv, havoid⟩
      refine ⟨pathDirectedEdges v, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨by simp [digraphEdgeFinset, hv.2 i], havoid i⟩

/-- A simple undirected `k`-path in a `SimpleGraph V`. -/
@[expose] def IsSimpleUndirectedKPath {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (v : Fin (k + 1) → V) : Prop :=
  Function.Injective v ∧ ∀ i : Fin k, G.Adj (v i.castSucc) (v i.succ)

/-- Undirected edge set of a sequence `v : Fin (k + 1) → V`. -/
@[expose] def pathUndirectedEdges {V : Type*} [DecidableEq V] {k : ℕ}
    (v : Fin (k + 1) → V) : Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin k ↦ s(v i.castSucc, v i.succ)

/-- Every simple undirected `k`-path has exactly `k` distinct undirected edges. -/
theorem pathUndirectedEdges_card {V : Type*} [DecidableEq V] {k : ℕ}
    {v : Fin (k + 1) → V} (hinj : Function.Injective v) :
    (pathUndirectedEdges v).card = k := by
  unfold pathUndirectedEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective k (hinj h1)
    · have hi1 : i.val = j.val + 1 := congrArg Fin.val (hinj h1)
      have hi2 : i.val + 1 = j.val := congrArg Fin.val (hinj h2)
      omega

/-- Motif family of edge sets of all simple undirected `k`-paths in `G`. -/
noncomputable def undirectedKPathMotifs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact (Finset.univ.filter fun v : Fin (k + 1) → V ↦ IsSimpleUndirectedKPath G k v).image
    pathUndirectedEdges

theorem undirectedKPathMotifs_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    let E_G : Finset (Sym2 V) := by classical exact G.edgeFinset
    (∀ P ∈ undirectedKPathMotifs G k, P ⊆ E_G ∧ P.card = k) ∧
    (∀ F : Finset (Sym2 V),
      (∃ P ∈ undirectedKPathMotifs G k, P ⊆ E_G \ F) ↔
        ∃ v : Fin (k + 1) → V,
          IsSimpleUndirectedKPath (G.deleteEdges (F : Set (Sym2 V))) k v) := by
  classical
  intro E_G
  constructor
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨v, hv, rfl⟩
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨?_, pathUndirectedEdges_card hv'.1⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp [E_G, SimpleGraph.mem_edgeFinset, hv'.2 i]
  · intro F
    constructor
    · rintro ⟨P, hPM, hPsub⟩
      rcases Finset.mem_image.mp hPM with ⟨v, hv, rfl⟩
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨v, hv'.1, fun i ↦ ?_⟩
      have hmem : s(v i.castSucc, v i.succ) ∈ pathUndirectedEdges v :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact SimpleGraph.deleteEdges_adj.mpr ⟨hv'.2 i, (Finset.mem_sdiff.mp (hPsub hmem)).2⟩
    · rintro ⟨v, hinj, hadj⟩
      have hvG : IsSimpleUndirectedKPath G k v :=
        ⟨hinj, fun i ↦ (SimpleGraph.deleteEdges_adj.mp (hadj i)).1⟩
      refine ⟨pathUndirectedEdges v, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvG⟩, rfl⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hdel := SimpleGraph.deleteEdges_adj.mp (hadj i)
        exact Finset.mem_sdiff.mpr ⟨by simp [E_G, SimpleGraph.mem_edgeFinset, hdel.1], hdel.2⟩

/-- Edge set of a vertex subset `S : Finset V`: all unordered pairs of distinct vertices in `S`. -/
@[expose] def cliqueEdges {V : Type*} [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (fun e ↦ ¬ e.IsDiag)

/-- The complete graph on `S` has exactly `S.card.choose 2` edges. -/
theorem cliqueEdges_card {V : Type*} [DecidableEq V] (S : Finset V) :
    (cliqueEdges S).card = S.card.choose 2 := by
  unfold cliqueEdges
  have hbij : (S.sym2.filter fun e ↦ ¬ e.IsDiag).card = (S.powersetCard 2).card := by
    apply Finset.card_bij (fun e _ ↦ Sym2.toFinset e)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_sym2_iff] at he
      cases e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with hxa | hxb
          · rw [hxa]; exact he.1 a (Sym2.mem_mk_left a b)
          · rw [hxb]; exact he.1 b (Sym2.mem_mk_right a b)
        · have hpair : Sym2.toFinset s(a, b) = ({a, b} : Finset V) := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [hpair, Finset.card_pair hab]
    · intro e₁ he₁ e₂ he₂ hEq
      cases e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        cases e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : Sym2.toFinset s(a₁, b₁) = {a₁, b₁} := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          have h2 : Sym2.toFinset s(a₂, b₂) = {a₂, b₂} := by
            ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
          rw [h1, h2] at hEq
          have ha1 : a₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
          have hb1 : b₁ ∈ ({a₂, b₂} : Finset V) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          have ha2 : a₂ ∈ ({a₁, b₁} : Finset V) := hEq.symm ▸ Finset.mem_insert_self a₂ {b₂}
          have hb2 : b₂ ∈ ({a₁, b₁} : Finset V) :=
            hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1 ha2 hb2
          rw [Sym2.eq_iff]
          rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
          · left; exact ⟨rfl, by rcases hb2 with rfl | rfl <;> rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, by rcases ha2 with rfl | rfl <;> rfl⟩
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases Finset.card_eq_two.mp hT.2 with ⟨a, b, hab, rfl⟩
      refine ⟨s(a, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
        refine ⟨fun x hx ↦ ?_, hab⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with hxa | hxb
        · rw [hxa]; exact hT.1 (Finset.mem_insert_self a {b})
        · rw [hxb]; exact hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      · ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [hbij, Finset.card_powersetCard]

/-- Motif family of edge sets of all `k`-cliques in `G`. -/
noncomputable def undirectedKCliqueMotifs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact (Finset.univ.filter fun S : Finset V ↦ G.IsNClique k S).image cliqueEdges

theorem undirectedKCliqueMotifs_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    let E_G : Finset (Sym2 V) := by classical exact G.edgeFinset
    (∀ P ∈ undirectedKCliqueMotifs G k, P ⊆ E_G ∧ P.card = k.choose 2) ∧
    (∀ F : Finset (Sym2 V),
      (∃ P ∈ undirectedKCliqueMotifs G k, P ⊆ E_G \ F) ↔
        ∃ S : Finset V, (G.deleteEdges (F : Set (Sym2 V))).IsNClique k S) := by
  classical
  intro E_G
  constructor
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
    have hclq := (Finset.mem_filter.mp hS).2
    refine ⟨?_, by rw [cliqueEdges_card, hclq.2]⟩
    intro e he
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_sym2_iff] at he
    cases e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.2
      have ha : a ∈ S := he.1 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := he.1 b (Sym2.mem_mk_right a b)
      simp [E_G, SimpleGraph.mem_edgeFinset, hclq.1 ha hb hab]
  · intro F
    constructor
    · rintro ⟨P, hPM, hPsub⟩
      rcases Finset.mem_image.mp hPM with ⟨S, hS, rfl⟩
      have hclq := (Finset.mem_filter.mp hS).2
      refine ⟨S, fun a ha b hb hab ↦ ?_, hclq.2⟩
      have hmem : s(a, b) ∈ cliqueEdges S := by
        simp only [cliqueEdges, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
        refine ⟨fun x hx ↦ ?_, hab⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      exact SimpleGraph.deleteEdges_adj.mpr ⟨hclq.1 ha hb hab, (Finset.mem_sdiff.mp (hPsub hmem)).2⟩
    · rintro ⟨S, hclq⟩
      have hclqG : G.IsNClique k S :=
        ⟨fun a ha b hb hab ↦ (SimpleGraph.deleteEdges_adj.mp (hclq.1 ha hb hab)).1, hclq.2⟩
      refine ⟨cliqueEdges S, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclqG⟩, rfl⟩
      · intro e he
        simp only [cliqueEdges, Finset.mem_filter, Finset.mem_sym2_iff] at he
        cases e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.2
          have hdel := SimpleGraph.deleteEdges_adj.mp
            (hclq.1 (he.1 a (Sym2.mem_mk_left a b)) (he.1 b (Sym2.mem_mk_right a b)) hab)
          exact Finset.mem_sdiff.mpr ⟨by simp [E_G, SimpleGraph.mem_edgeFinset, hdel.1], hdel.2⟩

/-! ### Concrete space, query-time, and preprocessing-call bounds (`main.tex:921-962`) -/

/-- Exact total number of calls to the static motif solver across all `K` trees and all
`h + 1` depths (`main.tex:958-961`). -/
noncomputable def motifPreprocCalls (c : ℝ) (n k f : ℕ) : ℕ :=
  motifNumTrees c n k f *
    ∑ r ∈ Finset.range (motifHeight k f + 1),
      (motifAlpha k f) ^ r *
        motifRounds (motifAlpha k f) f (motifHeight k f - r) (motifHeight k f)

/-- Concrete space bound of the motif sensitivity oracle: storing up to `k` edges per motif
discovered across all rounds (`main.tex:944-956`). -/
noncomputable def motifSpaceBound (c : ℝ) (n k f : ℕ) : ℕ :=
  motifPreprocCalls c n k f * k

/-- Concrete query-time bound `K * h * α * f + K * R_0 * f` (`main.tex:921`). -/
noncomputable def motifQueryTimeBound (c : ℝ) (n k f : ℕ) : ℕ :=
  motifNumTrees c n k f * motifHeight k f * motifAlpha k f * f +
    motifNumTrees c n k f * motifRounds (motifAlpha k f) f 0 (motifHeight k f) * f

/-- Concrete preprocessing time bound `motifPreprocCalls * T_sub`. -/
noncomputable def motifPreprocTimeBound (c : ℝ) (n k f : ℕ) (T_sub : ℝ) : ℝ :=
  (motifPreprocCalls c n k f : ℝ) * T_sub

/-! ### Asymptotics under `f = o(log k)` (`main.tex:909-962`) -/

/-- Sub-exponential `o(1)` exponent for the space and preprocessing bounds of the motif
oracle. -/
noncomputable def motifSpaceExp (k f : ℕ) : ℝ :=
  let h : ℝ := (motifHeight k f : ℝ)
  let L : ℝ := Real.log ((k : ℝ) / (f : ℝ))
  (h * Real.log 16 + (f : ℝ) * Real.log 4 +
    Real.log (Real.sqrt L + 7) + Real.log (Real.log h + 1)) / L

/-- Sub-exponential `o(1)` exponent for the query-time bound `4^f f^{2 - o(1)} k^{o(1)}`. -/
noncomputable def motifQueryExp (k f : ℕ) : ℝ :=
  let h : ℝ := (motifHeight k f : ℝ)
  let L : ℝ := Real.log ((k : ℝ) / (f : ℝ))
  (h * Real.log 8 + Real.sqrt ((f : ℝ) / L) * L +
    Real.log (Real.sqrt L + 7) + Real.log (Real.log h + 1)) / L

/-- Helper: if `k → ∞`, `f ≥ 1`, and `f = o(log k)`, then `log(k / f) → ∞`, `f = o(log(k / f))`,
and eventually `motifProb k f ≤ 1 / 2` and `3 * f ≤ k`. -/
theorem motif_asymptotic_regime {k f : ℕ → ℕ}
    (hf : ∀ t, 1 ≤ f t)
    (hk_top : Tendsto (fun t ↦ (k t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (k t : ℝ))) :
    Tendsto (fun t ↦ Real.log ((k t : ℝ) / (f t : ℝ))) atTop atTop ∧
    ((fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log ((k t : ℝ) / (f t : ℝ)))) ∧
    (∀ᶠ t in atTop,
      f t ≤ k t ∧
      Real.exp 1 ≤ (k t : ℝ) / (f t : ℝ) ∧
      ((motifProb (k t) (f t) : I) : ℝ) ≤ 1 / 2) := by
  have hlogk_top : Tendsto (fun t ↦ Real.log (k t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hk_top
  -- Eventually `f t ≤ log (k t)`, hence `log (f t) ≤ log (log (k t)) ≤ (1 / 2) * log (k t)`.
  have hf_le_logk : ∀ᶠ t in atTop, (f t : ℝ) ≤ Real.log (k t : ℝ) := by
    have h1 := hf_o.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1, hlogk_top.eventually_ge_atTop 1] with t ht hlt
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith), one_mul] at ht
    exact ht
  have hlog_half :
      ∀ᶠ t in atTop, (1 / 2 : ℝ) * Real.log (k t : ℝ) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) := by
    have hlogx : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsmall := (hlogx.comp hlogk_top).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hf_le_logk, hlogk_top.eventually_ge_atTop 2, hsmall] with t hfl hlk hsm
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have hk_pos : (0 : ℝ) < (k t : ℝ) := by
      by_contra hle; push Not at hle
      have hk0 : (k t : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [hk0, Real.log_zero] at hlk; linarith
    rw [Real.log_div hk_pos.ne' hf_pos.ne']
    have hlogf_le : Real.log (f t : ℝ) ≤ Real.log (Real.log (k t : ℝ)) :=
      Real.log_le_log hf_pos hfl
    have hloglog_le : Real.log (Real.log (k t : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (k t : ℝ) := by
      have hdiv : Real.log (Real.log (k t : ℝ)) / Real.log (k t : ℝ) ≤ 1 / 2 := hsm
      rw [div_le_iff₀ (by linarith)] at hdiv
      linarith
    linarith
  have hL_top : Tendsto (fun t ↦ Real.log ((k t : ℝ) / (f t : ℝ))) atTop atTop := by
    have hhalf_top : Tendsto (fun t ↦ (1 / 2 : ℝ) * Real.log (k t : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hlogk_top
    exact tendsto_atTop_mono' atTop hlog_half hhalf_top
  have hf_oL : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log ((k t : ℝ) / (f t : ℝ))) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h1 := Asymptotics.isLittleO_iff.mp hf_o (show 0 < c / 2 by positivity)
    filter_upwards [h1, hlog_half, hlogk_top.eventually_ge_atTop 1] with t ht hhalf hlk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)] at ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ⟨hL_top, hf_oL, ?_⟩
  have hdiv0 : Tendsto (fun t ↦ (f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) :=
    hf_oL.tendsto_div_nhds_zero
  have hsqrt0 :
      Tendsto (fun t ↦ Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))))
        atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  have hsmall_sq := hsqrt0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hL_top.eventually_ge_atTop 32, hsmall_sq] with t hL32 hsq
  have hkf_ge : Real.exp 1 ≤ (k t : ℝ) / (f t : ℝ) := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) := by
      rw [Real.log_exp]; linarith
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have hkf_pos : (0 : ℝ) < (k t : ℝ) / (f t : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (k t : ℝ) / (f t : ℝ) = 0 := le_antisymm hle (by positivity)
      rw [h0, Real.log_zero] at hL32; linarith
    exact (Real.log_le_log_iff (Real.exp_pos 1) hkf_pos).mp h1
  have hfk_le : f t ≤ k t := by
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have h1 : (1 : ℝ) ≤ (k t : ℝ) / (f t : ℝ) :=
      le_trans (le_of_lt (Real.one_lt_exp_iff.mpr one_pos)) hkf_ge
    rw [one_le_div hf_pos] at h1
    exact_mod_cast h1
  refine ⟨hfk_le, hkf_ge, ?_⟩
  -- Show motifProb (k t) (f t) ≤ 1 / 2 via h ≤ L / 2, so L / h ≥ 2 > log 2.
  have hht_le : (motifHeight (k t) (f t) : ℝ) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) / 2 := by
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have hsqrt_le : Real.sqrt ((f t : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ))) ≤
        (1 / 4 : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ)) := by
      have hmul : Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) *
          Real.log ((k t : ℝ) / (f t : ℝ)) =
          Real.sqrt ((f t : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ))) := by
        rw [Real.sqrt_div (le_of_lt hf_pos), div_mul_eq_mul_div, Real.sqrt_mul (le_of_lt hf_pos)]
        have hsqne : Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.mpr (by linarith)).ne'
        rw [div_eq_iff hsqne, mul_assoc, Real.mul_self_sqrt (by linarith)]
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hsq (by linarith)
    exact (motifHeight_le (k t) (f t)).trans (max_le (by linarith) (by linarith))
  rw [motifProb_val_eq (hf t) hfk_le]
  have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
  have hk_pos : (0 : ℝ) < (k t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < k t)
  have hh_pos : (0 : ℝ) < (motifHeight (k t) (f t) : ℝ) := by
    have : 6 ≤ motifHeight (k t) (f t) := six_le_motifHeight (k t) (f t)
    exact_mod_cast (by omega : 0 < motifHeight (k t) (f t))
  rw [Real.rpow_def_of_pos (div_pos hf_pos hk_pos)]
  have hlog_neg : Real.log ((f t : ℝ) / (k t : ℝ)) = -Real.log ((k t : ℝ) / (f t : ℝ)) := by
    rw [Real.log_div hf_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hf_pos.ne']
    ring
  rw [hlog_neg]
  have hexp_le : -Real.log ((k t : ℝ) / (f t : ℝ)) * (1 / (motifHeight (k t) (f t) : ℝ)) ≤
      -Real.log 2 := by
    have hlog2_le2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
    have hdiv_ge2 : (2 : ℝ) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) / (motifHeight (k t) (f t) : ℝ) := by
      rw [le_div_iff₀ hh_pos]
      linarith
    have hmul_eq :
        -Real.log ((k t : ℝ) / (f t : ℝ)) * (1 / (motifHeight (k t) (f t) : ℝ)) =
          -(Real.log ((k t : ℝ) / (f t : ℝ)) / (motifHeight (k t) (f t) : ℝ)) := by ring
    rw [hmul_eq]
    linarith
  calc Real.exp (-Real.log ((k t : ℝ) / (f t : ℝ)) * (1 / (motifHeight (k t) (f t) : ℝ)))
      ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Both `motifSpaceExp` and `motifQueryExp` tend to `0` under `k → ∞`, `f = o(log k)`. -/
theorem tendsto_motifExps {k f : ℕ → ℕ}
    (hf : ∀ t, 1 ≤ f t)
    (hk_top : Tendsto (fun t ↦ (k t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (k t : ℝ))) :
    Tendsto (fun t ↦ motifSpaceExp (k t) (f t)) atTop (nhds 0) ∧
    Tendsto (fun t ↦ motifQueryExp (k t) (f t)) atTop (nhds 0) := by
  have ⟨hL_top, hf_oL, _⟩ := motif_asymptotic_regime hf hk_top hf_o
  have hdiv0 : Tendsto (fun t ↦ (f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) :=
    hf_oL.tendsto_div_nhds_zero
  have hsqrt0 :
      Tendsto (fun t ↦ Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))))
        atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  -- `h / L → 0` since `h ≤ √(f L) + 7` so `h / L ≤ √(f / L) + 7 / L → 0`.
  have hh_over_L :
      Tendsto (fun t ↦ (motifHeight (k t) (f t) : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ)))
        atTop (nhds 0) := by
    have hupper : Tendsto (fun t ↦
        Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) +
          7 / Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) := by
      have h7 : Tendsto (fun t ↦ (7 : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hL_top
      simpa [add_zero] using hsqrt0.add h7
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
      have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
      have hh_le : (motifHeight (k t) (f t) : ℝ) ≤
          Real.sqrt ((f t : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ))) + 7 :=
        (motifHeight_le (k t) (f t)).trans
          (max_le (by linarith [Real.sqrt_nonneg ((f t : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ)))])
            (by linarith))
      have hdiv_eq :
          Real.sqrt ((f t : ℝ) * Real.log ((k t : ℝ) / (f t : ℝ))) /
              Real.log ((k t : ℝ) / (f t : ℝ)) =
            Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) := by
        rw [Real.sqrt_div (le_of_lt hf_pos), Real.sqrt_mul (le_of_lt hf_pos)]
        have hsq : Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.mpr (by linarith)).ne'
        rw [div_eq_div_iff (by linarith) hsq, mul_assoc, Real.mul_self_sqrt (by linarith)]
      rw [← hdiv_eq, ← add_div]
      exact div_le_div_of_nonneg_right hh_le (by linarith)
  -- `log(√L + 7) / L → 0` and `log(log h + 1) / L → 0`.
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hterm_log1 :
      Tendsto (fun t ↦ Real.log (Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) + 7) /
        Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (hlog_div.comp hL_top)
    · filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
      have hnn := Real.sqrt_nonneg (Real.log ((k t : ℝ) / (f t : ℝ)))
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [hL_top.eventually_ge_atTop 64] with t hLt
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply Real.log_le_log (by linarith [Real.sqrt_nonneg (Real.log ((k t : ℝ) / (f t : ℝ)))])
      have hsq :
          Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) / 2 := by
        rw [Real.sqrt_le_iff]
        constructor <;> nlinarith
      linarith
  have hterm_log2 :
      Tendsto (fun t ↦ Real.log (Real.log (motifHeight (k t) (f t) : ℝ) + 1) /
        Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (hlog_div.comp hL_top)
    · filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
      have hh6 : (6 : ℝ) ≤ (motifHeight (k t) (f t) : ℝ) := by
        exact_mod_cast six_le_motifHeight (k t) (f t)
      have hlogh_nn : 0 ≤ Real.log (motifHeight (k t) (f t) : ℝ) := Real.log_nonneg (by linarith)
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [hL_top.eventually_ge_atTop 16,
        hh_over_L.eventually (ge_mem_nhds one_pos)] with t hLt hhL
      have hh6 : (6 : ℝ) ≤ (motifHeight (k t) (f t) : ℝ) := by
        exact_mod_cast six_le_motifHeight (k t) (f t)
      have hlogh_nn : 0 ≤ Real.log (motifHeight (k t) (f t) : ℝ) := Real.log_nonneg (by linarith)
      have hh_le_L : (motifHeight (k t) (f t) : ℝ) ≤ Real.log ((k t : ℝ) / (f t : ℝ)) := by
        have h1 : (motifHeight (k t) (f t) : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ)) ≤ 1 := hhL
        rwa [div_le_one (by linarith)] at h1
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply Real.log_le_log (by linarith)
      have hlog_le : Real.log (motifHeight (k t) (f t) : ℝ) ≤ (motifHeight (k t) (f t) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      linarith
  constructor
  · have h1 := (hh_over_L.mul_const (Real.log 16)).add (hdiv0.mul_const (Real.log 4))
    have h2 : Tendsto (fun t ↦
        (motifHeight (k t) (f t) : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ)) * Real.log 16 +
        (f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ)) * Real.log 4 +
        Real.log (Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) + 7) /
          Real.log ((k t : ℝ) / (f t : ℝ)) +
        Real.log (Real.log (motifHeight (k t) (f t) : ℝ) + 1) /
          Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) := by
      simpa only [zero_mul, add_zero] using (h1.add hterm_log1).add hterm_log2
    refine h2.congr' ?_
    filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
    dsimp only [motifSpaceExp]
    field_simp [show Real.log ((k t : ℝ) / (f t : ℝ)) ≠ 0 by linarith]
  · have h1 := (hh_over_L.mul_const (Real.log 8)).add hsqrt0
    have h2 : Tendsto (fun t ↦
        (motifHeight (k t) (f t) : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ)) * Real.log 8 +
        Real.sqrt ((f t : ℝ) / Real.log ((k t : ℝ) / (f t : ℝ))) +
        Real.log (Real.sqrt (Real.log ((k t : ℝ) / (f t : ℝ))) + 7) /
          Real.log ((k t : ℝ) / (f t : ℝ)) +
        Real.log (Real.log (motifHeight (k t) (f t) : ℝ) + 1) /
          Real.log ((k t : ℝ) / (f t : ℝ))) atTop (nhds 0) := by
      simpa only [zero_mul, add_zero] using (h1.add hterm_log1).add hterm_log2
    refine h2.congr' ?_
    filter_upwards [hL_top.eventually_ge_atTop 1] with t hLt
    dsimp only [motifQueryExp]
    have hne : Real.log ((k t : ℝ) / (f t : ℝ)) ≠ 0 := by linarith
    field_simp [hne]

/-- Pointwise bounds on `motifPreprocCalls`, `motifSpaceBound`, and `motifQueryTimeBound`
for all `n ≥ 2`, `f ≥ 1`, `k / f ≥ e`, `c > 0`. -/
theorem motif_pointwise_bounds {c : ℝ} {n k f : ℕ}
    (hc : 0 < c) (hn : 2 ≤ n) (hf : 1 ≤ f) (hfk : f ≤ k)
    (hkf_ge : Real.exp 1 ≤ (k : ℝ) / (f : ℝ)) :
    let δ := motifSpaceExp k f
    let η := motifQueryExp k f
    ((motifPreprocCalls c n k f : ℝ) ≤
      4 * (c + 2) * ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) *
        (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)) ∧
    ((motifSpaceBound c n k f : ℝ) ≤
      4 * (c + 2) * ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) *
        (f : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) * Real.log (n : ℝ)) ∧
    ((motifQueryTimeBound c n k f : ℝ) ≤
      4 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ (2 - η) * (k : ℝ) ^ η * Real.log (n : ℝ)) := by
  intro δ η
  let h : ℕ := motifHeight k f
  let α : ℕ := motifAlpha k f
  let K : ℕ := motifNumTrees c n k f
  let r : ℝ := (k : ℝ) / (f : ℝ)
  let L : ℝ := Real.log r
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hf_pos : (0 : ℝ) < (f : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr_ge_e : Real.exp 1 ≤ r := hkf_ge
  have hr_gt1 : 1 < r := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hr_ge_e
  have hr_pos : 0 < r := by linarith
  have hL_ge1 : 1 ≤ L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log r := Real.log_le_log (Real.exp_pos 1) hr_ge_e
  have hL_pos : 0 < L := by linarith
  have hh6 : 6 ≤ h := six_le_motifHeight k f
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hlogh_ge1 : 1 ≤ Real.log (h : ℝ) := by
    have hh6r : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh6
    have he6 : Real.exp 1 ≤ (h : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h : ℝ) := Real.log_le_log (Real.exp_pos 1) he6
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Height bounds: `√(f L) ≤ h` and `h + 1 ≤ √f * (√L + 7)`.
  have hsqrt_pos : 0 < Real.sqrt ((f : ℝ) * L) := Real.sqrt_pos.mpr (mul_pos hf_pos hL_pos)
  have hh_ge : Real.sqrt ((f : ℝ) * L) ≤ (h : ℝ) := sqrt_le_motifHeight k f
  have hh1_le : (h : ℝ) + 1 ≤ Real.sqrt (f : ℝ) * (Real.sqrt L + 7) := by
    have hh_le : (h : ℝ) ≤ Real.sqrt ((f : ℝ) * L) + 6 :=
      (motifHeight_le k f).trans
        (max_le (by linarith only [Real.sqrt_nonneg ((f : ℝ) * L)])
          (by dsimp only [L, r]; linarith only []))
    have hsf1 : 1 ≤ Real.sqrt (f : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hf_pos)]
      linarith only [hf1]
    have hmul := Real.sqrt_mul (le_of_lt hf_pos) L
    nlinarith only [hh_le, hsf1, hmul]
  -- Branching factor bounds: `α ≤ 2 * r ^ (f / h)`, `α ^ h ≤ 2 ^ h * r ^ f`,
  -- and `r ^ (f / h) ≤ r ^ √(f / L)`.
  have hrfh_ge1 : 1 ≤ r ^ ((f : ℝ) / (h : ℝ)) :=
    Real.one_le_rpow (le_of_lt hr_gt1) (by positivity)
  have hα_le : (α : ℝ) ≤ 2 * r ^ ((f : ℝ) / (h : ℝ)) :=
    (motifAlpha_le k f).trans (max_le (by linarith only [hrfh_ge1]) (by linarith only [hrfh_ge1]))
  have hαh_le : (α : ℝ) ^ h ≤ (2 : ℝ) ^ h * r ^ (f : ℝ) := by
    calc (α : ℝ) ^ h
        ≤ (2 * r ^ ((f : ℝ) / (h : ℝ))) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le h
      _ = (2 : ℝ) ^ h * (r ^ ((f : ℝ) / (h : ℝ))) ^ h := mul_pow _ _ _
      _ = (2 : ℝ) ^ h * r ^ (f : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
          have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
          field_simp
  have hfh_le : (f : ℝ) / (h : ℝ) ≤ Real.sqrt ((f : ℝ) / L) := by
    calc (f : ℝ) / (h : ℝ)
        ≤ (f : ℝ) / Real.sqrt ((f : ℝ) * L) :=
          div_le_div_of_nonneg_left (le_of_lt hf_pos) hsqrt_pos hh_ge
      _ = Real.sqrt ((f : ℝ) / L) := by
          rw [Real.sqrt_div (le_of_lt hf_pos), Real.sqrt_mul (le_of_lt hf_pos)]
          have hsqf : Real.sqrt (f : ℝ) * Real.sqrt (f : ℝ) = (f : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hf_pos)
          rw [div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr hf_pos).ne'
            (Real.sqrt_pos.mpr hL_pos).ne') (Real.sqrt_pos.mpr hL_pos).ne']
          calc (f : ℝ) * Real.sqrt L
              = (Real.sqrt (f : ℝ) * Real.sqrt (f : ℝ)) * Real.sqrt L := by rw [hsqf]
            _ = Real.sqrt (f : ℝ) * (Real.sqrt (f : ℝ) * Real.sqrt L) := by ring
  -- Number of trees: `K ≤ (c + 2) * 8 ^ h * f * log n`.
  have hK_le : (K : ℝ) ≤ (c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ) := by
    have hbase_nn : 0 ≤ c * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ) := by positivity
    have hceil : (K : ℝ) ≤ c * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ) + 1 :=
      motifNumTrees_le hbase_nn
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ 2 * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ) := by
      have hfn : 1 ≤ 2 * (f : ℝ) * Real.log (n : ℝ) := by nlinarith only [hf1, hlogn_gt]
      nlinarith only [h8_ge1, hfn]
    linarith only [hceil, h1]
  -- Round upper bound for any `d`: `motifRounds α f d h ≤ 2 * 4 ^ f * α ^ d * log h`.
  have hR_le : ∀ d : ℕ,
      (motifRounds α f d h : ℝ) ≤ 2 * (4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ) := by
    intro d
    have hα1 : (1 : ℝ) ≤ (α : ℝ) := by
      exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_motifAlpha k f)
    have hprod_ge1 : 1 ≤ (4 : ℝ) ^ f * (α : ℝ) ^ d * Real.log (h : ℝ) := by
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ f := one_le_pow₀ (by norm_num)
      have hαd : (1 : ℝ) ≤ (α : ℝ) ^ d := one_le_pow₀ hα1
      have h4α : (1 : ℝ) ≤ (4 : ℝ) ^ f * (α : ℝ) ^ d := by nlinarith only [h4, hαd]
      nlinarith only [h4α, hlogh_ge1]
    exact (motifRounds_le (by have := six_le_motifHeight k f; omega)).trans
      (max_le (by linarith only [hprod_ge1]) (by linarith only [hprod_ge1]))
  -- Express `r ^ δ` and `r ^ η` explicitly.
  have hr_pow_delta :
      r ^ δ = (16 : ℝ) ^ h * (4 : ℝ) ^ f * (Real.sqrt L + 7) * (Real.log (h : ℝ) + 1) := by
    rw [Real.rpow_def_of_pos hr_pos]
    dsimp only [δ, motifSpaceExp, h, L]
    have hLne : Real.log r ≠ 0 := hL_pos.ne'
    have hmul : Real.log r * (((h : ℝ) * Real.log 16 + (f : ℝ) * Real.log 4 +
        Real.log (Real.sqrt (Real.log r) + 7) + Real.log (Real.log (h : ℝ) + 1)) / Real.log r) =
      (h : ℝ) * Real.log 16 + (f : ℝ) * Real.log 4 +
        Real.log (Real.sqrt (Real.log r) + 7) + Real.log (Real.log (h : ℝ) + 1) := by
      field_simp [hLne]
    rw [hmul, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by linarith [Real.sqrt_nonneg (Real.log r)]),
      Real.exp_log (by linarith)]
    have h16 : Real.exp ((h : ℝ) * Real.log 16) = (16 : ℝ) ^ h := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16), Real.rpow_natCast]
    have h4 : Real.exp ((f : ℝ) * Real.log 4) = (4 : ℝ) ^ f := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
    rw [h16, h4]
  have hr_pow_eta :
      r ^ η = (8 : ℝ) ^ h * r ^ Real.sqrt ((f : ℝ) / L) * (Real.sqrt L + 7) *
        (Real.log (h : ℝ) + 1) := by
    rw [Real.rpow_def_of_pos hr_pos]
    dsimp only [η, motifQueryExp, h, L]
    have hLne : Real.log r ≠ 0 := hL_pos.ne'
    have hmul :
        Real.log r * (((h : ℝ) * Real.log 8 + Real.sqrt ((f : ℝ) / Real.log r) * Real.log r +
        Real.log (Real.sqrt (Real.log r) + 7) + Real.log (Real.log (h : ℝ) + 1)) / Real.log r) =
      (h : ℝ) * Real.log 8 + Real.log r * Real.sqrt ((f : ℝ) / Real.log r) +
        Real.log (Real.sqrt (Real.log r) + 7) + Real.log (Real.log (h : ℝ) + 1) := by
      field_simp [hLne]
    rw [hmul, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by linarith [Real.sqrt_nonneg (Real.log r)]),
      Real.exp_log (by linarith)]
    have h8 : Real.exp ((h : ℝ) * Real.log 8) = (8 : ℝ) ^ h := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8), Real.rpow_natCast]
    have hsq : Real.exp (Real.log r * Real.sqrt ((f : ℝ) / Real.log r)) =
        r ^ Real.sqrt ((f : ℝ) / Real.log r) := (Real.rpow_def_of_pos hr_pos _).symm
    rw [h8, hsq]
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ, motifSpaceExp, h, L]
    have h1 : 0 ≤ (h : ℝ) * Real.log 16 :=
      mul_nonneg (le_of_lt hh_pos) (Real.log_nonneg (by norm_num))
    have h2 : 0 ≤ (f : ℝ) * Real.log 4 :=
      mul_nonneg (le_of_lt hf_pos) (Real.log_nonneg (by norm_num))
    have h3 : 0 ≤ Real.log (Real.sqrt (Real.log r) + 7) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.log r)])
    have h4 : 0 ≤ Real.log (Real.log (h : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg (by linarith) (le_of_lt hL_pos)
  -- Bound 1: `motifPreprocCalls`
  have hcalls_le :
      (motifPreprocCalls c n k f : ℝ) ≤
        4 * (c + 2) * ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) *
          (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
    have hsum_r :
        (∑ j ∈ Finset.range (h + 1),
          ((α : ℝ) ^ j * (motifRounds α f (h - j) h : ℝ))) ≤
        ((h : ℝ) + 1) * (2 * (4 : ℝ) ^ f * (α : ℝ) ^ h * Real.log (h : ℝ)) := by
      calc ∑ j ∈ Finset.range (h + 1), ((α : ℝ) ^ j * (motifRounds α f (h - j) h : ℝ))
          ≤ ∑ j ∈ Finset.range (h + 1),
              ((α : ℝ) ^ j * (2 * (4 : ℝ) ^ f * (α : ℝ) ^ (h - j) * Real.log (h : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hR_le (h - j)) (by positivity)
        _ = ∑ _j ∈ Finset.range (h + 1),
              (2 * (4 : ℝ) ^ f * (α : ℝ) ^ h * Real.log (h : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow : (α : ℝ) ^ j * (α : ℝ) ^ (h - j) = (α : ℝ) ^ h := by
              rw [← pow_add, Nat.add_sub_of_le hjh]
            calc (α : ℝ) ^ j * (2 * (4 : ℝ) ^ f * (α : ℝ) ^ (h - j) * Real.log (h : ℝ))
                = 2 * (4 : ℝ) ^ f * ((α : ℝ) ^ j * (α : ℝ) ^ (h - j)) * Real.log (h : ℝ) := by ring
              _ = 2 * (4 : ℝ) ^ f * (α : ℝ) ^ h * Real.log (h : ℝ) := by rw [hpow]
        _ = ((h : ℝ) + 1) * (2 * (4 : ℝ) ^ f * (α : ℝ) ^ h * Real.log (h : ℝ)) := by
            simp [Finset.sum_const]
    have hcast : (motifPreprocCalls c n k f : ℝ) =
        (K : ℝ) * ∑ j ∈ Finset.range (h + 1),
          ((α : ℝ) ^ j * (motifRounds α f (h - j) h : ℝ)) := by
      unfold motifPreprocCalls
      push_cast
      rfl
    rw [hcast]
    have h1 : (K : ℝ) * (∑ j ∈ Finset.range (h + 1),
          ((α : ℝ) ^ j * (motifRounds α f (h - j) h : ℝ))) ≤
        ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
          ((Real.sqrt (f : ℝ) * (Real.sqrt L + 7)) *
            (2 * (4 : ℝ) ^ f * ((2 : ℝ) ^ h * r ^ (f : ℝ)) * (Real.log (h : ℝ) + 1))) := by
      apply mul_le_mul hK_le _ (by positivity) (by positivity)
      refine hsum_r.trans ?_
      apply mul_le_mul hh1_le _ (by positivity) (by positivity)
      have hα_mul : 2 * (4 : ℝ) ^ f * (α : ℝ) ^ h * Real.log (h : ℝ) ≤
          2 * (4 : ℝ) ^ f * ((2 : ℝ) ^ h * r ^ (f : ℝ)) * (Real.log (h : ℝ) + 1) := by
        apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hαh_le (by positivity)
      exact hα_mul
    have hf32 : (f : ℝ) * Real.sqrt (f : ℝ) = (f : ℝ) ^ ((3 : ℝ) / 2) := by
      have hexp : (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 := by norm_num
      rw [← hexp, Real.rpow_add hf_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have h8_2 : (8 : ℝ) ^ h * (2 : ℝ) ^ h = (16 : ℝ) ^ h := by
      rw [← mul_pow]; norm_num
    have h2 :
        ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
          ((Real.sqrt (f : ℝ) * (Real.sqrt L + 7)) *
            (2 * (4 : ℝ) ^ f * ((2 : ℝ) ^ h * r ^ (f : ℝ)) * (Real.log (h : ℝ) + 1))) =
        2 * (c + 2) * (r ^ ((f : ℝ) + δ)) * (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      rw [Real.rpow_add hr_pos, hr_pow_delta, ← hf32]
      calc _ = 2 * (c + 2) * (r ^ (f : ℝ) * (((8 : ℝ) ^ h * (2 : ℝ) ^ h) * (4 : ℝ) ^ f *
              (Real.sqrt L + 7) * (Real.log (h : ℝ) + 1))) *
              ((f : ℝ) * Real.sqrt (f : ℝ)) * Real.log (n : ℝ) := by ring
        _ = _ := by rw [h8_2]
    have hr_le_k4 : r ≤ ((k + 4 : ℝ) / (f : ℝ)) := by
      dsimp only [r]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hf_pos)
    have hrpow_le : r ^ ((f : ℝ) + δ) ≤ ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) :=
      Real.rpow_le_rpow (le_of_lt hr_pos) hr_le_k4 (by linarith)
    have h3 :
        2 * (c + 2) * r ^ ((f : ℝ) + δ) * (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) ≤
          4 * (c + 2) * ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) *
            (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      have hcoef : 0 ≤ 2 * (c + 2) := by linarith
      have htail : 0 ≤ (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by positivity
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hcoef) htail
      have hpos_rhs : 0 ≤ 2 * (c + 2) * ((k + 4 : ℝ) / (f : ℝ)) ^ ((f : ℝ) + δ) *
          (f : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by positivity
      linarith only [hle, hpos_rhs]
    exact h1.trans (h2.le.trans h3)
  refine ⟨hcalls_le, ?_, ?_⟩
  · -- Bound 2: `motifSpaceBound = motifPreprocCalls * k`
    have hcast : (motifSpaceBound c n k f : ℝ) = (motifPreprocCalls c n k f : ℝ) * (k : ℝ) := by
      simp [motifSpaceBound]
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right hcalls_le (le_of_lt hk_pos)
    linarith only [h1]
  · -- Bound 3: `motifQueryTimeBound = K * h * α * f + K * R_0 * f`
    have hcast : (motifQueryTimeBound c n k f : ℝ) =
        (K : ℝ) * (h : ℝ) * (α : ℝ) * (f : ℝ) +
          (K : ℝ) * (motifRounds α f 0 h : ℝ) * (f : ℝ) := by
      unfold motifQueryTimeBound
      push_cast
      rfl
    rw [hcast]
    -- Rewrite `f ^ (2 - η) * k ^ η = f ^ 2 * r ^ η`!
    have hf2_eta : (f : ℝ) ^ (2 - η) * (k : ℝ) ^ η = (f : ℝ) ^ 2 * r ^ η := by
      have hsub : (f : ℝ) ^ (2 - η) = (f : ℝ) ^ (2 : ℝ) / (f : ℝ) ^ η := Real.rpow_sub hf_pos 2 η
      have hdiv : r ^ η = (k : ℝ) ^ η / (f : ℝ) ^ η :=
        Real.div_rpow (le_of_lt hk_pos) (le_of_lt hf_pos) η
      rw [hsub, hdiv, Real.rpow_two]
      ring
    have hrhs_eq :
        4 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ (2 - η) * (k : ℝ) ^ η * Real.log (n : ℝ) =
          4 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 * r ^ η * Real.log (n : ℝ) := by
      calc 4 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ (2 - η) * (k : ℝ) ^ η * Real.log (n : ℝ)
          = 4 * (c + 2) * (4 : ℝ) ^ f * ((f : ℝ) ^ (2 - η) * (k : ℝ) ^ η) * Real.log (n : ℝ) := by
            ring
        _ = 4 * (c + 2) * (4 : ℝ) ^ f * ((f : ℝ) ^ 2 * r ^ η) * Real.log (n : ℝ) := by rw [hf2_eta]
        _ = 4 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 * r ^ η * Real.log (n : ℝ) := by ring
    rw [hrhs_eq]
    -- Term 1: `K * h * α * f ≤ 2 * (c + 2) * 4^f * f^2 * r^η * log n` (using `√f ≤ 4^f`!).
    have hsf_le_4f : Real.sqrt (f : ℝ) ≤ (4 : ℝ) ^ f := by
      have h1 : Real.sqrt (f : ℝ) ≤ (f : ℝ) := by
        rw [Real.sqrt_le_left (le_of_lt hf_pos)]
        nlinarith only [hf1]
      have h2 : (f : ℝ) ≤ (4 : ℝ) ^ f := by
        have hnat : f ≤ 4 ^ f := by
          induction f with
          | zero => omega
          | succ m _ =>
            have : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
            have : 2 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by decide) _
            omega
        exact_mod_cast hnat
      exact h1.trans h2
    have hterm1 : (K : ℝ) * (h : ℝ) * (α : ℝ) * (f : ℝ) ≤
        2 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 * r ^ η * Real.log (n : ℝ) := by
      have hα_b : (α : ℝ) ≤ 2 * r ^ Real.sqrt ((f : ℝ) / L) :=
        hα_le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt hr_gt1) hfh_le) (by norm_num))
      have hh_b : (h : ℝ) ≤ Real.sqrt (f : ℝ) * (Real.sqrt L + 7) := by linarith only [hh1_le]
      have hstep :
          (K : ℝ) * (h : ℝ) * (α : ℝ) * (f : ℝ) ≤
            ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
              (Real.sqrt (f : ℝ) * (Real.sqrt L + 7)) *
              (2 * r ^ Real.sqrt ((f : ℝ) / L)) * (f : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hf_pos)
        apply mul_le_mul _ hα_b (by positivity) (by positivity)
        exact mul_le_mul hK_le hh_b (by positivity) (by positivity)
      have hlog1 : (1 : ℝ) ≤ Real.log (h : ℝ) + 1 := by linarith only [hlogh_ge1]
      have hstep2 :
          ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
              (Real.sqrt (f : ℝ) * (Real.sqrt L + 7)) *
              (2 * r ^ Real.sqrt ((f : ℝ) / L)) * (f : ℝ) ≤
            2 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 *
              ((8 : ℝ) ^ h * r ^ Real.sqrt ((f : ℝ) / L) * (Real.sqrt L + 7) *
                (Real.log (h : ℝ) + 1)) * Real.log (n : ℝ) := by
        have ha : Real.sqrt (f : ℝ) * 1 ≤ (4 : ℝ) ^ f * (Real.log (h : ℝ) + 1) :=
          mul_le_mul hsf_le_4f hlog1 zero_le_one (by positivity)
        have hpos_rest : 0 ≤ 2 * (c + 2) * (f : ℝ) ^ 2 *
            ((8 : ℝ) ^ h * r ^ Real.sqrt ((f : ℝ) / L) * (Real.sqrt L + 7)) * Real.log (n : ℝ) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right ha hpos_rest
        linarith only [hmul]
      rw [hr_pow_eta]
      exact hstep.trans hstep2
    -- Term 2: `K * R_0 * f ≤ 2 * (c + 2) * 4^f * f^2 * r^η * log n`.
    have hterm2 : (K : ℝ) * (motifRounds α f 0 h : ℝ) * (f : ℝ) ≤
        2 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 * r ^ η * Real.log (n : ℝ) := by
      have hR0 : (motifRounds α f 0 h : ℝ) ≤ 2 * (4 : ℝ) ^ f * (Real.log (h : ℝ) + 1) := by
        have h0 := hR_le 0
        simp only [pow_zero, mul_one] at h0
        have h4f : 0 ≤ 2 * (4 : ℝ) ^ f := by positivity
        linarith only [h0, h4f]
      have hstep :
          (K : ℝ) * (motifRounds α f 0 h : ℝ) * (f : ℝ) ≤
            ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
              (2 * (4 : ℝ) ^ f * (Real.log (h : ℝ) + 1)) * (f : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hf_pos)
        exact mul_le_mul hK_le hR0 (by positivity) (by positivity)
      have hge1 : (1 : ℝ) ≤ r ^ Real.sqrt ((f : ℝ) / L) * (Real.sqrt L + 7) := by
        have h1 : 1 ≤ r ^ Real.sqrt ((f : ℝ) / L) :=
          Real.one_le_rpow (le_of_lt hr_gt1) (Real.sqrt_nonneg _)
        have h2 : 1 ≤ Real.sqrt L + 7 := by linarith only [Real.sqrt_nonneg L]
        nlinarith only [h1, h2]
      have hpos_rest : 0 ≤ 2 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 *
          ((8 : ℝ) ^ h * (Real.log (h : ℝ) + 1)) * Real.log (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hge1 hpos_rest
      rw [hr_pow_eta]
      have hstep2 :
          ((c + 2) * (8 : ℝ) ^ h * (f : ℝ) * Real.log (n : ℝ)) *
              (2 * (4 : ℝ) ^ f * (Real.log (h : ℝ) + 1)) * (f : ℝ) ≤
            2 * (c + 2) * (4 : ℝ) ^ f * (f : ℝ) ^ 2 *
              ((8 : ℝ) ^ h * r ^ Real.sqrt ((f : ℝ) / L) * (Real.sqrt L + 7) *
                (Real.log (h : ℝ) + 1)) * Real.log (n : ℝ) := by
        linarith only [hmul]
      exact hstep.trans hstep2
    linarith only [hterm1, hterm2]

/-! ### Theorem 4 (`thm:k-path`, `main.tex:425-436`) -/

/-- **Theorem 4 (`thm:k-path`, `main.tex:425-436`)**:
For any sequence of graph sizes `n t ≥ 2`, path lengths `k t → ∞`, and sensitivities `f t ≥ 1`
with `f = o(log k)`, any static `k`-path solver polynomial degree `d : ℕ` (for Williams's
`2 ^ k * n ^ d` directed algorithm and Björklund et al.'s `1.66 ^ k * n ^ d` undirected
algorithm), and any high-probability exponent `c' ≥ 0`, setting `c = c' + 4` yields a
randomized fixed-parameter sensitivity oracle for `k`-Path with `δ, η = o(1)` such that:
1. Space: `Õ(((k + 4) / f) ^ (f + o(1)) f ^ (3 / 2) k)`.
2. Query time: `Õ(4 ^ f f ^ (2 - o(1)) k ^ o(1))`.
3. Preprocessing time: `((k + 4) / f) ^ (f + o(1)) f ^ (3 / 2) * 2 ^ k * poly(n)` (directed)
   and `((k + 4) / f) ^ (f + o(1)) f ^ (3 / 2) * 1.66 ^ k * poly(n)` (undirected).
4. For all sufficiently large `t` and every concrete directed graph `G_d` (or undirected graph
   `G_u`) on `n t` vertices, the oracle has zero false positives deterministically and answers
   all edge-failure queries `|F| ≤ f t` correctly with probability at least `1 - (n t) ^ (-c')`. -/
theorem thm_k_path.{u} {n k f : ℕ → ℕ} {d : ℕ} {c' : ℝ}
    (hn : ∀ t, 2 ≤ n t) (hf : ∀ t, 1 ≤ f t) (hc' : 0 ≤ c')
    (hk_top : Tendsto (fun t ↦ (k t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (k t : ℝ))) :
    let c := c' + 4
    ∃ δ η : ℕ → ℝ,
      Tendsto δ atTop (nhds 0) ∧
      Tendsto η atTop (nhds 0) ∧
      ((fun t ↦ (motifSpaceBound c (n t) (k t) (f t) : ℝ)) =O[atTop]
        fun t ↦ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (k t : ℝ) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (motifQueryTimeBound c (n t) (k t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (4 : ℝ) ^ (f t) * (f t : ℝ) ^ (2 - η t) * (k t : ℝ) ^ (η t) *
          Real.log (n t : ℝ)) ∧
      ((fun t ↦ motifPreprocTimeBound c (n t) (k t) (f t)
          ((2 : ℝ) ^ (k t) * (n t : ℝ) ^ d)) =O[atTop]
        fun t ↦ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (k t) * (n t : ℝ) ^ (d + 1)) ∧
      ((fun t ↦ motifPreprocTimeBound c (n t) (k t) (f t)
          ((1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ d)) =O[atTop]
        fun t ↦ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ (d + 1)) ∧
      (∀ᶠ t in atTop,
        (∀ {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n t →
          ∀ (G : Digraph V),
            let sel := canonicalMotifSelector (directedKPathMotifs G (k t))
            1 - (n t : ℝ) ^ (-c') ≤
              ((sampleMotifForest sel (motifNumTrees c (n t) (k t) (f t))
                  (motifAlpha (k t) (f t)) (f t) (motifHeight (k t) (f t))
                  (motifProb (k t) (f t)) (digraphEdgeFinset G)).toOuterMeasure
                {forest | ∀ F : Finset (V × V), F.card ≤ f t →
                  (queryMotifForestFound F forest = true ↔
                    ∃ v : Fin (k t + 1) → V, IsSimpleDirectedKPath G (k t) v ∧
                      ∀ i : Fin (k t), (v i.castSucc, v i.succ) ∉ F)}).toReal) ∧
        (∀ {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n t →
          ∀ (G : SimpleGraph V),
            let sel := canonicalMotifSelector (undirectedKPathMotifs G (k t))
            let E_G : Finset (Sym2 V) := by classical exact G.edgeFinset
            1 - (n t : ℝ) ^ (-c') ≤
              ((sampleMotifForest sel (motifNumTrees c (n t) (k t) (f t))
                  (motifAlpha (k t) (f t)) (f t) (motifHeight (k t) (f t))
                  (motifProb (k t) (f t)) E_G).toOuterMeasure
                {forest | ∀ F : Finset (Sym2 V), F.card ≤ f t →
                  (queryMotifForestFound F forest = true ↔
                    ∃ v : Fin (k t + 1) → V,
                      IsSimpleUndirectedKPath
                        (G.deleteEdges (F : Set (Sym2 V))) (k t) v)}).toReal)) := by
  intro c
  have ⟨_, _, hreg⟩ := motif_asymptotic_regime hf hk_top hf_o
  have ⟨hδ, hη⟩ := tendsto_motifExps hf hk_top hf_o
  refine ⟨fun t ↦ motifSpaceExp (k t) (f t), fun t ↦ motifQueryExp (k t) (f t),
    hδ, hη, ?_, ?_, ?_, ?_, ?_⟩
  · -- Space BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hreg] with t ⟨hfk, hkf_ge, _⟩
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := k t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).2.1
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hpow1 : 0 ≤ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    have hpow2 : 0 ≤ (f t : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    linarith only [hpt]
  · -- Query time BigO
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hreg] with t ⟨hfk, hkf_ge, _⟩
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := k t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).2.2
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hpow1 : 0 ≤ (f t : ℝ) ^ (2 - motifQueryExp (k t) (f t)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpow2 : 0 ≤ (k t : ℝ) ^ motifQueryExp (k t) (f t) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    linarith only [hpt]
  · -- Directed preprocessing BigO (absorbing `log n ≤ n` into `n ^ (d + 1)`)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hreg] with t ⟨hfk, hkf_ge, _⟩
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := k t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).1
    have hlog_le_n : Real.log (n t : ℝ) ≤ (n t : ℝ) := by
      have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast (by have := hn t; omega : 0 < n t)
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hpow1 : 0 ≤ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    have hpow2 : 0 ≤ (f t : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsub_nn : 0 ≤ (2 : ℝ) ^ (k t) * (n t : ℝ) ^ d := by positivity
    dsimp only [motifPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub_nn),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hpt hsub_nn
    have h2 :
        4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n t : ℝ) * ((2 : ℝ) ^ (k t) * (n t : ℝ) ^ d) ≤
          4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) * ((2 : ℝ) ^ (k t) * (n t : ℝ) ^ d) := by
      have hcoef : 0 ≤ 4 * (c + 2) *
          ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_n hcoef) hsub_nn
    have h3 :
        4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) * ((2 : ℝ) ^ (k t) * (n t : ℝ) ^ d) =
          4 * (c + 2) * (((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (k t) * (n t : ℝ) ^ (d + 1)) := by
      rw [pow_succ']
      ring
    linarith only [h1, h2, h3]
  · -- Undirected preprocessing BigO (`1.66 ^ k * n ^ d`)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hreg] with t ⟨hfk, hkf_ge, _⟩
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := k t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).1
    have hlog_le_n : Real.log (n t : ℝ) ≤ (n t : ℝ) := by
      have hn_pos : (0 : ℝ) < (n t : ℝ) := by exact_mod_cast (by have := hn t; omega : 0 < n t)
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hpow1 : 0 ≤ ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    have hpow2 : 0 ≤ (f t : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsub_nn : 0 ≤ (1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ d := by positivity
    dsimp only [motifPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub_nn),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hpt hsub_nn
    have h2 :
        4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n t : ℝ) * ((1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ d) ≤
          4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) * ((1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ d) := by
      have hcoef : 0 ≤ 4 * (c + 2) *
          ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_n hcoef) hsub_nn
    have h3 :
        4 * (c + 2) * ((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) * ((1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ d) =
          4 * (c + 2) * (((k t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (k t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (1.66 : ℝ) ^ (k t) * (n t : ℝ) ^ (d + 1)) := by
      rw [pow_succ']
      ring
    linarith only [h1, h2, h3]
  · -- Concrete w.h.p. guarantees for directed and undirected `k`-path
    filter_upwards [hreg] with t ⟨hfk, _, hp_half⟩
    constructor
    · intro V _ _ hcard G sel
      have hE_bound : (Fintype.card (V × V) + 1 : ℝ) ^ (f t) ≤ (n t : ℝ) ^ (3 * f t) := by
        have hn2 : (2 : ℝ) ≤ (n t : ℝ) := by exact_mod_cast hn t
        have hbase : (Fintype.card (V × V) + 1 : ℝ) ≤ (n t : ℝ) ^ 3 := by
          simp only [Fintype.card_prod, hcard]
          push_cast
          have hsq : (4 : ℝ) ≤ (n t : ℝ) ^ 2 := by nlinarith
          have hcube : (n t : ℝ) ^ 3 = (n t : ℝ) ^ 2 * (n t : ℝ) := by ring
          nlinarith
        calc (Fintype.card (V × V) + 1 : ℝ) ^ (f t)
            ≤ ((n t : ℝ) ^ 3) ^ (f t) := pow_le_pow_left₀ (by positivity) hbase _
          _ = (n t : ℝ) ^ (3 * f t) := by rw [← pow_mul]
      have hspec := directedKPathMotifs_spec G (k t)
      have hmain := motifForest_whp_correct sel (E_G := digraphEdgeFinset G)
        (hn t) (hf t) hfk hc' hspec.1 hp_half hE_bound
      refine hmain.trans (le_of_eq ?_)
      congr 2
      ext forest
      simp only [Set.mem_ofPred_eq]
      exact forall₂_congr fun F _ ↦ by rw [hspec.2 F]
    · intro V _ _ hcard G sel E_G
      have hE_bound : (Fintype.card (Sym2 V) + 1 : ℝ) ^ (f t) ≤ (n t : ℝ) ^ (3 * f t) := by
        have hn2 : (2 : ℝ) ≤ (n t : ℝ) := by exact_mod_cast hn t
        have hcard_sym : Fintype.card (Sym2 V) ≤ n t * n t := by
          rw [Sym2.card, hcard, Nat.choose_two_right]
          simp only [Nat.add_sub_cancel]
          have : 1 ≤ n t := by have := hn t; omega
          have : (n t + 1) * n t ≤ 2 * (n t * n t) := by nlinarith
          omega
        have hbase : (Fintype.card (Sym2 V) + 1 : ℝ) ≤ (n t : ℝ) ^ 3 := by
          have hsymr : (Fintype.card (Sym2 V) : ℝ) ≤ (n t : ℝ) ^ 2 := by
            have : (Fintype.card (Sym2 V) : ℝ) ≤ (n t : ℝ) * (n t : ℝ) := by
              exact_mod_cast hcard_sym
            linarith only [this, sq (n t : ℝ)]
          have hsq : (4 : ℝ) ≤ (n t : ℝ) ^ 2 := by nlinarith
          have hcube : (n t : ℝ) ^ 3 = (n t : ℝ) ^ 2 * (n t : ℝ) := by ring
          nlinarith
        calc (Fintype.card (Sym2 V) + 1 : ℝ) ^ (f t)
            ≤ ((n t : ℝ) ^ 3) ^ (f t) := pow_le_pow_left₀ (by positivity) hbase _
          _ = (n t : ℝ) ^ (3 * f t) := by rw [← pow_mul]
      have hspec := undirectedKPathMotifs_spec G (k t)
      have hmain := motifForest_whp_correct sel (E_G := E_G)
        (hn t) (hf t) hfk hc' hspec.1 hp_half hE_bound
      refine hmain.trans (le_of_eq ?_)
      congr 2
      ext forest
      simp only [Set.mem_ofPred_eq]
      exact forall₂_congr fun F _ ↦ by rw [hspec.2 F]

/-! ### Theorem 5 (`thm:k-clique`, `main.tex:449-458`) -/

/-- **Theorem 5 (`thm:k-clique`, `main.tex:449-458`)**:
For any sequence of undirected unweighted graph sizes `n t ≥ 2`, clique sizes `k t → ∞`,
sensitivities `f t ≥ 1` with `f = o(log k)`, matrix multiplication exponent `ω ≥ 0` (e.g.
`ω < 2.371552` for Nešetřil–Poljak's `n ^ (ω * k / 2)` static `k`-clique finder), and any
high-probability exponent `c' ≥ 0`, setting `M t = (k t).choose 2` and `c = c' + 4` yields a
randomized sensitivity oracle for `k`-Clique with `δ, η₁, η₂ = o(1)` such that:
1. Space: `Õ(((k ^ 2 + 4) / f) ^ (f + o(1)) f ^ (3 / 2) k ^ 2)`.
2. Query time: `Õ(4 ^ f f ^ (2 - o(1)) k ^ o(1))`.
3. Preprocessing time: `Õ(((k ^ 2 + 4) / f) ^ (f + o(1)) f ^ (3 / 2) n ^ (ω k / 2))`.
4. For all sufficiently large `t` and every concrete undirected graph `G` on `n t` vertices,
   the oracle answers all edge-failure `k`-Clique queries (`|F| ≤ f t`) correctly with
   probability at least `1 - (n t) ^ (-c')`. -/
theorem thm_k_clique.{u} {n k f : ℕ → ℕ} {ω c' : ℝ}
    (hn : ∀ t, 2 ≤ n t) (hf : ∀ t, 1 ≤ f t) (hc' : 0 ≤ c')
    (hk_top : Tendsto (fun t ↦ (k t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (k t : ℝ))) :
    let M : ℕ → ℕ := fun t ↦ (k t).choose 2
    let c := c' + 4
    ∃ δ η₁ η₂ : ℕ → ℝ,
      Tendsto δ atTop (nhds 0) ∧
      Tendsto η₁ atTop (nhds 0) ∧
      Tendsto η₂ atTop (nhds 0) ∧
      ((fun t ↦ (motifSpaceBound c (n t) (M t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (k t : ℝ) ^ 2 * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (motifQueryTimeBound c (n t) (M t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (4 : ℝ) ^ (f t) * (f t : ℝ) ^ (2 - η₁ t) * (k t : ℝ) ^ (η₂ t) *
          Real.log (n t : ℝ)) ∧
      ((fun t ↦ motifPreprocTimeBound c (n t) (M t) (f t)
          ((n t : ℝ) ^ (ω * (k t : ℝ) / 2))) =O[atTop]
        fun t ↦ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + δ t) *
          (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) ^ (ω * (k t : ℝ) / 2) *
          Real.log (n t : ℝ)) ∧
      (∀ᶠ t in atTop,
        ∀ {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n t →
          ∀ (G : SimpleGraph V),
            let sel := canonicalMotifSelector (undirectedKCliqueMotifs G (k t))
            let E_G : Finset (Sym2 V) := by classical exact G.edgeFinset
            1 - (n t : ℝ) ^ (-c') ≤
              ((sampleMotifForest sel (motifNumTrees c (n t) (M t) (f t))
                  (motifAlpha (M t) (f t)) (f t) (motifHeight (M t) (f t))
                  (motifProb (M t) (f t)) E_G).toOuterMeasure
                {forest | ∀ F : Finset (Sym2 V), F.card ≤ f t →
                  (queryMotifForestFound F forest = true ↔
                    ∃ S : Finset V,
                      (G.deleteEdges (F : Set (Sym2 V))).IsNClique (k t) S)}).toReal) := by
  intro M c
  -- For `k ≥ 3`, `k ≤ k.choose 2 ≤ k ^ 2`, so `M → ∞` and `f = o(log M)`.
  have hM_ge_k : ∀ᶠ t in atTop, (k t : ℝ) ≤ (M t : ℝ) ∧ (M t : ℝ) ≤ (k t : ℝ) ^ 2 := by
    filter_upwards [hk_top.eventually_ge_atTop 3] with t hkt
    have hk3 : 3 ≤ k t := by exact_mod_cast hkt
    have hch : k t ≤ (k t).choose 2 ∧ (k t).choose 2 ≤ (k t) ^ 2 := by
      rw [Nat.choose_two_right]
      constructor
      · have : 2 * k t ≤ k t * (k t - 1) := by
          have : 2 ≤ k t - 1 := by omega
          rw [mul_comm 2 (k t)]
          exact Nat.mul_le_mul_left (k t) this
        omega
      · have : k t * (k t - 1) ≤ 2 * (k t) ^ 2 := by
          have : k t - 1 ≤ k t := Nat.sub_le _ _
          nlinarith
        omega
    exact ⟨by exact_mod_cast hch.1, by exact_mod_cast hch.2⟩
  have hM_top : Tendsto (fun t ↦ (M t : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hM_ge_k.mono fun _ h ↦ h.1) hk_top
  have hf_oM : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (M t : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 := Asymptotics.isLittleO_iff.mp hf_o hε
    filter_upwards [h1, hM_ge_k, hk_top.eventually_ge_atTop 3] with t ht ⟨hge, _⟩ hkt
    have hk_pos : (0 : ℝ) < (k t : ℝ) := by linarith
    have hlog_le : Real.log (k t : ℝ) ≤ Real.log (M t : ℝ) := Real.log_le_log hk_pos hge
    have hlogk_nn : 0 ≤ Real.log (k t : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogk_nn] at ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hlogk_nn.trans hlog_le)]
    exact ht.trans (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hε))
  have ⟨_, _, hregM⟩ := motif_asymptotic_regime hf hM_top hf_oM
  have ⟨hδ, hη⟩ := tendsto_motifExps hf hM_top hf_oM
  have hη2 : Tendsto (fun t ↦ 2 * motifQueryExp (M t) (f t)) atTop (nhds 0) := by
    simpa [mul_zero] using hη.const_mul 2
  refine ⟨fun t ↦ motifSpaceExp (M t) (f t), fun t ↦ motifQueryExp (M t) (f t),
    fun t ↦ 2 * motifQueryExp (M t) (f t), hδ, hη, hη2, ?_, ?_, ?_, ?_⟩
  · -- Space BigO (substituting `M ≤ k ^ 2`)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hregM, hM_ge_k, hk_top.eventually_ge_atTop 3] with
      t ⟨hfk, hkf_ge, _⟩ ⟨_, hMle⟩ hkt
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := M t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).2.1
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have hδ_nn : 0 ≤ motifSpaceExp (M t) (f t) := by
      dsimp only [motifSpaceExp]
      have hL1 : 1 ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := Real.log_le_log (Real.exp_pos 1) hkf_ge
      have hh6 : (6 : ℝ) ≤ (motifHeight (M t) (f t) : ℝ) := by
        exact_mod_cast six_le_motifHeight (M t) (f t)
      have hlogh : 0 ≤ Real.log (motifHeight (M t) (f t) : ℝ) := Real.log_nonneg (by linarith)
      have h1 : 0 ≤ (motifHeight (M t) (f t) : ℝ) * Real.log 16 :=
        mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
      have h2 : 0 ≤ (f t : ℝ) * Real.log 4 :=
        mul_nonneg (le_of_lt hf_pos) (Real.log_nonneg (by norm_num))
      have h3 : 0 ≤ Real.log (Real.sqrt (Real.log ((M t : ℝ) / (f t : ℝ))) + 7) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.log ((M t : ℝ) / (f t : ℝ)))])
      have h4 : 0 ≤ Real.log (Real.log (motifHeight (M t) (f t) : ℝ) + 1) :=
        Real.log_nonneg (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    have hbase_le : ((M t + 4 : ℝ) / (f t : ℝ)) ≤ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hf_pos)
    have hpow_le :
        ((M t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) ≤
          (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hpow2 : 0 ≤ (f t : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpowk : 0 ≤ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hmul :
        4 * (c + 2) * ((M t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (M t : ℝ) * Real.log (n t : ℝ) ≤
          4 * (c + 2) *
            (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (k t : ℝ) ^ 2 * Real.log (n t : ℝ) := by
      have h1 := mul_le_mul hpow_le hMle (Nat.cast_nonneg _) hpowk
      have hcoef : 0 ≤ 4 * (c + 2) * (f t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n t : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hcoef
      linarith only [h2]
    linarith only [hpt, hmul]
  · -- Query time BigO (`M ^ η ≤ (k ^ 2) ^ η = k ^ (2 * η)`)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hregM, hM_ge_k, hk_top.eventually_ge_atTop 3] with
      t ⟨hfk, hkf_ge, _⟩ ⟨_, hMle⟩ hkt
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := M t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).2.2
    have hη_nn : 0 ≤ motifQueryExp (M t) (f t) := by
      dsimp only [motifQueryExp]
      have hL1 : 1 ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := Real.log_le_log (Real.exp_pos 1) hkf_ge
      have hh6 : (6 : ℝ) ≤ (motifHeight (M t) (f t) : ℝ) := by
        exact_mod_cast six_le_motifHeight (M t) (f t)
      have hlogh : 0 ≤ Real.log (motifHeight (M t) (f t) : ℝ) := Real.log_nonneg (by linarith)
      have h1 : 0 ≤ (motifHeight (M t) (f t) : ℝ) * Real.log 8 :=
        mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
      have h2 : 0 ≤ Real.sqrt ((f t : ℝ) / Real.log ((M t : ℝ) / (f t : ℝ))) *
          Real.log ((M t : ℝ) / (f t : ℝ)) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      have h3 : 0 ≤ Real.log (Real.sqrt (Real.log ((M t : ℝ) / (f t : ℝ))) + 7) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.log ((M t : ℝ) / (f t : ℝ)))])
      have h4 : 0 ≤ Real.log (Real.log (motifHeight (M t) (f t) : ℝ) + 1) :=
        Real.log_nonneg (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    have hM_rpow :
        (M t : ℝ) ^ motifQueryExp (M t) (f t) ≤ (k t : ℝ) ^ (2 * motifQueryExp (M t) (f t)) := by
      calc (M t : ℝ) ^ motifQueryExp (M t) (f t)
          ≤ ((k t : ℝ) ^ (2 : ℕ)) ^ motifQueryExp (M t) (f t) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hMle hη_nn
        _ = ((k t : ℝ) ^ (2 : ℝ)) ^ motifQueryExp (M t) (f t) := by rw [Real.rpow_two]
        _ = (k t : ℝ) ^ (2 * motifQueryExp (M t) (f t)) :=
            (Real.rpow_mul (Nat.cast_nonneg _) 2 _).symm
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hpow1 : 0 ≤ (f t : ℝ) ^ (2 - motifQueryExp (M t) (f t)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpow2 : 0 ≤ (k t : ℝ) ^ (2 * motifQueryExp (M t) (f t)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcoef : 0 ≤ 4 * (c + 2) * (4 : ℝ) ^ (f t) *
        (f t : ℝ) ^ (2 - motifQueryExp (M t) (f t)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_rpow hcoef) hlog
    linarith only [hpt, hmul]
  · -- Preprocessing time BigO (`n ^ (ω * k / 2)`)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c + 2), ?_⟩
    filter_upwards [hregM, hM_ge_k, hk_top.eventually_ge_atTop 3] with
      t ⟨hfk, hkf_ge, _⟩ ⟨_, hMle⟩ hkt
    have hpt := (motif_pointwise_bounds (c := c) (n := n t) (k := M t) (f := f t)
      (by positivity) (hn t) (hf t) hfk hkf_ge).1
    have hf_pos : (0 : ℝ) < (f t : ℝ) := by exact_mod_cast (by have := hf t; omega : 0 < f t)
    have hδ_nn : 0 ≤ motifSpaceExp (M t) (f t) := by
      dsimp only [motifSpaceExp]
      have hL1 : 1 ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((M t : ℝ) / (f t : ℝ)) := Real.log_le_log (Real.exp_pos 1) hkf_ge
      have hh6 : (6 : ℝ) ≤ (motifHeight (M t) (f t) : ℝ) := by
        exact_mod_cast six_le_motifHeight (M t) (f t)
      have hlogh : 0 ≤ Real.log (motifHeight (M t) (f t) : ℝ) := Real.log_nonneg (by linarith)
      have h1 : 0 ≤ (motifHeight (M t) (f t) : ℝ) * Real.log 16 :=
        mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
      have h2 : 0 ≤ (f t : ℝ) * Real.log 4 :=
        mul_nonneg (le_of_lt hf_pos) (Real.log_nonneg (by norm_num))
      have h3 : 0 ≤ Real.log (Real.sqrt (Real.log ((M t : ℝ) / (f t : ℝ))) + 7) :=
        Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.log ((M t : ℝ) / (f t : ℝ)))])
      have h4 : 0 ≤ Real.log (Real.log (motifHeight (M t) (f t) : ℝ) + 1) :=
        Real.log_nonneg (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    have hbase_le : ((M t + 4 : ℝ) / (f t : ℝ)) ≤ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hf_pos)
    have hpow_le :
        ((M t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) ≤
          (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
    have hlog : 0 ≤ Real.log (n t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
    have hpow2 : 0 ≤ (f t : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsub_nn : 0 ≤ (n t : ℝ) ^ (ω * (k t : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpowk : 0 ≤ (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) :=
      Real.rpow_nonneg (by positivity) _
    dsimp only [motifPreprocTimeBound]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub_nn),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hpt hsub_nn
    have hmul :
        4 * (c + 2) * ((M t + 4 : ℝ) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n t : ℝ) * (n t : ℝ) ^ (ω * (k t : ℝ) / 2) ≤
          4 * (c + 2) *
            (((k t : ℝ) ^ 2 + 4) / (f t : ℝ)) ^ ((f t : ℝ) + motifSpaceExp (M t) (f t)) *
            (f t : ℝ) ^ ((3 : ℝ) / 2) * (n t : ℝ) ^ (ω * (k t : ℝ) / 2) * Real.log (n t : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hpow_le
        (show 0 ≤ 4 * (c + 2) * (f t : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n t : ℝ) *
          (n t : ℝ) ^ (ω * (k t : ℝ) / 2) by positivity)
      linarith only [h2]
    linarith only [h1, hmul]
  · -- Concrete w.h.p. guarantee for undirected `k`-Clique
    filter_upwards [hregM] with t ⟨hfk, _, hp_half⟩
    intro V _ _ hcard G sel E_G
    have hE_bound : (Fintype.card (Sym2 V) + 1 : ℝ) ^ (f t) ≤ (n t : ℝ) ^ (3 * f t) := by
      have hn2 : (2 : ℝ) ≤ (n t : ℝ) := by exact_mod_cast hn t
      have hcard_sym : Fintype.card (Sym2 V) ≤ n t * n t := by
        rw [Sym2.card, hcard, Nat.choose_two_right]
        simp only [Nat.add_sub_cancel]
        have : 1 ≤ n t := by have := hn t; omega
        have : (n t + 1) * n t ≤ 2 * (n t * n t) := by nlinarith
        omega
      have hbase : (Fintype.card (Sym2 V) + 1 : ℝ) ≤ (n t : ℝ) ^ 3 := by
        have hsymr : (Fintype.card (Sym2 V) : ℝ) ≤ (n t : ℝ) ^ 2 := by
          have : (Fintype.card (Sym2 V) : ℝ) ≤ (n t : ℝ) * (n t : ℝ) := by
            exact_mod_cast hcard_sym
          linarith only [this, sq (n t : ℝ)]
        have hsq : (4 : ℝ) ≤ (n t : ℝ) ^ 2 := by nlinarith
        have hcube : (n t : ℝ) ^ 3 = (n t : ℝ) ^ 2 * (n t : ℝ) := by ring
        nlinarith
      calc (Fintype.card (Sym2 V) + 1 : ℝ) ^ (f t)
          ≤ ((n t : ℝ) ^ 3) ^ (f t) := pow_le_pow_left₀ (by positivity) hbase _
        _ = (n t : ℝ) ^ (3 * f t) := by rw [← pow_mul]
    have hspec := undirectedKCliqueMotifs_spec G (k t)
    have hmain := motifForest_whp_correct sel (E_G := E_G)
      (hn t) (hf t) hfk hc' hspec.1 hp_half hE_bound
    refine hmain.trans (le_of_eq ?_)
    congr 2
    ext forest
    simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun F _ ↦ by rw [hspec.2 F]

end Papers.arxiv_2412_17776

end
