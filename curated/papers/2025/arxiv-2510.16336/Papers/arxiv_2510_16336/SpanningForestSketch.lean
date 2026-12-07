module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Density
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2510_16336.Defs
public import Papers.arxiv_2510_16336.SpanningForestRound
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Spanning-Forest Sketch (Ahn–Guha–McGregor $\mathcal{M}_0$)

Multi-round Borůvka query algorithm and full failure-probability analysis for the
Ahn–Guha–McGregor (SODA 2012) spanning-forest linear sketch $\mathcal{M}_0$ used in
`arXiv:2510.16336` (`main.tex:151, 310, 385, 415`):

* `IsSpanningForest` and `extractSpanningForest`: acyclic spanning subgraph with identical
  connected components (`SimpleGraph.exists_isAcyclic_reachable_eq_le`).
* `agmQuery`: runs `agmRounds n` Borůvka rounds over the linear round sketches from
  `SpanningForestRound` and extracts an acyclic spanning forest.
* `dens_agmQuery_err_le`: proves via an idealized false-positive-guarded coupling and iterated
  component-contraction expectation `(31 / 32) ^ L * n` that `agmQuery` returns a valid spanning
  forest of `G` with error probability at most `1 / (2 * n ^ 6)` for every `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2510_16336

open Finset Fintype
open scoped BigOperators

/-! ### Spanning-forest predicate and deterministic acyclic extraction -/

/-- `F` is a **spanning forest** of `G`: `F` is an acyclic subgraph of `G` with the same
connected components (`F.Reachable = G.Reachable`). -/
def IsSpanningForest {n : ℕ} (G F : SimpleGraph (Fin n)) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable

/-- Characterization of `IsSpanningForest`. -/
theorem isSpanningForest_iff {n : ℕ} (G F : SimpleGraph (Fin n)) :
    IsSpanningForest G F ↔ F ≤ G ∧ F.IsAcyclic ∧ F.Reachable = G.Reachable :=
  Iff.rfl

/-- Deterministically extract an acyclic spanning forest of any subgraph `H` with the same
reachability relation (`Mathlib.Combinatorics.SimpleGraph.Acyclic`). -/
noncomputable def extractSpanningForest {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  Classical.choose H.exists_isAcyclic_reachable_eq_le

/-- `extractSpanningForest H` is a spanning forest of `H`. -/
theorem extractSpanningForest_spec {n : ℕ} (H : SimpleGraph (Fin n)) :
    IsSpanningForest H (extractSpanningForest H) :=
  Classical.choose_spec H.exists_isAcyclic_reachable_eq_le

/-- If `H ≤ G` and `H.Reachable = G.Reachable`, then `extractSpanningForest H` is a spanning
forest of `G`. -/
theorem isSpanningForest_extract_of_reachable_eq {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G) (hreach : H.Reachable = G.Reachable) :
    IsSpanningForest G (extractSpanningForest H) := by
  obtain ⟨hle, hacyc, hr⟩ := extractSpanningForest_spec H
  exact ⟨hle.trans hHG, hacyc, hr.trans hreach⟩

/-! ### Component counting and Borůvka forest merging -/

/-- The vertex set of connected component `c` of `H`. -/
noncomputable def compVertices {n : ℕ} (H : SimpleGraph (Fin n))
    (c : H.ConnectedComponent) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ H.connectedComponentMk v = c

/-- Membership characterization for `compVertices H c`. -/
theorem mem_compVertices {n : ℕ} (H : SimpleGraph (Fin n)) (c : H.ConnectedComponent) (v : Fin n) :
    v ∈ compVertices H c ↔ H.connectedComponentMk v = c := by
  classical
  simp [compVertices]

/-- Excess component count `Nat.card H.ConnectedComponent - Nat.card G.ConnectedComponent`. -/
noncomputable def excessComp {n : ℕ} (G H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card H.ConnectedComponent - Nat.card G.ConnectedComponent

private theorem connectedComponent_map_surjective {n : ℕ} {H G : SimpleGraph (Fin n)}
    (hHG : H ≤ G) :
    Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHG)) := by
  intro d
  obtain ⟨v, rfl⟩ := Quot.exists_rep d
  exact ⟨H.connectedComponentMk v, rfl⟩

private theorem card_connectedComponent_le_of_le {n : ℕ} {H G : SimpleGraph (Fin n)}
    (hHG : H ≤ G) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent := by
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (connectedComponent_map_surjective hHG)

private theorem reachable_eq_of_excessComp_eq_zero {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G) (h0 : excessComp G H = 0) :
    H.Reachable = G.Reachable := by
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hle := card_connectedComponent_le_of_le hHG
  have heq : Fintype.card H.ConnectedComponent = Fintype.card G.ConnectedComponent := by
    unfold excessComp at h0
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h0 hle
    omega
  let f : H.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHG)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨connectedComponent_map_surjective hHG, heq⟩
  funext u v
  apply propext
  constructor
  · exact SimpleGraph.Reachable.mono hHG
  · intro hG
    have hfeq : f (H.connectedComponentMk u) = f (H.connectedComponentMk v) :=
      SimpleGraph.ConnectedComponent.eq.mpr hG
    exact SimpleGraph.ConnectedComponent.eq.mp (hbij.1 hfeq)

/-- Every component of `H ≤ G` whose fiber under `H.CC → G.CC` has size `≥ 2` has a crossing edge
in `G`, so `excessComp G H` is bounded by the number of active components of `H`. -/
private theorem excessComp_le_card_active {n : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    [Fintype H.ConnectedComponent]
    [DecidablePred fun c : H.ConnectedComponent ↦ (cutEdges G (compVertices H c)).Nonempty] :
    excessComp G H ≤
      (Finset.univ.filter fun c : H.ConnectedComponent ↦
        (cutEdges G (compVertices H c)).Nonempty).card := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let f : H.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHG)
  have hsurj : Function.Surjective f := connectedComponent_map_surjective hHG
  have hfib_act : ∀ c : H.ConnectedComponent,
      2 ≤ (Finset.univ.filter fun c' : H.ConnectedComponent ↦ f c' = f c).card →
      (cutEdges G (compVertices H c)).Nonempty := by
    intro c hcard2
    have hgt1 : 1 < (Finset.univ.filter fun c' : H.ConnectedComponent ↦ f c' = f c).card := by
      omega
    obtain ⟨c', hc'mem, hc'ne⟩ := Finset.exists_mem_ne hgt1 c
    have hfeq : f c' = f c := (Finset.mem_filter.mp hc'mem).2
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    obtain ⟨v, rfl⟩ := Quot.exists_rep c'
    have hGreach : G.Reachable u v :=
      SimpleGraph.ConnectedComponent.eq.mp hfeq.symm
    obtain ⟨w⟩ := hGreach
    have hcross : ∀ {a b : Fin n} (p : G.Walk a b),
        a ∈ compVertices H (H.connectedComponentMk u) →
        b ∉ compVertices H (H.connectedComponentMk u) →
        (cutEdges G (compVertices H (H.connectedComponentMk u))).Nonempty := by
      intro a b p ha hb
      induction p with
      | nil => exact False.elim (hb ha)
      | @cons x y z hxy tail ih =>
        by_cases hy : y ∈ compVertices H (H.connectedComponentMk u)
        · exact ih hy hb
        · rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
          · refine ⟨⟨x, y, hlt⟩, ?_⟩
            rw [mem_cutEdges]
            exact ⟨hxy, ⟨fun _ ↦ hy, fun _ ↦ ha⟩⟩
          · refine ⟨⟨y, x, hgt⟩, ?_⟩
            rw [mem_cutEdges]
            exact ⟨hxy.symm, ⟨fun h ↦ False.elim (hy h), fun h ↦ False.elim (h ha)⟩⟩
    have hu_mem : u ∈ compVertices H (H.connectedComponentMk u) := (mem_compVertices H _ u).mpr rfl
    have hv_nmem : v ∉ compVertices H (H.connectedComponentMk u) := by
      rw [mem_compVertices]; exact hc'ne
    exact hcross w hu_mem hv_nmem
  have hpart : Fintype.card H.ConnectedComponent =
      ∑ d : G.ConnectedComponent,
        (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hGcard : Fintype.card G.ConnectedComponent =
      ∑ _d : G.ConnectedComponent, (1 : ℕ) := by simp
  have hfib_pos : ∀ d : G.ConnectedComponent,
      1 ≤ (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card := by
    intro d
    obtain ⟨c, hc⟩ := hsurj d
    exact Finset.one_le_card.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hdiff : excessComp G H =
      ∑ d : G.ConnectedComponent,
        ((Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card - 1) := by
    unfold excessComp
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hpart, hGcard,
      ← Finset.sum_tsub_distrib _ (fun d _ ↦ hfib_pos d)]
  rw [hdiff]
  have hact_part : (Finset.univ.filter fun c : H.ConnectedComponent ↦
      (cutEdges G (compVertices H c)).Nonempty).card =
      ∑ d : G.ConnectedComponent,
        ((Finset.univ.filter fun c : H.ConnectedComponent ↦
          (cutEdges G (compVertices H c)).Nonempty).filter fun c ↦ f c = d).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _)
  rw [hact_part]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  by_cases h2 : 2 ≤ (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card
  · have hsub : (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d) ⊆
        (Finset.univ.filter fun c : H.ConnectedComponent ↦
          (cutEdges G (compVertices H c)).Nonempty).filter fun c ↦ f c = d := by
      intro c hc
      have hfc : f c = d := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfc⟩
      exact hfib_act c (hfc.symm ▸ h2)
    have hle := Finset.card_le_card hsub
    omega
  · omega

/-- Deterministic merging lemma: if `H ≤ H'` and `Y` components of `H` each merge with some
other component in `H'`, then `Y ≤ 2 * (Nat.card H.CC - Nat.card H'.CC)`. -/
private theorem card_merged_le_two_mul_comp_drop {n : ℕ} {H H' : SimpleGraph (Fin n)}
    (hHH' : H ≤ H') (merged : Finset H.ConnectedComponent)
    (hmerged : ∀ c ∈ merged, ∃ c' : H.ConnectedComponent, c' ≠ c ∧
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHH') c' =
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHH') c) :
    merged.card ≤ 2 * (Nat.card H.ConnectedComponent - Nat.card H'.ConnectedComponent) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  let f : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHH')
  have hsurj : Function.Surjective f := by
    intro d
    obtain ⟨v, rfl⟩ := Quot.exists_rep d
    exact ⟨H.connectedComponentMk v, rfl⟩
  have hfib_pos : ∀ d : H'.ConnectedComponent,
      1 ≤ (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card := by
    intro d
    obtain ⟨c, hc⟩ := hsurj d
    exact Finset.one_le_card.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hdiff : Nat.card H.ConnectedComponent - Nat.card H'.ConnectedComponent =
      ∑ d : H'.ConnectedComponent,
        ((Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card - 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 : Fintype.card H.ConnectedComponent =
        ∑ d : H'.ConnectedComponent,
          (Finset.univ.filter fun c : H.ConnectedComponent ↦ f c = d).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
        (fun _ _ ↦ Finset.mem_univ _)]
    have h2 : Fintype.card H'.ConnectedComponent = ∑ _d : H'.ConnectedComponent, (1 : ℕ) := by
      simp
    rw [h1, h2, ← Finset.sum_tsub_distrib _ (fun d _ ↦ hfib_pos d)]
  rw [hdiff, Finset.mul_sum,
    Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  by_cases hne : (merged.filter fun c ↦ f c = d).Nonempty
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨hcm, hfc⟩ := Finset.mem_filter.mp hc
    obtain ⟨c', hc'ne, hc'eq⟩ := hmerged c hcm
    have h2 : 2 ≤ (Finset.univ.filter fun x : H.ConnectedComponent ↦ f x = d).card := by
      have hpair : ({c, c'} : Finset H.ConnectedComponent) ⊆
          Finset.univ.filter fun x ↦ f x = d := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'eq.trans hfc⟩
      have hcp : ({c, c'} : Finset H.ConnectedComponent).card = 2 := Finset.card_pair hc'ne.symm
      exact hcp ▸ Finset.card_le_card hpair
    have hsub : (merged.filter fun x ↦ f x = d) ⊆
        (Finset.univ.filter fun x ↦ f x = d) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hle := Finset.card_le_card hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Multi-round Borůvka query algorithm and full AGM correctness proof -/

/-- One Borůvka augmentation step operating purely on the round sketches `sk_r` and current graph
`H`: queries every connected component `C` of `H` and adds all decoded edges to `H`. -/
noncomputable def agmStep {n : ℕ} (seed : AgmRoundSeed n)
    (sk : Fin n → AgmRoundVertexSketch n) (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let edges : Finset (OrderedPair n) :=
    Finset.univ.biUnion fun c : H.ConnectedComponent ↦
      (agmRoundDecode n seed (∑ v ∈ compVertices H c, sk v)).toFinset
  exact H ⊔ graphOfPairs edges

/-- Run the first `r` Borůvka rounds (`0 ≤ r ≤ agmRounds n`) starting from the empty graph `⊥`. -/
noncomputable def agmRunPrefix {n : ℕ} (seeds : AgmSeed n) (sk : Fin n → AgmVertexSketch n) :
    (r : ℕ) → r ≤ agmRounds n → SimpleGraph (Fin n)
  | 0, _ => ⊥
  | r + 1, hr =>
    agmStep (seeds ⟨r, hr⟩) (fun v ↦ sk v ⟨r, hr⟩) (agmRunPrefix seeds sk r (Nat.le_of_succ_le hr))

/-- The full AGM spanning-forest query algorithm (`main.tex:385`): runs `agmRounds n` Borůvka
rounds and extracts an acyclic spanning forest. -/
noncomputable def agmQuery {n : ℕ} (seeds : AgmSeed n) (sk : Fin n → AgmVertexSketch n) :
    SimpleGraph (Fin n) :=
  extractSpanningForest (agmRunPrefix seeds sk (agmRounds n) le_rfl)

/-- Helper selecting `e` from an `Option (OrderedPair n)` iff it belongs to `cutEdges G S`. -/
private noncomputable def filterCutOption {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (o : Option (OrderedPair n)) : Finset (OrderedPair n) := by
  classical
  exact match o with
  | some e => if e ∈ cutEdges G S then {e} else ∅
  | none => ∅

/-- Idealized (false-positive-guarded) Borůvka step used in the probabilistic coupling proof:
adds only genuine crossing edges of `G`. -/
private noncomputable def agmIdealStep {n : ℕ} (G : SimpleGraph (Fin n)) (seed : AgmRoundSeed n)
    (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let edges : Finset (OrderedPair n) :=
    Finset.univ.biUnion fun c : H.ConnectedComponent ↦
      filterCutOption G (compVertices H c)
        (agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))))
  exact H ⊔ graphOfPairs edges

/-- Idealized prefix over `r` rounds taking a tuple of `r` independent round seeds. -/
private noncomputable def agmIdealRun {n : ℕ} (G : SimpleGraph (Fin n)) :
    {r : ℕ} → (Fin r → AgmRoundSeed n) → SimpleGraph (Fin n)
  | 0, _ => ⊥
  | r + 1, seeds => agmIdealStep G (seeds (Fin.last r)) (agmIdealRun G (Fin.init seeds))

private theorem agmIdealStep_le {n : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (seed : AgmRoundSeed n) :
    agmIdealStep G seed H ≤ G := by
  classical
  unfold agmIdealStep
  refine sup_le hHG ?_
  rw [graphOfPairs_le_iff]
  intro e he
  obtain ⟨c, -, hec⟩ := Finset.mem_biUnion.mp he
  unfold filterCutOption at hec
  cases hopt : agmRoundDecode n seed
      (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))) with
  | none => simp [hopt] at hec
  | some e' =>
    rw [hopt] at hec
    dsimp only at hec
    split_ifs at hec with hcut
    · have heq : e = e' := Finset.mem_singleton.mp hec
      exact ((mem_cutEdges G _ e').mp hcut).1 |> (heq ▸ ·)
    · simp at hec

private theorem agmIdealRun_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ {r : ℕ} (seeds : Fin r → AgmRoundSeed n), agmIdealRun G seeds ≤ G
  | 0, _ => bot_le
  | _ + 1, seeds => agmIdealStep_le (agmIdealRun_le G (Fin.init seeds)) _

/-- One-round expected excess-component contraction: `𝔼[excess(H')] ≤ (31 / 32) * excess(H)`. -/
private theorem expect_excessComp_agmIdealStep_le {n : ℕ} (hn : 2 ≤ n)
    {G H : SimpleGraph (Fin n)} (hHG : H ≤ G) :
    (𝔼 seed : AgmRoundSeed n, (excessComp G (agmIdealStep G seed H) : ℝ)) ≤
      ((31 : ℝ) / 32) * (excessComp G H : ℝ) := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let active : Finset H.ConnectedComponent :=
    Finset.univ.filter fun c ↦ (cutEdges G (compVertices H c)).Nonempty
  let succSet (seed : AgmRoundSeed n) : Finset H.ConnectedComponent :=
    active.filter fun c ↦
      ∃ e ∈ cutEdges G (compVertices H c),
        agmRoundDecode n seed (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))) =
          some e
  have hpt : ∀ seed : AgmRoundSeed n,
      (excessComp G (agmIdealStep G seed H) : ℝ) ≤
        (excessComp G H : ℝ) - ((succSet seed).card : ℝ) / 2 := by
    intro seed
    have hHH' : H ≤ agmIdealStep G seed H := le_sup_left
    have hH'G : agmIdealStep G seed H ≤ G := agmIdealStep_le hHG seed
    have hmerged : ∀ c ∈ succSet seed, ∃ c' : H.ConnectedComponent, c' ≠ c ∧
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHH') c' =
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hHH') c := by
      intro c hc
      obtain ⟨_, e, he_cut, he_dec⟩ := Finset.mem_filter.mp hc
      have he_mem : (agmIdealStep G seed H).Adj e.fst e.snd := by
        apply Or.inr
        rw [graphOfPairs_adj_iff]
        refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ?_⟩
        unfold filterCutOption
        rw [he_dec]
        simp [he_cut]
      have hcross := ((mem_cutEdges G (compVertices H c) e).mp he_cut).2
      by_cases h1 : e.fst ∈ compVertices H c
      · have h2 : e.snd ∉ compVertices H c := hcross.mp h1
        have hc1 : H.connectedComponentMk e.fst = c := (mem_compVertices H c e.fst).mp h1
        have hc2 : H.connectedComponentMk e.snd ≠ c := fun h ↦
          h2 ((mem_compVertices H c e.snd).mpr h)
        refine ⟨H.connectedComponentMk e.snd, hc2, ?_⟩
        rw [← hc1]
        exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable he_mem.symm)
      · have h2 : e.snd ∈ compVertices H c := not_not.mp fun hns ↦ h1 (hcross.mpr hns)
        have hc2 : H.connectedComponentMk e.snd = c := (mem_compVertices H c e.snd).mp h2
        have hc1 : H.connectedComponentMk e.fst ≠ c := fun h ↦
          h1 ((mem_compVertices H c e.fst).mpr h)
        refine ⟨H.connectedComponentMk e.fst, hc1, ?_⟩
        rw [← hc2]
        exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable he_mem)
    have hdrop := card_merged_le_two_mul_comp_drop hHH' (succSet seed) hmerged
    have hle1 := card_connectedComponent_le_of_le hH'G
    have hle2 := card_connectedComponent_le_of_le hHH'
    have hnat : 2 * excessComp G (agmIdealStep G seed H) + (succSet seed).card ≤
        2 * excessComp G H := by
      unfold excessComp; omega
    have hr : 2 * (excessComp G (agmIdealStep G seed H) : ℝ) + ((succSet seed).card : ℝ) ≤
        2 * (excessComp G H : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_succ : ((active.card : ℝ) / 16) ≤
      𝔼 seed : AgmRoundSeed n, ((succSet seed).card : ℝ) := by
    have hcard_eq : ∀ seed : AgmRoundSeed n,
        ((succSet seed).card : ℝ) =
          ∑ c ∈ active, if ∃ e ∈ cutEdges G (compVertices H c),
              agmRoundDecode n seed
                (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))) = some e
            then (1 : ℝ) else 0 := by
      intro seed
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hcond : ∃ e ∈ cutEdges G (compVertices H c),
          agmRoundDecode n seed
            (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))) = some e
      · simp [hcond]
      · simp [hcond]
    simp_rw [hcard_eq]
    rw [expect_sum_comm]
    calc (active.card : ℝ) / 16
        = ∑ _c ∈ active, ((1 : ℝ) / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ c ∈ active,
            𝔼 seed : AgmRoundSeed n, if ∃ e ∈ cutEdges G (compVertices H c),
                agmRoundDecode n seed
                  (agmRoundEncode n seed (cutIncidenceFin G (compVertices H c))) = some e
              then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          rw [Fintype.expect_boole]
          exact dens_agmRound_finds_edge_ge hn G (compVertices H c) (Finset.mem_filter.mp hc).2
  have hexp_le : (𝔼 seed : AgmRoundSeed n, (excessComp G (agmIdealStep G seed H) : ℝ)) ≤
      (excessComp G H : ℝ) - (𝔼 seed : AgmRoundSeed n, ((succSet seed).card : ℝ)) / 2 := by
    have h1 : (𝔼 seed : AgmRoundSeed n, (excessComp G (agmIdealStep G seed H) : ℝ)) ≤
        𝔼 seed : AgmRoundSeed n, ((excessComp G H : ℝ) - ((succSet seed).card : ℝ) / 2) :=
      expect_le_expect fun seed _ ↦ hpt seed
    rw [expect_sub_distrib, Fintype.expect_const,
      show (𝔼 seed : AgmRoundSeed n, ((succSet seed).card : ℝ) / 2) =
        (𝔼 seed : AgmRoundSeed n, ((succSet seed).card : ℝ)) / 2 by
          simp only [div_eq_mul_inv, expect_mul]] at h1
    exact h1
  have hact_ge : (excessComp G H : ℝ) ≤ (active.card : ℝ) := by
    exact_mod_cast excessComp_le_card_active hHG
  linarith

/-- Iterated expectation across `r` independent Borůvka rounds:
`𝔼[excessComp G (agmIdealRun G seeds)] ≤ (31 / 32)^r * n`. -/
private theorem expect_excessComp_agmIdealRun_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∀ r : ℕ, (𝔼 seeds : Fin r → AgmRoundSeed n, (excessComp G (agmIdealRun G seeds) : ℝ)) ≤
      ((31 : ℝ) / 32) ^ r * (n : ℝ) := by
  intro r
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    have hconst : (𝔼 seeds : Fin 0 → AgmRoundSeed n, (excessComp G (agmIdealRun G seeds) : ℝ)) =
        (excessComp G (⊥ : SimpleGraph (Fin n)) : ℝ) := by
      change (𝔼 _seeds : Fin 0 → AgmRoundSeed n, (excessComp G (⊥ : SimpleGraph (Fin n)) : ℝ)) = _
      exact Fintype.expect_const _
    rw [hconst]
    have hle : excessComp G (⊥ : SimpleGraph (Fin n)) ≤ n := by
      unfold excessComp
      let _ : Fintype (⊥ : SimpleGraph (Fin n)).ConnectedComponent := Fintype.ofFinite _
      have hsurj : Function.Surjective (⊥ : SimpleGraph (Fin n)).connectedComponentMk :=
        fun c ↦ Quot.exists_rep c
      have hcard : Nat.card (⊥ : SimpleGraph (Fin n)).ConnectedComponent ≤ n := by
        rw [Nat.card_eq_fintype_card]
        simpa using Fintype.card_le_of_surjective _ hsurj
      omega
    exact_mod_cast hle
  | succ r ih =>
    let e : (Fin (r + 1) → AgmRoundSeed n) ≃ AgmRoundSeed n × (Fin r → AgmRoundSeed n) :=
      (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ AgmRoundSeed n)).symm
    have heq : (𝔼 seeds : Fin (r + 1) → AgmRoundSeed n,
          (excessComp G (agmIdealRun G seeds) : ℝ)) =
        𝔼 p : AgmRoundSeed n × (Fin r → AgmRoundSeed n),
          (excessComp G (agmIdealStep G p.1 (agmIdealRun G p.2)) : ℝ) := by
      refine Fintype.expect_equiv e _ _ fun seeds ↦ ?_
      change (excessComp G (agmIdealStep G (seeds (Fin.last r))
          (agmIdealRun G (Fin.init seeds))) : ℝ) = _
      rfl
    rw [heq, Fintype.expect_prod_type, Finset.expect_comm]
    calc 𝔼 pref : Fin r → AgmRoundSeed n,
            𝔼 last : AgmRoundSeed n, (excessComp G (agmIdealStep G last (agmIdealRun G pref)) : ℝ)
        ≤ 𝔼 pref : Fin r → AgmRoundSeed n,
            ((31 : ℝ) / 32) * (excessComp G (agmIdealRun G pref) : ℝ) :=
          expect_le_expect fun pref _ ↦
            expect_excessComp_agmIdealStep_le hn (agmIdealRun_le G pref)
      _ = ((31 : ℝ) / 32) *
            𝔼 pref : Fin r → AgmRoundSeed n, (excessComp G (agmIdealRun G pref) : ℝ) :=
          (mul_expect _ _ _).symm
      _ ≤ ((31 : ℝ) / 32) * (((31 : ℝ) / 32) ^ r * (n : ℝ)) := by gcongr
      _ = ((31 : ℝ) / 32) ^ (r + 1) * (n : ℝ) := by rw [pow_succ']; ring

/-- Total AGM failure probability bound (`main.tex:310, 415`): for every `n ≥ 2` and every simple
graph `G : SimpleGraph (Fin n)`, `agmQuery` returns a valid spanning forest of `G` with error
probability at most `1 / (2 * (n : ℝ) ^ 6)` (which is `≤ min (16 * n⁻¹ ^ 6) ((1 / 2) * n⁻¹ ^ 5)`).
-/
theorem dens_agmQuery_err_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidablePred fun seeds : AgmSeed n ↦
      ¬ IsSpanningForest G (agmQuery seeds fun v ↦ agmEncode n seeds (vertexIncidenceFin G v))] :
    ((Finset.univ.filter fun seeds : AgmSeed n ↦
      ¬ IsSpanningForest G
        (agmQuery seeds fun v ↦ agmEncode n seeds (vertexIncidenceFin G v))).dens : ℝ) ≤
      1 / (2 * (n : ℝ) ^ 6) := by
  classical
  set L := agmRounds n
  set B := agmLevels n
  set m := n.choose 2
  set p := agmVerifyPrime n
  let prefOf (seeds : AgmSeed n) (r : ℕ) (hr : r ≤ L) : Fin r → AgmRoundSeed n :=
    fun i ↦ seeds ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  let evFP_round (r : Fin L) : Finset (AgmSeed n) :=
    Finset.univ.filter fun seeds ↦
      ∃ c : (agmIdealRun G (prefOf seeds r.val r.isLt.le)).ConnectedComponent,
        AgmCutFP G (compVertices (agmIdealRun G (prefOf seeds r.val r.isLt.le)) c) (seeds r)
  let evUnfin : Finset (AgmSeed n) :=
    Finset.univ.filter fun seeds ↦ excessComp G (agmIdealRun G seeds) ≠ 0
  let evBad : Finset (AgmSeed n) :=
    Finset.univ.filter fun seeds ↦
      ¬ IsSpanningForest G
        (agmQuery seeds fun v ↦ agmEncode n seeds (vertexIncidenceFin G v))
  have hcouple : ∀ (seeds : AgmSeed n),
      (∀ r : Fin L, seeds ∉ evFP_round r) →
      ∀ (r : ℕ) (hr : r ≤ L),
        agmRunPrefix seeds (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) r hr =
          agmIdealRun G (prefOf seeds r hr) := by
    intro seeds hnofp r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      have hinit : Fin.init (prefOf seeds (r + 1) hr) = prefOf seeds r (Nat.le_of_succ_le hr) := by
        funext i; rfl
      have hlast : prefOf seeds (r + 1) hr (Fin.last r) = seeds ⟨r, hr⟩ := rfl
      have hstep_eq :
          agmRunPrefix seeds (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) (r + 1) hr =
            agmStep (seeds ⟨r, hr⟩)
              (fun v ↦ agmRoundEncode n (seeds ⟨r, hr⟩) (vertexIncidenceFin G v))
              (agmRunPrefix seeds (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) r
                (Nat.le_of_succ_le hr)) := by
        change agmStep (seeds ⟨r, hr⟩)
            (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v) ⟨r, hr⟩)
            (agmRunPrefix seeds (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) r
              (Nat.le_of_succ_le hr)) = _
        simp_rw [agmEncode_apply]
      rw [hstep_eq]
      change agmStep (seeds ⟨r, hr⟩)
          (fun v ↦ agmRoundEncode n (seeds ⟨r, hr⟩) (vertexIncidenceFin G v))
          (agmRunPrefix seeds (fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) r
            (Nat.le_of_succ_le hr)) =
        agmIdealStep G (prefOf seeds (r + 1) hr (Fin.last r))
          (agmIdealRun G (Fin.init (prefOf seeds (r + 1) hr)))
      rw [hprev, hinit, hlast]
      set H := agmIdealRun G (prefOf seeds r (Nat.le_of_succ_le hr))
      unfold agmStep agmIdealStep
      dsimp only
      refine congrArg (H ⊔ graphOfPairs ·) ?_
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine exists_congr fun c ↦ ?_
      have hlin : ∑ v ∈ compVertices H c,
            agmRoundEncode n (seeds ⟨r, hr⟩) (vertexIncidenceFin G v) =
          agmRoundEncode n (seeds ⟨r, hr⟩) (cutIncidenceFin G (compVertices H c)) := by
        rw [← agmRoundEncode_sum, cutIncidenceFin_eq_sum]
      rw [hlin]
      have hnofp_c : ¬ AgmCutFP G (compVertices H c) (seeds ⟨r, hr⟩) := by
        intro hfp
        exact hnofp ⟨r, hr⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hfp⟩)
      unfold filterCutOption
      cases hdec : agmRoundDecode n (seeds ⟨r, hr⟩)
          (agmRoundEncode n (seeds ⟨r, hr⟩) (cutIncidenceFin G (compVertices H c))) with
      | none => simp
      | some e' =>
        have he'_cut : e' ∈ cutEdges G (compVertices H c) :=
          mem_cutEdges_of_agmRoundDecode_of_not_fp hnofp_c hdec
        simp [he'_cut]
  have hbad_sub : evBad ⊆ evUnfin ∪ Finset.univ.biUnion evFP_round := by
    intro seeds hseeds
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hfp : ∃ r : Fin L, seeds ∈ evFP_round r
    · right; obtain ⟨r, hr⟩ := hfp; exact ⟨r, Finset.mem_univ r, hr⟩
    · left
      push Not at hfp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
      have hnot := (Finset.mem_filter.mp hseeds).2
      have hrun := hcouple seeds hfp L le_rfl
      have hpref_eq : prefOf seeds L le_rfl = seeds := by funext i; rfl
      rw [hpref_eq] at hrun
      have hsf : IsSpanningForest G
          (agmQuery seeds fun v ↦ agmEncode n seeds (vertexIncidenceFin G v)) := by
        unfold agmQuery
        rw [hrun]
        exact isSpanningForest_extract_of_reachable_eq (agmIdealRun_le G seeds)
          (reachable_eq_of_excessComp_eq_zero (agmIdealRun_le G seeds) h0)
      exact hnot hsf
  have hunfin_dens : (evUnfin.dens : ℝ) ≤ ((31 : ℝ) / 32) ^ L * (n : ℝ) := by
    have hmarkov : (evUnfin.dens : ℝ) ≤
        𝔼 seeds : AgmSeed n, (excessComp G (agmIdealRun G seeds) : ℝ) := by
      rw [← Fintype.expect_boole (𝕜 := ℝ)]
      refine expect_le_expect fun seeds _ ↦ ?_
      split_ifs with hne
      · exact_mod_cast Nat.pos_of_ne_zero hne
      · positivity
    exact hmarkov.trans (expect_excessComp_agmIdealRun_le hn G L)
  have hfp_round_dens : ∀ r : Fin L,
      ((evFP_round r).dens : ℝ) ≤ (n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ) := by
    intro r
    let splitEquiv : AgmSeed n ≃
        (AgmRoundSeed n) × ({ i : Fin L // i ≠ r } → AgmRoundSeed n) :=
      Equiv.piSplitAt r (fun _ : Fin L ↦ AgmRoundSeed n)
    rw [← Fintype.expect_boole (𝕜 := ℝ)]
    have hmem_iff : (𝔼 s : AgmSeed n,
          if ∃ c : (agmIdealRun G (prefOf s r.val r.isLt.le)).ConnectedComponent,
              AgmCutFP G (compVertices (agmIdealRun G (prefOf s r.val r.isLt.le)) c) (s r)
            then (1 : ℝ) else 0) =
        𝔼 s : AgmSeed n, if s ∈ evFP_round r then (1 : ℝ) else 0 := by
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      simp [evFP_round]
    have hreidx : (𝔼 s : AgmSeed n, if s ∈ evFP_round r then (1 : ℝ) else 0) =
        𝔼 q : AgmRoundSeed n × ({ i : Fin L // i ≠ r } → AgmRoundSeed n),
          if splitEquiv.symm q ∈ evFP_round r then (1 : ℝ) else 0 :=
      Fintype.expect_equiv splitEquiv _ _ fun s ↦ by simp
    rw [hmem_iff, hreidx, Fintype.expect_prod_type, Finset.expect_comm]
    refine expect_le Finset.univ_nonempty fun rest _ ↦ ?_
    let H₀ : SimpleGraph (Fin n) :=
      agmIdealRun G (fun i : Fin r.val ↦
        rest ⟨⟨i.val, lt_trans i.isLt r.isLt⟩, by
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega⟩)
    have hH_const : ∀ s_r : AgmRoundSeed n,
        agmIdealRun G (prefOf (splitEquiv.symm (s_r, rest)) r.val r.isLt.le) = H₀ := by
      intro s_r
      congr 1
      funext i
      have hne : (⟨i.val, lt_trans i.isLt r.isLt⟩ : Fin L) ≠ r := by
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      simp only [prefOf, splitEquiv, Equiv.piSplitAt_symm_apply, hne, ↓reduceDIte]
    let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
    have hbound_rest : (𝔼 s_r : AgmRoundSeed n,
        if splitEquiv.symm (s_r, rest) ∈ evFP_round r then (1 : ℝ) else 0) ≤
        ((Finset.univ.filter fun s_r : AgmRoundSeed n ↦
          ∃ c : H₀.ConnectedComponent, AgmCutFP G (compVertices H₀ c) s_r).dens : ℝ) := by
      rw [← Fintype.expect_boole (𝕜 := ℝ)]
      refine expect_le_expect fun s_r _ ↦ ?_
      have hiff : splitEquiv.symm (s_r, rest) ∈ evFP_round r ↔
          ∃ c : H₀.ConnectedComponent, AgmCutFP G (compVertices H₀ c) s_r := by
        simp only [evFP_round, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsr : splitEquiv.symm (s_r, rest) r = s_r := by
          simp [splitEquiv, Equiv.piSplitAt_symm_apply]
        rw [hsr, hH_const s_r]
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (hiff.mp h1))
      · norm_num
      · exact le_rfl
    refine hbound_rest.trans ?_
    let badC (c : H₀.ConnectedComponent) : Finset (AgmRoundSeed n) :=
      Finset.univ.filter (AgmCutFP G (compVertices H₀ c))
    have hsubC : (Finset.univ.filter fun s_r : AgmRoundSeed n ↦
        ∃ c : H₀.ConnectedComponent, AgmCutFP G (compVertices H₀ c) s_r) ⊆
        Finset.univ.biUnion badC := by
      intro s_r hs
      obtain ⟨-, c, hc⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc⟩⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card (AgmRoundSeed n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard_cc : Fintype.card H₀.ConnectedComponent ≤ n := by
      have hsurj : Function.Surjective H₀.connectedComponentMk := fun c ↦ Quot.exists_rep c
      simpa using Fintype.card_le_of_surjective _ hsurj
    have hsum_dens : ((Finset.univ.filter fun s_r : AgmRoundSeed n ↦
          ∃ c : H₀.ConnectedComponent, AgmCutFP G (compVertices H₀ c) s_r).dens : ℝ) ≤
        ∑ c : H₀.ConnectedComponent, ((badC c).dens : ℝ) := by
      have hc : ((Finset.univ.filter fun s_r : AgmRoundSeed n ↦
            ∃ c : H₀.ConnectedComponent, AgmCutFP G (compVertices H₀ c) s_r).card : ℝ) ≤
          ∑ c : H₀.ConnectedComponent, ((badC c).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsubC).trans Finset.card_biUnion_le
      simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hc hcard_pos.le
    calc _ ≤ ∑ c : H₀.ConnectedComponent, ((badC c).dens : ℝ) := hsum_dens
      _ ≤ ∑ _c : H₀.ConnectedComponent, ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum fun c _ ↦ dens_agmCutFP_le G (compVertices H₀ c)
      _ = (Fintype.card H₀.ConnectedComponent : ℝ) *
            (((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) := by simp
      _ ≤ (n : ℝ) * (((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) := by gcongr
      _ = (n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ) := by ring
  have hterm1 : ((31 : ℝ) / 32) ^ L * (n : ℝ) ≤ 1 / (4 * (n : ℝ) ^ 6) := by
    have h22 : ((31 : ℝ) / 32) ^ 22 ≤ (1 : ℝ) / 2 := by norm_num
    have hL_ge : 22 * (9 * (Nat.clog 2 n + 1)) ≤ L := agmRounds_ge hn
    have hpow1 : ((31 : ℝ) / 32) ^ L ≤ ((1 : ℝ) / 2) ^ (9 * (Nat.clog 2 n + 1)) := by
      calc ((31 : ℝ) / 32) ^ L
          ≤ ((31 : ℝ) / 32) ^ (22 * (9 * (Nat.clog 2 n + 1))) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_ge
        _ = (((31 : ℝ) / 32) ^ 22) ^ (9 * (Nat.clog 2 n + 1)) := pow_mul _ _ _
        _ ≤ ((1 : ℝ) / 2) ^ (9 * (Nat.clog 2 n + 1)) :=
            pow_le_pow_left₀ (by positivity) h22 _
    have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have h2_ge : (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n + 1) := by
      rw [pow_succ']; linarith
    have hpow2 : ((1 : ℝ) / 2) ^ (9 * (Nat.clog 2 n + 1)) ≤ 1 / (4 * (n : ℝ) ^ 7) := by
      rw [one_div, inv_pow, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have hn9_nn : (0 : ℝ) ≤ (n : ℝ) ^ 9 := by positivity
      calc 4 * (n : ℝ) ^ 7 ≤ 4 * (n : ℝ) ^ 9 := by
            gcongr
            · exact_mod_cast (by omega : 1 ≤ n)
            · norm_num
        _ ≤ (2 : ℝ) ^ 9 * (n : ℝ) ^ 9 := by linarith
        _ = (2 * (n : ℝ)) ^ 9 := (mul_pow 2 (n : ℝ) 9).symm
        _ ≤ ((2 : ℝ) ^ (Nat.clog 2 n + 1)) ^ 9 := pow_le_pow_left₀ (by positivity) h2_ge 9
        _ = (2 : ℝ) ^ (9 * (Nat.clog 2 n + 1)) := by rw [← pow_mul, mul_comm]
    calc ((31 : ℝ) / 32) ^ L * (n : ℝ)
        ≤ (1 / (4 * (n : ℝ) ^ 7)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (by positivity)
      _ = 1 / (4 * (n : ℝ) ^ 6) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
  have hterm2 : (L : ℝ) * ((n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) ≤
      1 / (4 * (n : ℝ) ^ 6) := by
    have hL_le : L ≤ 400 * n := agmRounds_le hn
    have hB_le : B + 1 ≤ 4 * n := agmLevels_succ_le hn
    have hm_le : m ≤ n ^ 2 := by
      rw [show m = n.choose 2 from rfl, Nat.choose_two_right]
      calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    have hp_ge : 2 ^ 16 * n ^ 12 < p := by
      have hlt : 2 ^ 16 * (max n 2) ^ 12 < p := lt_agmVerifyPrime n
      rwa [max_eq_left hn] at hlt
    have hnat : L * n * (B + 1) * m * (4 * n ^ 6) ≤ p := by
      have hn11 : n ^ 11 * 6400 ≤ 2 ^ 16 * n ^ 12 := by
        have hpow : n ^ 12 = n ^ 11 * n := by ring
        rw [hpow]
        nlinarith [Nat.one_le_pow 11 n (by omega)]
      calc L * n * (B + 1) * m * (4 * n ^ 6)
          ≤ (400 * n) * n * (4 * n) * (n ^ 2) * (4 * n ^ 6) := by gcongr
        _ = n ^ 11 * 6400 := by ring
        _ ≤ 2 ^ 16 * n ^ 12 := hn11
        _ ≤ p := hp_ge.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (agmVerifyPrime_prime n).pos
    have hn6_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 6 := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hp_pos hn6_pos, one_mul]
    have hnat_r :
        (L : ℝ) * (n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) * (4 * (n : ℝ) ^ 6) ≤ (p : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (AgmSeed n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hunion : (evBad.dens : ℝ) ≤
      (evUnfin.dens : ℝ) + ∑ r : Fin L, ((evFP_round r).dens : ℝ) := by
    have hc : (evBad.card : ℝ) ≤
        (evUnfin.card : ℝ) + ∑ r : Fin L, ((evFP_round r).card : ℝ) := by
      have h1 : evBad.card ≤ (evUnfin ∪ Finset.univ.biUnion evFP_round).card :=
        Finset.card_le_card hbad_sub
      have h2 : (evUnfin ∪ Finset.univ.biUnion evFP_round).card ≤
          evUnfin.card + (Finset.univ.biUnion evFP_round).card :=
        Finset.card_union_le _ _
      have h3 : (Finset.univ.biUnion evFP_round).card ≤ ∑ r : Fin L, (evFP_round r).card :=
        Finset.card_biUnion_le
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hc hcard_pos.le
  have heq_bad : (evBad.dens : ℝ) =
      ((Finset.univ.filter fun seeds : AgmSeed n ↦
        ¬ IsSpanningForest G
          (agmQuery seeds fun v ↦ agmEncode n seeds (vertexIncidenceFin G v))).dens : ℝ) := by
    congr 2
  rw [← heq_bad]
  calc (evBad.dens : ℝ)
      ≤ (evUnfin.dens : ℝ) + ∑ r : Fin L, ((evFP_round r).dens : ℝ) := hunion
    _ ≤ ((31 : ℝ) / 32) ^ L * (n : ℝ) +
          ∑ _r : Fin L, ((n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) :=
        add_le_add hunfin_dens (Finset.sum_le_sum fun r _ ↦ hfp_round_dens r)
    _ = ((31 : ℝ) / 32) ^ L * (n : ℝ) +
          (L : ℝ) * ((n : ℝ) * ((B + 1 : ℕ) : ℝ) * (m : ℝ) / (p : ℝ)) := by simp
    _ ≤ 1 / (4 * (n : ℝ) ^ 6) + 1 / (4 * (n : ℝ) ^ 6) := add_le_add hterm1 hterm2
    _ = 1 / (2 * (n : ℝ) ^ 6) := by ring

end Papers.arxiv_2510_16336
