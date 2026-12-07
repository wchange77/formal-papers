module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Mendlovic, Yossi Matias, "Existence of
   Deadlock-Free Routing for Arbitrary Networks", arXiv:2503.04583 (v1),
   https://arxiv.org/abs/2503.04583v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.InArborescence
public import Papers.arxiv_2503_04583.Examples
public import Papers.arxiv_2503_04583.MainTheorem
public import Papers.arxiv_2503_04583.Routing
public import Papers.arxiv_2503_04583.VirtualChannels

/-!
# Counterexamples, Operational Deadlock Witness, and Parallel-Channel Sharpness

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
concrete negative, deadlock-inhabitation, virtual-channel, and multigraph sharpness witnesses
accompanying Uri Mendlovic and Yossi Matias, *Existence of Deadlock-Free Routing for Arbitrary
Networks*, `arXiv:2503.04583v1` (`main.tex`):

1. **Negative witness, operational deadlock, and virtual-channel recovery on the directed 4-cycle**:
   the strongly connected 4-edge network `directedFourCycle` admits neither edge-disjoint rooted in-
   and out-arborescences (`not_exists_disjoint_arborescences_directedFourCycle`) nor any
   deadlock-free routing scheme (`not_exists_isDeadlockFree_routing_directedFourCycle`); an explicit
   cyclic routing `fourCycleRouting` realizes an explicit `Deadlock` (`fourCycleDeadlock`), whereas
   splitting channels via `splitVirtualChannels directedFourCycle 2` or `3` restores deadlock-free
   (and optimal-length) routing.
2. **Parallel-channel multigraph sharpness witness**: channel family `ParallelChannelHom` and
   4-channel network `parallelChannelNetwork` on `Fin 3` with distinct parallel channels
   `parE12Zero, parE12One : 1 → 2`, admitting edge-disjoint rooted in- and out-arborescences and
   deadlock-free routing (`exists_isDeadlockFree_routing_parallelChannelNetwork`), whereas deleting
   `parE12One` leaves a strongly connected 3-channel network admitting neither
   (`not_exists_isDeadlockFree_routing_erase_parE12One`).

## Main declarations

* `Papers.arxiv_2503_04583.directedFourCycle`,
  `Papers.arxiv_2503_04583.card_directedFourCycle`,
  `Papers.arxiv_2503_04583.isStronglyConnected_directedFourCycle`,
  `Papers.arxiv_2503_04583.not_exists_disjoint_arborescences_directedFourCycle`,
  `Papers.arxiv_2503_04583.not_exists_isDeadlockFree_routing_directedFourCycle`,
  `Papers.arxiv_2503_04583.fourCycleRouting`,
  `Papers.arxiv_2503_04583.fourCycleDeadlock`,
  `Papers.arxiv_2503_04583.not_isDeadlockFree_fourCycleRouting`,
  `Papers.arxiv_2503_04583.exists_isDeadlockFree_splitVirtualChannels_two_directedFourCycle`,
  `Papers.arxiv_2503_04583.exists_optimal_isDeadlockFree_splitVirtualChannels_directedFourCycle`
* `Papers.arxiv_2503_04583.ParallelChannelHom`,
  `Papers.arxiv_2503_04583.instDecidableEqParallelChannelHom`,
  `Papers.arxiv_2503_04583.parE01`, `Papers.arxiv_2503_04583.parE20`,
  `Papers.arxiv_2503_04583.parE12Zero`, `Papers.arxiv_2503_04583.parE12One`,
  `Papers.arxiv_2503_04583.parE12Zero_ne_parE12One`,
  `Papers.arxiv_2503_04583.parallelChannelNetwork`,
  `Papers.arxiv_2503_04583.card_parallelChannelNetwork`,
  `Papers.arxiv_2503_04583.isStronglyConnected_parallelChannelNetwork`,
  `Papers.arxiv_2503_04583.parallelInTree`, `Papers.arxiv_2503_04583.parallelOutTree`,
  `Papers.arxiv_2503_04583.exists_disjoint_arborescences_parallelChannelNetwork`,
  `Papers.arxiv_2503_04583.exists_isDeadlockFree_routing_parallelChannelNetwork`,
  `Papers.arxiv_2503_04583.card_erase_parE12One`,
  `Papers.arxiv_2503_04583.isStronglyConnected_erase_parE12One`,
  `Papers.arxiv_2503_04583.not_exists_disjoint_arborescences_erase_parE12One`,
  `Papers.arxiv_2503_04583.not_exists_isDeadlockFree_routing_erase_parE12One`

## Source correspondence

Source file: `main.tex`:

* Section 1 (line 165): `exists_isDeadlockFree_splitVirtualChannels_two_directedFourCycle`,
  `exists_optimal_isDeadlockFree_splitVirtualChannels_directedFourCycle`.
* Section 1 (lines 56–59): `fourCycleRouting`, `fourCycleDeadlock`,
  `not_isDeadlockFree_fourCycleRouting`.
* Section 2 (`\label{thm:main}`, lines 171–174): `directedFourCycle`,
  `isStronglyConnected_directedFourCycle`, `not_exists_disjoint_arborescences_directedFourCycle`,
  `not_exists_isDeadlockFree_routing_directedFourCycle`.
* Section 2 (line 168): `ParallelChannelHom`, `parallelChannelNetwork`,
  `exists_disjoint_arborescences_parallelChannelNetwork`,
  `exists_isDeadlockFree_routing_parallelChannelNetwork`,
  `not_exists_disjoint_arborescences_erase_parE12One`,
  `not_exists_isDeadlockFree_routing_erase_parE12One`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04583

open Finset TauCeti Combinatorics.Network

/-! ### Private Combinatorial Helpers -/

section Helpers

private lemma directedReachable_of_mem {V : Type*} {Q : V → V → Type*}
    {F : Finset (Σ u v, Q u v)} {u v : V} (e : Q u v) (h : (⟨u, v, e⟩ : Σ x y, Q x y) ∈ F) :
    DirectedReachable F u v :=
  (ReachableWithout.refl _ u).tail e (by simpa using h)

private lemma card_eq_sub_one_of_isRootedArborescence {V : Type*} {Q : V → V → Type*}
    [Fintype V] {r : V} {T : Finset (Σ u v, Q u v)} (hT : IsRootedArborescence r T) :
    T.card = Fintype.card V - 1 := by
  classical
  have hbr : IsBranching T :=
    ((isArborescence_iff T).mp ((isRootedArborescence_iff r T).mp hT).1).1
  rw [hbr.card_eq_card_headSet, hT.headSet_eq_erase,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

private lemma card_eq_sub_one_of_isRootedInArborescence {V : Type*} {Q : V → V → Type*}
    [Fintype V] {r : V} {T : Finset (Σ u v, Q u v)} (hT : IsRootedInArborescence r T) :
    T.card = Fintype.card V - 1 := by
  rw [← card_reverseArcs T]
  exact card_eq_sub_one_of_isRootedArborescence ((isRootedArborescence_reverseArcs_iff r T).mpr hT)

private lemma two_mul_card_sub_one_le_of_disjoint_arborescences {V : Type*} {Q : V → V → Type*}
    [Fintype V] {E T₁ T₂ : Finset (Σ u v, Q u v)} {r : V}
    (h₁ : T₁ ⊆ E) (h₂ : T₂ ⊆ E) (hd : Disjoint T₁ T₂)
    (hin : IsRootedInArborescence r T₁) (hout : IsRootedArborescence r T₂) :
    2 * (Fintype.card V - 1) ≤ E.card := by
  classical
  have hcard : (T₁ ∪ T₂).card ≤ E.card := Finset.card_le_card (Finset.union_subset h₁ h₂)
  rw [Finset.card_union_of_disjoint hd, card_eq_sub_one_of_isRootedInArborescence hin,
    card_eq_sub_one_of_isRootedArborescence hout] at hcard
  omega

end Helpers

/-! ### 1. Directed 4-Cycle Counterexample, Deadlock Witness, and Virtual-Channel Recovery -/

section DirectedFourCycle

/-- The directed 4-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4` with `4` channels. -/
def directedFourCycle : Finset (Σ _ _ : Fin 4, Unit) := {exE12, exE23, exE34, exE41}

theorem directedFourCycle_def : directedFourCycle = {exE12, exE23, exE34, exE41} := rfl

/-- The directed 4-cycle `directedFourCycle` contains exactly `4` channels. -/
@[simp]
theorem card_directedFourCycle : directedFourCycle.card = 4 := by decide

/-- The directed 4-cycle `directedFourCycle` is strongly connected on `Fin 4`. -/
theorem isStronglyConnected_directedFourCycle : IsStronglyConnected directedFourCycle := by
  rw [isStronglyConnected_iff]
  have h01 : DirectedReachable directedFourCycle 0 1 := directedReachable_of_mem () (by decide)
  have h12 : DirectedReachable directedFourCycle 1 2 := directedReachable_of_mem () (by decide)
  have h23 : DirectedReachable directedFourCycle 2 3 := directedReachable_of_mem () (by decide)
  have h30 : DirectedReachable directedFourCycle 3 0 := directedReachable_of_mem () (by decide)
  have hto0 : ∀ u : Fin 4, DirectedReachable directedFourCycle u 0 := by
    intro u; fin_cases u
    exacts [ReachableWithout.refl _ 0, h12.trans (h23.trans h30), h23.trans h30, h30]
  have hfrom0 : ∀ v : Fin 4, DirectedReachable directedFourCycle 0 v := by
    intro v; fin_cases v
    exacts [ReachableWithout.refl _ 0, h01, h01.trans h12, h01.trans (h12.trans h23)]
  exact fun u v ↦ (hto0 u).trans (hfrom0 v)

/-- The 4-edge strongly connected network `directedFourCycle` contains no pair of edge-disjoint
spanning in- and out-arborescences rooted at a common vertex: any two such trees on `Fin 4` would
require `3 + 3 = 6 > 4` channels. -/
theorem not_exists_disjoint_arborescences_directedFourCycle :
    ¬ ∃ (v : Fin 4) (T_in T_out : Finset (Σ _ _ : Fin 4, Unit)),
      T_in ⊆ directedFourCycle ∧ T_out ⊆ directedFourCycle ∧ Disjoint T_in T_out ∧
      IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  rintro ⟨v, T_in, T_out, hin_sub, hout_sub, hdisj, hin, hout⟩
  have hle := two_mul_card_sub_one_le_of_disjoint_arborescences hin_sub hout_sub hdisj hin hout
  rw [Fintype.card_fin, card_directedFourCycle] at hle
  omega

private lemma mem_directedFourCycle_cases (e : ↥directedFourCycle) :
    e = ⟨exE12, by decide⟩ ∨ e = ⟨exE23, by decide⟩ ∨
    e = ⟨exE34, by decide⟩ ∨ e = ⟨exE41, by decide⟩ := by revert e; decide

private lemma eq_of_mem_directedFourCycle_source (e : ↥directedFourCycle) :
    (e.1.1 = 0 → e = ⟨exE12, by decide⟩) ∧ (e.1.1 = 1 → e = ⟨exE23, by decide⟩) ∧
    (e.1.1 = 2 → e = ⟨exE34, by decide⟩) ∧ (e.1.1 = 3 → e = ⟨exE41, by decide⟩) := by
  rcases mem_directedFourCycle_cases e with rfl | rfl | rfl | rfl <;>
    simp [exE12_def, exE23_def, exE34_def, exE41_def]

private lemma dependencyDigraph_adj_of_unique_steps (R : Routing directedFourCycle)
    {s m t : Fin 4} {c₁ c₂ : ↥directedFourCycle} (hst : s ≠ t) (hmt : m ≠ t)
    (hm : c₁.1.2.1 = m)
    (huniq₁ : ∀ e : ↥directedFourCycle, e.1.1 = s → e = c₁)
    (huniq₂ : ∀ e : ↥directedFourCycle, e.1.1 = m → e = c₂) :
    R.dependencyDigraph.Adj c₁ c₂ := by
  have hpos : 0 < (R.routeChannels s t).length := by
    rw [R.length_routeChannels]
    exact Nat.pos_of_ne_zero fun h0 ↦ hst <|
      @Quiver.Path.eq_of_length_zero (Fin 4) ⟨ArrowSubgraph.restrictHom directedFourCycle⟩
        s t (R.route s t) h0
  have h0 : (R.routeChannels s t)[0] = c₁ := huniq₁ _ (R.routeChannels_head_source hpos)
  have hgt1 : 0 + 1 < (R.routeChannels s t).length := by
    by_contra hle
    have hlast := R.routeChannels_last_target hpos
    have hidx : (R.routeChannels s t)[(R.routeChannels s t).length - 1] =
        (R.routeChannels s t)[0] := by congr 1; omega
    rw [hidx, h0, hm] at hlast
    exact hmt hlast
  have hsrc1 : ((R.routeChannels s t)[0 + 1]).1.1 = m := by
    rw [← R.routeChannels_target_eq_source hgt1, h0, hm]
  exact ⟨s, t, 0, hgt1, h0, huniq₂ _ hsrc1⟩

/-- The strongly connected 4-cycle `directedFourCycle` admits no deadlock-free deterministic
routing scheme: the routes `0 → 2`, `1 → 3`, `2 → 0`, and `3 → 1` force the 4-cycle of channel
dependencies `exE12 → exE23 → exE34 → exE41 → exE12`. -/
theorem not_exists_isDeadlockFree_routing_directedFourCycle :
    ¬ ∃ R : Routing directedFourCycle, R.IsDeadlockFree := by
  rintro ⟨R, hR⟩
  let c12 : ↥directedFourCycle := ⟨exE12, by decide⟩
  let c23 : ↥directedFourCycle := ⟨exE23, by decide⟩
  let c34 : ↥directedFourCycle := ⟨exE34, by decide⟩
  let c41 : ↥directedFourCycle := ⟨exE41, by decide⟩
  have h12_23 : R.dependencyDigraph.Adj c12 c23 :=
    dependencyDigraph_adj_of_unique_steps R (s := 0) (m := 1) (t := 2) (by decide) (by decide) rfl
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).1)
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.1)
  have h23_34 : R.dependencyDigraph.Adj c23 c34 :=
    dependencyDigraph_adj_of_unique_steps R (s := 1) (m := 2) (t := 3) (by decide) (by decide) rfl
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.1)
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.2.1)
  have h34_41 : R.dependencyDigraph.Adj c34 c41 :=
    dependencyDigraph_adj_of_unique_steps R (s := 2) (m := 3) (t := 0) (by decide) (by decide) rfl
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.2.1)
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.2.2)
  have h41_12 : R.dependencyDigraph.Adj c41 c12 :=
    dependencyDigraph_adj_of_unique_steps R (s := 3) (m := 0) (t := 1) (by decide) (by decide) rfl
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).2.2.2)
      (fun e ↦ (eq_of_mem_directedFourCycle_source e).1)
  have hcyc : Relation.TransGen R.dependencyDigraph.Adj c12 c12 :=
    (((Relation.TransGen.single h12_23).tail h23_34).tail h34_41).tail h41_12
  exact (R.isDeadlockFree_iff_isAcyclic_dependencyDigraph.mp hR).not_transGen_self c12 hcyc

/-- Shortest-path deterministic routing along the directed 4-cycle `directedFourCycle`. -/
def fourCycleRouting : Routing directedFourCycle where
  route s t :=
    let e12 : ArrowSubgraph.restrictHom directedFourCycle 0 1 := ⟨(), by decide⟩
    let e23 : ArrowSubgraph.restrictHom directedFourCycle 1 2 := ⟨(), by decide⟩
    let e34 : ArrowSubgraph.restrictHom directedFourCycle 2 3 := ⟨(), by decide⟩
    let e41 : ArrowSubgraph.restrictHom directedFourCycle 3 0 := ⟨(), by decide⟩
    match s, t with
    | 0, 0 => ArrowWalk.nil 0 | 0, 1 => (ArrowWalk.nil 0).cons e12
    | 0, 2 => ((ArrowWalk.nil 0).cons e12).cons e23
    | 0, 3 => (((ArrowWalk.nil 0).cons e12).cons e23).cons e34
    | 1, 0 => (((ArrowWalk.nil 1).cons e23).cons e34).cons e41
    | 1, 1 => ArrowWalk.nil 1 | 1, 2 => (ArrowWalk.nil 1).cons e23
    | 1, 3 => ((ArrowWalk.nil 1).cons e23).cons e34
    | 2, 0 => ((ArrowWalk.nil 2).cons e34).cons e41
    | 2, 1 => (((ArrowWalk.nil 2).cons e34).cons e41).cons e12
    | 2, 2 => ArrowWalk.nil 2 | 2, 3 => (ArrowWalk.nil 2).cons e34
    | 3, 0 => (ArrowWalk.nil 3).cons e41
    | 3, 1 => ((ArrowWalk.nil 3).cons e41).cons e12
    | 3, 2 => (((ArrowWalk.nil 3).cons e41).cons e12).cons e23
    | 3, 3 => ArrowWalk.nil 3

/-- Explicit operational deadlock on `fourCycleRouting`, realized by four two-hop packets occupying
all four channels of `directedFourCycle`. -/
def fourCycleDeadlock : Deadlock fourCycleRouting where
  occupied := directedFourCycle.attach
  occupied_nonempty := ⟨⟨exE12, by decide⟩, Finset.mem_attach _ _⟩
  holder e _ :=
    match e.1.1 with
    | 0 => ⟨0, 2, 0, by simp [fourCycleRouting, Routing.routeChannels_def]⟩
    | 1 => ⟨1, 3, 0, by simp [fourCycleRouting, Routing.routeChannels_def]⟩
    | 2 => ⟨2, 0, 0, by simp [fourCycleRouting, Routing.routeChannels_def]⟩
    | 3 => ⟨3, 1, 0, by simp [fourCycleRouting, Routing.routeChannels_def]⟩
  currentChannel_holder e _ := by
    rcases mem_directedFourCycle_cases e with rfl | rfl | rfl | rfl <;>
      simp [InTransitPacket.currentChannel_def, fourCycleRouting, Routing.routeChannels_def,
        exE12_def, exE23_def, exE34_def, exE41_def]
  nextChannel_holder_mem e _ := Finset.mem_attach _ _

/-- `fourCycleRouting` is not deadlock-free, witnessed explicitly by `fourCycleDeadlock`. -/
theorem not_isDeadlockFree_fourCycleRouting : ¬ fourCycleRouting.IsDeadlockFree :=
  (fourCycleRouting.not_isDeadlockFree_iff).mpr ⟨fourCycleDeadlock⟩

/-- Although `directedFourCycle` admits no deadlock-free routing on a single channel per link,
splitting each channel into `2` virtual channels yields a deadlock-free routing scheme. -/
theorem exists_isDeadlockFree_splitVirtualChannels_two_directedFourCycle :
    ∃ R : Routing (splitVirtualChannels directedFourCycle 2), R.IsDeadlockFree :=
  exists_isDeadlockFree_routing_splitVirtualChannels_two isStronglyConnected_directedFourCycle

/-- Splitting each channel of `directedFourCycle` (which has diameter `3`) into `3` virtual channels
yields a shortest-path deadlock-free routing scheme. -/
theorem exists_optimal_isDeadlockFree_splitVirtualChannels_directedFourCycle :
    ∃ R : Routing (splitVirtualChannels directedFourCycle 3), R.IsDeadlockFree ∧
      ∀ (s t : Fin 4) (p : ArrowWalk (ArrowSubgraph.restrictHom directedFourCycle) s t),
        (R.route s t).length ≤ p.length := by
  refine exists_optimal_isDeadlockFree_routing_splitVirtualChannels 3 fun s t ↦
    ⟨fourCycleRouting.route s t, ?_⟩
  fin_cases s <;> fin_cases t <;> decide

end DirectedFourCycle

/-! ### 2. Parallel-Channel Multigraph Witness -/

section ParallelChannelWitness

/-- Directed channel family on `Fin 3` having a single channel `0 → 1`, a single channel `2 → 0`,
two distinct parallel channels `1 → 2` (`Fin 2`), and `Empty` elsewhere. -/
def ParallelChannelHom : Fin 3 → Fin 3 → Type
  | 0, 1 | 2, 0 => Unit | 1, 2 => Fin 2 | _, _ => Empty

/-- Computational decidable equality on `ParallelChannelHom u v` for all `u v : Fin 3`. -/
instance instDecidableEqParallelChannelHom :
    ∀ u v : Fin 3, DecidableEq (ParallelChannelHom u v)
  | 0, 1 | 2, 0 => inferInstanceAs (DecidableEq Unit)
  | 1, 2 => inferInstanceAs (DecidableEq (Fin 2))
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 1 | 2, 2 => inferInstanceAs (DecidableEq Empty)

/-- The unique channel `0 → 1` in `ParallelChannelHom`. -/
def parE01 : Σ u v, ParallelChannelHom u v := ⟨0, 1, ()⟩
theorem parE01_def : parE01 = ⟨0, 1, ()⟩ := rfl

/-- The unique channel `2 → 0` in `ParallelChannelHom`. -/
def parE20 : Σ u v, ParallelChannelHom u v := ⟨2, 0, ()⟩
theorem parE20_def : parE20 = ⟨2, 0, ()⟩ := rfl

/-- The first parallel channel `1 → 2` (`0 : Fin 2`) in `ParallelChannelHom`. -/
def parE12Zero : Σ u v, ParallelChannelHom u v := ⟨1, 2, (0 : Fin 2)⟩
theorem parE12Zero_def : parE12Zero = ⟨1, 2, (0 : Fin 2)⟩ := rfl

/-- The second parallel channel `1 → 2` (`1 : Fin 2`) in `ParallelChannelHom`. -/
def parE12One : Σ u v, ParallelChannelHom u v := ⟨1, 2, (1 : Fin 2)⟩
theorem parE12One_def : parE12One = ⟨1, 2, (1 : Fin 2)⟩ := rfl

/-- The two parallel channels `parE12Zero` and `parE12One` between `1` and `2` are distinct. -/
theorem parE12Zero_ne_parE12One : parE12Zero ≠ parE12One := by decide

/-- The 4-channel multigraph network on `Fin 3` containing `0 → 1`, `2 → 0`, and both parallel
channels `parE12Zero, parE12One : 1 → 2`. -/
def parallelChannelNetwork : Finset (Σ u v, ParallelChannelHom u v) :=
  {parE01, parE20, parE12Zero, parE12One}
theorem parallelChannelNetwork_def :
    parallelChannelNetwork = {parE01, parE20, parE12Zero, parE12One} := rfl

/-- `parallelChannelNetwork` contains `4` channels. -/
@[simp] theorem card_parallelChannelNetwork : parallelChannelNetwork.card = 4 := by decide

/-- Deleting the second parallel channel `parE12One` leaves `3` channels. -/
@[simp] theorem card_erase_parE12One : (parallelChannelNetwork.erase parE12One).card = 3 := by
  decide

/-- Deleting `parE12One` from `parallelChannelNetwork` leaves a strongly connected 3-channel
network (`0 → 1 → 2 → 0`). -/
theorem isStronglyConnected_erase_parE12One :
    IsStronglyConnected (parallelChannelNetwork.erase parE12One) := by
  rw [isStronglyConnected_iff]
  let E' := parallelChannelNetwork.erase parE12One
  have h01 : DirectedReachable E' 0 1 := directedReachable_of_mem (u := 0) (v := 1) () (by decide)
  have h12 : DirectedReachable E' 1 2 :=
    directedReachable_of_mem (u := 1) (v := 2) (0 : Fin 2) (by decide)
  have h20 : DirectedReachable E' 2 0 := directedReachable_of_mem (u := 2) (v := 0) () (by decide)
  have hto0 : ∀ u : Fin 3, DirectedReachable E' u 0 := by
    intro u; fin_cases u; exacts [ReachableWithout.refl _ 0, h12.trans h20, h20]
  have hfrom0 : ∀ v : Fin 3, DirectedReachable E' 0 v := by
    intro v; fin_cases v; exacts [ReachableWithout.refl _ 0, h01, h01.trans h12]
  exact fun u v ↦ (hto0 u).trans (hfrom0 v)

/-- The 4-channel multigraph network `parallelChannelNetwork` is strongly connected on `Fin 3`. -/
theorem isStronglyConnected_parallelChannelNetwork :
    IsStronglyConnected parallelChannelNetwork := by
  rw [isStronglyConnected_iff]
  exact fun u v ↦ (isStronglyConnected_iff _ |>.mp isStronglyConnected_erase_parE12One u v).mono
    (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.erase_subset _ _)))

/-- The spanning in-arborescence `{parE12Zero, parE20}` (`1 → 2 → 0`) rooted at `0` in
`parallelChannelNetwork`. -/
def parallelInTree : Finset (Σ u v, ParallelChannelHom u v) := {parE12Zero, parE20}
theorem parallelInTree_def : parallelInTree = {parE12Zero, parE20} := rfl

/-- The spanning out-arborescence `{parE01, parE12One}` (`0 → 1 → 2`) rooted at `0` in
`parallelChannelNetwork`, using the second parallel channel `parE12One`. -/
def parallelOutTree : Finset (Σ u v, ParallelChannelHom u v) := {parE01, parE12One}
theorem parallelOutTree_def : parallelOutTree = {parE01, parE12One} := rfl

/-- `parallelInTree` is a channel subset of `parallelChannelNetwork`. -/
theorem parallelInTree_subset_parallelChannelNetwork :
    parallelInTree ⊆ parallelChannelNetwork := by decide

/-- `parallelOutTree` is a channel subset of `parallelChannelNetwork`. -/
theorem parallelOutTree_subset_parallelChannelNetwork :
    parallelOutTree ⊆ parallelChannelNetwork := by decide

/-- `parallelInTree` and `parallelOutTree` are edge-disjoint because `parE12Zero ≠ parE12One`. -/
theorem disjoint_parallelInTree_parallelOutTree : Disjoint parallelInTree parallelOutTree := by
  decide

/-- `parallelInTree` is a spanning in-arborescence rooted at `0` on `Fin 3`. -/
theorem isRootedInArborescence_parallelInTree : IsRootedInArborescence 0 parallelInTree := by
  rw [isRootedInArborescence_iff_outDegree_and_reachable]
  refine ⟨by rw [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def]; decide, fun v hv ↦ ?_,
    fun v ↦ ?_⟩
  · rw [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def]
    fin_cases v <;> first | exact (hv rfl).elim | decide
  · have h12 : DirectedReachable parallelInTree 1 2 :=
      directedReachable_of_mem (u := 1) (v := 2) (0 : Fin 2) (by decide)
    have h20 : DirectedReachable parallelInTree 2 0 :=
      directedReachable_of_mem (u := 2) (v := 0) () (by decide)
    fin_cases v; exacts [ReachableWithout.refl _ 0, h12.trans h20, h20]

/-- `parallelOutTree` is a spanning out-arborescence rooted at `0` on `Fin 3`. -/
theorem isRootedArborescence_parallelOutTree : IsRootedArborescence 0 parallelOutTree := by
  rw [isRootedArborescence_iff_inDegree_and_reachable]
  refine ⟨by rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def]; decide, fun v hv ↦ ?_,
    fun v ↦ ?_⟩
  · rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def]
    fin_cases v <;> first | exact (hv rfl).elim | decide
  · have h01 : DirectedReachable parallelOutTree 0 1 :=
      directedReachable_of_mem (u := 0) (v := 1) () (by decide)
    have h12 : DirectedReachable parallelOutTree 1 2 :=
      directedReachable_of_mem (u := 1) (v := 2) (1 : Fin 2) (by decide)
    fin_cases v; exacts [ReachableWithout.refl _ 0, h01, h01.trans h12]

/-- Thanks to the distinct parallel channels `parE12Zero, parE12One : 1 → 2`,
`parallelChannelNetwork` contains edge-disjoint rooted in- and out-arborescences at `0`. -/
theorem exists_disjoint_arborescences_parallelChannelNetwork :
    ∃ T_in T_out : Finset (Σ u v, ParallelChannelHom u v),
      T_in ⊆ parallelChannelNetwork ∧ T_out ⊆ parallelChannelNetwork ∧ Disjoint T_in T_out ∧
      IsRootedInArborescence 0 T_in ∧ IsRootedArborescence 0 T_out :=
  ⟨parallelInTree, parallelOutTree, parallelInTree_subset_parallelChannelNetwork,
    parallelOutTree_subset_parallelChannelNetwork, disjoint_parallelInTree_parallelOutTree,
    isRootedInArborescence_parallelInTree, isRootedArborescence_parallelOutTree⟩

/-- Consequently, the multigraph `parallelChannelNetwork` admits a deadlock-free routing scheme. -/
theorem exists_isDeadlockFree_routing_parallelChannelNetwork :
    ∃ R : Routing parallelChannelNetwork, R.IsDeadlockFree :=
  (exists_isDeadlockFree_routing_iff parallelChannelNetwork).mpr
    ⟨0, exists_disjoint_arborescences_parallelChannelNetwork⟩

/-- Deleting the duplicate parallel channel `parE12One` destroys the existence of edge-disjoint
rooted in- and out-arborescences at every vertex `v : Fin 3`: any such pair requires
`2 + 2 = 4 > 3` channels. -/
theorem not_exists_disjoint_arborescences_erase_parE12One :
    ¬ ∃ (v : Fin 3) (T_in T_out : Finset (Σ u v, ParallelChannelHom u v)),
      T_in ⊆ parallelChannelNetwork.erase parE12One ∧
      T_out ⊆ parallelChannelNetwork.erase parE12One ∧ Disjoint T_in T_out ∧
      IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  rintro ⟨v, T_in, T_out, hin_sub, hout_sub, hdisj, hin, hout⟩
  have hle := two_mul_card_sub_one_le_of_disjoint_arborescences hin_sub hout_sub hdisj hin hout
  rw [Fintype.card_fin, card_erase_parE12One] at hle
  omega

/-- Deleting `parE12One` leaves a strongly connected 3-channel network that admits no
deadlock-free routing scheme. -/
theorem not_exists_isDeadlockFree_routing_erase_parE12One :
    ¬ ∃ R : Routing (parallelChannelNetwork.erase parE12One), R.IsDeadlockFree := by
  rw [exists_isDeadlockFree_routing_iff]
  exact not_exists_disjoint_arborescences_erase_parE12One

end ParallelChannelWitness

end Papers.arxiv_2503_04583
