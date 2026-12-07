module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen, "Designing
   Capacitated Subnetworks for Shortest Path Routing", arXiv:2605.06319,
   https://arxiv.org/abs/2605.06319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06319.MSPND
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Strengthening Subpath Inequalities, Theorem 1, and Observation 1 (`arXiv:2605.06319`)

Formalization of Section 3.2 of Chimani and Ilsen, *Designing Capacitated Subnetworks for Shortest
Path Routing* (`arXiv:2605.06319`, `main.tex:546-710`):

* Validity of the subpath strengthening inequalities `(6)` (`z_{P⟨s,v⟩} ≥ z_P` and
  `z_{P⟨v,t⟩} ≥ z_P`) for all integer MSPND solutions under any subpath-consistent tie-breaking
  order (`main.tex:550-559`).
* **Theorem 1** (`th:strengthening_inequality`, `main.tex:611-685`, Fig. 1): on the 13-vertex,
  14-arc unit-length instance `strengthNetwork`, the original LP relaxation admits a feasible
  fractional solution of value `17/2 = 8.5`, whereas adding constraint `(6)` preserves every
  integer solution (in particular an integer solution of value `9`) and forces every strengthened
  LP solution to have objective at least `9`.
* **Observation 1** (`main.tex:687-710`): for one-shortest arc lengths (in particular unit arc
  lengths), constraints `(6)` with single-arc subpaths `|P⟨s,v⟩| = 1` or `|P⟨v,t⟩| = 1` are
  already implied by the original MSPND LP relaxation.

## Main definitions

* `Papers.arxiv_2605_06319.SatisfiesSubpathInequalities`: subpath inequalities `(6)`.
* `Papers.arxiv_2605_06319.StrengthVertex`, `Papers.arxiv_2605_06319.strengthNetwork`,
  `Papers.arxiv_2605_06319.strengthTraffic`: exact 13-vertex, 14-arc unit-length instance from
  Figure 1 (`main.tex:565-634`).
* `Papers.arxiv_2605_06319.strengthILPSol`, `Papers.arxiv_2605_06319.strengthFractionalSol`:
  the integer solution of value `9` and the original LP solution of value `17/2 = 8.5`.

## Main results

* `Papers.arxiv_2605_06319.satisfiesSubpathInequalities_of_ilpFeasible`: integer validity of
  constraint `(6)` under subpath-consistent path orders (`main.tex:551-559`).
* `Papers.arxiv_2605_06319.strengthening_inequality_polyhedrally_strengthening`: **Theorem 1**
  (`th:strengthening_inequality`, `main.tex:611-685`).
* `Papers.arxiv_2605_06319.observation_one_shortest_prefix_implied`,
  `Papers.arxiv_2605_06319.observation_one_shortest_suffix_implied`, and
  `Papers.arxiv_2605_06319.observation_one_shortest_implied`: **Observation 1**
  (`main.tex:691-710`).
-/

public section

namespace Papers.arxiv_2605_06319

open Finset TauCeti

/-! ### Subpath Strengthening Inequalities `(6)` (`main.tex:550-559`) -/

/-- Subpath strengthening inequalities `(6)` (`main.tex:554-559`):
for every `(s, t) ∈ K`, `P ∈ P_{s,t}`, and `v ∈ V(P)`,
* `z_{P⟨s,v⟩} ≥ z_P` whenever `(s, v) ∈ K`, and
* `z_{P⟨v,t⟩} ≥ z_P` whenever `(v, t) ∈ K`. -/
structure SatisfiesSubpathInequalities {V : Type*} (N : CapacitatedNetwork V)
    (T : TrafficMatrix V) (sol : MSPNDSolution N) : Prop where
  /-- Prefix inequality `z_{P⟨s,v⟩} ≥ z_P` for `(s, t), (s, v) ∈ K`. -/
  prefix_ge : ∀ {s t : V}, 0 < T s t → ∀ (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices), 0 < T s v →
    sol.z p ≤ sol.z (p.prefixSubpath v hv)
  /-- Suffix inequality `z_{P⟨v,t⟩} ≥ z_P` for `(s, t), (v, t) ∈ K`. -/
  suffix_ge : ∀ {s t : V}, 0 < T s t → ∀ (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices), 0 < T v t →
    sol.z p ≤ sol.z (p.suffixSubpath v hv)

private theorem isShortestActivePath_unique {V : Type*} {N : CapacitatedNetwork V}
    {ord : PathOrder N} {χ : Assignment N.graph.AdjHom ℕ} {s t : V}
    {p q : SimplePath N.graph s t}
    (hp : N.IsShortestActivePath ord χ p) (hq : N.IsShortestActivePath ord χ q) :
    p = q := by
  have hp' := (CapacitatedNetwork.isShortestActivePath_iff N).mp hp
  have hq' := (CapacitatedNetwork.isShortestActivePath_iff N).mp hq
  rcases hp'.2 q hq'.1 with hEq | hlt
  · exact hEq.symm
  · rcases hq'.2 p hp'.1 with hEq' | hgt
    · exact hEq'
    · exact (ord.asymm hlt hgt).elim

/-- **Integer validity of constraint `(6)` (`main.tex:551-559`).**
Under any subpath-consistent tie-breaking order `ord` and off-diagonal traffic (`∀ v, T v v = 0`),
every LP-feasible solution with integral `(x, y)` (in particular every MSPND ILP-feasible solution)
automatically satisfies all subpath strengthening inequalities `(6)`. -/
theorem satisfiesSubpathInequalities_of_ilpFeasible {V : Type*} [Fintype V]
    {N : CapacitatedNetwork V} {ord : PathOrder N} (hsub : ord.IsSubpathConsistent)
    {T : TrafficMatrix V} (hnoSelf : ∀ v : V, T v v = 0) {sol : MSPNDSolution N}
    (hlp : IsMSPNDLPFeasible N ord T sol) (hxy : IsMSPNDXYIntegral N sol) :
    SatisfiesSubpathInequalities N T sol := by
  classical
  choose χ _ hχ_eq using fun u v (e : N.graph.AdjHom u v) ↦ hxy.x_int e
  have hne_of_T : ∀ {a b : V}, 0 < T a b → a ≠ b := by
    intro a b hab hEq
    subst hEq
    have := hnoSelf a
    omega
  refine ⟨fun {s t} hst p v hv hsv ↦ ?_, fun {s t} hst p v hv hvt ↦ ?_⟩
  · obtain ⟨pStar, hpStar, hp1, hp0⟩ :=
      z_eq_indicator_of_integral_xy hlp hxy (fun u w e ↦ χ u w e) (fun u w e ↦ hχ_eq u w e)
        hst (hne_of_T hst)
    rcases eq_or_ne p pStar with rfl | hp
    · have hpre : N.IsShortestActivePath ord (fun u w e ↦ χ u w e) (p.prefixSubpath v hv) :=
        N.shortest_prefix_of_subpathConsistent hsub hpStar v hv
      obtain ⟨qStar, hqStar, hq1, _⟩ :=
        z_eq_indicator_of_integral_xy hlp hxy (fun u w e ↦ χ u w e) (fun u w e ↦ hχ_eq u w e)
          hsv (hne_of_T hsv)
      have heq : p.prefixSubpath v hv = qStar := isShortestActivePath_unique hpre hqStar
      rw [hp1, heq, hq1]
    · rw [hp0 p hp]
      exact hlp.z_nonneg s v hsv _
  · obtain ⟨pStar, hpStar, hp1, hp0⟩ :=
      z_eq_indicator_of_integral_xy hlp hxy (fun u w e ↦ χ u w e) (fun u w e ↦ hχ_eq u w e)
        hst (hne_of_T hst)
    rcases eq_or_ne p pStar with rfl | hp
    · have hsuf : N.IsShortestActivePath ord (fun u w e ↦ χ u w e) (p.suffixSubpath v hv) :=
        N.shortest_suffix_of_subpathConsistent hsub hpStar v hv
      obtain ⟨qStar, hqStar, hq1, _⟩ :=
        z_eq_indicator_of_integral_xy hlp hxy (fun u w e ↦ χ u w e) (fun u w e ↦ hχ_eq u w e)
          hvt (hne_of_T hvt)
      have heq : p.suffixSubpath v hv = qStar := isShortestActivePath_unique hsuf hqStar
      rw [hp1, heq, hq1]
    · rw [hp0 p hp]
      exact hlp.z_nonneg v t hvt _

/-! ### Observation 1: Redundancy of Single-Arc Subpath Inequalities (`main.tex:687-710`) -/

/-- **Observation 1, prefix case (`main.tex:691-710`).**
When the path order is one-shortest (`ord.IsOneShortest`), every LP-feasible solution already
satisfies `z_P ≤ z_{P⟨s,v⟩}` whenever `|P⟨s,v⟩| = 1` and `(s, t), (s, v) ∈ K`. -/
theorem observation_one_shortest_prefix_implied {V : Type*} [Fintype V]
    {N : CapacitatedNetwork V} {ord : PathOrder N} (h1s : ord.IsOneShortest)
    {T : TrafficMatrix V} {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol)
    {s t : V} (hst : 0 < T s t) (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices) (hsv : 0 < T s v)
    (h1 : (p.prefixSubpath v hv).edgeCount = 1) :
    sol.z p ≤ sol.z (p.prefixSubpath v hv) := by
  classical
  set p' := p.prefixSubpath v hv
  obtain ⟨e, huv, hp'⟩ := p'.eq_single_of_edgeCount_eq_one h1
  have hmem_p' : (⟨s, v, e⟩ : Arc N.graph) ∈ p'.arrows := by
    rw [hp', SimplePath.arrows_single]; simp
  have hmem_p : (⟨s, v, e⟩ : Arc N.graph) ∈ p.arrows := by
    rw [← p.arrows_prefix_append_suffix v hv]
    exact List.mem_append_left _ hmem_p'
  have hstep1 : sol.z p ≤ sol.y e :=
    (z_le_arcPathFlow hlp hst e hmem_p).trans (hlp.edgeBuying s t hst e)
  have hstep2 : longerPathFlow ord sol p' ≤ 1 - sol.y e := by
    have hshort := hlp.shortest s v hsv p'
    have hys : pathYSum sol p' = sol.y e := by rw [hp', pathYSum_single]
    rw [h1, hys] at hshort
    simpa using hshort
  have hsum_eq : ∑ q ∈ allSimplePaths N.graph s v, sol.z q =
      sol.z p' + longerPathFlow ord sol p' := by
    rw [longerPathFlow_eq_sum]
    have hsplit : ∑ q ∈ allSimplePaths N.graph s v, sol.z q =
        ∑ q ∈ allSimplePaths N.graph s v,
          ((if q = p' then sol.z q else 0) + (if ord.lt p' q then sol.z q else 0)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases ord.trichotomous q p' with hlt | rfl | hgt
      · exfalso
        rw [hp'] at hlt
        exact PathOrder.isOneShortest_iff.mp h1s e huv q hlt
      · simp [ord.irrefl]
      · have hne : q ≠ p' := fun hEq ↦ ord.irrefl _ (hEq ▸ hgt)
        simp [hne, hgt]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p']
    · simp
    · intro q _ hqne; simp [hqne]
    · intro hnot; exact (hnot (mem_allSimplePaths p')).elim
  have hconn := hlp.conn s v hsv
  linarith

/-- **Observation 1, suffix case (`main.tex:691-710`).**
When the path order is one-shortest (`ord.IsOneShortest`), every LP-feasible solution already
satisfies `z_P ≤ z_{P⟨v,t⟩}` whenever `|P⟨v,t⟩| = 1` and `(s, t), (v, t) ∈ K`. -/
theorem observation_one_shortest_suffix_implied {V : Type*} [Fintype V]
    {N : CapacitatedNetwork V} {ord : PathOrder N} (h1s : ord.IsOneShortest)
    {T : TrafficMatrix V} {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol)
    {s t : V} (hst : 0 < T s t) (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices) (hvt : 0 < T v t)
    (h1 : (p.suffixSubpath v hv).edgeCount = 1) :
    sol.z p ≤ sol.z (p.suffixSubpath v hv) := by
  classical
  set p' := p.suffixSubpath v hv
  obtain ⟨e, huv, hp'⟩ := p'.eq_single_of_edgeCount_eq_one h1
  have hmem_p' : (⟨v, t, e⟩ : Arc N.graph) ∈ p'.arrows := by
    rw [hp', SimplePath.arrows_single]; simp
  have hmem_p : (⟨v, t, e⟩ : Arc N.graph) ∈ p.arrows := by
    rw [← p.arrows_prefix_append_suffix v hv]
    exact List.mem_append_right _ hmem_p'
  have hstep1 : sol.z p ≤ sol.y e :=
    (z_le_arcPathFlow hlp hst e hmem_p).trans (hlp.edgeBuying s t hst e)
  have hstep2 : longerPathFlow ord sol p' ≤ 1 - sol.y e := by
    have hshort := hlp.shortest v t hvt p'
    have hys : pathYSum sol p' = sol.y e := by rw [hp', pathYSum_single]
    rw [h1, hys] at hshort
    simpa using hshort
  have hsum_eq : ∑ q ∈ allSimplePaths N.graph v t, sol.z q =
      sol.z p' + longerPathFlow ord sol p' := by
    rw [longerPathFlow_eq_sum]
    have hsplit : ∑ q ∈ allSimplePaths N.graph v t, sol.z q =
        ∑ q ∈ allSimplePaths N.graph v t,
          ((if q = p' then sol.z q else 0) + (if ord.lt p' q then sol.z q else 0)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases ord.trichotomous q p' with hlt | rfl | hgt
      · exfalso
        rw [hp'] at hlt
        exact PathOrder.isOneShortest_iff.mp h1s e huv q hlt
      · simp [ord.irrefl]
      · have hne : q ≠ p' := fun hEq ↦ ord.irrefl _ (hEq ▸ hgt)
        simp [hne, hgt]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p']
    · simp
    · intro q _ hqne; simp [hqne]
    · intro hnot; exact (hnot (mem_allSimplePaths p')).elim
  have hconn := hlp.conn v t hvt
  linarith

/-- **Observation 1 (`main.tex:691-710`).**
For one-shortest arc lengths, constraints `(6)` with `|P⟨s,v⟩| = 1` or `|P⟨v,t⟩| = 1` are already
implied by the original MSPND LP relaxation. -/
theorem observation_one_shortest_implied {V : Type*} [Fintype V]
    {N : CapacitatedNetwork V} {ord : PathOrder N} (h1s : ord.IsOneShortest)
    {T : TrafficMatrix V} {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol)
    {s t : V} (hst : 0 < T s t) (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices) :
    (0 < T s v → (p.prefixSubpath v hv).edgeCount = 1 → sol.z p ≤ sol.z (p.prefixSubpath v hv)) ∧
    (0 < T v t → (p.suffixSubpath v hv).edgeCount = 1 → sol.z p ≤ sol.z (p.suffixSubpath v hv)) :=
  ⟨fun hsv h1 ↦ observation_one_shortest_prefix_implied h1s hlp hst p v hv hsv h1,
   fun hvt h1 ↦ observation_one_shortest_suffix_implied h1s hlp hst p v hv hvt h1⟩

/-! ### Theorem 1 (`th:strengthening_inequality`, `main.tex:565-685`, Figure 1) -/

/-- The 13 vertices of the Figure 1 digraph (`main.tex:569-582`). -/
inductive StrengthVertex : Type
  | s | b | v | d | e | t
  | a0 | a1 | b1 | c1 | d1 | e1 | e0
  deriving DecidableEq

/-- Explicit `Fintype` instance on the 13 vertices of Figure 1. -/
instance : Fintype StrengthVertex where
  elems :=
    {StrengthVertex.s, StrengthVertex.b, StrengthVertex.v, StrengthVertex.d, StrengthVertex.e,
      StrengthVertex.t, StrengthVertex.a0, StrengthVertex.a1, StrengthVertex.b1,
      StrengthVertex.c1, StrengthVertex.d1, StrengthVertex.e1, StrengthVertex.e0}
  complete := by
    intro x
    cases x <;> simp

/-- Directed adjacency of the 14-arc Figure 1 digraph (`main.tex:586-604`):
* Thin arcs `A_thin` (cap `1`): `s → b`, `b → v`, `s → v`.
* Thick arcs `A_thick` (cap `2`): `v → d → e → t` and `s → a0 → a1 → b1 → c1 → d1 → e1 → e0 → t`. -/
@[expose]
def strengthAdj : StrengthVertex → StrengthVertex → Prop
  | .s, .b => True
  | .b, .v => True
  | .s, .v => True
  | .v, .d => True
  | .d, .e => True
  | .e, .t => True
  | .s, .a0 => True
  | .a0, .a1 => True
  | .a1, .b1 => True
  | .b1, .c1 => True
  | .c1, .d1 => True
  | .d1, .e1 => True
  | .e1, .e0 => True
  | .e0, .t => True
  | _, _ => False

/-- Decidability of `strengthAdj`. -/
instance : DecidableRel strengthAdj := fun x y ↦ by
  cases x <;> cases y <;> dsimp only [strengthAdj] <;> infer_instance

/-- Underlying digraph of Figure 1 (`main.tex:565-609`). -/
@[expose]
def strengthGraph : Digraph StrengthVertex :=
  ⟨strengthAdj⟩

/-- Decidability of `strengthGraph.Adj`. -/
instance : DecidableRel strengthGraph.Adj := inferInstanceAs (DecidableRel strengthAdj)

/-- Computable `Fintype` instance on adjacency arrows of `strengthGraph`. -/
instance (x y : StrengthVertex) : Fintype (strengthGraph.AdjHom x y) :=
  CapacitatedNetwork.fintypeAdjHom strengthGraph x y

/-- The unit-length, unit-multiplicity MSPND instance from Figure 1 (`main.tex:622-634`):
`len ≡ 1`, `mult ≡ 1`, `ccap = 1` on `A_thin = {s → b, b → v, s → v}`, and `ccap = 2` on
`A_thick = A \ A_thin`. -/
@[expose]
def strengthNetwork : CapacitatedNetwork StrengthVertex where
  graph := strengthGraph
  len := fun _ _ _ ↦ 1
  len_pos := fun _ _ _ ↦ Nat.one_pos
  ccap := fun x y _ ↦ match x, y with
    | .s, .b | .b, .v | .s, .v => 1
    | _, _ => 2
  ccap_pos := fun x y _ ↦ by cases x <;> cases y <;> dsimp only <;> omega
  mult := fun _ _ _ ↦ 1
  mult_pos := fun _ _ _ ↦ Nat.one_pos

/-- Traffic matrix for Theorem 1 (`main.tex:629-633`): `T(s, t) = 2`, `T(s, v) = 1`, `0` else. -/
@[expose]
def strengthTraffic : TrafficMatrix StrengthVertex
  | .s, .t => 2
  | .s, .v => 1
  | _, _ => 0

/-- Decidability of `strengthNetwork.graph.Adj`. -/
instance : DecidableRel strengthNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel strengthAdj)

/-- Computable `Fintype` instance on adjacency arrows of `strengthNetwork.graph`. -/
instance (x y : StrengthVertex) : Fintype (strengthNetwork.graph.AdjHom x y) :=
  inferInstanceAs (Fintype (strengthGraph.AdjHom x y))

private theorem st_mem_arrows_iff {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y)
    (l : List (Arc strengthNetwork.graph)) :
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) ∈ l ↔ (x, y) ∈ l.map (fun a ↦ (a.1, a.2.1)) := by
  constructor
  · intro h; exact List.mem_map.mpr ⟨⟨x, y, arc⟩, h, rfl⟩
  · intro h
    obtain ⟨⟨x', y', e'⟩, hm, heq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simpa [Subsingleton.elim arc e'] using hm

private def stE_sb : strengthNetwork.graph.AdjHom .s .b := ⟨trivial⟩
private def stE_bv : strengthNetwork.graph.AdjHom .b .v := ⟨trivial⟩
private def stE_sv : strengthNetwork.graph.AdjHom .s .v := ⟨trivial⟩
private def stE_vd : strengthNetwork.graph.AdjHom .v .d := ⟨trivial⟩
private def stE_de : strengthNetwork.graph.AdjHom .d .e := ⟨trivial⟩
private def stE_et : strengthNetwork.graph.AdjHom .e .t := ⟨trivial⟩
private def stE_sa0 : strengthNetwork.graph.AdjHom .s .a0 := ⟨trivial⟩
private def stE_a0a1 : strengthNetwork.graph.AdjHom .a0 .a1 := ⟨trivial⟩
private def stE_a1b1 : strengthNetwork.graph.AdjHom .a1 .b1 := ⟨trivial⟩
private def stE_b1c1 : strengthNetwork.graph.AdjHom .b1 .c1 := ⟨trivial⟩
private def stE_c1d1 : strengthNetwork.graph.AdjHom .c1 .d1 := ⟨trivial⟩
private def stE_d1e1 : strengthNetwork.graph.AdjHom .d1 .e1 := ⟨trivial⟩
private def stE_e1e0 : strengthNetwork.graph.AdjHom .e1 .e0 := ⟨trivial⟩
private def stE_e0t : strengthNetwork.graph.AdjHom .e0 .t := ⟨trivial⟩

private theorem strengthArc_cases {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y) :
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.s, .b, stE_sb⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.b, .v, stE_bv⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.s, .v, stE_sv⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.v, .d, stE_vd⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.d, .e, stE_de⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.e, .t, stE_et⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.s, .a0, stE_sa0⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.a0, .a1, stE_a0a1⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.a1, .b1, stE_a1b1⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.b1, .c1, stE_b1c1⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.c1, .d1, stE_c1d1⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.d1, .e1, stE_d1e1⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.e1, .e0, stE_e1e0⟩ ∨
    (⟨x, y, arc⟩ : Arc strengthNetwork.graph) = ⟨.e0, .t, stE_e0t⟩ := by
  rcases arc with ⟨h⟩
  cases x <;> cases y <;> try (exfalso; exact h)
  all_goals simp [stE_sb, stE_bv, stE_sv, stE_vd, stE_de, stE_et, stE_sa0, stE_a0a1,
    stE_a1b1, stE_b1c1, stE_c1d1, stE_d1e1, stE_e1e0, stE_e0t]

/-- Path `P¹_{s,v} = (s → v)` (length `1`, `main.tex:617`). -/
def strengthP1_sv : SimplePath strengthNetwork.graph .s .v where
  walk := (ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sv
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

private theorem strengthP1_sv_arrows :
    strengthP1_sv.arrows = [⟨.s, .v, stE_sv⟩] := by
  simp [SimplePath.arrows_eq, strengthP1_sv]

/-- Path `P²_{s,v} = (s → b → v)` (length `2`, `main.tex:617`). -/
def strengthP2_sv : SimplePath strengthNetwork.graph .s .v where
  walk := ((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sb).cons stE_bv
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

/-- Path `P¹_{s,t} = (s → v → d → e → t)` (length `4`, `main.tex:618`). -/
def strengthP1_st : SimplePath strengthNetwork.graph .s .t where
  walk :=
    ((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sv).cons stE_vd).cons
      stE_de).cons stE_et
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

/-- Path `P²_{s,t} = (s → b → v → d → e → t)` (length `5`, `main.tex:618`). -/
def strengthP2_st : SimplePath strengthNetwork.graph .s .t where
  walk :=
    (((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sb).cons stE_bv).cons
      stE_vd).cons stE_de).cons stE_et
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

/-- Path `P³_{s,t} = (s → a0 → a1 → b1 → c1 → d1 → e1 → e0 → t)` (length `8`, `main.tex:619`). -/
def strengthP3_st : SimplePath strengthNetwork.graph .s .t where
  walk :=
    ((((((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1).cons stE_b1c1).cons stE_c1d1).cons stE_d1e1).cons
      stE_e1e0).cons stE_e0t
  isPath := by
    rw [ArrowWalk.isPath_def]
    simp

private theorem strengthP2_sv_arrows :
    strengthP2_sv.arrows = [⟨.s, .b, stE_sb⟩, ⟨.b, .v, stE_bv⟩] := by
  simp [SimplePath.arrows_eq, strengthP2_sv]

private theorem strengthP1_st_arrows :
    strengthP1_st.arrows =
      [⟨.s, .v, stE_sv⟩, ⟨.v, .d, stE_vd⟩, ⟨.d, .e, stE_de⟩, ⟨.e, .t, stE_et⟩] := by
  simp [SimplePath.arrows_eq, strengthP1_st]

private theorem strengthP2_st_arrows :
    strengthP2_st.arrows =
      [⟨.s, .b, stE_sb⟩, ⟨.b, .v, stE_bv⟩, ⟨.v, .d, stE_vd⟩, ⟨.d, .e, stE_de⟩,
        ⟨.e, .t, stE_et⟩] := by
  simp [SimplePath.arrows_eq, strengthP2_st]

private theorem strengthP3_st_arrows :
    strengthP3_st.arrows =
      [⟨.s, .a0, stE_sa0⟩, ⟨.a0, .a1, stE_a0a1⟩, ⟨.a1, .b1, stE_a1b1⟩, ⟨.b1, .c1, stE_b1c1⟩,
        ⟨.c1, .d1, stE_c1d1⟩, ⟨.d1, .e1, stE_d1e1⟩, ⟨.e1, .e0, stE_e1e0⟩,
        ⟨.e0, .t, stE_e0t⟩] := by
  simp [SimplePath.arrows_eq, strengthP3_st]

private theorem stWalk_s_s (w : ArrowWalk strengthNetwork.graph.AdjHom .s .s) :
    w = ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s := by
  cases w with
  | nil => rfl
  | cons _ arc =>
    rename_i mid
    have h := arc.down
    cases mid <;> simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_b (w : ArrowWalk strengthNetwork.graph.AdjHom .s .b) :
    w = (ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sb := by
  cases w with
  | cons w' arc =>
    rename_i mid
    have h := arc.down
    cases mid with
    | s => rw [stWalk_s_s w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_v (w : ArrowWalk strengthNetwork.graph.AdjHom .s .v) :
    w = strengthP1_sv.walk ∨ w = strengthP2_sv.walk := by
  cases w with
  | cons w' arc =>
    rename_i mid
    have h := arc.down
    cases mid with
    | s => left; rw [stWalk_s_s w']; cases arc; rfl
    | b => right; rw [stWalk_s_b w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_d (w : ArrowWalk strengthNetwork.graph.AdjHom .s .d) :
    w = strengthP1_sv.walk.cons stE_vd ∨ w = strengthP2_sv.walk.cons stE_vd := by
  cases w with
  | cons w' arc =>
    rename_i mid
    have h := arc.down
    cases mid with
    | v =>
      rcases stWalk_s_v w' with h1 | h2
      · left; rw [h1]; cases arc; rfl
      · right; rw [h2]; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_e (w : ArrowWalk strengthNetwork.graph.AdjHom .s .e) :
    w = (strengthP1_sv.walk.cons stE_vd).cons stE_de ∨
      w = (strengthP2_sv.walk.cons stE_vd).cons stE_de := by
  cases w with
  | cons w' arc =>
    rename_i mid
    have h := arc.down
    cases mid with
    | d =>
      rcases stWalk_s_d w' with h1 | h2
      · left; rw [h1]; cases arc; rfl
      · right; rw [h2]; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_a0 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .a0) :
    w = (ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | s => rw [stWalk_s_s w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_a1 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .a1) :
    w = ((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons stE_a0a1 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | a0 => rw [stWalk_s_a0 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_b1 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .b1) :
    w = (((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | a1 => rw [stWalk_s_a1 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_c1 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .c1) :
    w = ((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1).cons stE_b1c1 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | b1 => rw [stWalk_s_b1 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_d1 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .d1) :
    w = (((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1).cons stE_b1c1).cons stE_c1d1 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | c1 => rw [stWalk_s_c1 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_e1 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .e1) :
    w = ((((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1).cons stE_b1c1).cons stE_c1d1).cons stE_d1e1 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | d1 => rw [stWalk_s_d1 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem stWalk_s_e0 (w : ArrowWalk strengthNetwork.graph.AdjHom .s .e0) :
    w = (((((((ArrowWalk.nil (Q := strengthNetwork.graph.AdjHom) .s).cons stE_sa0).cons
      stE_a0a1).cons stE_a1b1).cons stE_b1c1).cons stE_c1d1).cons stE_d1e1).cons stE_e1e0 := by
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | e1 => rw [stWalk_s_e1 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem strengthPath_sv_cases (p : SimplePath strengthNetwork.graph .s .v) :
    p = strengthP1_sv ∨ p = strengthP2_sv := by
  rcases stWalk_s_v p.walk with h | h
  · left; exact SimplePath.ext h
  · right; exact SimplePath.ext h

private theorem strengthPath_st_cases (p : SimplePath strengthNetwork.graph .s .t) :
    p = strengthP1_st ∨ p = strengthP2_st ∨ p = strengthP3_st := by
  rcases p with ⟨w, hw⟩
  cases w with
  | cons w' arc =>
    rename_i mid; have h := arc.down
    cases mid with
    | e =>
      rcases stWalk_s_e w' with h1 | h2
      · left; apply SimplePath.ext; dsimp only [strengthP1_st]; rw [h1]; cases arc; rfl
      · right; left; apply SimplePath.ext; dsimp only [strengthP2_st]; rw [h2]; cases arc; rfl
    | e0 =>
      right; right; apply SimplePath.ext; dsimp only [strengthP3_st]
      rw [stWalk_s_e0 w']; cases arc; rfl
    | _ => simp [strengthNetwork, strengthGraph, strengthAdj] at h

private theorem strengthP1_sv_len : strengthNetwork.pathLen strengthP1_sv = 1 := by
  rw [CapacitatedNetwork.pathLen_eq, strengthP1_sv_arrows]; rfl

private theorem strengthP2_sv_len : strengthNetwork.pathLen strengthP2_sv = 2 := by
  rw [CapacitatedNetwork.pathLen_eq, strengthP2_sv_arrows]; rfl

private theorem strengthP1_st_len : strengthNetwork.pathLen strengthP1_st = 4 := by
  rw [CapacitatedNetwork.pathLen_eq, strengthP1_st_arrows]; rfl

private theorem strengthP2_st_len : strengthNetwork.pathLen strengthP2_st = 5 := by
  rw [CapacitatedNetwork.pathLen_eq, strengthP2_st_arrows]; rfl

private theorem strengthP3_st_len : strengthNetwork.pathLen strengthP3_st = 8 := by
  rw [CapacitatedNetwork.pathLen_eq, strengthP3_st_arrows]; rfl

private theorem strengthP1_sv_ne_P2_sv : strengthP1_sv ≠ strengthP2_sv := by
  intro h; have := congrArg strengthNetwork.pathLen h
  rw [strengthP1_sv_len, strengthP2_sv_len] at this; omega

private theorem strengthP1_st_ne_P2_st : strengthP1_st ≠ strengthP2_st := by
  intro h; have := congrArg strengthNetwork.pathLen h
  rw [strengthP1_st_len, strengthP2_st_len] at this; omega

private theorem strengthP1_st_ne_P3_st : strengthP1_st ≠ strengthP3_st := by
  intro h; have := congrArg strengthNetwork.pathLen h
  rw [strengthP1_st_len, strengthP3_st_len] at this; omega

private theorem strengthP2_st_ne_P3_st : strengthP2_st ≠ strengthP3_st := by
  intro h; have := congrArg strengthNetwork.pathLen h
  rw [strengthP2_st_len, strengthP3_st_len] at this; omega

private theorem strength_sum_sv (f : SimplePath strengthNetwork.graph .s .v → ℝ) :
    (∑ p ∈ allSimplePaths strengthNetwork.graph .s .v, f p) =
      f strengthP1_sv + f strengthP2_sv := by
  classical
  have hall : allSimplePaths strengthNetwork.graph .s .v = {strengthP1_sv, strengthP2_sv} := by
    apply allSimplePaths_eq_of_forall_mem
    intro p; rcases strengthPath_sv_cases p with rfl | rfl <;> simp
  rw [hall, Finset.sum_pair strengthP1_sv_ne_P2_sv]

private theorem strength_sum_st (f : SimplePath strengthNetwork.graph .s .t → ℝ) :
    (∑ p ∈ allSimplePaths strengthNetwork.graph .s .t, f p) =
      f strengthP1_st + f strengthP2_st + f strengthP3_st := by
  classical
  have hall : allSimplePaths strengthNetwork.graph .s .t =
      {strengthP1_st, strengthP2_st, strengthP3_st} := by
    apply allSimplePaths_eq_of_forall_mem
    intro p; rcases strengthPath_st_cases p with rfl | rfl | rfl <;> simp
  rw [hall]
  have h1 : strengthP1_st ∉ ({strengthP2_st, strengthP3_st} : Finset _) := by
    simp [strengthP1_st_ne_P2_st, strengthP1_st_ne_P3_st]
  rw [Finset.sum_insert h1, Finset.sum_pair strengthP2_st_ne_P3_st]
  ring

private theorem strength_sum_univ (g : StrengthVertex → ℝ) :
    (∑ x : StrengthVertex, g x) =
      g .s + g .b + g .v + g .d + g .e + g .t +
      g .a0 + g .a1 + g .b1 + g .c1 + g .d1 + g .e1 + g .e0 := by
  change Finset.sum {StrengthVertex.s, StrengthVertex.b, StrengthVertex.v, StrengthVertex.d,
    StrengthVertex.e, StrengthVertex.t, StrengthVertex.a0, StrengthVertex.a1, StrengthVertex.b1,
    StrengthVertex.c1, StrengthVertex.d1, StrengthVertex.e1, StrengthVertex.e0} g = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    or_self, not_false_eq_true, reduceCtorEq]
  ring

private theorem strength_arrowSum_eq {f : Assignment strengthNetwork.graph.AdjHom ℝ} :
    arrowSum f Finset.univ Finset.univ =
      f stE_sb + f stE_bv + f stE_sv +
      f stE_vd + f stE_de + f stE_et +
      f stE_sa0 + f stE_a0a1 + f stE_a1b1 + f stE_b1c1 + f stE_c1d1 + f stE_d1e1 +
      f stE_e1e0 + f stE_e0t := by
  have hterm : ∀ (x y : StrengthVertex),
      (∑ arc : strengthNetwork.graph.AdjHom x y, f arc) =
        if h : strengthNetwork.graph.Adj x y then f ⟨h⟩ else 0 := by
    intro x y
    by_cases h : strengthNetwork.graph.Adj x y
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_single (⟨h⟩ : strengthNetwork.graph.AdjHom x y)
        (fun a _ ha ↦ (ha (Subsingleton.elim a (⟨h⟩ : strengthNetwork.graph.AdjHom x y))).elim)
        (fun hn ↦ (hn (Finset.mem_univ _)).elim)
    · simp only [h, ↓reduceDIte]
      have hemp : IsEmpty (strengthNetwork.graph.AdjHom x y) := ⟨fun a ↦ h a.down⟩
      exact Finset.sum_of_isEmpty _
  rw [arrowSum_def]
  simp_rw [hterm]
  have h1 : ∀ x : StrengthVertex,
      (∑ y : StrengthVertex, if h : strengthNetwork.graph.Adj x y then f ⟨h⟩ else 0) =
        match x with
        | .s => f stE_sb + f stE_sv + f stE_sa0
        | .b => f stE_bv
        | .v => f stE_vd
        | .d => f stE_de
        | .e => f stE_et
        | .t => 0
        | .a0 => f stE_a0a1
        | .a1 => f stE_a1b1
        | .b1 => f stE_b1c1
        | .c1 => f stE_c1d1
        | .d1 => f stE_d1e1
        | .e1 => f stE_e1e0
        | .e0 => f stE_e0t := by
    intro x
    rw [strength_sum_univ]
    cases x <;>
      simp [strengthNetwork, strengthGraph, strengthAdj, stE_sb, stE_bv, stE_sv, stE_vd, stE_de,
        stE_et, stE_sa0, stE_a0a1, stE_a1b1, stE_b1c1, stE_c1d1, stE_d1e1, stE_e1e0, stE_e0t]
  simp_rw [h1]
  rw [strength_sum_univ]
  ring

private theorem strengthTraffic_pos_iff (x y : StrengthVertex) :
    0 < strengthTraffic x y ↔ (x = .s ∧ y = .t) ∨ (x = .s ∧ y = .v) := by
  cases x <;> cases y <;> simp [strengthTraffic]

private theorem strength_sum_K (g : StrengthVertex → StrengthVertex → ℝ) :
    (∑ x : StrengthVertex, ∑ y : StrengthVertex,
        if 0 < strengthTraffic x y then g x y else 0) =
      g .s .t + g .s .v := by
  have hinner : ∀ x : StrengthVertex,
      (∑ y : StrengthVertex, if 0 < strengthTraffic x y then g x y else 0) =
        match x with
        | .s => g .s .t + g .s .v
        | _ => 0 := by
    intro x
    cases x with
    | s =>
      rw [Finset.sum_eq_add StrengthVertex.t StrengthVertex.v (by decide)]
      · simp [strengthTraffic]
      · rintro y _ ⟨hyt, hyv⟩
        have h0 : ¬ (0 < strengthTraffic .s y) := by cases y <;> simp_all [strengthTraffic]
        simp [h0]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    | _ =>
      apply Finset.sum_eq_zero; intro y _
      simp [strengthTraffic]
  simp_rw [hinner]
  rw [Finset.sum_eq_single StrengthVertex.s]
  · intro x _ hxs; cases x <;> simp_all
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Feasible integer solution of objective `9` for Theorem 1 (`main.tex:635`): activates
`P¹_{s,v}` (`s → v`) and all 8 arcs of `P³_{s,t}`. -/
noncomputable def strengthILPSol : MSPNDSolution strengthNetwork where
  x := fun x y _ ↦ match x, y with
    | .s, .v | .s, .a0 | .a0, .a1 | .a1, .b1 | .b1, .c1 | .c1, .d1
    | .d1, .e1 | .e1, .e0 | .e0, .t => 1
    | _, _ => 0
  y := fun x y _ ↦ match x, y with
    | .s, .v | .s, .a0 | .a0, .a1 | .a1, .b1 | .b1, .c1 | .c1, .d1
    | .d1, .e1 | .e1, .e0 | .e0, .t => 1
    | _, _ => 0
  z := fun x y p ↦ by
    classical
    exact match x, y, p with
      | .s, .v, p => if p = strengthP1_sv then 1 else 0
      | .s, .t, p => if p = strengthP3_st then 1 else 0
      | _, _, _ => 0

/-- Fractional LP-feasible solution `(\bar x, \bar y, \bar z)` of objective `17/2 = 8.5` for
Theorem 1 (`main.tex:636-647`): `x = y = 1` on `A_thin`, `1/2` on `A_thick`, `z(P¹_{s,v}) = 1`,
`z(P²_{s,t}) = z(P³_{s,t}) = 1/2`. -/
noncomputable def strengthFractionalSol : MSPNDSolution strengthNetwork where
  x := fun x y _ ↦ match x, y with
    | .s, .b | .b, .v | .s, .v => 1
    | _, _ => 1 / 2
  y := fun x y _ ↦ match x, y with
    | .s, .b | .b, .v | .s, .v => 1
    | _, _ => 1 / 2
  z := fun x y p ↦ by
    classical
    exact match x, y, p with
      | .s, .v, p => if p = strengthP1_sv then 1 else 0
      | .s, .t, p => if p = strengthP2_st ∨ p = strengthP3_st then 1 / 2 else 0
      | _, _, _ => 0

private theorem strengthP2_st_v_mem : StrengthVertex.v ∈ strengthP2_st.walk.vertices := by
  simp [strengthP2_st]

private theorem strengthP2_st_prefix_v :
    strengthP2_st.prefixSubpath .v strengthP2_st_v_mem = strengthP2_sv := by
  rcases strengthPath_sv_cases (strengthP2_st.prefixSubpath .v strengthP2_st_v_mem) with h | h
  · exfalso
    have hmem : (⟨.s, .v, stE_sv⟩ : Arc strengthNetwork.graph) ∈ strengthP2_st.arrows := by
      rw [← strengthP2_st.arrows_prefix_append_suffix .v strengthP2_st_v_mem, h,
        strengthP1_sv_arrows]
      simp
    rw [strengthP2_st_arrows, st_mem_arrows_iff] at hmem
    simp at hmem
  · exact h

private theorem strengthILPSol_feasible (ord : PathOrder strengthNetwork) :
    IsMSPNDILPFeasible strengthNetwork ord strengthTraffic strengthILPSol ∧
      mspndObj strengthNetwork strengthILPSol = 9 := by
  classical
  have harc_sv : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      arcPathFlow strengthILPSol .s .v arc = if (x, y) ∈ [(.s, .v)] then 1 else 0 := by
    intro x y arc
    rw [arcPathFlow_eq_sum, strength_sum_sv]
    simp only [strengthILPSol, strengthP1_sv_ne_P2_sv.symm, ↓reduceIte, add_zero, ite_self,
      st_mem_arrows_iff, strengthP1_sv_arrows, List.map_cons, List.map_nil]
  have harc_st : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      arcPathFlow strengthILPSol .s .t arc =
        if (x, y) ∈ [(.s, .a0), (.a0, .a1), (.a1, .b1), (.b1, .c1), (.c1, .d1),
          (.d1, .e1), (.e1, .e0), (.e0, .t)] then 1 else 0 := by
    intro x y arc
    rw [arcPathFlow_eq_sum, strength_sum_st]
    simp only [strengthILPSol, strengthP1_st_ne_P3_st, strengthP2_st_ne_P3_st, ↓reduceIte,
      zero_add, ite_self, st_mem_arrows_iff, strengthP3_st_arrows, List.map_cons, List.map_nil]
  have hlp : IsMSPNDLPFeasible strengthNetwork ord strengthTraffic strengthILPSol :=
    { conn := fun src dst hsd ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [strength_sum_st]
          simp [strengthILPSol, strengthP1_st_ne_P3_st, strengthP2_st_ne_P3_st]
        · rw [strength_sum_sv]
          simp [strengthILPSol, strengthP1_sv_ne_P2_sv.symm]
      edgeBuying := fun src dst hsd x y arc ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [harc_st arc]
          rcases strengthArc_cases arc with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthILPSol]
        · rw [harc_sv arc]
          rcases strengthArc_cases arc with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthILPSol]
      cap := fun x y arc ↦ by
        rw [strength_sum_K, harc_st arc, harc_sv arc]
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          simp [strengthTraffic, strengthNetwork, strengthILPSol]
      shortest := fun src dst hsd p ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlf : longerPathFlow ord strengthILPSol p =
              if ord.lt p strengthP3_st then 1 else 0 := by
            rw [longerPathFlow_eq_sum, strength_sum_st]
            simp [strengthILPSol, strengthP1_st_ne_P3_st, strengthP2_st_ne_P3_st]
          rw [hlf]
          rcases strengthPath_st_cases p with rfl | rfl | rfl
          · have hec : strengthP1_st.edgeCount = 4 := by
              rw [← SimplePath.length_arrows, strengthP1_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP1_st_arrows]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, strengthILPSol]
            split_ifs <;> norm_num
          · have hec : strengthP2_st.edgeCount = 5 := by
              rw [← SimplePath.length_arrows, strengthP2_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP2_st_arrows]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, strengthILPSol]
            split_ifs <;> norm_num
          · have hec : strengthP3_st.edgeCount = 8 := by
              rw [← SimplePath.length_arrows, strengthP3_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP3_st_arrows]
            simp [ord.irrefl, strengthILPSol]; norm_num
        · have hlf : longerPathFlow ord strengthILPSol p =
              if ord.lt p strengthP1_sv then 1 else 0 := by
            rw [longerPathFlow_eq_sum, strength_sum_sv]
            simp [strengthILPSol, strengthP1_sv_ne_P2_sv.symm]
          rw [hlf]
          rcases strengthPath_sv_cases p with rfl | rfl
          · have hec : strengthP1_sv.edgeCount = 1 := by
              rw [← SimplePath.length_arrows, strengthP1_sv_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP1_sv_arrows]
            simp [ord.irrefl, strengthILPSol]
          · have hnot : ¬ ord.lt strengthP2_sv strengthP1_sv := fun hlt ↦
              ord.asymm hlt
                (ord.of_pathLen_lt (by rw [strengthP1_sv_len, strengthP2_sv_len]; omega))
            have hec : strengthP2_sv.edgeCount = 2 := by
              rw [← SimplePath.length_arrows, strengthP2_sv_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP2_sv_arrows]
            simp [hnot, strengthILPSol]
      connDown := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthILPSol]
      connUp := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthILPSol, strengthNetwork]
      x_nonneg := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthILPSol]
      x_le_mult := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthILPSol, strengthNetwork]
      y_nonneg := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthILPSol]
      y_le_one := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthILPSol]
      z_nonneg := fun x y _ p ↦ by
        dsimp only [strengthILPSol]; split <;> try norm_num
        all_goals split_ifs <;> norm_num }
  have hint : IsMSPNDIntegral strengthNetwork strengthTraffic strengthILPSol :=
    { x_int := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          first
          | (refine ⟨1, by simp [strengthNetwork], ?_⟩; norm_num [strengthILPSol]; done)
          | (refine ⟨0, Nat.zero_le _, ?_⟩; norm_num [strengthILPSol])
      y_bin := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthILPSol]
      z_bin := fun x y _ p ↦ by
        dsimp only [strengthILPSol]; split <;> try (left; rfl)
        all_goals split_ifs <;> simp }
  have hobj : mspndObj strengthNetwork strengthILPSol = 9 := by
    rw [mspndObj_eq_arrowSum, strength_arrowSum_eq]
    simp [strengthILPSol, stE_sb, stE_bv, stE_sv, stE_vd, stE_de, stE_et, stE_sa0, stE_a0a1,
      stE_a1b1, stE_b1c1, stE_c1d1, stE_d1e1, stE_e1e0, stE_e0t]
    norm_num
  exact ⟨(isMSPNDILPFeasible_iff ..).mpr ⟨hlp, hint⟩, hobj⟩

private theorem strengthFractionalSol_feasible (ord : PathOrder strengthNetwork) :
    IsMSPNDLPFeasible strengthNetwork ord strengthTraffic strengthFractionalSol ∧
      mspndObj strengthNetwork strengthFractionalSol = 17 / 2 ∧
      ¬ SatisfiesSubpathInequalities strengthNetwork strengthTraffic strengthFractionalSol := by
  classical
  have harc_sv : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      arcPathFlow strengthFractionalSol .s .v arc = if (x, y) ∈ [(.s, .v)] then 1 else 0 := by
    intro x y arc
    rw [arcPathFlow_eq_sum, strength_sum_sv]
    simp only [strengthFractionalSol, strengthP1_sv_ne_P2_sv.symm, ↓reduceIte, add_zero, ite_self,
      st_mem_arrows_iff, strengthP1_sv_arrows, List.map_cons, List.map_nil]
  have harc_st : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      arcPathFlow strengthFractionalSol .s .t arc =
        (if (x, y) ∈ [(.s, .b), (.b, .v), (.v, .d), (.d, .e), (.e, .t)] then (1 / 2 : ℝ) else 0)
        + (if (x, y) ∈ [(.s, .a0), (.a0, .a1), (.a1, .b1), (.b1, .c1), (.c1, .d1),
            (.d1, .e1), (.e1, .e0), (.e0, .t)] then 1 / 2 else 0) := by
    intro x y arc
    rw [arcPathFlow_eq_sum, strength_sum_st]
    simp only [strengthFractionalSol, strengthP1_st_ne_P2_st, strengthP1_st_ne_P3_st, or_self,
      true_or, or_true, ↓reduceIte, zero_add, ite_self, st_mem_arrows_iff, strengthP2_st_arrows,
      strengthP3_st_arrows, List.map_cons, List.map_nil]
  have hlp : IsMSPNDLPFeasible strengthNetwork ord strengthTraffic strengthFractionalSol :=
    { conn := fun src dst hsd ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [strength_sum_st]
          simp only [strengthFractionalSol, strengthP1_st_ne_P2_st, strengthP1_st_ne_P3_st,
            or_self, true_or, or_true, ↓reduceIte]
          norm_num
        · rw [strength_sum_sv]
          simp [strengthFractionalSol, strengthP1_sv_ne_P2_sv.symm]
      edgeBuying := fun src dst hsd x y arc ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [harc_st arc]
          rcases strengthArc_cases arc with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;>
            simp [strengthFractionalSol]
          all_goals norm_num
        · rw [harc_sv arc]
          rcases strengthArc_cases arc with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthFractionalSol]
      cap := fun x y arc ↦ by
        rw [strength_sum_K, harc_st arc, harc_sv arc]
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          simp [strengthTraffic, strengthNetwork, strengthFractionalSol]
      shortest := fun src dst hsd p ↦ by
        rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlf : longerPathFlow ord strengthFractionalSol p =
              (if ord.lt p strengthP2_st then (1 / 2 : ℝ) else 0) +
              (if ord.lt p strengthP3_st then 1 / 2 else 0) := by
            rw [longerPathFlow_eq_sum, strength_sum_st]
            simp [strengthFractionalSol, strengthP1_st_ne_P2_st, strengthP1_st_ne_P3_st]
          rw [hlf]
          rcases strengthPath_st_cases p with rfl | rfl | rfl
          · have hec : strengthP1_st.edgeCount = 4 := by
              rw [← SimplePath.length_arrows, strengthP1_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP1_st_arrows]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              strengthFractionalSol]
            split_ifs <;> norm_num
          · have hec : strengthP2_st.edgeCount = 5 := by
              rw [← SimplePath.length_arrows, strengthP2_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP2_st_arrows]
            simp only [ord.irrefl, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, strengthFractionalSol]
            split_ifs <;> norm_num
          · have hnot : ¬ ord.lt strengthP3_st strengthP2_st := fun hlt ↦
              ord.asymm hlt
                (ord.of_pathLen_lt (by rw [strengthP2_st_len, strengthP3_st_len]; omega))
            have hec : strengthP3_st.edgeCount = 8 := by
              rw [← SimplePath.length_arrows, strengthP3_st_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP3_st_arrows]
            simp only [ord.irrefl, hnot, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, strengthFractionalSol]
            norm_num
        · have hlf : longerPathFlow ord strengthFractionalSol p =
              if ord.lt p strengthP1_sv then 1 else 0 := by
            rw [longerPathFlow_eq_sum, strength_sum_sv]
            simp [strengthFractionalSol, strengthP1_sv_ne_P2_sv.symm]
          rw [hlf]
          rcases strengthPath_sv_cases p with rfl | rfl
          · have hec : strengthP1_sv.edgeCount = 1 := by
              rw [← SimplePath.length_arrows, strengthP1_sv_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP1_sv_arrows]
            simp [ord.irrefl, strengthFractionalSol]
          · have hnot : ¬ ord.lt strengthP2_sv strengthP1_sv := fun hlt ↦
              ord.asymm hlt
                (ord.of_pathLen_lt (by rw [strengthP1_sv_len, strengthP2_sv_len]; omega))
            have hec : strengthP2_sv.edgeCount = 2 := by
              rw [← SimplePath.length_arrows, strengthP2_sv_arrows]; rfl
            rw [hec, pathYSum_eq, strengthP2_sv_arrows]
            simp [hnot, strengthFractionalSol]; norm_num
      connDown := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthFractionalSol]
      connUp := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> simp [strengthFractionalSol, strengthNetwork]
      x_nonneg := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthFractionalSol]
      x_le_mult := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;>
          simp [strengthFractionalSol, strengthNetwork] <;> norm_num
      y_nonneg := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthFractionalSol]
      y_le_one := fun x y arc ↦ by
        rcases strengthArc_cases arc with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨rfl, rfl, rfl⟩ <;> norm_num [strengthFractionalSol]
      z_nonneg := fun x y _ p ↦ by
        dsimp only [strengthFractionalSol]; split <;> try norm_num
        all_goals split_ifs <;> norm_num }
  have hobj : mspndObj strengthNetwork strengthFractionalSol = 17 / 2 := by
    rw [mspndObj_eq_arrowSum, strength_arrowSum_eq]
    simp [strengthFractionalSol, stE_sb, stE_bv, stE_sv, stE_vd, stE_de, stE_et, stE_sa0, stE_a0a1,
      stE_a1b1, stE_b1c1, stE_c1d1, stE_d1e1, stE_e1e0, stE_e0t]
    norm_num
  have hviol : ¬ SatisfiesSubpathInequalities strengthNetwork strengthTraffic
      strengthFractionalSol := by
    intro hsat
    have hle := hsat.prefix_ge (by simp [strengthTraffic]) strengthP2_st .v strengthP2_st_v_mem
      (by simp [strengthTraffic])
    rw [strengthP2_st_prefix_v] at hle
    simp only [strengthFractionalSol, strengthP1_sv_ne_P2_sv.symm, true_or, ↓reduceIte] at hle
    norm_num at hle
  exact ⟨hlp, hobj, hviol⟩

private theorem walk_eq_nil_of_eq {V : Type*} {G : Digraph V} {u : V} (p : SimplePath G u u) :
    p.walk = ArrowWalk.nil (Q := G.AdjHom) u := by
  have h0 : p.walk.length = 0 := by
    rw [← SimplePath.edgeCount_eq, p.eq_nil, SimplePath.edgeCount_nil]
  cases h : p.walk with
  | nil => rfl
  | cons q e =>
    rw [h] at h0
    simp at h0

private theorem strength_ilp_satisfies_subpath (ord : PathOrder strengthNetwork)
    {sol : MSPNDSolution strengthNetwork}
    (hlp : IsMSPNDLPFeasible strengthNetwork ord strengthTraffic sol)
    (hxy : IsMSPNDXYIntegral strengthNetwork sol) :
    SatisfiesSubpathInequalities strengthNetwork strengthTraffic sol := by
  classical
  choose χ _ hχ_eq using fun x y (arc : strengthNetwork.graph.AdjHom x y) ↦ hxy.x_int arc
  obtain ⟨pSt, hpSt, hpSt1, hpSt0⟩ :=
    z_eq_indicator_of_integral_xy (s := .s) (t := .t) hlp hxy (fun x y arc ↦ χ x y arc)
      (fun x y arc ↦ hχ_eq x y arc) (by simp [strengthTraffic]) (by decide)
  obtain ⟨pSv, hpSv, hpSv1, _⟩ :=
    z_eq_indicator_of_integral_xy (s := .s) (t := .v) hlp hxy (fun x y arc ↦ χ x y arc)
      (fun x y arc ↦ hχ_eq x y arc) (by simp [strengthTraffic]) (by decide)
  refine ⟨fun {src dst} hsd p w hw hsw ↦ ?_, fun {src dst} hsd p w hw hwt ↦ ?_⟩
  · rcases (strengthTraffic_pos_iff src dst).mp hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (strengthTraffic_pos_iff .s w).mp hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hself : p.prefixSubpath .t hw = p := by
          have hcomp := p.prefixSubpath_comp_suffixSubpath .t hw
          rw [walk_eq_nil_of_eq (p.suffixSubpath .t hw)] at hcomp
          exact SimplePath.ext (by simpa using hcomp)
        rw [hself]
      · rcases eq_or_ne p pSt with rfl | hp
        · have hpre_act : strengthNetwork.IsActivePath (fun x y arc ↦ χ x y arc)
              (p.prefixSubpath .v hw) := by
            rw [CapacitatedNetwork.isActivePath_iff]
            intro a ha
            have hact := (CapacitatedNetwork.isActivePath_iff _).mp
              ((CapacitatedNetwork.isShortestActivePath_iff _).mp hpSt).1
            exact hact a (by
              rw [← p.arrows_prefix_append_suffix .v hw]; exact List.mem_append_left _ ha)
          by_cases hEq : p.prefixSubpath .v hw = pSv
          · rw [hEq, hpSt1, hpSv1]
          · exfalso
            rcases strengthPath_sv_cases (p.prefixSubpath .v hw) with hpre1 | hpre2
            · rcases strengthPath_sv_cases pSv with hq1 | hq2
              · exact hEq (hpre1.trans hq1.symm)
              · rcases ((CapacitatedNetwork.isShortestActivePath_iff _).mp hpSv).2
                  strengthP1_sv (hpre1 ▸ hpre_act) with h | hlt
                · exact strengthP1_sv_ne_P2_sv (h.trans hq2)
                · rw [hq2] at hlt
                  exact ord.asymm hlt
                    (ord.of_pathLen_lt (by rw [strengthP1_sv_len, strengthP2_sv_len]; omega))
            · rcases strengthPath_sv_cases pSv with hq1 | hq2
              · have hpSt_eq : p = strengthP2_st := by
                  rcases strengthPath_st_cases p with h1 | h2 | h3
                  · exfalso
                    have hmem : (⟨.s, .b, stE_sb⟩ : Arc strengthNetwork.graph) ∈
                        strengthP1_st.arrows := by
                      rw [← h1, ← p.arrows_prefix_append_suffix .v hw, hpre2, strengthP2_sv_arrows]
                      simp
                    rw [strengthP1_st_arrows] at hmem; simp at hmem
                  · exact h2
                  · exfalso
                    rw [h3] at hw
                    simp [strengthP3_st] at hw
                have hP1st_act : strengthNetwork.IsActivePath (fun x y arc ↦ χ x y arc)
                    strengthP1_st := by
                  have hact_sv := (CapacitatedNetwork.isActivePath_iff _).mp
                    ((CapacitatedNetwork.isShortestActivePath_iff _).mp hpSv).1
                  have hact_st := (CapacitatedNetwork.isActivePath_iff _).mp
                    ((CapacitatedNetwork.isShortestActivePath_iff _).mp hpSt).1
                  rw [hq1] at hact_sv
                  rw [hpSt_eq] at hact_st
                  rw [CapacitatedNetwork.isActivePath_iff]
                  intro a ha
                  rw [strengthP1_st_arrows] at ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl | rfl | rfl
                  · exact hact_sv _ (by rw [strengthP1_sv_arrows]; simp)
                  · exact hact_st _ (by rw [strengthP2_st_arrows]; simp)
                  · exact hact_st _ (by rw [strengthP2_st_arrows]; simp)
                  · exact hact_st _ (by rw [strengthP2_st_arrows]; simp)
                rcases ((CapacitatedNetwork.isShortestActivePath_iff _).mp hpSt).2
                  strengthP1_st hP1st_act with h | hlt
                · exact strengthP1_st_ne_P2_st (h.trans hpSt_eq)
                · rw [hpSt_eq] at hlt
                  exact ord.asymm hlt
                    (ord.of_pathLen_lt (by rw [strengthP1_st_len, strengthP2_st_len]; omega))
              · exact hEq (hpre2.trans hq2.symm)
        · rw [hpSt0 p hp]
          exact hlp.z_nonneg .s .v (by simp [strengthTraffic]) _
    · rcases (strengthTraffic_pos_iff .s w).mp hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exfalso
        rcases strengthPath_sv_cases p with rfl | rfl
        · simp [strengthP1_sv] at hw
        · simp [strengthP2_sv] at hw
      · have hself : p.prefixSubpath .v hw = p := by
          have hcomp := p.prefixSubpath_comp_suffixSubpath .v hw
          rw [walk_eq_nil_of_eq (p.suffixSubpath .v hw)] at hcomp
          exact SimplePath.ext (by simpa using hcomp)
        rw [hself]
  · rcases (strengthTraffic_pos_iff w dst).mp hwt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (strengthTraffic_pos_iff src .t).mp hsd with ⟨rfl, _⟩ | ⟨rfl, hcontra⟩
      · have hself : p.suffixSubpath .s hw = p := by
          have hcomp := p.prefixSubpath_comp_suffixSubpath .s hw
          rw [walk_eq_nil_of_eq (p.prefixSubpath .s hw)] at hcomp
          exact SimplePath.ext (by simpa using hcomp)
        rw [hself]
      · exact absurd hcontra (by decide)
    · rcases (strengthTraffic_pos_iff src .v).mp hsd with ⟨rfl, hcontra⟩ | ⟨rfl, _⟩
      · exact absurd hcontra (by decide)
      · have hself : p.suffixSubpath .s hw = p := by
          have hcomp := p.prefixSubpath_comp_suffixSubpath .s hw
          rw [walk_eq_nil_of_eq (p.prefixSubpath .s hw)] at hcomp
          exact SimplePath.ext (by simpa using hcomp)
        rw [hself]

private theorem strength_strengthened_lp_ge_nine (ord : PathOrder strengthNetwork)
    {sol : MSPNDSolution strengthNetwork}
    (hlp : IsMSPNDLPFeasible strengthNetwork ord strengthTraffic sol)
    (hsub : SatisfiesSubpathInequalities strengthNetwork strengthTraffic sol) :
    9 ≤ mspndObj strengthNetwork sol := by
  classical
  have hxy_eq : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      sol.x arc = sol.y arc := by
    intro x y arc
    have hd := hlp.connDown arc
    have hu := hlp.connUp arc
    simp only [strengthNetwork, Nat.cast_one, one_mul] at hu
    linarith
  have hX_sv : sol.z strengthP1_sv + 2 * sol.z strengthP1_st ≤ sol.x stE_sv := by
    have hcap := hlp.cap stE_sv
    rw [strength_sum_K] at hcap
    have h1 : sol.z strengthP1_sv ≤ arcPathFlow sol .s .v stE_sv :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_sv (by rw [strengthP1_sv_arrows]; simp)
    have h2 : sol.z strengthP1_st ≤ arcPathFlow sol .s .t stE_sv :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_sv (by rw [strengthP1_st_arrows]; simp)
    have hTst : (strengthTraffic .s .t : ℝ) = 2 := by simp [strengthTraffic]
    have hTsv : (strengthTraffic .s .v : ℝ) = 1 := by simp [strengthTraffic]
    have hcc : (strengthNetwork.ccap stE_sv : ℝ) = 1 := by simp [strengthNetwork]
    rw [hTst, hTsv, hcc] at hcap
    linarith
  have hX_sb : sol.z strengthP2_sv + 2 * sol.z strengthP2_st ≤ sol.x stE_sb := by
    have hcap := hlp.cap stE_sb
    rw [strength_sum_K] at hcap
    have h1 : sol.z strengthP2_sv ≤ arcPathFlow sol .s .v stE_sb :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_sb (by rw [strengthP2_sv_arrows]; simp)
    have h2 : sol.z strengthP2_st ≤ arcPathFlow sol .s .t stE_sb :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_sb (by rw [strengthP2_st_arrows]; simp)
    have hTst : (strengthTraffic .s .t : ℝ) = 2 := by simp [strengthTraffic]
    have hTsv : (strengthTraffic .s .v : ℝ) = 1 := by simp [strengthTraffic]
    have hcc : (strengthNetwork.ccap stE_sb : ℝ) = 1 := by simp [strengthNetwork]
    rw [hTst, hTsv, hcc] at hcap
    linarith
  have hX_bv : sol.z strengthP2_sv + 2 * sol.z strengthP2_st ≤ sol.x stE_bv := by
    have hcap := hlp.cap stE_bv
    rw [strength_sum_K] at hcap
    have h1 : sol.z strengthP2_sv ≤ arcPathFlow sol .s .v stE_bv :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_bv (by rw [strengthP2_sv_arrows]; simp)
    have h2 : sol.z strengthP2_st ≤ arcPathFlow sol .s .t stE_bv :=
      z_le_arcPathFlow hlp (by simp [strengthTraffic]) stE_bv (by rw [strengthP2_st_arrows]; simp)
    have hTst : (strengthTraffic .s .t : ℝ) = 2 := by simp [strengthTraffic]
    have hTsv : (strengthTraffic .s .v : ℝ) = 1 := by simp [strengthTraffic]
    have hcc : (strengthNetwork.ccap stE_bv : ℝ) = 1 := by simp [strengthNetwork]
    rw [hTst, hTsv, hcc] at hcap
    linarith
  have hconn_sv : 1 ≤ sol.z strengthP1_sv + sol.z strengthP2_sv := by
    have h := hlp.conn .s .v (by simp [strengthTraffic])
    rw [strength_sum_sv] at h; exact h
  have hshort_sv : sol.z strengthP2_sv ≤ 1 - sol.x stE_sv := by
    have hlt : ord.lt strengthP1_sv strengthP2_sv :=
      ord.of_pathLen_lt (by rw [strengthP1_sv_len, strengthP2_sv_len]; omega)
    have hshort := hlp.shortest .s .v (by simp [strengthTraffic]) strengthP1_sv
    have hle := (z_le_longerPathFlow hlp (by simp [strengthTraffic]) hlt).trans hshort
    have hec : strengthP1_sv.edgeCount = 1 := by
      rw [← SimplePath.length_arrows, strengthP1_sv_arrows]; rfl
    have hys : pathYSum sol strengthP1_sv = sol.y stE_sv := by
      rw [pathYSum_eq, strengthP1_sv_arrows]; simp
    rw [hec, hys, ← hxy_eq stE_sv] at hle
    simpa using hle
  have hzP1st_zero : sol.z strengthP1_st = 0 := by
    have hnn := hlp.z_nonneg .s .t (by simp [strengthTraffic]) strengthP1_st
    linarith
  have hsub_le : sol.z strengthP2_st ≤ sol.z strengthP2_sv := by
    have hle := hsub.prefix_ge (by simp [strengthTraffic]) strengthP2_st .v strengthP2_st_v_mem
      (by simp [strengthTraffic])
    rwa [strengthP2_st_prefix_v] at hle
  have hconn_st : 1 - sol.z strengthP2_st ≤ sol.z strengthP3_st := by
    have h := hlp.conn .s .t (by simp [strengthTraffic])
    rw [strength_sum_st, hzP1st_zero] at h; linarith
  have hthick_P2 : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      (⟨x, y, arc⟩ : Arc strengthNetwork.graph) ∈ strengthP2_st.arrows →
      sol.z strengthP2_st ≤ sol.x arc := fun arc hmem ↦
    (z_le_arcPathFlow hlp (by simp [strengthTraffic]) arc hmem).trans
      ((hlp.edgeBuying .s .t (by simp [strengthTraffic]) arc).trans (hlp.connDown arc))
  have hthick_P3 : ∀ {x y : StrengthVertex} (arc : strengthNetwork.graph.AdjHom x y),
      (⟨x, y, arc⟩ : Arc strengthNetwork.graph) ∈ strengthP3_st.arrows →
      sol.z strengthP3_st ≤ sol.x arc := fun arc hmem ↦
    (z_le_arcPathFlow hlp (by simp [strengthTraffic]) arc hmem).trans
      ((hlp.edgeBuying .s .t (by simp [strengthTraffic]) arc).trans (hlp.connDown arc))
  have h_vd := hthick_P2 stE_vd (by rw [strengthP2_st_arrows]; simp)
  have h_de := hthick_P2 stE_de (by rw [strengthP2_st_arrows]; simp)
  have h_et := hthick_P2 stE_et (by rw [strengthP2_st_arrows]; simp)
  have h_sa0 := hthick_P3 stE_sa0 (by rw [strengthP3_st_arrows]; simp)
  have h_a0a1 := hthick_P3 stE_a0a1 (by rw [strengthP3_st_arrows]; simp)
  have h_a1b1 := hthick_P3 stE_a1b1 (by rw [strengthP3_st_arrows]; simp)
  have h_b1c1 := hthick_P3 stE_b1c1 (by rw [strengthP3_st_arrows]; simp)
  have h_c1d1 := hthick_P3 stE_c1d1 (by rw [strengthP3_st_arrows]; simp)
  have h_d1e1 := hthick_P3 stE_d1e1 (by rw [strengthP3_st_arrows]; simp)
  have h_e1e0 := hthick_P3 stE_e1e0 (by rw [strengthP3_st_arrows]; simp)
  have h_e0t := hthick_P3 stE_e0t (by rw [strengthP3_st_arrows]; simp)
  rw [mspndObj_eq_arrowSum, strength_arrowSum_eq]
  linarith

/-- **Theorem 1 (`th:strengthening_inequality`, `main.tex:611-685`).**
The subpath constraint `(6)` is polyhedrally strengthening for MSPND, even when all arc lengths
are `1`. Specifically, on the 13-vertex, 14-arc unit-length instance
`(strengthNetwork, strengthTraffic)`, for **every** tie-breaking `PathOrder ord`:
1. Every arc has unit length (`strengthNetwork.len e = 1`).
2. Constraint `(6)` is valid for all integer MSPND solutions on this instance.
3. The ILP admits a feasible solution (`strengthILPSol`) of objective `9`.
4. The original LP relaxation admits a feasible fractional solution (`strengthFractionalSol`) of
   objective `17 / 2 = 8.5 < 9`, which violates `(6)`.
5. Every LP-feasible solution satisfying `(6)` has objective at least `9`. -/
theorem strengthening_inequality_polyhedrally_strengthening (ord : PathOrder strengthNetwork) :
    (∀ ⦃x y : StrengthVertex⦄ (arc : strengthNetwork.graph.AdjHom x y),
      strengthNetwork.len arc = 1) ∧
    (∀ sol : MSPNDSolution strengthNetwork,
      IsMSPNDILPFeasible strengthNetwork ord strengthTraffic sol →
      SatisfiesSubpathInequalities strengthNetwork strengthTraffic sol) ∧
    (IsMSPNDILPFeasible strengthNetwork ord strengthTraffic strengthILPSol ∧
      mspndObj strengthNetwork strengthILPSol = 9) ∧
    (IsMSPNDLPFeasible strengthNetwork ord strengthTraffic strengthFractionalSol ∧
      mspndObj strengthNetwork strengthFractionalSol = 17 / 2 ∧
      ¬ SatisfiesSubpathInequalities strengthNetwork strengthTraffic strengthFractionalSol) ∧
    (∀ sol : MSPNDSolution strengthNetwork,
      IsMSPNDLPFeasible strengthNetwork ord strengthTraffic sol →
      SatisfiesSubpathInequalities strengthNetwork strengthTraffic sol →
      9 ≤ mspndObj strengthNetwork sol) := by
  exact ⟨fun _ _ _ ↦ rfl,
    fun sol h ↦ by
      have h' := (isMSPNDILPFeasible_iff ..).mp h
      exact strength_ilp_satisfies_subpath ord h'.1 h'.2.toIsMSPNDXYIntegral,
    strengthILPSol_feasible ord,
    strengthFractionalSol_feasible ord,
    fun sol hlp hsub ↦ strength_strengthened_lp_ge_nine ord hlp hsub⟩

end Papers.arxiv_2605_06319
