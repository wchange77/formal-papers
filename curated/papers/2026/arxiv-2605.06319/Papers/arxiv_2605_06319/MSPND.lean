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

public import Papers.arxiv_2605_06319.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Section 3: Exact Shortest-Path Network Design (`MSPND`) ILP and LP Relaxation (`arXiv:2605.06319`)

Formalization of the path-based integer linear program `(4a)`–`(4i)` and its LP relaxation
`(4a)`–`(4f)`, `(4g')`–`(4i')` from Section 3 of Chimani and Ilsen, *Designing Capacitated
Subnetworks for Shortest Path Routing* (`arXiv:2605.06319`, `main.tex:386-453`).

## Main definitions

* `Papers.arxiv_2605_06319.allSimplePaths`: canonical finite set `P_{s,t}` of all simple `s`–`t`
  paths in a finite digraph.
* `Papers.arxiv_2605_06319.MSPNDSolution`: variable assignment `(x, y, z)` for the MSPND LP/ILP.
* `Papers.arxiv_2605_06319.IsMSPNDLPFeasible`: LP relaxation constraints `(4a)`–`(4f)` and
  `(4g')`–`(4i')`.
* `Papers.arxiv_2605_06319.IsMSPNDIntegral`, `Papers.arxiv_2605_06319.IsMSPNDILPFeasible`:
  integrality constraints `(4g)`–`(4i)` and full ILP feasibility.
* `Papers.arxiv_2605_06319.IsFullDuplexMSPND`: full-duplex symmetry constraints `x_{uv} = x_{vu}`
  and `y_{uv} = y_{vu}` (`main.tex:429-430`).

## Main results

* `Papers.arxiv_2605_06319.z_le_one_of_lpFeasible`: constraint `(4b)` already implies `z_P ≤ 1`
  for every non-trivial path `P` (`main.tex:443-444`).
* `Papers.arxiv_2605_06319.z_eq_indicator_of_integral_xy` and
  `Papers.arxiv_2605_06319.exists_ilpFeasible_of_lpFeasible_integral_xy`: integrality of `x` and
  `y` automatically forces binary `z` (for `s ≠ t`) and never requires branching on `z`-variables
  (`main.tex:451-452`).
* `Papers.arxiv_2605_06319.isSPNDFeasible_iff_exists_ilpFeasible`: exact equivalence between
  SPND subnetwork feasibility and MSPND ILP feasibility (`main.tex:415-426`).
-/

public section

namespace Papers.arxiv_2605_06319

open Finset TauCeti

/-! ### Canonical Finite Set of Simple Paths `P_{s,t}` -/

/-- Canonical finite set `P_{s,t}` of all simple `s`–`t` paths in a digraph on a finite vertex
type (`main.tex:394`). -/
noncomputable def allSimplePaths {V : Type*} [Finite V] (G : Digraph V) (s t : V) :
    Finset (SimplePath G s t) :=
  (Set.toFinite (Set.univ : Set (SimplePath G s t))).toFinset

/-- Every simple `s`–`t` path belongs to `allSimplePaths G s t`. -/
@[simp]
theorem mem_allSimplePaths {V : Type*} [Finite V] {G : Digraph V} {s t : V}
    (p : SimplePath G s t) : p ∈ allSimplePaths G s t := by
  simp [allSimplePaths]

/-- `allSimplePaths G s t` equals any `Finset` containing every simple `s`–`t` path. -/
theorem allSimplePaths_eq_of_forall_mem {V : Type*} [Finite V] {G : Digraph V} {s t : V}
    {S : Finset (SimplePath G s t)} (hS : ∀ p : SimplePath G s t, p ∈ S) :
    allSimplePaths G s t = S := by
  ext p
  simp [hS p]

/-! ### MSPND Variables, LP Relaxation, and ILP Formulation (`main.tex:398-444`) -/

/-- Variable tuple `(x, y, z)` for the MSPND ILP and its LP relaxation (`main.tex:398-414`):
`x_a` is the (possibly fractional) number of active connections on arc `a`, `y_a` is the arc
activation variable, and `z_P` is the path variable for `P ∈ P_{s,t}`. -/
@[ext]
structure MSPNDSolution {V : Type*} (N : CapacitatedNetwork V) where
  /-- Connection count variables `x_a` (`main.tex:415`). -/
  x : Assignment N.graph.AdjHom ℝ
  /-- Arc activation variables `y_a` (`main.tex:416`). -/
  y : Assignment N.graph.AdjHom ℝ
  /-- Path activation variables `z_P` (`main.tex:418-419`). -/
  z : ∀ ⦃s t : V⦄, SimplePath N.graph s t → ℝ

/-- Objective value `∑_{a ∈ A} x_a` of an MSPND solution (`main.tex:400`). -/
def mspndObj {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    [∀ u v, Fintype (N.graph.AdjHom u v)] (sol : MSPNDSolution N) : ℝ :=
  N.totalConnectionsReal sol.x

/-- `mspndObj` as an `arrowSum`. -/
theorem mspndObj_eq_arrowSum {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    [∀ u v, Fintype (N.graph.AdjHom u v)] (sol : MSPNDSolution N) :
    mspndObj N sol = arrowSum sol.x Finset.univ Finset.univ :=
  N.totalConnectionsReal_eq_arrowSum sol.x

/-- Sum of `sol.y` along all arcs of a simple path `p`. -/
def pathYSum {V : Type*} {N : CapacitatedNetwork V} (sol : MSPNDSolution N)
    {s t : V} (p : SimplePath N.graph s t) : ℝ :=
  (p.arrows.map fun a ↦ sol.y a.2.2).sum

/-- Evaluation of `pathYSum`. -/
theorem pathYSum_eq {V : Type*} {N : CapacitatedNetwork V} (sol : MSPNDSolution N)
    {s t : V} (p : SimplePath N.graph s t) :
    pathYSum sol p = (p.arrows.map fun a ↦ sol.y a.2.2).sum := by
  rfl

/-- `pathYSum` of a single-arc path `[u, v]` equals `sol.y e`. -/
@[simp]
theorem pathYSum_single {V : Type*} {N : CapacitatedNetwork V} (sol : MSPNDSolution N)
    {u v : V} (e : N.graph.AdjHom u v) (huv : u ≠ v) :
    pathYSum sol (SimplePath.single e huv) = sol.y e := by
  simp [pathYSum_eq, SimplePath.arrows_single]

/-- Sum of `sol.z p` over all `s`–`t` paths containing arc `a = ⟨u, v, e⟩`. -/
noncomputable def arcPathFlow {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (sol : MSPNDSolution N) (s t : V) {u v : V} (e : N.graph.AdjHom u v) : ℝ := by
  classical
  exact ∑ p ∈ allSimplePaths N.graph s t,
    if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then sol.z p else 0

/-- Expansion of `arcPathFlow` for any decidable arc-membership instance. -/
theorem arcPathFlow_eq_sum {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (sol : MSPNDSolution N) (s t : V) {u v : V} (e : N.graph.AdjHom u v)
    [∀ p : SimplePath N.graph s t, Decidable ((⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows)] :
    arcPathFlow sol s t e =
      ∑ p ∈ allSimplePaths N.graph s t,
        if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then sol.z p else 0 := by
  rw [arcPathFlow]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl

/-- Sum of `sol.z q` over all `s`–`t` paths `q` strictly longer than `p` (`p ≺ q`). -/
noncomputable def longerPathFlow {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (ord : PathOrder N) (sol : MSPNDSolution N) {s t : V} (p : SimplePath N.graph s t) : ℝ := by
  classical
  exact ∑ q ∈ allSimplePaths N.graph s t, if ord.lt p q then sol.z q else 0

/-- Expansion of `longerPathFlow` for any decidable path-order instance. -/
theorem longerPathFlow_eq_sum {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (ord : PathOrder N) (sol : MSPNDSolution N) {s t : V} (p : SimplePath N.graph s t)
    [∀ q : SimplePath N.graph s t, Decidable (ord.lt p q)] :
    longerPathFlow ord sol p =
      ∑ q ∈ allSimplePaths N.graph s t, if ord.lt p q then sol.z q else 0 := by
  rw [longerPathFlow]
  exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl

/-- LP relaxation feasibility for MSPND: constraints `(4a)`–`(4f)` and `(4g')`–`(4i')`
(`main.tex:402-409, 439-441`). -/
structure IsMSPNDLPFeasible {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (sol : MSPNDSolution N) : Prop where
  /-- `(4a)` Connectivity: `∑_{P ∈ P_{s,t}} z_P ≥ 1` for all `(s, t) ∈ K`. -/
  conn : ∀ s t : V, 0 < T s t → 1 ≤ ∑ p ∈ allSimplePaths N.graph s t, sol.z p
  /-- `(4b)` Edge-buying: `∑_{P ∈ P_{s,t} : a ∈ P} z_P ≤ y_a` for all `(s, t) ∈ K, a ∈ A`. -/
  edgeBuying : ∀ s t : V, 0 < T s t → ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    arcPathFlow sol s t e ≤ sol.y e
  /-- `(4c)` Capacity: `∑_{(s,t) ∈ K} T(s, t) · ∑_{P ∈ P_{s,t} : a ∈ P} z_P ≤ ccap(a) · x_a`. -/
  cap : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0) ≤
      (N.ccap e : ℝ) * sol.x e
  /-- `(4d)` Shortest-path enforcement: `|P| - ∑_{a ∈ P} y_a ≥ ∑_{P' : P ≺ P'} z_{P'}`. -/
  shortest : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    longerPathFlow ord sol p ≤ (p.edgeCount : ℝ) - pathYSum sol p
  /-- `(4e)` Connection lower link: `y_a ≤ x_a`. -/
  connDown : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.y e ≤ sol.x e
  /-- `(4f)` Connection upper link: `x_a ≤ λ_a · y_a`. -/
  connUp : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e ≤ (N.mult e : ℝ) * sol.y e
  /-- `(4g')` Nonnegativity of `x_a`. -/
  x_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ sol.x e
  /-- `(4g')` Upper bound `x_a ≤ λ_a`. -/
  x_le_mult : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e ≤ (N.mult e : ℝ)
  /-- `(4h')` Nonnegativity of `y_a`. -/
  y_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ sol.y e
  /-- `(4h')` Upper bound `y_a ≤ 1`. -/
  y_le_one : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.y e ≤ 1
  /-- `(4i')` Nonnegativity of `z_P` for all `(s, t) ∈ K, P ∈ P_{s,t}`. -/
  z_nonneg : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t, 0 ≤ sol.z p

/-- Integrality of `x` and `y` variables (`(4g)` and `(4h)`, `main.tex:410-411`). -/
structure IsMSPNDXYIntegral {V : Type*} (N : CapacitatedNetwork V) (sol : MSPNDSolution N) : Prop
    where
  /-- `(4g)` `x_a ∈ {0, 1, ..., λ_a}`. -/
  x_int : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), ∃ k : ℕ, k ≤ N.mult e ∧ sol.x e = (k : ℝ)
  /-- `(4h)` `y_a ∈ {0, 1}`. -/
  y_bin : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.y e = 0 ∨ sol.y e = 1

/-- Full ILP integrality constraints `(4g)`–`(4i)` (`main.tex:410-412`). -/
structure IsMSPNDIntegral {V : Type*} (N : CapacitatedNetwork V) (T : TrafficMatrix V)
    (sol : MSPNDSolution N) : Prop extends IsMSPNDXYIntegral N sol where
  /-- `(4i)` `z_P ∈ {0, 1}` for all `(s, t) ∈ K, P ∈ P_{s,t}`. -/
  z_bin : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t, sol.z p = 0 ∨ sol.z p = 1

/-- Full MSPND ILP feasibility `(4a)`–`(4i)` (`main.tex:398-414`). -/
def IsMSPNDILPFeasible {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (sol : MSPNDSolution N) : Prop :=
  IsMSPNDLPFeasible N ord T sol ∧ IsMSPNDIntegral N T sol

/-- Characterization of `IsMSPNDILPFeasible`. -/
theorem isMSPNDILPFeasible_iff {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (sol : MSPNDSolution N) :
    IsMSPNDILPFeasible N ord T sol ↔
      IsMSPNDLPFeasible N ord T sol ∧ IsMSPNDIntegral N T sol :=
  Iff.rfl

/-- Full-duplex symmetry constraints `x_{uv} = x_{vu}` and `y_{uv} = y_{vu}`
(`main.tex:429-430`). -/
def IsFullDuplexMSPND {V : Type*} (N : CapacitatedNetwork V) (sol : MSPNDSolution N) : Prop :=
  N.IsFullDuplexConn sol.x ∧ N.IsFullDuplexConn sol.y

/-- Characterization of `IsFullDuplexMSPND`. -/
theorem isFullDuplexMSPND_iff {V : Type*} (N : CapacitatedNetwork V) (sol : MSPNDSolution N) :
    IsFullDuplexMSPND N sol ↔ N.IsFullDuplexConn sol.x ∧ N.IsFullDuplexConn sol.y :=
  Iff.rfl

/-! ### Basic Properties of `arcPathFlow`, `longerPathFlow`, and `pathYSum` -/

/-- When every arc of `p` has `sol.y a = 1`, `pathYSum sol p = p.edgeCount`. -/
theorem pathYSum_eq_edgeCount_of_all_one {V : Type*} {N : CapacitatedNetwork V}
    {sol : MSPNDSolution N} {s t : V} {p : SimplePath N.graph s t}
    (hall : ∀ a ∈ p.arrows, sol.y a.2.2 = 1) :
    pathYSum sol p = (p.edgeCount : ℝ) := by
  rw [pathYSum_eq, ← p.length_arrows]
  have haux : ∀ (l : List (Arc N.graph)),
      (∀ a ∈ l, sol.y a.2.2 = 1) → (l.map fun a ↦ sol.y a.2.2).sum = (l.length : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : sol.y a.2.2 = 1 := h a (List.mem_cons_self ..)
      have hl : (l.map fun x ↦ sol.y x.2.2).sum = (l.length : ℝ) :=
        ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      linarith
  exact haux p.arrows hall

section Helpers

variable {V : Type*} [Fintype V] {N : CapacitatedNetwork V}

/-- Every term `sol.z p` with `a ∈ p.arrows` is bounded above by `arcPathFlow`. -/
theorem z_le_arcPathFlow {ord : PathOrder N} {T : TrafficMatrix V} {sol : MSPNDSolution N}
    (h : IsMSPNDLPFeasible N ord T sol) {s t : V} (hst : 0 < T s t)
    {p : SimplePath N.graph s t} {u v : V} (e : N.graph.AdjHom u v)
    (hmem : (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows) :
    sol.z p ≤ arcPathFlow sol s t e := by
  rw [arcPathFlow]
  refine le_trans ?_ (Finset.single_le_sum (fun q _ ↦ ?_) (mem_allSimplePaths p))
  · simp [hmem]
  · split_ifs
    · exact h.z_nonneg s t hst q
    · exact le_rfl

/-- Every term `sol.z q` with `p ≺ q` is bounded above by `longerPathFlow`. -/
theorem z_le_longerPathFlow {ord : PathOrder N} {T : TrafficMatrix V} {sol : MSPNDSolution N}
    (h : IsMSPNDLPFeasible N ord T sol) {s t : V} (hst : 0 < T s t)
    {p q : SimplePath N.graph s t} (hlt : ord.lt p q) :
    sol.z q ≤ longerPathFlow ord sol p := by
  rw [longerPathFlow]
  refine le_trans ?_ (Finset.single_le_sum (fun r _ ↦ ?_) (mem_allSimplePaths q))
  · simp [hlt]
  · split_ifs
    · exact h.z_nonneg s t hst r
    · exact le_rfl

/-- **Implicit upper bound `z_P ≤ 1` (`main.tex:443-444`).**
For every terminal pair `(s, t) ∈ K` with `s ≠ t` and every `P ∈ P_{s,t}`, constraints `(4b)` and
`(4h')` imply `z_P ≤ 1` (no explicit `z_P ≤ 1` bound is needed in the LP relaxation). -/
theorem z_le_one_of_lpFeasible {ord : PathOrder N} {T : TrafficMatrix V} {sol : MSPNDSolution N}
    (h : IsMSPNDLPFeasible N ord T sol) {s t : V} (hst : 0 < T s t) (hne : s ≠ t)
    (p : SimplePath N.graph s t) :
    sol.z p ≤ 1 := by
  obtain ⟨⟨u, v, e⟩, hmem⟩ := p.exists_mem_arrows_of_ne hne
  exact (z_le_arcPathFlow h hst e hmem).trans
    ((h.edgeBuying s t hst e).trans (h.y_le_one e))

/-- Under integral `(x, y)` and `(4e)`–`(4f)`, an arc is active (`y_a = 1`) iff `x_a > 0`. -/
theorem y_eq_one_iff_x_pos_of_integral {ord : PathOrder N} {T : TrafficMatrix V}
    {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol) (hxy : IsMSPNDXYIntegral N sol)
    ⦃u v : V⦄ (e : N.graph.AdjHom u v) :
    sol.y e = 1 ↔ 0 < sol.x e := by
  have hdown := hlp.connDown e
  have hup := hlp.connUp e
  rcases hxy.y_bin e with hy0 | hy1
  · constructor
    · intro h1; linarith
    · intro hpos; rw [hy0] at hup; linarith
  · constructor
    · intro _; linarith
    · intro _; exact hy1

/-! ### Automatic Binarity of `z` When `x, y` Are Integral (`main.tex:451-452`) -/

/-- **Automatic binarity and shortest-path characterization of `z` (`main.tex:451-452`).**
Given *any* LP-feasible solution `sol` with integral `x` and `y` (corresponding to subnetwork
`χ_a ∈ {0, ..., λ_a}`), for every terminal pair `(s, t) ∈ K` with `s ≠ t`:
1. There exists a unique `≺`-shortest active `s`–`t` path `p*` in `(N, χ)`.
2. `sol.z p* = 1`, and `sol.z p = 0` for every `p ≠ p*`.
In particular, every `z_P` is automatically binary (`0` or `1`) without enforcing `(4i)` or
branching on `z`. -/
theorem z_eq_indicator_of_integral_xy {ord : PathOrder N} {T : TrafficMatrix V}
    {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol) (hxy : IsMSPNDXYIntegral N sol)
    (χ : Assignment N.graph.AdjHom ℕ)
    (hχ : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e = (χ e : ℝ))
    {s t : V} (hst : 0 < T s t) (hne : s ≠ t) :
    ∃ pStar : SimplePath N.graph s t,
      N.IsShortestActivePath ord χ pStar ∧
      sol.z pStar = 1 ∧
      ∀ p : SimplePath N.graph s t, p ≠ pStar → sol.z p = 0 := by
  classical
  -- Step 1: Some path `p₀ ∈ P_{s,t}` has `sol.z p₀ > 0`, and every such path is active in `χ`.
  have hact_of_z_pos : ∀ p : SimplePath N.graph s t, 0 < sol.z p → N.IsActivePath χ p := by
    intro p hp
    rw [CapacitatedNetwork.isActivePath_iff]
    intro a ha
    have hyle : sol.z p ≤ sol.y a.2.2 :=
      (z_le_arcPathFlow hlp hst a.2.2 ha).trans (hlp.edgeBuying s t hst a.2.2)
    have hy1 : sol.y a.2.2 = 1 := by
      rcases hxy.y_bin a.2.2 with h0 | h1
      · linarith
      · exact h1
    have hxpos : 0 < sol.x a.2.2 := (y_eq_one_iff_x_pos_of_integral hlp hxy a.2.2).mp hy1
    rw [hχ a.2.2] at hxpos
    exact_mod_cast hxpos
  have hex_act : ∃ p : SimplePath N.graph s t, N.IsActivePath χ p := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ p ∈ allSimplePaths N.graph s t, sol.z p = 0 := by
      apply Finset.sum_eq_zero; intro p _
      have hz0 := hlp.z_nonneg s t hst p
      rcases eq_or_lt_of_le hz0 with h0 | hpos
      · exact h0.symm
      · exact (hnone p (hact_of_z_pos p hpos)).elim
    have h1 := hlp.conn s t hst
    linarith
  -- Step 2: Take the unique `≺`-shortest active `s`–`t` path `pStar`.
  obtain ⟨pStar, hpStar⟩ := N.exists_isShortestActivePath ord χ hex_act
  refine ⟨pStar, hpStar, ?_⟩
  -- Step 3: Every `p ≠ pStar` has `sol.z p = 0`.
  have hzero_ne : ∀ p : SimplePath N.graph s t, p ≠ pStar → sol.z p = 0 := by
    intro p hpne
    rcases ord.trichotomous p pStar with hlt | heq | hgt
    · -- `p ≺ pStar`: `p` cannot be active, so `sol.z p = 0`.
      have hnotact : ¬ N.IsActivePath χ p := by
        intro hact
        rcases ((CapacitatedNetwork.isShortestActivePath_iff N).mp hpStar).2 p hact with
          rfl | hgt'
        · exact hpne rfl
        · exact ord.asymm hlt hgt'
      have hz0 := hlp.z_nonneg s t hst p
      rcases eq_or_lt_of_le hz0 with h0 | hpos
      · exact h0.symm
      · exact (hnotact (hact_of_z_pos p hpos)).elim
    · exact (hpne heq).elim
    · -- `pStar ≺ p`: every arc of `pStar` has `y = 1`, so `(4d)` for `pStar` gives `z_p = 0`.
      have hall1 : ∀ a ∈ pStar.arrows, sol.y a.2.2 = 1 := by
        intro a ha
        have hpos : 0 < χ a.2.2 :=
          (CapacitatedNetwork.isActivePath_iff N).mp
            ((CapacitatedNetwork.isShortestActivePath_iff N).mp hpStar).1 a ha
        have hxpos : 0 < sol.x a.2.2 := by
          rw [hχ a.2.2]; exact_mod_cast hpos
        exact (y_eq_one_iff_x_pos_of_integral hlp hxy a.2.2).mpr hxpos
      have hshort := hlp.shortest s t hst pStar
      rw [pathYSum_eq_edgeCount_of_all_one hall1, sub_self] at hshort
      have hle := (z_le_longerPathFlow hlp hst hgt).trans hshort
      exact le_antisymm hle (hlp.z_nonneg s t hst p)
  -- Step 4: By `(4a)` and `z_le_one_of_lpFeasible`, `sol.z pStar = 1`.
  have hpStar_one : sol.z pStar = 1 := by
    have hsum : ∑ p ∈ allSimplePaths N.graph s t, sol.z p = sol.z pStar := by
      rw [Finset.sum_eq_single pStar]
      · intro p _ hpne; exact hzero_ne p hpne
      · intro hnot; exact (hnot (mem_allSimplePaths pStar)).elim
    have hge1 : 1 ≤ sol.z pStar := hsum ▸ hlp.conn s t hst
    have hle1 : sol.z pStar ≤ 1 := z_le_one_of_lpFeasible hlp hst hne pStar
    linarith
  exact ⟨hpStar_one, hzero_ne⟩

/-- **No branching on `z`-variables (`main.tex:451-452`, off-diagonal traffic).**
When `T` has no self-demands (`T v v = 0`), every LP-feasible solution with integral `x` and `y`
is already full ILP-feasible (every `z_P` is binary). -/
theorem isMSPNDILPFeasible_of_lpFeasible_integral_xy {ord : PathOrder N} {T : TrafficMatrix V}
    (hnoSelf : ∀ v : V, T v v = 0) {sol : MSPNDSolution N}
    (hlp : IsMSPNDLPFeasible N ord T sol) (hxy : IsMSPNDXYIntegral N sol) :
    IsMSPNDILPFeasible N ord T sol := by
  classical
  choose χ hχ_le hχ_eq using fun u v (e : N.graph.AdjHom u v) ↦ hxy.x_int e
  refine ⟨hlp, ⟨hxy, fun s t hst p ↦ ?_⟩⟩
  have hne : s ≠ t := by
    rintro rfl
    have := hnoSelf s
    omega
  obtain ⟨pStar, _, hp1, hp0⟩ := z_eq_indicator_of_integral_xy hlp hxy (fun u v e ↦ χ u v e)
    (fun u v e ↦ hχ_eq u v e) hst hne
  by_cases hp : p = pStar
  · exact Or.inr (hp ▸ hp1)
  · exact Or.inl (hp0 p hp)

/-- **No branching on `z`-variables (`main.tex:451-452`, general traffic matrix).**
Even without assuming `T v v = 0`, any LP-feasible solution `(x, y, z)` with integral `x` and `y`
can be turned into a full ILP-feasible solution with the exact same `x` and `y` (and hence the same
objective value) by setting `z_P = 1` on trivial self-paths `s = t`. -/
theorem exists_ilpFeasible_of_lpFeasible_integral_xy {ord : PathOrder N} {T : TrafficMatrix V}
    {sol : MSPNDSolution N} (hlp : IsMSPNDLPFeasible N ord T sol) (hxy : IsMSPNDXYIntegral N sol) :
    ∃ sol' : MSPNDSolution N,
      IsMSPNDILPFeasible N ord T sol' ∧ sol'.x = sol.x ∧ sol'.y = sol.y := by
  classical
  choose χ hχ_le hχ_eq using fun u v (e : N.graph.AdjHom u v) ↦ hxy.x_int e
  let sol' : MSPNDSolution N :=
    { x := sol.x
      y := sol.y
      z := fun s t p ↦ if s = t then 1 else sol.z p }
  have harc_eq : ∀ s t {u v : V} (e : N.graph.AdjHom u v),
      arcPathFlow sol' s t e = arcPathFlow sol s t e := by
    intro s t u v e
    rw [arcPathFlow, arcPathFlow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hst : s = t
    · subst hst
      have hnil : p = SimplePath.nil s := p.eq_nil
      have hnil_arrows : p.arrows = [] := List.eq_nil_of_length_eq_zero (by
        rw [SimplePath.length_arrows, hnil, SimplePath.edgeCount_nil])
      have hnotmem : (⟨u, v, e⟩ : Arc N.graph) ∉ p.arrows := by simp [hnil_arrows]
      simp [hnotmem]
    · simp [sol', hst]
  have hlp' : IsMSPNDLPFeasible N ord T sol' :=
    { conn := fun s t hst ↦ by
        by_cases hEq : s = t
        · subst hEq
          have h1 : (1 : ℝ) ≤ ∑ p ∈ allSimplePaths N.graph s s, sol'.z p := by
            have hterm : sol'.z (SimplePath.nil s) = 1 := by simp [sol']
            rw [← hterm]
            exact Finset.single_le_sum
              (f := fun p : SimplePath N.graph s s ↦ sol'.z p)
              (fun p _ ↦ by simp [sol']) (mem_allSimplePaths (SimplePath.nil s))
          exact h1
        · have heq : ∑ p ∈ allSimplePaths N.graph s t, sol'.z p =
              ∑ p ∈ allSimplePaths N.graph s t, sol.z p :=
            Finset.sum_congr rfl fun p _ ↦ by simp [sol', hEq]
          rw [heq]
          exact hlp.conn s t hst
      edgeBuying := fun s t hst u v e ↦ by
        rw [harc_eq]
        exact hlp.edgeBuying s t hst e
      cap := fun u v e ↦ by
        have hsum : (∑ s : V, ∑ t : V,
            if 0 < T s t then (T s t : ℝ) * arcPathFlow sol' s t e else 0) =
            ∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0 :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [harc_eq]
        rw [hsum]
        exact hlp.cap e
      shortest := fun s t hst p ↦ by
        by_cases hEq : s = t
        · subst hEq
          have hnil : p = SimplePath.nil s := p.eq_nil
          have h0 : longerPathFlow ord sol' p = 0 := by
            rw [longerPathFlow]
            apply Finset.sum_eq_zero; intro q _
            have hqnil : q = p := q.eq_nil.trans hnil.symm
            subst hqnil
            simp [ord.irrefl]
          have hec0 : p.edgeCount = 0 := by rw [hnil, SimplePath.edgeCount_nil]
          have hnil_arrows : p.arrows = [] := List.eq_nil_of_length_eq_zero (by
            rw [SimplePath.length_arrows, hec0])
          have hys0 : pathYSum sol' p = 0 := by rw [pathYSum_eq, hnil_arrows]; simp
          rw [h0, hec0, hys0]; norm_num
        · have heq : longerPathFlow ord sol' p = longerPathFlow ord sol p := by
            rw [longerPathFlow, longerPathFlow]
            refine Finset.sum_congr rfl fun q _ ↦ by simp [sol', hEq]
          rw [heq]
          exact hlp.shortest s t hst p
      connDown := hlp.connDown
      connUp := hlp.connUp
      x_nonneg := hlp.x_nonneg
      x_le_mult := hlp.x_le_mult
      y_nonneg := hlp.y_nonneg
      y_le_one := hlp.y_le_one
      z_nonneg := fun s t hst p ↦ by
        by_cases hEq : s = t
        · simp [sol', hEq]
        · simpa [sol', hEq] using hlp.z_nonneg s t hst p }
  refine ⟨sol', ⟨hlp', ⟨⟨hxy.x_int, hxy.y_bin⟩, fun s t hst p ↦ ?_⟩⟩, rfl, rfl⟩
  by_cases hEq : s = t
  · simp [sol', hEq]
  · obtain ⟨pStar, _, hp1, hp0⟩ := z_eq_indicator_of_integral_xy hlp hxy (fun u v e ↦ χ u v e)
      (fun u v e ↦ hχ_eq u v e) hst hEq
    simp only [sol', hEq, ↓reduceIte]
    by_cases hp : p = pStar
    · exact Or.inr (hp ▸ hp1)
    · exact Or.inl (hp0 p hp)

/-! ### Exactness of the MSPND ILP (`main.tex:415-426`) -/

/-- **Exactness of the MSPND ILP (`main.tex:415-426`).**
For any connection vector `χ : A → ℕ` and off-diagonal traffic matrix `T` (`∀ v, T v v = 0`),
`χ` is SPND-feasible (`χ ≤ λ` and `T` is SPR-routable in `(N, χ)`) if and only if there exists
an MSPND ILP-feasible solution `sol` with `sol.x = χ`. -/
theorem isSPNDFeasible_iff_exists_ilpFeasible [DecidableEq V] {ord : PathOrder N}
    {χ : Assignment N.graph.AdjHom ℕ} {T : TrafficMatrix V} (hnoSelf : ∀ v : V, T v v = 0) :
    N.IsSPNDFeasible ord χ T ↔
      ∃ sol : MSPNDSolution N,
        IsMSPNDILPFeasible N ord T sol ∧
        ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e = (χ e : ℝ) := by
  classical
  constructor
  · intro hfeas
    rw [CapacitatedNetwork.isSPNDFeasible_iff, CapacitatedNetwork.isSPRRoutable_iff] at hfeas
    obtain ⟨hsub, route, hshort, hcap⟩ := hfeas
    let sol : MSPNDSolution N :=
      { x := fun _ _ e ↦ (χ e : ℝ)
        y := fun _ _ e ↦ if 0 < χ e then 1 else 0
        z := fun s t p ↦ if h : 0 < T s t then if p = route s t h then 1 else 0 else 0 }
    have harc_eq : ∀ s t (hst : 0 < T s t) {u v : V} (e : N.graph.AdjHom u v),
        arcPathFlow sol s t e =
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t hst).arrows then 1 else 0 := by
      intro s t hst u v e
      rw [arcPathFlow, Finset.sum_eq_single (route s t hst)]
      · simp [sol, hst]
      · intro p _ hpne
        simp [sol, hst, hpne]
      · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
    have hlp : IsMSPNDLPFeasible N ord T sol :=
      { conn := fun s t hst ↦ by
          have hsum : ∑ p ∈ allSimplePaths N.graph s t, sol.z p = 1 := by
            rw [Finset.sum_eq_single (route s t hst)]
            · simp [sol, hst]
            · intro p _ hpne; simp [sol, hst, hpne]
            · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
          linarith
        edgeBuying := fun s t hst u v e ↦ by
          rw [harc_eq s t hst e]
          by_cases hmem : (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t hst).arrows
          · have hpos : 0 < χ e :=
              (CapacitatedNetwork.isActivePath_iff N).mp
                ((CapacitatedNetwork.isShortestActivePath_iff N).mp (hshort s t hst)).1
                ⟨u, v, e⟩ hmem
            simp [sol, hmem, hpos]
          · simp only [hmem, ↓reduceIte, sol]
            split_ifs <;> norm_num
        cap := fun u v e ↦ by
          have hsum : (∑ s : V, ∑ t : V,
              if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0) =
              ((∑ s : V, ∑ t : V,
                if h : 0 < T s t then
                  if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
                else 0 : ℕ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hst : 0 < T s t
            · simp only [hst, ↓reduceIte, ↓reduceDIte, harc_eq s t hst e]
              split_ifs <;> simp
            · simp [hst]
          rw [hsum]
          have hnat := hcap e
          have hcast : ((∑ s : V, ∑ t : V,
              if h : 0 < T s t then
                if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
              else 0 : ℕ) : ℝ) ≤ ((N.ccap e * χ e : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [sol, Nat.cast_mul] using hcast
        shortest := fun s t hst p ↦ by
          have hlonger : longerPathFlow ord sol p = if ord.lt p (route s t hst) then 1 else 0 := by
            rw [longerPathFlow, Finset.sum_eq_single (route s t hst)]
            · simp only [sol, hst, ↓reduceDIte, ↓reduceIte]
            · intro q _ hqne; simp [sol, hst, hqne]
            · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
          rw [hlonger]
          by_cases hlt : ord.lt p (route s t hst)
          · -- Since `p ≺ route s t hst`, `p` is inactive, so some arc of `p` has `y = 0`.
            have hnotact : ¬ N.IsActivePath χ p := by
              intro hact
              rcases ((CapacitatedNetwork.isShortestActivePath_iff N).mp (hshort s t hst)).2
                p hact with hEq | hgt
              · exact ord.irrefl _ (hEq ▸ hlt)
              · exact ord.asymm hlt hgt
            rw [CapacitatedNetwork.isActivePath_iff] at hnotact
            push Not at hnotact
            obtain ⟨a₀, ha₀, hχ0⟩ := hnotact
            have hy0 : sol.y a₀.2.2 = 0 := by
              simp [sol, show ¬ (0 < χ a₀.2.2) by omega]
            -- Since `y ≤ 1` everywhere and `y a₀ = 0`, `pathYSum sol p ≤ p.edgeCount - 1`.
            have hys_le : pathYSum sol p + 1 ≤ (p.edgeCount : ℝ) := by
              rw [pathYSum_eq, ← p.length_arrows]
              have haux : ∀ (l : List (Arc N.graph)),
                  (∃ a ∈ l, sol.y a.2.2 = 0) →
                  (l.map fun a ↦ sol.y a.2.2).sum + 1 ≤ (l.length : ℝ) := by
                intro l
                induction l with
                | nil => rintro ⟨_, h, _⟩; simp at h
                | cons a l ih =>
                  rintro ⟨b, hb, hb0⟩
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                    Nat.cast_one]
                  have hle_all : ∀ (m : List (Arc N.graph)),
                      (m.map fun c ↦ sol.y c.2.2).sum ≤ (m.length : ℝ) := by
                    intro m
                    induction m with
                    | nil => simp
                    | cons c m ihm =>
                      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                        Nat.cast_one]
                      have hc1 : sol.y c.2.2 ≤ 1 := by simp only [sol]; split_ifs <;> norm_num
                      linarith
                  rw [List.mem_cons] at hb
                  rcases hb with rfl | hbl
                  · have := hle_all l; linarith
                  · have := ih ⟨b, hbl, hb0⟩
                    have ha1 : sol.y a.2.2 ≤ 1 := by simp only [sol]; split_ifs <;> norm_num
                    linarith
              exact haux p.arrows ⟨a₀, ha₀, hy0⟩
            simp only [hlt, ↓reduceIte]
            linarith
          · -- `¬ (p ≺ route s t hst)`: RHS is `≥ 0` since `y ≤ 1` on every arc.
            have hys_le : pathYSum sol p ≤ (p.edgeCount : ℝ) := by
              rw [pathYSum_eq, ← p.length_arrows]
              induction p.arrows with
              | nil => simp
              | cons a l ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                  Nat.cast_one]
                have ha1 : sol.y a.2.2 ≤ 1 := by simp only [sol]; split_ifs <;> norm_num
                linarith
            simp only [hlt, ↓reduceIte]
            linarith
        connDown := fun u v e ↦ by
          simp only [sol]
          split_ifs with hpos
          · exact_mod_cast hpos
          · exact Nat.cast_nonneg _
        connUp := fun u v e ↦ by
          simp only [sol]
          split_ifs with hpos
          · rw [mul_one]
            exact_mod_cast (CapacitatedNetwork.isSubnetwork_iff N).mp hsub e
          · have h0 : χ e = 0 := by omega
            simp [h0]
        x_nonneg := fun _ _ _ ↦ Nat.cast_nonneg _
        x_le_mult := fun _ _ e ↦ by
          simp only [sol]
          exact_mod_cast (CapacitatedNetwork.isSubnetwork_iff N).mp hsub e
        y_nonneg := fun _ _ _ ↦ by simp only [sol]; split_ifs <;> norm_num
        y_le_one := fun _ _ _ ↦ by simp only [sol]; split_ifs <;> norm_num
        z_nonneg := fun s t hst p ↦ by simp only [sol, hst, ↓reduceDIte]; split_ifs <;> norm_num }
    refine ⟨sol, ⟨hlp, ⟨⟨fun _ _ e ↦ ⟨χ e, (CapacitatedNetwork.isSubnetwork_iff N).mp hsub e, rfl⟩,
      fun _ _ e ↦ by simp only [sol]; split_ifs <;> simp⟩,
      fun s t hst p ↦ by simp only [sol, hst, ↓reduceDIte]; split_ifs <;> simp⟩⟩,
      fun _ _ _ ↦ rfl⟩
  · rintro ⟨sol, ⟨hlp, hint⟩, hx_eq⟩
    rw [CapacitatedNetwork.isSPNDFeasible_iff, CapacitatedNetwork.isSubnetwork_iff,
      CapacitatedNetwork.isSPRRoutable_iff]
    refine ⟨fun u v e ↦ ?_, ?_⟩
    · have hle : (χ e : ℝ) ≤ (N.mult e : ℝ) := hx_eq e ▸ hlp.x_le_mult e
      exact_mod_cast hle
    · have hne_of_T : ∀ {s t : V}, 0 < T s t → s ≠ t := by
        intro s t hst hEq
        subst hEq
        have := hnoSelf s
        omega
      choose route hroute_short hroute_z using fun s t (hst : 0 < T s t) ↦
        z_eq_indicator_of_integral_xy hlp hint.toIsMSPNDXYIntegral χ hx_eq hst (hne_of_T hst)
      refine ⟨route, hroute_short, fun u v e ↦ ?_⟩
      have harc_eq : ∀ s t (hst : 0 < T s t),
          arcPathFlow sol s t e =
            if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t hst).arrows then 1 else 0 := by
        intro s t hst
        rw [arcPathFlow, Finset.sum_eq_single (route s t hst)]
        · rw [(hroute_z s t hst).1]
          simp
        · intro p _ hpne
          rw [(hroute_z s t hst).2 p hpne]
          simp
        · intro hnot; exact (hnot (mem_allSimplePaths _)).elim
      have hcap_real := hlp.cap e
      have hsum : (∑ s : V, ∑ t : V,
          if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0) =
          ((∑ s : V, ∑ t : V,
            if h : 0 < T s t then
              if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
            else 0 : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hst : 0 < T s t
        · simp only [hst, ↓reduceIte, ↓reduceDIte, harc_eq s t hst]
          split_ifs <;> simp
        · simp [hst]
      rw [hsum, hx_eq e] at hcap_real
      exact_mod_cast hcap_real

/-- Standing assumption 1 (`main.tex:389`): if `T` is SPR-routable in the full network `N.mult`
(with `∀ v, T v v = 0`), then the MSPND ILP is feasible with objective
`N.totalConnections N.mult`. -/
theorem exists_ilpFeasible_of_isSPRRoutable_full [DecidableEq V]
    [∀ u v, Fintype (N.graph.AdjHom u v)] {ord : PathOrder N} {T : TrafficMatrix V}
    (hnoSelf : ∀ v : V, T v v = 0) (hfull : N.IsSPRRoutable ord N.mult T) :
    ∃ sol : MSPNDSolution N,
      IsMSPNDILPFeasible N ord T sol ∧
      mspndObj N sol = (N.totalConnections N.mult : ℝ) := by
  have hspnd : N.IsSPNDFeasible ord N.mult T :=
    (CapacitatedNetwork.isSPNDFeasible_iff N).mpr ⟨N.isSubnetwork_mult, hfull⟩
  obtain ⟨sol, hfeas, hx⟩ := (isSPNDFeasible_iff_exists_ilpFeasible hnoSelf).mp hspnd
  refine ⟨sol, hfeas, ?_⟩
  have hx' : sol.x = fun _ _ e ↦ (N.mult e : ℝ) := by funext u v e; exact hx e
  rw [mspndObj, hx', N.totalConnectionsReal_cast]

end Helpers

end Papers.arxiv_2605_06319
