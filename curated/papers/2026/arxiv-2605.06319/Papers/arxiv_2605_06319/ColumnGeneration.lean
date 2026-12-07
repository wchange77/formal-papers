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
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Column Generation, Dual Program, and Pricing (`arXiv:2605.06319`)

Formalization of the column-generation framework, dual constraints `(5)`, dual arc-cost
relaxation, early-abort criterion, label-setting pruning, and lexicographic heap-key monotonicity
from Section 3.1 of Chimani and Ilsen, *Designing Capacitated Subnetworks for Shortest Path
Routing* (`arXiv:2605.06319`, `main.tex:454-545`).

We also formalize the sharp optimality criterion `rmp_optimal_for_full_lp_of_pricing_and_shortest`
for the pricing termination claim (`main.tex:459-462`), showing that zero violated dual constraints
`(5)` plus separation of omitted shortest-path constraints `(4d)` guarantees full-LP feasibility
and global optimality (see `Papers.arxiv_2605_06319.PricingCounterexample` for the Case-1
counterexample showing that pricing termination alone without `(4d)` separation is insufficient).

## Main definitions

* `Papers.arxiv_2605_06319.MSPNDDual`, `Papers.arxiv_2605_06319.dualPathLHS`,
  `Papers.arxiv_2605_06319.IsMSPNDDualFeasible`, `Papers.arxiv_2605_06319.mspndDualObj`:
  dual program to the MSPND LP relaxation and exact path dual constraint `(5)` (`main.tex:470-478`).
* `Papers.arxiv_2605_06319.IsRMPPrimalFeasible`, `Papers.arxiv_2605_06319.IsRMPDualFeasible`:
  primal and dual restricted master problem on active path subsets `P'_{s,t} ⊆ P_{s,t}`.
* `Papers.arxiv_2605_06319.dualArcCost`, `Papers.arxiv_2605_06319.dualPathCost`: dual arc-cost
  relaxation without `δ`-terms (`main.tex:494-497`).
* `Papers.arxiv_2605_06319.shortestDist`, `Papers.arxiv_2605_06319.labelKey`: shortest-path
  distance lower bound and lexicographic label-setting heap key (`main.tex:510-524`).

## Main results

* `Papers.arxiv_2605_06319.mspnd_weak_duality` and `Papers.arxiv_2605_06319.rmp_weak_duality`:
  LP weak duality for the full MSPND LP and the RMP.
* `Papers.arxiv_2605_06319.rmp_optimal_for_full_lp_of_pricing_and_shortest`: sharp optimality
  criterion requiring both dual `(5)` feasibility on all paths and `(4d)` separation on omitted
  paths.
* `Papers.arxiv_2605_06319.dualPathCost_lt_of_violates_dual5`,
  `Papers.arxiv_2605_06319.pricing_abort_sound`,
  `Papers.arxiv_2605_06319.label_pruning_sound`, and
  `Papers.arxiv_2605_06319.labelKey_strict_mono_extend`: soundness of the dual-cost superset,
  early-abort check, `distCost` pruning, and strict heap-key monotonicity (`main.tex:494-538`).
-/

public section

namespace Papers.arxiv_2605_06319

open Finset TauCeti

/-! ### Auxiliary Summation Lemma Along Simple Paths -/

/-- Summing an arc weight over a simple path's `arrows` equals summing its indicator over all
arcs of the network (since simple paths visit every arc at most once). -/
theorem sum_map_arrows_eq_arrowSum {V : Type*} [Fintype V] {N : CapacitatedNetwork V}
    [∀ u v, Fintype (N.graph.AdjHom u v)] (f : Assignment N.graph.AdjHom ℝ)
    {s t : V} (p : SimplePath N.graph s t)
    [∀ u v (e : N.graph.AdjHom u v), Decidable ((⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows)] :
    (p.arrows.map fun a ↦ f a.2.2).sum =
      arrowSum (Q := N.graph.AdjHom)
        (fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then f e else 0)
        Finset.univ Finset.univ := by
  classical
  have hnodup : p.arrows.Nodup := p.nodup_arrows
  have hlist : (p.arrows.map fun a ↦ f a.2.2).sum =
      ∑ a ∈ p.arrows.toFinset, f a.2.2 := by
    rw [List.sum_toFinset _ hnodup]
  have hsig : ∑ a : Arc N.graph, (if a ∈ p.arrows then f a.2.2 else 0) =
      arrowSum (Q := N.graph.AdjHom)
        (fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then f e else 0)
        Finset.univ Finset.univ := by
    rw [arrowSum_def]
    simp only [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases a with ⟨u, v, e⟩
    split_ifs <;> rfl
  rw [hlist, ← hsig, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp

/-! ### Dual Program of the MSPND LP Relaxation (`main.tex:461-478`) -/

/-- Dual variables `(α, β, γ, δ, μ, ν, u, v)` for the MSPND LP relaxation `(4a)`–`(4f)`,
`(4g')`–`(4i')` (`main.tex:463-478`). -/
@[ext]
structure MSPNDDual {V : Type*} (N : CapacitatedNetwork V) where
  /-- Dual variables `α_{s,t} ≥ 0` for connectivity `(4a)`. -/
  α : V → V → ℝ
  /-- Dual variables `β_{s,t,a} ≥ 0` for edge-buying `(4b)`. -/
  β : V → V → Assignment N.graph.AdjHom ℝ
  /-- Dual variables `γ_a ≥ 0` for arc capacity `(4c)`. -/
  γ : Assignment N.graph.AdjHom ℝ
  /-- Dual variables `δ_{s,t,P} ≥ 0` for shortest-path enforcement `(4d)`. -/
  δ : ∀ ⦃s t : V⦄, SimplePath N.graph s t → ℝ
  /-- Dual variables `μ_a ≥ 0` for `y_a ≤ x_a` `(4e)`. -/
  μ : Assignment N.graph.AdjHom ℝ
  /-- Dual variables `ν_a ≥ 0` for `x_a ≤ λ_a y_a` `(4f)`. -/
  ν : Assignment N.graph.AdjHom ℝ
  /-- Dual variables `u_a ≥ 0` for upper bound `x_a ≤ λ_a` `(4g')`. -/
  u : Assignment N.graph.AdjHom ℝ
  /-- Dual variables `v_a ≥ 0` for upper bound `y_a ≤ 1` `(4h')`. -/
  v : Assignment N.graph.AdjHom ℝ

/-- Left-hand side of the dual path constraint `(5)` (`main.tex:470-478`):
`α_{s,t} - ∑_{a ∈ P} β_{s,t,a} - T(s, t) · ∑_{a ∈ P} γ_a - ∑_{P' ≺ P} δ_{s,t,P'}`. -/
noncomputable def dualPathLHS {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (d : MSPNDDual N) (s t : V)
    (p : SimplePath N.graph s t) : ℝ := by
  classical
  exact d.α s t
    - (p.arrows.map fun a ↦ d.β s t a.2.2).sum
    - (T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum
    - ∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0

/-- Expansion of `dualPathLHS` over any decidable path-order predicate. -/
theorem dualPathLHS_eq {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (d : MSPNDDual N) (s t : V)
    (p : SimplePath N.graph s t)
    [∀ q : SimplePath N.graph s t, Decidable (ord.lt q p)] :
    dualPathLHS N ord T d s t p =
      d.α s t
        - (p.arrows.map fun a ↦ d.β s t a.2.2).sum
        - (T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum
        - ∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0 := by
  rw [dualPathLHS]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl

/-- Sum of `d.δ p` over all `s`–`t` paths containing arc `a = ⟨u, v, e⟩`. -/
noncomputable def arcDeltaSum {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (d : MSPNDDual N) (s t : V) {u v : V} (e : N.graph.AdjHom u v) : ℝ := by
  classical
  exact ∑ p ∈ allSimplePaths N.graph s t,
    if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then d.δ p else 0

/-- Expansion of `arcDeltaSum` over any decidable arc-membership predicate. -/
theorem arcDeltaSum_eq_sum {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (d : MSPNDDual N) (s t : V) {u v : V} (e : N.graph.AdjHom u v)
    [∀ p : SimplePath N.graph s t, Decidable ((⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows)] :
    arcDeltaSum d s t e =
      ∑ p ∈ allSimplePaths N.graph s t,
        if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then d.δ p else 0 := by
  rw [arcDeltaSum]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl

/-- Dual objective function for the MSPND LP relaxation:
`∑_{(s,t) ∈ K} α_{s,t} - ∑_{(s,t) ∈ K} ∑_{P ∈ P_{s,t}} |P| · δ_{s,t,P}
  - ∑_{a ∈ A} λ_a · u_a - ∑_{a ∈ A} v_a`. -/
noncomputable def mspndDualObj {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    [∀ u v, Fintype (N.graph.AdjHom u v)] (T : TrafficMatrix V) (d : MSPNDDual N) : ℝ :=
  (∑ s : V, ∑ t : V, if 0 < T s t then d.α s t else 0)
    - (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, (p.edgeCount : ℝ) * d.δ p else 0)
    - arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.mult e : ℝ) * d.u e) Finset.univ Finset.univ
    - arrowSum d.v Finset.univ Finset.univ

/-- Expansion of `mspndDualObj`. -/
theorem mspndDualObj_eq {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    [∀ u v, Fintype (N.graph.AdjHom u v)] (T : TrafficMatrix V) (d : MSPNDDual N) :
    mspndDualObj N T d =
      (∑ s : V, ∑ t : V, if 0 < T s t then d.α s t else 0)
        - (∑ s : V, ∑ t : V, if 0 < T s t then
            ∑ p ∈ allSimplePaths N.graph s t, (p.edgeCount : ℝ) * d.δ p else 0)
        - arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.mult e : ℝ) * d.u e)
            Finset.univ Finset.univ
        - arrowSum d.v Finset.univ Finset.univ := by
  rfl

/-- Feasibility of a dual solution `d` to the full MSPND LP relaxation (`main.tex:461-478`). -/
structure IsMSPNDDualFeasible {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V) (d : MSPNDDual N) : Prop where
  /-- Nonnegativity of `α_{s,t}` for `(s, t) ∈ K`. -/
  α_nonneg : ∀ s t : V, 0 < T s t → 0 ≤ d.α s t
  /-- Nonnegativity of `β_{s,t,a}` for `(s, t) ∈ K, a ∈ A`. -/
  β_nonneg : ∀ s t : V, 0 < T s t → ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.β s t e
  /-- Nonnegativity of `γ_a`. -/
  γ_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.γ e
  /-- Nonnegativity of `δ_{s,t,P}` for `(s, t) ∈ K, P ∈ P_{s,t}`. -/
  δ_nonneg : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t, 0 ≤ d.δ p
  /-- Nonnegativity of `μ_a`. -/
  μ_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.μ e
  /-- Nonnegativity of `ν_a`. -/
  ν_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.ν e
  /-- Nonnegativity of `u_a`. -/
  u_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.u e
  /-- Nonnegativity of `v_a`. -/
  v_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.v e
  /-- Dual constraint for `x_a`: `ccap(a) · γ_a + μ_a - ν_a - u_a ≤ 1`. -/
  dual_x : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (N.ccap e : ℝ) * d.γ e + d.μ e - d.ν e - d.u e ≤ 1
  /-- Dual constraint for `y_a`:
  `∑_{(s,t) ∈ K} (β_{s,t,a} - ∑_{P : a ∈ P} δ_{s,t,P}) - μ_a + λ_a ν_a - v_a ≤ 0`. -/
  dual_y : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e - arcDeltaSum d s t e else 0)
      - d.μ e + (N.mult e : ℝ) * d.ν e - d.v e ≤ 0
  /-- Dual constraint `(5)` for `z_P` (`main.tex:470-478`). -/
  dual_z : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    dualPathLHS N ord T d s t p ≤ 0

/-! ### Restricted Master Problem (RMP) (`main.tex:457-462`) -/

/-- Primal feasibility of `(x, y, z)` in the Restricted Master Problem (RMP) defined on path
subsets `P' s t ⊆ P_{s,t}` (`main.tex:458-459`). Variables `z_P` outside `P' s t` are fixed to `0`
and shortest-path constraints `(4d)` are present only for `P ∈ P' s t`. -/
structure IsRMPPrimalFeasible {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V)
    (P' : ∀ s t : V, Finset (SimplePath N.graph s t)) (sol : MSPNDSolution N) : Prop where
  /-- Paths outside `P' s t` are absent from the RMP (`z_P = 0`). -/
  z_zero_outside : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    p ∉ P' s t → sol.z p = 0
  /-- `(4a)` on `P'`. -/
  conn : ∀ s t : V, 0 < T s t → 1 ≤ ∑ p ∈ allSimplePaths N.graph s t, sol.z p
  /-- `(4b)` on `P'`. -/
  edgeBuying : ∀ s t : V, 0 < T s t → ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    arcPathFlow sol s t e ≤ sol.y e
  /-- `(4c)` on `P'`. -/
  cap : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0) ≤
      (N.ccap e : ℝ) * sol.x e
  /-- `(4d)` restricted to active paths `p ∈ P' s t` (`main.tex:459`). -/
  shortest_active : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    p ∈ P' s t → longerPathFlow ord sol p ≤ (p.edgeCount : ℝ) - pathYSum sol p
  /-- `(4e)` `y_a ≤ x_a`. -/
  connDown : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.y e ≤ sol.x e
  /-- `(4f)` `x_a ≤ λ_a y_a`. -/
  connUp : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e ≤ (N.mult e : ℝ) * sol.y e
  /-- `(4g')` `0 ≤ x_a`. -/
  x_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ sol.x e
  /-- `(4g')` `x_a ≤ λ_a`. -/
  x_le_mult : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.x e ≤ (N.mult e : ℝ)
  /-- `(4h')` `0 ≤ y_a`. -/
  y_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ sol.y e
  /-- `(4h')` `y_a ≤ 1`. -/
  y_le_one : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), sol.y e ≤ 1
  /-- `(4i')` `0 ≤ z_P`. -/
  z_nonneg : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t, 0 ≤ sol.z p

/-- Dual feasibility for the Restricted Master Problem on `P'`: dual variables `δ_{s,t,P}` for
omitted `(4d)` constraints (`P ∉ P' s t`) are `0`, and dual path constraints `(5)` are required
only for `P ∈ P' s t`. -/
structure IsRMPDualFeasible {V : Type*} [Fintype V] (N : CapacitatedNetwork V)
    (ord : PathOrder N) (T : TrafficMatrix V)
    (P' : ∀ s t : V, Finset (SimplePath N.graph s t)) (d : MSPNDDual N) : Prop where
  /-- Omitted `(4d)` constraints carry zero dual multiplier (`δ_{s,t,P} = 0` for `P ∉ P' s t`). -/
  δ_zero_outside : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    p ∉ P' s t → d.δ p = 0
  /-- Nonnegativity of `α`. -/
  α_nonneg : ∀ s t : V, 0 < T s t → 0 ≤ d.α s t
  /-- Nonnegativity of `β`. -/
  β_nonneg : ∀ s t : V, 0 < T s t → ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.β s t e
  /-- Nonnegativity of `γ`. -/
  γ_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.γ e
  /-- Nonnegativity of `δ`. -/
  δ_nonneg : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t, 0 ≤ d.δ p
  /-- Nonnegativity of `μ`. -/
  μ_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.μ e
  /-- Nonnegativity of `ν`. -/
  ν_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.ν e
  /-- Nonnegativity of `u`. -/
  u_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.u e
  /-- Nonnegativity of `v`. -/
  v_nonneg : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v), 0 ≤ d.v e
  /-- Dual constraint for `x_a`. -/
  dual_x : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (N.ccap e : ℝ) * d.γ e + d.μ e - d.ν e - d.u e ≤ 1
  /-- Dual constraint for `y_a`. -/
  dual_y : ∀ ⦃u v : V⦄ (e : N.graph.AdjHom u v),
    (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e - arcDeltaSum d s t e else 0)
      - d.μ e + (N.mult e : ℝ) * d.ν e - d.v e ≤ 0
  /-- Dual constraint `(5)` for active paths `P ∈ P' s t`. -/
  dual_z_active : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
    p ∈ P' s t → dualPathLHS N ord T d s t p ≤ 0

/-! ### Weak Duality and Sharp Pricing-Plus-Separation Optimality Criterion -/

/-- **Weak duality for the Restricted Master Problem (RMP).**
For any RMP primal-feasible `sol` and RMP dual-feasible `d` on the same active path family `P'`,
`mspndDualObj N T d ≤ mspndObj N sol`. -/
theorem rmp_weak_duality {V : Type*} [Fintype V] {N : CapacitatedNetwork V}
    [∀ u v, Fintype (N.graph.AdjHom u v)] {ord : PathOrder N} {T : TrafficMatrix V}
    {P' : ∀ s t : V, Finset (SimplePath N.graph s t)}
    {sol : MSPNDSolution N} {d : MSPNDDual N}
    (hp : IsRMPPrimalFeasible N ord T P' sol) (hd : IsRMPDualFeasible N ord T P' d) :
    mspndDualObj N T d ≤ mspndObj N sol := by
  classical
  -- Step 1: Nonnegative linear combination of all RMP primal constraints.
  have hA : 0 ≤ ∑ s : V, ∑ t : V, if 0 < T s t then
      d.α s t * ((∑ p ∈ allSimplePaths N.graph s t, sol.z p) - 1) else 0 := by
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs with hst
    · exact mul_nonneg (hd.α_nonneg s t hst) (sub_nonneg.mpr (hp.conn s t hst))
    · exact le_rfl
  have hB : 0 ≤ arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ ∑ s : V, ∑ t : V, if 0 < T s t then
      d.β s t e * (sol.y e - arcPathFlow sol s t e) else 0) Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs with hst
    · exact mul_nonneg (hd.β_nonneg s t hst e) (sub_nonneg.mpr (hp.edgeBuying s t hst e))
    · exact le_rfl
  have hC : 0 ≤ arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.γ e * ((N.ccap e : ℝ) * sol.x e -
      ∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0))
      Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hd.γ_nonneg e) (sub_nonneg.mpr (hp.cap e))
  have hD : 0 ≤ ∑ s : V, ∑ t : V, if 0 < T s t then
      ∑ p ∈ allSimplePaths N.graph s t,
        d.δ p * ((p.edgeCount : ℝ) - pathYSum sol p - longerPathFlow ord sol p) else 0 := by
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs with hst
    · refine Finset.sum_nonneg fun p _ ↦ ?_
      by_cases hmem : p ∈ P' s t
      · exact mul_nonneg (hd.δ_nonneg s t hst p)
          (sub_nonneg.mpr (hp.shortest_active s t hst p hmem))
      · rw [hd.δ_zero_outside s t hst p hmem, zero_mul]
    · exact le_rfl
  have hE : 0 ≤ arrowSum (Q := N.graph.AdjHom)
      (fun _ _ e ↦ d.μ e * (sol.x e - sol.y e)) Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hd.μ_nonneg e) (sub_nonneg.mpr (hp.connDown e))
  have hF : 0 ≤ arrowSum (Q := N.graph.AdjHom)
      (fun _ _ e ↦ d.ν e * ((N.mult e : ℝ) * sol.y e - sol.x e)) Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hd.ν_nonneg e) (sub_nonneg.mpr (hp.connUp e))
  have hU : 0 ≤ arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.u e * ((N.mult e : ℝ) - sol.x e))
      Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hd.u_nonneg e) (sub_nonneg.mpr (hp.x_le_mult e))
  have hV : 0 ≤ arrowSum (Q := N.graph.AdjHom)
      (fun _ _ e ↦ d.v e * (1 - sol.y e)) Finset.univ Finset.univ := by
    rw [arrowSum_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ ?_
    exact mul_nonneg (hd.v_nonneg e) (sub_nonneg.mpr (hp.y_le_one e))
  -- Step 2: Upper bounds from dual feasibility.
  have hx_bound : arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
      ((N.ccap e : ℝ) * d.γ e + d.μ e - d.ν e - d.u e) * sol.x e) Finset.univ Finset.univ ≤
      mspndObj N sol := by
    rw [mspndObj_eq_arrowSum, arrowSum_def, arrowSum_def]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    nlinarith [hd.dual_x e, hp.x_nonneg e]
  have hy_bound : arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
      ((∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e - arcDeltaSum d s t e else 0)
        - d.μ e + (N.mult e : ℝ) * d.ν e - d.v e) * sol.y e) Finset.univ Finset.univ ≤ 0 := by
    rw [arrowSum_def]
    refine Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun v _ ↦ Finset.sum_nonpos fun e _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (hd.dual_y e) (hp.y_nonneg e)
  have hz_bound : (∑ s : V, ∑ t : V, if 0 < T s t then
      ∑ p ∈ allSimplePaths N.graph s t, dualPathLHS N ord T d s t p * sol.z p else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦ ?_
    split_ifs with hst
    · refine Finset.sum_nonpos fun p _ ↦ ?_
      by_cases hmem : p ∈ P' s t
      · exact mul_nonpos_of_nonpos_of_nonneg (hd.dual_z_active s t hst p hmem)
          (hp.z_nonneg s t hst p)
      · rw [hp.z_zero_outside s t hst p hmem, mul_zero]
    · exact le_rfl
  -- Step 3: Key sum-swapping identities matching primal and dual bilinear terms.
  have hswap_β : ∀ s t : V,
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.β s t e * arcPathFlow sol s t e)
        Finset.univ Finset.univ =
      ∑ p ∈ allSimplePaths N.graph s t, (p.arrows.map fun a ↦ d.β s t a.2.2).sum * sol.z p := by
    intro s t
    have h1 : ∀ p : SimplePath N.graph s t,
        (p.arrows.map fun a ↦ d.β s t a.2.2).sum * sol.z p =
          arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then
            d.β s t e * sol.z p else 0) Finset.univ Finset.univ := by
      intro p
      rw [sum_map_arrows_eq_arrowSum (d.β s t) p, arrowSum_def, arrowSum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    simp_rw [h1, arrowSum_def]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [arcPathFlow_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hswap_γ : ∀ s t : V,
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.γ e * ((T s t : ℝ) * arcPathFlow sol s t e))
        Finset.univ Finset.univ =
      ∑ p ∈ allSimplePaths N.graph s t,
        ((T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum) * sol.z p := by
    intro s t
    have h1 : ∀ p : SimplePath N.graph s t,
        ((T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum) * sol.z p =
          arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then
            d.γ e * ((T s t : ℝ) * sol.z p) else 0) Finset.univ Finset.univ := by
      intro p
      rw [sum_map_arrows_eq_arrowSum d.γ p, arrowSum_def, arrowSum_def, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    simp_rw [h1, arrowSum_def]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [arcPathFlow_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hswap_δy : ∀ s t : V,
      ∑ p ∈ allSimplePaths N.graph s t, d.δ p * pathYSum sol p =
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ arcDeltaSum d s t e * sol.y e)
        Finset.univ Finset.univ := by
    intro s t
    have h1 : ∀ p : SimplePath N.graph s t,
        d.δ p * pathYSum sol p =
          arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ if (⟨u, v, e⟩ : Arc N.graph) ∈ p.arrows then
            d.δ p * sol.y e else 0) Finset.univ Finset.univ := by
      intro p
      rw [pathYSum_eq, sum_map_arrows_eq_arrowSum sol.y p, arrowSum_def, arrowSum_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    simp_rw [h1, arrowSum_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [arcDeltaSum_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  have hswap_δz : ∀ s t : V,
      ∑ p ∈ allSimplePaths N.graph s t, d.δ p * longerPathFlow ord sol p =
      ∑ p ∈ allSimplePaths N.graph s t,
        (∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0) * sol.z p := by
    intro s t
    calc ∑ p ∈ allSimplePaths N.graph s t, d.δ p * longerPathFlow ord sol p
        = ∑ p ∈ allSimplePaths N.graph s t,
            ∑ q ∈ allSimplePaths N.graph s t, if ord.lt p q then d.δ p * sol.z q else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [longerPathFlow_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
      _ = ∑ q ∈ allSimplePaths N.graph s t,
            ∑ p ∈ allSimplePaths N.graph s t, if ord.lt p q then d.δ p * sol.z q else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ allSimplePaths N.graph s t,
            (∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0) * sol.z p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  -- Step 4: Assemble the exact algebraic identity linking the primal linear combination to the
  -- dual linear combination plus `mspndDualObj`.
  have hA_eq : (∑ s : V, ∑ t : V, if 0 < T s t then
      d.α s t * ((∑ p ∈ allSimplePaths N.graph s t, sol.z p) - 1) else 0) =
      (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, d.α s t * sol.z p else 0)
      - (∑ s : V, ∑ t : V, if 0 < T s t then d.α s t else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · rw [mul_sub, mul_one, Finset.mul_sum]
    · ring
  have hB_eq : arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ ∑ s : V, ∑ t : V, if 0 < T s t then
      d.β s t e * (sol.y e - arcPathFlow sol s t e) else 0) Finset.univ Finset.univ =
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
        (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e else 0) * sol.y e)
        Finset.univ Finset.univ
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            (p.arrows.map fun a ↦ d.β s t a.2.2).sum * sol.z p else 0) := by
    have hsplit : arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ ∑ s : V, ∑ t : V, if 0 < T s t then
        d.β s t e * (sol.y e - arcPathFlow sol s t e) else 0) Finset.univ Finset.univ =
        arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e else 0) * sol.y e)
          Finset.univ Finset.univ
        - arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ ∑ s : V, ∑ t : V, if 0 < T s t then
            d.β s t e * arcPathFlow sol s t e else 0) Finset.univ Finset.univ := by
      simp only [arrowSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    rw [hsplit]
    congr 1
    simp_rw [← hswap_β, arrowSum_def]
    have hcomm : ∀ (f : V → V → V → V → ℝ),
        (∑ u : V, ∑ v : V, ∑ s : V, ∑ t : V, f u v s t) =
        ∑ s : V, ∑ t : V, ∑ u : V, ∑ v : V, f u v s t := by
      intro f
      calc ∑ u, ∑ v, ∑ s, ∑ t, f u v s t
          = ∑ u, ∑ s, ∑ v, ∑ t, f u v s t :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ u, ∑ v, ∑ t, f u v s t := Finset.sum_comm
        _ = ∑ s, ∑ u, ∑ t, ∑ v, f u v s t :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ t, ∑ u, ∑ v, f u v s t :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    have hite : ∀ s t : V,
        (if 0 < T s t then ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
          d.β s t e * arcPathFlow sol s t e else 0) =
        ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
          if 0 < T s t then d.β s t e * arcPathFlow sol s t e else 0 := by
      intro s t; split_ifs <;> simp
    simp_rw [hite]
    rw [← hcomm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
  have hC_eq : arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ d.γ e * ((N.ccap e : ℝ) * sol.x e -
      ∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0))
      Finset.univ Finset.univ =
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.ccap e : ℝ) * d.γ e * sol.x e)
        Finset.univ Finset.univ
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            ((T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum) * sol.z p else 0) := by
    have hsplit : arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ d.γ e * ((N.ccap e : ℝ) * sol.x e -
        ∑ s : V, ∑ t : V, if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0))
        Finset.univ Finset.univ =
        arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.ccap e : ℝ) * d.γ e * sol.x e)
          Finset.univ Finset.univ
        - arrowSum (Q := N.graph.AdjHom) (fun u v e ↦ ∑ s : V, ∑ t : V, if 0 < T s t then
            d.γ e * ((T s t : ℝ) * arcPathFlow sol s t e) else 0) Finset.univ Finset.univ := by
      simp only [arrowSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]
      have hsub : (∑ s : V, d.γ e * ∑ t : V,
          if 0 < T s t then (T s t : ℝ) * arcPathFlow sol s t e else 0) =
          ∑ s : V, ∑ t : V, if 0 < T s t then
            d.γ e * ((T s t : ℝ) * arcPathFlow sol s t e) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      rw [hsub]; ring
    rw [hsplit]
    congr 1
    simp_rw [← hswap_γ, arrowSum_def]
    have hite : ∀ s t : V,
        (if 0 < T s t then ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
          d.γ e * ((T s t : ℝ) * arcPathFlow sol s t e) else 0) =
        ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
          if 0 < T s t then d.γ e * ((T s t : ℝ) * arcPathFlow sol s t e) else 0 := by
      intro s t; split_ifs <;> simp
    simp_rw [hite]
    have hcomm : ∀ (f : V → V → V → V → ℝ),
        (∑ u : V, ∑ v : V, ∑ s : V, ∑ t : V, f u v s t) =
        ∑ s : V, ∑ t : V, ∑ u : V, ∑ v : V, f u v s t := by
      intro f
      calc ∑ u, ∑ v, ∑ s, ∑ t, f u v s t
          = ∑ u, ∑ s, ∑ v, ∑ t, f u v s t :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ u, ∑ v, ∑ t, f u v s t := Finset.sum_comm
        _ = ∑ s, ∑ u, ∑ t, ∑ v, f u v s t :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ s, ∑ t, ∑ u, ∑ v, f u v s t :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [← hcomm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
  have hD_eq : (∑ s : V, ∑ t : V, if 0 < T s t then
      ∑ p ∈ allSimplePaths N.graph s t,
        d.δ p * ((p.edgeCount : ℝ) - pathYSum sol p - longerPathFlow ord sol p) else 0) =
      (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, (p.edgeCount : ℝ) * d.δ p else 0)
      - arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          (∑ s : V, ∑ t : V, if 0 < T s t then arcDeltaSum d s t e else 0) * sol.y e)
          Finset.univ Finset.univ
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            (∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0) * sol.z p
          else 0) := by
    have hsplit : (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t,
          d.δ p * ((p.edgeCount : ℝ) - pathYSum sol p - longerPathFlow ord sol p) else 0) =
        (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t, (p.edgeCount : ℝ) * d.δ p else 0)
        - (∑ s : V, ∑ t : V, if 0 < T s t then
            ∑ p ∈ allSimplePaths N.graph s t, d.δ p * pathYSum sol p else 0)
        - (∑ s : V, ∑ t : V, if 0 < T s t then
            ∑ p ∈ allSimplePaths N.graph s t, d.δ p * longerPathFlow ord sol p else 0) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs
      · simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      · ring
    rw [hsplit]
    have hδy_tot : (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, d.δ p * pathYSum sol p else 0) =
        arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          (∑ s : V, ∑ t : V, if 0 < T s t then arcDeltaSum d s t e else 0) * sol.y e)
          Finset.univ Finset.univ := by
      simp_rw [hswap_δy, arrowSum_def]
      have hite : ∀ s t : V,
          (if 0 < T s t then ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
            arcDeltaSum d s t e * sol.y e else 0) =
          ∑ u : V, ∑ v : V, ∑ e : N.graph.AdjHom u v,
            if 0 < T s t then arcDeltaSum d s t e * sol.y e else 0 := by
        intro s t; split_ifs <;> simp
      simp_rw [hite]
      have hcomm : ∀ (f : V → V → V → V → ℝ),
          (∑ s : V, ∑ t : V, ∑ u : V, ∑ v : V, f s t u v) =
          ∑ u : V, ∑ v : V, ∑ s : V, ∑ t : V, f s t u v := by
        intro f
        calc ∑ s, ∑ t, ∑ u, ∑ v, f s t u v
            = ∑ s, ∑ u, ∑ t, ∑ v, f s t u v :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ u, ∑ s, ∑ t, ∑ v, f s t u v := Finset.sum_comm
          _ = ∑ u, ∑ s, ∑ v, ∑ t, f s t u v :=
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ u, ∑ v, ∑ s, ∑ t, f s t u v :=
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      calc ∑ s : V, ∑ t : V, ∑ e : N.graph.AdjHom u v,
            (if 0 < T s t then arcDeltaSum d s t e * sol.y e else 0)
          = ∑ s : V, ∑ e : N.graph.AdjHom u v, ∑ t : V,
              (if 0 < T s t then arcDeltaSum d s t e * sol.y e else 0) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = ∑ e : N.graph.AdjHom u v, ∑ s : V, ∑ t : V,
              (if 0 < T s t then arcDeltaSum d s t e * sol.y e else 0) :=
            Finset.sum_comm
        _ = ∑ e : N.graph.AdjHom u v,
              (∑ s : V, ∑ t : V, if 0 < T s t then arcDeltaSum d s t e else 0) * sol.y e := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    have hδz_tot : (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, d.δ p * longerPathFlow ord sol p else 0) =
        ∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            (∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0) * sol.z p
          else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs
      · exact hswap_δz s t
      · rfl
    rw [hδy_tot, hδz_tot]
  have hz_expand : (∑ s : V, ∑ t : V, if 0 < T s t then
      ∑ p ∈ allSimplePaths N.graph s t, dualPathLHS N ord T d s t p * sol.z p else 0) =
      (∑ s : V, ∑ t : V, if 0 < T s t then
        ∑ p ∈ allSimplePaths N.graph s t, d.α s t * sol.z p else 0)
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            (p.arrows.map fun a ↦ d.β s t a.2.2).sum * sol.z p else 0)
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            ((T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum) * sol.z p else 0)
      - (∑ s : V, ∑ t : V, if 0 < T s t then
          ∑ p ∈ allSimplePaths N.graph s t,
            (∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0) * sol.z p
          else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs
    · simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dualPathLHS_eq]; ring
    · ring
  have hxy_combine :
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.ccap e : ℝ) * d.γ e * sol.x e)
        Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e else 0) * sol.y e)
          Finset.univ Finset.univ
      - arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          (∑ s : V, ∑ t : V, if 0 < T s t then arcDeltaSum d s t e else 0) * sol.y e)
          Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.μ e * (sol.x e - sol.y e))
          Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.ν e * ((N.mult e : ℝ) * sol.y e - sol.x e))
          Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.u e * ((N.mult e : ℝ) - sol.x e))
          Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ d.v e * (1 - sol.y e)) Finset.univ Finset.univ =
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
        ((N.ccap e : ℝ) * d.γ e + d.μ e - d.ν e - d.u e) * sol.x e) Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦
          ((∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e - arcDeltaSum d s t e else 0)
            - d.μ e + (N.mult e : ℝ) * d.ν e - d.v e) * sol.y e) Finset.univ Finset.univ
      + arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ (N.mult e : ℝ) * d.u e) Finset.univ Finset.univ
      + arrowSum d.v Finset.univ Finset.univ := by
    simp only [arrowSum_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    have hβδ : (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e - arcDeltaSum d s t e else 0) =
        (∑ s : V, ∑ t : V, if 0 < T s t then d.β s t e else 0) -
        (∑ s : V, ∑ t : V, if 0 < T s t then arcDeltaSum d s t e else 0) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    rw [hβδ]; ring
  rw [mspndDualObj_eq]
  linarith [hA, hB, hC, hD, hE, hF, hU, hV, hx_bound, hy_bound, hz_bound,
    hA_eq, hB_eq, hC_eq, hD_eq, hz_expand, hxy_combine]

/-- **Weak duality for the full MSPND LP relaxation (`main.tex:461-478`).**
Every dual-feasible solution bounds every primal-feasible solution from below. -/
theorem mspnd_weak_duality {V : Type*} [Fintype V] {N : CapacitatedNetwork V}
    [∀ u v, Fintype (N.graph.AdjHom u v)] {ord : PathOrder N} {T : TrafficMatrix V}
    {sol : MSPNDSolution N} {d : MSPNDDual N}
    (hp : IsMSPNDLPFeasible N ord T sol) (hd : IsMSPNDDualFeasible N ord T d) :
    mspndDualObj N T d ≤ mspndObj N sol := by
  let P_all : ∀ s t : V, Finset (SimplePath N.graph s t) := fun s t ↦ allSimplePaths N.graph s t
  have hp' : IsRMPPrimalFeasible N ord T P_all sol :=
    { z_zero_outside := fun _ _ _ p hnot ↦ (hnot (mem_allSimplePaths p)).elim
      conn := hp.conn
      edgeBuying := hp.edgeBuying
      cap := hp.cap
      shortest_active := fun s t hst p _ ↦ hp.shortest s t hst p
      connDown := hp.connDown
      connUp := hp.connUp
      x_nonneg := hp.x_nonneg
      x_le_mult := hp.x_le_mult
      y_nonneg := hp.y_nonneg
      y_le_one := hp.y_le_one
      z_nonneg := hp.z_nonneg }
  have hd' : IsRMPDualFeasible N ord T P_all d :=
    { δ_zero_outside := fun _ _ _ p hnot ↦ (hnot (mem_allSimplePaths p)).elim
      α_nonneg := hd.α_nonneg
      β_nonneg := hd.β_nonneg
      γ_nonneg := hd.γ_nonneg
      δ_nonneg := hd.δ_nonneg
      μ_nonneg := hd.μ_nonneg
      ν_nonneg := hd.ν_nonneg
      u_nonneg := hd.u_nonneg
      v_nonneg := hd.v_nonneg
      dual_x := hd.dual_x
      dual_y := hd.dual_y
      dual_z_active := fun s t hst p _ ↦ hd.dual_z s t hst p }
  exact rmp_weak_duality hp' hd'

/-- **Sharp optimality criterion for MSPND column generation (repair of `main.tex:459-462`).**
Let `(sol, d)` be an optimal primal-dual pair for the RMP on `P'` (`mspndDualObj = mspndObj`).
If:
1. *(Pricing termination)* no path `P ∈ P_{s,t}` violates dual constraint `(5)` (`dualPathLHS ≤ 0`),
   and
2. *(Constraint `(4d)` separation)* `sol` also satisfies shortest-path constraint `(4d)` for all
   omitted paths `P ∈ P_{s,t} \ P'_{s,t}`,

then `sol` is feasible for the **full** MSPND LP and globally optimal for the full LP. -/
theorem rmp_optimal_for_full_lp_of_pricing_and_shortest {V : Type*} [Fintype V]
    {N : CapacitatedNetwork V} [∀ u v, Fintype (N.graph.AdjHom u v)]
    {ord : PathOrder N} {T : TrafficMatrix V}
    {P' : ∀ s t : V, Finset (SimplePath N.graph s t)}
    {sol : MSPNDSolution N} {d : MSPNDDual N}
    (hp : IsRMPPrimalFeasible N ord T P' sol) (hd : IsRMPDualFeasible N ord T P' d)
    (heq : mspndDualObj N T d = mspndObj N sol)
    (hpricing : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
      dualPathLHS N ord T d s t p ≤ 0)
    (hsep : ∀ s t : V, 0 < T s t → ∀ p : SimplePath N.graph s t,
      p ∉ P' s t → longerPathFlow ord sol p ≤ (p.edgeCount : ℝ) - pathYSum sol p) :
    IsMSPNDLPFeasible N ord T sol ∧
      ∀ sol' : MSPNDSolution N, IsMSPNDLPFeasible N ord T sol' →
        mspndObj N sol ≤ mspndObj N sol' := by
  have hfull_p : IsMSPNDLPFeasible N ord T sol :=
    { conn := hp.conn
      edgeBuying := hp.edgeBuying
      cap := hp.cap
      shortest := fun s t hst p ↦ by
        by_cases hmem : p ∈ P' s t
        · exact hp.shortest_active s t hst p hmem
        · exact hsep s t hst p hmem
      connDown := hp.connDown
      connUp := hp.connUp
      x_nonneg := hp.x_nonneg
      x_le_mult := hp.x_le_mult
      y_nonneg := hp.y_nonneg
      y_le_one := hp.y_le_one
      z_nonneg := hp.z_nonneg }
  have hfull_d : IsMSPNDDualFeasible N ord T d :=
    { α_nonneg := hd.α_nonneg
      β_nonneg := hd.β_nonneg
      γ_nonneg := hd.γ_nonneg
      δ_nonneg := hd.δ_nonneg
      μ_nonneg := hd.μ_nonneg
      ν_nonneg := hd.ν_nonneg
      u_nonneg := hd.u_nonneg
      v_nonneg := hd.v_nonneg
      dual_x := hd.dual_x
      dual_y := hd.dual_y
      dual_z := hpricing }
  refine ⟨hfull_p, fun sol' hsol' ↦ ?_⟩
  rw [← heq]
  exact mspnd_weak_duality hsol' hfull_d

/-! ### Dual Arc-Cost Relaxation, Early-Abort Criterion, and Label-Setting Pricing -/

/-- Dual arc cost `cost_{s,t}(a) := β_{s,t,a} + T(s, t) · γ_a` (`main.tex:494-495`, omitting the
path-dependent `δ` terms). -/
def dualArcCost {V : Type*} {N : CapacitatedNetwork V} (T : TrafficMatrix V) (d : MSPNDDual N)
    (s t : V) : Assignment N.graph.AdjHom ℝ :=
  fun _ _ e ↦ d.β s t e + (T s t : ℝ) * d.γ e

/-- Evaluation of `dualArcCost`. -/
theorem dualArcCost_apply {V : Type*} {N : CapacitatedNetwork V} (T : TrafficMatrix V)
    (d : MSPNDDual N) (s t : V) {u v : V} (e : N.graph.AdjHom u v) :
    dualArcCost T d s t e = d.β s t e + (T s t : ℝ) * d.γ e := by
  rfl

/-- Total path cost `∑_{a ∈ P} c(a)` for any real arc-cost assignment `c`. -/
def arcPathCost {V : Type*} {N : CapacitatedNetwork V} (c : Assignment N.graph.AdjHom ℝ)
    {s t : V} (p : SimplePath N.graph s t) : ℝ :=
  (p.arrows.map fun a ↦ c a.2.2).sum

/-- Evaluation of `arcPathCost`. -/
theorem arcPathCost_eq {V : Type*} {N : CapacitatedNetwork V} (c : Assignment N.graph.AdjHom ℝ)
    {s t : V} (p : SimplePath N.graph s t) :
    arcPathCost c p = (p.arrows.map fun a ↦ c a.2.2).sum := by
  rfl

/-- `arcPathCost` splits additively at any interior vertex `v ∈ p.walk.vertices`. -/
theorem arcPathCost_prefix_add_suffix {V : Type*} {N : CapacitatedNetwork V}
    (c : Assignment N.graph.AdjHom ℝ) {s t : V} (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices) :
    arcPathCost c (p.prefixSubpath v hv) + arcPathCost c (p.suffixSubpath v hv) =
      arcPathCost c p := by
  rw [arcPathCost_eq, arcPathCost_eq, arcPathCost_eq, ← p.arrows_prefix_append_suffix v hv,
    List.map_append, List.sum_append]

/-- Dual path cost `∑_{a ∈ P} cost_{s,t}(a)` (`main.tex:495, 518`). -/
def dualPathCost {V : Type*} {N : CapacitatedNetwork V} (T : TrafficMatrix V) (d : MSPNDDual N)
    (s t : V) (p : SimplePath N.graph s t) : ℝ :=
  arcPathCost (dualArcCost T d s t) p

/-- Relation between `dualPathLHS` (eq. `(5)`) and `dualPathCost` (`main.tex:494-497`). -/
theorem dualPathLHS_eq_sub_dualPathCost {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    (ord : PathOrder N) (T : TrafficMatrix V) (d : MSPNDDual N) (s t : V)
    (p : SimplePath N.graph s t)
    [∀ q : SimplePath N.graph s t, Decidable (ord.lt q p)] :
    dualPathLHS N ord T d s t p =
      d.α s t - dualPathCost T d s t p
        - ∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0 := by
  rw [dualPathLHS_eq, dualPathCost, arcPathCost_eq]
  have hsum : (p.arrows.map fun a ↦ dualArcCost T d s t a.2.2).sum =
      (p.arrows.map fun a ↦ d.β s t a.2.2).sum +
        (T s t : ℝ) * (p.arrows.map fun a ↦ d.γ a.2.2).sum := by
    induction p.arrows with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : dualArcCost T d s t a.2.2 = d.β s t a.2.2 + (T s t : ℝ) * d.γ a.2.2 :=
        dualArcCost_apply T d s t a.2.2
      linarith
  linarith

/-- **Superset inclusion of `P^{≤ cost}_{s,t}` (`main.tex:496-497`).**
Since `δ_{s,t,P'} ≥ 0`, every path violating dual constraint `(5)` (`dualPathLHS > 0`) necessarily
satisfies `dualPathCost T d s t p < d.α s t`. -/
theorem dualPathCost_lt_of_violates_dual5 {V : Type*} [Finite V] {N : CapacitatedNetwork V}
    {ord : PathOrder N} {T : TrafficMatrix V} {d : MSPNDDual N} {s t : V}
    {p : SimplePath N.graph s t} (hδ : ∀ q : SimplePath N.graph s t, 0 ≤ d.δ q)
    (hviol : 0 < dualPathLHS N ord T d s t p) :
    dualPathCost T d s t p < d.α s t := by
  classical
  rw [dualPathLHS_eq_sub_dualPathCost] at hviol
  have hδsum : 0 ≤ ∑ q ∈ allSimplePaths N.graph s t, if ord.lt q p then d.δ q else 0 :=
    Finset.sum_nonneg fun q _ ↦ by split_ifs <;> [exact hδ q; exact le_rfl]
  linarith

/-- **Pricing early-abort soundness (`main.tex:506-508`).**
If the previous pricing call for `(s, t)` certified that no new path `p ∉ P'` had cost below
`α_prev` under arc costs `c_prev`, and the total arc-cost reduction across the network plus the
limit increase `α_curr - α_prev` is non-positive
(`α_curr ≤ α_prev - ∑_a max(0, c_prev a - c_curr a)`), then no new path `p ∉ P'` can have cost
below `α_curr` under `c_curr`. -/
theorem pricing_abort_sound {V : Type*} [Fintype V] {N : CapacitatedNetwork V}
    [∀ u v, Fintype (N.graph.AdjHom u v)] {s t : V}
    (P' : Finset (SimplePath N.graph s t))
    (c_prev c_curr : Assignment N.graph.AdjHom ℝ) (α_prev α_curr : ℝ)
    (hprev : ∀ p : SimplePath N.graph s t, p ∉ P' → α_prev ≤ arcPathCost c_prev p)
    (habort : α_curr ≤ α_prev -
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ max 0 (c_prev e - c_curr e))
        Finset.univ Finset.univ)
    {p : SimplePath N.graph s t} (hp : p ∉ P') :
    α_curr ≤ arcPathCost c_curr p := by
  classical
  have hdiff : arcPathCost c_prev p - arcPathCost c_curr p ≤
      arrowSum (Q := N.graph.AdjHom) (fun _ _ e ↦ max 0 (c_prev e - c_curr e))
        Finset.univ Finset.univ := by
    have hsub : arcPathCost c_prev p - arcPathCost c_curr p =
        (p.arrows.map fun a ↦ c_prev a.2.2 - c_curr a.2.2).sum := by
      rw [arcPathCost_eq, arcPathCost_eq]
      induction p.arrows with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith
    rw [hsub, sum_map_arrows_eq_arrowSum (fun _ _ e ↦ c_prev e - c_curr e) p,
      arrowSum_def, arrowSum_def]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs
    · exact le_max_right 0 (c_prev e - c_curr e)
    · exact le_max_left 0 (c_prev e - c_curr e)
  linarith [hprev p hp]

/-- **Label-setting pruning soundness (`main.tex:534-535`).**
If `p : SimplePath N.graph s t` passes through `v`, `distCost(v, t)` lower-bounds the `c`-cost
of all simple `v`–`t` paths, and `arcPathCost c p < α`, then the prefix `p⟨s, v⟩` satisfies
`arcPathCost c (p.prefixSubpath v hv) + distCost_vt < α`. Contrapositively, discarding any label
failing `< α` never discards any feasible `s`–`t` path. -/
theorem label_pruning_sound {V : Type*} {N : CapacitatedNetwork V}
    (c : Assignment N.graph.AdjHom ℝ) {s t : V} (p : SimplePath N.graph s t)
    (v : V) (hv : v ∈ p.walk.vertices) (distCost_vt α : ℝ)
    (hmin : ∀ q : SimplePath N.graph v t, distCost_vt ≤ arcPathCost c q)
    (hlt : arcPathCost c p < α) :
    arcPathCost c (p.prefixSubpath v hv) + distCost_vt < α := by
  have hsplit := arcPathCost_prefix_add_suffix c p v hv
  have hsuf := hmin (p.suffixSubpath v hv)
  linarith

/-! ### Lexicographic Label-Setting Heap Key and Monotonicity (`main.tex:510-524`) -/

/-- Minimum `pathLen` among all simple `s`–`v` paths (`distlen(s, v)`, `main.tex:511`), defined as
`0` when `v` is unreachable from `s`. -/
noncomputable def shortestDist {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    (s v : V) : ℕ := by
  classical
  exact if h : (allSimplePaths N.graph s v).Nonempty then
    ((allSimplePaths N.graph s v).image N.pathLen).min' (h.image N.pathLen)
  else 0

/-- Every simple `s`–`v` path has length at least `shortestDist N s v`. -/
theorem shortestDist_le_pathLen {V : Type*} [Finite V] (N : CapacitatedNetwork V) {s v : V}
    (p : SimplePath N.graph s v) :
    shortestDist N s v ≤ N.pathLen p := by
  classical
  have hne : (allSimplePaths N.graph s v).Nonempty := ⟨p, mem_allSimplePaths p⟩
  simp only [shortestDist, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_allSimplePaths p))

/-- Triangle inequality for shortest-path distances along any arc `e : v → w`
(`main.tex:511, 520`): if `v` is reachable from `s`, then
`shortestDist N s w ≤ shortestDist N s v + N.len e`. -/
theorem shortestDist_le_add_len {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    {s v w : V} (hreach : Nonempty (SimplePath N.graph s v)) (e : N.graph.AdjHom v w) :
    shortestDist N s w ≤ shortestDist N s v + N.len e := by
  classical
  have hne : (allSimplePaths N.graph s v).Nonempty := ⟨hreach.some, mem_allSimplePaths _⟩
  have hmin_mem : shortestDist N s v ∈ (allSimplePaths N.graph s v).image N.pathLen := by
    simp only [shortestDist, hne, ↓reduceDIte]
    exact Finset.min'_mem _ _
  obtain ⟨p, _, hp_len⟩ := Finset.mem_image.mp hmin_mem
  let walk' : ArrowWalk N.graph.AdjHom s w := p.walk.cons e
  obtain ⟨q, hq_le⟩ := N.exists_simplePath_walkLen_le walk'
  have hwalk_len : N.walkLen walk' = N.pathLen p + N.len e := by
    simp [walk', CapacitatedNetwork.walkLen_eq, CapacitatedNetwork.pathLen_eq,
      SimplePath.arrows_eq, ArrowWalk.arrows_cons]
  calc shortestDist N s w ≤ N.pathLen q := shortestDist_le_pathLen N q
    _ ≤ N.walkLen walk' := hq_le.2.1
    _ = N.pathLen p + N.len e := hwalk_len
    _ = shortestDist N s v + N.len e := by rw [hp_len]

/-- Label-setting priority key `(distlen(ℓ) - distlen(s, v), distlen(s, v), distcost(ℓ))`
(`main.tex:520`). -/
def labelKey (len_p d_sv : ℕ) (cost_p : ℝ) : ℕ × ℕ × ℝ :=
  (len_p - d_sv, d_sv, cost_p)

/-- **Strict lexicographic monotonicity of the label-setting key under arc extension
(`main.tex:519-524`).**
Extending a simple `s`–`v` path `p` by any arc `e : v → w` (with `N.len e > 0`) never decreases the
first key coordinate `Δ = pathLen - shortestDist`, and whenever `Δ` stays equal, the second
coordinate `shortestDist` strictly increases. Consequently, the `(Δ, shortestDist)` pair strictly
increases on every arc extension. -/
theorem labelKey_strict_mono_extend {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    {s v w : V} (p : SimplePath N.graph s v) (e : N.graph.AdjHom v w) :
    let Δ₁ := N.pathLen p - shortestDist N s v
    let Δ₂ := (N.pathLen p + N.len e) - shortestDist N s w
    Δ₁ < Δ₂ ∨ (Δ₁ = Δ₂ ∧ shortestDist N s v < shortestDist N s w) := by
  dsimp only
  have h1 : shortestDist N s v ≤ N.pathLen p := shortestDist_le_pathLen N p
  have h2 : shortestDist N s w ≤ shortestDist N s v + N.len e :=
    shortestDist_le_add_len N ⟨p⟩ e
  have hpos : 0 < N.len e := N.len_pos e
  omega

/-- **Target extraction order (`main.tex:522-524`).**
At the target vertex `t`, the first key coordinate `pathLen p - shortestDist N s t` orders all
`s`–`t` paths strictly by their arc length `pathLen p`. -/
theorem labelKey_target_order_iff {V : Type*} [Finite V] (N : CapacitatedNetwork V)
    {s t : V} (p q : SimplePath N.graph s t) :
    N.pathLen p - shortestDist N s t < N.pathLen q - shortestDist N s t ↔
      N.pathLen p < N.pathLen q := by
  have hp := shortestDist_le_pathLen N p
  have hq := shortestDist_le_pathLen N q
  omega

end Papers.arxiv_2605_06319
