module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems",
   arXiv:2310.03289 (v1), https://arxiv.org/abs/2310.03289. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03289.CollaborativeQP

/-!
# Admissible Controls, Infeasibility, Compromise Points, and Planar Geometry

Formalization of the constraint-infeasibility definitions, closest-point compromise construction,
and Figure 1 two-neighbor planar witness from Section 4 of Brooks A.
Butler and Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled Networked
Systems"* (`arXiv:2310.03289v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Admissibility and infeasibility predicates (`\label{assume:U_i_convex_closed}`,
  Definitions 6–7)**: `IsAdmissibleControlSet`, `IsInfeasibleNeighborConstraint`,
  `AreJointlyInfeasibleConstraints`, `IsTerminallyInfeasibleState`.
* **Closest hull compromise**:
  `exists_closestPoint_between_compact_and_closed`, `closestPoint_mem_frontier_of_disjoint`,
  `closestHullPoint`, `closestHullPoint_spec`, `closestHullPoint_mem`,
  `closestHullPoint_mem_frontier_of_disjoint`, `coordAdjustment`,
  `mem_neighborRequestHalfspace_after_coordAdjustment`,
  `inner_add_req_after_coordAdjustment_eq_zero`, `compromiseBoundaryArc`, `currentCompromiseArc`.
* **Planar two-neighbor witness**:
  `fig1ControlSet`, `fig1A1`, `fig1A2`, `fig1_admissible`, `fig1_weaklyNonInterfering`,
  `fig1_individually_feasible_and_halfspaces_nonempty`, `fig1_jointly_infeasible`,
  `fig1_closestPoint_unique`.

## Source correspondence

* `main.tex` (`\label{sec:colab_safety}`, lines 474–483, 606–694):
  - `\label{assume:U_i_convex_closed}` (`lines 610–612`): `IsAdmissibleControlSet`.
  - Definition 6 (`lines 616–619`): `IsInfeasibleNeighborConstraint`,
    `AreJointlyInfeasibleConstraints`.
  - Definition 7 (`lines 625–627`): `IsTerminallyInfeasibleState`.
  - `\label{eq:adjust_request}`, compromise arcs
    (`lines 474–483, 646–672`): `closestHullPoint`, `coordAdjustment`, `compromiseBoundaryArc`,
    `currentCompromiseArc`.
  - Figure 1 `\label{fig:weakly_non_interfering_proof_ex}` (`lines 675–694`):
    `fig1_individually_feasible_and_halfspaces_nonempty`, `fig1_jointly_infeasible`,
    `fig1_closestPoint_unique`.

## Formalization Notes

None (note that compactness of `U_i` beyond `IsAdmissibleControlSet` is explicitly stated wherever
used, e.g., `exists_closestPoint_between_compact_and_closed`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_03289

/-! ## 1. Admissible Controls, Infeasibility, Compromise Points, and Planar Geometry -/

section InfeasibilityAndPlanarGeometry

/-- Admissible control set assumption: `U_i` is nonempty, convex, and closed. -/
def IsAdmissibleControlSet {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U_i : Set E) : Prop :=
  U_i.Nonempty ∧ Convex ℝ U_i ∧ IsClosed U_i

/-- Equivalence characterization of `IsAdmissibleControlSet`. -/
theorem isAdmissibleControlSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (U_i : Set E) :
    IsAdmissibleControlSet U_i ↔ U_i.Nonempty ∧ Convex ℝ U_i ∧ IsClosed U_i := Iff.rfl

/-- An outgoing neighbor constraint is individually infeasible when `U_i` misses its halfspace.
-/
def IsInfeasibleNeighborConstraint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_i : Set E) (a_ki : E) (req_k : ℝ) : Prop :=
  U_i ∩ neighborRequestHalfspace a_ki req_k = ∅

/-- Equivalence characterization of `IsInfeasibleNeighborConstraint`. -/
theorem isInfeasibleNeighborConstraint_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U_i : Set E) (a_ki : E) (req_k : ℝ) :
    IsInfeasibleNeighborConstraint U_i a_ki req_k ↔
      U_i ∩ neighborRequestHalfspace a_ki req_k = ∅ := Iff.rfl

/-- Two outgoing neighbor constraints are jointly infeasible when `U_i` misses their
intersection. -/
def AreJointlyInfeasibleConstraints {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_i : Set E) (a_ki : E) (req_k : ℝ) (a_li : E) (req_l : ℝ) : Prop :=
  U_i ∩ neighborRequestHalfspace a_ki req_k ∩ neighborRequestHalfspace a_li req_l = ∅

/-- Equivalence characterization of `AreJointlyInfeasibleConstraints`. -/
theorem areJointlyInfeasibleConstraints_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U_i : Set E) (a_ki : E) (req_k : ℝ) (a_li : E) (req_l : ℝ) :
    AreJointlyInfeasibleConstraints U_i a_ki req_k a_li req_l ↔
      U_i ∩ neighborRequestHalfspace a_ki req_k ∩ neighborRequestHalfspace a_li req_l = ∅ :=
  Iff.rfl

/-- Terminally infeasible network state: no `u ∈ netControlSet net` makes `0 ≤ ccbfPsi2` everywhere.
-/
def IsTerminallyInfeasibleState {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N) : Prop :=
  ¬ ∃ u : NetControl M, u ∈ netControlSet net ∧
    ∀ i : Fin n, 0 ≤ ccbfPsi2 net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph N i x) (u i) (inNeighborControlProj net.graph M i u)

/-- Equivalence characterization of `IsTerminallyInfeasibleState`. -/
theorem isTerminallyInfeasibleState_iff {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N) :
    IsTerminallyInfeasibleState net h d η κ x ↔
      ¬ ∃ u : NetControl M, u ∈ netControlSet net ∧
        ∀ i : Fin n, 0 ≤ ccbfPsi2 net i (h i) (d i) (η i) (κ i)
          (twoHopProj net.graph N i x) (u i) (inNeighborControlProj net.graph M i u) := Iff.rfl

/-- Existence of a point `ubar ∈ U_i` minimizing `Metric.infDist · H` on nonempty compact `U_i`. -/
theorem exists_closestPoint_between_compact_and_closed {E : Type*} [PseudoMetricSpace E]
    {U_i H : Set E} (hne : U_i.Nonempty) (hcp : IsCompact U_i) :
    ∃ ubar ∈ U_i, ∀ u ∈ U_i, Metric.infDist ubar H ≤ Metric.infDist u H := by
  obtain ⟨ubar, hubar, hmin⟩ := hcp.exists_isMinOn hne (Metric.continuous_infDist_pt H).continuousOn
  exact ⟨ubar, hubar, fun u hu ↦ hmin hu⟩

/-- Any minimizer `ubar ∈ U_i` of `Metric.infDist · H` lies on `frontier U_i` when `U_i ∩ H = ∅`
and `H` is nonempty and closed. -/
theorem closestPoint_mem_frontier_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {U_i H : Set E}
    (hH_ne : H.Nonempty) (hH_cl : IsClosed H) (hdisj : U_i ∩ H = ∅)
    {ubar : E} (hubar : ubar ∈ U_i) (hmin : ∀ u ∈ U_i, Metric.infDist ubar H ≤ Metric.infDist u H) :
    ubar ∈ frontier U_i := by
  refine ⟨subset_closure hubar, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨v, hv⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hH_ne hH_cl ubar
  obtain ⟨hvH, hv_dist⟩ := VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp hv
  have hne : ubar ≠ v := fun heq ↦ by
    have hmem : ubar ∈ U_i ∩ H := ⟨hubar, heq ▸ hvH⟩; rw [hdisj] at hmem; exact hmem
  have hd_pos : 0 < dist ubar v := dist_pos.mpr hne
  let t : ℝ := min (1 / 2) (r / (2 * dist ubar v))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  let w : E := ubar + t • (v - ubar)
  have hw_dist : dist w ubar < r := by
    rw [dist_eq_norm, show w - ubar = t • (v - ubar) by simp [w], norm_smul,
      Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm v ubar]
    have hmul : t * dist ubar v ≤ (r / (2 * dist ubar v)) * dist ubar v :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
    have hhalf : r / (2 * dist ubar v) * dist ubar v = r / 2 := by field_simp [hd_pos.ne']
    linarith
  have hw_v : dist w v = (1 - t) * dist ubar v := by
    rw [dist_eq_norm, show w - v = (1 - t) • (ubar - v) by dsimp [w]; module, norm_smul,
      Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
  have hlt : Metric.infDist w H < Metric.infDist ubar H := by
    have h1 : Metric.infDist w H ≤ dist w v := Metric.infDist_le_dist_of_mem hvH
    have h2 : (1 - t) * dist ubar v < dist ubar v := by nlinarith
    linarith [h1, hw_v, h2, hv_dist]
  exact (not_le_of_gt hlt) (hmin w (hr_sub (Metric.mem_ball.mpr hw_dist)))

/-- Deterministic selector choosing a point in `U` minimizing `Metric.infDist · H`. -/
noncomputable def closestHullPoint {E : Type*} [NormedAddCommGroup E] (U H : Set E) : E := by
  classical
  exact if h : ∃ u ∈ U, ∀ v ∈ U, Metric.infDist u H ≤ Metric.infDist v H then h.choose else 0

/-- Optimality and membership of `closestHullPoint` on nonempty compact sets. -/
theorem closestHullPoint_spec {E : Type*} [NormedAddCommGroup E]
    {U H : Set E} (hne : U.Nonempty) (hcp : IsCompact U) :
    closestHullPoint U H ∈ U ∧
      ∀ v ∈ U, Metric.infDist (closestHullPoint U H) H ≤ Metric.infDist v H := by
  classical
  have hex := exists_closestPoint_between_compact_and_closed (H := H) hne hcp
  dsimp only [closestHullPoint]; rw [dite_eq_left hex]; exact hex.choose_spec

/-- Membership of `closestHullPoint` in `U` for nonempty compact `U`. -/
theorem closestHullPoint_mem {E : Type*} [NormedAddCommGroup E]
    {U H : Set E} (hne : U.Nonempty) (hcp : IsCompact U) : closestHullPoint U H ∈ U :=
  (closestHullPoint_spec hne hcp).1

/-- Boundary membership of `closestHullPoint` when `U` and `H` are disjoint. -/
theorem closestHullPoint_mem_frontier_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {U H : Set E} (hne : U.Nonempty) (hcp : IsCompact U)
    (hH_ne : H.Nonempty) (hH_cl : IsClosed H) (hdisj : U ∩ H = ∅) :
    closestHullPoint U H ∈ frontier U :=
  closestPoint_mem_frontier_of_disjoint hH_ne hH_cl hdisj
    (closestHullPoint_mem hne hcp) (closestHullPoint_spec hne hcp).2

/-- Compromise adjustment $\varepsilon_{ki} = \max(0, -(\langle a_{ki}, \overline{u}_i \rangle +
\bar{c}_{ki} + \delta_{ki}))$. -/
def coordAdjustment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) : ℝ :=
  max 0 (-(⟪a_ki, ubar_i⟫_ℝ + cbar_ki + delta_ki))

/-- Definitional unfolding of `coordAdjustment`. -/
theorem coordAdjustment_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) :
    coordAdjustment a_ki cbar_ki delta_ki ubar_i =
      max 0 (-(⟪a_ki, ubar_i⟫_ℝ + cbar_ki + delta_ki)) := rfl

/-- Nonnegativity of `coordAdjustment`. -/
theorem coordAdjustment_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) :
    0 ≤ coordAdjustment a_ki cbar_ki delta_ki ubar_i := le_max_left _ _

/-- Positivity characterization of `coordAdjustment`. -/
theorem coordAdjustment_pos_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) :
    0 < coordAdjustment a_ki cbar_ki delta_ki ubar_i ↔
      ⟪a_ki, ubar_i⟫_ℝ + cbar_ki + delta_ki < 0 := by
  rw [coordAdjustment_def, lt_max_iff]
  exact ⟨by rintro (h | h) <;> linarith, fun h ↦ Or.inr (by linarith)⟩

/-- Zero characterization of `coordAdjustment`. -/
theorem coordAdjustment_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) :
    coordAdjustment a_ki cbar_ki delta_ki ubar_i = 0 ↔
      0 ≤ ⟪a_ki, ubar_i⟫_ℝ + cbar_ki + delta_ki := by
  rw [coordAdjustment_def, max_eq_left_iff]; constructor <;> intro h <;> linarith

/-- Adding `coordAdjustment` places `ubar_i` in the relaxed halfspace. -/
theorem mem_neighborRequestHalfspace_after_coordAdjustment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a_ki : E) (cbar_ki delta_ki : ℝ) (ubar_i : E) :
    ubar_i ∈ neighborRequestHalfspace a_ki
      (cbar_ki + delta_ki + coordAdjustment a_ki cbar_ki delta_ki ubar_i) := by
  rw [mem_neighborRequestHalfspace_iff, coordAdjustment_def]
  linarith [le_max_right (0 : ℝ) (-(⟪a_ki, ubar_i⟫_ℝ + cbar_ki + delta_ki))]

/-- When `coordAdjustment > 0`, the relaxed hyperplane passes through `ubar_i`. -/
theorem inner_add_req_after_coordAdjustment_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a_ki : E} {cbar_ki delta_ki : ℝ} {ubar_i : E}
    (hpos : 0 < coordAdjustment a_ki cbar_ki delta_ki ubar_i) :
    ⟪a_ki, ubar_i⟫_ℝ + (cbar_ki + delta_ki + coordAdjustment a_ki cbar_ki delta_ki ubar_i) = 0 := by
  have hlt := (coordAdjustment_pos_iff a_ki cbar_ki delta_ki ubar_i).mp hpos
  rw [coordAdjustment_def, max_eq_right (by linarith)]; ring

/-- Compromise boundary arc $\overline{\partial \mathcal{U}}_i = \{u_i \in \partial \mathcal{U}_i :
\langle a_{ki}^\perp, u_i \rangle \ge 0,\ \forall k\}$. -/
def compromiseBoundaryArc {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_i : Set E) (a_perp : ι → E) : Set E :=
  {u_i ∈ frontier U_i | ∀ k : ι, 0 ≤ ⟪a_perp k, u_i⟫_ℝ}

/-- Membership characterization for `compromiseBoundaryArc`. -/
@[simp, grind =]
theorem mem_compromiseBoundaryArc_iff {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U_i : Set E} {a_perp : ι → E} {u_i : E} :
    u_i ∈ compromiseBoundaryArc U_i a_perp ↔
      u_i ∈ frontier U_i ∧ ∀ k : ι, 0 ≤ ⟪a_perp k, u_i⟫_ℝ := Iff.rfl

/-- Iteration-level compromise arc $\overline{\partial \mathcal{U}}_i^\tau$ inside
`compromiseBoundaryArc`. -/
def currentCompromiseArc {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U_i : Set E) (a_perp a_out : ι → E) (req : ι → ℝ) : Set E :=
  {u_i ∈ compromiseBoundaryArc U_i a_perp | ∀ k : ι, ⟪a_out k, u_i⟫_ℝ + req k < 0}

/-- Membership characterization for `currentCompromiseArc`. -/
@[simp, grind =]
theorem mem_currentCompromiseArc_iff {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U_i : Set E} {a_perp a_out : ι → E} {req : ι → ℝ} {u_i : E} :
    u_i ∈ currentCompromiseArc U_i a_perp a_out req ↔
      u_i ∈ compromiseBoundaryArc U_i a_perp ∧ ∀ k : ι, ⟪a_out k, u_i⟫_ℝ + req k < 0 := Iff.rfl

/-- Planar control disk $\overline{B}(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def fig1ControlSet : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- First neighbor coupling vector `(1, 1)` in the planar compromise geometry witness. -/
noncomputable def fig1A1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]

/-- Second neighbor coupling vector `(-1, 1)` in the planar compromise geometry witness. -/
noncomputable def fig1A2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 1]

private lemma mem_fig1ControlSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ fig1ControlSet ↔ u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
  simp only [fig1ControlSet, Metric.mem_closedBall, dist_zero_right]
  rw [← sq_le_one_iff₀ (norm_nonneg u), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `fig1ControlSet` is admissible (nonempty, convex, closed) and compact. -/
theorem fig1_admissible : IsAdmissibleControlSet fig1ControlSet ∧ IsCompact fig1ControlSet :=
  ⟨⟨⟨0, by simp [fig1ControlSet]⟩, convex_closedBall 0 1, isClosed_closedBall⟩,
    isCompact_closedBall 0 1⟩

/-- The planar coupling pair `(fig1A1, fig1A2)` is weakly non-interfering with witness `(0, 1)`.
-/
theorem fig1_weaklyNonInterfering : IsWeaklyNonInterfering ![fig1A1, fig1A2] := by
  refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], fun k ↦ ?_⟩
  fin_cases k
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A1]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A2]

/-- Both halfspaces for `fig1A1` and `fig1A2` with request `-6/5` are individually feasible inside
`fig1ControlSet`, and their intersection is nonempty. -/
theorem fig1_individually_feasible_and_halfspaces_nonempty :
    ¬ IsInfeasibleNeighborConstraint fig1ControlSet fig1A1 (-(6 / 5 : ℝ)) ∧
    ¬ IsInfeasibleNeighborConstraint fig1ControlSet fig1A2 (-(6 / 5 : ℝ)) ∧
    (neighborRequestHalfspace fig1A1 (-(6 / 5 : ℝ)) ∩
      neighborRequestHalfspace fig1A2 (-(6 / 5 : ℝ))).Nonempty := by
  refine ⟨?_, ?_, ⟨WithLp.toLp 2 ![(0 : ℝ), 6 / 5], ?_, ?_⟩⟩
  · intro h
    have hu1 : WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5] ∈
        fig1ControlSet ∩ neighborRequestHalfspace fig1A1 (-(6 / 5 : ℝ)) := by
      refine ⟨mem_fig1ControlSet_iff.mpr (by norm_num), ?_⟩
      rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [fig1A1]; norm_num
    rw [h] at hu1; exact hu1
  · intro h
    have hu2 : WithLp.toLp 2 ![(-3 / 5 : ℝ), 4 / 5] ∈
        fig1ControlSet ∩ neighborRequestHalfspace fig1A2 (-(6 / 5 : ℝ)) := by
      refine ⟨mem_fig1ControlSet_iff.mpr (by norm_num), ?_⟩
      rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [fig1A2]; norm_num
    rw [h] at hu2; exact hu2
  · rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A1]
  · rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A2]

/-- Yet the two individually feasible halfspaces are jointly infeasible inside `fig1ControlSet`. -/
theorem fig1_jointly_infeasible :
    AreJointlyInfeasibleConstraints fig1ControlSet fig1A1 (-(6 / 5 : ℝ)) fig1A2 (-(6 / 5 : ℝ)) := by
  rw [areJointlyInfeasibleConstraints_iff, Set.eq_empty_iff_forall_notMem]
  rintro u ⟨⟨huU, hu1⟩, hu2⟩
  rw [mem_fig1ControlSet_iff] at huU
  rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two] at hu1 hu2
  simp [fig1A1] at hu1; simp [fig1A2] at hu2
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]

/-- In the planar two-neighbor witness, `ubar = (0, 1)` is the unique closest point in
`fig1ControlSet` to `H1 ∩ H2`, lies on `frontier fig1ControlSet`, belongs to `currentCompromiseArc`,
and yields adjustment `1 / 5` for both neighbors. -/
theorem fig1_closestPoint_unique :
    let ubar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let H : Set (EuclideanSpace ℝ (Fin 2)) :=
      neighborRequestHalfspace fig1A1 (-(6 / 5 : ℝ)) ∩
        neighborRequestHalfspace fig1A2 (-(6 / 5 : ℝ))
    let a_perp : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), 1]]
    ubar ∈ frontier fig1ControlSet ∧
      ubar ∈ currentCompromiseArc fig1ControlSet a_perp ![fig1A1, fig1A2] (fun _ ↦ -(6 / 5 : ℝ)) ∧
      (∀ u ∈ fig1ControlSet, Metric.infDist ubar H ≤ Metric.infDist u H ∧
        (Metric.infDist ubar H = Metric.infDist u H → u = ubar)) ∧
      coordAdjustment fig1A1 (-(6 / 5 : ℝ)) 0 ubar = 1 / 5 ∧
      coordAdjustment fig1A2 (-(6 / 5 : ℝ)) 0 ubar = 1 / 5 := by
  intro ubar H a_perp
  have hubar_mem : ubar ∈ fig1ControlSet := mem_fig1ControlSet_iff.mpr (by simp [ubar])
  have hH_ne : H.Nonempty := fig1_individually_feasible_and_halfspaces_nonempty.2.2
  have hH_cl : IsClosed H :=
    (isClosed_neighborRequestHalfspace _ _).inter (isClosed_neighborRequestHalfspace _ _)
  have hdisj : fig1ControlSet ∩ H = ∅ := by
    have hj := fig1_jointly_infeasible
    rw [areJointlyInfeasibleConstraints_iff, Set.inter_assoc] at hj
    exact hj
  have hmin_all : ∀ u ∈ fig1ControlSet, 1 / 5 ≤ Metric.infDist u H := fun u hu ↦ by
    rw [mem_fig1ControlSet_iff] at hu
    refine (Metric.le_infDist hH_ne).mpr fun v ⟨hv1, hv2⟩ ↦ ?_
    rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two] at hv1 hv2
    simp [fig1A1] at hv1; simp [fig1A2] at hv2
    have hu1_le : u 1 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
    have hsq : (1 / 5 : ℝ) ^ 2 ≤ dist u v ^ 2 := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (v 1 - u 1 - 1 / 5)]
    exact le_of_sq_le_sq hsq dist_nonneg
  have hubar_inf : Metric.infDist ubar H = 1 / 5 := by
    refine le_antisymm ?_ (hmin_all ubar hubar_mem)
    have hv_mem : WithLp.toLp 2 ![(0 : ℝ), 6 / 5] ∈ H := by
      refine ⟨?_, ?_⟩
      · rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A1]
      · rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A2]
    calc Metric.infDist ubar H
        ≤ dist ubar (WithLp.toLp 2 ![(0 : ℝ), 6 / 5]) := Metric.infDist_le_dist_of_mem hv_mem
      _ = 1 / 5 := by
        rw [dist_eq_norm, show ubar - WithLp.toLp 2 ![(0 : ℝ), 6 / 5] =
          (-(1 / 5 : ℝ)) • WithLp.toLp 2 ![(0 : ℝ), 1] by
            ext k; fin_cases k <;> simp [ubar]; norm_num,
          norm_smul, Real.norm_of_nonpos (by norm_num)]
        have hnsq : ‖WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)]‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
        have hn : ‖WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)]‖ = 1 := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)])]
        rw [hn]; norm_num
  have hfront : ubar ∈ frontier fig1ControlSet :=
    closestPoint_mem_frontier_of_disjoint hH_ne hH_cl hdisj hubar_mem
      fun u hu ↦ hubar_inf.symm ▸ hmin_all u hu
  refine ⟨hfront, ⟨⟨hfront, fun k ↦ ?_⟩, fun k ↦ ?_⟩, fun u hu ↦ ?_, ?_, ?_⟩
  · fin_cases k <;> rw [PiLp.inner_apply, Fin.sum_univ_two] <;> simp [a_perp, ubar]
  · fin_cases k
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A1, ubar]; norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A2, ubar]; norm_num
  · refine ⟨hubar_inf.symm ▸ hmin_all u hu, fun heq ↦ ?_⟩
    obtain ⟨v, hv⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hH_ne hH_cl u
    obtain ⟨⟨hv1, hv2⟩, hv_dist⟩ := VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp hv
    rw [mem_fig1ControlSet_iff] at hu
    rw [mem_neighborRequestHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_two] at hv1 hv2
    simp [fig1A1] at hv1; simp [fig1A2] at hv2
    have hdist_sq : dist u v ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [hv_dist, ← heq, hubar_inf]
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hdist_sq
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hdist_sq
    have hu1_le : u 1 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
    have hu1_ge : 1 ≤ u 1 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (v 1 - u 1 - 1 / 5)]
    have hu1_eq : u 1 = 1 := le_antisymm hu1_le hu1_ge
    have hu0_eq : u 0 = 0 := by nlinarith [hu1_eq]
    ext k; fin_cases k <;> simp [ubar, hu0_eq, hu1_eq]
  · rw [coordAdjustment_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A1, ubar]; norm_num
  · rw [coordAdjustment_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [fig1A2, ubar]; norm_num

end InfeasibilityAndPlanarGeometry

end Papers.arxiv_2310_03289
