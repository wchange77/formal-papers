module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05988.StaticModel

/-!
# Static Convex Relaxation

Formalization of the static ball-and-direction-proxy convex relaxation from Section 2.1 of
Filipa Valdeira, Cláudia Soares, and João Gomes, *Parameter-free Maximum Likelihood Localization
of a Network of Moving Agents from Ranges, Bearings and Velocity measurements*
(`ML_DynRangeBearing.tex`, `arXiv:2304.05988v2`).

## Main declarations

- **Static convex relaxation**: `Papers.arxiv_2304_05988.staticDistObj`,
  `Papers.arxiv_2304_05988.staticAngObj`, `Papers.arxiv_2304_05988.staticRelaxObj`,
  `Papers.arxiv_2304_05988.IsStaticFeasible`,
  `Papers.arxiv_2304_05988.mleAngObj_eq_zero_of_no_bearing`,
  `Papers.arxiv_2304_05988.staticAngObj_eq_zero_of_no_bearing`,
  `Papers.arxiv_2304_05988.mleObj_eq_sInf_staticRelaxObj_sphere_of_no_bearing`,
  `Papers.arxiv_2304_05988.isLeast_staticDistObj_sphere`,
  `Papers.arxiv_2304_05988.mleDistObj_eq_sInf_staticDistObj_sphere`,
  `Papers.arxiv_2304_05988.isLeast_staticDistObj_feasible`,
  `Papers.arxiv_2304_05988.staticDistObj_feasible_inf_le_mleDistObj`,
  `Papers.arxiv_2304_05988.staticDistObj_feasible_inf_eq_mleDistObj`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 2.1 (`\label{sec:backg}`, Eq. (5), lines 185–211):
  `staticDistObj`, `staticAngObj`, `staticRelaxObj`, `IsStaticFeasible`,
  `isLeast_staticDistObj_sphere`, `isLeast_staticDistObj_feasible`.

## Formalization notes

- In Eq. (5) `\eqref{convex approximation}` (`f_{\mathrm{ang}}(y, w)`, line 209), the
  node-anchor angular sum is written over `k \in \mathcal{A}_i^d` rather than `\mathcal{A}_i^u`;
  `staticAngObj` uses `N.anchorBearing` consistently with Eq. (3) (line 180) and Eq. (9)
  `\eqref{angle_terms}` (line 247).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2304_05988

/-! ### Static convex relaxation -/

section StaticRelaxation

variable {V K : Type*} {p : ℕ}

/-- Range term `f_{\mathrm{dist}}(x, y, w)` of the static convex relaxation parameterized by an
orientation `D`. -/
noncomputable def staticDistObj [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact (∑ e : Arc D,
      ‖x e.1.1 - x e.1.2 - y e‖ ^ 2 / (2 * N.rangeStd e.1.1 e.1.2 ^ 2)) +
    ∑ ik : AnchorPair N.anchorRange,
      ‖x ik.1 - N.anchorPos ik.2.1 - w ik‖ ^ 2 / (2 * N.anchorStd ik.1 ik.2.1 ^ 2)

/-- Definitional expansion of `staticDistObj`. -/
theorem staticDistObj_def [Fintype V] (N : LocNetwork V K p) (D : Digraph V) [Fintype (Arc D)]
    (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticDistObj N D x y w =
      (∑ e : Arc D,
        ‖x e.1.1 - x e.1.2 - y e‖ ^ 2 / (2 * N.rangeStd e.1.1 e.1.2 ^ 2)) +
      ∑ ik : AnchorPair N.anchorRange,
        ‖x ik.1 - N.anchorPos ik.2.1 - w ik‖ ^ 2 / (2 * N.anchorStd ik.1 ik.2.1 ^ 2) := by
  rw [staticDistObj]
  convert rfl

/-- Nonnegativity of `staticDistObj`. -/
theorem staticDistObj_nonneg [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    0 ≤ staticDistObj N D x y w := by
  classical
  rw [staticDistObj_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Direction-proxy angular term `f_{\mathrm{ang}}(y, w)` of the static convex relaxation,
using `N.anchorBearing` for node-anchor bearings. -/
noncomputable def staticAngObj [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact - ((∑ e : Arc D,
      if N.bearingGraph.Adj e.1.1 e.1.2 then
        N.bearingConc e.1.1 e.1.2 * ⟪N.bearingDir e.1.1 e.1.2, (N.distMeas e.1.1 e.1.2)⁻¹ • y e⟫
      else 0) +
    ∑ ik : AnchorPair N.anchorRange,
      if ik.2.1 ∈ N.anchorBearing ik.1 then
        N.anchorConc ik.1 ik.2.1 *
          ⟪N.anchorDir ik.1 ik.2.1, (N.anchorDistMeas ik.1 ik.2.1)⁻¹ • w ik⟫
      else 0)

/-- Definitional expansion of `staticAngObj`. -/
theorem staticAngObj_def [Fintype V] (N : LocNetwork V K p) (D : Digraph V) [Fintype (Arc D)]
    [DecidableRel N.bearingGraph.Adj] [DecidableEq K]
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticAngObj N D y w =
      - ((∑ e : Arc D,
          if N.bearingGraph.Adj e.1.1 e.1.2 then
            N.bearingConc e.1.1 e.1.2 *
              ⟪N.bearingDir e.1.1 e.1.2, (N.distMeas e.1.1 e.1.2)⁻¹ • y e⟫
          else 0) +
        ∑ ik : AnchorPair N.anchorRange,
          if ik.2.1 ∈ N.anchorBearing ik.1 then
            N.anchorConc ik.1 ik.2.1 *
              ⟪N.anchorDir ik.1 ik.2.1, (N.anchorDistMeas ik.1 ik.2.1)⁻¹ • w ik⟫
          else 0) := by
  rw [staticAngObj]
  convert rfl

/-- Total static convex relaxation objective `f_{\mathrm{dist}}(x, y, w) + f_{\mathrm{ang}}(y, w)`.
-/
noncomputable def staticRelaxObj [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : ℝ :=
  staticDistObj N D x y w + staticAngObj N D y w

/-- Definitional expansion of `staticRelaxObj`. -/
theorem staticRelaxObj_def [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (x : V → EuclideanSpace ℝ (Fin p)) (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticRelaxObj N D x y w = staticDistObj N D x y w + staticAngObj N D y w := rfl

/-- Closed-ball feasibility constraint `‖y_{ij}‖ ≤ d_{ij}` and `‖w_{ik}‖ ≤ r_{ik}` for the static
convex relaxation. -/
def IsStaticFeasible (N : LocNetwork V K p) (D : Digraph V)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ e : Arc D, ‖y e‖ ≤ N.distMeas e.1.1 e.1.2) ∧
    (∀ ik : AnchorPair N.anchorRange, ‖w ik‖ ≤ N.anchorDistMeas ik.1 ik.2.1)

/-- Definitional expansion of `IsStaticFeasible`. -/
theorem isStaticFeasible_def (N : LocNetwork V K p) (D : Digraph V)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    IsStaticFeasible N D y w =
      ((∀ e : Arc D, ‖y e‖ ≤ N.distMeas e.1.1 e.1.2) ∧
        (∀ ik : AnchorPair N.anchorRange, ‖w ik‖ ≤ N.anchorDistMeas ik.1 ik.2.1)) := rfl

/-- Characterization of `IsStaticFeasible`. -/
@[simp]
theorem isStaticFeasible_iff {N : LocNetwork V K p} {D : Digraph V}
    {y : Arc D → EuclideanSpace ℝ (Fin p)}
    {w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)} :
    IsStaticFeasible N D y w ↔
      (∀ e : Arc D, ‖y e‖ ≤ N.distMeas e.1.1 e.1.2) ∧
        (∀ ik : AnchorPair N.anchorRange, ‖w ik‖ ≤ N.anchorDistMeas ik.1 ik.2.1) := Iff.rfl

/-- Exact sphere-minimization connection: when `p ≥ 1` and `D` orients `N.rangeGraph`,
`mleDistObj N x` is the least value of `staticDistObj N D x y w` over sphere-feasible `(y, w)`. -/
theorem isLeast_staticDistObj_sphere [NeZero p] [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph) (x : V → EuclideanSpace ℝ (Fin p)) :
    IsLeast
      ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
          (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
        staticDistObj N D x q.1 q.2) ''
          {q | (∀ e : Arc D, ‖q.1 e‖ = N.distMeas e.1.1 e.1.2) ∧
            (∀ ik : AnchorPair N.anchorRange, ‖q.2 ik‖ = N.anchorDistMeas ik.1 ik.2.1)})
      (mleDistObj N x) := by
  classical
  have hy_ex : ∀ e : Arc D, ∃ ye : EuclideanSpace ℝ (Fin p),
      ‖ye‖ = N.distMeas e.1.1 e.1.2 ∧
        ‖x e.1.1 - x e.1.2 - ye‖ ^ 2 = (‖x e.1.1 - x e.1.2‖ - N.distMeas e.1.1 e.1.2) ^ 2 := by
    intro e
    obtain ⟨ye, hmem, heq⟩ := exists_mem_sphere_norm_sub_sq_eq (x e.1.1 - x e.1.2)
      (N.distMeas_nonneg (hD.adj_of_adj e.2))
    exact ⟨ye, mem_sphere_zero_iff_norm.mp hmem, heq⟩
  have hw_ex : ∀ ik : AnchorPair N.anchorRange, ∃ wik : EuclideanSpace ℝ (Fin p),
      ‖wik‖ = N.anchorDistMeas ik.1 ik.2.1 ∧
        ‖x ik.1 - N.anchorPos ik.2.1 - wik‖ ^ 2 =
          (‖x ik.1 - N.anchorPos ik.2.1‖ - N.anchorDistMeas ik.1 ik.2.1) ^ 2 := by
    intro ik
    obtain ⟨wik, hmem, heq⟩ := exists_mem_sphere_norm_sub_sq_eq (x ik.1 - N.anchorPos ik.2.1)
      (N.anchorDistMeas_nonneg ik.2.2)
    exact ⟨wik, mem_sphere_zero_iff_norm.mp hmem, heq⟩
  choose y hy_norm hy_sq using hy_ex
  choose w hw_norm hw_sq using hw_ex
  refine ⟨⟨(y, w), ⟨hy_norm, hw_norm⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [staticDistObj_def, mleDistObj_eq_sum_arc N hD x]
    simp_rw [hy_sq, hw_sq]
  · rintro _ ⟨⟨y', w'⟩, ⟨hy', hw'⟩, rfl⟩
    dsimp only
    rw [mleDistObj_eq_sum_arc N hD x, staticDistObj_def]
    refine add_le_add (Finset.sum_le_sum fun e _ ↦ ?_) (Finset.sum_le_sum fun ik _ ↦ ?_)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have htri : |‖x e.1.1 - x e.1.2‖ - N.distMeas e.1.1 e.1.2| ≤
          ‖x e.1.1 - x e.1.2 - y' e‖ := by
        simpa [hy' e] using abs_norm_sub_norm_le (x e.1.1 - x e.1.2) (y' e)
      rw [← sq_abs (‖x e.1.1 - x e.1.2‖ - N.distMeas e.1.1 e.1.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have htri : |‖x ik.1 - N.anchorPos ik.2.1‖ - N.anchorDistMeas ik.1 ik.2.1| ≤
          ‖x ik.1 - N.anchorPos ik.2.1 - w' ik‖ := by
        simpa [hw' ik] using abs_norm_sub_norm_le (x ik.1 - N.anchorPos ik.2.1) (w' ik)
      rw [← sq_abs (‖x ik.1 - N.anchorPos ik.2.1‖ - N.anchorDistMeas ik.1 ik.2.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2

/-- Infimum equivalence between the range MLE objective and the sphere-constrained static
reformulation when `p ≥ 1`. -/
theorem mleDistObj_eq_sInf_staticDistObj_sphere [NeZero p] [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph) (x : V → EuclideanSpace ℝ (Fin p)) :
    mleDistObj N x =
      sInf ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
          (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
        staticDistObj N D x q.1 q.2) ''
          {q | (∀ e : Arc D, ‖q.1 e‖ = N.distMeas e.1.1 e.1.2) ∧
            (∀ ik : AnchorPair N.anchorRange, ‖q.2 ik‖ = N.anchorDistMeas ik.1 ik.2.1)}) :=
  (isLeast_staticDistObj_sphere N hD x).csInf_eq.symm

/-- For fixed positions `x`, `staticDistObj N D x` attains its minimum over `IsStaticFeasible`
at the coordinatewise closed-ball projections `TauCeti.projClosedBall`. -/
theorem isLeast_staticDistObj_feasible [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph) (x : V → EuclideanSpace ℝ (Fin p)) :
    IsLeast
      ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
          (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
        staticDistObj N D x q.1 q.2) '' {q | IsStaticFeasible N D q.1 q.2})
      (staticDistObj N D x
        (fun e ↦ TauCeti.projClosedBall 0 (N.distMeas e.1.1 e.1.2) (x e.1.1 - x e.1.2))
        (fun ik ↦ TauCeti.projClosedBall 0 (N.anchorDistMeas ik.1 ik.2.1)
          (x ik.1 - N.anchorPos ik.2.1))) := by
  classical
  refine ⟨⟨(fun e ↦ TauCeti.projClosedBall 0 (N.distMeas e.1.1 e.1.2) (x e.1.1 - x e.1.2),
      fun ik ↦ TauCeti.projClosedBall 0 (N.anchorDistMeas ik.1 ik.2.1)
        (x ik.1 - N.anchorPos ik.2.1)), ⟨fun e ↦ ?_, fun ik ↦ ?_⟩, rfl⟩, ?_⟩
  · dsimp only
    rw [← sub_zero (TauCeti.projClosedBall 0 (N.distMeas e.1.1 e.1.2) (x e.1.1 - x e.1.2))]
    exact TauCeti.norm_projClosedBall_sub_le (N.distMeas_nonneg (hD.adj_of_adj e.2)) _
  · dsimp only
    rw [← sub_zero
      (TauCeti.projClosedBall 0 (N.anchorDistMeas ik.1 ik.2.1) (x ik.1 - N.anchorPos ik.2.1))]
    exact TauCeti.norm_projClosedBall_sub_le (N.anchorDistMeas_nonneg ik.2.2) _
  · rintro _ ⟨⟨y', w'⟩, hfeas, rfl⟩
    dsimp only
    rw [staticDistObj_def, staticDistObj_def]
    refine add_le_add (Finset.sum_le_sum fun e _ ↦ ?_) (Finset.sum_le_sum fun ik _ ↦ ?_)
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (isLeast_sq_norm_sub_closedBall (x e.1.1 - x e.1.2)
        (N.distMeas_nonneg (hD.adj_of_adj e.2))).2
        ⟨y' e, mem_closedBall_zero_iff.mpr (hfeas.1 e), rfl⟩
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (isLeast_sq_norm_sub_closedBall (x ik.1 - N.anchorPos ik.2.1)
        (N.anchorDistMeas_nonneg ik.2.2)).2
        ⟨w' ik, mem_closedBall_zero_iff.mpr (hfeas.2 ik), rfl⟩

/-- The closed-ball relaxation `staticDistObj` lower-bounds `mleDistObj N x`. -/
theorem staticDistObj_feasible_inf_le_mleDistObj [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph) (x : V → EuclideanSpace ℝ (Fin p)) :
    sInf ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
        (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
      staticDistObj N D x q.1 q.2) '' {q | IsStaticFeasible N D q.1 q.2}) ≤
      mleDistObj N x := by
  classical
  rw [(isLeast_staticDistObj_feasible N hD x).csInf_eq, staticDistObj_def,
    mleDistObj_eq_sum_arc N hD x]
  refine add_le_add (Finset.sum_le_sum fun e _ ↦ ?_) (Finset.sum_le_sum fun ik _ ↦ ?_)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact norm_sub_projClosedBall_zero_sq_le _ (N.distMeas_nonneg (hD.adj_of_adj e.2))
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact norm_sub_projClosedBall_zero_sq_le _ (N.anchorDistMeas_nonneg ik.2.2)

/-- Exactness of the closed-ball range relaxation whenever all realized distances at `x` are at
least the measured distances. -/
theorem staticDistObj_feasible_inf_eq_mleDistObj [Fintype V] (N : LocNetwork V K p)
    {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph) (x : V → EuclideanSpace ℝ (Fin p))
    (he_le : ∀ e : Arc D, N.distMeas e.1.1 e.1.2 ≤ ‖x e.1.1 - x e.1.2‖)
    (hik_le : ∀ ik : AnchorPair N.anchorRange,
      N.anchorDistMeas ik.1 ik.2.1 ≤ ‖x ik.1 - N.anchorPos ik.2.1‖) :
    sInf ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
        (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
      staticDistObj N D x q.1 q.2) '' {q | IsStaticFeasible N D q.1 q.2}) =
      mleDistObj N x := by
  classical
  rw [(isLeast_staticDistObj_feasible N hD x).csInf_eq, staticDistObj_def,
    mleDistObj_eq_sum_arc N hD x]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [norm_sub_projClosedBall_zero_sq_eq _ (N.distMeas_nonneg (hD.adj_of_adj e.2)) (he_le e)]
  · refine Finset.sum_congr rfl fun ik _ ↦ ?_
    rw [norm_sub_projClosedBall_zero_sq_eq _ (N.anchorDistMeas_nonneg ik.2.2) (hik_le ik)]

/-- When there are no node-node or node-anchor bearing measurements, `mleAngObj` vanishes. -/
theorem mleAngObj_eq_zero_of_no_bearing [Fintype V] (N : LocNetwork V K p)
    (hnode : N.bearingGraph = ⊥) (hanchor : ∀ i, N.anchorBearing i = ∅)
    (x : V → EuclideanSpace ℝ (Fin p)) : mleAngObj N x = 0 := by
  classical
  rw [mleAngObj_def]
  simp [hnode, hanchor]

/-- When there are no node-node or node-anchor bearing measurements, `staticAngObj` vanishes. -/
theorem staticAngObj_eq_zero_of_no_bearing [Fintype V] (N : LocNetwork V K p) (D : Digraph V)
    (hnode : N.bearingGraph = ⊥) (hanchor : ∀ i, N.anchorBearing i = ∅)
    (y : Arc D → EuclideanSpace ℝ (Fin p))
    (w : AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) :
    staticAngObj N D y w = 0 := by
  classical
  rw [staticAngObj_def]
  simp [hnode, hanchor]

/-- When there are no bearing measurements, the sphere-constrained static relaxation objective
infimum equals the full MLE objective `mleObj N x`. -/
theorem mleObj_eq_sInf_staticRelaxObj_sphere_of_no_bearing [NeZero p] [Fintype V]
    (N : LocNetwork V K p) {D : Digraph V} (hD : D.IsOrientationOf N.rangeGraph)
    (hnode : N.bearingGraph = ⊥) (hanchor : ∀ i, N.anchorBearing i = ∅)
    (x : V → EuclideanSpace ℝ (Fin p)) :
    mleObj N x =
      sInf ((fun q : (Arc D → EuclideanSpace ℝ (Fin p)) ×
          (AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p)) ↦
        staticRelaxObj N D x q.1 q.2) ''
          {q | (∀ e : Arc D, ‖q.1 e‖ = N.distMeas e.1.1 e.1.2) ∧
            (∀ ik : AnchorPair N.anchorRange, ‖q.2 ik‖ = N.anchorDistMeas ik.1 ik.2.1)}) := by
  rw [mleObj_def, mleAngObj_eq_zero_of_no_bearing N hnode hanchor x, add_zero,
    mleDistObj_eq_sInf_staticDistObj_sphere N hD x]
  congr 1
  ext r
  simp [staticRelaxObj_def, staticAngObj_eq_zero_of_no_bearing N D hnode hanchor]

end StaticRelaxation

end Papers.arxiv_2304_05988
