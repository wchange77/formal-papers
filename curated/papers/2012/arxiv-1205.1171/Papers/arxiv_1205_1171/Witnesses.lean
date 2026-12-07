module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey M. White, Kevin A. Wortman,
   "Divide-and-Conquer 3D Convex Hulls on the GPU", arXiv:1205.1171,
   https://arxiv.org/abs/1205.1171. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_1171.ArrayList
public import Papers.arxiv_1205_1171.FaceBound
public import Papers.arxiv_1205_1171.KineticBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Domain Witnesses

Provides unconditional concrete witnesses on non-degenerate 3D point configurations, doubly
linked `PointArray` instances, kinetic bridges, and GPU outer-loop executions verifying joint
satisfiability of all domain predicates in `Papers.arxiv_1205_1171`.

## Main results

- `witness5_convexHullVertices_eq` and `witness5_isMinimal`: on the 5-point 3D configuration
  `{wA, wB, wInt, wC, wD}` (non-degenerate tetrahedron plus a strictly interior point `wInt`),
  `convexHullVertices` equals `{wA, wB, wC, wD}` and excludes `wInt`.
- `witness5_lowerHullFace3D`: `(wA, wB, wD)` is a strict 3D lower-hull triangular face with
  collinearity time `eventTime wA wB wD = 0`.
- `witness4_strictLowerBridge` and `witness4_bottomUp_eq_topDown`: at `t = -1` (and over
  `[-2, -1]` via Chan's 6-candidate bridge invariant), `(wB, wD)` is the strict lower bridge
  between `[wA, wB]` and `[wC, wD]`, and `bottomUpHullAt (-1) [wA, wB, wC, wD] = [wA, wB, wD]`.
- `witnessArray4_delete_insert_involutive`: concrete 4-element `PointArray 4` witnessing
  `IsDoublyLinkedChain`, `act_delete`, `IsDetachedBetween`, `act_insert`, and involution.
- `witness_outerLoop_eight`: concrete `n = 8` comparison between `paperOuterLoop 8` (2 rounds,
  halting prematurely with `totalMergesLeft = 1`) and `repairedOuterLoop 8` (3 rounds, schedule
  `[4, 2, 1]`).
-/

public section

namespace Papers.arxiv_1205_1171

/-! ### 1. Five-Point Non-Degenerate 3D Tetrahedron + Interior Point -/

/-- Vertex `A = (0, 0, 0)` of the concrete 5-point witness configuration. -/
public def wA : Point3D := mkPoint3D 0 0 0

/-- Vertex `B = (1, 0, 3)` of the concrete 5-point witness configuration. -/
public def wB : Point3D := mkPoint3D 1 0 3

/-- Strictly interior point `I = (2, 1, 1)` of the tetrahedron `(wA, wB, wC, wD)`. -/
public def wInt : Point3D := mkPoint3D 2 1 1

/-- Vertex `C = (3, 3, 1)` of the concrete 5-point witness configuration. -/
public def wC : Point3D := mkPoint3D 3 3 1

/-- Vertex `D = (4, 0, 0)` of the concrete 5-point witness configuration. -/
public def wD : Point3D := mkPoint3D 4 0 0

/-- Concrete 5-point 3D set `{wA, wB, wInt, wC, wD}`. -/
public def witnessSet5 : Set Point3D := {wA, wB, wInt, wC, wD}

/-- Concrete 4-vertex set `{wA, wB, wC, wD}` of the tetrahedron. -/
public def witnessVerts4 : Set Point3D := {wA, wB, wC, wD}

private lemma witnessSet5_finite : witnessSet5.Finite := by
  simp [witnessSet5]

private lemma witnessSet5_injOn_x : Set.InjOn (fun p : Point3D ↦ p 0) witnessSet5 := by
  intro p hp q hq heq
  simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [wA, wB, wInt, wC, wD, mkPoint3D_zero] at heq; norm_num at heq)

private lemma wInt_not_mem_convexHullVertices : wInt ∉ convexHullVertices witnessSet5 := by
  rw [convexHullVertices_eq, mem_extremePoints]
  rintro ⟨_, hseg⟩
  let p₁ : Point3D := (9 / 17 : ℝ) • wA + (8 / 17 : ℝ) • wB
  let p₂ : Point3D := (12 / 19 : ℝ) • wC + (7 / 19 : ℝ) • wD
  have hp₁ : p₁ ∈ convexHull ℝ witnessSet5 := by
    have hA : wA ∈ convexHull ℝ witnessSet5 := subset_convexHull ℝ _ (by simp [witnessSet5])
    have hB : wB ∈ convexHull ℝ witnessSet5 := subset_convexHull ℝ _ (by simp [witnessSet5])
    exact (convex_convexHull ℝ witnessSet5) hA hB (by norm_num) (by norm_num) (by norm_num)
  have hp₂ : p₂ ∈ convexHull ℝ witnessSet5 := by
    have hC : wC ∈ convexHull ℝ witnessSet5 := subset_convexHull ℝ _ (by simp [witnessSet5])
    have hD : wD ∈ convexHull ℝ witnessSet5 := subset_convexHull ℝ _ (by simp [witnessSet5])
    exact (convex_convexHull ℝ witnessSet5) hC hD (by norm_num) (by norm_num) (by norm_num)
  have hmem : wInt ∈ openSegment ℝ p₁ p₂ := by
    refine ⟨17 / 36, 19 / 36, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;>
      simp [p₁, p₂, wA, wB, wInt, wC, wD] <;> norm_num
  have hEq : p₁ = wInt := (hseg p₁ hp₁ p₂ hp₂ hmem).1
  have hcoord := congrArg (fun p : Point3D ↦ p 1) hEq
  simp [p₁, wA, wB, wInt] at hcoord

private lemma wA_mem_convexHullVertices : wA ∈ convexHullVertices witnessSet5 := by
  rw [mem_convexHullVertices_iff_kinetic_exposed witnessSet5_finite witnessSet5_injOn_x]
  refine ⟨by simp [witnessSet5], 0, Or.inl ?_⟩
  rw [isStrictlyLowerExposed2D_iff]
  refine ⟨⟨wA, by simp [witnessSet5], rfl⟩, -10, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hne
  simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · simp [wA, wB]
  · simp [wA, wInt]; norm_num
  · simp [wA, wC]; norm_num
  · simp [wA, wD]

private lemma wB_mem_convexHullVertices : wB ∈ convexHullVertices witnessSet5 := by
  rw [mem_convexHullVertices_iff_kinetic_exposed witnessSet5_finite witnessSet5_injOn_x]
  refine ⟨by simp [witnessSet5], -10, Or.inl ?_⟩
  rw [isStrictlyLowerExposed2D_iff]
  refine ⟨⟨wB, by simp [witnessSet5], rfl⟩, 0, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hne
  simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · simp [wA, wB]
  · exact (hne rfl).elim
  · simp [wB, wInt]; norm_num
  · simp [wB, wC]; norm_num
  · simp [wB, wD]

private lemma wC_mem_convexHullVertices : wC ∈ convexHullVertices witnessSet5 := by
  rw [mem_convexHullVertices_iff_kinetic_exposed witnessSet5_finite witnessSet5_injOn_x]
  refine ⟨by simp [witnessSet5], 0, Or.inr ?_⟩
  rw [isStrictlyLowerExposed2D_iff]
  refine ⟨⟨wC, by simp [witnessSet5], rfl⟩, 0, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hne
  simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · simp [wA, wC]
  · simp [wB, wC]
  · simp [wInt, wC]
  · exact (hne rfl).elim
  · simp [wC, wD]

private lemma wD_mem_convexHullVertices : wD ∈ convexHullVertices witnessSet5 := by
  rw [mem_convexHullVertices_iff_kinetic_exposed witnessSet5_finite witnessSet5_injOn_x]
  refine ⟨by simp [witnessSet5], 0, Or.inl ?_⟩
  rw [isStrictlyLowerExposed2D_iff]
  refine ⟨⟨wD, by simp [witnessSet5], rfl⟩, 10, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hne
  simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · simp [wA, wD]
  · simp [wB, wD]
  · simp [wInt, wD]; norm_num
  · simp [wC, wD]; norm_num
  · exact (hne rfl).elim

/-- Concrete 3D convex hull witness: on the 5-point tetrahedron-plus-interior configuration,
`convexHullVertices witnessSet5` equals the 4 outer vertices `{wA, wB, wC, wD}` and strictly
excludes the interior point `wInt`. -/
public theorem witness5_convexHullVertices_eq :
    convexHullVertices witnessSet5 = witnessVerts4 ∧ wInt ∉ convexHullVertices witnessSet5 := by
  refine ⟨Set.Subset.antisymm ?_ ?_, wInt_not_mem_convexHullVertices⟩
  · intro p hp
    have hmem : p ∈ witnessSet5 := convexHullVertices_subset hp
    simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · simp [witnessVerts4]
    · simp [witnessVerts4]
    · exact (wInt_not_mem_convexHullVertices hp).elim
    · simp [witnessVerts4]
    · simp [witnessVerts4]
  · intro p hp
    simp only [witnessVerts4, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact wA_mem_convexHullVertices
    · exact wB_mem_convexHullVertices
    · exact wC_mem_convexHullVertices
    · exact wD_mem_convexHullVertices

/-- Concrete non-vacuity witness for `IsMinimalConvexHullSubset`: `witnessVerts4` is the unique
minimal subset of `witnessSet5` whose convex hull contains `witnessSet5`. -/
public theorem witness5_isMinimal : IsMinimalConvexHullSubset witnessSet5 witnessVerts4 := by
  rw [← witness5_convexHullVertices_eq.1]
  exact convexHullVertices_isMinimal witnessSet5_finite

/-- Concrete non-vacuity witness for `IsLowerHullFace3D` and `eventTime`: `(wA, wB, wD)` is a
strict 3D lower-hull triangular face of `witnessSet5` with collinearity event time `0`. -/
public theorem witness5_lowerHullFace3D :
    IsLowerHullFace3D witnessSet5 wA wB wD ∧ eventTime wA wB wD = 0 := by
  constructor
  · rw [isLowerHullFace3D_iff]
    refine ⟨by simp [witnessSet5], by simp [witnessSet5], by simp [witnessSet5],
      by simp [wA, wB], by simp [wB, wD], ?_, 0, 0, 0, ?_, ?_, ?_, ?_⟩
    · simp [orientXZ_eq, wA, wB, wD]
    · simp [wA]
    · simp [wB]
    · simp [wD]
    · intro q hq hqa hqb hqd
      simp only [witnessSet5, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact (hqa rfl).elim
      · exact (hqb rfl).elim
      · simp [wInt]
      · simp [wC]
      · exact (hqd rfl).elim
  · simp [eventTime_eq, orientXY_eq, orientXZ_eq, wA, wB, wD]

/-! ### 2. Kinetic Bridge and Bottom-Up / Top-Down Witness -/

/-- Concrete strict lower bridge witness at `t = -1`: `(wB, wD)` bridges `[wA, wB]` and
`[wC, wD]` cleanly, matching Chan's 4 local bridge conditions. -/
public theorem witness4_strictLowerBridge :
    IsStrictLowerBridgeAt (-1) [wA] wB [] [wC] wD [] := by
  rw [isStrictLowerBridgeAt_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    simp [orient2D_eq, wA, wB, wD]
  · intro h; exact (h rfl).elim
  · intro _
    simp [orient2D_eq, wB, wC, wD]; norm_num
  · intro h; exact (h rfl).elim

/-- Concrete 3-way kinetic merge witness: at `t = -1`, `bottomUpHullAt`, `topDownHullAt`, and
`lowerHullAt` on `[wA, wB, wC, wD]` all evaluate to `[wA, wB, wD]`. -/
public theorem witness4_bottomUp_eq_topDown :
    bottomUpHullAt (-1) [wA, wB, wC, wD] = [wA, wB, wD] ∧
      topDownHullAt (-1) [wA, wB, wC, wD] = [wA, wB, wD] := by
  have hxL : ([wA, wB] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) := by
    simp [wA, wB]
  have hxR : ([wC, wD] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) := by
    simp [wC, wD]; norm_num
  have hsep : ∀ a ∈ ([wA, wB] : List Point3D), ∀ b ∈ ([wC, wD] : List Point3D), a 0 < b 0 := by
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [wA, wB, wC, wD]
  have hx4 : ([wA, wB, wC, wD] : List Point3D).Pairwise (fun a b ↦ a 0 < b 0) := by
    simpa using List.pairwise_append.mpr ⟨hxL, hxR, hsep⟩
  have hL : lowerHullAt [wA, wB] (-1) = [wA] ++ [wB] ++ [] := by
    simp [lowerHullAt_eq]
  have hR : lowerHullAt [wC, wD] (-1) = [wC] ++ [wD] ++ [] := by
    simp [lowerHullAt_eq]
  have hMerge : lowerHullAt [wA, wB, wC, wD] (-1) = [wA, wB, wD] := by
    have h := merge_of_strictLowerBridge (L := [wA, wB]) (R := [wC, wD])
      (by simp) (by simp) hxL hxR hsep hL hR witness4_strictLowerBridge
    simpa using h
  refine ⟨?_, ?_⟩
  · rw [bottomUpHullAt_eq_lowerHullAt (-1) (by simp) hx4, hMerge]
  · rw [topDownHullAt_eq_lowerHullAt (-1) [wA, wB, wC, wD] (by simp) hx4, hMerge]

/-! ### 3. Concrete 4-Element `PointArray 4` Doubly Linked List & `act()` Witness -/

/-- Concrete 4-element `PointArray 4` representing the doubly linked chain `[0, 1, 2, 3]`. -/
public def witnessArray4 : PointArray 4
  | ⟨0, _⟩ => ⟨wA, none, some 1⟩
  | ⟨1, _⟩ => ⟨wB, some 0, some 2⟩
  | ⟨2, _⟩ => ⟨wC, some 1, some 3⟩
  | ⟨3, _⟩ => ⟨wD, some 2, none⟩

/-- Concrete non-vacuity witness for `IsDoublyLinkedChain`, `act_delete`, `IsDetachedBetween`,
`act_insert`, and `act_involutive_of_interior` on a 4-element GPU point array. -/
public theorem witnessArray4_delete_insert_involutive :
    IsDoublyLinkedChain witnessArray4 [0, 1, 2, 3] ∧
      IsDoublyLinkedChain (act witnessArray4 1) [0, 2, 3] ∧
      IsDetachedBetween (act witnessArray4 1) [0, 2, 3] 1 0 2 ∧
      IsDoublyLinkedChain (act (act witnessArray4 1) 1) [0, 1, 2, 3] ∧
      act (act witnessArray4 1) 1 = witnessArray4 := by
  have hchain : IsDoublyLinkedChain witnessArray4 [0, 1, 2, 3] := by
    rw [isDoublyLinkedChain_iff]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · intro _; rfl
    · intro _; rfl
  have hdel := act_delete (P := witnessArray4) (pref := []) (suff := [3])
    (p := 0) (i := 1) (q := 2) hchain
  have hins := act_insert (P := act witnessArray4 1) (pref := []) (suff := [3])
    (p := 0) (i := 1) (q := 2) hdel
  have hinv := act_involutive_of_interior (P := witnessArray4) (pref := []) (suff := [3])
    (p := 0) (i := 1) (q := 2) hchain
  simpa using ⟨hchain, (isDetachedBetween_iff.mp hdel).1, hdel, hins, hinv⟩

/-! ### 4. Concrete `n = 8` Outer-Loop Discrepancy and Repair Witness -/

/-- Concrete `n = 8` witness comparing the paper's Figure `main_loop_figure` loop (which halts
after 2 rounds with `totalMergesLeft = 1`) against the repaired loop (which executes all 3 rounds
with thread schedule `[4, 2, 1]`). -/
public theorem witness_outerLoop_eight :
    (paperOuterLoop 8).roundsExecuted = 2 ∧
      (paperOuterLoop 8).totalMergesLeft = 1 ∧
      (paperOuterLoop 8).threadSchedule = [4, 2] ∧
      (repairedOuterLoop 8).roundsExecuted = 3 ∧
      (repairedOuterLoop 8).totalMergesLeft = 0 ∧
      (repairedOuterLoop 8).buffersSwapped = true ∧
      (repairedOuterLoop 8).threadSchedule = [4, 2, 1] := by
  have hp := paperOuterLoop_pow_two_short (k := 3) (by omega)
  have hr := repairedOuterLoop_pow_two_complete (k := 3) (by omega)
  norm_num at hp hr
  refine ⟨hp.1, hp.2.1, ?_, hr.1, hr.2.1, hr.2.2.2.1, ?_⟩
  · rw [paperOuterLoop_eq, paperOuterLoopAux_eq]
    simp only [initOuterLoopState_totalMergesLeft, outerLoopBody_totalMergesLeft]
    norm_num
    rw [paperOuterLoopAux_eq]
    simp
  · rw [hr.2.2.2.2]
    decide

end Papers.arxiv_1205_1171

end
