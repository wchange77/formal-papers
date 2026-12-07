module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Medina, "Integrating Product
   Coefficients for Improved 3D LiDAR Data Classification", arXiv:2503.11943 (v1),
   https://arxiv.org/abs/2503.11943v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DyadicProductFormula
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 3D LiDAR Dyadic Product Coefficients

Paper-specific definitions and indexing helpers for `arXiv:2503.11943v1`, built on the canonical
shared infrastructure `MeasureTheory.DyadicTree` and `MeasureTheory.DyadicPartition`:
* `Point3D` (`EuclideanSpace ℝ (Fin 3)`), `closedUnitCube3D` ($[0, 1]^3$), `lidarSphereRadius`
  ($r = 2$), and the finite point-cloud counting measure `pointCloudCountingMeasure`.
* The $7$ internal non-leaf nodes (`lidarNodeS`, `lidarNodeL`, `lidarNodeR`, `lidarNodeLL`,
  `lidarNodeRL`, `lidarNodeLR`, `lidarNodeRR`) of the $3$-level complete binary tree
  `DyadicTree.complete 3` (Figure 4).
* `LidarSevenCoeffs`: the $7$ local product coefficients at a 3D LiDAR point and their
  `Fin 7 → ℝ` vector view.

## Main declarations

* `Papers.arxiv_2503_11943.Point3D`, `Papers.arxiv_2503_11943.closedUnitCube3D`,
  `Papers.arxiv_2503_11943.lidarSphereRadius`,
  `Papers.arxiv_2503_11943.pointCloudCountingMeasure`.
* `Papers.arxiv_2503_11943.lidarNodeS`, `Papers.arxiv_2503_11943.lidarNodeL`,
  `Papers.arxiv_2503_11943.lidarNodeR`, `Papers.arxiv_2503_11943.lidarNodeLL`,
  `Papers.arxiv_2503_11943.lidarNodeRL`, `Papers.arxiv_2503_11943.lidarNodeLR`,
  `Papers.arxiv_2503_11943.lidarNodeRR`, `Papers.arxiv_2503_11943.card_nonLeaf_complete_three`.
* `Papers.arxiv_2503_11943.LidarSevenCoeffs`.

## Source correspondence

* `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex` (`arXiv:2503.11943v1`):
  - Section 3: tree combinatorics via `MeasureTheory.DyadicTree` and
    `MeasureTheory.DyadicPartition`.
  - Section 3.2 (`\label{subsec: PCs on lidar}`, lines 337–361, Figure 4): `Point3D`,
    `closedUnitCube3D`, `lidarSphereRadius`, `pointCloudCountingMeasure`, `lidarNode*`, and
    `LidarSevenCoeffs`.

## Formalization Notes

None in this module (line 267's `"scale 2 (3 coefficients.)"` discrepancy is documented in
`Papers/arxiv_2503_11943/DyadicProductFormula.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_11943

open MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. 3D Euclidean Point Clouds, `[0, 1]^3`, and Counting Measure -/

/-- A 3D point $(x, y, z) \in \mathbb{R}^3$ equipped with the canonical Euclidean $L^2$ metric and
Borel measurable structure. -/
abbrev Point3D : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed unit cube $[0, 1]^3 \subset \mathbb{R}^3$ to which the 3D LiDAR point cloud is
normalized in Section 3.2 Step 1. -/
def closedUnitCube3D : Set Point3D :=
  {q : Point3D | ∀ i : Fin 3, q i ∈ Set.Icc (0 : ℝ) 1}

theorem closedUnitCube3D_def :
    closedUnitCube3D = {q : Point3D | ∀ i : Fin 3, q i ∈ Set.Icc (0 : ℝ) 1} := by
  rw [closedUnitCube3D]

@[simp, grind =] theorem mem_closedUnitCube3D {q : Point3D} :
    q ∈ closedUnitCube3D ↔ ∀ i : Fin 3, q i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [closedUnitCube3D_def]; rfl

@[measurability] theorem measurableSet_closedUnitCube3D :
    MeasurableSet closedUnitCube3D := by
  rw [closedUnitCube3D_def]
  have h : {q : Point3D | ∀ i : Fin 3, q i ∈ Set.Icc (0 : ℝ) 1} =
      ⋂ i : Fin 3, {q : Point3D | q i ∈ Set.Icc (0 : ℝ) 1} := by
    ext q; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- The neighborhood ball radius $r = 2$ specified in Section 3.2 Step 2. -/
def lidarSphereRadius : ℝ := 2

theorem lidarSphereRadius_def : lidarSphereRadius = 2 := by
  rw [lidarSphereRadius]

@[simp] theorem lidarSphereRadius_eq : lidarSphereRadius = 2 := by
  rw [lidarSphereRadius_def]

theorem lidarSphereRadius_pos : 0 < lidarSphereRadius := by
  rw [lidarSphereRadius_def]
  norm_num

/-- The finite counting measure $\mu_P = \sum_{q \in P} \delta_q$ of a finite 3D LiDAR point cloud
$P \subset \mathbb{R}^3$. -/
noncomputable def pointCloudCountingMeasure (P : Finset Point3D) : Measure Point3D :=
  ∑ q ∈ P, Measure.dirac q

theorem pointCloudCountingMeasure_def (P : Finset Point3D) :
    pointCloudCountingMeasure P = ∑ q ∈ P, Measure.dirac q := by
  rw [pointCloudCountingMeasure]

instance instIsFiniteMeasurePointCloudCountingMeasure (P : Finset Point3D) :
    IsFiniteMeasure (pointCloudCountingMeasure P) := by
  rw [pointCloudCountingMeasure_def]
  infer_instance

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- For any measurable subset $S \subseteq \mathbb{R}^3$ and decidable membership predicate on $S$,
the counting measure $\mu_P(S)$ equals the number of points of $P$ belonging to $S$. -/
theorem pointCloudCountingMeasure_real_apply (P : Finset Point3D) (S : Set Point3D)
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    (pointCloudCountingMeasure P).real S = ((P.filter (· ∈ S)).card : ℝ) := by
  rw [pointCloudCountingMeasure_def, measureReal_def, finset_sum_measure_apply]
  have hsum :
      (∑ q ∈ P, Measure.dirac q S) = ((P.filter (· ∈ S)).card : ℝ≥0∞) := by
    simp only [Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q ∈ S <;> simp [hq]
  rw [hsum, ENNReal.toReal_natCast]

/-! ### 2. Figure 4 Binary Tree Nodes (`DyadicTree.complete 3`) and 7 Local Coefficients -/

/-- The complete binary tree of depth $3$ has $2^3 - 1 = 7$ internal non-leaf nodes (Figure 4). -/
theorem card_nonLeaf_complete_three :
    Fintype.card (DyadicTree.complete 3).NonLeaf = 7 := by
  rw [DyadicTree.card_nonLeaf_complete]
  norm_num

/-- The complete binary tree of depth $3$ has $2^3 = 8$ octant leaves (Figure 5). -/
theorem card_leaf_complete_three :
    Fintype.card (DyadicTree.complete 3).Leaf = 8 := by
  rw [DyadicTree.card_leaf_complete]
  norm_num

/-- Level-$0$ root non-leaf node $S$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeS : (DyadicTree.complete 3).NonLeaf := .root

/-- Level-$1$ left child non-leaf node $L(S)$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeL : (DyadicTree.complete 3).NonLeaf := .left .root

/-- Level-$1$ right child non-leaf node $R(S)$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeR : (DyadicTree.complete 3).NonLeaf := .right .root

/-- Level-$2$ non-leaf node $L(L(S))$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeLL : (DyadicTree.complete 3).NonLeaf := .left (.left .root)

/-- Level-$2$ non-leaf node $R(L(S))$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeRL : (DyadicTree.complete 3).NonLeaf := .left (.right .root)

/-- Level-$2$ non-leaf node $L(R(S))$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeLR : (DyadicTree.complete 3).NonLeaf := .right (.left .root)

/-- Level-$2$ non-leaf node $R(R(S))$ of the $3$-level LiDAR binary tree (Figure 4). -/
@[expose] def lidarNodeRR : (DyadicTree.complete 3).NonLeaf := .right (.right .root)

theorem lidarNodeS_def : lidarNodeS = .root := rfl
theorem lidarNodeL_def : lidarNodeL = .left .root := rfl
theorem lidarNodeR_def : lidarNodeR = .right .root := rfl
theorem lidarNodeLL_def : lidarNodeLL = .left (.left .root) := rfl
theorem lidarNodeRL_def : lidarNodeRL = .left (.right .root) := rfl
theorem lidarNodeLR_def : lidarNodeLR = .right (.left .root) := rfl
theorem lidarNodeRR_def : lidarNodeRR = .right (.right .root) := rfl

theorem lidarNodeS_toNode : lidarNodeS.toNode = .root := rfl
theorem lidarNodeL_toNode : lidarNodeL.toNode = .left .root := rfl
theorem lidarNodeR_toNode : lidarNodeR.toNode = .right .root := rfl
theorem lidarNodeLL_toNode : lidarNodeLL.toNode = .left (.left .root) := rfl
theorem lidarNodeRL_toNode : lidarNodeRL.toNode = .left (.right .root) := rfl
theorem lidarNodeLR_toNode : lidarNodeLR.toNode = .right (.left .root) := rfl
theorem lidarNodeRR_toNode : lidarNodeRR.toNode = .right (.right .root) := rfl

theorem lidarNodeS_leftChild : lidarNodeS.leftChild = lidarNodeL.toNode := rfl
theorem lidarNodeS_rightChild : lidarNodeS.rightChild = lidarNodeR.toNode := rfl
theorem lidarNodeL_leftChild : lidarNodeL.leftChild = lidarNodeLL.toNode := rfl
theorem lidarNodeL_rightChild : lidarNodeL.rightChild = lidarNodeRL.toNode := rfl
theorem lidarNodeR_leftChild : lidarNodeR.leftChild = lidarNodeLR.toNode := rfl
theorem lidarNodeR_rightChild : lidarNodeR.rightChild = lidarNodeRR.toNode := rfl

/-- Exhaustive case principle over the $7$ internal nodes of `DyadicTree.complete 3`. -/
theorem forall_nonLeaf_complete_three {P : (DyadicTree.complete 3).NonLeaf → Prop}
    (hS : P lidarNodeS) (hL : P lidarNodeL) (hR : P lidarNodeR)
    (hLL : P lidarNodeLL) (hRL : P lidarNodeRL) (hLR : P lidarNodeLR) (hRR : P lidarNodeRR) :
    ∀ s : (DyadicTree.complete 3).NonLeaf, P s
  | .root => hS
  | .left .root => hL
  | .right .root => hR
  | .left (.left .root) => hLL
  | .left (.right .root) => hRL
  | .right (.left .root) => hLR
  | .right (.right .root) => hRR
  | .left (.left (.left s)) => by cases s
  | .left (.left (.right s)) => by cases s
  | .left (.right (.left s)) => by cases s
  | .left (.right (.right s)) => by cases s
  | .right (.left (.left s)) => by cases s
  | .right (.left (.right s)) => by cases s
  | .right (.right (.left s)) => by cases s
  | .right (.right (.right s)) => by cases s

/-- The $7$ local product coefficients $(a_S, a_{L(S)}, a_{R(S)}, a_{L(L(S))}, a_{R(L(S))},
a_{L(R(S))}, a_{R(R(S))})$ computed at a 3D LiDAR point $p_i = (x_i, y_i, z_i)$ across levels
$0$, $1$, and $2$ of the axis-sliced neighborhood sphere $S_i$ (Section 3.2 Steps 2–4 and
Figures 4–5). -/
@[ext] structure LidarSevenCoeffs where
  /-- Level $0$ ($x$-axis slice): $a_{S_i}$. -/
  aS : ℝ
  /-- Level $1$ ($y$-axis slice on left $x$-half): $a_{L(S_i)}$. -/
  aL : ℝ
  /-- Level $1$ ($y$-axis slice on right $x$-half): $a_{R(S_i)}$. -/
  aR : ℝ
  /-- Level $2$ ($z$-axis slice on $L(L(S_i))$): $a_{L(L(S_i))}$. -/
  aLL : ℝ
  /-- Level $2$ ($z$-axis slice on $R(L(S_i))$): $a_{R(L(S_i))}$. -/
  aRL : ℝ
  /-- Level $2$ ($z$-axis slice on $L(R(S_i))$): $a_{L(R(S_i))}$. -/
  aLR : ℝ
  /-- Level $2$ ($z$-axis slice on $R(R(S_i))$): $a_{R(R(S_i))}$. -/
  aRR : ℝ

/-- View of `LidarSevenCoeffs` as a $7$-dimensional real vector
$(a_S, a_{L(S)}, a_{R(S)}, a_{LL(S)}, a_{RL(S)}, a_{LR(S)}, a_{RR(S)}) \in \mathbb{R}^7$. -/
def LidarSevenCoeffs.toVec (c : LidarSevenCoeffs) : Fin 7 → ℝ :=
  ![c.aS, c.aL, c.aR, c.aLL, c.aRL, c.aLR, c.aRR]

theorem LidarSevenCoeffs.toVec_def (c : LidarSevenCoeffs) :
    c.toVec = ![c.aS, c.aL, c.aR, c.aLL, c.aRL, c.aLR, c.aRR] := by
  rw [LidarSevenCoeffs.toVec]

@[simp] theorem LidarSevenCoeffs.toVec_zero (c : LidarSevenCoeffs) : c.toVec 0 = c.aS := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_one (c : LidarSevenCoeffs) : c.toVec 1 = c.aL := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_two (c : LidarSevenCoeffs) : c.toVec 2 = c.aR := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_three (c : LidarSevenCoeffs) : c.toVec 3 = c.aLL := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_four (c : LidarSevenCoeffs) : c.toVec 4 = c.aRL := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_five (c : LidarSevenCoeffs) : c.toVec 5 = c.aLR := by
  rw [c.toVec_def]; rfl
@[simp] theorem LidarSevenCoeffs.toVec_six (c : LidarSevenCoeffs) : c.toVec 6 = c.aRR := by
  rw [c.toVec_def]; rfl

end Papers.arxiv_2503_11943
