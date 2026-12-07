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

public import Papers.arxiv_2503_11943.DyadicProductFormula
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing Product Coefficients on 3D LiDAR Point Clouds

Formalization of Section 3.2 (`\label{subsec: PCs on lidar}`, lines 321–361, Figures 4–5) of
`arXiv:2503.11943v1`:
* **Step 1 (unit-cube normalization & radius-$2$ coverage)**: coordinatewise min-max normalization
  `minMaxNormalizeCloud` maps any non-empty finite 3D LiDAR point cloud $P \subset \mathbb{R}^3$
  into the closed unit cube $[0, 1]^3$ (`closedUnitCube3D`). Since
  $\mathrm{diam}([0, 1]^3) \le \sqrt{3} < 2$, every normalized point cloud lies completely inside
  the radius-$2$ sphere $S_i = \overline{B}(p_i, 2)$ centered at any $p_i \in [0, 1]^3$.
* **Steps 2–4 (axis-sliced $3$-level sphere & canonical normalized Lebesgue measure)**: for each
  point $p \in \mathbb{R}^3$ and $r > 0$, slicing $S_i = \overline{B}(p, r)$ along the $x$-axis at
  level $0$, the $y$-axis at level $1$, and the $z$-axis at level $2$ yields a depth-$3$
  `MeasureTheory.DyadicPartition Point3D (DyadicTree.complete 3)` (`lidarDyadicPartition`) whose
  naive dyadic measure `lidarBallNaiveMeasure p r` is the normalized 3D Lebesgue volume
  $(\mathrm{vol}(\overline{B}(p, r)))^{-1} \mathrm{vol}|_{\overline{B}(p, r)}$. Halving at every
  split is proved via orthogonal coordinate-reflection isometries and hyperplane null-sets.
* **Counting formulas, $10$-dimensional feature vector, & Lemma 1 specialization**: explicit
  point-count expressions for all $7$ local product coefficients (`computeLidarSevenCoeffs`), the
  $10$-dimensional augmented feature vector $(x_i, y_i, z_i, a_1, \dots, a_7) \in \mathbb{R}^{10}$,
  specialization of Lemma 1 both nodewise and on the full generated $\sigma$-algebra $\sigma(B)$,
  and a non-degenerate concrete 3D point-cloud witness.

## Main declarations

* `Papers.arxiv_2503_11943.minMaxNormalizePoint`,
  `Papers.arxiv_2503_11943.minMaxNormalizeCloud`,
  `Papers.arxiv_2503_11943.dist_le_sqrt_three_of_mem_closedUnitCube3D`,
  `Papers.arxiv_2503_11943.closedUnitCube3D_subset_lidarSphere`.
* `Papers.arxiv_2503_11943.lidarSphere`, `Papers.arxiv_2503_11943.axisLeftHalf`,
  `Papers.arxiv_2503_11943.axisRightHalf`, `Papers.arxiv_2503_11943.lidarNodeSet`,
  `Papers.arxiv_2503_11943.lidarBallNaiveMeasure`,
  `Papers.arxiv_2503_11943.lidarDyadicPartition`.
* `Papers.arxiv_2503_11943.computeLidarSevenCoeffs`,
  `Papers.arxiv_2503_11943.lidarAugmentedFeatureVec`,
  `Papers.arxiv_2503_11943.lidar_seven_coeffs_mem_Icc`,
  `Papers.arxiv_2503_11943.lidar_octant_counts_product_formula`,
  `Papers.arxiv_2503_11943.lidar_sigmaAlgebra_product_formula_of_subset`,
  `Papers.arxiv_2503_11943.exists_nontrivial_lidar_pointCloud_witness`.

## Source correspondence

* `IntegratingProductCoefficientsforImproved3DLiDARDataClassificationL.tex`
  (`arXiv:2503.11943v1`, lines 321–361, Figures 4–5):
  - Step 1 (line 337): `minMaxNormalizePoint`, `minMaxNormalizeCloud`,
    `minMaxNormalizeCloud_subset_closedUnitCube3D`, `closedUnitCube3D_subset_lidarSphere`.
  - Steps 2–4 & Figures 4–5 (lines 339–361): `lidarSphere`, `lidarNodeSet`,
    `lidarBallNaiveMeasure`, `lidarDyadicPartition`, `computeLidarSevenCoeffs`,
    `computeLidarSevenCoeffs_aS_eq`, ..., `computeLidarSevenCoeffs_aRR_eq`,
    `lidarAugmentedFeatureVec`, `lidar_seven_coeffs_mem_Icc`,
    `lidar_octant_counts_product_formula`, `lidar_sigmaAlgebra_product_formula_of_subset`.

## Formalization Notes

None (we adopt the standard half-open convention $q_c < p_c$ for left sections and $p_c \le q_c$
for right sections so boundary points such as the center $p_i$ itself are uniquely assigned).
-/

public section

namespace Papers.arxiv_2503_11943

open MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Unit-Cube Normalization (Step 1) and Sphere Radius-2 Coverage -/

/-- Minimum value along coordinate `c : Fin 3` across a non-empty 3D point cloud `P`. -/
noncomputable def coordMin (P : Finset Point3D) (hP : P.Nonempty) (c : Fin 3) : ℝ :=
  (P.image (fun q : Point3D ↦ q c)).min' (hP.image _)

/-- Maximum value along coordinate `c : Fin 3` across a non-empty 3D point cloud `P`. -/
noncomputable def coordMax (P : Finset Point3D) (hP : P.Nonempty) (c : Fin 3) : ℝ :=
  (P.image (fun q : Point3D ↦ q c)).max' (hP.image _)

theorem coordMin_le {P : Finset Point3D} (hP : P.Nonempty) {q : Point3D} (hq : q ∈ P)
    (c : Fin 3) : coordMin P hP c ≤ q c := by
  rw [coordMin]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)

theorem le_coordMax {P : Finset Point3D} (hP : P.Nonempty) {q : Point3D} (hq : q ∈ P)
    (c : Fin 3) : q c ≤ coordMax P hP c := by
  rw [coordMax]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun x : Point3D ↦ x c) hq)

theorem coordMin_le_coordMax (P : Finset Point3D) (hP : P.Nonempty) (c : Fin 3) :
    coordMin P hP c ≤ coordMax P hP c := by
  have ⟨q, hq⟩ := hP
  exact (coordMin_le hP hq c).trans (le_coordMax hP hq c)

/-- Coordinatewise min-max normalization of a 3D point `q` relative to a non-empty point cloud `P`,
mapping `P` into the closed unit cube $[0, 1]^3$ (`closedUnitCube3D`). Degenerate constant
coordinates (`coordMax = coordMin`) map to `0`. -/
noncomputable def minMaxNormalizePoint (P : Finset Point3D) (hP : P.Nonempty)
    (q : Point3D) : Point3D :=
  WithLp.toLp 2 fun c : Fin 3 ↦
    if coordMax P hP c = coordMin P hP c then 0
    else (q c - coordMin P hP c) / (coordMax P hP c - coordMin P hP c)

theorem minMaxNormalizePoint_apply (P : Finset Point3D) (hP : P.Nonempty) (q : Point3D)
    (c : Fin 3) :
    minMaxNormalizePoint P hP q c =
      if coordMax P hP c = coordMin P hP c then 0
      else (q c - coordMin P hP c) / (coordMax P hP c - coordMin P hP c) := by
  rw [minMaxNormalizePoint]

/-- Min-max normalized 3D point cloud fitting inside the closed unit cube $[0, 1]^3$. -/
noncomputable def minMaxNormalizeCloud (P : Finset Point3D) (hP : P.Nonempty) :
    Finset Point3D :=
  P.image (minMaxNormalizePoint P hP)

theorem minMaxNormalizePoint_mem_closedUnitCube3D {P : Finset Point3D} (hP : P.Nonempty)
    {q : Point3D} (hq : q ∈ P) :
    minMaxNormalizePoint P hP q ∈ closedUnitCube3D := by
  rw [mem_closedUnitCube3D]
  intro c
  rw [minMaxNormalizePoint_apply]
  split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hmin := coordMin_le hP hq c
    have hmax := le_coordMax hP hq c
    have hlt : coordMin P hP c < coordMax P hP c :=
      lt_of_le_of_ne (coordMin_le_coordMax P hP c) (Ne.symm heq)
    have hden : 0 < coordMax P hP c - coordMin P hP c := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hmin) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right hmax _)⟩

theorem minMaxNormalizeCloud_subset_closedUnitCube3D (P : Finset Point3D) (hP : P.Nonempty) :
    (minMaxNormalizeCloud P hP : Set Point3D) ⊆ closedUnitCube3D := by
  intro q hq
  rw [Finset.mem_coe, minMaxNormalizeCloud, Finset.mem_image] at hq
  rcases hq with ⟨q₀, hq₀, rfl⟩
  exact minMaxNormalizePoint_mem_closedUnitCube3D hP hq₀

/-- The neighborhood ball/sphere $S_i = \overline{B}(p, r) \subset \mathbb{R}^3$ of radius $r$
centered at $p = (x_i, y_i, z_i)$. -/
noncomputable def lidarSphere (p : Point3D) (r : ℝ) : Set Point3D :=
  Metric.closedBall p r

theorem lidarSphere_def (p : Point3D) (r : ℝ) : lidarSphere p r = Metric.closedBall p r := by
  rw [lidarSphere]

@[measurability] theorem measurableSet_lidarSphere (p : Point3D) (r : ℝ) :
    MeasurableSet (lidarSphere p r) := by
  rw [lidarSphere_def]; exact measurableSet_closedBall

/-- Any two points in the closed unit cube $[0, 1]^3$ have Euclidean distance at most $\sqrt{3}$. -/
theorem dist_le_sqrt_three_of_mem_closedUnitCube3D {p q : Point3D}
    (hp : p ∈ closedUnitCube3D) (hq : q ∈ closedUnitCube3D) :
    dist p q ≤ √3 := by
  rw [mem_closedUnitCube3D] at hp hq
  have hsq : dist p q ^ 2 ≤ 3 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ i : Fin 3, dist (p i) (q i) ^ 2 ≤ 1 := fun i ↦ by
      have habs : |p i - q i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hp i).1, (hq i).2], by linarith [(hp i).2, (hq i).1]⟩
      rw [Real.dist_eq]
      nlinarith [abs_nonneg (p i - q i)]
    calc ∑ i : Fin 3, dist (p i) (q i) ^ 2
        ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 3 := by norm_num
  calc dist p q = √(dist p q ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √3 := Real.sqrt_le_sqrt hsq

/-- $\sqrt{3} < 2 = \mathrm{lidarSphereRadius}$. -/
theorem sqrt_three_lt_lidarSphereRadius : √3 < lidarSphereRadius := by
  rw [lidarSphereRadius_def]
  have h : (3 : ℝ) < 2 ^ 2 := by norm_num
  calc √3 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Every point of $[0, 1]^3$ lies strictly inside the radius-$2$ neighborhood ball centered at any
point $p \in [0, 1]^3$. -/
theorem closedUnitCube3D_subset_lidarSphere {p : Point3D} (hp : p ∈ closedUnitCube3D) :
    closedUnitCube3D ⊆ lidarSphere p lidarSphereRadius := fun q hq ↦ by
  rw [lidarSphere_def, Metric.mem_closedBall, dist_comm]
  exact (dist_le_sqrt_three_of_mem_closedUnitCube3D hp hq).trans
    sqrt_three_lt_lidarSphereRadius.le

/-- Any min-max normalized 3D point cloud is contained in the radius-$2$ sphere centered at any of
its points. -/
theorem minMaxNormalizeCloud_subset_lidarSphere (P : Finset Point3D) (hP : P.Nonempty)
    {p : Point3D} (hp : p ∈ minMaxNormalizeCloud P hP) :
    (minMaxNormalizeCloud P hP : Set Point3D) ⊆ lidarSphere p lidarSphereRadius :=
  (minMaxNormalizeCloud_subset_closedUnitCube3D P hP).trans
    (closedUnitCube3D_subset_lidarSphere
      (minMaxNormalizeCloud_subset_closedUnitCube3D P hP hp))

/-! ### 2. Axis Half-Spaces, Depth-3 Tree Node Sets, and Reflection Symmetry -/

/-- The left coordinate half-space $\{q \in \mathbb{R}^3 \mid q_c < p_c\}$ along axis
$c \in \{0, 1, 2\}$ ($x$-, $y$-, or $z$-axis) through the center point $p$. -/
def axisLeftHalf (p : Point3D) (c : Fin 3) : Set Point3D :=
  {q : Point3D | q c < p c}

/-- The right coordinate half-space $\{q \in \mathbb{R}^3 \mid p_c \le q_c\}$ along axis
$c \in \{0, 1, 2\}$ ($x$-, $y$-, or $z$-axis) through the center point $p$. -/
def axisRightHalf (p : Point3D) (c : Fin 3) : Set Point3D :=
  {q : Point3D | p c ≤ q c}

theorem axisLeftHalf_def (p : Point3D) (c : Fin 3) :
    axisLeftHalf p c = {q : Point3D | q c < p c} := by rw [axisLeftHalf]

theorem axisRightHalf_def (p : Point3D) (c : Fin 3) :
    axisRightHalf p c = {q : Point3D | p c ≤ q c} := by rw [axisRightHalf]

@[simp, grind =] theorem mem_axisLeftHalf {p q : Point3D} {c : Fin 3} :
    q ∈ axisLeftHalf p c ↔ q c < p c := by
  rw [axisLeftHalf_def]; rfl

@[simp, grind =] theorem mem_axisRightHalf {p q : Point3D} {c : Fin 3} :
    q ∈ axisRightHalf p c ↔ p c ≤ q c := by
  rw [axisRightHalf_def]; rfl

/-- The coordinate half-space along axis $c$ selected by a branch bit $b \in \mathrm{Bool}$
(`false` for $q_c < p_c$, `true` for $p_c \le q_c$). -/
def axisBranchHalf (p : Point3D) (c : Fin 3) (b : Bool) : Set Point3D :=
  if b then axisRightHalf p c else axisLeftHalf p c

theorem axisBranchHalf_def (p : Point3D) (c : Fin 3) (b : Bool) :
    axisBranchHalf p c b = if b then axisRightHalf p c else axisLeftHalf p c := by
  rw [axisBranchHalf]

@[simp] theorem axisBranchHalf_false (p : Point3D) (c : Fin 3) :
    axisBranchHalf p c false = axisLeftHalf p c := by
  simp [axisBranchHalf_def]

@[simp] theorem axisBranchHalf_true (p : Point3D) (c : Fin 3) :
    axisBranchHalf p c true = axisRightHalf p c := by
  simp [axisBranchHalf_def]

@[measurability] theorem measurableSet_axisLeftHalf (p : Point3D) (c : Fin 3) :
    MeasurableSet (axisLeftHalf p c) := by
  rw [axisLeftHalf_def]
  exact measurableSet_lt (EuclideanSpace.proj c).continuous.measurable measurable_const

@[measurability] theorem measurableSet_axisRightHalf (p : Point3D) (c : Fin 3) :
    MeasurableSet (axisRightHalf p c) := by
  rw [axisRightHalf_def]
  exact measurableSet_le measurable_const (EuclideanSpace.proj c).continuous.measurable

@[measurability] theorem measurableSet_axisBranchHalf (p : Point3D) (c : Fin 3) (b : Bool) :
    MeasurableSet (axisBranchHalf p c b) := by
  cases b
  · exact measurableSet_axisLeftHalf p c
  · exact measurableSet_axisRightHalf p c

theorem disjoint_axisLeftHalf_axisRightHalf (p : Point3D) (c : Fin 3) :
    Disjoint (axisLeftHalf p c) (axisRightHalf p c) :=
  Set.disjoint_left.2 fun _ hL hR ↦ not_le_of_gt (mem_axisLeftHalf.mp hL) (mem_axisRightHalf.mp hR)

theorem axisLeftHalf_union_axisRightHalf (p : Point3D) (c : Fin 3) :
    axisLeftHalf p c ∪ axisRightHalf p c = Set.univ := by
  ext q
  simp only [Set.mem_union, mem_axisLeftHalf, mem_axisRightHalf, Set.mem_univ, iff_true]
  exact lt_or_ge (q c) (p c)

/-- Coordinate axis $d \bmod 3$ ($0$ for $x$, $1$ for $y$, $2$ for $z$) sliced at tree depth $d$. -/
@[expose] def lidarAxis (d : ℕ) : Fin 3 := ⟨d % 3, Nat.mod_lt d (by decide)⟩

theorem lidarAxis_zero : lidarAxis 0 = 0 := rfl
theorem lidarAxis_one : lidarAxis 1 = 1 := rfl
theorem lidarAxis_two : lidarAxis 2 = 2 := rfl

private def axisSliceNodeSet (p : Point3D) :
    {t : DyadicTree} → ℕ → Set Point3D → t.Node → Set Point3D
  | _, _, S, .root => S
  | .node _ _, d, S, .left u =>
      axisSliceNodeSet p (d + 1) (S ∩ axisLeftHalf p (lidarAxis d)) u
  | .node _ _, d, S, .right u =>
      axisSliceNodeSet p (d + 1) (S ∩ axisRightHalf p (lidarAxis d)) u

private def axisOfNonLeaf : {t : DyadicTree} → ℕ → t.NonLeaf → Fin 3
  | .node _ _, d, .root => lidarAxis d
  | .node _ _, d, .left s => axisOfNonLeaf (d + 1) s
  | .node _ _, d, .right s => axisOfNonLeaf (d + 1) s

/-- The subset of the sphere $S_i = \overline{B}(p, r)$ assigned to each node
$u \in (\mathrm{DyadicTree.complete}\ 3).\mathrm{Node}$ in the $3$-level axis-sliced binary
tree: depth $0$ slices along $x$ ($0$), depth $1$ along $y$ ($1$), and depth $2$ along $z$ ($2$). -/
noncomputable def lidarNodeSet (p : Point3D) (r : ℝ)
    (u : (DyadicTree.complete 3).Node) : Set Point3D :=
  axisSliceNodeSet p 0 (lidarSphere p r) u

private lemma measurableSet_axisSliceNodeSet (p : Point3D) :
    ∀ {t : DyadicTree} (d : ℕ) {S : Set Point3D} (_hS : MeasurableSet S) (u : t.Node),
      MeasurableSet (axisSliceNodeSet p d S u)
  | _, _, _, hS, .root => hS
  | .node _ _, d, _, hS, .left u =>
      measurableSet_axisSliceNodeSet p (d + 1) (hS.inter (measurableSet_axisLeftHalf p _)) u
  | .node _ _, d, _, hS, .right u =>
      measurableSet_axisSliceNodeSet p (d + 1) (hS.inter (measurableSet_axisRightHalf p _)) u

@[measurability] theorem measurableSet_lidarNodeSet (p : Point3D) (r : ℝ)
    (u : (DyadicTree.complete 3).Node) :
    MeasurableSet (lidarNodeSet p r u) :=
  measurableSet_axisSliceNodeSet p 0 (measurableSet_lidarSphere p r) u

@[simp] theorem lidarNodeSet_root (p : Point3D) (r : ℝ) :
    lidarNodeSet p r .root = lidarSphere p r := by
  rw [lidarNodeSet, axisSliceNodeSet]

private lemma axisSliceNodeSet_leftChild (p : Point3D) :
    ∀ {t : DyadicTree} (d : ℕ) (S : Set Point3D) (s : t.NonLeaf),
      axisSliceNodeSet p d S s.leftChild =
        axisSliceNodeSet p d S s.toNode ∩ axisLeftHalf p (axisOfNonLeaf d s)
  | .node _ _, _, _, .root => rfl
  | .node _ _, d, S, .left s =>
      axisSliceNodeSet_leftChild p (d + 1) (S ∩ axisLeftHalf p (lidarAxis d)) s
  | .node _ _, d, S, .right s =>
      axisSliceNodeSet_leftChild p (d + 1) (S ∩ axisRightHalf p (lidarAxis d)) s

private lemma axisSliceNodeSet_rightChild (p : Point3D) :
    ∀ {t : DyadicTree} (d : ℕ) (S : Set Point3D) (s : t.NonLeaf),
      axisSliceNodeSet p d S s.rightChild =
        axisSliceNodeSet p d S s.toNode ∩ axisRightHalf p (axisOfNonLeaf d s)
  | .node _ _, _, _, .root => rfl
  | .node _ _, d, S, .left s =>
      axisSliceNodeSet_rightChild p (d + 1) (S ∩ axisLeftHalf p (lidarAxis d)) s
  | .node _ _, d, S, .right s =>
      axisSliceNodeSet_rightChild p (d + 1) (S ∩ axisRightHalf p (lidarAxis d)) s

theorem disjoint_lidarNodeSet_children (p : Point3D) (r : ℝ)
    (s : (DyadicTree.complete 3).NonLeaf) :
    Disjoint (lidarNodeSet p r s.leftChild) (lidarNodeSet p r s.rightChild) := by
  rw [lidarNodeSet, lidarNodeSet, axisSliceNodeSet_leftChild, axisSliceNodeSet_rightChild]
  exact (disjoint_axisLeftHalf_axisRightHalf p _).mono
    Set.inter_subset_right Set.inter_subset_right

theorem lidarNodeSet_toNode_eq_union (p : Point3D) (r : ℝ)
    (s : (DyadicTree.complete 3).NonLeaf) :
    lidarNodeSet p r s.toNode =
      lidarNodeSet p r s.leftChild ∪ lidarNodeSet p r s.rightChild := by
  rw [lidarNodeSet, lidarNodeSet, lidarNodeSet, axisSliceNodeSet_leftChild,
    axisSliceNodeSet_rightChild, ← Set.inter_union_distrib_left,
    axisLeftHalf_union_axisRightHalf, Set.inter_univ]

theorem lidarNodeSet_lidarNodeS (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeS.toNode = lidarSphere p r := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeL (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeL.toNode = lidarSphere p r ∩ axisLeftHalf p 0 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeR (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeR.toNode = lidarSphere p r ∩ axisRightHalf p 0 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLL (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLL.toNode =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRL (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRL.toNode =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLR (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLR.toNode =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRR (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRR.toNode =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLL_leftChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLL.leftChild =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLL_rightChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLL.rightChild =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRL_leftChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRL.leftChild =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRL_rightChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRL.rightChild =
      lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLR_leftChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLR.leftChild =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeLR_rightChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeLR.rightChild =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRR_leftChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRR.leftChild =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2 := by
  rw [lidarNodeSet]; rfl

theorem lidarNodeSet_lidarNodeRR_rightChild (p : Point3D) (r : ℝ) :
    lidarNodeSet p r lidarNodeRR.rightChild =
      lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2 := by
  rw [lidarNodeSet]; rfl

/-! ### 3. Coordinate Reflection Isometries, Hyperplanes, and Normalized Ball Measure -/

private noncomputable def coordFlip (c : Fin 3) : Point3D ≃ₗᵢ[ℝ] Point3D where
  toFun q := WithLp.toLp 2 fun i ↦ if i = c then -q i else q i
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun q := WithLp.toLp 2 fun i ↦ if i = c then -q i else q i
  left_inv q := by
    ext i
    simp only
    split_ifs <;> simp
  right_inv q := by
    ext i
    simp only
    split_ifs <;> simp
  norm_map' q := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i = c then -q i else q i‖ ^ 2 = ‖q i‖ ^ 2
    split_ifs <;> simp [norm_neg]

private noncomputable def coordReflect (p : Point3D) (c : Fin 3) (q : Point3D) : Point3D :=
  p + coordFlip c (q - p)

private lemma coordReflect_apply (p : Point3D) (c : Fin 3) (q : Point3D) (i : Fin 3) :
    coordReflect p c q i = if i = c then 2 * p c - q c else q i := by
  simp only [coordReflect, PiLp.add_apply]
  change p i + (if i = c then -(q i - p i) else q i - p i) = _
  split_ifs with h
  · subst h; ring
  · ring

private lemma coordReflect_involutive (p : Point3D) (c : Fin 3) (q : Point3D) :
    coordReflect p c (coordReflect p c q) = q := by
  ext i
  by_cases h : i = c
  · subst h
    simp [coordReflect_apply]
  · simp [coordReflect_apply, h]

private lemma preimage_coordReflect_closedBall (p : Point3D) (r : ℝ) (c : Fin 3) :
    coordReflect p c ⁻¹' Metric.closedBall p r = Metric.closedBall p r := by
  ext q
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  have hsub : coordReflect p c q - p = coordFlip c (q - p) := by
    simp [coordReflect]
  rw [hsub, (coordFlip c).norm_map]

private lemma preimage_coordReflect_axisLeftHalf (p : Point3D) (c : Fin 3) :
    coordReflect p c ⁻¹' axisLeftHalf p c = {q : Point3D | p c < q c} := by
  ext q
  simp only [Set.mem_preimage, mem_axisLeftHalf, coordReflect_apply, ↓reduceIte,
    Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma preimage_coordReflect_axisLeftHalf_of_ne (p : Point3D) {c j : Fin 3} (h : j ≠ c) :
    coordReflect p c ⁻¹' axisLeftHalf p j = axisLeftHalf p j := by
  ext q
  simp only [Set.mem_preimage, mem_axisLeftHalf, coordReflect_apply]
  split_ifs with hjc
  · exact absurd hjc h
  · rfl

private lemma preimage_coordReflect_axisRightHalf_of_ne (p : Point3D) {c j : Fin 3} (h : j ≠ c) :
    coordReflect p c ⁻¹' axisRightHalf p j = axisRightHalf p j := by
  ext q
  simp only [Set.mem_preimage, mem_axisRightHalf, coordReflect_apply]
  split_ifs with hjc
  · exact absurd hjc h
  · rfl

private lemma measurePreserving_coordReflect (p : Point3D) (c : Fin 3) :
    MeasurePreserving (coordReflect p c) volume volume := by
  have h1 : MeasurePreserving (fun q : Point3D ↦ q + (-p)) volume volume :=
    MeasureTheory.measurePreserving_add_right volume (-p)
  have h2 : MeasurePreserving (coordFlip c) volume volume :=
    (coordFlip c).measurePreserving
  have h3 : MeasurePreserving (fun w : Point3D ↦ p + w) volume volume :=
    MeasureTheory.measurePreserving_add_left volume p
  have hcomp :
      ((fun w : Point3D ↦ p + w) ∘ ⇑(coordFlip c) ∘ fun q : Point3D ↦ q + (-p)) =
        coordReflect p c := by
    funext q; simp [coordReflect, sub_eq_add_neg]
  exact hcomp ▸ h3.comp (h2.comp h1)

private lemma volume_hyperplane_eq_zero (p : Point3D) (c : Fin 3) :
    volume {q : Point3D | q c = p c} = 0 := by
  let f : Point3D →ₗ[ℝ] ℝ := (EuclideanSpace.proj c : Point3D →L[ℝ] ℝ).toLinearMap
  let K : Submodule ℝ Point3D := LinearMap.ker f
  have hf : ∀ q : Point3D, f q = q c := fun _ ↦ rfl
  have hne : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single c (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    dsimp only [K] at hmem
    rw [LinearMap.mem_ker, hf] at hmem
    simp at hmem
  have hK0 : volume (K : Set Point3D) = 0 :=
    Measure.addHaar_submodule volume K hne
  have hKmeas : MeasurableSet (K : Set Point3D) := by
    have hKeq : (K : Set Point3D) = (EuclideanSpace.proj c) ⁻¹' {0} := by
      ext q
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff,
        K, hf]
      exact Iff.rfl
    rw [hKeq]
    exact (isClosed_singleton.preimage (EuclideanSpace.proj c).continuous).measurableSet
  have hsub : {q : Point3D | q c = p c} = (fun q : Point3D ↦ q + (-p)) ⁻¹' (K : Set Point3D) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hf,
      PiLp.add_apply, PiLp.neg_apply, K]
    rw [← sub_eq_add_neg, sub_eq_zero]
  rw [hsub, (MeasureTheory.measurePreserving_add_right volume (-p)).measure_preimage
    hKmeas.nullMeasurableSet, hK0]

private lemma volume_halving_of_reflect_invariant {A : Set Point3D} (hAmeas : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {p : Point3D} {c : Fin 3}
    (hinv : coordReflect p c ⁻¹' A = A) :
    volume.real (A ∩ axisLeftHalf p c) = (1 / 2 : ℝ) * volume.real A ∧
    volume.real (A ∩ axisRightHalf p c) = (1 / 2 : ℝ) * volume.real A := by
  have hL_eq_gt : volume (A ∩ axisLeftHalf p c) = volume (A ∩ {q : Point3D | p c < q c}) := by
    have hpre : coordReflect p c ⁻¹' (A ∩ axisLeftHalf p c) = A ∩ {q : Point3D | p c < q c} := by
      rw [Set.preimage_inter, hinv, preimage_coordReflect_axisLeftHalf]
    rw [← hpre, (measurePreserving_coordReflect p c).measure_preimage
      ((hAmeas.inter (measurableSet_axisLeftHalf p c)).nullMeasurableSet)]
  have hR_eq_gt : volume (A ∩ axisRightHalf p c) = volume (A ∩ {q : Point3D | p c < q c}) := by
    have hR_split : A ∩ axisRightHalf p c =
        (A ∩ {q : Point3D | p c < q c}) ∪ (A ∩ {q : Point3D | q c = p c}) := by
      ext q
      simp only [Set.mem_inter_iff, mem_axisRightHalf, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hqA, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hqA, hlt⟩
        · exact Or.inr ⟨hqA, heq.symm⟩
      · rintro (⟨hqA, hlt⟩ | ⟨hqA, heq⟩)
        · exact ⟨hqA, hlt.le⟩
        · exact ⟨hqA, heq.ge⟩
    have hdisj : Disjoint (A ∩ {q : Point3D | p c < q c}) (A ∩ {q : Point3D | q c = p c}) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.ne' h2.2
    have hmeas_eq : MeasurableSet (A ∩ {q : Point3D | q c = p c}) :=
      hAmeas.inter
        (measurableSet_eq_fun (EuclideanSpace.proj c).continuous.measurable measurable_const)
    have hnull : volume (A ∩ {q : Point3D | q c = p c}) = 0 :=
      measure_mono_null Set.inter_subset_right (volume_hyperplane_eq_zero p c)
    rw [hR_split, measure_union hdisj hmeas_eq, hnull, add_zero]
  have hLR : volume.real (A ∩ axisLeftHalf p c) = volume.real (A ∩ axisRightHalf p c) := by
    simp only [measureReal_def, hL_eq_gt, hR_eq_gt]
  have hsum : volume.real A =
      volume.real (A ∩ axisLeftHalf p c) + volume.real (A ∩ axisRightHalf p c) := by
    have hA_split : A = (A ∩ axisLeftHalf p c) ∪ (A ∩ axisRightHalf p c) := by
      rw [← Set.inter_union_distrib_left, axisLeftHalf_union_axisRightHalf, Set.inter_univ]
    have hdisj : Disjoint (A ∩ axisLeftHalf p c) (A ∩ axisRightHalf p c) :=
      (disjoint_axisLeftHalf_axisRightHalf p c).mono
        Set.inter_subset_right Set.inter_subset_right
    have hLfin : volume (A ∩ axisLeftHalf p c) ≠ ⊤ :=
      ne_top_of_le_ne_top hAfin (measure_mono Set.inter_subset_left)
    have hRfin : volume (A ∩ axisRightHalf p c) ≠ ⊤ :=
      ne_top_of_le_ne_top hAfin (measure_mono Set.inter_subset_left)
    conv_lhs => rw [hA_split]
    exact measureReal_union hdisj (hAmeas.inter (measurableSet_axisRightHalf p c)) hLfin hRfin
  constructor <;> linarith

/-- The canonical normalized 3D Lebesgue measure
$dy = (\mathrm{vol}(\overline{B}(p, r)))^{-1} \, \mathrm{vol}|_{\overline{B}(p, r)}$ on the
neighborhood sphere $S_i = \overline{B}(p, r) \subset \mathbb{R}^3$. -/
noncomputable def lidarBallNaiveMeasure (p : Point3D) (r : ℝ) : Measure Point3D :=
  (volume (Metric.closedBall p r))⁻¹ • volume.restrict (Metric.closedBall p r)

theorem lidarBallNaiveMeasure_def (p : Point3D) (r : ℝ) :
    lidarBallNaiveMeasure p r =
      (volume (Metric.closedBall p r))⁻¹ • volume.restrict (Metric.closedBall p r) := by
  rw [lidarBallNaiveMeasure]

theorem volume_closedBall_pos_and_ne_top (p : Point3D) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.closedBall p r) ∧ volume (Metric.closedBall p r) ≠ ⊤ :=
  ⟨Metric.measure_closedBall_pos volume p hr,
    (MeasureTheory.measure_closedBall_lt_top (μ := volume)).ne⟩

instance instIsFiniteMeasureLidarBallNaiveMeasure (p : Point3D) (r : ℝ) :
    IsFiniteMeasure (lidarBallNaiveMeasure p r) := by
  constructor
  rw [lidarBallNaiveMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  by_cases h0 : volume (Metric.closedBall p r) = 0
  · simp [h0]
  · have hlt : volume (Metric.closedBall p r) < ⊤ :=
      MeasureTheory.measure_closedBall_lt_top (μ := volume)
    rw [ENNReal.inv_mul_cancel h0 hlt.ne]
    exact ENNReal.one_lt_top

private lemma lidarAxis_ne_axisOfNonLeaf_complete :
    ∀ (n d : ℕ) (s : (DyadicTree.complete n).NonLeaf),
      d + n ≤ 3 → ∀ i < d, lidarAxis i ≠ axisOfNonLeaf d s
  | 0, _, s, _, _, _ => by cases s
  | n + 1, d, .root, hn, i, hi => by
    change lidarAxis i ≠ lidarAxis d
    intro heq
    have hi3 : i < 3 := by omega
    have hd3 : d < 3 := by omega
    have hmod := congrArg Fin.val heq
    simp only [lidarAxis, Nat.mod_eq_of_lt hi3, Nat.mod_eq_of_lt hd3] at hmod
    omega
  | n + 1, d, .left s, hn, i, hi =>
    lidarAxis_ne_axisOfNonLeaf_complete n (d + 1) s (by omega) i (by omega)
  | n + 1, d, .right s, hn, i, hi =>
    lidarAxis_ne_axisOfNonLeaf_complete n (d + 1) s (by omega) i (by omega)

private lemma axisSliceNodeSet_reflect_invariant (p : Point3D) :
    ∀ (n d : ℕ) (S : Set Point3D) (s : (DyadicTree.complete n).NonLeaf),
      d + n ≤ 3 →
      (coordReflect p (axisOfNonLeaf d s) ⁻¹' S = S) →
      coordReflect p (axisOfNonLeaf d s) ⁻¹' axisSliceNodeSet p d S s.toNode =
        axisSliceNodeSet p d S s.toNode
  | 0, _, _, s, _, _ => by cases s
  | _ + 1, _, _, .root, _, hS => hS
  | n + 1, d, S, .left s, hn, hS => by
    have hne : lidarAxis d ≠ axisOfNonLeaf (d + 1) s :=
      lidarAxis_ne_axisOfNonLeaf_complete n (d + 1) s (by omega) d (Nat.lt_succ_self d)
    have hS_eq : coordReflect p (axisOfNonLeaf (d + 1) s) ⁻¹' S = S := hS
    have hS' : coordReflect p (axisOfNonLeaf (d + 1) s) ⁻¹'
        (S ∩ axisLeftHalf p (lidarAxis d)) = S ∩ axisLeftHalf p (lidarAxis d) := by
      rw [Set.preimage_inter, hS_eq, preimage_coordReflect_axisLeftHalf_of_ne p hne]
    exact axisSliceNodeSet_reflect_invariant p n (d + 1)
      (S ∩ axisLeftHalf p (lidarAxis d)) s (by omega) hS'
  | n + 1, d, S, .right s, hn, hS => by
    have hne : lidarAxis d ≠ axisOfNonLeaf (d + 1) s :=
      lidarAxis_ne_axisOfNonLeaf_complete n (d + 1) s (by omega) d (Nat.lt_succ_self d)
    have hS_eq : coordReflect p (axisOfNonLeaf (d + 1) s) ⁻¹' S = S := hS
    have hS' : coordReflect p (axisOfNonLeaf (d + 1) s) ⁻¹'
        (S ∩ axisRightHalf p (lidarAxis d)) = S ∩ axisRightHalf p (lidarAxis d) := by
      rw [Set.preimage_inter, hS_eq, preimage_coordReflect_axisRightHalf_of_ne p hne]
    exact axisSliceNodeSet_reflect_invariant p n (d + 1)
      (S ∩ axisRightHalf p (lidarAxis d)) s (by omega) hS'

private lemma axisSliceNodeSet_subset_root :
    ∀ {t : DyadicTree} (p : Point3D) (d : ℕ) (S : Set Point3D) (u : t.Node),
      axisSliceNodeSet p d S u ⊆ S
  | _, _, _, _, .root => Subset.rfl
  | .node _ _, p, d, _, .left u =>
      (axisSliceNodeSet_subset_root p (d + 1) _ u).trans Set.inter_subset_left
  | .node _ _, p, d, _, .right u =>
      (axisSliceNodeSet_subset_root p (d + 1) _ u).trans Set.inter_subset_left

private lemma lidarBallNaiveMeasure_real_eq (p : Point3D) (r : ℝ)
    {A : Set Point3D} (hAmeas : MeasurableSet A) (hAsub : A ⊆ Metric.closedBall p r) :
    (lidarBallNaiveMeasure p r).real A =
      (volume (Metric.closedBall p r)).toReal⁻¹ * volume.real A := by
  rw [lidarBallNaiveMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hAmeas, Set.inter_eq_left.mpr hAsub, ENNReal.toReal_mul,
    ENNReal.toReal_inv, measureReal_def]

/-- Canonical depth-$3$ `MeasureTheory.DyadicPartition` for the $3$-level axis-sliced sphere
$S_i = \overline{B}(p, r)$ ($r > 0$) equipped with normalized 3D Lebesgue measure
`lidarBallNaiveMeasure p r`. -/
noncomputable def lidarDyadicPartition (p : Point3D) {r : ℝ} (hr : 0 < r) :
    DyadicPartition Point3D (DyadicTree.complete 3) where
  setOfNode := lidarNodeSet p r
  dy := lidarBallNaiveMeasure p r
  isFiniteMeasure_dy := instIsFiniteMeasureLidarBallNaiveMeasure p r
  measurableSet_setOfNode := measurableSet_lidarNodeSet p r
  disjoint_children := disjoint_lidarNodeSet_children p r
  setOfNode_toNode_eq_union := lidarNodeSet_toNode_eq_union p r
  dy_real_root := by
    have hpos_ne := volume_closedBall_pos_and_ne_top p hr
    have hvol_ne0 : (volume (Metric.closedBall p r)).toReal ≠ 0 :=
      (ENNReal.toReal_pos hpos_ne.1.ne' hpos_ne.2).ne'
    rw [lidarNodeSet_root, lidarSphere_def,
      lidarBallNaiveMeasure_real_eq p r measurableSet_closedBall Subset.rfl,
      measureReal_def, inv_mul_cancel₀ hvol_ne0]
  dy_compl_root := by
    rw [lidarNodeSet_root, lidarSphere_def, lidarBallNaiveMeasure_def, smul_apply,
      smul_eq_mul, Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
      measure_empty, mul_zero]
  dy_real_leftChild s := by
    have hsubP : lidarNodeSet p r s.toNode ⊆ Metric.closedBall p r :=
      (axisSliceNodeSet_subset_root p 0 (lidarSphere p r) s.toNode).trans
        (by rw [lidarSphere_def])
    have hsubL : lidarNodeSet p r s.leftChild ⊆ Metric.closedBall p r :=
      (axisSliceNodeSet_subset_root p 0 (lidarSphere p r) s.leftChild).trans
        (by rw [lidarSphere_def])
    have hmeasP : MeasurableSet (lidarNodeSet p r s.toNode) := measurableSet_lidarNodeSet p r _
    have hmeasL : MeasurableSet (lidarNodeSet p r s.leftChild) := measurableSet_lidarNodeSet p r _
    have hfinP : volume (lidarNodeSet p r s.toNode) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_closedBall_pos_and_ne_top p hr).2 (measure_mono hsubP)
    have hinv : coordReflect p (axisOfNonLeaf 0 s) ⁻¹' lidarNodeSet p r s.toNode =
        lidarNodeSet p r s.toNode :=
      axisSliceNodeSet_reflect_invariant p 3 0 (lidarSphere p r) s (by decide)
        (by rw [lidarSphere_def, preimage_coordReflect_closedBall])
    have hhalve := (volume_halving_of_reflect_invariant hmeasP hfinP hinv).1
    conv_lhs at hhalve =>
      rw [lidarNodeSet, ← axisSliceNodeSet_leftChild p 0 (lidarSphere p r) s, ← lidarNodeSet]
    rw [lidarBallNaiveMeasure_real_eq p r hmeasL hsubL,
      lidarBallNaiveMeasure_real_eq p r hmeasP hsubP, hhalve]
    ring
  dy_real_rightChild s := by
    have hsubP : lidarNodeSet p r s.toNode ⊆ Metric.closedBall p r :=
      (axisSliceNodeSet_subset_root p 0 (lidarSphere p r) s.toNode).trans
        (by rw [lidarSphere_def])
    have hsubR : lidarNodeSet p r s.rightChild ⊆ Metric.closedBall p r :=
      (axisSliceNodeSet_subset_root p 0 (lidarSphere p r) s.rightChild).trans
        (by rw [lidarSphere_def])
    have hmeasP : MeasurableSet (lidarNodeSet p r s.toNode) := measurableSet_lidarNodeSet p r _
    have hmeasR : MeasurableSet (lidarNodeSet p r s.rightChild) := measurableSet_lidarNodeSet p r _
    have hfinP : volume (lidarNodeSet p r s.toNode) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_closedBall_pos_and_ne_top p hr).2 (measure_mono hsubP)
    have hinv : coordReflect p (axisOfNonLeaf 0 s) ⁻¹' lidarNodeSet p r s.toNode =
        lidarNodeSet p r s.toNode :=
      axisSliceNodeSet_reflect_invariant p 3 0 (lidarSphere p r) s (by decide)
        (by rw [lidarSphere_def, preimage_coordReflect_closedBall])
    have hhalve := (volume_halving_of_reflect_invariant hmeasP hfinP hinv).2
    conv_lhs at hhalve =>
      rw [lidarNodeSet, ← axisSliceNodeSet_rightChild p 0 (lidarSphere p r) s, ← lidarNodeSet]
    rw [lidarBallNaiveMeasure_real_eq p r hmeasR hsubR,
      lidarBallNaiveMeasure_real_eq p r hmeasP hsubP, hhalve]
    ring

theorem lidarDyadicPartition_rootSet (p : Point3D) {r : ℝ} (hr : 0 < r) :
    (lidarDyadicPartition p hr).rootSet = lidarSphere p r := by
  rw [DyadicPartition.rootSet_def, lidarDyadicPartition]
  dsimp only
  rw [lidarNodeSet_root]

/-! ### 4. 7 Local Product Coefficients, 10D Augmented Features, and Lemma 1 Specialization -/

/-- Compute the $7$ local product coefficients of a 3D LiDAR point cloud `P` in the sphere
$S_i = \overline{B}(p, r)$ ($r > 0$) centered at $p = (x_i, y_i, z_i)$. -/
noncomputable def computeLidarSevenCoeffs (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) : LidarSevenCoeffs :=
  let D := lidarDyadicPartition p hr
  let μ := pointCloudCountingMeasure P
  { aS := D.nodeProductCoeff μ lidarNodeS
    aL := D.nodeProductCoeff μ lidarNodeL
    aR := D.nodeProductCoeff μ lidarNodeR
    aLL := D.nodeProductCoeff μ lidarNodeLL
    aRL := D.nodeProductCoeff μ lidarNodeRL
    aLR := D.nodeProductCoeff μ lidarNodeLR
    aRR := D.nodeProductCoeff μ lidarNodeRR }

/-- The $7$ local product coefficients at the paper's default radius $r = 2$
(`lidarSphereRadius`). -/
noncomputable def computeLidarSevenCoeffsAtRadiusTwo (P : Finset Point3D) (p : Point3D) :
    LidarSevenCoeffs :=
  computeLidarSevenCoeffs P p lidarSphereRadius_pos

private lemma nodeProductCoeff_counting_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    (s : (DyadicTree.complete 3).NonLeaf)
    [DecidablePred (· ∈ lidarNodeSet p r s.toNode)]
    [DecidablePred (· ∈ lidarNodeSet p r s.leftChild)]
    [DecidablePred (· ∈ lidarNodeSet p r s.rightChild)] :
    (lidarDyadicPartition p hr).nodeProductCoeff (pointCloudCountingMeasure P) s =
      let nS := (P.filter (· ∈ lidarNodeSet p r s.toNode)).card
      let nL := (P.filter (· ∈ lidarNodeSet p r s.leftChild)).card
      let nR := (P.filter (· ∈ lidarNodeSet p r s.rightChild)).card
      if nS = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nS : ℝ) := by
  have hS := pointCloudCountingMeasure_real_apply P (lidarNodeSet p r s.toNode)
    (measurableSet_lidarNodeSet p r s.toNode)
  have hL := pointCloudCountingMeasure_real_apply P (lidarNodeSet p r s.leftChild)
    (measurableSet_lidarNodeSet p r s.leftChild)
  have hR := pointCloudCountingMeasure_real_apply P (lidarNodeSet p r s.rightChild)
    (measurableSet_lidarNodeSet p r s.rightChild)
  rw [DyadicPartition.nodeProductCoeff_def, lidarDyadicPartition]
  dsimp only
  rw [productCoeff_def, hS, hL, hR]
  simp only [Nat.cast_eq_zero]

theorem computeLidarSevenCoeffs_aS_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0)] :
    (computeLidarSevenCoeffs P p hr).aS =
      let nS := (P.filter (· ∈ lidarSphere p r)).card
      let nL := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0)).card
      let nR := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0)).card
      if nS = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nS : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeS
  rw [lidarNodeS_leftChild, lidarNodeS_rightChild, lidarNodeSet_lidarNodeS,
    lidarNodeSet_lidarNodeL, lidarNodeSet_lidarNodeR] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aL_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1)] :
    (computeLidarSevenCoeffs P p hr).aL =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0)).card
      let nL := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1)).card
      let nR := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeL
  rw [lidarNodeL_leftChild, lidarNodeL_rightChild, lidarNodeSet_lidarNodeL,
    lidarNodeSet_lidarNodeLL, lidarNodeSet_lidarNodeRL] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aR_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1)]
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1)] :
    (computeLidarSevenCoeffs P p hr).aR =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0)).card
      let nL := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1)).card
      let nR := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeR
  rw [lidarNodeR_leftChild, lidarNodeR_rightChild, lidarNodeSet_lidarNodeR,
    lidarNodeSet_lidarNodeLR, lidarNodeSet_lidarNodeRR] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aLL_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2)] :
    (computeLidarSevenCoeffs P p hr).aLL =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1)).card
      let nL := (P.filter
        (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2)).card
      let nR := (P.filter
        (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeLL
  rw [lidarNodeSet_lidarNodeLL, lidarNodeSet_lidarNodeLL_leftChild,
    lidarNodeSet_lidarNodeLL_rightChild] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aRL_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2)] :
    (computeLidarSevenCoeffs P p hr).aRL =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1)).card
      let nL := (P.filter
        (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2)).card
      let nR := (P.filter
        (· ∈ lidarSphere p r ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeRL
  rw [lidarNodeSet_lidarNodeRL, lidarNodeSet_lidarNodeRL_leftChild,
    lidarNodeSet_lidarNodeRL_rightChild] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aLR_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2)] :
    (computeLidarSevenCoeffs P p hr).aLR =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1)).card
      let nL := (P.filter
        (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2)).card
      let nR := (P.filter
        (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeLR
  rw [lidarNodeSet_lidarNodeLR, lidarNodeSet_lidarNodeLR_leftChild,
    lidarNodeSet_lidarNodeLR_rightChild] at h
  dsimp only at h ⊢
  convert h

theorem computeLidarSevenCoeffs_aRR_eq (P : Finset Point3D) (p : Point3D) {r : ℝ} (hr : 0 < r)
    [DecidablePred (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2)]
    [DecidablePred
      (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2)] :
    (computeLidarSevenCoeffs P p hr).aRR =
      let nP := (P.filter (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1)).card
      let nL := (P.filter
        (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2)).card
      let nR := (P.filter
        (· ∈ lidarSphere p r ∩ axisRightHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2)).card
      if nP = 0 then 0 else ((nL : ℝ) - (nR : ℝ)) / (nP : ℝ) := by
  classical
  rw [computeLidarSevenCoeffs]
  have h := nodeProductCoeff_counting_eq P p hr lidarNodeRR
  rw [lidarNodeSet_lidarNodeRR, lidarNodeSet_lidarNodeRR_leftChild,
    lidarNodeSet_lidarNodeRR_rightChild] at h
  dsimp only at h ⊢
  convert h

/-- The $10$-dimensional augmented feature vector
$(x_i, y_i, z_i, a_{S_i}, a_{L(S_i)}, a_{R(S_i)}, a_{LL(S_i)}, a_{RL(S_i)}, a_{LR(S_i)},
a_{RR(S_i)}) \in \mathbb{R}^{10}$ combining the $3$ spatial coordinates with the $7$ local product
coefficients (Section 3.2, line 347). -/
noncomputable def lidarAugmentedFeatureVec (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) : Fin 10 → ℝ :=
  let c := computeLidarSevenCoeffs P p hr
  ![p 0, p 1, p 2, c.aS, c.aL, c.aR, c.aLL, c.aRL, c.aLR, c.aRR]

theorem lidarAugmentedFeatureVec_def (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) :
    lidarAugmentedFeatureVec P p hr =
      let c := computeLidarSevenCoeffs P p hr
      ![p 0, p 1, p 2, c.aS, c.aL, c.aR, c.aLL, c.aRL, c.aLR, c.aRR] := by
  rw [lidarAugmentedFeatureVec]

/-- The $10$-dimensional augmented feature vector at the paper's default radius $r = 2$
(`lidarSphereRadius`). -/
noncomputable def lidarAugmentedFeatureVecAtRadiusTwo (P : Finset Point3D) (p : Point3D) :
    Fin 10 → ℝ :=
  lidarAugmentedFeatureVec P p lidarSphereRadius_pos

theorem lidarAugmentedFeatureVecAtRadiusTwo_def (P : Finset Point3D) (p : Point3D) :
    lidarAugmentedFeatureVecAtRadiusTwo P p =
      lidarAugmentedFeatureVec P p lidarSphereRadius_pos := by
  rw [lidarAugmentedFeatureVecAtRadiusTwo]

/-- Every one of the $7$ LiDAR product coefficients computed at a point $p$ lies in $[-1, 1]$. -/
theorem lidar_seven_coeffs_mem_Icc (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) :
    let c := computeLidarSevenCoeffs P p hr
    c.aS ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aL ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aR ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aLL ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aRL ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aLR ∈ Set.Icc (-1 : ℝ) 1 ∧
    c.aRR ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := ((lidarDyadicPartition p hr).dyadic_product_formula_representation
    (pointCloudCountingMeasure P)).1
  exact ⟨h lidarNodeS, h lidarNodeL, h lidarNodeR, h lidarNodeLL, h lidarNodeRL,
    h lidarNodeLR, h lidarNodeRR⟩

/-- Application of Lemma 1 (`dyadic_product_formula_representation`) to the 3D LiDAR counting
measure on the $3$-level axis-sliced sphere $S_i = \overline{B}(p, r)$: the point count in every
dyadic region and octant $u$ of $S_i$ is recovered by the dyadic product formula with normalized
Lebesgue measure `lidarBallNaiveMeasure p r`. -/
theorem lidar_octant_counts_product_formula (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) (u : (DyadicTree.complete 3).Node) :
    ((pointCloudCountingMeasure P).real ((lidarDyadicPartition p hr).setOfNode u) =
      ((lidarDyadicPartition p hr).productMeasure
        ((pointCloudCountingMeasure P).real (lidarSphere p r))
        ((lidarDyadicPartition p hr).nodeProductCoeff (pointCloudCountingMeasure P))).real
        ((lidarDyadicPartition p hr).setOfNode u)) ∧
    ((pointCloudCountingMeasure P).real ((lidarDyadicPartition p hr).setOfNode u) =
      ∫ q in (lidarDyadicPartition p hr).setOfNode u,
        (pointCloudCountingMeasure P).real (lidarSphere p r) *
          (lidarDyadicPartition p hr).productDensity
            ((lidarDyadicPartition p hr).nodeProductCoeff (pointCloudCountingMeasure P)) q
          ∂(lidarDyadicPartition p hr).dy) := by
  have hrep := (lidarDyadicPartition p hr).dyadic_product_formula_representation
    (pointCloudCountingMeasure P)
  have hroot := lidarDyadicPartition_rootSet p hr
  rw [← hroot]
  refine ⟨?_, hrep.2.2 u⟩
  simp only [measureReal_def, hrep.2.1 u]

/-- Specialization of `lidar_octant_counts_product_formula` at the paper's neighborhood sphere
radius $r = 2$ (`lidarSphereRadius`). -/
theorem lidar_octant_counts_product_formula_at_radius_two (P : Finset Point3D) (p : Point3D)
    (u : (DyadicTree.complete 3).Node) :
    ((pointCloudCountingMeasure P).real
        ((lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u) =
      ((lidarDyadicPartition p lidarSphereRadius_pos).productMeasure
        ((pointCloudCountingMeasure P).real (lidarSphere p lidarSphereRadius))
        ((lidarDyadicPartition p lidarSphereRadius_pos).nodeProductCoeff
          (pointCloudCountingMeasure P))).real
        ((lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u)) ∧
    ((pointCloudCountingMeasure P).real
        ((lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u) =
      ∫ q in (lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u,
        (pointCloudCountingMeasure P).real (lidarSphere p lidarSphereRadius) *
          (lidarDyadicPartition p lidarSphereRadius_pos).productDensity
            ((lidarDyadicPartition p lidarSphereRadius_pos).nodeProductCoeff
              (pointCloudCountingMeasure P)) q
          ∂(lidarDyadicPartition p lidarSphereRadius_pos).dy) :=
  lidar_octant_counts_product_formula P p lidarSphereRadius_pos u

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- When all points of `P` lie in $S_i = \overline{B}(p, r)$ (for instance, for any normalized
point cloud $P \subseteq [0, 1]^3$ with $p \in [0, 1]^3$ and $r = 2$), the counting measure agrees
with its dyadic product measure on **every** set in the $\sigma$-algebra $\sigma(B)$ generated by
the $3$-level octant partition. -/
theorem lidar_sigmaAlgebra_product_formula_of_subset (P : Finset Point3D) (p : Point3D)
    {r : ℝ} (hr : 0 < r) (hP : (P : Set Point3D) ⊆ lidarSphere p r)
    (E : Set Point3D)
    (hE : MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (lidarDyadicPartition p hr).setOfNode)] E) :
    pointCloudCountingMeasure P E =
      ((lidarDyadicPartition p hr).productMeasure
        ((pointCloudCountingMeasure P).real (lidarSphere p r))
        ((lidarDyadicPartition p hr).nodeProductCoeff (pointCloudCountingMeasure P))) E := by
  have hcompl : (pointCloudCountingMeasure P) (lidarDyadicPartition p hr).rootSetᶜ = 0 := by
    rw [lidarDyadicPartition_rootSet, pointCloudCountingMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Measure.dirac_apply' _ (measurableSet_lidarSphere p r).compl]
    have hnot : q ∉ (lidarSphere p r)ᶜ := fun h ↦ h (hP hq)
    simp [hnot]
  have hroot := lidarDyadicPartition_rootSet p hr
  rw [← hroot]
  exact (lidarDyadicPartition p hr).dyadic_product_formula_eqOn_generateFrom
    (pointCloudCountingMeasure P) (measure_ne_top _ _) hcompl E hE

/-- Non-degenerate 3D LiDAR point-cloud witness inside $[0, 1]^3$ at radius $r = 2$:
$P = \{p, q_1, q_2, q_3\} \subset [0, 1]^3$ centered at $p = (1/2, 1/2, 1/2)$ with
$q_1 = (1/4, 1/4, 1/4)$, $q_2 = (1/4, 3/4, 3/4)$, and $q_3 = (3/4, 1/4, 1/4)$ produces
nontrivial product coefficients ($a_R = 0$, $a_{LL} = 1$, $a_{RL} = -1$) and exact octant
counting-measure reconstruction via Lemma 1. -/
theorem exists_nontrivial_lidar_pointCloud_witness :
    ∃ (P : Finset Point3D) (p : Point3D),
      (P : Set Point3D) ⊆ closedUnitCube3D ∧
      p ∈ P ∧
      (P : Set Point3D) ⊆ lidarSphere p lidarSphereRadius ∧
      (pointCloudCountingMeasure P).real (lidarSphere p lidarSphereRadius) = 4 ∧
      (computeLidarSevenCoeffsAtRadiusTwo P p).aR = 0 ∧
      (computeLidarSevenCoeffsAtRadiusTwo P p).aLL = 1 ∧
      (computeLidarSevenCoeffsAtRadiusTwo P p).aRL = -1 ∧
      ∀ u : (DyadicTree.complete 3).Node,
        (pointCloudCountingMeasure P).real
          ((lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u) =
        ((lidarDyadicPartition p lidarSphereRadius_pos).productMeasure
          ((pointCloudCountingMeasure P).real (lidarSphere p lidarSphereRadius))
          ((lidarDyadicPartition p lidarSphereRadius_pos).nodeProductCoeff
            (pointCloudCountingMeasure P))).real
          ((lidarDyadicPartition p lidarSphereRadius_pos).setOfNode u) := by
  classical
  let p : Point3D := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  let q₁ : Point3D := WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]
  let q₂ : Point3D := WithLp.toLp 2 ![1 / 4, 3 / 4, 3 / 4]
  let q₃ : Point3D := WithLp.toLp 2 ![3 / 4, 1 / 4, 1 / 4]
  let P : Finset Point3D := {p, q₁, q₂, q₃}
  have hp_cube : p ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [p]
  have hq1_cube : q₁ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₁]
  have hq2_cube : q₂ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₂]
  have hq3_cube : q₃ ∈ closedUnitCube3D := by
    rw [mem_closedUnitCube3D]; intro i; fin_cases i <;> norm_num [q₃]
  have hPcube : (P : Set Point3D) ⊆ closedUnitCube3D := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, P] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hPsphere : (P : Set Point3D) ⊆ lidarSphere p lidarSphereRadius :=
    hPcube.trans (closedUnitCube3D_subset_lidarSphere hp_cube)
  have hp_mem : p ∈ P := by simp [P]
  have hne_pq1 : p ≠ q₁ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [p, q₁] at this
  have hne_pq2 : p ≠ q₂ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [p, q₂] at this
  have hne_pq3 : p ≠ q₃ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [p, q₃] at this
  have hne_q12 : q₁ ≠ q₂ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 1; norm_num [q₁, q₂] at this
  have hne_q13 : q₁ ≠ q₃ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [q₁, q₃] at this
  have hne_q23 : q₂ ≠ q₃ := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [q₂, q₃] at this
  have hPcard : P.card = 4 := by
    simp [P, Finset.card_insert_of_notMem, hne_pq1, hne_pq2, hne_pq3, hne_q12, hne_q13, hne_q23]
  have htot : (pointCloudCountingMeasure P).real (lidarSphere p lidarSphereRadius) = 4 := by
    rw [pointCloudCountingMeasure_real_apply P _ (measurableSet_lidarSphere p _)]
    have hfilt : P.filter (· ∈ lidarSphere p lidarSphereRadius) = P :=
      Finset.filter_true_of_mem fun q hq ↦ hPsphere hq
    rw [hfilt, hPcard]; norm_num
  have hq1_sph : q₁ ∈ lidarSphere p lidarSphereRadius := hPsphere (by simp [P])
  have hq2_sph : q₂ ∈ lidarSphere p lidarSphereRadius := hPsphere (by simp [P])
  have hq3_sph : q₃ ∈ lidarSphere p lidarSphereRadius := hPsphere (by simp [P])
  have hp_sph : p ∈ lidarSphere p lidarSphereRadius := hPsphere hp_mem
  have haR : (computeLidarSevenCoeffsAtRadiusTwo P p).aR = 0 := by
    rw [computeLidarSevenCoeffsAtRadiusTwo, computeLidarSevenCoeffs_aR_eq]
    have hf0 : P.filter (· ∈ lidarSphere p lidarSphereRadius ∩ axisRightHalf p 0) = {p, q₃} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisRightHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, _, hx0⟩
        · exact Or.inl rfl
        · norm_num [p, q₁] at hx0
        · norm_num [p, q₂] at hx0
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hp_sph, by norm_num [p]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hq3_sph, by norm_num [p, q₃]⟩
    have hfL :
        P.filter (· ∈ lidarSphere p lidarSphereRadius ∩ axisRightHalf p 0 ∩ axisLeftHalf p 1) =
          {q₃} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisRightHalf, mem_axisLeftHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨_, hx0⟩, hx1⟩
        · norm_num [p] at hx1
        · norm_num [p, q₁] at hx0
        · norm_num [p, q₂] at hx0
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨hq3_sph, by norm_num [p, q₃]⟩, by norm_num [p, q₃]⟩
    have hfR :
        P.filter (· ∈ lidarSphere p lidarSphereRadius ∩ axisRightHalf p 0 ∩ axisRightHalf p 1) =
          {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisRightHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨_, hx0⟩, hx1⟩
        · rfl
        · norm_num [p, q₁] at hx0
        · norm_num [p, q₂] at hx0
        · norm_num [p, q₃] at hx1
      · rintro rfl
        exact ⟨Or.inl rfl, ⟨hp_sph, by norm_num [p]⟩, by norm_num [p]⟩
    rw [hf0, hfL, hfR, Finset.card_pair hne_pq3, Finset.card_singleton, Finset.card_singleton]
    norm_num
  have haLL : (computeLidarSevenCoeffsAtRadiusTwo P p).aLL = 1 := by
    rw [computeLidarSevenCoeffsAtRadiusTwo, computeLidarSevenCoeffs_aLL_eq]
    have hf0 : P.filter
        (· ∈ lidarSphere p lidarSphereRadius ∩ axisLeftHalf p 0 ∩ axisLeftHalf p 1) = {q₁} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨_, hx0⟩, hx1⟩
        · norm_num [p] at hx0
        · rfl
        · norm_num [p, q₂] at hx1
        · norm_num [p, q₃] at hx0
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), ⟨hq1_sph, by norm_num [p, q₁]⟩, by norm_num [p, q₁]⟩
    have hfL : P.filter (· ∈ lidarSphere p lidarSphereRadius ∩
        axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisLeftHalf p 2) = {q₁} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨⟨_, hx0⟩, hx1⟩, hx2⟩
        · norm_num [p] at hx0
        · rfl
        · norm_num [p, q₂] at hx1
        · norm_num [p, q₃] at hx0
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), ⟨⟨hq1_sph, by norm_num [p, q₁]⟩, by norm_num [p, q₁]⟩,
          by norm_num [p, q₁]⟩
    have hfR : P.filter (· ∈ lidarSphere p lidarSphereRadius ∩
        axisLeftHalf p 0 ∩ axisLeftHalf p 1 ∩ axisRightHalf p 2) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, mem_axisRightHalf, Finset.notMem_empty, iff_false, not_and, P]
      rintro (rfl | rfl | rfl | rfl) ⟨⟨_, hx0⟩, hx1⟩ hx2
      · norm_num [p] at hx0
      · norm_num [p, q₁] at hx2
      · norm_num [p, q₂] at hx1
      · norm_num [p, q₃] at hx0
    rw [hf0, hfL, hfR, Finset.card_singleton, Finset.card_empty]
    norm_num
  have haRL : (computeLidarSevenCoeffsAtRadiusTwo P p).aRL = -1 := by
    rw [computeLidarSevenCoeffsAtRadiusTwo, computeLidarSevenCoeffs_aRL_eq]
    have hf0 : P.filter
        (· ∈ lidarSphere p lidarSphereRadius ∩ axisLeftHalf p 0 ∩ axisRightHalf p 1) = {q₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, mem_axisRightHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨_, hx0⟩, hx1⟩
        · norm_num [p] at hx0
        · norm_num [p, q₁] at hx1
        · rfl
        · norm_num [p, q₃] at hx0
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨hq2_sph, by norm_num [p, q₂]⟩, by norm_num [p, q₂]⟩
    have hfL : P.filter (· ∈ lidarSphere p lidarSphereRadius ∩
        axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisLeftHalf p 2) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, mem_axisRightHalf, Finset.notMem_empty, iff_false, not_and, P]
      rintro (rfl | rfl | rfl | rfl) ⟨⟨_, hx0⟩, hx1⟩ hx2
      · norm_num [p] at hx0
      · norm_num [p, q₁] at hx1
      · norm_num [p, q₂] at hx2
      · norm_num [p, q₃] at hx0
    have hfR : P.filter (· ∈ lidarSphere p lidarSphereRadius ∩
        axisLeftHalf p 0 ∩ axisRightHalf p 1 ∩ axisRightHalf p 2) = {q₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff,
        mem_axisLeftHalf, mem_axisRightHalf, P]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ⟨⟨_, hx0⟩, hx1⟩, hx2⟩
        · norm_num [p] at hx0
        · norm_num [p, q₁] at hx1
        · rfl
        · norm_num [p, q₃] at hx0
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          ⟨⟨hq2_sph, by norm_num [p, q₂]⟩, by norm_num [p, q₂]⟩, by norm_num [p, q₂]⟩
    rw [hf0, hfL, hfR, Finset.card_singleton, Finset.card_empty]
    norm_num
  exact ⟨P, p, hPcube, hp_mem, hPsphere, htot, haR, haLL, haRL,
    fun u ↦ (lidar_octant_counts_product_formula_at_radius_two P p u).1⟩

end Papers.arxiv_2503_11943
