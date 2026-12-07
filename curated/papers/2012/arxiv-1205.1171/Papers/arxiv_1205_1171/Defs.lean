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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Divide-and-Conquer 3D Convex Hulls on the GPU

Core geometric, kinetic, doubly-linked-array, and GPU bottom-up divide-and-conquer definitions
formalizing Jeffrey M. White and Kevin A. Wortman, *"Divide-and-Conquer 3D Convex Hulls on the
GPU"* (`arXiv:1205.1171`, `main.tex`).

## Main definitions

- `Point3D`, `Point2D`: canonical `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)`.
- `IsMinimalConvexHullSubset`, `convexHullVertices`: the 3D convex hull problem (`main.tex:45`).
- `kineticProj`, `kineticProjUpper`, `orient2D`, `orientXY`, `orientXZ`, `eventTime`: Chan's 2D
  kinetic projection `(x, y, z) ↦ (x, y + t * z)` and collinearity event time (`main.tex:64`,
  Figure `time_calculations` at `main.tex:170–184`).
- `IsStrictlyLowerExposed2D`, `IsLowerHullEdge2D`, `IsStrictLowerHullEdge2D`,
  `IsLowerHullFace3D`, `IsLowerHullChainAt`, `lowerHullAt`, `upperHullAt`: 2D kinetic lower hull
  and 3D lower-hull face specifications.
- `ArrayPoint`, `PointArray`, `act`, `IsDoublyLinkedChain`, `IsDetachedBetween`: array-indexed
  doubly linked list and the `act()` insert/delete toggle (`main.tex:72–168`, Figures
  `point_datatypes`, `point_lists`, `act_functions`).
- `MovieEntry`, `MovieArray`, `movieArrayMergeStep`, `kernelLeftGroupIndex`,
  `kernelRightGroupIndex`, `kernelEventListOffset`, `OuterLoopState`, `paperOuterLoop`,
  `repairedOuterLoop`, `ceilingMergeRounds`: movie array, GPU kernel indexing, and bottom-up
  outer loops (`main.tex:66`, `main.tex:188–230`, Figures `main_loop_figure`, `kernel_variables`).
-/

public section

namespace Papers.arxiv_1205_1171

/-! ### 1. Canonical 3D and 2D Euclidean Point Carriers (`main.tex:45`, `main.tex:64`) -/

/-- A point in `ℝ³`, modeled by Mathlib's canonical `EuclideanSpace ℝ (Fin 3)`. -/
public abbrev Point3D : Type := EuclideanSpace ℝ (Fin 3)

/-- A point in `ℝ²`, modeled by Mathlib's canonical `EuclideanSpace ℝ (Fin 2)`. -/
public abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a 3D point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
public def mkPoint3D (x y z : ℝ) : Point3D :=
  WithLp.toLp 2 ![x, y, z]

/-- Construct a 2D point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
public def mkPoint2D (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

@[simp] public theorem mkPoint3D_zero (x y z : ℝ) : mkPoint3D x y z 0 = x := by rfl

@[simp] public theorem mkPoint3D_one (x y z : ℝ) : mkPoint3D x y z 1 = y := by rfl

@[simp] public theorem mkPoint3D_two (x y z : ℝ) : mkPoint3D x y z 2 = z := by rfl

@[simp] public theorem mkPoint2D_zero (x y : ℝ) : mkPoint2D x y 0 = x := by rfl

@[simp] public theorem mkPoint2D_one (x y : ℝ) : mkPoint2D x y 1 = y := by rfl

/-- The 3D convex hull problem (`main.tex:45`): `V` is a minimal subset of the input points `S`
whose convex envelope `convexHull ℝ V` contains all points of `S`. -/
public def IsMinimalConvexHullSubset (S V : Set Point3D) : Prop :=
  V ⊆ S ∧ S ⊆ convexHull ℝ V ∧ ∀ W ⊆ S, S ⊆ convexHull ℝ W → W ⊆ V → W = V

/-- Characterization of `IsMinimalConvexHullSubset`. -/
public theorem isMinimalConvexHullSubset_iff {S V : Set Point3D} :
    IsMinimalConvexHullSubset S V ↔
      V ⊆ S ∧ S ⊆ convexHull ℝ V ∧
        ∀ W ⊆ S, S ⊆ convexHull ℝ W → W ⊆ V → W = V := by rfl

/-- The canonical convex hull vertex set of `S ⊆ ℝ³`: the extreme points of `convexHull ℝ S`. -/
public def convexHullVertices (S : Set Point3D) : Set Point3D :=
  (convexHull ℝ S).extremePoints ℝ

/-- Expansion of `convexHullVertices`. -/
public theorem convexHullVertices_eq (S : Set Point3D) :
    convexHullVertices S = (convexHull ℝ S).extremePoints ℝ := by rfl

/-! ### 2. Kinetic 2D Projection, Orientation, and Event Times (`main.tex:64`, `main.tex:170`) -/

/-- Underlying linear map of Chan's 2D kinetic projection `(x, y, z) ↦ (x, y + t * z)` at time
`t : ℝ` (`main.tex:64`). -/
public def kineticProjLinear (t : ℝ) : Point3D →ₗ[ℝ] Point2D where
  toFun p := mkPoint2D (p 0) (p 1 + t * p 2)
  map_add' p q := by
    ext i
    fin_cases i
    · simp [mkPoint2D]
    · simp only [PiLp.add_apply, mkPoint2D, WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  map_smul' c p := by
    ext i
    fin_cases i
    · simp [mkPoint2D]
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkPoint2D, WithLp.ofLp_toLp,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

/-- Chan's 2D kinetic projection `π_t(x, y, z) = (x, y + t * z)` as a continuous linear map
(`main.tex:64`). -/
public noncomputable def kineticProj (t : ℝ) : Point3D →L[ℝ] Point2D :=
  (kineticProjLinear t).toContinuousLinearMap

/-- Coordinate `0` (`x`) of `kineticProj t p`. -/
@[simp] public theorem kineticProj_zero (t : ℝ) (p : Point3D) :
    kineticProj t p 0 = p 0 := by rfl

/-- Coordinate `1` (`y + t * z`) of `kineticProj t p`. -/
@[simp] public theorem kineticProj_one (t : ℝ) (p : Point3D) :
    kineticProj t p 1 = p 1 + t * p 2 := by rfl

/-- Negate the `y` and `z` coordinates of a 3D point, mapping the upper hull to the lower hull. -/
public def reflectYZLinear : Point3D →ₗ[ℝ] Point3D where
  toFun p := mkPoint3D (p 0) (-p 1) (-p 2)
  map_add' p q := by
    ext i
    fin_cases i
    · simp [mkPoint3D]
    · simp only [PiLp.add_apply, mkPoint3D, WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
    · simp only [PiLp.add_apply, mkPoint3D, WithLp.ofLp_toLp, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  map_smul' c p := by
    ext i
    fin_cases i
    · simp [mkPoint3D]
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkPoint3D, WithLp.ofLp_toLp,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkPoint3D, WithLp.ofLp_toLp,
        Fin.reduceFinMk, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring

/-- Continuous linear involution `(x, y, z) ↦ (x, -y, -z)` converting upper-hull geometry to
lower-hull geometry while preserving `x`-order. -/
public noncomputable def reflectYZ : Point3D →L[ℝ] Point3D :=
  reflectYZLinear.toContinuousLinearMap

@[simp] public theorem reflectYZ_zero (p : Point3D) : reflectYZ p 0 = p 0 := by rfl

@[simp] public theorem reflectYZ_one (p : Point3D) : reflectYZ p 1 = -p 1 := by rfl

@[simp] public theorem reflectYZ_two (p : Point3D) : reflectYZ p 2 = -p 2 := by rfl

@[simp] public theorem reflectYZ_involutive (p : Point3D) : reflectYZ (reflectYZ p) = p := by
  ext i
  fin_cases i <;> simp

/-- Upper-hull kinetic 2D projection `π_t^{up}(x, y, z) = (x, -(y + t * z))`. -/
public noncomputable def kineticProjUpper (t : ℝ) : Point3D →L[ℝ] Point2D :=
  (kineticProj t).comp reflectYZ

@[simp] public theorem kineticProjUpper_zero (t : ℝ) (p : Point3D) :
    kineticProjUpper t p 0 = p 0 := by rfl

@[simp] public theorem kineticProjUpper_one (t : ℝ) (p : Point3D) :
    kineticProjUpper t p 1 = -p 1 + t * -p 2 := by rfl

/-- Twice the signed area (CCW turn determinant) of three 2D points `(a, b, c)`. Positive iff
`(a, b, c)` makes a strict left turn. -/
public def orient2D (a b c : Point2D) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Signed area determinant of the `(x, y)`-projections of three 3D points `(a, b, c)`. -/
public def orientXY (a b c : Point3D) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Signed area determinant of the `(x, z)`-projections of three 3D points `(a, b, c)`. -/
public def orientXZ (a b c : Point3D) : ℝ :=
  (b 0 - a 0) * (c 2 - a 2) - (b 2 - a 2) * (c 0 - a 0)

/-- Event time `time(a, b, c)` at which the three moving 2D points `π_t(a)`, `π_t(b)`, `π_t(c)`
become collinear (`main.tex:170–184`, Figure `time_calculations`). Valid whenever
`orientXZ a b c ≠ 0`. -/
public noncomputable def eventTime (a b c : Point3D) : ℝ :=
  -(orientXY a b c) / orientXZ a b c

/-- Evaluation of `orient2D`. -/
public theorem orient2D_eq (a b c : Point2D) :
    orient2D a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

/-- Evaluation of `orientXY`. -/
public theorem orientXY_eq (a b c : Point3D) :
    orientXY a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rfl

/-- Evaluation of `orientXZ`. -/
public theorem orientXZ_eq (a b c : Point3D) :
    orientXZ a b c = (b 0 - a 0) * (c 2 - a 2) - (b 2 - a 2) * (c 0 - a 0) := by rfl

/-- Evaluation of `eventTime`. -/
public theorem eventTime_eq (a b c : Point3D) :
    eventTime a b c = -(orientXY a b c) / orientXZ a b c := by rfl

/-- `p` is strictly lower-exposed in a 2D point set `S`: some non-vertical supporting line
`Y = m * X + b` touches `S` uniquely at `p` from below. -/
public def IsStrictlyLowerExposed2D (S : Set Point2D) (p : Point2D) : Prop :=
  p ∈ S ∧ ∃ m : ℝ, ∀ q ∈ S, q ≠ p → p 1 - m * p 0 < q 1 - m * q 0

/-- Characterization of `IsStrictlyLowerExposed2D`. -/
public theorem isStrictlyLowerExposed2D_iff {S : Set Point2D} {p : Point2D} :
    IsStrictlyLowerExposed2D S p ↔
      p ∈ S ∧ ∃ m : ℝ, ∀ q ∈ S, q ≠ p → p 1 - m * p 0 < q 1 - m * q 0 := by rfl

/-- `(a, b)` is a lower-hull edge of a 2D set `S`: `a, b ∈ S`, `a 0 < b 0`, and every point of
`S` lies on or above the line through `a` and `b`. -/
public def IsLowerHullEdge2D (S : Set Point2D) (a b : Point2D) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a 0 < b 0 ∧ ∀ q ∈ S, 0 ≤ orient2D a b q

/-- Characterization of `IsLowerHullEdge2D`. -/
public theorem isLowerHullEdge2D_iff {S : Set Point2D} {a b : Point2D} :
    IsLowerHullEdge2D S a b ↔ a ∈ S ∧ b ∈ S ∧ a 0 < b 0 ∧ ∀ q ∈ S, 0 ≤ orient2D a b q := by rfl

/-- `(a, b)` is a strict lower-hull edge of `S`: every point of `S \ {a, b}` lies strictly above
the directed line from `a` to `b`. -/
public def IsStrictLowerHullEdge2D (S : Set Point2D) (a b : Point2D) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a 0 < b 0 ∧ ∀ q ∈ S, q ≠ a → q ≠ b → 0 < orient2D a b q

/-- Characterization of `IsStrictLowerHullEdge2D`. -/
public theorem isStrictLowerHullEdge2D_iff {S : Set Point2D} {a b : Point2D} :
    IsStrictLowerHullEdge2D S a b ↔
      a ∈ S ∧ b ∈ S ∧ a 0 < b 0 ∧ ∀ q ∈ S, q ≠ a → q ≠ b → 0 < orient2D a b q := by rfl

/-- `(a, b, c)` is a strict 3D lower-hull triangular face of `S ⊆ ℝ³` (ordered by `x`-coordinate
`a 0 < b 0 < c 0` and non-degenerate in the `xz`-plane): there exists a non-vertical supporting
plane `-m * x + y + t * z = d` passing through `a, b, c` and lying strictly below every other
point of `S`. -/
public def IsLowerHullFace3D (S : Set Point3D) (a b c : Point3D) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a 0 < b 0 ∧ b 0 < c 0 ∧ orientXZ a b c ≠ 0 ∧
    ∃ m t d : ℝ,
      a 1 + t * a 2 - m * a 0 = d ∧
      b 1 + t * b 2 - m * b 0 = d ∧
      c 1 + t * c 2 - m * c 0 = d ∧
      ∀ q ∈ S, q ≠ a → q ≠ b → q ≠ c → d < q 1 + t * q 2 - m * q 0

/-- Characterization of `IsLowerHullFace3D`. -/
public theorem isLowerHullFace3D_iff {S : Set Point3D} {a b c : Point3D} :
    IsLowerHullFace3D S a b c ↔
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a 0 < b 0 ∧ b 0 < c 0 ∧ orientXZ a b c ≠ 0 ∧
        ∃ m t d : ℝ,
          a 1 + t * a 2 - m * a 0 = d ∧
          b 1 + t * b 2 - m * b 0 = d ∧
          c 1 + t * c 2 - m * c 0 = d ∧
          ∀ q ∈ S, q ≠ a → q ≠ b → q ≠ c → d < q 1 + t * q 2 - m * q 0 := by rfl

/-- Every consecutive triple in `l` satisfies predicate `R`. -/
public def Chain3 {α : Type*} (R : α → α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => R a b c ∧ Chain3 R (b :: c :: rest)

@[simp] public theorem chain3_nil {α : Type*} (R : α → α → α → Prop) : Chain3 R [] := by trivial

@[simp] public theorem chain3_singleton {α : Type*} (R : α → α → α → Prop) (a : α) :
    Chain3 R [a] := by trivial

@[simp] public theorem chain3_pair {α : Type*} (R : α → α → α → Prop) (a b : α) :
    Chain3 R [a, b] := by trivial

/-- Recursive equation for `Chain3` on lists of length at least `3`. -/
public theorem chain3_cons_cons_cons {α : Type*} (R : α → α → α → Prop) (a b c : α)
    (rest : List α) :
    Chain3 R (a :: b :: c :: rest) ↔ R a b c ∧ Chain3 R (b :: c :: rest) := by rfl

/-- `chain` is the strict 2D lower convex hull chain of the 3D point list `pts` at time `t`:
nonempty, strictly `x`-increasing, a subset of `pts`, sharing the minimum and maximum `x`
coordinates of `pts`, turning strictly left at every consecutive triple, and supporting all
points of `pts` from below at every edge. -/
public def IsLowerHullChainAt (pts : List Point3D) (t : ℝ) (chain : List Point3D) : Prop :=
  chain ≠ [] ∧
  (∀ p ∈ chain, p ∈ pts) ∧
  chain.Pairwise (fun p q ↦ p 0 < q 0) ∧
  (∀ hne : chain ≠ [], ∀ q ∈ pts, (chain.head hne) 0 ≤ q 0 ∧ q 0 ≤ (chain.getLast hne) 0) ∧
  Chain3 (fun a b c ↦ 0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) chain ∧
  chain.IsChain (fun a b ↦ ∀ q ∈ pts, 0 ≤ orient2D (kineticProj t a) (kineticProj t b)
    (kineticProj t q))

/-- Characterization of `IsLowerHullChainAt`. -/
public theorem isLowerHullChainAt_iff {pts : List Point3D} {t : ℝ} {chain : List Point3D} :
    IsLowerHullChainAt pts t chain ↔
      chain ≠ [] ∧
      (∀ p ∈ chain, p ∈ pts) ∧
      chain.Pairwise (fun p q ↦ p 0 < q 0) ∧
      (∀ hne : chain ≠ [], ∀ q ∈ pts,
        (chain.head hne) 0 ≤ q 0 ∧ q 0 ≤ (chain.getLast hne) 0) ∧
      Chain3 (fun a b c ↦
        0 < orient2D (kineticProj t a) (kineticProj t b) (kineticProj t c)) chain ∧
      chain.IsChain (fun a b ↦ ∀ q ∈ pts,
        0 ≤ orient2D (kineticProj t a) (kineticProj t b) (kineticProj t q)) := by rfl

/-- Graham-scan / Andrew monotone-chain insertion step onto a reversed lower-hull stack at time
`t`. Pops any top vertex `b` where `(a, b, p)` does not make a strict left turn. -/
public noncomputable def pushLowerAt (t : ℝ) : List Point3D → Point3D → List Point3D
  | b :: a :: rest, p =>
      if orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) ≤ 0 then
        pushLowerAt t (a :: rest) p
      else
        p :: b :: a :: rest
  | stack, p => p :: stack

@[simp] public theorem pushLowerAt_nil (t : ℝ) (p : Point3D) :
    pushLowerAt t [] p = [p] := by rfl

@[simp] public theorem pushLowerAt_singleton (t : ℝ) (a p : Point3D) :
    pushLowerAt t [a] p = [p, a] := by rfl

/-- Equation lemma for `pushLowerAt` on a stack of length at least `2`. -/
public theorem pushLowerAt_cons_cons (t : ℝ) (b a : Point3D) (rest : List Point3D) (p : Point3D) :
    pushLowerAt t (b :: a :: rest) p =
      if orient2D (kineticProj t a) (kineticProj t b) (kineticProj t p) ≤ 0 then
        pushLowerAt t (a :: rest) p
      else
        p :: b :: a :: rest := by rfl

/-- Exact 2D kinetic lower convex hull chain of an `x`-sorted 3D point list `pts` at time `t`
(`main.tex:64`). -/
public noncomputable def lowerHullAt (pts : List Point3D) (t : ℝ) : List Point3D :=
  (pts.foldl (pushLowerAt t) []).reverse

/-- Expansion of `lowerHullAt`. -/
public theorem lowerHullAt_eq (pts : List Point3D) (t : ℝ) :
    lowerHullAt pts t = (pts.foldl (pushLowerAt t) []).reverse := by rfl

/-- Exact 2D kinetic upper convex hull chain of an `x`-sorted 3D point list `pts` at time `t`,
obtained by running `lowerHullAt` on `(x, -y, -z)` and reflecting back. -/
public noncomputable def upperHullAt (pts : List Point3D) (t : ℝ) : List Point3D :=
  (lowerHullAt (pts.map reflectYZ) t).map reflectYZ

/-- Expansion of `upperHullAt`. -/
public theorem upperHullAt_eq (pts : List Point3D) (t : ℝ) :
    upperHullAt pts t = (lowerHullAt (pts.map reflectYZ) t).map reflectYZ := by rfl

/-! ### 3. Array-Based Doubly Linked List and `act()` (`main.tex:72–168`) -/

/-- Array-based GPU point record (`main.tex:82–88`, Figure `point_datatypes`): 3D coordinates
together with integer array indices `prev` and `next` (`none` represents the end sentinel). -/
@[ext] public structure ArrayPoint (n : ℕ) where
  /-- 3D Euclidean coordinates `(x, y, z)` of the point. -/
  pos : Point3D
  /-- Array index of the predecessor in the doubly linked hull list (`none` at left end). -/
  prev : Option (Fin n)
  /-- Array index of the successor in the doubly linked hull list (`none` at right end). -/
  next : Option (Fin n)

/-- Master point array `P` of `n` points (`main.tex:109–110`, Figure `point_lists`). -/
public abbrev PointArray (n : ℕ) : Type := Fin n → ArrayPoint n

/-- Functional array update at index `k`. -/
public def updateArray {n : ℕ} (P : PointArray n) (k : Fin n) (v : ArrayPoint n) :
    PointArray n :=
  Function.update P k v

/-- Set the `next` field of `P[k]`, preserving `pos` and `prev`. -/
public def setNext {n : ℕ} (P : PointArray n) (k : Fin n) (nxt : Option (Fin n)) :
    PointArray n :=
  updateArray P k { P k with next := nxt }

/-- Set the `prev` field of `P[k]`, preserving `pos` and `next`. -/
public def setPrev {n : ℕ} (P : PointArray n) (k : Fin n) (prv : Option (Fin n)) :
    PointArray n :=
  updateArray P k { P k with prev := prv }

@[simp] public theorem setNext_self {n : ℕ} (P : PointArray n) (k : Fin n)
    (nxt : Option (Fin n)) : setNext P k nxt k = { P k with next := nxt } := by
  simp [setNext, updateArray]

@[simp] public theorem setNext_of_ne {n : ℕ} (P : PointArray n) {k j : Fin n} (h : j ≠ k)
    (nxt : Option (Fin n)) : setNext P k nxt j = P j := by
  simp [setNext, updateArray, h]

@[simp] public theorem setPrev_self {n : ℕ} (P : PointArray n) (k : Fin n)
    (prv : Option (Fin n)) : setPrev P k prv k = { P k with prev := prv } := by
  simp [setPrev, updateArray]

@[simp] public theorem setPrev_of_ne {n : ℕ} (P : PointArray n) {k j : Fin n} (h : j ≠ k)
    (prv : Option (Fin n)) : setPrev P k prv j = P j := by
  simp [setPrev, updateArray, h]

/-- The GPU array-indexed `act(pointIndex)` function (`main.tex:149–164`, Figure `act_functions`):
toggles membership of `i` in the doubly linked hull list using its stored `prev` and `next`
neighbors. If `P[P[i].prev].next ≠ some i`, inserts `i` between `P[i].prev` and `P[i].next`;
otherwise deletes `i` by linking `P[i].prev` and `P[i].next` directly to each other. -/
public def act {n : ℕ} (P : PointArray n) (i : Fin n) : PointArray n :=
  match (P i).prev, (P i).next with
  | some p, some q =>
      if (P p).next ≠ some i then
        setPrev (setNext P p (some i)) q (some i)
      else
        setPrev (setNext P p (some q)) q (some p)
  | _, _ => P

/-- Expansion of `act` when `i` has both `prev = some p` and `next = some q`. -/
public theorem act_of_prev_next {n : ℕ} (P : PointArray n) {i p q : Fin n}
    (hp : (P i).prev = some p) (hq : (P i).next = some q) :
    act P i =
      if (P p).next ≠ some i then
        setPrev (setNext P p (some i)) q (some i)
      else
        setPrev (setNext P p (some q)) q (some p) := by
  simp [act, hp, hq]

/-- `act` is a no-op when `(P i).prev = none`. -/
public theorem act_of_prev_none {n : ℕ} (P : PointArray n) {i : Fin n}
    (hp : (P i).prev = none) : act P i = P := by
  simp [act, hp]

/-- `act` is a no-op when `(P i).next = none`. -/
public theorem act_of_next_none {n : ℕ} (P : PointArray n) {i : Fin n}
    (hq : (P i).next = none) : act P i = P := by
  cases h : (P i).prev <;> simp [act, h, hq]

/-- `IsDoublyLinkedChain P L` asserts that the duplicate-free list `L` of indices is faithfully
linked by `prev` and `next` in `P`: consecutive elements `(u, v)` satisfy `(P u).next = some v`
and `(P v).prev = some u`, and the endpoints of `L` have `prev = none` (at head) and
`next = none` (at last). -/
public def IsDoublyLinkedChain {n : ℕ} (P : PointArray n) (L : List (Fin n)) : Prop :=
  L.Nodup ∧
  L.IsChain (fun u v ↦ (P u).next = some v ∧ (P v).prev = some u) ∧
  (∀ h : L ≠ [], (P (L.head h)).prev = none) ∧
  (∀ h : L ≠ [], (P (L.getLast h)).next = none)

/-- Characterization of `IsDoublyLinkedChain`. -/
public theorem isDoublyLinkedChain_iff {n : ℕ} {P : PointArray n} {L : List (Fin n)} :
    IsDoublyLinkedChain P L ↔
      L.Nodup ∧
      L.IsChain (fun u v ↦ (P u).next = some v ∧ (P v).prev = some u) ∧
      (∀ h : L ≠ [], (P (L.head h)).prev = none) ∧
      (∀ h : L ≠ [], (P (L.getLast h)).next = none) := by rfl

/-- `IsDetachedBetween P L i p q` asserts that `P` represents the active chain `L` in which `p`
and `q` are adjacent (`L = pref ++ [p, q] ++ suff`), while `i ∉ L` stores `prev = some p` and
`next = some q`, ready to be reinserted by `act P i`. -/
public def IsDetachedBetween {n : ℕ} (P : PointArray n) (L : List (Fin n))
    (i p q : Fin n) : Prop :=
  IsDoublyLinkedChain P L ∧
  i ∉ L ∧
  (P i).prev = some p ∧
  (P i).next = some q ∧
  ∃ pref suff : List (Fin n), L = pref ++ [p, q] ++ suff

/-- Characterization of `IsDetachedBetween`. -/
public theorem isDetachedBetween_iff {n : ℕ} {P : PointArray n} {L : List (Fin n)}
    {i p q : Fin n} :
    IsDetachedBetween P L i p q ↔
      IsDoublyLinkedChain P L ∧
      i ∉ L ∧
      (P i).prev = some p ∧
      (P i).next = some q ∧
      ∃ pref suff : List (Fin n), L = pref ++ [p, q] ++ suff := by rfl

/-! ### 4. Movie Array, GPU Kernel Indexing, and Outer Loops (`main.tex:66`, `main.tex:188–230`) -/

/-- A single event log entry inside a movie array (`main.tex:66`), bundling a sorted slice of
points with its event sequence. -/
@[ext] public structure MovieEntry (Ev : Type*) where
  /-- The `x`-sorted slice of 3D points covered by this movie entry. -/
  points : List Point3D
  /-- The event log for this slice. -/
  events : List Ev

/-- A movie array (`main.tex:66`): a table of event logs, one per active sub-hull. -/
public abbrev MovieArray (Ev : Type*) : Type _ := List (MovieEntry Ev)

/-- One bottom-up pairwise merge step on a movie array (`main.tex:66`): combines adjacent pairs
`(e₀, e₁), (e₂, e₃), ...` independently using `mergeFn`, carrying an odd trailing log
unchanged. -/
public def movieArrayMergeStep {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev) :
    MovieArray Ev → MovieArray Ev
  | [] => []
  | [e] => [e]
  | e₁ :: e₂ :: rest => mergeFn e₁ e₂ :: movieArrayMergeStep mergeFn rest

@[simp] public theorem movieArrayMergeStep_nil {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev) :
    movieArrayMergeStep mergeFn [] = [] := by rfl

@[simp] public theorem movieArrayMergeStep_singleton {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev) (e : MovieEntry Ev) :
    movieArrayMergeStep mergeFn [e] = [e] := by rfl

@[simp] public theorem movieArrayMergeStep_cons_cons {Ev : Type*}
    (mergeFn : MovieEntry Ev → MovieEntry Ev → MovieEntry Ev)
    (e₁ e₂ : MovieEntry Ev) (rest : MovieArray Ev) :
    movieArrayMergeStep mergeFn (e₁ :: e₂ :: rest) =
      mergeFn e₁ e₂ :: movieArrayMergeStep mergeFn rest := by rfl

/-- `leftGroupIndex = global_ID * dataOffsetValue` (`main.tex:213–214`, Figure
`kernel_variables`). -/
public def kernelLeftGroupIndex (globalID dataOffsetValue : ℕ) : ℕ :=
  globalID * dataOffsetValue

/-- `rightGroupIndex = (leftGroupIndex + (global_ID + 1) * dataOffsetValue) / 2`
(`main.tex:219–221`, Figure `kernel_variables`). -/
public def kernelRightGroupIndex (globalID dataOffsetValue : ℕ) : ℕ :=
  (kernelLeftGroupIndex globalID dataOffsetValue + (globalID + 1) * dataOffsetValue) / 2

/-- `eventListOffset = leftGroupIndex * 2` (`main.tex:226`, Figure `kernel_variables`). -/
public def kernelEventListOffset (globalID dataOffsetValue : ℕ) : ℕ :=
  kernelLeftGroupIndex globalID dataOffsetValue * 2

/-- Evaluation of `kernelLeftGroupIndex`. -/
public theorem kernelLeftGroupIndex_eq (globalID dataOffsetValue : ℕ) :
    kernelLeftGroupIndex globalID dataOffsetValue = globalID * dataOffsetValue := by rfl

/-- Evaluation of `kernelRightGroupIndex`. -/
public theorem kernelRightGroupIndex_eq (globalID dataOffsetValue : ℕ) :
    kernelRightGroupIndex globalID dataOffsetValue =
      (globalID * dataOffsetValue + (globalID + 1) * dataOffsetValue) / 2 := by rfl

/-- Evaluation of `kernelEventListOffset`. -/
public theorem kernelEventListOffset_eq (globalID dataOffsetValue : ℕ) :
    kernelEventListOffset globalID dataOffsetValue = globalID * dataOffsetValue * 2 := by rfl

/-- State of the CPU outer control loop managing GPU kernel launches (`main.tex:188–206`, Figure
`main_loop_figure`). -/
@[ext] public structure OuterLoopState where
  /-- Current `dataOffsetValue` (starts at `2`, doubles each iteration). -/
  dataOffsetValue : ℕ
  /-- Current `totalMergesLeft` (starts at `numberOfPoints / 2`, halves each iteration). -/
  totalMergesLeft : ℕ
  /-- Number of GPU merge rounds executed so far. -/
  roundsExecuted : ℕ
  /-- Parity flag tracking `swap(A, B)` buffer alternations. -/
  buffersSwapped : Bool
  /-- Thread counts launched on each completed round, in chronological order. -/
  threadSchedule : List ℕ

/-- One iteration body of Figure `main_loop_figure` (`main.tex:193–197`). -/
@[expose, simps] public def outerLoopBody (s : OuterLoopState) : OuterLoopState where
  dataOffsetValue := s.dataOffsetValue * 2
  totalMergesLeft := s.totalMergesLeft / 2
  roundsExecuted := s.roundsExecuted + 1
  buffersSwapped := !s.buffersSwapped
  threadSchedule := s.threadSchedule ++ [s.totalMergesLeft]

/-- Initial state before entering the loop of Figure `main_loop_figure` (`main.tex:190–191`). -/
@[expose, simps] public def initOuterLoopState (numberOfPoints : ℕ) : OuterLoopState where
  dataOffsetValue := 2
  totalMergesLeft := numberOfPoints / 2
  roundsExecuted := 0
  buffersSwapped := false
  threadSchedule := []

/-- Helper executing the `do { ... } while (totalMergesLeft > 1)` continuation with termination
measure `s.totalMergesLeft`. -/
public def paperOuterLoopAux (s : OuterLoopState) : OuterLoopState :=
  if (outerLoopBody s).totalMergesLeft > 1 then
    paperOuterLoopAux (outerLoopBody s)
  else
    outerLoopBody s
termination_by s.totalMergesLeft
decreasing_by
  simp only [outerLoopBody_totalMergesLeft] at *
  omega

/-- Unfolding equation for `paperOuterLoopAux`. -/
public theorem paperOuterLoopAux_eq (s : OuterLoopState) :
    paperOuterLoopAux s =
      if (outerLoopBody s).totalMergesLeft > 1 then
        paperOuterLoopAux (outerLoopBody s)
      else
        outerLoopBody s := by
  conv_lhs => unfold paperOuterLoopAux

/-- Exact formalization of Figure `main_loop_figure` (`main.tex:190–198`):
`do { ... } while (totalMergesLeft > 1);`. -/
public def paperOuterLoop (numberOfPoints : ℕ) : OuterLoopState :=
  paperOuterLoopAux (initOuterLoopState numberOfPoints)

/-- Expansion of `paperOuterLoop`. -/
public theorem paperOuterLoop_eq (numberOfPoints : ℕ) :
    paperOuterLoop numberOfPoints = paperOuterLoopAux (initOuterLoopState numberOfPoints) := by
  rfl

/-- Repaired loop helper executing `while (totalMergesLeft ≥ 1)` (equivalently `> 0`) so that
the final merge (`totalMergesLeft = 1`) is executed. -/
public def repairedOuterLoopAux (s : OuterLoopState) : OuterLoopState :=
  if s.totalMergesLeft ≥ 1 then
    repairedOuterLoopAux (outerLoopBody s)
  else
    s
termination_by s.totalMergesLeft
decreasing_by
  simp only [outerLoopBody_totalMergesLeft]
  omega

/-- Unfolding equation for `repairedOuterLoopAux`. -/
public theorem repairedOuterLoopAux_eq (s : OuterLoopState) :
    repairedOuterLoopAux s =
      if s.totalMergesLeft ≥ 1 then repairedOuterLoopAux (outerLoopBody s) else s := by
  conv_lhs => unfold repairedOuterLoopAux

/-- Repaired CPU outer loop (`while (totalMergesLeft ≥ 1)`) resolving the off-by-one termination
condition of Figure `main_loop_figure` (`main.tex:198`). -/
public def repairedOuterLoop (numberOfPoints : ℕ) : OuterLoopState :=
  repairedOuterLoopAux (initOuterLoopState numberOfPoints)

/-- Expansion of `repairedOuterLoop`. -/
public theorem repairedOuterLoop_eq (numberOfPoints : ℕ) :
    repairedOuterLoop numberOfPoints =
      repairedOuterLoopAux (initOuterLoopState numberOfPoints) := by rfl

/-- General-`n` bottom-up merge round counter following Section 2 (`main.tex:66`): starting from
`m` logs, each round maps `m` logs to `⌈m / 2⌉ = (m + 1) / 2` logs until `m ≤ 1`. -/
public def ceilingMergeRounds (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else 1 + ceilingMergeRounds ((m + 1) / 2)
termination_by m
decreasing_by
  omega

/-- Unfolding equation for `ceilingMergeRounds`. -/
public theorem ceilingMergeRounds_eq (m : ℕ) :
    ceilingMergeRounds m = if m ≤ 1 then 0 else 1 + ceilingMergeRounds ((m + 1) / 2) := by
  conv_lhs => unfold ceilingMergeRounds

end Papers.arxiv_1205_1171

end
